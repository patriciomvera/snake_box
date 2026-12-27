import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2752866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552827412566) (lf 57349) (lf 57349)) (lf 3288670225) (lf 14295802005) (lf 68727664902204)) (node (lf 44533509398537) (lf 68723570860085) (lf 123709890928797) (lf 3309867)) (node (lf 1286173) (lf 47834058006599) (lf 60480052543526) (lf 85771570872336)) (node (lf 22542538801160) (lf 14832738501) (lf 17114718415) (lf 16912449571))) (node (node (node (lf 2483101701) (lf 15772467302) (lf 2483101701) (lf 2483101701)) (lf 12550824083) (lf 9076798001593970114710) (lf 9445881518900173848766)) (node (lf 5704425491) (lf 139100905971869) (lf 52232641437727) (lf 3342661)) (node (lf 319523) (lf 127008023044231) (lf 128108608659625) (lf 10940022812)) (node (lf 876603) (lf 16040714439) (lf 1153052362329948336) (lf 17047027752))) (node (node (lf 2617434119) (lf 828761849185206420) (lf 1794139) (lf 3227907)) (node (lf 954848892909928580) (lf 4161241136) (lf 6510329936) (lf 3293521)) (node (lf 88255274378863047984037892) (lf 14027399365) (lf 9150634525732254580904) (lf 11274616862)) (node (lf 7315234853) (lf 123709085556937) (lf 2056371) (lf 15033983072))) (node (node (lf 2751602697) (lf 8254890043) (lf 68725987057749) (lf 3277077)) (node (lf 10134634630) (lf 55531042086981) (lf 59380406698020) (lf 3178861)) (node (lf 6912548903) (lf 1695939) (lf 16980484325) (lf 12080930868)) (node (lf 7449468967) (lf 14698586323) (lf 2056315) (lf 17047289928)))) (node (node (node (node (lf 1161947396767268868) (lf 15033262176) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 11879702673) (lf 52232641470535) (lf 141304224522429)) (node (lf 1204243) (lf 4094009373) (lf 139103053717709) (lf 3244337)) (node (lf 103914654638229) (lf 56629748359175) (lf 128108608413863) (lf 98965710602256)) (node (lf 101716705222823) (lf 8707854109071898083468) (lf 140203773452463) (lf 98967321215016))) (node (node (node (lf 4630814725) (lf 16643981419) (lf 4630814725) (lf 4630814725)) (lf 33538661720085) (lf 15101255881) (lf 141304359002337)) (node (lf 5704491029) (lf 1564735) (lf 140202833862875) (lf 3293511)) (node (lf 1368227) (lf 8486466157489704943750) (lf 136904835915977) (lf 109961632350236)) (node (lf 1532077) (lf 53331750412361) (lf 1007699) (lf 117659824472116))) (node (node (lf 11208302727) (lf 4228177943) (lf 6376087579) (lf 3326211)) (node (lf 5838659603) (lf 491568) (lf 9445746397716005126304) (lf 3244381)) (node (lf 99517145063557) (lf 14027399305) (lf 876643) (lf 14227767326)) (node (lf 15906250925) (lf 15101206729) (lf 1126035161941164210) (lf 16644595832))) (node (node (lf 92918464454791) (lf 4501284810151336230938) (lf 68725987057693) (lf 3326235)) (node (lf 180244) (lf 11953940565911115702276) (lf 125909316706469) (lf 3342701)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 16980484269) (lf 14227767331)) (node (lf 16040468655) (lf 14698569875) (lf 17114833147) (lf 126458065109076)))) (node (node (node (node (lf 1597573) (lf 17047486560) (lf 1597573) (lf 1597573)) (lf 1466419) (lf 47834259308566) (lf 1153060609606779068)) (node (lf 1812127763) (lf 68723570810925) (lf 9298167940976811278492) (lf 3277117)) (node (lf 8117414157133615890572) (lf 12027736546106405347334) (lf 9076870068535266394278) (lf 117657408552976)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 17248936113) (lf 117659019165736))) (node (node (node (lf 11074183301) (lf 2080875) (lf 11074183301) (lf 11074183301)) (lf 32988905898004) (lf 16711950549) (lf 17249050873)) (node (lf 46732801187861) (lf 516127) (lf 140202699612375) (lf 3244363)) (node (lf 29140078370853) (lf 44535120437257) (lf 15638241481) (lf 125354795368476)) (node (lf 1532067) (lf 53331750395921) (lf 679987) (lf 12080472116))) (node (node (lf 1122313) (lf 4161060886) (lf 16846119067) (lf 3227913)) (node (lf 188423) (lf 1859779) (lf 15504023779) (lf 3162463)) (node (lf 125906229436549) (lf 745551) (lf 1925347) (lf 15435874334)) (node (lf 15906349229) (lf 1728595) (lf 17114783975) (lf 117661166649416))) (node (node (lf 9887797121270329483268) (lf 12819325107) (lf 105181121531399715726917660) (lf 3326245)) (node (lf 10404369013426501156891) (lf 125907571875973) (lf 1062977070778040516) (lf 3285391)) (node (lf 783718705347707014) (lf 7315529805) (lf 130307497500845) (lf 15033720928)) (node (lf 12819226767) (lf 46734814781461) (lf 17114816699) (lf 138552693194836)))) (node (node (node (node (lf 1335443) (lf 136354743648356) (lf 1335443) (lf 1335443)) (lf 483379) (lf 16577716439) (lf 9445881521099734106334)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 53332690001999) (lf 3195205)) (node (lf 423372451913842702) (lf 127008023060679) (lf 9076870067985174806694) (lf 138548129792016)) (node (lf 385069) (lf 14027448519) (lf 17248690353) (lf 11275165736))) (node (node (node (lf 1006706695) (lf 17047715964) (lf 1006706695) (lf 1006706695)) (lf 101716973625493) (lf 136354475983060) (lf 1157564759124410592)) (node (lf 117110136283283) (lf 12819316910) (lf 53332690051153) (lf 3178833)) (node (lf 55528088969221) (lf 43985364615176) (lf 16712016073) (lf 138548935098396)) (node (lf 3288703013) (lf 123709085573321) (lf 2023635) (lf 17047126068))) (node (node (lf 40134925950983) (lf 16644513960) (lf 68725987057755) (lf 3244303)) (node (lf 5838659603) (lf 42336097181701) (lf 59930162520101) (lf 3318163)) (node (lf 1368103) (lf 1695949) (lf 68726792429613) (lf 16912449566)) (node (lf 4228259887) (lf 6107619411) (lf 16712130745) (lf 13422649416))) (node (node (lf 9961593105863934074886) (lf 4094124085) (lf 139103053766869) (lf 3162411)) (node (lf 120407060603027) (lf 8412634141899923931268) (lf 1062977070777794724) (lf 3187075)) (node (lf 22542605918217) (lf 7315628109) (lf 1648378493627121710) (lf 15436374118)) (node (lf 3288719401) (lf 46734747664404) (lf 68727732019293) (lf 126458199326806))))) (node (node (node (node (node (lf 286725) (lf 17047404630) (lf 286725) (lf 286725)) (lf 11215841098488869093392) (lf 121510330671253) (lf 68727664771132)) (node (lf 7674638247921714299016) (lf 4094074925) (lf 139103322218701) (lf 3326251)) (node (lf 51131384569883) (lf 56630151028807) (lf 495452590436827174) (lf 9663922192)) (node (lf 26391030841352) (lf 15906480325) (lf 17114718383) (lf 16912769148))) (node (node (node (lf 4630585349) (lf 136354877866086) (lf 4630585349) (lf 4630585349)) (lf 837768498751226002) (lf 15101255893) (lf 9408965512754617893054)) (node (lf 46732801122323) (lf 139100905906333) (lf 12913153249393756454942) (lf 3162439)) (node (lf 417827) (lf 7896134315035445444742) (lf 16712016103) (lf 92369446043676)) (node (lf 10994736881380318609442) (lf 16040845519) (lf 1153052362061512880) (lf 13087703092))) (node (node (lf 4764917767) (lf 846776247694688404) (lf 6376104027) (lf 3252619)) (node (lf 1237015) (lf 507964) (lf 6510313552) (lf 3342673)) (node (lf 88255274414894044026257412) (lf 15638012101) (lf 1925227) (lf 12080021534)) (node (lf 7315365933) (lf 14027432137) (lf 1859795) (lf 15302418532))) (node (node (lf 4899086345) (lf 4228341811) (lf 53332555767837) (lf 3293461)) (node (lf 14362534034) (lf 55531042021381) (lf 55531914428452) (lf 3195245)) (node (lf 56627600613383) (lf 1794255) (lf 15906676941) (lf 1597603)) (node (lf 7449600047) (lf 14295916691) (lf 8389615707) (lf 117661971955796)))) (node (node (node (node (lf 1106053) (lf 15772418144) (lf 1106053) (lf 1106053)) (lf 11879686313) (lf 52232641372183) (lf 139104127525053)) (node (lf 1543675923) (lf 8389107757) (lf 139103053717661) (lf 3326257)) (node (lf 103914654638221) (lf 56630687948871) (lf 127008828350631) (lf 13087408144)) (node (lf 101716705222821) (lf 1695823) (lf 131407143362735) (lf 13087604776))) (node (node (node (lf 13221568645) (lf 16644923512) (lf 13221568645) (lf 13221568645)) (lf 32988906012708) (lf 16711950551) (lf 17249067257)) (node (lf 3556941829) (lf 516155) (lf 123710025162959) (lf 3342663)) (node (lf 1466531) (lf 1646665) (lf 136904835915945) (lf 116558702215196)) (node (lf 1433763) (lf 44535523123217) (lf 1007667) (lf 123157382692916))) (node (node (lf 13355786375) (lf 4161159206) (lf 14967087323) (lf 3350935)) (node (lf 2080563207) (lf 1614019) (lf 1859683) (lf 3277149)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 1007723) (lf 14362001438)) (node (lf 12684992677) (lf 14027399313) (lf 17114800375) (lf 16913031292))) (node (node (lf 110512261111943) (lf 12819341499) (lf 68725718556749) (lf 3178789)) (node (lf 1476558856) (lf 117111747322053) (lf 130307766132933) (lf 3162479)) (node (lf 96218610196615) (lf 1679437) (lf 15906480301) (lf 14228414548)) (node (lf 12819226791) (lf 1744981) (lf 16980599003) (lf 14227955796)))) (node (node (node (node (lf 1204359) (lf 126459138850916) (lf 1204359) (lf 1204359)) (lf 434227) (lf 51682885550102) (lf 1139548160517701820)) (node (lf 3025491222364862709779) (lf 68723570810909) (lf 1826911) (lf 3309885)) (node (lf 52231030431767) (lf 12027736550504854511622) (lf 8781695141208057757862) (lf 123154966773776)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 17248919761) (lf 123156577386536))) (node (node (node (lf 13221666949) (lf 2081003) (lf 13221666949) (lf 13221666949)) (lf 101716973740197) (lf 16711852233) (lf 141304224751841)) (node (lf 46732801122309) (lf 4228243487) (lf 140202699579599) (lf 3260747)) (node (lf 55528357437477) (lf 43985364631620) (lf 15638241449) (lf 126454307012636)) (node (lf 1925307) (lf 53331750363153) (lf 67076786634802) (lf 15772057652))) (node (node (lf 1140924423) (lf 136901614280873) (lf 9224371956933029675162) (lf 3326217)) (node (lf 5838659591) (lf 1613893) (lf 8634112179769926238370) (lf 3211615)) (node (lf 6641602578041397330052) (lf 876623) (lf 2056427) (lf 876574)) (node (lf 8707709976289488437388) (lf 5839167571) (lf 17114783959) (lf 123158724870216))) (node (node (lf 112710479126669) (lf 12819325083) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 10404369013426366930962) (lf 125908377247941) (lf 1062977070778040484) (lf 3309935)) (node (lf 1035923583015338118) (lf 5436448781) (lf 139104127393965) (lf 15301640227)) (node (lf 16040583343) (lf 51132995510293) (lf 16846119099) (lf 17047388244)))) (node (node (node (node (lf 1597587) (lf 138553766936676) (lf 1597587) (lf 1597587)) (lf 417811) (lf 16577650887) (lf 9445881521099734106302)) (node (lf 1220629) (lf 139100906021021) (lf 53332690001951) (lf 3227973)) (node (lf 123705863938193) (lf 127007083520135) (lf 15638257893) (lf 17046831120)) (node (lf 483373) (lf 14966989007) (lf 1153052362330144976) (lf 15771959336))) (node (node (lf 1543577607) (lf 103915996881045) (lf 136353804878024) (lf 3162371)) (node (lf 99516339626117) (lf 17047216314) (lf 53332622934096) (lf 3211601)) (node (lf 55528894341157) (lf 114912455614661) (lf 16712016041) (lf 17046929436)) (node (lf 4094042157) (lf 14027448521) (lf 2023603) (lf 13423370312))) (node (node (lf 1140924421) (lf 4228358203) (lf 53332555816989) (lf 3178773)) (node (lf 2080563207) (lf 55531042054213) (lf 55531981545509) (lf 3342687)) (node (lf 3154452519) (lf 1679555) (lf 68726792233005) (lf 2080798)) (node (lf 7449485359) (lf 5839151123) (lf 17249018089) (lf 15772221512))) (node (node (lf 113809185431687) (lf 4094124061) (lf 121510733455517) (lf 3195179)) (node (lf 120409073885339) (lf 8412670170696942895236) (lf 1892455) (lf 3219847)) (node (lf 26940786663433) (lf 14027432133) (lf 17114718439) (lf 1335403)) (node (lf 3288719377) (lf 50583239688212) (lf 68727732019261) (lf 14362173526))))) (node (node (node (node (node (lf 155655) (lf 125359358771296) (lf 155655) (lf 155655)) (lf 97318524493969) (lf 990909030104334484) (lf 68726725247036)) (node (lf 7674638256168252850312) (lf 4094074909) (lf 123709890863261) (lf 3178801)) (node (lf 414347110381682700) (lf 56630687899719) (lf 56631426072614) (lf 10939924496)) (node (lf 26391030824968) (lf 13758931085) (lf 16040714415) (lf 2080803))) (node (node (node (lf 2483200005) (lf 138553901154406) (lf 2483200005) (lf 2483200005)) (lf 1482805) (lf 14430150857) (lf 141304359002361)) (node (lf 1946329093) (lf 851282596235411612) (lf 12913148743045081579550) (lf 3211591)) (node (lf 811043) (lf 8486430125394151096454) (lf 15638257865) (lf 98966515908636)) (node (lf 1433773) (lf 8781650092566125265038) (lf 1153051262549885104) (lf 109963242962996))) (node (node (lf 4765048839) (lf 846777897163456660) (lf 6376087635) (lf 3260675)) (node (lf 2080563219) (lf 4161241136) (lf 15101321437) (lf 3162451)) (node (lf 99517413531813) (lf 13490495625) (lf 893035) (lf 1597470)) (node (lf 11879686309) (lf 15101206733) (lf 1859763) (lf 15436636262))) (node (node (lf 4899282953) (lf 4228341787) (lf 68725987057741) (lf 3326229)) (node (lf 14362534022) (lf 11953868503918762827780) (lf 486444291670442020) (lf 3244397)) (node (lf 6912598055) (lf 1925327) (lf 15906676909) (lf 13422362659)) (node (lf 11879702695) (lf 14698602707) (lf 8389615675) (lf 123159530176596)))) (node (node (node (node (lf 1204357) (lf 136354475212896) (lf 1204357) (lf 1204357)) (lf 11879686289) (lf 51682885648454) (lf 1153060609606910172)) (node (lf 1812111379) (lf 8389107741) (lf 139103053652125) (lf 3178813)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 131407143297191) (lf 109960827043856)) (node (lf 128105521160357) (lf 5436465223) (lf 9372022478413690945710) (lf 109962437656616))) (node (node (node (lf 11074117765) (lf 16912449643) (lf 11074117765) (lf 11074117765)) (lf 32988906012692) (lf 16711868617) (lf 141304358969569)) (node (lf 5704425477) (lf 4228341791) (lf 140202833862871) (lf 3162443)) (node (lf 1859747) (lf 40136939708425) (lf 128108608430249) (lf 117658213859356)) (node (lf 1532079) (lf 53331750412305) (lf 811091) (lf 125356405981236))) (node (node (lf 11208417415) (lf 4161159190) (lf 14832853203) (lf 3178761)) (node (lf 253975) (lf 1630403) (lf 6913040483) (lf 3293533)) (node (lf 125905424130181) (lf 647245) (lf 1941739) (lf 15033171998)) (node (lf 11611185293) (lf 15101206673) (lf 16712130791) (lf 2080963))) (node (node (lf 110512261111941) (lf 12685107355) (lf 51132995575837) (lf 3227941)) (node (lf 180232) (lf 125907840344261) (lf 128108474179749) (lf 3211631)) (node (lf 127005338443943) (lf 5436448837) (lf 139104127590605) (lf 14362001443)) (node (lf 11745419407) (lf 51132995625029) (lf 16980598971) (lf 15772319828)))) (node (node (node (node (lf 1335431) (lf 15301697636) (lf 1335431) (lf 1335431)) (lf 3959857203) (lf 14430134471) (lf 1153060608667254972)) (node (lf 10134659219) (lf 95509714816837451367415836) (lf 53332690034775) (lf 3350935)) (node (lf 279240221072211982) (lf 127007486189767) (lf 9076843046387410583718) (lf 15771762704)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 17248919729) (lf 125355600674856))) (node (node (node (lf 13221798021) (lf 138555109113976) (lf 13221798021) (lf 13221798021)) (lf 103915996995749) (lf 16711950537) (lf 17249050849)) (node (lf 83418980840616371454885892) (lf 4228341791) (lf 1008928926708973774) (lf 3293515)) (node (lf 29139809902597) (lf 40136872591368) (lf 136904835899561) (lf 10469859356)) (node (lf 1053944579064430754) (lf 12396576851988690042896) (lf 2056439) (lf 136351522422836))) (node (node (lf 2751537159) (lf 12416614568) (lf 1810525) (lf 3326221)) (node (lf 712727) (lf 46734412161093) (lf 1876069) (lf 3244383)) (node (lf 8412490009117514285188) (lf 876635) (lf 1941613) (lf 1925150)) (node (lf 1433647) (lf 6107603027) (lf 16577781975) (lf 125357748158536))) (node (node (lf 112711552966797) (lf 16845889723) (lf 139103322218715) (lf 3227943)) (node (lf 10404369013426501148690) (lf 125908377182341) (lf 1044961022799544484) (lf 3342703)) (node (lf 1384489) (lf 6241755205) (lf 9298226494919463764140) (lf 15302156388)) (node (lf 8781505959783715618958) (lf 50583239802948) (lf 9372081034554964132026) (lf 123159664394326)))) (node (node (node (node (lf 873787397950718084) (lf 17047519332) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550840499) (lf 14430036119) (lf 9445881521099733975230)) (node (lf 1946329107) (lf 103915996946589) (lf 53332689936415) (lf 3260741)) (node (lf 10805805200) (lf 127008023109831) (lf 136904835916005) (lf 10469228572)) (node (lf 876589) (lf 16040730831) (lf 1153052362330144944) (lf 136350717116456))) (node (node (lf 2617319431) (lf 846777897163571364) (lf 136354475983048) (lf 3187075)) (node (lf 117110136348821) (lf 17047216302) (lf 6510329948) (lf 3244369)) (node (lf 55528894275589) (lf 14027399367) (lf 15638012073) (lf 286750)) (node (lf 7315267629) (lf 15101206735) (lf 2056419) (lf 14228676692))) (node (node (lf 2751537157) (lf 4094124083) (lf 68725718605909) (lf 3195157)) (node (lf 5838725143) (lf 46734143692805) (lf 59930162274341) (lf 3309923)) (node (lf 56628003282983) (lf 1794253) (lf 13429720636300764741676) (lf 11274616867)) (node (lf 4228243495) (lf 12470404365078758055954) (lf 17249018041) (lf 136352864600136))) (node (node (lf 113811198713999) (lf 8389107771) (lf 139103053766813) (lf 3244331)) (node (lf 102265051635858) (lf 8412670172895966150788) (lf 56631493189671) (lf 3309947)) (node (lf 26940786647049) (lf 14832771277) (lf 16040911055) (lf 1925283)) (node (lf 3288703017) (lf 14832804037) (lf 68726792364093) (lf 15772336214))))) (node (node (node (node (node (lf 286727) (lf 126458870415456) (lf 286727) (lf 286727)) (lf 11879702697) (lf 1761367) (lf 141304224768189)) (node (lf 7674638256168252833928) (lf 8389107765) (lf 139103322218653) (lf 3211569)) (node (lf 103914654638235) (lf 47833655336967) (lf 60480052314150) (lf 92368640737296)) (node (lf 101716168335525) (lf 15906611405) (lf 140203773452495) (lf 2080931))) (node (node (node (lf 4630683653) (lf 17047535718) (lf 4630683653) (lf 4630683653)) (lf 29140480991253) (lf 16711868629) (lf 17249067261)) (node (lf 3557007381) (lf 1135011022429847708) (lf 123710025195735) (lf 3227975)) (node (lf 1351843) (lf 8486466154191170060422) (lf 15638257833) (lf 13087506460)) (node (lf 1417379) (lf 1712209) (lf 1007715) (lf 116560312827956))) (node (node (lf 10134560903) (lf 3422871575) (lf 8255168603) (lf 3293443)) (node (lf 188435) (lf 507952) (lf 15101321425) (lf 3178845)) (node (lf 125905692598437) (lf 15638077641) (lf 909419) (lf 13422362654)) (node (lf 12685025453) (lf 14027432081) (lf 1728691) (lf 1597547))) (node (node (lf 79791760605864921497911300) (lf 8254906427) (lf 53332555702301) (lf 3277083)) (node (lf 1543675913) (lf 11953940561512800755716) (lf 59380406452260) (lf 3309933)) (node (lf 6912532487) (lf 1794243) (lf 16980484301) (lf 13423108168)) (node (lf 12819243183) (lf 14430134419) (lf 13946297033705294348346) (lf 125358553464916)))) (node (node (node (node (lf 1335429) (lf 138553498501216) (lf 1335429) (lf 1335429)) (lf 11879653521) (lf 51682885648406) (lf 1153060609606910140)) (node (lf 5570207763) (lf 33538661785629) (lf 8265136760400524181660) (lf 3195197)) (node (lf 8117414155484147122316) (lf 12027664488512367419398) (lf 9076870068535266394310) (lf 116557896908816)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 17248936169) (lf 116559507521576))) (node (node (node (lf 13221601413) (lf 16913358972) (lf 13221601413) (lf 13221601413)) (lf 29140413874196) (lf 15101239497) (lf 17249067233)) (node (lf 5704687637) (lf 516143) (lf 140202833862863) (lf 3195211)) (node (lf 1351717) (lf 44535120453641) (lf 16712016101) (lf 123155772080156)) (node (lf 1925295) (lf 53331750395977) (lf 811059) (lf 126455917625396))) (node (node (lf 13356032135) (lf 3355754518) (lf 14967070931) (lf 3211529)) (node (lf 5838725143) (lf 1728707) (lf 13060772241828668530722) (lf 3342685)) (node (lf 125906229502117) (lf 745549) (lf 1958123) (lf 15301640222)) (node (lf 15906218149) (lf 8265082710607389065360) (lf 16712130775) (lf 116561655005256))) (node (node (lf 110512261177481) (lf 16845873339) (lf 68725718556701) (lf 3309861)) (node (lf 163848) (lf 125908377215173) (lf 130307497435301) (lf 3244399)) (node (lf 127004935774343) (lf 6241787981) (lf 139104127590573) (lf 14362632278)) (node (lf 16040452263) (lf 51132995624981) (lf 17114816731) (lf 136353669906516)))) (node (node (node (node (lf 1597575) (lf 15772450916) (lf 1597575) (lf 1597575)) (lf 3557187603) (lf 14967038151) (lf 140203773386943)) (node (lf 12013707411) (lf 103916399665309) (lf 53332690034719) (lf 3178821)) (node (lf 423372451913875478) (lf 113812943986823) (lf 9076870068535266164902) (lf 136349106503696)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 15906513073) (lf 126455112319016))) (node (node (node (lf 1105927) (lf 17047683192) (lf 1105927) (lf 1105927)) (lf 103916265447589) (lf 123159665344712) (lf 17249018081)) (node (lf 99516339626131) (lf 4228243487) (lf 1843297) (lf 3342667)) (node (lf 55528894308389) (lf 43985364631560) (lf 128108474212521) (lf 136349911810076)) (node (lf 1417261) (lf 12396644407632502292496) (lf 2023651) (lf 138550545711156))) (node (node (lf 4899020807) (lf 16644513972) (lf 53332555817045) (lf 3211535)) (node (lf 2080563219) (lf 55530505183301) (lf 59930162520133) (lf 3293535)) (node (lf 8412526040113556504708) (lf 1486246157188972620) (lf 68726792429645) (lf 16643981342)) (node (lf 3288719399) (lf 5704933395) (lf 2039929) (lf 126457259802696))) (node (node (lf 918828892453707908) (lf 1548349) (lf 123709890977949) (lf 3309863)) (node (lf 102814874558611) (lf 7822338331541218279556) (lf 1062975421309026468) (lf 3252619)) (node (lf 26940786663461) (lf 7315497029) (lf 1957999) (lf 15435874339)) (node (lf 1450033) (lf 50583239802900) (lf 2072701) (lf 125358687682646)))) (node (node (node (node (lf 1409359877) (lf 15435915366) (lf 1409359877) (lf 1409359877)) (lf 12148170899) (lf 16577650839) (lf 9445881521099197104318)) (node (lf 3556941843) (lf 139100905971885) (lf 52232909938719) (lf 3293509)) (node (lf 303139) (lf 118211393151111) (lf 128108608659657) (lf 10469269532)) (node (lf 876591) (lf 14966972615) (lf 1071986469257216176) (lf 138549740404776))) (node (node (lf 4764803079) (lf 846777897163571348) (lf 136354475966664) (lf 3195139)) (node (lf 117110136283269) (lf 4161241136) (lf 53332622934096) (lf 3260753)) (node (lf 88253503491431971867082756) (lf 13490512009) (lf 136904835670185) (lf 1335326)) (node (lf 4094009381) (lf 14027448465) (lf 2056403) (lf 14362894422))) (node (node (lf 4899020805) (lf 4094124059) (lf 53332555767885) (lf 3227925)) (node (lf 5838659591) (lf 55530236715013) (lf 59380406698052) (lf 3342691)) (node (lf 2751782919) (lf 1925325) (lf 13429788191944845393964) (lf 11275624488)) (node (lf 3154436111) (lf 14430150867) (lf 1153058410315186360) (lf 138551887888456))) (node (node (lf 113811198697607) (lf 33539064504349) (lf 139103322218709) (lf 3260715)) (node (lf 119859250946194) (lf 1630279) (lf 60480052543558) (lf 3342715)) (node (lf 26391030841380) (lf 15906513101) (lf 16040911023) (lf 16644333688)) (node (lf 3288702993) (lf 14832803989) (lf 68727664902236) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0a2f3c54b0bcd 0xc14206483b8562 0x20fe05780e8907b 0x210605d81490489) (w 0xfd2421c3d3081d 0x104a422c5ff0b52 0x2bc11648478936 0xcd2425c2131093)) (q (w 0xc14209484d860a 0x15402e8008909f 0x16ec2e2851090a3 0x215606a80e890a7) (w 0xda403b807b0105 0x1ee15c861e80ef 0x215e2dc85bf0c31 0x93242cc06301d9))) (q (q (w 0x16c4207485b8b56 0x217e109824c90bb 0x17a4306486181ba 0x21961e983f690c7) (w 0x219e1e980dd0821 0x21a614280a70459 0x5ca423c0cf108d 0x1894431486b83d6)) (q (w 0x1edc2b087ac90db 0x1fc42b087e690df 0x21ce2da860c90e3 0x218a43ac4cd09fd) (w 0x1e7c3ca88778ac2 0x1bec35748798f42 0x21f62f4861090f7 0x13c243fc5ad09c5)))) (q (q (q (w 0x17a430748818ac2 0x52c40b81b49107 0x21f2442c127028a 0x16ec11f48878c52) (w 0x222e109822e9113 0x22362e585cf1005 0x1ad2447c5610c29 0x68c1ab86810db2)) (q (w 0x224e2c181b49123 0x87c11f48958a9e 0x1a0a44cc0b9112f 0x138a341c1a30c96) (w 0xa84308489b8b5e 0x227e15482c6913b 0x1f263bf87c90039 0x1234450c5670c29))) (q (q (w 0x172c31285de9147 0x229e12985de914b 0x22a609381290325 0xfe2455c5550c29) (w 0x15842cd48ad87a6 0x22c62f58452915f 0xda2459c4550c21 0x16c41fc48b588fa)) (q (w 0x1a0634081a2916f 0x65245cc47f110d 0x121c44e48bb82de 0xfa407c8452917b) (w 0x1cfc3a2801c81f3 0x22fe109822c8e8b 0xb22460c62b1005 0x18ac3f948c383ee))))) (q (q (q (q (w 0x231e1588748918b 0x1722464c2ef09e9 0x26c11845f38be6 0x23362d586029197) (w 0x180a467c5b10459 0x4bc0bf48d1850e 0x235614682c891a7 0x235e0b881890b45)) (q (w 0x190246cc5e90c31 0x2433e88db8dee 0x237e14f81b491bb 0x237a470c4550809) (w 0x236c35848df8532 0x180246dc3570012 0x84c11548e38aaa 0x239e37b86b091cb))) (q (q (w 0xb12474c5a709c1 0x9dc11f48eb84ee 0x23be2d7824a91db 0x6d2478c2130495) (w 0x22d2151c29b0546 0x4dc27148b5891a 0x1926325864891e7 0x65a325c21f0131)) (q (w 0x94c0a584f30b2a 0xfd42d684de91eb 0x23e62aa85fe91ef 0x13c47dc12902e1) (w 0x225e05b889691fb 0xfda47fc5eb0b91 0x15cc0da49018162 0x18442f585ed06d2)))) (q (q (q (w 0x15ce45a82a30c2a 0xc8c45ac33d0b45 0x240e310839f082e 0x8b2482c2871095) (w 0x2bc1fb4907850e 0x242e23084bc9213 0x5c4486c1e50b45 0x2446249890a921f)) (q (w 0xda2483c213120d 0x168c2ce83990ad6 0x6d40c48913859a 0x17c40f585df02e2) (w 0x186431085530bde 0x13c09485cd1222 0x166a488c50d0a12 0xae248ac5a30392))) (q (q (w 0x186431085f103d6 0x1f8c2198323073e 0x188248bc04f059a 0x105c30c4919882e) (w 0x7ac15c82751237 0x12d248bc9171232 0x188430d839f0bde 0xe7c22784b4923b)) (q (w 0x9d413886190b92 0x101c48e81eb0572 0x143425b85cd122e 0x24542ba42718a16) (w 0x6240b842758b36 0x2444138444f83ca 0x24462f881b484e3 0x235a48bc2870591)))))) (q (q (q (q (q (w 0x104a46bc90d0252 0xe642d1490d81aa 0xb3445a8323123b 0x4a40b881e5116b) (w 0x33c076491f809e 0x247a491c0651243 0x1d6a492c5090a1a 0x1f8403289279242)) (q (w 0x24940c488b49253 0x2496284850d009e 0x2494495c4270fe5 0x19419b492584e2) (w 0x24be06180ec925b 0x14242e689250bbd 0x24c616d83f4924b 0x130a392c0a90e49))) (q (q (w 0x94c3dc4933874e 0x24d628485cd0bbe 0x24d247cc8f909e5 0x19040044935920a) (w 0x23e440e49378c86 0x8c42d5812f026e 0x1e842308287045a 0x9c449a850b0a12)) (q (w 0xfea47cc925015e 0x114404c493985b6 0x5442e4801d0bea 0x6bc0d682330472) (w 0x114603280ee8467 0x16742d1837f0ae9 0xfea49dc1e50aeb 0x69449d493d85a6)))) (q (q (q (w 0x4a440b893b82e2 0x4a43cd893a927f 0x19419a493b8bee 0x24fc16d893b1283) (w 0xb4c422493b8bee 0x8cc27984f50aaa 0x17dc09487b902e2 0x10dc20a841d08c2)) (q (w 0x142c25b85cd059a 0x23e449d832b07d6 0x14341388925126a 0x177c17f804f0a12) (w 0x93a119c5090b9a 0x3b220ac5ff0b56 0xcf4487441d80c2 0x143402781290fc2))) (q (q (w 0x249449a82330a12 0xdec17b423384e2 0xf942f94271806a 0x1e9416d87ac91f3) (w 0x249634186f4921f 0x23b249ac3770bfd 0x7dc16348ed8136 0x1c8c03287289277)) (q (w 0x250e01a82fa927f 0x724a2c0650305 0x5b40da4947843e 0x252e057888a9293) (w 0xbda46ec8dd0345 0x13cc27a802b0706 0x5c24a6c14b11ea 0xd742e485f5035a))))) (q (q (q (q (w 0x7417b83e7043e 0xb3427884f3006a 0xd7c315804f0252 0x13cc01a814b05ee) (w 0x17fa2fac2cd09e2 0xf9c10f85c90bc2 0x4a41668151003a 0x130a1f3c555009e)) (q (w 0x20c38d894f8766 0x79431585930fc2 0xac017817103da 0xf9c27a838305ee) (w 0x4a416685f5129a 0x8b21f3c5f7009e 0x234414380af0b56 0x1ee22fac4610b27))) (q (q (w 0xf9c2fa88d18c56 0xfac28585090b9a 0xf9e11984610632 0x17fa33ec67d0345) (w 0x17fa4a6c3f70b52 0x169c26f49518b56 0x1f8449c881c92a7 0x255623083190c56)) (q (w 0x8ca358c6b106ad 0x6d24aac3e712aa 0x251a4abc29d052e 0x251e122823f0292) (w 0x1cea4acc62b1065 0x251c4ac89570c56 0x4a4166816d04a6 0xecc38d4947809e)))) (q (q (q (w 0x256e2d4860292b3 0xb6c4a0495d87ea 0x18ac3f0881d0f42 0x26c18c82ff128e) (w 0x17d44aa88d10152 0xfea1f3c23307ce 0x251e16d88d1815e 0x255631586311071)) (q (w 0x1f7c48dc5e91235 0xe9c46b495f8fc2 0x13c4aa85df0986 0x22742e0824292c3) (w 0x25043d049638542 0x1cec16d857302da 0xb3441c8833103a 0x15ce231812905fe))) (q (q (w 0x15d44b2c1a90571 0x7ac41781710312 0x15cc2ef89191236 0x13c09485cd12be) (w 0xc7418c850d0a12 0x257e02880ee8ae7 0x17344b089550ae5 0x13ca2b9c50d0a12)) (q (w 0x61c1b481b50ae2 0x18640b885ef0be2 0x177c48c841703d6 0x25540278129059a) (w 0x14242e6882f1072 0x15c618e850b0a1a 0x13c24b0c56109e5 0x258446b856104e2))))))) (q (q (q (q (q (q (w 0x15cc2b889550bbe 0x142402785cd059a 0xc641f5850b0a1a 0x142e057822e84e3) (w 0x168a2b8c0cd107d 0x2bc39245738c62 0x19403187068e4b 0x190c3208850907f)) (q (w 0x190e2b784f28c83 0x177a428c0cd04a1 0x2a41fd49678c62 0x9c61f3827092d3) (w 0x221f3c45f07e9 0x3ba31dc63d0c76 0x118c1fb463d815e 0x25b6158875892d7))) (q (q (w 0x1d624b7c0d50821 0x9c440082ff108e 0x25ce23184bc92e3 0x24424bac3d312dd) (w 0xbfc4ba49118aa6 0x25e624984bc92ef 0x25c411989771181 0xa3430148c184e2)) (q (w 0xfd24b8c3f70b52 0x344076497785a6 0x25f6423875a92f7 0x9424bfc09b01d1) (w 0x18c446049818562 0x260e2f4861a9183 0x261606a80cd0e95 0xb22227c129089d)))) (q (q (q (w 0x13c46b498784ee 0x10dc19e85df0a1a 0x9c428485cd1182 0xc8a138c4b707d6) (w 0xb343f1833d8866 0x1434027891d1256 0x247a460c50904e2 0x5b44c188c1080e)) (q (w 0x173428681eb03ca 0x246c3f948c18a12 0x13c0c488b5084e 0x17342ef82710a1a) (w 0x4a446081710a12 0x84c12748b5809e 0x235e09b81809183 0x22d248dc05101d9))) (q (q (w 0x16c412748b58c62 0xbd427a491d8822 0x26260668748923f 0x22d43f888c50465) (w 0xa1c300427184e2 0x262e05580ee918b 0xcf2471c28711c5 0x8b24c6c04f059a)) (q (w 0x109c4c648cd919a 0x263e06a891c931b 0x263418e862b1006 0x2636138815905fe) (w 0x3b24c8c49b0eb1 0x27c074499380ca 0x1944908758932b 0x266605380ee932f))))) (q (q (q (q (w 0x266e3a380650e81 0x263a4cec06511ad 0x2634119880102b2 0x8ce45a82ff063a) (w 0x8cc16684270679 0x1fc2119c04f04e2 0x3743ac42718c62 0x22d6058822c867b)) (q (w 0x1b4a4c6c2b111e1 0x21ee252835710f6 0xa9a4cfc2010591 0x7ac48149a18396) (w 0x113c166812902e2 0x244c4884903809e 0x4a4489c5530bde 0xe7c21a83229347))) (q (q (w 0x240c0b689a30c32 0x14342e68509089e 0x1fd24d2c04f059a 0x186424989a5121a) (w 0x13c22782ff1346 0x1434119890302da 0x1d324d1c5cd0a12 0x18624d2c4ad10a2)) (q (w 0x4a40ac89a51226 0x5b44d189190552 0x13c2e6844f1206 0x177c119850d0a12) (w 0x1fca227c5090b9a 0x10ac218880312ea 0x8cc227881105fe 0x14260978230889f)))) (q (q (q (w 0x113c11986371021 0x13d41c184f28a1b 0x244e05488549207 0x143248cc2b10e99) (w 0x1d32227c44f0c56 0x16bc270450d931a 0xdfc2ce49a3845e 0xc5421b437f8b46)) (q (w 0x16b427f49a5863a 0x71411e49a78822 0x7260e4860f0b82 0x177a4d4c46f07ed) (w 0x26ae2e685230c6e 0x26b616d887f07f1 0x1c3603280610e19 0x1a624d7c09b047d))) (q (q (w 0x26c635d86998df6 0x6a410e81550479 0x26ce2d685048353 0xfe24dac5390fb5) (w 0x26de19583d3121e 0x90411f826b1341 0x26e64d984109343 0x5c24ddc2d309c5)) (q (w 0x183a0b8c1eb009a 0xc1420849bd8ac2 0x27062de861a937f 0x9024e1c5c50479) (w 0x175428c49c58b8a 0x19263248008938f 0x14524e4c5d10a21 0x272e268851b0baa)))))) (q (q (q (q (q (w 0xa9a4e6c3d3137d 0x133428049cf835a 0x274e266850493a3 0x4c07149d5860a) (w 0x1344287401381ca 0x396146899e81c7 0x188430e85831221 0x2094146873293af)) (q (w 0x1f7c146872893b3 0xd5c473869a93b7 0x13da4eec2e711cf 0x18824efc60d0b7a) (w 0x55230fc61f0b6a 0x5c2016c02d039a 0x49c01641718252 0x7360958222805b))) (q (q (w 0xca2111c54f0b19 0xb341924329859a 0x134e16884d2864b 0xbf2191c2cd0645) (w 0xb2c17b42fd8596 0xbe616582f885ef 0x5ca17dc2cb05f5 0xb3419341738252)) (q (w 0x5560938154864f 0x55a0a9c12702a5 0x4a44354157824e 0x188616589428b1b) (w 0x15722afc5450abd 0x4840b4455d8a8a 0x4fe08f813e82d3 0x133a2bcc5470af1)))) (q (q (q (w 0x47c0a044cf8a92 0x50e08f81428283 0x722435c0dd1301 0x6c40d441c9853e) (w 0x250e23484bc8353 0x2203bc01700ed 0x18fc00446478c8e 0x2632280088c7f)) (q (w 0x68a322c6790345 0x19fc0d146798cf6 0x19ee35683568347 0xd5a33fc6af06ad) (w 0x1ad41ab46ad8d66 0xd5e35b83568d5f 0x133a1eec6c507b9 0x1b7426746b38dbe))) (q (q (w 0x1ad637f85e6899f 0x1a8a2f3c6fd0bcd 0x1be436846a38df2 0x1b1637c86ea8d6f) (w 0x19ea322c6f90c89 0x1be41ee467b8df2 0x197637d865c87bb 0x1b8a347c6fb0d1d)) (q (w 0x1bec31f46d18df6 0x19e637d86788c7f 0x194233fc6fb0cfd 0x1bdc32f46518dee) (w 0x19b637b866c8cbf 0x1a6a33ac6f70ce9 0x1bdc353469b8dee 0x1a76378869c8d4f))))) (q (q (q (q (w 0x2235fc6f10d7d 0x1bc40d140098de2 0x1ab637886ac8347 0x1a7a331c6d90cc5) (w 0x1b64354469f8db2 0x1b0636c86c08d53 0x1b5a366c6d90d99 0x1b6432346d78db2)) (q (w 0x1abe36c86ae8c8f 0x19a2338c6950ce1 0x1a5432946698d2a 0x199634a86648ca7) (w 0x1a2a32ac6950ca9 0xd8400e468b8d2a 0xb3e167801c86c3 0x72165c2cb0039))) (q (q (w 0xb3400e46958f8e 0xb46168801c859b 0x721adc35b0039 0x1e2c00e436786ce) (w 0x1b763e1801c8db3 0x7236fc7bb0039 0x1f2c00e46e38f7a 0x1bc63e6801c8dd7)) (q (w 0x7237bc7bf0039 0x1f0400e46f98f8a 0x1bf63d1801c8df7 0x7237fc70b0039) (w 0x6c1b4401d8e4e 0x1c2e3b183688037 0xda2008c01106d1 0x1df43854017802e)))) (q (q (q (w 0x134e09684d286d3 0xb4234ac77b0d29 0x49435942d1825a 0x133e09284ce8d67) (w 0x1b7236cc75f0db1 0x1d9c36f46dd8eea 0x1b8e3b586e28dbf 0x1bc2375c7830dd5)) (q (w 0x1dbc37b46f18f0e 0x1be63bc86f88def 0x1bf237dc7710df5 0x1c1437f46fd8ec2) (w 0x76390801c8dff 0x1da382c53511e9 0x4dc4d140778016 0x1c9e2aa84f68e17))) (q (q (w 0xac443047638c0a 0x1e2e09b84e68efb 0x4dc3d1c89b0455 0x85c10a88dc8f77) (w 0x8c411681350f7b 0x5c00d87c88f7f 0x9323e0c82b0022 0x166a3e1c2b101ba)) (q (w 0x9023e2c563078a 0x1f2e0a587c7843e 0x15140de83771121 0x1eba3e6c4e109c6) (w 0xae2415c7a5060a 0x17a446c861d03e6 0xf6c183893691eb 0x1f824c0c40f0826)))))))) (q (q (q (q (q (q (q (w 0x9024d1c81d05b6 0xac43a349e18292 0x15ec293885293c7 0x279616984de90a7) (w 0x18524f3c28d1075 0x3343ab49e98916 0x27b622a84bc93d7 0x8f24f7c2d30809)) (q (w 0x6a410e89f18062 0x13842d385fe8353 0xf5c1ea88da93e7 0x27de231896893eb) (w 0x138a4fcc0a901dd 0x26c2d68245025e 0x8b24fdc3fb07ea 0x58c46e49fd916e))) (q (q (w 0x17a430e415d82ba 0xc40e7815493ff 0x18442e0823d047e 0x6a411f4a018c2a) (w 0x31c49b41a9843a 0x281605b86e29407 0x281e075817b04a1 0x12f2504c16113a1)) (q (w 0x9240c14a0b892e 0x86446e4a0d81da 0x6041258139141f 0x48408f817e9423) (w 0x28406886489427 0x285607780ed015a 0x285e06380a101d1 0x285402e80550c91)))) (q (q (q (w 0x86c1264a19942e 0xfd250ec0c71437 0x174c4ff4a1f88ae 0x288e22b8a0a9443) (w 0x284512c0c501d1 0x28a625887c0944f 0x3a2515c5b10499 0xac43ab4a2d819a)) (q (w 0x28c62f68610945f 0x68e14a81a30d21 0xb92519c0090cc1 0x28d626f84e10272) (w 0x3a251bc03505f1 0x19f251cc0c7013a 0xaac1578a0d0c82 0x284c1648289058e))) (q (q (w 0x70c0d146419472 0x28de1c18a369473 0x28ee26681610a09 0x184251ec2b10e95) (w 0x2743234a3f870e 0x19416d83389483 0x29160af824e9487 0x934056815f141d)) (q (w 0x281e50e8a0704a2 0x20cc00880170de1 0x15406580ec948f 0x292e270881c9493) (w 0x47c09284e10ee5 0x280e0688a02949b 0x932470c09b11c1 0x11842614a4f819a))))) (q (q (q (q (w 0x152c300882c94a3 0xbc17c4a538a8a 0x2f40888405070a 0xe162a585fe805f) (w 0x295630185e310f5 0x614273805d05c9 0x29660f182c694af 0x1d3a52dc2190b65)) (q (w 0x17943014a5d892e 0x484020863a94bf 0x28426e80ed0302 0xfdc1fa8061015a) (w 0x19ec36083d5076a 0xe3c2af86e10dce 0x151426184bd06e2 0x236e06588da94c3))) (q (q (w 0x1b0a531c09b01dd 0x8041da4a659432 0x9641224a6594ca 0x3b4020818094cf) (w 0x1b842af4a6980aa 0x6f41b88a6b8cf6 0xf544984a6d8a8a 0xe3c0de8a6d14c2)) (q (w 0x2992530c4c3097a 0x130c25e838f05c2 0x298447b82db149a 0x299602e818094c3) (w 0x6f4535c54514d5 0x29be01384e694db 0xed4538c67b0d71 0x16bc0bb824a94e7)))) (q (q (q (w 0x157a53ac4df09ce 0x19243504a77837a 0x1d2253cc02705ca 0x189c46c4a7b884a) (w 0x3b40bd824e94fb 0x2a0601380ee94ff 0x18fc09c805d09ce 0x16bc53f80c701a2)) (q (w 0x1b4453b8a4d146a 0x2a0e1da86bb0d32 0x33431f86d30949 0x4e453f80c701a2) (w 0x137c2738a4d0b5e 0x2a0c1a7836d06e2 0x2984100832b071e 0x1382542c4bd0986))) (q (q (w 0x189c5104a878a92 0x18741548a749513 0x17a42e9836d06e2 0x29d63f08a830c4e) (w 0x135c31d81230b65 0x2824189894105be 0x1a8c36281f90af2 0x29ac3708445088e)) (q (w 0x22c1c781bd0abe 0x19407680d101de 0x137c16f863e89af 0x21ec25285490da6) (w 0x1a0413d80b48abf 0xb0c00486470cc2 0x604273824905be 0xaac3404a8b8116)))))) (q (q (q (q (q (w 0x5dc09c8a110c8e 0x7f42af83551516 0x33426b8a4d03f2 0x3bc076808b01a2) (w 0x80453a8065075e 0x124c5308225150a 0x135e26184bd071e 0x21ea2afc5af0a09)) (q (w 0x9ec13448db91b6 0x1a0405a82ab0432 0xb7c00486470cc2 0xbfc22484471282) (w 0x344066842110f6 0x3bc076808b0186 0x10943ef8065075e 0x20e42e981f903fa))) (q (q (w 0x20b43c087f107be 0x12f4249838f09ae 0x9a61128a610986 0x135e0ec81d704a1) (w 0x6021c2c5450709 0x1812508c121023e 0x29d62ac8a618376 0x2a162ab82e111ed)) (q (w 0x1a0416d86c10769 0x29541ea827d07ea 0x2a2e1c7838510f6 0x2242546c27d14bd) (w 0xe3c1c28a8b1446 0x167a545ca8d0986 0x140c3bb857b0a4a 0x1a8c362830f0af2)))) (q (q (q (w 0x1941da87650d72 0x1e145268a110aaa 0x2a2c0908007024a 0xe9c53a81f703f2) (w 0x80454284c3071e 0x25045048312800f 0x17fa281c00105be 0x1ae62ab836d12a6)) (q (w 0x180c14685030169 0x3b4448808b0bc6 0xed42bc806501de 0x198c35486c10dea) (w 0xe3c1c286810d06 0x140e54684c30d72 0xb94354c9b10769 0x49450884e300ca))) (q (q (w 0x7e42818003023e 0x1ae41c78a75044a 0x28cc05a40038986 0x1c10080028d8b) (w 0x4bc533400384d2 0xe00184bc84d3 0x27424d8c0430a09 0x3ba519c1db03ae)) (q (w 0x2a4602e8a8f815a 0x27d2549c4cd09c1 0x2a561fb83fb05c2 0xe4c54bc39709fd) (w 0x3bc03282e49533 0x2a6e32486c50d42 0x1922540c05d1501 0x4e407780ed0116))))) (q (q (q (q (w 0x1044d84a9d82fa 0x1a2649b86889363 0x168a54fc36d05c9 0x133426f4aa18af6) (w 0x29be09c8a6e9547 0x1ba431d8a9d14c9 0xd3c1da4a658dc2 0xde45354a9d86a2)) (q (w 0x2a963e684e10336 0x2a9e1ba837909cd 0x2aa6050809d08e5 0x1ac435689370d96) (w 0x28d41f984de9557 0x90c2e08610946b 0x29b61bc8a6c955b 0x2abe22b845b0169))) (q (q (w 0x1922558c3f314f1 0x21ec1ab8aab144a 0xde426f4a258886 0x117c23386c49567) (w 0x243308aaf06ae 0x3bc06380d10c92 0x1b242394ab581da 0x2ac4172809d0d36)) (q (w 0x2ac42714ab787e6 0x3a42d7821b00ca 0x2a9c5348a7f01da 0x2ae618c850e9563) (w 0x26c255dc57b0a4a 0x152451a4abd899a 0x1b445578a770cfe 0xed435d865d0d32)))) (q (q (q (w 0x28d61ef84048cbb 0x110c51285491549 0x29dc2734a25954e 0x1aec34c86d105ca) (w 0x130432e83b50142 0x3a45538a69144a 0x1976076805d00ca 0x1b9c53286cd1551)) (q (w 0xd4455b84e714ee 0x19402e817b0cba 0x2a9c53480ed01d2 0x1b4613b82c28cbb) (w 0xb0c15587530cf9 0x26c49b824504ee 0x3bc06380d1019a 0x4bc0be813901da))) (q (q (w 0x3ba512c1fd03f2 0x9ec0bd8a9b07e6 0x1a0415582c30496 0x139c27085af0a92) (w 0x192432386e914ee 0x299655381fd03f2 0xc4c26089411505 0x1b3423983510886)) (q (w 0x29dc37086e70d46 0x3bc2738161014a 0x1745488a810302 0x2a9c32e80c714ca) (w 0x89412c8a2514d2 0x7e4100800302ea 0x17a42aa860c8cbb 0x1e043c28a4d0c4e))))))) (q (q (q (q (q (q (w 0x197600184550cba 0x2a1a351c55909cd 0x6ec30047818a8a 0x3443624a258ab2) (w 0x2f44f74a4d8116 0x1c7c2718a6587be 0x49608f81250ed2 0x16ca53bc4dd0671)) (q (w 0x1802541c5f909b2 0xed4260495392a6 0x98c5414a87894a 0x191413e82c312a6) (w 0x11941728a8706a6 0x1184234812508b2 0x1faa131c6b708aa 0xea4169867b146a))) (q (q (w 0x1afc13183371282 0x32c02183dd0d3a 0x2d4362865b0cc2 0x3b4077809b0116) (w 0x5f409c820103f2 0x116423282250372 0x11542308469024a 0xf7604586c484c7)) (q (w 0x139a32dc0350595 0x29ec3a346618bfa 0x9f415682c28d3b 0x16bc155824a950f) (w 0x3bc271868102f6 0x1e041ee8a9b0c8e 0x2a6e06381fd03f2 0x139c12485fd0585)))) (q (q (q (w 0x2a6c02e8a810302 0x11941128a691562 0x11542308469024a 0xe001865d04c6) (w 0x2892131c3b30671 0x1f5232ec55911d2 0x23a60768065084a 0x1d3a512c56902a9)) (q (w 0x23a64748a9b819a 0x16ca552c09b0485 0x3bc2678aa987de 0x92c130817b02c2) (w 0x1a0415582190586 0x25ea557c1fd03f2 0x191c5574ab180aa 0x1f9c5488a171562))) (q (q (w 0xc3b9881511d2 0xcd454082e891d3 0x1f5417f8065075e 0x1f9c1ef84250842) (w 0x2abe01281809503 0x204c0778abf82c2 0x2a0432385d500ba 0x2ac43b980c3018e)) (q (w 0x86c02e86469503 0x1a845408a7f01da 0x1dcc40a86830d02 0x2a6c53f4a819562) (w 0x7f40fc8a810432 0x19b40a18a6894ff 0x29a6340867d0c8e 0x1acc2d983d50949))))) (q (q (q (q (w 0x92c13080cd02c2 0xaac10c82c3140e 0x285c50c8a690db6 0x124c1c78a7f1522) (w 0x7e40fe84bd0986 0x281e3b98815044a 0x4400d80170db9 0x29fe2ae85fe9433)) (q (w 0x281a530c1bd14c1 0x188a001c00311d2 0x2f453348e98af6 0x4e402e8184940f) (w 0x26c22887d89503 0x1e040978a67084a 0x1302560c1750fd6 0x1302561c443153a))) (q (q (w 0x11cc1a6836f094a 0x1adc35f86cd1586 0xa5434686910d26 0x31c0bc824e8d27) (w 0x1a5c3238a570436 0x2a0450986450d02 0x4bc50346cd80ca 0x1b343f587810e6a)) (q (w 0x119423485fd0516 0x2ada366c27702ea 0x1a6407486bb1586 0x139c5538a570492) (w 0x284c09981c302fe 0x1a4a34ccab11502 0x1b3456086990c82 0xabc158806500c2)))) (q (q (q (w 0x9dc1128ab1141a 0x1a4e16482c704b6 0x1a662f486270c21 0x139c12483f301d1) (w 0xa5409981c302fe 0x285c55880090d22 0x2a04349846108c6 0xb241638a1304b6)) (q (w 0x145a349c003044a 0x9a2366c5d30af6 0x9a607781850136 0x281e1ef80bd0809) (w 0xb1a32dc1270cb5 0x285e0328a0d941a 0x139a134c17504d1 0x24dc35e4a57825e))) (q (q (w 0x18454a83b50142 0x178c46d4aa780aa 0x3b413b808b0c06 0xe14553826901de) (w 0x2ade1c78a91150a 0x2b061b6837111ed 0x1aec164868f0529 0x2a9c1da81a1033a)) (q (w 0x261c13441a180c2 0x68654882250342 0x18449b86bd0769 0xfdc07783d700aa) (w 0x2adc56081a10152 0x2a4426184bd071e 0x1044fa41a19426 0x3b40c183f50a8a)))))) (q (q (q (q (q (w 0xce456083a911ee 0x61408f80ef015a 0x188a347c06505b6 0xacc16346bd8bc2) (w 0x1a7424b8a72930f 0xe1425e838f00c2 0x19434984c30d72 0x1aa2553c003141a)) (q (w 0x28e2354ca9f06da 0x5fc3c084e703ba 0x129251cc25b1426 0x1a4435b86bf153a) (w 0x28e409982950d1a 0x190214ac25b071e 0x195436144a58f02 0x1c61b98071076a))) (q (q (w 0x112407a80090ccd 0x3a403881050122 0x12940978a670136 0x18435482950512) (w 0x9dc12d826900aa 0x5d411282c9058e 0x12f41c78a811426 0x129451c40098986)) (q (w 0x26c3548a67025e 0x44c13480e900c2 0x89416482c704ee 0x241c78a8102ea) (w 0x1a4c25e84c30006 0x260018a17154e 0x1c62a2854909bd 0x1c72048c0cd049d)))) (q (q (q (w 0x160446c40f58916 0x68634781a0820b 0x2600486930006 0x2a4451382b314d1) (w 0x2054112828b0e9e 0xb24163825b0ee6 0x206c14ac4250fce 0xdce16482770d32)) (q (w 0x124c14a8a891035 0x1f541b98455097a 0xb2413b826900ca 0x2400182c70552) (w 0x2112001c009103a 0x2372004c36d06e2 0x2a1c5488a49144e 0x2372134c1fd03f2))) (q (q (w 0xdc444842958516 0x27d455a83f486e7 0xea41d783350086 0x3b45488a4305b6) (w 0x12dc21e444980ca 0x1012320c003094b 0x19562e184cb13ca 0x1a5c300827d0c89)) (q (w 0x139c27082e50b4e 0x7f40fc805d02fa 0x3bc5378a4c8ccf 0x167c2aa866701da) (w 0x1db411285250af6 0x7dc1f5832b0ff6 0x199e10087110796 0xf7453c813909c5))))) (q (q (q (q (w 0x3b407789b10116 0xe54473468d899a 0x138c4e989d105ca 0x1a3402e817d02f6) (w 0x89433387f9099a 0xfac19587fb0eda 0x14942bd85108ccf 0x2a4c0bf87f902b2)) (q (w 0x17f45338655025e 0x2f433382c904ee 0x11a423284590e5a 0xaa44c1465582ea) (w 0x237c13b85830586 0x195440086990c4e 0x296232ac76f0ffa 0x1a9c377857903f2))) (q (q (w 0x28244e98395061e 0x17443fc8ab102c2 0x23642c188de8ccf 0x140a346c6990c4e) (w 0x12f410081f903fa 0x7744698a668d1f 0x1843968503017a 0x283446a82770516)) (q (w 0x140e34782c9058e 0x12f4249868d1002 0x5d411286670caa 0xcac3b6876f0ffa) (w 0x7f4340465587d6 0x1954401468f83f2 0x195632080030fee 0x1cb4348c2a10d31)))) (q (q (q (w 0x1a4e23084631002 0x124c003868d1001 0x199c34981a1097a 0xcac3fb876f0ffa) (w 0xc32a87e30c82 0x140a320c0031006 0x12f43b68175044a 0x125c3a5450387d6)) (q (w 0x3bc04580a511b6 0x1f4403283af01da 0x19561c787fb0eda 0x15dc2bd8a090ff1) (w 0x1952346c62711b2 0x1cb434686670656 0x130c28188010916 0x190422a84bd0926))) (q (q (w 0x2002281c0030fee 0x68400386670d1a 0x89428187e30892 0x12f424987fb0eda) (w 0xc3fb864108aa 0x1bda001c0031006 0x1ff400d8011002e 0x6861d484c0800f)) (q (w 0x2242224c08b0169 0x170c2874503951a 0x149418c857b0842 0x195603283388c83) (w 0xb0a333c2af058d 0x188a346c27d0556 0x143c0b886938b7a 0x17542bd86cd0c82))))))))) (q (q (q (q (q (q (q (q (w 0xac442846a98632 0x1afe1ef84208d6f 0x184a361c3d507e9 0x28b43ab48458bda) (w 0x236e26684e291a7 0x1aa2473c1610301 0xe5428246a98a4a 0x27960b084cd1412)) (q (w 0x6d2506c6ab061d 0x17b428a850f03de 0x185430885690b7a 0x285e2f6860e9427) (w 0x1d94134c269058d 0x28243eb4a398fb2 0x293646c85770af6 0x1f8252cc01b0dbd))) (q (q (w 0x28e43ef8631149a 0x1940ba899b13c6 0x29361c784bc9473 0x173c2138a390f9d) (w 0x28e603287d50006 0x1234008801714b1 0x28b4054893f113a 0x1f6c2f484b10966)) (q (w 0x242c3ef86310fc2 0x5d44cd84270f9e 0xc51c849300ca 0x266e2bf8516927f) (w 0x6d446f85690c1d 0x289c54889369473 0x4cc3514a499492 0x296600b865a8d47)))) (q (q (q (w 0x1442534c01105f1 0x18ac2bd86190b7a 0x3340764a6f8a46 0x18642de850e9503) (w 0x148c537857b0466 0x2a043a44a6f8c56 0x199e0fc8666953b 0x250254fca0301d9)) (q (w 0x109c54e4aa78626 0x274254ec93f0006 0x2a043a34ab58aee 0x191c3518680956f) (w 0xb6c07780a1015a 0x187c55a88248d47 0x1d6c2e78a6f1442 0xaac15486a312aa))) (q (q (w 0x287a55ac2af0562 0x2ac455a4a1f87aa 0x236c5378776956b 0x1c455a811f0f0a) (w 0x1a8a08fc2db0b9e 0x1a8e3338461151a 0x19f43c2c2190495 0xb6c46d8139153e)) (q (w 0x173c5378750956b 0x7f455a875b1587 0x9440668667058e 0x236c0998ab4958b) (w 0x7e40c14ab585b6 0x130a55acab5158f 0x2b12564c45f075e 0x47e16d8071023e))))) (q (q (q (q (w 0x1a8a562c24901d9 0x2a0456146a39422 0x291e00d8a469587 0x284c44e831d0bd6) (w 0xa8445188330f0e 0x291e4198a469427 0xebc05689f507e9 0x115419c80ef0752)) (q (w 0x1cec41385231426 0x1a8c56189551072 0x57c0b089f90b9e 0x1c416d8a11023e) (w 0x2a7a08fcab705b6 0x275c0db867d151e 0xaa4155881d0c56 0x1dcc40a87750b9e))) (q (q (w 0x1a8c54d82508d47 0x29bc40e46a38cce 0x47c35181611026 0x24fc54e80030b9e) (w 0x1a8e3558aa6823f 0xb6c5088ab1142a 0x285416d86a29427 0x284454f867c8d47)) (q (w 0x28541558ab4942b 0x236c09c81330ea6 0x199c50883a91426 0x124c3a382db0982) (w 0xea43514a118d6e 0x57c0b081210982 0x284454084930e8e 0x1a8c540874e8d47)))) (q (q (q (w 0x18c415088a28d47 0x47c3518a9c9423 0x1894441411f927e 0x155422a88f68d47) (w 0x23de2f486a30c22 0x20ca49fc3b10985 0x8f2509c5530c32 0x284a50ac12b024e)) (q (w 0xbfc2104a138a9e 0x257254dc0c3151f 0x7254ec9fb04ee 0x1c7254fc0bd017e) (w 0x2e41664aa7817a 0x2ade2f185fe956b 0x23ea54fc0b9153d 0x2b0e28a850f03de))) (q (q (w 0xb1a269c55109a5 0x27c411f4acb8562 0x1a8e51f86a293e3 0x47e001842d023d) (w 0x28fe0328a810e95 0x218a566c58104e9 0x1f42567c5670912 0x1d2a568c11f147e)) (q (w 0x9a2569c1610d6e 0x1d2c3fd876d0562 0x47c56884330fc6 0x171c12142698006) (w 0x9a440045c7805a 0x100c1214269823e 0x1a6422685c88edb 0x237c00384d3043a)))))) (q (q (q (q (q (w 0x160c2c0857b1472 0xf2c2d285730ace 0x1ff40fb82010e22 0x17a42e586310ede) (w 0x227e44f898295ab 0x1a8c2e4844d000d 0x237c269821d0d32 0x160c2c0857b1472)) (q (w 0x172c2f48ad5113e 0x200c318876f0ffa 0x47c0018ad104d2 0xe0018ad10a72) (w 0x183c4f88a250479 0x98a08fc5b50b76 0xe4c260426380c6 0x19c409f42698666))) (q (q (w 0x6fc26f835705be 0x27cc30285a70bc6 0xea4134444d8bfe 0xb0c0ec820284d3) (w 0x227e2ac85fd0592 0x254c097827714cd 0xd5c345889f09ce 0x281c169826304d2)) (q (w 0x11643c78723017a 0x1154230846908ca 0x1124076468b8f32 0x112616f833101de) (w 0x28cc2d984450a05 0xaa416182c70bf6 0x133410885c10c46 0x261a2fdc5590926)))) (q (q (q (w 0x21ec281898783f6 0xb22512c38f14e6 0x29d653a8a678516 0x167a568c4970e81) (w 0xc642bd86cd0312 0x3a413b8aa495ab 0x188c06182a90586 0x2b5e2bd85d30c82)) (q (w 0xac456cc4d7058d 0x140e43d8503019a 0x1ddc28184970ea1 0xe1425e84c3071e) (w 0x484091824e8eef 0x2b6e43d8503019a 0xa341088aa70485 0x111452a85b304ee))) (q (q (w 0xe3c56d84970bc6 0x2b761c284bd0986 0x2b72492c9250af1 0x1ae453a8777099a) (w 0xa2c1614adf8986 0x21ec28182b115c3 0x2b8e19780ec8a07 0xabc572ca33058d)) (q (w 0x2a5e1818a9695cf 0x2ba616b855709bd 0x16cc0918a8b0e91 0x2b6c24b85e3088a) (w 0x12f41c786b9070a 0x13345738a750986 0x156426186b90eee 0xe1411283b3089a))))) (q (q (q (q (w 0x130c25e838f0d72 0x9dc2fd8aa49517 0x111452a85ff07ee 0x1f3c28184970bc6) (w 0xe3c54587650fae 0xe1426184bd0d72 0x149c0c68adf0ba6 0x12dc31c80030b1e)) (q (w 0x83c381458f84b2 0x15ec3bb45fb8b3e 0x1dde26183a70bf6 0x16cc27f824715c5) (w 0x15dc3bb89d1099a 0x125c2f184450bf6 0x8942268adb0aaa 0x1ae41d383850006))) (q (q (w 0x130c1d984bd071e 0x125c3a3424794ea 0x91c3b285030eef 0x130c25e86b9071e) (w 0x96425b8639070a 0xac412642478b1e 0x2974281458f819a 0x130c25e83af0752)) (q (w 0x91c40a87730faa 0xe40ef8078848f 0xac408c80ed04a2 0x19fc32b8751019a) (w 0x112426f4039903e 0x1ac4343865f113e 0x119423484610cfe 0x1cd208cc3b308b2)))) (q (q (q (w 0x77e3f5807114ca 0x4fa32bc5270071 0x139c19a828b00be 0x227c22482ff12a6) (w 0x1a1c32f866d0a1e 0x46433f86b10996 0x1164232846908c2 0xbe244fc57b0766)) (q (w 0x227c01c4a5d8706 0x11942e982250cae 0x118423481df08b2 0xe61d984b908aa) (w 0x89401c84cd0231 0x1154230846903be 0x17c02b86c48073 0xac407680e9143a))) (q (q (w 0x130432bc87b019a 0x119400182250072 0x11a40ef812508b2 0x1fa201cc45508c2) (w 0x642092c733140e 0x28d411c8a9f02de 0x17ea11cc5270e92 0x15ec11c85990b2a)) (q (w 0x133454b42398a4e 0x18c11c81250b33 0x12741c9833700a2 0xea413484c105a6) (w 0x115423084690072 0x49618183328073 0x3ca11cc6b70ead 0x45c54380e9011a))))))) (q (q (q (q (q (q (w 0x18e2046c0cd0562 0x91c12c84b70072 0x12e404687468073 0x5a2046c45908d2) (w 0xb1c128803d09ae 0x21ec06682b101da 0x19cc334808d0982 0x1194001867f06ae)) (q (w 0x1302046c7d908b2 0x7c36240f39532 0x3a41288a1d007a 0x45e06682b101da) (w 0x89401c87650e8e 0xe6123846908c2 0x29963b981170e9d 0x91c23084690072))) (q (q (w 0x14f456a4039844a 0x178c2ff85550ea2 0xe9c1c28adb092e 0x130c35c8a75097a) (w 0x2744022830e848f 0x1bd4545c57909fe 0x16cc09186830d56 0x2b9c56d85e3088a)) (q (w 0x2a341c2832b099a 0x279c52a4a9994ea 0x2b561c2873313b2 0x61c2de85c515ad) (w 0xc642bd86cd0a1e 0x204a56bc53d0ba6 0x12f42498ad7048e 0x2a6635c8a98848f)))) (q (q (q (w 0x1574173869f0dcd 0xfdc145802715af 0x11143618a550bfe 0x140c24b8adf8bc6) (w 0x1dcc21287e70012 0xe1419582471532 0x2b52123c4bd0986 0x2b6a56ac8130d72)) (q (w 0x18142f185570ab2 0xe1440989d90c06 0x1a0c0228a0c93b3 0x133457384ff13a2) (w 0x28345738924941b 0xe41238638924b 0x130a123c259096e 0x5941254a0d949a))) (q (q (w 0x59c1274a4d855e 0x1a0433e86471406 0x91e506824695c7 0x2bae27f8167061d) (w 0x19fc37986a51515 0x13fa545c4cd0d5e 0x3cc1c8c391071a 0x1da408b874881e7)) (q (w 0x11842348425044a 0x1e3a01cc039048e 0x140a123c461084a 0x130c25e83af15a2) (w 0x1e643c6868b141a 0x140e00187950eba 0x124c3548a990f2d 0x1e5450684c3097a))))) (q (q (q (q (w 0x18e428182470006 0x1132123c003096e 0xe9c1d985fb0aaa 0x2892226c6b9070a) (w 0x113622687650eee 0x652281c2110b65 0xb1c028815903ee 0x33415880ed04a2)) (q (w 0xe14293857b089a 0x844476444d8d72 0xac42c780e90586 0xcc407745fb819a) (w 0x26c09784e30663 0x16cc108823f047a 0x111413b8751099a 0xe1456d8a550bc6))) (q (q (w 0x29d426186b90bf6 0x1bb42bc468b897a 0x1d9449287d68ebb 0x89453a844d0d16) (w 0x12f42618a8d070a 0x1d3a345c003141a 0x227a345c68b0bf6 0x4bc12047778a4e)) (q (w 0x23b61598ae4913f 0x24961698a070e91 0x1ddc08c84cd0ea1 0x2a2a56dc5d3044a) (w 0xc56d808d15ce 0x77c2fd845908ca 0x1a2c22a84610202 0x2341d4869c811b)))) (q (q (q (w 0x23634584610bf6 0x21ec34e892504d1 0x4040ef808d0982 0x1164232846108aa) (w 0x1184532868b0bf6 0x23608082250d16 0x26ba0efc57b0b3d 0x17142a880e912ae)) (q (w 0x143c061812902da 0xc642bd86410d9a 0xb22345c53d0ba6 0x26be145892583fe) (w 0x28961c78a73144a 0x12f42618a990ea1 0x2456f8a2494cb 0x29943b984250fce))) (q (q (w 0x130c25e84930d16 0xcac50685fb070a 0x8fc4208a048d17 0x5b40b785c512ae) (w 0xc642bd86cd0a1e 0x1fb43b5853d0ba6 0x29cc4d788908d9b 0x6e45494a058722)) (q (w 0x299614585590592 0x2814545c49d0981 0x13344768a871122 0x1b343f4869d14ca) (w 0x10943b487e70fd6 0x1a2c230846508b2 0x138a046c08d0656 0x1a0409786630892)))))) (q (q (q (q (q (w 0xa3438f872b15ba 0x13345738a5513b6 0x29d422686b915aa 0x12f41c78003044a) (w 0x2a341c285fb0986 0x7642f183728893 0x180c30284c314c2 0x283416482c3151a)) (q (w 0x20543b98731051a 0x125c51243738892 0xe1416d87650e8e 0x12f42618a85153a) (w 0x2a4198895c8893 0x1f54398828d0986 0x1cca198c3730892 0xea408c8777099a))) (q (q (w 0x101208cc4690e6a 0x195c13482d3154e 0xf7c08c84c1022e 0x1cd438f87310e56) (w 0x11a423284590e52 0x894198845508c2 0x91c04685d30006 0x45e25b86390072)) (q (w 0x29ea08cca9913b1 0xcc1a543318bf6 0x268404a80c100da 0x17142de86410c46) (w 0x174c2bd83190a1e 0xfac1d389790a7a 0x12f41c78118812b 0x2562618331012a)))) (q (q (q (w 0x118423484250e55 0x1cc44f3874e8183 0x23408b80c1012a 0x12dc31c8039048e) (w 0x2360e0813e8073 0xfea04ac5d31575 0x1442060c2e3015a 0x172c2878117889e)) (q (w 0x91e1d984c08233 0xaee15d81ad0579 0x183215ec39f0651 0xdce2b083318c6a) (w 0xcd21d9c5610c19 0x155426f444985b6 0x12f2227c4cd089b 0x271427a45fb8936))) (q (q (w 0x18ec34b82e68c83 0x198e1f084048caf 0x13ca345c9b31079 0x177a34bc565029e) (w 0x8cc288469d8a46 0x126c26042338a1e 0x1c7e26884f28d9b 0x18ac3b2c52f0bbd)) (q (w 0x147426884f08ed3 0x1dde05b86d88ee7 0x1d92476c42d0f19 0xb6c4b449a18c62) (w 0x1474268823292d3 0x14742ef49b38b9a 0x34c32449d98b9a 0x1ac41ab89810192))))) (q (q (q (q (w 0x158443989a093b7 0x28162e589fe90e7 0x1852512c2db09c5 0x2ec3bb4a5588fe) (w 0x116424a84bc8eef 0xa2c53082c894cb 0x28740b28a0e94eb 0xfda507c251049a)) (q (w 0x92a53dc443088a 0x27e2090c1210246 0x2a4074412380ca 0x2a6605380e893f3) (w 0x90a54ec5830c3d 0xf342644aa78296 0x143a56ac6351577 0x2b6e2e88587062a))) (q (q (w 0x2b762e8857b0c31 0x296a56fc2870585 0x84c2d9426184c2 0x2ae62ea8ab894b7) (w 0x1604572c4af0c3d 0x2bbe0e7815295db 0x184a578c4ef0809 0x17a445e4af38916)) (q (w 0x2bde26888c895eb 0x2be622a85670c19 0x22f2434c21310d1 0x2bc42a4afb8c66) (w 0x22d614288b495fb 0x84c5274aff8426 0x28163128a04949f 0x642580c2b115bd)))) (q (q (q (w 0xbda581c051041e 0x17345374b059146 0x2c1e11b84f294df 0xbbc2784b098c1e) (w 0x2c360b0886a9617 0x285a587c09b0459 0x79c2d04a178ac2 0x2c4e26884f49623)) (q (w 0x114a58ac4a71161 0x187a229c4a90bde 0x145a58bc39b073a 0x181258cc5d50632) (w 0x1cc0434b1b850e 0xa844474087878e 0x17a415089bc878f 0x2c7e09784f8963b))) (q (q (w 0xb0a590c5850b39 0x16042d14b238552 0x2c5e58b85a0964b 0x13c2593c2771075) (w 0x2bbe2e184f515de 0x1832594c635111d 0x2cae2f485610c4e 0x177a596c1e10af1)) (q (w 0xa1c3dd4b2f8c56 0x11fc31488629663 0x2cd629189669667 0x186259bc2a91275) (w 0x12bc0824b39895a 0x2cee1508242820b 0x2b32200c40109e9 0x2b363178359077a)))))))) (q (q (q (q (q (q (q (w 0x1b8a59ec85d049d 0x1fb400b80110036 0x1214039810c967f 0x52c10e823c80e7) (w 0x5b41038194821b 0x2d0e2e8850e9683 0x2d162bd85d10a2d 0x72c5a3c03502a5)) (q (w 0x16f42798b4989e2 0x18c42b0888f0c1a 0x6d415188449697 0x28c0598648908b) (w 0x2d3e230895c969b 0x192e1f180b90c95 0x2c5623a83e51629 0x2d461dc83c1002d))) (q (q (w 0x3545a9c85d0499 0x74413581b496ab 0x8b25abc6110c1a 0xa4430147bd8f7a) (w 0x8ac0e0860496b3 0x1142084b5b8522 0x11425aec0df049e 0x2fc4f04b5f8136)) (q (w 0x2d86249840e93c3 0x2525b1c55509c1 0x1840774b6589a2 0x2da62b3888296cf) (w 0x190a5b5c0d51085 0x5d412c4b6d829e 0x15ec2e8898296df 0x484158873c96e3)))) (q (q (q (w 0x1cf61d384c08243 0x187a5b9c00b05f1 0x14ec5974b758926 0x2de61c182f696ef) (w 0x2dee2e5862d0bbd 0x10124cdc16d1335 0x15ec08c4b7d85de 0x2e0613b88aa96ff)) (q (w 0x2432465c2771195 0x16fc2024b83860a 0x11ce1b78472970b 0x2dfa34ec62b0d39) (w 0x11542614b7f8a46 0x16941ce8222970f 0xd417b42238b3a 0x159c1e285a4873b))) (q (q (w 0x2dc63138b709713 0x8ca34ec5d10d39 0x18c443942338b9a 0x2c763138b1c90e7) (w 0x1ca5a0c5271681 0x149c4cd40738236 0x2a162358a849337 0x2b32351c5e90d45)) (q (w 0x6e432e4acd86ca 0x23a62e888e88cbb 0x145a47bc62511ed 0x1da2289c5130b6e) (w 0x189435145178b96 0x1da61b78ac08d47 0x1ae2560c52f1695 0x11ac00446b986de))))) (q (q (q (q (w 0x1e7403787168013 0x1e7403587c880df 0x2e2e09b888a9697 0x115e22b845f06ad) (w 0x2902479c4cd11e5 0xf1a520c121014a 0x16fc57843c7890e 0x122c3088615155a)) (q (w 0x2962578c0bd0542 0x168c2c28a598036 0xbe40c6818b0682 0x6d401a838302aa) (w 0x49c0e78405047e 0x16fc2e085ed0bd6 0x227455686150aa6 0x2e3624580bd0542))) (q (q (w 0x96c04589b111b9 0x5fc117822b03b2 0x58410988f1049e 0x6ec11548dd8242) (w 0x58410988dd02fe 0x237400f822e91bb 0x13340b081810426 0x1bbc2bc48dd826e)) (q (w 0x2e4609e822e971f 0x6025c9c3d31261 0x195a5cac16300aa 0x18a446c46578242) (w 0x2aee3178aba972f 0x3fa106c20d0b49 0xb40aa810f001a 0x17ac23e889c805b)))) (q (q (q (w 0x43e29d896681ff 0xe725ccc3830c29 0x2e762798b9b8702 0x2e7e2b0887309e2) (w 0x24c41fc8b4d08ad 0x3242084ba18242 0x2e961828ba387b6 0x2e9e26483c90875)) (q (w 0x1a2609086890405 0x2ea612d825d0495 0x764477c8ef0a01 0xc1427f4bab83b6) (w 0x3540754bad899a 0x286640b8a18975f 0xa7e2b4829f0c29 0x2ec623a84831431))) (q (q (w 0x160c0e88b5713ad 0x159c50c84a911b2 0x4145d888870c1a 0x7462f48775102e) (w 0x3bc076808b14f1 0x3242074a798242 0x2ece36984a29763 0x2fc55a4bb58cfe)) (q (w 0x36410d824e956b 0x11ac49a83f4976f 0x180c0138294926b 0xa5609083f707ea) (w 0x2cf25dcc1b90285 0xbe42024bbb81aa 0x1d6c24d8802977b 0x1c042348718977f)))))) (q (q (q (q (q (w 0x2f0631288d88e03 0x2f0e2e984ad0841 0x2f161e284850991 0x180a5e3c0af0e15) (w 0x127c2074bc98516 0x1aac1884bcb819e 0xfc0568649179b 0x48451380ed01d2)) (q (w 0x2f3e06783d312de 0x1012424c2151091 0xdbc25e4bd18b86 0x4843df436f8982) (w 0x576090815c8f7f 0x18ea3e6c1210f99 0x48431f463b8242 0x27d609089f48c7f))) (q (q (w 0x24da324c1210c91 0x48432349378242 0x1a0609086808c8f 0x19f2341c1210d05) (w 0x484322467d8242 0x19e609086788c8b 0x2a524c0c1211301 0x4844484a958242)) (q (w 0x1a3e090868e9123 0x29220d1c1210345 0x4845554a498242 0x1b1609086c49557) (w 0x280a1eec12107b9 0x4845714a038242 0x283e0908a0e95c7 0x1ef24edc12113b5)))) (q (q (q (w 0x4845a647bd8242 0x7dc1d385a48243 0x2f4e1d48890969b 0x2f56323867702d1) (w 0x1f443fb8af70ff1 0x2f5e323868095ef 0x2f6653981ff1121 0x1e425edc1370455)) (q (w 0x167a5eec7f7026e 0x19325efc1cf038a 0x19ba326c0670c76 0x2f025f0c1410c8e) (w 0x17344134be38b96 0x5c37d4be58b96 0x2f9e405801b0022 0x2fa62b383c30b35))) (q (q (w 0x1a3a5f5c64906ad 0x2fb616182c90556 0x2fbe1d483010665 0x2e625f8c5610b49) (w 0x17ac2474b998702 0x25225f9c60f0c2a 0x33c07449498252 0x840dc87bc97eb)) (q (w 0x3a4077823101a6 0x2fe609d822a97ef 0x17540b783210a29 0x126424a86b097f7) (w 0x2ffe16a8bea97fb 0x300610980d50499 0x300e2a685530c1d 0x1442602c04b0645))))) (q (q (q (q (w 0x4dc0c24c078a36 0x302e0b088f09813 0x2c2a428c16110a1 0x2eea585c5510a9a) (w 0x5840c14c0d82c2 0x30462e8861a981f 0x2f32609c0030f65 0xbfc4c74bcd8c92)) (q (w 0x3056288850f02b2 0x153c2a88ab90ffa 0x13cc5a384f09573 0x306613b8242982f) (w 0x2faa60dc9210ea9 0x22142794c1d871e 0x15340d981af102e 0x28ac4b741af8aa2))) (q (q (w 0x2b2c3aa41b381aa 0x101260fc1f7110b 0xac43aa49bb9376 0x308e11483fa9843) (w 0x942612c2af1121 0x1382613c9d30816 0x2ce2614c1bf0386 0x2ce62a785530ba6)) (q (w 0x303a615c28b1121 0xb6c4794c0f80ca 0x1a2e182868a985b 0x26e618680df1371) (w 0x186a617c1bf0591 0x19b433e4b37966e 0x178c22e85fe9863 0x5842af824a9867)))) (q (q (q (w 0x5846138c0c8abf 0x19431e87b2981b 0x1940c24c358006 0x30e634186f4986f) (w 0x273261dc04f0649 0x8a41644c3d81aa 0x153c60f859c987f 0x3106419862b0a9a)) (q (w 0xfd2621c28711c9 0x2bc4fe4c4587a6 0x310429d879a988f 0x28ee1828a3a9893) (w 0x20844da8c490ffa 0x310429788170a46 0x101c61a89b49897 0x312c21387ed1892))) (q (q (w 0x202a4dacc410a5e 0x26d662589b50856 0x1ff261ac2db07f1 0x18c59c8337060a) (w 0xd941af8715079e 0x30021afc7db074e 0x27c57143658552 0xd1c2ce43cf8156)) (q (w 0x307c2a6854f0b42 0x2ce606380e8868f 0x3106271808d09bd 0x10f2624c2150455) (w 0xaa43118c4b8ba6 0x153c2a982870586 0x1ff2626c9b50656 0xe62fb89b50072))))))) (q (q (q (q (q (q (w 0x135401c84070879 0x31343d9832b035e 0x17dc31c84c10926 0xf720d7c9b5096e) (w 0xce4627c309004e 0x19449680ed01de 0x11a462681af0f36 0x1304261849308c2)) (q (w 0x15342a7859f074e 0x17dc25b8639183e 0x1a8417441af936a 0x30841614c4d8c92) (w 0x299433f4c51850e 0x2eb40f085790dda 0x2ba4079803913aa 0x150c2998817099a))) (q (q (w 0x11a462740398f66 0x130c496833908c2 0x2afc05a4c4f80ca 0x118423486b10cbe) (w 0x29fa32fc54308b2 0x224434185e30dd2 0x188c15482c703f2 0x12f453a8a8d0926)) (q (w 0x153c2a985d30cbe 0x3543fe465f8a86 0x313c1d783a90cbe 0x135407680ef0116) (w 0xe43cd854100ca 0xcac27d81af18a2 0x26d42fb84b70c72 0x56435b87548073)))) (q (q (q (w 0x15442a785270a22 0xbfc49641af8ba2 0x153c2cf8b43074e 0x197e60f85510a9a) (w 0xa1c46b82490585 0xa55fc06501da 0x2afc3d9c7b31836 0x19432f851b102e)) (q (w 0xe441081af0f36 0x26d42fb84b70c72 0x2bc16d89fc8073 0x197632e8bd6835f) (w 0x1b0a32fc66f027d 0x306e16d8abf88ba 0x612370c6450dc1 0xeda627c13303fa))) (q (q (w 0x18bc4194a7194e2 0xe601c8c519016 0x138c26f809f0119 0x7c02982e50c92) (w 0x1ff406a80ed01d2 0x1ac4337869b084a 0x133407986af06ae 0x11943f68b0b102e)) (q (w 0x150c261845908c2 0x174455c408d8fb6 0x18e438a808d1042 0xe9c1e483cb1016) (w 0x153c0ba853d0b3e 0x26d42fb8c1f0a9a 0x1b343aa408d8fb6 0x1fb421287fd05cb))))) (q (q (q (q (w 0x1b363ed84c308c2 0x2af42fa8a7911e5 0x1d5640b87b301da 0x180c24a82871825) (w 0x29cc2f18459097a 0x1ae4079875500c2 0x167c2988817099a 0x150c2a786cd074e)) (q (w 0x1ae63ed8c1f0a9a 0x167c3fe83a705c9 0x1ae44108525012a 0x15342a784b70c72) (w 0x26d42fb8c1f0aa2 0x236046879b0fb6 0x4e609c82e309c5 0x58e0b1830d13a5))) (q (q (w 0xe601c808d18a1 0x2212046c3470fb5 0x16841e687150402 0xb9660f854d0a9e) (w 0x116423283930d61 0xb9440584c30982 0x10c0458027126e 0x19419c80ed01de)) (q (w 0xe9c2a1808d125a 0x307c2a6854f0b42 0xf341af8832811b 0x1e6c29388210a7a) (w 0x307c2ce85a1011a 0x284a172c54d0a9e 0x130424988331896 0x1e6c29e82e51016)))) (q (q (q (w 0x16742d083a7011a 0x307c2a6854f0072 0xdd42614039936a 0x20ca046c3af0672) (w 0xe4172c82f0c4e 0x30844758c02868f 0x20bc1e687150402 0xd1c2d0879b0072)) (q (w 0xd7e60f854d0a9e 0x202c26184550c19 0x16841d3835f0a87 0x15342a78553068e) (w 0xd1e01c882f183e 0x17c02b863f0d0d 0x108c3fe435f8406 0xcdc16d83050fda))) (q (q (w 0xf3438a80630672 0x208440b8543074e 0x149c29983a70fb6 0xb942ce85a10a7a) (w 0x154c01c882f068e 0xe660f854d0a9e 0xb9633e815f126d 0xd1e06480d30c91)) (q (w 0x150e2f282810c01 0x24722a6c2a90c3d 0x153e06a803f007a 0x19ca078c26501e1) (w 0x15460b482658cf2 0x14022a9c3d31269 0x21743e146b98b4e 0x1c5624d86cd81ba)))))) (q (q (q (q (q (w 0x24fa3aac4951121 0xaa45ba479b88ca 0xb040bb88f08f67 0x1f6e0b389b88583) (w 0x1fb60ee81e30a01 0x1ff649882db10fd 0x202e154815911e1 0x3aa40bc1570321)) (q (w 0x60a410c05501a6 0x18a44ff482f808a 0x5fc61781429067 0x21fe18684108287) (w 0x1b0a442c3470c92 0x1a841ab82e70886 0x23ae31a88bc8d87 0x24761708ab307e9))) (q (q (w 0x24fe31a848712c5 0x93c2d785790a01 0x35444281610dea 0x1ab4365847092c7) (w 0x29ec36784708d5b 0xdd4208840d068e 0x1b2e1e983f707f2 0x26d61a583c90871)) (q (w 0x1d024dcc35108e1 0x1544174a1397ea 0x20be1a386490822 0x34c53cc05501d9) (w 0x1c42218aaa9567 0xb6c49883070ed2 0xe4c05683d31486 0x2c2e06787409573)))) (q (q (q (w 0x1aac1ab8c1b0621 0x300e44387a096eb 0x2dd2609c2a1090e 0x15643004b758c92) (w 0x30864908740983f 0x28245db854717d5 0x1e0433f4c2f82c2 0xc445db86a502f2)) (q (w 0xb8c2a78c2f179a 0x2ebc53d837505b6 0x25bc1c983f707f2 0x30be06a884307a6) (w 0x282449b82af171d 0x2dd20b1c163181a 0xb6c55c876900e2 0x2b41c98bcd1486))) (q (q (w 0x58c5588ab98142 0xe4c61780ad0142 0x35442183d312de 0x2dd61578a0e82c7) (w 0x8643cf82951792 0x111c3c985b31826 0x24dc1ab8bfd0886 0x13341868885123a)) (q (w 0x210c1e9896f0726 0x1c8c05080ad01aa 0x58c3cc88550152 0x2a14609879e971f) (w 0x110c22b83570f26 0xe4c3248bcd1262 0x35442183d312de 0x2a439180a1015a))))) (q (q (q (q (w 0x2e3c0b1879910aa 0xc1c5e78740981b 0xe4c0b18b8f181a 0xf4c06a896f1086) (w 0x1b1c1c9867a82c7 0xdd453d84710d96 0x11c61e983f707f2 0x1264074834708ad)) (q (w 0x602365c3d307ee 0x34c02a8411008a 0xf1e31a83c6971f 0x1802606c81d1022) (w 0x2ee45c74c138bca 0x20be338882f0c92 0x128a5c7c4fd0b65 0x20bc36d84110726))) (q (q (w 0x215405680a101aa 0x110c1e9822502c6 0x258c5e64c2f96d6 0x12e4558819f0caa) (w 0x20bc1f98c2f08ae 0x58c42a80ad0142 0x3542088393044a 0x4524b1cb6b07a6)) (q (w 0x1e415682c304be 0x2f3203cc1f90d1e 0xac4558806510a2 0xe4c4b181159242) (w 0x28406a8b6b0822 0x97e1e98855015a 0x864347889f0309 0x1acc32385b30422)))) (q (w 0x1b0c0328305060e 0x128c1aa834f088e 0xe4c04d85d704b2 0x20bc36d8b6b0822) (w 0x215405680a101aa 0x1ace1e9822502c6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,981902380337037398),(4,68725181653069),(8,1053962173398220933),(9,1753239),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,37887460549781589250162963966414004372),(23,4624934147632914851794182187778205),(28,235),(55,9150490359409638965264),(56,7181475908),(57,8301958157414907936913),(59,38884340957047103400135936313234882695),(60,67131490300198101722605409701690736646),(61,77380661420844622678540462),(67,7563957791726800871560),(70,53331481927688),(72,3355754527),(74,1148544913740849353),(96,55531511914501),(113,9076870068535266418886),(114,68722228437009),(120,10404369016175280226331),(121,56631426293839),(122,1139532216054038556),(124,9224371956933029240979),(127,1153060607526084765),(130,9445881522749001441487),(134,8449455565305607004329),(135,1139547611432681641),(138,26297014588471798852108292),(139,75264709141079201391853767),(140,9408961004756541432034),(143,633901773785923822537653264552),(144,1842018980395655174),(145,46734143463453),(146,463914747386470468),(156,454917444138770437),(159,10773132750418941878276),(160,10773348923201055662084),(161,88255274414896243317981188),(169,810742502202318980),(170,1026915284316102788),(171,1026919682631049348),(174,262474420308376188456381071364),(177,815243898309501013),(180,10847144907794660253702),(184,105014636109975),(185,126455515504774),(208,53332622827593),(209,307041168527758110209454997532),(212,8412562077158187901096),(215,454910296508039221),(217,5839044670),(228,9445872477612233072813),(230,102266662445202),(232,77380661434359820010135652),(239,9408902454662783434928),(262,9445795942808658747537),(273,77380624464302782478155950),(281,9187550532977523703905),(284,16643981350),(291,53332622778385),(303,6678478010553385787433),(304,53881573187643),(305,53331213451281),(306,1328620168083259436),(308,53331616145476),(312,1157562007659970644),(314,633901471222454571343560704204),(330,20771662150582052776581281220162371590),(335,1153060607593193645),(337,9335106447525364908189),(349,2080959),(350,1035950524204638342),(352,279256165802909733),(357,887298196832829572),(358,896305396087570564),(359,950348591616016516),(360,124804368744580),(370,262460819450183666109136388100),(379,954875284611965060),(380,1026932878649892996),(381,1026937276696404100),(382,1026937276964839556),(401,963883583378350214),(402,1035941177416278150),(403,1035945575462789254),(404,1035945575865442438),(408,1139548160517742812),(414,138546787311639),(419,224855966539780),(427,1837526928123871308),(429,923326993851793540),(431,180754056774254434498985984009),(432,932334193106534532),(434,12818505781),(435,986377388634980484),(436,119860593524899),(439,6510329933),(441,1139548160047980764),(447,1153052362061488304),(450,8389484636),(456,56631426162767),(462,954875284611965093),(473,1153060609606852828),(483,1139536614907093149),(487,262474420308416725801299705877),(494,25389360799404313821626372),(499,436895898602676292),(512,8560320698775009263765),(522,563009333223538710),(526,2751643665),(548,454910296508121096),(550,130298906689604),(551,130299040931908),(552,4899282964),(553,9408852908469007302810),(555,15053020599040051159118),(568,2515281263158860577172741486182404),(569,105181121517887267174752284),(594,136353804779617),(615,222108194734179),(617,15436906723),(619,3288719382),(641,98414478770258),(644,90713736257556),(645,46732801359908),(646,123151745196070),(649,1071984270166769830),(651,140204444524728),(673,68726724976693),(678,1153061708313116735),(679,5838544903),(680,262474118076930293647676858374),(681,563017029469773901),(686,1639370194458083372),(687,56629546958889),(696,5704687647),(697,9335174028461703037104),(698,633901471222454571343560442028),(700,201218077605934),(710,126456656355462),(711,409631),(713,68725651447861),(716,463926293332353097),(739,68916557090809215412502669),(755,1819522427433730106),(761,9076816018191502762162),(762,68725986992181),(765,53332488675359),(783,1153061708313116862),(784,1026937276696404133),(797,213856219611140),(798,5704687624),(799,216055242866692),(800,70126147029240945290018964),(801,9335097462319832473764),(802,1751958533056086060),(803,222652312633348),(804,224851335888900),(805,959366236768223379),(806,21762140573662811898560516),(808,3252489),(809,3350793),(810,43985364615209),(811,30225949719762040749342724),(813,108312969494662),(814,2535563674272304291895293711007748),(815,14905203422929881440260),(816,4612140933121606918180),(817,990912328840544404),(818,3350805),(819,385065),(820,3350811),(822,3252517),(824,3350821),(826,3252519),(828,1769972931565568044),(829,1751958535203831884),(830,1783483730447679532),(831,1769972933713313868),(832,1819512527466643500),(833,1842030525603495980),(836,121332028120386467543837097988),(837,463922444504735782),(838,1024059),(839,1819512527466668073),(840,1148557007965823133),(841,9408947493957323702462),(842,80273342496875),(843,1044961022799421613),(844,140204712886460),(845,3252549),(846,140204444541112),(847,3318085),(849,1148557009912176828),(851,3252551),(852,9408879931166014644392),(854,307041169819187842248950251548),(855,1824016129241759820),(856,1783483732595425356),(857,448185073570275933175220084766),(858,1837536825943212090),(859,311327),(860,67627347927078),(862,9408947493956987895931),(863,9076798001594171441302),(864,3318097),(866,25389360799403214108672004),(869,32040113316027771843149828),(870,6308945951),(872,1548350),(875,3318111),(876,756685010740740136),(878,1026900988382969956),(879,900800198816596040),(880,1643872141999194156),(881,954843394345042004),(885,1134987379439861884),(888,139647775719556),(891,963850593599782998),(892,1035908187637710950),(893,1008886589873487968),(894,810728206269186100),(895,657604719426961424),(896,9297861653862831333392),(898,77682671420237203461447816),(901,486444288650321940),(902,109960826789897),(906,6510272543),(911,1062977070912282788),(914,98966516178965),(915,1031448572636463213),(926,14026547294),(930,80273342496798),(938,2150175607069896729350563697115180),(942,215511728767022),(945,69219341984054532276715580),(946,1153058410315161784),(948,55531042119757),(950,66801010733996155004666020),(953,1121526065091354820),(955,6678478045741919027240),(958,5838905375),(960,7181475876),(962,4161232934),(965,486444289657053225),(973,68725986926609),(977,454900949786730532),(985,1153061708312076351),(989,454900949786730537),(990,262461424171356899302904479748),(991,262461424171356899304313880582),(992,1117012568181407864),(993,5838880799),(994,9445804950009323200717),(995,828761848245551251),(996,1116972980930379896),(997,8449437547607555735699),(998,250093509938992619872183500836),(1005,6912925703),(1014,56631426015279),(1022,454914145604149284),(1029,12819161141),(1035,4706083583113257583045430704406660),(1040,47831507435527),(1045,8486403092793753395252),(1047,1012665178491034223181811564548),(1049,9408979023552627589310),(1053,491551),(1054,463922444504809545),(1055,92368641007625),(1056,6936804533563372576901),(1057,51682885672982),(1058,626468995135826796303411855517),(1059,53332152991775),(1060,46733271195701),(1061,5704745013),(1062,463918595274473480),(1063,463922444504735766),(1064,56629009915935),(1065,1148544910586355878),(1066,712724),(1067,1153061708313116883),(1068,4899127313),(1069,8254898198),(1070,51682885394454),(1071,4161183766),(1072,47832916992031),(1073,1153061709319864540),(1074,50583374045204),(1075,47834460635167),(1076,434205),(1077,5838782495),(1078,1148557009912430812),(1079,1067452076055625780),(1080,1067469668241670228),(1081,1139547610292125880),(1082,60480052568134),(1083,1153061709319807196),(1084,9445723850024610988072),(1085,32040039506532928642973726),(1086,1153061709319733436),(1087,463918595878076423),(1088,1139538264443338948),(1089,1153061709319864508),(1090,15089900570890291265540),(1091,1148557008301686972),(1092,1112492474403037332),(1093,3557064724),(1094,16712130646),(1095,1153060608197492924),(1096,32039854985043497118449708),(1097,9408915966558156980386),(1098,1148549309102653602),(1099,846777897163399315),(1100,959370087072440467),(1101,55529901023268),(1102,9445872513898734067869),(1104,1153060607593390268),(1105,1153060606586618013),(1106,1148557009912398008),(1107,9445854497302006636713),(1108,1044936279962443912),(1109,1153060607593250925),(1110,47834460618772),(1111,9445872507302470000848),(1112,9335052421375286984858),(1113,1153060609606516829),(1114,46732801359901),(1115,46733808001044),(1116,1148557008301629628),(1117,70126220762169645747732615),(1118,9445872513899069612189),(1119,4026966036),(1120,3557081110),(1121,1450044),(1122,68727664902197),(1123,14227767359),(1124,8560320698775009566884),(1125,103913848479780),(1126,563000534983155732),(1127,45633759518740),(1128,50583239688245),(1129,16643981332),(1130,8389001245),(1131,454892702174330888),(1132,9445881522749001547998),(1133,56631627382820),(1134,477438192128532521),(1135,9335106447525834768546),(1136,959382182504931349),(1137,130300517498933),(1138,4026966052),(1139,56627600588808),(1140,1148555359436914878),(1141,1139548159779184797),(1142,1121514515990118440),(1143,60480052248614),(1144,4161183782),(1145,463926291520200745),(1146,9445881522749001416890),(1147,77078356174433575007592516),(1148,9076816018191838306482),(1149,95668787273862),(1150,109413085282471),(1151,9335160511064878760114),(1152,414377900465627165),(1153,1044961022799618212),(1154,8389304373),(1155,8389042196),(1156,50583239802933),(1157,68725987065941),(1158,6308945990),(1159,8412616116498780954676),(1160,1148555905367113890),(1161,5839167517),(1162,1153052362061512877),(1163,8389042224),(1164,15033172031),(1165,1122326),(1166,454917444139106381),(1167,8560320698775009263749),(1168,5838725128),(1169,47833655091231),(1170,4026900497),(1171,17046364168),(1172,139651399213097),(1173,139654688596052),(1174,43985364631593),(1175,1237000),(1176,454914145604223049),(1177,14026547292),(1178,563017029335531597),(1179,218254266122244),(1180,454914145604149268),(1181,1450046),(1182,108308070047764),(1183,9335065910730000933012),(1184,40136872591401),(1185,68725987065885),(1186,40135395975206),(1187,454914145604149301),(1188,8634116660276118233255),(1189,5704687652),(1190,563009333223923732),(1191,53332488560657),(1192,68726725247027),(1193,563009333827764284),(1194,17249017980),(1195,8633927506343123763357),(1196,1143993476699529289),(1197,68725651431484),(1198,563000536661000252),(1199,1122324),(1200,1139538264443338916),(1202,12819218605),(1203,1139547611433074872),(1204,454914145604149277),(1205,436895898602283028),(1206,16912449599),(1207,5839142982),(1208,563000536660680724),(1209,53332622876701),(1210,5839167558),(1211,108308070047826),(1212,14966071388),(1213,65543),(1214,139644487000134),(1215,1220630),(1216,14647138180724011745284),(1217,9445881522749001547966),(1218,1753111),(1219,3154370577),(1220,14227767319),(1221,3556835333),(1222,3557081119),(1223,5839044646),(1224,1134975282328625239),(1225,4899282966),(1226,3556950035),(1227,1134975281657356329),(1228,3557007368),(1229,1108012515215138985),(1230,454903698095939622),(1231,4026867729),(1232,1139547611433050296),(1233,1144039663100141637),(1234,1040454673453670599),(1235,495452589698629654),(1236,562996688168656916),(1237,136904701649080),(1238,454910296507842580),(1239,8388976657),(1240,56631425687559),(1241,1121527164602982497),(1242,614088385079247602024996962440),(1243,68915412937760300121620500),(1244,105181121531399714988720156),(1245,66498779337617297264885796),(1246,1153060609606852796),(1247,463918595878494230),(1248,9445881518900173889726),(1249,1022420481855627428),(1250,1022418282630906004),(1251,8781690634858913120422),(1252,9408911461862038323366),(1253,1040457422433992870),(1254,463918596079820822),(1255,1135011021691650204),(1256,60480052568102),(1257,56631627399206),(1258,463926292795432998),(1259,77380661402821425928437922),(1260,1153058409308528824),(1261,262471701406067351385574809604),(1262,262473514794756239832910438404),(1263,77380587570812985120686244),(1264,7859141737249454235781),(1265,13422362687),(1266,56631627472937),(1267,8388861981),(1268,9445872506201682968733),(1269,16643981335),(1270,14831853662),(1271,990909030103941189),(1272,846777897163571333),(1273,563009333827960868),(1274,32039670540121858879045636),(1275,53332018757661),(1276,5704491030),(1277,56826302738913760392159300),(1278,382843355748802580),(1279,9445881522749001416894),(1280,633901773084911518939671339176),(1281,26642407428),(1282,1148557009912316094),(1283,8117535783463230546077),(1284,60480052568105),(1285,53332488708127),(1286,6510313551),(1287,32040334528314224926572548),(1288,1139547608681193629),(1289,92364815532052),(1290,103366442524835),(1291,1153060608197230779),(1292,1026940575633997924),(1293,4160929811),(1294,507923),(1295,53332421550148),(1296,9445881522747390746814),(1297,53332421550111),(1298,454917444139032612),(1299,5704507411),(1300,77078171589914098054824056),(1301,5570543638),(1302,253972),(1303,16643981375),(1304,1153060607593251003),(1305,56631627227183),(1306,990910129817288852),(1307,1067478469435760805),(1308,633901773896631307477961785506),(1309,463926292795433001),(1310,14362001471),(1311,117653516132393),(1312,222653050953734),(1313,454910296977907753),(1314,27490542338055),(1315,139652608147660),(1316,218258762702879),(1317,1144039656926232612),(1318,6912622639),(1319,4161183775),(1320,68725986992208),(1321,16912310332),(1322,9445872506202488479932),(1323,90716957876292),(1324,8634058124478226407589),(1325,67076786634805),(1326,1067478469435760772),(1327,68725651243067),(1328,68725651152941),(1329,1220616),(1330,68725987041367),(1331,8389001261),(1332,70730573144651400432124101),(1333,4575283472122610548780),(1334,4575283473772683313201),(1335,1148554809681100897),(1336,32040076400018327283007504),(1337,32039854998555396720361488),(1338,8389361709),(1339,4021845115616411033608),(1340,2751643655),(1341,52232909922324),(1342,1148557009711120606),(1343,110016861820443818581393452),(1344,253960),(1345,37782953708079925550268453),(1346,68726255427661),(1347,8389091359),(1348,1148557008100319422),(1349,53331683303455),(1350,8389361723),(1351,9076798001593969721415),(1352,5704589317),(1353,59380540940324),(1354,262473817100029646078455365636),(1355,463924644064911433),(1356,3557007382),(1357,9076798001593969074199),(1358,1153061707239112879),(1359,959366236432547868),(1360,9445881511203122577584),(1361,59380540940356),(1362,846776247694688277),(1363,8449455562006669369492),(1364,4501446957881608257557),(1365,2515281262251981704483687591100420),(1366,77380587498732848476881044),(1367,184668476852469765),(1368,335879),(1369,5838807047),(1370,7859209291242790887558),(1371,68726725247067),(1372,2069055872175604362219421356433414),(1373,9408852909568585629841),(1374,56631627014151),(1375,68725584339012),(1376,9335174023513095176360),(1377,74357498236005667501834374),(1378,4228177928),(1379,25841275027464),(1380,53332018831433),(1381,393247),(1382,9408974512256620175567),(1383,1153061709319676109),(1384,756658070088278056),(1385,117654657089577),(1386,9335065933273747423377),(1387,32946918275626545650696196),(1388,4161134614),(1389,9408884439714182586569),(1390,1153061709118496990),(1391,8389115957),(1392,8389115949),(1393,262474420308403212803259908100),(1394,9445881514501254799550),(1395,6913040431),(1396,563005485335814217),(1397,807170154874578020768418431015),(1398,1153061707440578750),(1399,70126147096801536703266948),(1400,9445872502353392214173),(1401,9335178530960543547549),(1402,9445881522747591794845),(1403,574468863618817452035002777672),(1404,1153060609606656093),(1405,9335178538108174377117),(1406,5839167541),(1407,5704687645),(1408,8389042207),(1409,8560050449808729710601),(1410,633901772494525641536488841348),(1411,71335183677961894706487477),(1412,5192923331761277665027732413030581),(1413,92364815532055),(1414,56630687637535),(1415,81917643235378),(1416,9445804952206936891567),(1417,1044962122512498852),(1418,1139534415481462938),(1419,77380661366800326631866544),(1420,8781695141207319584934),(1421,68726725247029),(1422,1148557008569802909),(1423,1062977070777794597),(1424,9445795942808591663279),(1425,1564732),(1426,9445881511201579065520),(1427,1548319),(1428,1139536614907412668),(1429,140204712960220),(1430,201218077605927),(1431,1148554810687815864),(1432,563005483322351657),(1433,1148557009039925461),(1434,1139547611433066680),(1435,9445881521099734106289),(1436,163859),(1437,9334867750697129189524),(1438,51682885287958),(1439,981901280825409620),(1440,1040432680737775752),(1441,9408911461862038323398),(1442,1148545463832068262),(1443,887308094182588581),(1444,584377824689863841435209760933),(1445,74960817064825511073480744),(1446,1153051262548844593),(1447,563003285440069692),(1448,8634089656273023344775),(1449,51682885484566),(1450,6308945982),(1451,633901773896631326170330546338),(1452,563017029805056045),(1453,563000534513369133),(1454,47834259144711),(1455,9999818793),(1456,122601385639958),(1457,130298906689572),(1458,1148544913942175945),(1459,2751627281),(1460,1153061709319610556),(1461,6308946005),(1462,9335097462319832539309),(1463,16644513833),(1464,140204712976574),(1465,1026932878649892999),(1466,32040334460760230516015108),(1467,1148554810687422633),(1468,1067469673342738564),(1469,1148554809748234424),(1470,8449599694789079015572),(1471,140204444541154),(1472,1153060607592603709),(1473,56631157776457),(1474,1130524467044843668),(1475,14831853648),(1476,9445872504003465158832),(1477,55528894308372),(1478,9445872501803636400285),(1479,4501469469831491633191),(1480,454892702778163205),(1481,454914145738465353),(1482,56627600588807),(1483,9408979023553500029150),(1484,1153060606586691772),(1485,995412079304810661),(1486,584377824689863859029543551173),(1487,626472924070994128540024766648),(1488,17614319707706164455336195417526673414),(1489,5839044627),(1490,56630687899667),(1491,633900261816965561004399952032),(1492,4094124070),(1493,56628137549862),(1494,495452590638293065),(1495,5838635016),(1496,51682885648403),(1497,14462679751585358790686),(1498,32040076422541273222184990),(1499,5838782483),(1500,10773348927599706152964),(1501,6308945958),(1502,564567156693471053444235296900),(1503,139652338819167),(1504,9408979025203304448222),(1505,9408852905719624155286),(1506,9445746397714998100125),(1507,486444290797903913),(1508,68727664771117),(1509,50033618206751),(1510,30830486416546749686530052),(1511,3763527650938809024543),(1512,1022438075987951764),(1513,2150175605558518084894544191930412),(1514,30829305680793252013326340),(1515,32038674249289996760563716),(1516,2150158271677774314972787948003374),(1517,454896551270432809),(1518,8412679160296561352741),(1519,1071984268623061157),(1520,30224768984008543076139012),(1521,1148557009912447198),(1522,16712130662),(1523,1008926177124515936),(1524,9445872507302469804233),(1525,32039854985043494433767428),(1526,222108462841897),(1527,436896997912944708),(1528,9445872504003733618864),(1529,633901773380077451713015414940),(1530,5838725140),(1531,32039744223501616580771860),(1532,454896551270432813),(1533,8560329705974398263431),(1534,14610298741271156154444),(1535,2150158272886700121074966288449540),(1536,5838979125),(1537,9335065932172088377384),(1538,963883583378350217),(1539,9076870067985376362662),(1540,454892702644117512),(1541,56629010014249),(1542,9372085499666516181088),(1543,56629748170793),(1544,9445881521099197178046),(1545,68726724984891),(1546,9076870068535266394199),(1547,71335183677961894102401192),(1548,815249400095998013),(1549,563005484866117705),(1550,262472003637495232341699772420),(1551,563017030409093165),(1552,92364815532040),(1553,3394583752918373408805),(1554,32039854985043497454092332),(1555,3800484194979173351462),(1556,55531914371117),(1557,309517049676330112222100930606),(1558,3800484189480675614761),(1560,1319612968828518444),(1561,68726725238869),(1562,454910297112125460),(1563,40135395975204),(1564,1652879341253935148),(1565,1035941177416278183),(1566,56630687998025),(1567,29140279664661),(1568,88255311515560969450618884),(1569,8389042212),(1570,50583374045252),(1571,46733808074805),(1572,32989308690468),(1574,30226244885681618611650564),(1575,55528357437448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752866,get4 s2752866 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752866 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c032836d05cd 0x20bc35086b301da 0x215405680a101aa 0x97c1fa822502c6) (w 0x14c44da425f87a6 0x2b408a825e8d67 0x10441c988550142 0x4565b583d301aa)) (q (w 0x60e0c08bb90305 0x97e011832d0cad 0xe4c011832d13b9 0x3ba361c41101d6) (w 0xf4c1fc86cb0046 0x227e08a8a128d97 0xdd44218a7b0d85 0x258e1e983f707f2))) (q (q (w 0x2eca585c1151615 0x1e325d9c3930c7e 0x2484028832d0d66 0xfac2eb82d30e82) (w 0xbfc0b18795080e 0x4541e98b0b0822 0x192401f80ec82c7 0x10441c9879906ae)) (q (w 0xa8460146b38886 0x1154359846b0f3e 0x2b43c9816307ea 0x227c05487230142) (w 0x4541e98b0b1086 0x1ace1b684c282c7 0x2ee61ab845707ea 0x1254076803f0c92)))) (q (q (q (w 0x284056879902c6 0xf4c2088393113e 0x45608a8b0b1086 0x2f1c09b85fd0461) (w 0x15142a588c482c7 0x2c2e1428230913f 0x11c2601c0af0e85 0x4dc1188545050a)) (q (w 0x2fd43a14471978e 0x1b0a238c471178f 0x195a361c7b101aa 0xdd441080c908a2) (w 0x3261e983f707f2 0x152c2a482170b65 0x1044075896304be 0x11c4064c6c30192))) (q (q (w 0xfe41ba8a7b1042 0x2f1a12fc3d307ee 0x97c1e983f702c6 0x3220b1c11516d6) (w 0xfe41ba8a7b1042 0x1d0a064c3d307ee 0x58c064425f819e 0x97a064cb6b022a)) (q (w 0x2f2c3a14163815e 0x154490874288e3 0x11c43d883570c92 0x133453c8ab888e3) (w 0x10441c98471123a 0x2bc05083d302c6 0x17a4437860c82c7 0x1eac24387b90c52))))) (q (q (q (q (w 0x2bc0b187b70e4a 0x2bc08a874288e3 0x5740a146578192 0xc4403c8a750cde) (w 0x18423586590c8e 0xd5c524806500aa 0x2f2c4908a870822 0x20bc35580cf0942)) (q (w 0x195c1e980a1015e 0x2dac0b187b108e2 0x2a440648115015e 0x1e617083e680ab) (w 0xd5c49b834714f1 0x2b424a849917fa 0x2dac3d886cb0142 0x2ee203cc3d300f2))) (q (q (w 0x2b40508079105e 0x12641e987b10d96 0x15408a8b6b092a 0x2bc3a986ca80f3) (w 0x1545b5849b00f2 0xa0c09d823080ab 0x1e240578a1280f3 0x307a064c11500aa)) (q (w 0x18a457a41158516 0x50e3178ba68277 0x58e549817713a1 0xf9e2b085310b49) (w 0x1ee43d6862910ed 0x9f460944718f6e 0xb741808bea8caf 0x175c20384388cb3)))) (q (q (q (w 0x2274398443987d6 0x1b0e2f4862710ee 0x1854556855514ad 0x20be00f8aae9043) (w 0x303415086351041 0x1c72410c8110e76 0x15242d946918d22 0x14945a2486f8a96)) (q (w 0x2746313889c92c7 0x284e09882830461 0x146c2bd84d11685 0x29e62b084f694af) (w 0x29ee52982871059 0x2abe235845d0d61 0x2ae640284870e61 0x2bd63e984870e51))) (q (q (w 0x2e9e2b0853109f1 0x19f25dcc2811891 0x26e2156c2ad0566 0x182c27b49b9869a) (w 0x2cc09a888a981b 0x99e13385b2983f 0x258c4124c2f8496 0x9dc28489de9893)) (q (w 0x1962284c561111e 0x224a32cc2d5060e 0x16dc4eb88d904d6 0x2e9c27881270396) (w 0x17a44de85610a62 0x36404948938072 0x13442bd8c068127 0x16419a4c078ba2)))))) (q (q (q (q (q (w 0x5842834059860e 0x189c31a88109897 0x314e34f866e98a3 0x13c262ac5bd09e1) (w 0x36450d4c578a36 0x584603882481b3 0x5841884a1b82b2 0x315e2688c568623)) (q (w 0x1da0dac0390369 0xe42ba40778072 0xa8e01c82a28aeb 0x9d24abc03912ad) (w 0xe446f42758072 0x4601c801091bf 0x6a00bc039002d 0xe451c401b8072))) (q (q (w 0x29a601c8a689473 0x2d425abc03916ad 0xe44224b518072 0x296601c8a58908b) (w 0x30ba01cc0391291 0xe1441649498432 0x1e1c6038778985f 0x1bf262cc1290eea)) (q (w 0xabc3404c5b8022 0x2fb4163828b18bb 0x5d402a4c5f8d1e 0x224415a8bb480ab) (w 0x318e00d86ea98c3 0xf041dc8b510022 0xf0645e871c8773 0x4400d80170df1)))) (q (q (q (w 0x15dc2a68c26917b 0xd5a2a6ca0902c2 0xfd405082e1110a 0x2f3c1e980c107ee) (w 0x2d125a8c3d31262 0x24243dc4bcf8a4e 0x309e1098b5c9213 0x31961c9838f0665)) (q (w 0x316a633cc270241 0x90262dc01b002e 0x1d8a634c12b024e 0x127c5a8476384ee) (w 0x4400d86d896a3 0x16ec10e88f48db3 0x87444a862298d7 0xf4c63348958b82))) (q (q (w 0x3b42a7893698cf 0x135a636c0a11406 0x364163893701be 0x29d43404c6f855e) (w 0xdb46368bfc98e3 0xfd443284c3004e 0x2a346384c6d87a6 0xfc2084c6f98de)) (q (w 0x31bc3ac4c718c92 0x21941e983f5004e 0x126424d8bfd0d5e 0x14dc3204c73892a) (w 0x1acc63946418296 0x8aa639c3d307ea 0x31c44904c758b56 0xd5c1e980a1019e))))) (q (q (q (q (w 0xe4c4b74c71976a 0xfd40138c7118ef 0x31e643283d318e6 0xcb414a8b751799) (w 0x2f2454683f50a9e 0x28407683d30822 0xf4c1fa802701aa 0x31e4223835110ca)) (q (w 0xee429e834a852b 0x3b4028832d0fbe 0x25bc17f80d505a6 0x1b5436b8c6e86a3) (w 0x154c2d587c30946 0xfd41a7834d004e 0xf4c63b43b987a6 0x90c2e284f48aa7))) (q (q (w 0x31cc1dc82948dab 0x1484589429590ca 0x31c422083508773 0x31cc40783f5004e) (w 0x1e7c4b7839310ca 0xd461e9829500aa 0x9dc186883b1765 0x17142688243104a)) (q (w 0x1f7c0a5853709ea 0xd3c17082d51036 0x1e7c050896f06a2 0xfd41698027052a) (w 0x1541e988650136 0x5c63142d598e6 0x13f40b443518022 0x2c4e0dc82c88daf)))) (q (q (q (w 0x2dd613c82830d01 0xa54631c0af0f6d 0xa561e982d507ee 0x1eaa16ac28d0e45) (w 0x31d43014c6f815e 0xf0631483c098e3 0x25bc1c98b510872 0xfdc05482950bd2)) (q (w 0x2d443ad443987a6 0xf4c21c896f0726 0x2d462b084f88873 0x52c15085370da9) (w 0x1b56402872f0fa6 0x90c32384cf0a05 0x52c1508307060a 0xf04402872f0daa))) (q (q (w 0x25bc2f4849f088e 0x224c57a43c187a6 0x196431386c31572 0xa54249896f0782) (w 0x2a4013809b18da 0xfd416983f70142 0x26fc3f043c187a6 0xabc29b867702d2)) (q (w 0x93412784f50c8e 0x90c10885c516ba 0x1cec06a814b0542 0x28416983c1103a) (w 0xfd404d80270152 0x1541e9843907ee 0x10421e0c0c9052a 0x6c3a24439860e))))))) (q (q (q (q (q (q (w 0x902223c0170022 0x20ec3a044cf98d6 0x189c449450384ee 0x9dc41d8c028cb3) (w 0x31bc3928487110e 0xf041fb890918da 0x187a14ac29507a6 0x37c21c43c18aee)) (q (w 0x3b42a78aaa8873 0x126c3484677815a 0x118424d84550eb2 0x2ed2348c29508c6) (w 0x11ac22185538aa6 0x153c32446c3852a 0x21540768a27015a 0x12841ab86d581ba))) (q (q (w 0xa54221846b0d86 0xafc0a58c188d87 0x283c48e81ff1036 0x1f0c5e682110b5e) (w 0x1c642a780630562 0x25d41e9811b01da 0x2843ac814301aa 0xdd41fc809b015a)) (q (w 0x1ce44ba83930d5a 0x101c1f586c3101e 0x115424985d707a6 0x244c06482950886) (w 0xa5422a89d08193 0x11b42a941ff8bd2 0xa5422181ff0e3a 0x18420ffc6910192)))) (q (q (q (w 0x11542f48627164e 0x1a4406481ff052a 0x7fe0a583b88193 0x11ac1ab86d51769) (w 0xe4c14a844308c2 0x19dc36543b992ea 0xe4c06a844308be 0x2474238446d92ea)) (q (w 0x1ab43a1858f0b5e 0x11541e988550152 0x1eac4ba83930886 0x32414a83b908da) (w 0x11c602980ec8193 0x31822a9c4a10e99 0x218445f82b70522 0x2ed433bc35718ce))) (q (q (w 0xa54230846b0886 0x82c0da46918192 0x154c34846c3840e 0x24a2a9c29508c2) (w 0xa449b80d901e2 0x84c633822f07f2 0x3c633483d3184e 0x1d34334c0cf1531)) (q (w 0x117c07886b08d23 0x118c221849908ae 0x117e14a80c90936 0xdd436d812107f1) (w 0x1b2e2218bb50946 0x26e436780f10d91 0xf4c61384430d96 0x22d410987c301e3))))) (q (q (q (q (w 0xa542a9845f0426 0x7645fb445f8192 0x89416182c91806 0x1b2633581408aa7) (w 0x11ac22184a10ced 0x19dc14385528cef 0x32422f84b7052a 0x19cc36b85b28aa7)) (q (w 0x28c633863f0d6a 0xad41ba83f90166 0x1ab41278411056e 0x3c425080dd10c2) (w 0xa5422180550aa6 0xf4c613845f096e 0x502051c0c90426 0x1ad433585b309b6))) (q (q (w 0xa3c04986490c76 0xfe4014827f0206 0x2c4237888b045a 0x32461382130146) (w 0xa54221805507a6 0x2bc41087b88127 0x215404d83f30152 0x20e414a845508da)) (q (w 0x1862049c0930772 0x28e194839f0742 0x237a064c56910c5 0x2fa430785a503d2) (w 0x322078c5670786 0x5c37e41038c4e 0x6c00b801c84ff 0x202c5b8428f8022)))) (q (q (q (w 0x72c30a429592c6 0xca609784e0856b 0x2daa162ca330589 0x14f42d140938126) (w 0xa0c5fc43758792 0x117e55783f48773 0x5a2236c0170db1 0x2edc06c855383ba)) (q (w 0x1ab62f681b48cef 0x192216ec2dd17fd 0x132235ac0a1015a 0x1b3e31a86cb877a) (w 0x14cc36ac56118a9 0x6fc0a046d78766 0x1d4a36cc22f045a 0x2a9c40a46db97ea))) (q (q (w 0x1bf604d83f300e2 0x2fd42a780231765 0x118437e83f901d6 0x151430085ff04ee) (w 0x1ec44ba80d506aa 0x86c10880550f32 0x15241e9854b0b66 0x1e0440a43558126)) (q (w 0x1cd237ec12f0296 0x26c05482430542 0x8441aa882d0db6 0x15241e9854b0b66) (w 0x1543cc87b10dfa 0x296a02acb6b0126 0x1542a483d30a96 0x26fc3d740558126)))))) (q (q (q (q (q (w 0xd5605487368127 0x1cea36dc49b0ead 0x2a438e46fd8152 0x202e054872e8e73) (w 0x21f2410c49b1215 0x11841fb48618c4a 0x224e2fd874290c7 0x1442484c1470c85)) (q (w 0x11dc3e0491d8afe 0x64c05b8b4a92c7 0x25d64208175048a 0x18bc2c182070ae9) (w 0x2b344b145758a7a 0x14f43178143178a 0x101c1f5843a8287 0x155c4c3889092c7))) (q (q (w 0x13c16989b49373 0x2dc0b988ad1696 0xfac12289750136 0x14f44208175080e) (w 0x208c26689b90652 0x2454488432980aa 0x1c5c194857b15ba 0x128424f81430236)) (q (w 0x135420383eb0926 0x14f402a877f0bee 0x15d20a1c3c90c5e 0x13545b58143034a) (w 0x9dc13e828b0bee 0x20dc4b187571076 0x17ec3ab414380aa 0x50c02a880d08c2)))) (q (q (q (w 0xf4c1aa89a88287 0x50c02a83298e6e 0x81c2c285a08287 0xfda24fc8df0c16) (w 0x221c41b457586aa 0xa841aa80e892eb 0x23ac22a8574936b 0x26d441b85e9110e)) (q (w 0x203406e805507a6 0x26e602a8757106a 0x3744dc849b1085 0x50e0a180550eae) (w 0x63c0ac8a2f04a1 0x26e63bf8957040e 0x65c0c780490f91 0x91442086c3016e))) (q (q (w 0x1dfc29989b9021a 0x206423787370296 0x20ec3ab49b980aa 0x26c1fb49d184ee) (w 0x26e44e88245154f 0x15440c814b07a6 0x26e406e87569373 0x25d24dcc14300aa)) (q (w 0x13ca4bac4870542 0x219255cc5610a66 0x84411e486588aa 0x25d4489873695eb) (w 0x15d24bac055106a 0x20dc58e873708c6 0x15441a881907a6 0x25d602a8975101a))))) (q (q (q (q (w 0x25d2593c6430369 0x2c9a0a1c1431372 0x79446f810d1386 0x2dda086c193032e) (w 0x26e640889758b96 0x13ca593c9751071 0x22a40864b4b96f2 0x14ec453410d8296)) (q (w 0x30d2454c1430c6e 0x3544bf4b5d87a6 0x2fde06a89be978b 0xd5c5fcc2e109c5) (w 0x27345f24bff8d6a 0x22a42e587e101aa 0xfac20384370286 0x22b605488ac9153))) (q (q (w 0x2de24e6c5b5021d 0xce27a84f30066 0x2de62db85bb0482 0x300e0a184351151) (w 0x309e2e58625114d 0xcfe5a0833f1335 0x91410e81450369 0x2d064ab899b847e)) (q (w 0x24da19fc5cd067d 0x31562ab8bfd10fe 0x2fe2630c4610c09 0xa2c1228891025e) (w 0x3154630827704fa 0x118425e849914ca 0x2ffa5fcc4cd07a6 0x66443f86470cbe)))) (q (q (q (w 0x28404d84cd17f2 0x12f424c8a65015a 0x66606a83d308c2 0xcfc5a08b770e75) (w 0x5d40cc8be50ea2 0x17ec04d8c690152 0x22a460189b908c2 0x11842fd874f0286)) (q (w 0x6660a18c031372 0x2841e9888508ad 0x664593433f815a 0x229a0ccc8550286) (w 0x1cec150888912aa 0x309c2fb809b0152 0x22a40cc88550a7e 0xd1438241998286))) (q (q (w 0x229c0a58641138a 0x52c12085bb0a7e 0x93c4ab8af4868b 0x1ac0c9815902d6) (w 0x1cbc05b80bb0df6 0x203c3b880d51352 0x20e20c9c09b07a6 0xf4c0c988630a2e)) (q (w 0x26c21a814b0a7e 0x6640a188a9068a 0x3544bf87ca8327 0x1f2c16543458df6) (w 0x1cea22bcc690c82 0x1d6a320c6f1016e 0x190423187cb8bf6 0x1b421a834508ae)))))))) (q (q (q (q (q (q (q (w 0x64c0868c2700d6 0x50c454853f0332 0x50e4ba87b8821b 0x64e23b84850035) (w 0x43402a81430f69 0xd5c35a8854821b 0xf4c06a887f08d6 0x255c5e282428287)) (q (w 0x6240c5820710a6 0x94c3bf857b06ea 0xc2c4b741998c5e 0x208c22e83d30286) (w 0x203419489630332 0x50e02a8253106e 0x22b41ba82db0fb9 0x237c39b86c30b06))) (q (q (w 0x17a444388eb0532 0x1dfc22a8143106a 0x20dc406862f1032 0x283a194c05504a6) (w 0x28b4145887f015a 0x208c3ab883b0562 0x20dc40689630332 0x94c06a83290aea)) (q (w 0x20d20ccc3d300aa 0xca42ba81990276 0x94c41b880d07a6 0xf4326413b80aa) (w 0x4ee09d810c8333 0x35442180550db5 0x434129813b0653 0xd1603189208277)))) (q (q (q (w 0x8441bacc190585 0xf4c553814b049a 0x94c0a18a2f01aa 0x10e416e414380aa) (w 0xf4c25e849907ea 0x171460c860488af 0xb4c4ee84f506ee 0x115c3ee853707ea)) (q (w 0x26c05080ad0932 0x11845328863097a 0x15412983d30286 0x2ca20a1c14b09aa) (w 0x20d440680d5136a 0x15d222bc45500aa 0x20d41e98457078e 0x50c1948055101a))) (q (q (w 0x4ee08682530276 0x1ad41ab83010669 0x2d520a1c3d30872 0x15c35a835718ca) (w 0xfcc22e846b0286 0x115e21a87a48653 0x1543da87ab0652 0xf45ea43298276)) (q (w 0x35419480e88aeb 0x1ed45c984568653 0x4ec3d5864180aa 0xca609d87ad0652) (w 0x1c24429c11b15a9 0x35424980ed00c6 0x1c9422a87ab0f6e 0xca45b584570276))))) (q (q (q (q (w 0x15409d87b50f56 0xca44db84568653 0x15409d87b50f56 0x4ec3d687ab0c82) (w 0x190615887428653 0x25ba194c13b0652 0x15c35a83570602 0x11ac1e983f30286)) (q (w 0x1eac22b8bc708ba 0xa8a0a1c0550f6a 0x221c5028bc103e6 0x1d8424987b90b96) (w 0x50c3db84550f56 0x15409d87250f6a 0x190409d8bc716aa 0x216438441438276))) (q (q (w 0x222606a83cd10ff 0x21fe06a811b10fd 0x1ee431688890991 0x22b624988429153) (w 0x134404948eb81aa 0x16040c9827e8127 0x13d40c5814d0b46 0x22244548477090a)) (q (w 0x23ac31683f505a6 0x1ee429a83d310fe 0x3541e987250126 0xf4c1fb80550f6a) (w 0xca409d87ab021a 0x1ed43d584570286 0x1842049c0550276 0x17740a1c5e90da2)))) (q (q (q (w 0x1ee422a84610f6e 0x15408687b50126 0x4ec04988930276 0x13e2049c13b0c82) (w 0x2ae2086c56305da 0x124c56e413b89a2 0x9fe225848e8327 0xe9c3848063066d)) (q (w 0x2472194c4c91576 0x16f42f681b50072 0x12163be875688af 0x24a320c05701d5) (w 0x27f2368c055090a 0x16dc27a40298052 0x8ac26e8b1a8e13 0x84c2308287169e))) (q (q (w 0x1ede1558c248e4b 0x1d6243fc77d0e99 0x117444848898efa 0x136c1fc489388d6) (w 0x1b86370855c89b7 0xab2454c9bf1045 0xc2c5f542ad926e 0x189c41b430b861a)) (q (w 0x93c3398552861b 0x30c40a048eb849a 0x26d60fd82c692c7 0x26de23a84830f81) (w 0x1cda4dcc2ab18b9 0x240622a84871202 0x1d1a502c0210461 0x1842507c2130f86)))))) (q (q (q (q (q (w 0x2bf40494a2f8546 0x2b560938ab8954f 0x2bd630a85550f15 0xe661cf83990991) (w 0x17a430d83a313fd 0x2c9e06a88c093ff 0x1c2e1188b810e15 0x54a5a0c57d0a25)) (q (w 0x15f42d14b778396 0x4ee0a5813a9703 0x223c5f9837d0b49 0x5845934b938ac2) (w 0xf9e1e483e6964f 0x6c00880170dbd 0x2f1622a85089783 0x2e025a0c3151681))) (q (q (w 0xda40da4b818776 0x17b4119857f0afa 0x159c2b485bd0bd6 0x15ec2be8a46978f) (w 0x2fe62b481b497e7 0x2ffe2b481c70b39 0x2292601c1e50b39 0x1e943dc853904aa)) (q (w 0x30c65b18614984b 0x300a62ac5850b35 0x4dc47241ef83de 0x309657e8c249807) (w 0x309661284850f69 0x13cc1a081c50b49 0x14bc2688773182e 0x14bc2688773173a)))) (q (q (q (w 0x305c0e284f2973b 0x17ac23e861298bb 0x84c3e1874098c3 0x30b44134c678f12) (w 0x1df43a74c2d903a 0x31ce1e98c3518db 0x18c45e388b31261 0x228c5f982329167)) (q (w 0x183c39d85bd0bd6 0xf4c63688b31106 0x22ce63980b10c62 0x24c4616845510f9) (w 0x21f63188c6d07a6 0xb6c3dd48b39166 0x2fce13b8c6d178f 0x2fcc459852310f9))) (q (q (w 0x1eb447b87b890fb 0x1672459c32b121e 0x6d40f3844d889a 0x2dc42658bff04d6) (w 0x18c42918b7f0af6 0xf4c5fb87ae91ef 0x2fcc47b87b897e7 0x1d843d6890f1166)) (q (w 0x21f6612832b10fa 0x30d2459c277178d 0x23de61283d3015e 0x207431885cb03a1) (w 0x74643e88f7100a 0x26aa455c8ab09bd 0x28ec3d748f784aa 0x7443d687ab11ee))))) (q (q (q (q (w 0xe720e8cc2510fa 0x16f427884f31732 0x14bc2b08631137a 0x23de3be875090fb) (w 0x25dc27884cb0a09 0x11542b083d302c2 0x2e7447b83050a5e 0xfac31885611582)) (q (w 0x20ac12f8410921f 0x15845608b9d121e 0xcac1e983eb03a2 0x1d020e8c631184a) (w 0x97e3cb830510ce 0x2e820e8c1d118cd 0xb6c1e98bef00b2 0x22cc57a40599052))) (q (q (w 0x2034243863505b6 0x30d4058873700b2 0x2c145c9405987a6 0x13cc62e81cb006a) (w 0x146c2688c1709e2 0x1b6c41e48678ac2 0x219c411880d07a6 0xfac19580591032)) (q (w 0x30940e887b50f3a 0x223a186c1d1061a 0x16440c83d31202 0x21dc41b48678c6a) (w 0x18d402c8819090e 0x7443da879d061a 0x146c38f4877984a 0x277c16989fc8e3f)))) (q (q (q (w 0xecc2f682a50396 0x16440c856110ca 0x2c443382770c6a 0xc3443b87b50e6e) (w 0x16661281d10f3a 0x13020e5c49b0e81 0x191c5ba41d1875a 0x15b4246860c861b)) (q (w 0x1ed613582a4875b 0xad62b782b50c85 0x4322b7c1310455 0x14945a0410d8a62) (w 0x41631481048c87 0x2b52432c6351711 0x18d41f34867825a 0x21de1ec8bca87cf))) (q (q (w 0x2252459ca151335 0x14bc5cf48958b76 0x243e0b28baa9203 0x2e3233bc0050ced) (w 0x4ac44a499b95e2 0x2b562e68b34912b 0x2eba578c9130e51 0xfac21b4af580ca)) (q (w 0x13445bf4b05880e 0xaa42498b54966b 0x17a45b88add1683 0x24025c6c6251713) (w 0x1d02480c9a10b6e 0x158458449a18bf6 0x166c0f481b49613 0x16f41dd8b6d0b4a))))))) (q (q (q (q (q (q (w 0x2e4e2b8874c96db 0x184430a85ed17f1 0x16142d14b998546 0x20c40494b9d8776) (w 0xd2a5cfcc27044a 0x52c55c4ba1862e 0x2f1e4188aa69757 0x1ec25e5c06301dd)) (q (w 0x2a9c2a5854914b6 0x16f43094a5b87a6 0x2fce298888097df 0x8ba5fbc86b0ead) (w 0x79447d4135826a 0x2e0629286431702 0xd2a5fcc00b0022 0x26943218b810092))) (q (q (w 0x190e1dd8bf905fa 0x25dc4d2c91b0695 0x209c19f896f05fe 0xeec32180d51062) (w 0x284407f8a470716 0x14e431883d307d6 0x158450b8b6c867f 0x3fc19f8a47137a)) (q (w 0x18c437e82a11422 0x1643c388110a72 0xcfe41b8b0510aa 0x172c46c8581088d) (w 0x210c249849b0c4a 0x111e31280ff1422 0x2172321c0a90e41 0x111c39c87c30936)))) (q (q (q (w 0xae44ff444781aa 0x210e2bb8a088573 0xcfc02c844710a9 0x6a614c81a8888f) (w 0x25de31285cb11e9 0x111c4ffc7150ead 0x79c225861e888f 0x14c4078859d091e)) (q (w 0x160c58e83b30ac2 0x189c2f489bd11be 0x16044568be281e3 0x35407f8a1117ce) (w 0x203442a86251016 0xcfe19f8059088e 0x134428e85870231 0x17b40e7802c8233))) (q (q (w 0xb607f8615155a 0x18cc2438afb0542 0x111e06a80ec81ff 0x2a4391448f80ca) (w 0x26c07f86fc9017 0x3fe02c833f10aa 0xcfc42a83c70df9 0x1ce207fc0ff00b2)) (q (w 0x2a4399816110d6 0x2d5c0f385a28e67 0x148c26284c70e73 0x18cc56e8b710af6) (w 0x17a457d86430bd2 0x17a457d880b0e66 0xcfc42a805901fe 0x121c016889c81ff))))) (q (q (q (q (w 0x26c016c6350542 0xd5402c833f10aa 0x187a262c0ff10aa 0xef42c085a103ce) (w 0x220c4db88df095e 0x20dc2b0877f1656 0x16407f84c5067e 0x296c02cc33f0c6a)) (q (w 0x16429d8059173e 0xcfe46f88b281ff 0x3fc41486d100b1 0xcec1bd82f680b3) (w 0x237c2c1859a81ff 0x189c07889bd0792 0x162078c5610bd2 0x16d448e405980aa))) (q (q (w 0x13445a4871e8677 0x237c51881b4898b 0x1e1c2bd89c88da3 0xb42399c129025a) (w 0x22b600b801b0022 0x1c2a459c4510fb9 0x4f43de470b826e 0x1f9203cc0790462)) (q (w 0x22024dbc7ef086a 0x2726268851f05de 0x146c2b084c51651 0x11e4244846c9423) (w 0x26de21989b69463 0x168a52dc3cb0b45 0x122c3714aad8afe 0x6400780150e42)))) (q (q (q (w 0x2bee13c868e8e43 0x2c1623a8483167d 0x2d26268851f1191 0xa3a5b6c1e70369) (w 0x2e0624584790912 0x2d5a07ac0f50c21 0x2ab25cfc5bd025a 0x18d45cc820f079a)) (q (w 0x9ec1448680955b 0x2e4416f889a97f3 0x8c271489b827a 0x85610a822c97ff) (w 0x19cc1ed886f0cf1 0x6fc12d816917aa 0x22fc0ee80210a9e 0x222c600824f175e))) (q (q (w 0x8c20b4c0d50426 0x1f4a589c2831626 0x122c51749b7936e 0x305e61f8184945f) (w 0xda400b801b0595 0x1d5a17ac2f505e6 0xb3c2024c259242 0x5c0088a690036)) (q (w 0x1946124a6986d2 0xfc5e64c258fba 0x30fe1b68334985b 0x6a62ec2090b45) (w 0x163c3a640f981f2 0x12a41474c678426 0x2ccc56e81050ace 0x1cec39785e90ba2)))))) (q (q (q (q (q (w 0x149c556428f98a2 0x19403187a10e36 0x122c4938aad8f0e 0x249e42a80a7051e) (w 0x2cac2b384a914d1 0x17445998add020a 0x314404d89270bd2 0x2154053828f0916)) (q (w 0x84c2c749278656 0x31ce21787e098db 0x159c254842f14d1 0x31de56e81051656) (w 0x31cc2f485d11666 0xa3c2458c67124e 0x314442a80a70136 0xa3c5c487f2851f))) (q (q (w 0x2f52147c05918a2 0x126461649278a9e 0x2aaa5c4c40f0822 0x13041b7803f071a) (w 0x211c43b85fb01da 0x20c45df875b019e 0xd945b84c2d880e 0x215405585f7185a)) (q (w 0xd7425a428f851e 0x1f0c3a444b586b2 0x11fc3148c76985b 0x1e9c42a809b1666) (w 0x1ee42e885e900b2 0x11542fd47a7851e 0x50e313814298ef 0xa3c3dc8b710552)))) (q (q (q (w 0x1d0c3d387ab18ee 0xf6420747a7851e 0x2ec61ed8bb098ef 0x291263cc5b10455) (w 0x26c4f740df81be 0x2a623ddc70b0f76 0x146c26249ef81aa 0xefc2d044c58ac2)) (q (w 0x16b44dd4a458e36 0xd042d149bb87a2 0x1db63b684f698f7 0x101421e853d18f5) (w 0x1c5c03187dc98f7 0x12e025807698fb 0x4b41b483e10b91 0x297420240778256))) (q (q (w 0x25960d2896498ff 0x172420280970399 0x32062de89bc812f 0x158443983fd09e1) (w 0x1b5c2f582f49907 0x17ac1d946d78766 0x1dcc2be83fd05ea 0x26fa642c5611366)) (q (w 0x5841278c878b62 0x32240e58b829913 0x1c543a341cb81aa 0x72e21981cb1707) (w 0x3544c98b8d0f2d 0x4b45bf8778971b 0x10cc5c68b829913 0xb4c3c541cb8396))))) (q (q (q (q (w 0x1e2e2df8555080a 0xcc25c6c6110c2a 0x2f6c2df85af16c6 0x1eee09b847f0f76) (w 0x9dc52a878b0c21 0x11fc385809b0f76 0x101404d85088e17 0x1e2e2548adc8a13)) (q (w 0x174430f85410e71 0x4142578581085e 0x25022a0c3bd08fe 0x1f84182850905a6) (w 0x2cac3dc87a1104e 0xecc2df842f1422 0x3174389473988fe 0x10f41a080610686))) (q (q (w 0x3a404d840501da 0xd062c1840701aa 0xaa43a680dd16a5 0x215c4c183438926) (w 0x237c2c183410b72 0xd0c56e43418ee2 0x17a451d880716e2 0x201c586874c8687)) (q (w 0x1f4c1dd859b0a4a 0x11e43058be70686 0x1dc446f85830682 0x2d0446c4341959e) (w 0x160412c811f1306 0xd0434c847917ce 0x47e4028793159e 0x3f400680b918fd)))) (q (q (q (w 0x11b41f08453085e 0x17a45678b330a82 0x11fc4cd875f0f42 0x101451b84ce8683) (w 0x10bc53483e10952 0x17a423f8c690a82 0x9644bf8b33159e 0x3b40328c728687)) (q (w 0x9640d483410686 0x213441341a981aa 0xef42c2859b0a36 0x1f8420282d305ea) (w 0x19453185bf085e 0x21e43c387e10da2 0x2cac26a829f0bee 0xecc21785eb0ac2))) (q (q (w 0x21fc3d5434188fe 0x10f663387aa8687 0x31ec1e88b6110ad 0x35420380e90136) (w 0x10f436882070b06 0x1eaa21ec7710192 0x6e434044cf8d22 0xafc2d782190f9a)) (q (w 0x1d34158858f10ee 0xe2c40481d517f2 0x201c1cd8adc857f 0x6340c58a930b46) (w 0x8742aa8243025e 0x237c19f8a391106 0x3b42a78a41057e 0x3542f480e90136))))))))) (q (q (q (q (q (q (q (q (w 0x2f9a0c6c5810ee2 0x6d215fc4790912 0x17b448486c31642 0xcfe29985610b7a) (w 0xc8c602800b102d 0x160c1b2861e8017 0x12a4229826d036a 0x2c3c534454187c2)) (q (w 0x1a4613b82130a82 0x20ac15281070651 0x12a42298add04da 0x1a443d28c5b07c2) (w 0x17a456788870192 0xc14413410788fe 0x248439d8413155a 0x124c3ad8669019e))) (q (q (w 0x15dc5d688268653 0x1a4643285a10a4e 0x3f400680b91779 0x1d1207ec3e108a6) (w 0x5c00d809b17ea 0x2b3c07e801114d2 0xa7c36881ad1336 0x2f5412740fd88fe)) (q (w 0xb4c26f85af099a 0x29404e854f080a 0x35407480ed0136 0x17ac1f083310aaa) (w 0x1cec0ea847f02ea 0x1a42052c81d1336 0x2945238567078a 0x81c07e881d0fc2)))) (q (q (q (w 0x10bc23f829f0da2 0xc9c5b98404814b 0x7c43da83a50212 0x174430f86cf16ae) (w 0x160406484af0b72 0x11fc2f48887020a 0x1c6a07ec3bd06b2 0x248439d806310a6)) (q (w 0x1ee4194875b0cd2 0x11fc20380fd0fc2 0x1604257807a81fb 0x6ac0d887870bd2) (w 0xc9a07ec0fd00f7 0x4740f883a50096 0xd64257861f0d9e 0x1b442c283bd06c6))) (q (q (w 0x11144c0404b853e 0x1bbc33f8347110a 0xb5c2bc86ed0dea 0x137c5d2887505be) (w 0x1f8441384cd060a 0x149c025881d1062 0x16142d085a30aaa 0x101c36881d5040e)) (q (w 0x1ec14f83bd0716 0x10bc23f80fd1336 0x1ee19f86d68097 0x3f60b08305131d) (w 0x6cc4d382a90781 0x16f4583410981aa 0xecc439888f1582 0xb3a08ec52f0ac2))))) (q (q (q (q (w 0x321c3e141f186d2 0x2ac44d42d781ba 0xa7e14f86d0864f 0x104a194c20f0329) (w 0x35408483318926 0xf062b38b3e8213 0x3d208fc11f0f55 0x1d045ed8277050a)) (q (w 0x84c3e1874f0bd2 0x111638a874e81eb 0xa1439d848b1719 0x2e2c5ed809b04ee) (w 0x2fb2229c2130f42 0x119c26145b997f2 0x16e2334c3af08cf 0x3d422945b98cce))) (q (q (w 0x28244f285788ccf 0x2dc433c87510dda 0xb2415482ab03fa 0xa7c13b81d50586) (w 0x1cfc3ad87530d32 0x2b742a687508d23 0x1a4422a84bd0926 0x1c543a1875b0bd2)) (q (w 0x111433387150e82 0x175c07a811e888b 0x3d62228811088a 0x1a2c41e817918f1) (w 0x1f841828335177e 0x168208fc407104e 0x130416483a703ee 0xbbc08f887882f3)))) (q (q (q (w 0x894262850905a6 0x16fc59584d50bee 0x47e44782770766 0x8ee4ef823b0809) (w 0xb240fb82011489 0xa7c11d82f50b0a 0x17dc43c87b90f0e 0x16fc595856109aa)) (q (w 0x223c13b83b30bd6 0x142639e85a0888b 0x312a08fc11f0889 0x111645e8bc1060a) (w 0x14c422285810eb5 0xe9c2d085a50aee 0x17ec16484c303ee 0x1584262874104ee))) (q (q (w 0x17ec112848908f2 0x1d6a222c11f08aa 0x17ec2b084451106 0x2c5a222c11f08aa) (w 0xb2416181f70552 0x15843dc8c5b0b02 0x1ecc0bc44c584ee 0xda446f85830586)) (q (w 0x5e613b8561148e 0x16142c0878711bd 0x7dc49985a08a9b 0x5e42a686678592) (w 0x11e422a8561098a 0x47c22282770912 0xebc29887e082f3 0x12541d388910b36)))))) (q (q (q (q (q (w 0xa2413d84bd0986 0x7542c288310cce 0x1db41c5814f036a 0x1e1c39d8a470f72) (w 0x285c44185bd0b82 0x11542b08179137a 0x47c24484790916 0x1d3208fc0f5088a)) (q (w 0x220c13b81799076 0x3d608f80f50ac2 0x204213dc2090369 0x303207ac11f01ea) (w 0x4417a801b05a2 0x47e2448479002e 0x1d02144ca150ec1 0x171c08844458e2a))) (q (q (w 0x1741a3402f805e 0x131602e898a8223 0x189c2a6c7150eb5 0x26922e3c4b701ea) (w 0x207a205c2ff0816 0x1d72333c547175a 0x2eb44ea867f03c2 0x2d34164468b8cce)) (q (w 0x26f422a82770986 0x1b3e18281088d23 0x1b46055809f0c91 0x2ff4260832f0825) (w 0x116c555473d8cd2 0x12f41b78413071a 0xec4233475d8982 0x1cf4033875d17fa)))) (q (q (q (w 0x27449b863f0c9e 0xf64239409d803e 0xec626084bd081e 0x15e44d38409171d) (w 0xec424c84950bce 0x18ec32386ed0d8e 0xaac2a78bd50c7e 0x93c055809f055e)) (q (w 0x3540748c0101da 0x171c0ba80590bee 0x2721d8c9ef0426 0x171c0ba85f70ea6) (w 0x189c4cd409d81da 0x1c5404e87430e3a 0x35407480ed0a9e 0xd2a04ec54d0762))) (q (q (w 0x2ffa1d8c53705de 0x232209ec98b027a 0x1a4459544098a6e 0x3b2233c5e90ac2) (w 0x27c157824f124e 0x84c0b4885f0156 0xe6c46c447381aa 0x47c2db849f0b02)) (q (w 0x2eac4338b2b137a 0x47e31385e90296 0x16f45e888cb0c25 0x85c0698be0893f) (w 0x8b40748b130462 0x3ba10bc285014e 0xa140538217140a 0x201446e87aa842f))))) (q (q (q (q (w 0x171e40488070f26 0x1e92229c4531039 0x1e243d787ad1476 0x1e3438587d48bcf) (w 0x424229464f8c6a 0x204a229c797060a 0x193c229870b164e 0x2742e386350bce)) (q (w 0x27462880f488a7 0x18d42eb81a881eb 0x114e22981a981ea 0x114e229842f01e9) (w 0x3d422986350e71 0x179e18289408b8f 0x3d431a83410b8d 0x24843a6434188a6))) (q (q (w 0x29045fc445380ca 0x42641581088b8f 0x292327ca2b137d 0x133a052c6350096) (w 0x122c15f872f031a 0x175c6288811087a 0x420c6c09d100a 0x41a15fc3bb0786)) (q (w 0x41e31a87e10ece 0x199c5d2832715c5 0x89410983b9020e 0x63421786350096) (w 0x4243dc41078682 0x1e1c36787668213 0xaac0838109014a 0xd040c68635085e)))) (q (q (q (w 0x292083c4cd0fda 0x300432781090ece 0x63431a80d5085e 0x2862083c1070682) (w 0x221c06487ad0a82 0x1dd440e80a5159e 0x18d423f804b020e 0xcd2025c341031a)) (q (w 0x1ec1b94107804e 0x141a03dc86708fe 0x1ea084c9a70492 0x122c595407b8c6a) (w 0x5d426a82170e5e 0x85e04e8811013a 0x27410b811f0f55 0xcd208fc09d1022))) (q (q (w 0x1b4c31f82d900be 0x151c1cb84a3176a 0x269c20982b107b2 0x3543ed864f12de) (w 0x47a10bcba5060a 0x12e1a0804b00f6 0x221c13b883b0ea1 0x274403847f104e)) (q (w 0x13c191404b8096 0x68a08fc50f0a22 0x2741a142d99852 0x6360c680f4813b) (w 0x6a4193c7a70095 0x6c40d6829e8353 0x149c39980a48683 0x634193804b0352))))))) (q (q (q (q (q (q (w 0x3d409d809c814b 0xcea04ec04b014a 0xdcc28d856103de 0x3d646f863509a2) (w 0xc9c23f80a50096 0x27423f8b29013a 0x123c3af413b814a 0x1d9c07a413b8276)) (q (w 0x3d444387e081eb 0x29402583270276 0x27403d809d08fe 0x29402589c9014a) (w 0x1ee22a89788097 0x80c04ec6450d09 0x3d62298792814b 0x1e7209dc3d90819))) (q (q (w 0x12c4ff418d8862 0x1e820d4c04b101a 0x3d44db41ef8396 0x24a40f740f580b2) (w 0x6a402580f50396 0x30943ce40f58862 0x132207ac04b01ea 0x4dc51241a98236)) (q (w 0x7be09b87808397 0x2052193c4610c05 0x151c28041ef83de 0xb6c038433b8a92) (w 0x38e2be80e280e3 0x32121a1c8cf07ed 0x2ac49b443d8c62 0x128e24e84be88a7)))) (q (q (q (w 0x1032172c15b05c9 0x10361c8838f0b5a 0x2ac1728a03049d 0x143a25fc213013e) (w 0x2a8a267c51111fa 0x18c31e454185b6 0x18f641d87488afb 0x193e0768a9b066d)) (q (w 0xd5c06280cb0c91 0x1a4641d874a8ccf 0x1b1e095812d0b91 0x1b4e02580590dc5) (w 0x6400780150ede 0x235c0eb81848e17 0x7d20c2c13700ca 0x1c343c643a18742))) (q (q (w 0x2cfa39cc0ef107e 0x2e5a39ec00700b2 0xc745a1475d8ba6 0x7c074476d8b0e) (w 0x7f4533401f81da 0x12643cd83568f03 0x9f40fd868316aa 0x299416182c70516)) (q (w 0x29d4546867c8f13 0x174c25688328f4b 0x3bc01d8a948f57 0x143a3d6c0c101d2) (w 0x1ebe2e684d10a3a 0x13e52b804f180d 0x115a2b7c2910add 0x271448f44578a4e))))) (q (q (q (q (w 0x6fc0bf47b382a2 0x1eee22c8356837f 0xfdc01d802313e9 0x1f3607480ef07f6) (w 0x204e01e803f0a09 0x29ca40bcabd01da 0x2a3461541fb83f6 0xf45eb482b92ba)) (q (w 0x94400f80ed0432 0x20ce50e8ad9049a 0x13d2426c6390b49 0x238c27c48738a3a) (w 0x8c4116812f0b56 0x12c3f24879850e 0xc3c8487f80b2 0x221e53788389107))) (q (q (w 0x72e0e585ad1869 0xc64094812d0a29 0x19e244dc76f0baa 0xc3c4fa86a51292) (w 0x2a4c0de817e861f 0x86433c41338266 0x15e44d886ed049e 0x271a0bfc055061e)) (q (w 0x1c7a187c12d0252 0xf7c36348bd8ac2 0x12b43ae48cb8bd2 0x1de2f780768ebb) (w 0x13ca44dc5251135 0x492467c12d024e 0x174c46541258722 0x235e29888c89197)))) (q (q (q (w 0x238e2f486271379 0x23f6096812714f1 0x235e096812711ad 0x249e3b08a9f0485) (w 0x240e09681271205 0x1de1b1835d00ed 0x10820e5c0af0395 0x2cec3b040e181c2)) (q (w 0x4ac04d80af0c86 0x2bac2804643824e 0x252622c8ab69267 0xa2412080bd054d) (w 0x6c4093812b034e 0xa3449342898ec2 0x540958277050e 0x256c4d442a7824e))) (q (q (w 0xe64191492788de 0x28405686468733 0x11a454f840492f3 0x29c466498188aa) (w 0x1154240801d0526 0x266e49087448527 0x14524d2c5a90821 0x1c2628d84d10e12)) (q (w 0x26a645a80b1116d 0xb1231fc09f0c7d 0x1b12162c4cd0fda 0x2f924dbc0d91802) (w 0x20e24e2c88d01fa 0xca24e3c05908c2 0xc144be43298a76 0x10c440884330fc2)))))) (q (q (q (q (q (w 0x25f63f984271006 0x200a194c2530651 0x1a445d49c9888e 0x9b4009864a9177) (w 0x272402881950072 0x14ac10788bb0de2 0x52441b82530e36 0x4e41b8427028a)) (q (w 0x1bc4034816f0651 0x52438d80131132 0x35442c883704a6 0x1f84401897d104e) (w 0x1ee43f98433084e 0x111c0014013906e 0x3f43f0403980ca 0xebc23284c284db))) (q (q (w 0x1d6c49187a08653 0x109c3f088030c97 0xc7407148998866 0x9b6136882681c7) (w 0x6940e281cf0445 0x20dc0098898838b 0x126420940138fe6 0x109c3be88028447)) (q (w 0x1fcc009875b106e 0x226621287f28027 0x1e8444c84510fc1 0x1ee245dc09b0296) (w 0x22ec097809b1116 0x18e631c859a9177 0x2faa491c06511cd 0xea41d784410112)))) (q (q (q (w 0x2964378805700be 0xc7419083350666 0x20c42ea842105fe 0x2b8a044c03505a6) (w 0x25f642f824f03ba 0x39c04f82810522 0x1ee4109888b11ca 0x19402f87a10296)) (q (w 0x2726413812f1062 0x1b94358855d1291 0x27c0558291126e 0x1e824a4c88b11ca) (w 0x25243dc814b11ce 0xcd41d483af0612 0x20c441c89c90672 0x209c16984d5025e))) (q (q (w 0x108c40882f30112 0x1fcc1ef88990fc2 0x52c47287b88113 0x3b412481810f42) (w 0x16d430982770586 0x4bc19a82ff0842 0x1f841fe84ef05a6 0x2243f983df1132)) (q (w 0x8141d084208493 0x21142da82f500fa 0x2bcc154815918c2 0x9dc42f824f0e76) (w 0x222c47280e7014e 0x1ee41ef87870426 0x1943d0814b028e 0x13bc09780890492))))) (q (q (q (q (w 0xb4c131871b07fa 0x22643f084231022 0x8ac3dc407d8fe6 0x181c2e48211046a) (w 0x13040fb83a70b4a 0x22609782770592 0xe6c2cf8bdf04f5 0x17b42f582f50746)) (q (w 0xf7c3c380890c26 0x13bc27484231022 0x106424987f307fa 0x83c61b87a08113) (w 0xe9c426414783ee 0x204409781470982 0x13bc2eb84930e36 0x22440882d304c6))) (q (q (w 0x1f84131871b00fa 0x108c40880131132 0x224203ec7f305a6 0x30dc0eb81bb011a) (w 0x1ee2044c0650302 0x2243d0814b1636 0x1cec23d8a470716 0x18142f185e5051a)) (q (w 0x15542b088390bfe 0x11543f0812f1062 0x204403e88bb146a 0x2263f988990846) (w 0x23602b804101d9 0x234445809f08a5 0x13fc0f085790dde 0x2a5c21082ff0a0a)))) (q (q (q (w 0x52c3dc84bd0926 0x23622a83df025e 0x1e84032812f11cd 0x132c62b8827011a) (w 0x28d404484f10b6e 0x22ec211881100fa 0x22644c87e10fe6 0x15dc2498a8f09fd)) (q (w 0x132c4138639097a 0xdf42788c570b6e 0x175c0448489070e 0x22ec51a845507be) (w 0x4c211881100fa 0x14cc3d0407d8fe6 0x4bc2ea88271246 0x22603e88990fc2))) (q (q (w 0x3b4013808b1899 0x1942288b95066a 0x14cc21087a105fe 0x130c25e83af0926) (w 0x1f8426a83df025e 0x115421188111132 0x1fcc03e84ed146a 0x193a044c0891176)) (q (w 0x224413408d80ca 0x264a03ec07d0a36 0x22643f0807d0186 0x52c63687b880fb) (w 0x1f63ad807d0f42 0x209a044c9930fc1 0x20ca0a3c81d11b6 0x20ec15885af1852)))))))) (q (q (q (q (q (q (q (w 0x816418858f019a 0x8d60e181bd0591 0x1f440e82050eb5 0x81602b897a80fb) (w 0x27c055828105c9 0x93c44588e50ade 0x29042dc42498426 0x1f42a6880284f7)) (q (w 0xe8421788108743 0x35404487f30743 0x272044c07d1006 0x18c26b82030556) (w 0x156407682c90586 0x23943dc814b103a 0x20e409788310bfa 0x2763d080d50096))) (q (q (w 0x1ee42d3814b1495 0x106609788e50c02 0x139c208832d01d9 0x52c05e881d1376) (w 0xa1c14687b90e76 0x4bc22a809d0832 0x1e8406a804b1072 0x20740a587b8813b)) (q (w 0x106609789f31636 0x11419686c5175d 0x3540d980d904a2 0x19cc5d2867681b3) (w 0x26e433c82050c8e 0x36616f80d9055e 0x10e415782650aa5 0x16bc2d6824d049e)))) (q (q (q (w 0x20c40a384e309f6 0xa3406c4147903a 0x216c18087b681b3 0x256c30184110bc6) (w 0x15642ab814701b2 0x20c4112814b103a 0x106454680d5025e 0x20e404487a1013a)) (q (w 0x1fcc03e88030096 0x310c3dc87e10026 0x200c3f9804b1072 0x4e097801300fa) (w 0x4a03ec2af15b1 0x80a009c7f30742 0x191c34380d308e2 0xb0c0ec86810cf2))) (q (q (w 0xe3c1da40898592 0xba204ec4c3097a 0x16b445540d386da 0x36662383f904ee) (w 0xfe41fb82d31789 0x9962688872828f 0x13445f281170f5d 0xb7e3178aa0822f)) (q (w 0x178c2ff8bc90ab9 0xebc1d486b11836 0x118426186e508c2 0x24261432d9492) (w 0x1ad45e543a188c2 0x10661848334876b 0x8ce2e589c10465 0x38a04cc2210131))))) (q (q (q (q (w 0x158c62b40e38baa 0x24da238c2f508a7 0x1022274c05f00ae 0x13c1914409829a) (w 0x174c53e44ed94ae 0x13fe2c084b309df 0xc4a071c51b01c5 0x154e1998339007e)) (q (w 0xfd225dc3a90975 0xec22acc0ad13ea 0x20ca18bc06b062e 0xec616182c70376) (w 0x1d0c15880cd0f62 0x17f63138ace8bcb 0x18745ab81f311b1 0xea454541f38bd2))) (q (q (w 0x18e631381f28c0f 0x188a339c27316d9 0x242220dc4170836 0x18fa311c4d10a42) (w 0xe34206463f8156 0x9ac0e38b6c881b 0x2ac010888a838f 0x29c39646799316)) (q (w 0x1a2e27d868a8dcb 0xab606280cb0559 0xb0c16480ed03fa 0x31406589368e87) (w 0xfa61f485f28f5f 0x1e0c2f9c1271179 0x1ede1f288fe8f63 0x1e423dcc46f12e1)))) (q (q (q (w 0x13c2422c78f00b2 0x1643ff484d85ea 0xdc4448485b8fde 0xb24161860503b2) (w 0x22f21b8ca75151a 0x21ce2b08c571736 0x10e208bc51d022d 0xa9c16148ab8b62)) (q (w 0x239e46587831177 0x1e0c47fc2a71645 0xaa4473876f0da6 0x239e00a800f0032) (w 0xe841c78aa50f99 0x1dc4230890b14a2 0x1d8402a86f70852 0x4ac00c8277050e))) (q (q (w 0x1dec0938015001e 0x2426473876b1646 0x49c2b0853109e5 0x2be41fb4949825a) (w 0x1b1c3db83d106d2 0x16437b812d0256 0x1b1e00c800f002a 0x189c37b85d309fe)) (q (w 0x1e0c02c85e90c86 0x64473876b1212 0x1b1a473c015001e 0x232c27f876b0c86) (w 0x1b4c31386f70ba6 0x5400780190bd2 0xbfc4a0875e8d8f 0x15ec18782db0a4e)))))) (q (q (q (q (q (w 0xc3e3bc8c590e66 0x1b4e4e98b2d10e9 0x118427483b70671 0x2f2c61a83fb07ae) (w 0x1bb436983090d6a 0x1ac41ab867f0d76 0x2a1460d84cd024a 0xf340d4477985b6)) (q (w 0x1bfc00e84550353 0x12b45e587b907f6 0x641fd84610ee2 0x1d8243ac015001e) (w 0x21d404d80af06ea 0x90a1bac1270256 0x2bc1f987610ec6 0x4b4093812b0136))) (q (q (w 0x1c9c4a6476185a6 0x2aea096c12d024e 0x1d8e25687278236 0x4b422a84610ee2) (w 0x2f2c3dc86ff003a 0x3c00c82d30ec2 0xc3c3bc8775002a 0x18bc21f412d8ef6)) (q (w 0x175c1f5812d06ea 0x1d9c36387830552 0x4b445d876a825b 0x4b636387830552) (w 0x1dbc02a88ff0ed5 0x239c3638783025a 0x7c02289b6825b 0x3540d9885504a2)))) (q (q (q (w 0x130422c8bd2808b 0x30d2187c36f097a 0x19bc31d897907ae 0xdd602b805f0cd6) (w 0x24da2acc55907f5 0x1d8655780a1015a 0x45a3bac47f1609 0x121c429411789f6)) (q (w 0x2fe05f87b28ef3 0x115a19fc867067d 0x14c407844578b6a 0x88e180822281e3) (w 0x7ea11dc23b0c29 0x2f401741fb833e 0x7ee0fd8bd8805f 0x1d0a2dac3850f49))) (q (q (w 0x2bc06c474380ca 0xdc61c2837081b3 0x2c7a1c2c3c905bd 0xfcc58d8c710aaa) (w 0x114a3bdc28705a6 0x794267445385da 0x1e2a3d2c59f0a22 0x20ca3c5c62f0bde)) (q (w 0x79428847b38516 0x7962e885bd1222 0x13440ff814b1695 0x20ce0d289ce8f73) (w 0x110e2f184430c05 0x1fdc3f3c0590fcd 0x1d42b5838890a7 0x219e0dc84e08713))))) (q (q (q (q (w 0xbc628f82f109e9 0x97612e825b0499 0x5440a580ff0f49 0x1c7c26885d50a1e) (w 0x317a07fc51b18ae 0x546559885512f2 0x147e02e80ad01d5 0x1f5a38fc1610d6d)) (q (w 0x1f742de8b7f10a2 0x26c03947a580aa 0x21545e0870d0ce6 0x168c30d8447122a) (w 0x148c2bd84c7095e 0x21443eb878b15ba 0x1d9c3a389e30f4a 0x1f742e5862f0f1a))) (q (q (w 0x1ce57887e100aa 0x131e02c804b0fd1 0x19ce3cf804b0f1d 0x78e0ee81e30a0d) (w 0x34e19b80d30669 0x1062283c5710eb1 0x49435889f509d2 0x2a9a20cc3d507ae)) (q (w 0x1e7c3f8870d905a 0x1e9621584311002 0x21d624986cd0eb1 0xb92473c2dd0669) (w 0x9341288219189e 0x6dc2c4891091ff 0xaa44dc861d0c3e 0x209447f83070c8e)))) (q (q (q (w 0x2bd419a80ad0142 0xb6c06a80fd00ca 0x21d43d28783105a 0x21d641c862d0b96) (w 0x3f4412811909d9 0x20e419584070f4a 0x200208cc8751036 0x10d43ef81190856)) (q (w 0x287208cc4310fe2 0x18ec10c808f04ce 0x704620866b0c8a 0x133446d8aa3004a) (w 0xb1c0dd82c2811f 0x20b44b683b08377 0x15441a426781aa 0x1d6243ac1190f4b))) (q (q (w 0x124c44348ff8d6e 0x1e963d28875101e 0x2daa13ac4b504e9 0x2e2225ac8250f4a) (w 0x3a407689930142 0x147e06a83d30a3e 0x1e7c0b0833d1679 0x21d44078991096a)) (q (w 0x18ac2bd8232867b 0xcf6386833c8467 0xb7225ac47b16f9 0xfec1fb83d507ae) (w 0x1c3649c881a85bb 0x1d2a3d2c48b140d 0x11ac53848758b1e 0x10c35a488788ba))))))) (q (q (q (q (w 0xd5c5388b6701da 0x2a1460d8a43071a 0x1fec03282db1282 0x13540e587a90006) (w 0x2a4016872c9213 0x242440084510136 0x1ea400187f502ea 0x3ba3d4c4d50396)) (q (w 0x30e2088c0e90222 0xcda484c6d315ce 0x1bbc33f84e9187e 0x168219bc5790dda) (w 0x25e434046ed9186 0x253623484c28ddf 0x8ca4b8c4611889 0xdfa4bdca6f1682))) (q (q (w 0x26ee15489b79276 0x3b209dc4950275 0x12640d049c189d2 0x8362b2820c9393) (w 0x1ba41ab855d1865 0x273e2498a6e8acb 0x3102029c053126d 0x30d402f83750b5a)) (q (w 0x32c35a49d581de 0x1ac427480ef01da 0x17fa4efca2706ae 0x15740eb81db0d72) (w 0x22441598ae7058e 0x1abc3738a8714ea 0x2b2430389de8567 0xdc426146b99446)))) (q (q (q (w 0x1b9e234828d06e3 0x33c5d8801f0615 0x104a185c49b108e 0xabc32249df819e) (w 0x27ce49d859c93df 0x1ece41d80cd0f65 0x19024fac04902e5 0x1cb2320c2dd01a2)) (q (w 0x22ba502c7f512e6 0x71c2d048af8c6a 0x12bc2c083bd0c3e 0x26f423a8483000e) (w 0x17a43b783730ac2 0x1b2e25786ca9423 0x1f8a50acb710ff1 0x31c5714a2b8f52))) (q (q (w 0x134428d8696946f 0x37e45580de9473 0x10064e184010489 0x23923f3c04b0fcd) (w 0x12cc51448ab8582 0xade15b85749387 0x15d6400833d0fe1 0x28a623080c11529)) (q (w 0x229444680590fe5 0x19e450148a5821e 0x92609b82489487 0x1374522c37715ad) (w 0xfd45ad8c710c0a 0xc9c46685a90166 0x193c21308c2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051177),(3,981902380337037398),(4,68725181653069),(5,315819923841456511127666037213365735334054),(8,119860593524869),(9,17047003220),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,180229),(20,3136216737647807332357),(22,76472970819332340091953300),(23,4624934147632545862865663305187485),(25,70126147164364328548991125),(28,1026920227352944681),(34,47834393460764),(37,139102516093015),(39,140203236565127),(41,1787938948811661316),(42,8120885333),(44,16979255381),(55,9150490359409638965264),(56,58830650777673),(57,8301935645459588227144),(59,1148553159608279203),(60,32040260732335680246677510),(61,14967087201),(62,385046),(67,7563957791726800871560),(68,262469584678947758278638190596),(70,74357129229057795260227625),(71,2150190464163055789950921091489798),(72,3355754527),(73,761166616981053492),(74,1148544913740849353),(75,5071211535724672348083226269925556),(76,7748474768760792842387),(78,12396648917279309365264),(81,633902378359595182179548192902),(82,32038674262801896899411984),(95,8560320691626237665413),(96,55531511914501),(100,1153061709319733421),(105,97926681115942210632744964),(108,77380587498685013277835317),(111,47833655091207),(112,74357129229057803179671686),(113,127008962699471),(114,68722228437009),(120,77078356084374783311388834),(121,56631426293839),(122,1139527817136242775),(124,75566055071188231870718099),(126,56630687899689),(127,71939794170730649237487797),(129,140204712886445),(130,1148557009711014095),(131,328801257114370053),(132,495452589698629695),(134,125907840344228),(135,1139547611432681641),(136,224855966687252),(138,68727664844845),(139,136905171460325),(140,138555177050236),(142,9445872513349582553256),(143,609138438975003871660595593416),(144,1842018980395655174),(145,46734143463453),(146,463924642991120452),(150,140200551669881),(153,463926289976598566),(154,238718270792957957),(156,454917444138770437),(157,53332421566534),(158,55531914305541),(159,10773132750418941878276),(160,10773348923201055662084),(161,140204712886334),(163,77380587539208613629698068),(168,4612163447822349713449),(169,810742502202318980),(170,1026915284316102788),(171,1026919682631049348),(174,262474420308376188456381071364),(177,4058770141607484596265),(180,459414994304696340),(184,105014636109975),(185,126455515504774),(188,15033172028),(191,90553089785612788869611320291454324436398567070154756),(193,88255274414892394825711620),(194,454903698095988777),(198,1013427025421991976),(201,1153061709118496863),(204,21762140668239504054755332),(208,53332622827593),(209,307041168527758110209454997532),(212,9445746397716004708497),(215,454910296508039221),(217,5839044670),(218,102266259734690),(221,507949),(223,274745968568901670),(226,9445877007603427811493),(227,105016045478050),(228,9445872477612233072813),(229,454910296507981865),(230,102266662445202),(232,53332622827537),(239,9408902454662783434928),(241,56629546967087),(242,631425288912419899384035377314),(247,125351506649129),(248,65894242622850078675615876),(249,77380661434359819607441570),(253,262470492148165809933201653809),(255,1040457421158785193),(258,598023),(262,9445777926760881823889),(266,32989308690452),(267,56631291994185),(273,436896997912944662),(281,9408961001457939103841),(282,892973),(284,16643981350),(285,5192923327529778987907505672716469),(291,53332622778385),(292,4612163455516783484950),(302,4094124054),(303,8486258926478252646440),(304,53881573187643),(305,53331213451281),(306,1121523316177797284),(307,16912449623),(308,53331616145476),(310,1144040762611785769),(312,1157562007659970644),(314,5192920852254274043453557924610256),(317,477404102435971078),(319,8265145769249046364316),(324,1135024216435089460),(327,139103723774005),(329,557139818688925406588511952949),(330,9408979015304679571509),(335,9445872497403442348194),(337,1139514621251829917),(339,117108928127037),(342,3910993494594285658116),(345,309517050156008516231054852127),(346,77380587552798587014054061),(347,252558810071791689814792806404),(348,77380661434359818600530094),(349,2080959),(350,1035950524204638342),(351,119860794826885),(352,279256165802909733),(354,56631627317295),(357,887298196832829572),(358,896305396087570564),(359,950348591616016516),(360,124804368744580),(362,756690507694317608),(363,56630687899679),(364,2515281264670128415047038104092700),(366,32039928803546089866297350),(367,9408884439714115485872),(370,32038674240281149647765508),(376,8523427210626784854149),(378,1031444175731146949),(379,954875284611965060),(380,1026932878649892996),(381,1026937276696404100),(382,1026937276964839556),(389,32040334685965505014628383),(390,32038784961280735921094660),(391,309517049934656585198603714604),(392,98530332314965985013850118),(395,69218862422775455957721223),(401,963883583378350214),(402,1035941177416278150),(403,4612122914325319352373),(404,68725986926665),(406,37782843009596686132912159),(408,122601385541654),(411,274854728576339462876261892114),(413,7181492262),(414,138546787311701),(415,9445872514449094074537),(416,1153060607593242805),(417,414377898989232148),(418,47833655009297),(419,224855966539780),(424,1135026966690889852),(426,1116978477548609557),(427,1837526928123871308),(429,923326993851793540),(431,180754056774254434498985984009),(432,932334193106534532),(434,12818505781),(435,986377388634980484),(436,119860593524899),(439,6510329933),(440,4612122918174818156604),(441,1139548160047980764),(442,1319610221861609481),(447,1153052362061488304),(450,9408884439714115428528),(452,8117504253867792375965),(456,56631426162767),(460,633893310308999296356407574662),(462,954875284611965093),(464,68725986992205),(470,9445872513899338244253),(472,7114047510),(473,1153060609606852828),(474,1842018981737799686),(476,55528894382125),(480,9335119974269716119636),(483,1139536614907093149),(487,262474420308416725801299705877),(494,25389360799404313821626372),(499,1139536614907257008),(500,9076816018189959184531),(512,70126147105804338180038820),(516,8449626716386238996613),(517,70125372288514438923477063),(518,56630687965263),(522,563009333223538710),(524,2150190463256988754166538673094660),(525,9408965508355027689662),(526,2751643665),(540,47834259333127),(542,9335174024613211054177),(545,68725852823612),(546,92365487005736),(547,712712),(548,454910296508121096),(550,77380034150447230279761988),(551,130299040931908),(552,4899282964),(553,127008962617545),(555,9335183031808640229538),(559,119688268305295010932834372),(563,9445881522748061950049),(566,981897982156013608),(568,8523427206229543993549),(569,56080931921960),(578,136347495620661),(583,5839069225),(591,626468994877572400713564594212),(593,436899746759172127),(594,136353804779617),(602,69219083806223987876536468),(605,436900847076106313),(607,119989798567733490413281301),(610,3557105669),(611,1139537157682937943),(615,74357719601440902301991080),(617,15436906723),(619,3288719382),(621,3726688205987186515988),(628,218257957208073),(630,9408879935014238273736),(631,1148557009174118615),(639,140204712845519),(641,12684951592),(643,138546787295285),(644,9445804952204788637790),(645,46732801359908),(646,123151745196070),(649,1071984270166769830),(651,140204444524728),(655,459420494144905257),(672,486445391383535689),(673,68726724976693),(678,17046446167),(679,5838544903),(680,262474118076930293647676858374),(681,98531217821736868141146180),(684,32039928803546090068017158),(686,1639370194458083372),(687,56629546958889),(690,1010196854899893411803036221484),(695,562979093835259945),(696,5704687647),(697,9335174028461703037104),(698,138552828133500),(700,201218077605934),(702,46734143561745),(710,126456656355462),(711,409631),(713,68725651447861),(716,463926293332353097),(730,217711691661358),(732,222108462686237),(739,3910984488494408310790),(754,1474612),(755,463918595274473513),(761,139103724937379),(762,68725986992181),(765,53332488675359),(766,140204712829133),(771,53331616145439),(783,1153061708313116862),(784,1026937276696404133),(785,1139537714687090857),(796,9408979023552426246306),(797,213856219611140),(798,14227767356),(799,216057591799814),(800,3911124121526622298132),(801,139099160354837),(802,1751958533056086060),(803,222652312633348),(804,224851335888900),(805,139649251729481),(806,21762140573662811898560516),(807,74357129229057795260227592),(808,3252489),(809,3350793),(810,43985364615209),(811,8389492795),(812,9408979014206577254596),(813,108312969494662),(814,2535563674272304291895293711007748),(815,14905203422929881440260),(816,4612140933121606918180),(817,990912328840544404),(818,3350805),(819,32039854985043495306321924),(820,53331481927709),(822,3252517),(824,3350821),(825,6198664521646495924264),(826,3252519),(827,1324114371378741267),(828,434181),(829,1751958535203831884),(830,1783483730447679532),(831,1769972933713313868),(832,1819512527466643500),(833,1842030525603495980),(836,121332028120386467543837097988),(837,31133566502751391032377417),(838,1024059),(839,1819512527466668073),(840,14362001468),(841,9408947493957323702462),(842,80273342496875),(843,1044961022799421613),(844,140204712886460),(845,3252549),(846,140204444541112),(847,3318085),(849,1148557009912176828),(851,3252551),(852,9408879931166014644392),(854,1139548706112372898),(855,1824016129241759820),(856,1783483732595425356),(857,53332488593477),(858,224855832305670),(859,311327),(860,477434892520071199),(862,9408947493956987895931),(863,9076798001594171441302),(864,3318097),(865,102266461036706),(866,25389360799403214108672004),(867,140204712419449),(868,14315123785353289572356),(869,9445881507354093674656),(870,6308945951),(871,1153061699252314185),(872,224853684822022),(873,1648374095245066310),(874,1139548710005153988),(875,77380587539282839457087657),(876,88255274419400942389723140),(877,1116958684795887703),(878,1026900988382969956),(879,900800198816596040),(880,32947139744644019507281964),(881,954843394345042004),(882,963856087936049173),(883,563003285775695901),(885,1134987379439861884),(886,1153052362329948220),(887,32039670427514273861378054),(888,139647775719556),(891,963850593599782998),(892,1035908187637710950),(893,1008886589873487968),(894,139648446406677),(895,657604719426961424),(896,9297861653862831333392),(898,77682671420237203461447816),(900,8523427195233286537380),(901,139102583545977),(902,76170738909516186595696660),(906,6510272543),(911,6912548895),(912,1139532212699037724),(914,563005485268770869),(915,9408852909568585605265),(921,15571148963),(924,109962438246420),(926,9335034403677772824780),(929,3911038539387323539460),(930,80273342496798),(938,2150175607069896729350563697115180),(942,1148557009174143191),(944,37782842991582287958810630),(945,9408852908468738433169),(946,1153058410315161784),(948,55531042119757),(950,9408884439714182652111),(953,1121526065091354820),(954,1139534415615606868),(955,6678478045741919027240),(956,1139534415682314385),(957,70126146709430938404036629),(958,5838905375),(960,8388976681),(962,4161232934),(964,4612163453320042102801),(965,140203236532443),(973,68725986926609),(977,454900949786730532),(978,9335020892328060952733),(979,139103724535895),(980,7895661374394757357609),(981,1148557008301646014),(982,3911164657772029132820),(983,218255138676740),(984,127008962273404),(985,68726590783519),(986,860291444757594268),(987,9335160511064878801074),(988,574474002144062851231320973444),(989,123315045764145496264917068),(990,262461424171356899302904479748),(991,262461424171356899304313880582),(992,1117012568181407864),(993,5838880799),(994,9445804950009323200717),(995,828761848245551251),(996,1116972980930379896),(997,139644487041111),(998,3911124121526622322708),(1005,6912925703),(1011,1139536058171293783),(1014,56631426015279),(1022,454914145604149284),(1029,756690505009790997),(1033,56631425572871),(1035,56631627628551),(1040,563003285574426655),(1045,2535563671553401951530278143426606),(1047,22542538678277),(1049,138551150108828),(1053,491551),(1054,463922444504809545),(1055,92368641007625),(1056,6936804533563372576901),(1057,131398552559657),(1058,1139528367697362984),(1059,53332152991775),(1060,46733271195701),(1061,5704745013),(1062,71335183677961896652873934),(1063,463922444504735766),(1064,56629009915935),(1065,1139536064413335652),(1066,712724),(1067,1153061708313116883),(1068,4899127313),(1069,1139547059529613432),(1070,51682885394454),(1071,4161183766),(1072,1148557009912299708),(1073,563003285440184340),(1074,1139538264174731440),(1075,486444291670286381),(1076,434205),(1077,5838782495),(1078,1148557009912430812),(1079,7181320242),(1080,1067469668241670228),(1081,9335092958719869878472),(1082,14362001458),(1083,6107619359),(1084,8560320682276428357652),(1085,32040039506532928642973726),(1086,9335174023512558469308),(1087,1139533859148005463),(1088,1139538264443338948),(1089,8412679167448890220630),(1090,15089900570890291265540),(1091,309517049897758600050170773520),(1092,138546787311669),(1093,3557064724),(1094,16712130646),(1095,1153060608197492924),(1096,32039854985043497118449708),(1097,309517049787042102961060036652),(1098,9408839381174900383916),(1099,846777897163399315),(1100,139652406779988),(1101,127007083225174),(1102,9445872513898734067869),(1103,8389484597),(1104,1153060607593390268),(1105,1153060606586618013),(1106,9335174025161825779881),(1107,9445854497302006636713),(1108,74961886858860704769318934),(1109,34088887427113),(1110,124809201172684),(1111,9335124485567065891024),(1112,9335052421375286984858),(1113,1117002666804060180),(1114,46732801359901),(1115,46733808001044),(1116,1148557008301629628),(1117,117108928127038),(1118,139103724937380),(1119,4026966036),(1120,3557081110),(1121,1450044),(1122,68727664902197),(1123,14227767359),(1124,8560320698775009566884),(1125,1148557007630540963),(1126,563000534983155732),(1127,129757943210147),(1128,50583239688245),(1129,16643981332),(1130,8389001245),(1131,125908377215139),(1132,9445881522749001547998),(1133,56631627382820),(1134,477438192128532521),(1135,1139514621721690274),(1136,959382182504931349),(1137,140204712960188),(1138,4026966052),(1139,2150158272886700121075516044279814),(1140,1148555359436914878),(1141,14462706748440755486726),(1142,1121514515990118440),(1143,60480052248614),(1144,4161183782),(1145,463926291520200745),(1146,9445881522749001416890),(1147,126450683011125),(1148,9076816018191838306482),(1149,95668787273862),(1150,139103590449315),(1151,16912449574),(1152,9335174023512558469304),(1153,127558718431395),(1154,8389304373),(1155,8389042196),(1156,32040334703973305313345580),(1157,68725987065941),(1158,6308945990),(1159,6912614447),(1160,1148555905367113890),(1161,5839167517),(1162,1153052362061512877),(1163,8389042224),(1164,15033172031),(1165,1122326),(1166,9076843046387410395302),(1167,8560320698775009263749),(1168,5838725128),(1169,56629748113444),(1170,4026900497),(1171,562996686692261908),(1172,139651399213097),(1173,139654688596052),(1174,43985364631593),(1175,1237000),(1176,454914145604223049),(1177,98531513046213137300832328),(1178,563017029335531597),(1179,218254266122244),(1180,454914145604149268),(1181,1450046),(1182,108308070047764),(1183,9335065910730000933012),(1184,40136872591401),(1185,68725987065885),(1186,40135395975206),(1187,454914145604149301),(1188,139103590490275),(1189,5704687652),(1190,68725986951197),(1191,53332488560657),(1192,68726725247027),(1193,563009333827764284),(1194,17249017980),(1195,851279847053607069),(1196,1143993476699529289),(1197,68725651431484),(1198,563000536661000252),(1199,1122324),(1200,1139538264443338916),(1201,262473513614020486333089488900),(1202,1564845),(1203,1139547611433074872),(1204,454914145604149277),(1205,436895898602283028),(1206,16912449599),(1207,5839142982),(1208,563003285574426692),(1209,53332622876701),(1210,140204444156073),(1211,1148557009912316090),(1212,222656809050118),(1213,9408961001457938341975),(1214,2150190451166549817763146202497028),(1215,1220630),(1216,527425932573040667241065750621),(1217,9445881522749001547966),(1218,1753111),(1219,3154370577),(1220,14227767319),(1221,3556835333),(1222,3557081119),(1223,5839044646),(1224,1134975282328625239),(1225,4899282966),(1226,3556950035),(1227,1134975281657356329),(1228,3557007368),(1229,657599221734236168),(1230,454903698095939622),(1231,4026867729),(1232,756658069886918696),(1233,1144039663100141637),(1234,67625804152854),(1235,495452589698629654),(1236,46733808017437),(1237,136904701649080),(1238,454910296507842580),(1239,8388976657),(1240,56631425687559),(1241,1121527164602982497),(1242,4161134609),(1243,1153052362061488190),(1244,222108462866476),(1245,1153052362061488319),(1246,1153060609606852796),(1247,463918595878494230),(1248,218257957240850),(1249,9408956492909435781240),(1250,136905774145577),(1251,1143967637907890261),(1252,53332153065545),(1253,1040457422433992870),(1254,1139548711145636009),(1255,1148554809680076895),(1256,16644546680),(1257,56631627399206),(1258,30528513220562076968484884),(1259,77380661402821425928437922),(1260,1153058409308528824),(1261,262471701406067351385574809604),(1262,262473514794756239832910438404),(1263,51682885550111),(1264,7859141737249454235781),(1265,13422362687),(1266,56631627472937),(1267,8388861981),(1268,9445872506201682968733),(1269,16643981335),(1270,14831853662),(1271,1751958533391728684),(1272,846777897163571333),(1273,1153052362330144830),(1274,126455515504777),(1275,53332018757661),(1276,5704491030),(1277,56826302738913760392159300),(1278,382843355748802580),(1279,136347495702615),(1280,633901773084911518939671339176),(1281,26642407428),(1282,8265105201110352314453),(1283,8117535783463230546077),(1284,60480052568105),(1285,53332488708127),(1286,6510313551),(1287,109957001838645),(1288,77380661434350473959882838),(1289,29140078370836),(1290,9408979005958091751510),(1291,1153060608197230779),(1292,1026940575633997924),(1293,9408974510600371904551),(1294,507923),(1295,53332421550148),(1296,9445881522747390746814),(1297,53332421550111),(1298,454917444139032612),(1299,5704507411),(1300,309517050082244055185573969926),(1301,7896161282199799799849),(1302,253972),(1303,77380587633854580723564701),(1304,9335047913926496157736),(1305,56631627227183),(1306,990910129817288852),(1307,262474420308403212803259949060),(1308,127008962420909),(1309,463926292795433001),(1310,14362001471),(1311,117653516132393),(1312,222653050953734),(1313,26642653207),(1314,4021840607618468773892),(1318,6912622639),(1319,4161183775),(1320,68725986992208),(1321,16912310332),(1323,140203236565190),(1325,9445804950007443751057),(1326,1067478469435760772),(1327,68725651243067),(1328,68725651152941),(1329,1220616),(1330,68725987041367),(1333,4575283472122610548780),(1334,4575283473772683313201),(1335,1148554809681100897),(1336,32040076400018327283007504),(1337,32039854998555396720361488),(1338,8389361709),(1339,4021845115616411033608),(1341,16912310325),(1343,110016861820443818581393452),(1344,253960),(1345,37782953708079925550268453),(1346,68726255427661),(1347,8389091359),(1348,1148557008100319422),(1350,8389361723),(1352,5704589317),(1355,463924644064911433),(1356,3557007382),(1358,1153061707239112879),(1361,59380540940356),(1364,4501446957881608257557),(1367,14610384314611744284750),(1368,335879),(1369,5838807047),(1370,7859209291242790887558),(1372,1139536614974103716),(1374,56631627014151),(1375,68725584339012),(1376,9335174023513095176360),(1377,74357498236005667501834374),(1378,4228177928),(1379,25841275027464),(1380,53332018831433),(1381,393247),(1382,9408974512256620175567),(1384,756658070088278056),(1385,117654657089577),(1386,139104932913336),(1387,32946918275626545650696196),(1389,9408884439714182586569),(1390,1153061709118496990),(1391,8389115957),(1392,8389115949),(1393,262474420308403212803259908100),(1394,9445881514501254799550),(1395,6913040431),(1396,563005485335814217),(1398,1153061707440578750),(1399,70126147096801536703266948),(1402,47833655091220),(1403,574468863618817452035002777672),(1405,14905446626656480796713),(1406,5839167541),(1407,5704687645),(1408,8389042207),(1409,8560050449808729710601),(1412,633901773896622323921227030709),(1413,29139474292756),(1416,9445804952206936891567),(1417,3557138452),(1418,1139534415481462938),(1420,8781695141207319584934),(1421,68726725247029),(1422,1148557008569802909),(1425,1564732),(1426,9445881511201579065520),(1427,56630687735849),(1428,1139536614907412668),(1429,140204712960220),(1431,1148554810687815864),(1432,563005483322351657),(1434,140204444541157),(1435,9445881521099734106289),(1436,163859),(1439,981901280825409620),(1442,1148545463832068262),(1443,887308094182588581),(1444,1040457422299799716),(1447,563003285440069692),(1448,1139538264443093156),(1450,6308945982),(1452,563017029805056045),(1453,563000534513369133),(1454,454911396825079828),(1455,9999818793),(1457,130298906689572),(1458,1148544913942175945),(1459,2751627281),(1460,1153061709319610556),(1463,16644513833),(1464,140204712976574),(1466,1819512527668027438),(1467,851279296895164548),(1468,611612505554079163135789801636),(1469,1148554809748234424),(1470,8449599694789079015572),(1471,140204444541154),(1472,1139532216055480348),(1473,109957673050184),(1474,1130524467044843668),(1475,14831853648),(1477,55528894308372),(1480,454892702778163205),(1481,123151745458229),(1484,9445872497402972487837),(1486,9445777914665784180911),(1487,9445872501254350430382),(1488,70125372315538792245166215),(1489,5839044627),(1490,56630687899667),(1491,1139536613296603300),(1492,4094124070),(1496,6308945939),(1497,237713202851742565558676144132),(1499,5838782483),(1500,68723436593188),(1501,6308945958),(1504,981897982156275784),(1505,9408852905719624155286),(1507,139649318838357),(1509,4899110929),(1510,30830486416546749686530052),(1511,1148544911861424294),(1512,1022438075987951764),(1518,8412679160296561352741),(1521,1148557009912447198),(1523,1008926177124515936),(1524,9445872507302469804233),(1525,32039854985043494433767428),(1527,1139540463332327612),(1528,9445872504003733618864),(1529,1139536614974365892),(1531,136347495620646),(1533,8560329705974398263431),(1534,14610298741271156154444),(1536,5838979125),(1537,55529364168745),(1539,140203236565158),(1540,454892702644117512),(1541,56629010014249),(1543,56629748170793),(1544,9445881521099197178046),(1545,68726724984891),(1546,9076870068535266394199),(1547,238717171281338376),(1548,815249400095998013),(1549,563005484866117705),(1550,262472003637495232341699772420),(1551,46732801286149),(1552,92364815532040),(1553,3394583752918373408805),(1555,9408979025202364457129),(1558,116554071703602),(1559,16912310364),(1560,77380587498732843107631140),(1561,68726725238869),(1562,454910297112125460),(1563,40135395975204),(1565,1035941177416278183),(1566,56630687998025),(1568,88255311515560969450618884),(1569,8389042212),(1571,46733808074805),(1572,77078319064778147395240038),(1577,2662693),(1578,9445795942808659026095),(1579,129757876101316),(1580,10939580516),(1585,1135006070466060309),(1586,52232104517700),(1587,15033172021),(1589,9445881522747390468275),(1590,434207),(1591,1008905279020638229),(1592,563000534983155748),(1593,139653077966920),(1594,67623992074276),(1595,51683154124822),(1598,1117002668415320073),(1600,1153060608197550268),(1601,76473745614135025456554168),(1604,140204443983974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752866 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30724bec21312f9 0xf54011836d01a2 0x3a426180ef07ae 0x2a44b589f712e6) (w 0xe3c261496b88c6 0x283650687ac948f 0xe3401f830b1799 0x299442384c106de)) (q (w 0xc2e00f80ed0936 0x7461ab8bfd03a1 0x1dba1b7c0550fe5 0x2cfa423c76b00aa) (w 0x1fa2524c00700aa 0xd5a525c7f900aa 0x131c3fc4a55892e 0x21fe43f87f4898f))) (q (q (w 0xeca3f3c7e70fed 0x115e311845710e6 0x2122311c8730239 0xfa400d484984f2) (w 0x29662d588c487d3 0x299e3d386330fe9 0x1fd208cc119101d 0x7dc48b4a6980b2)) (q (w 0x29f6112825494f3 0x8b2545c28b0d05 0x1643964a5994b2 0x72c3e84a8f8e56) (w 0x2a4e42287f70fc6 0x17920e5c1cb1035 0x10b43e94a958006 0x15ec2de8c109537)))) (q (q (q (w 0x6241bf4a9f96fe 0x123459f437f8a26 0x1e9c3e84aa188fa 0x17d454a4aa58fbe) (w 0x200c4e387ca954f 0x271e5e388028f97 0x13ec21a851f1021 0x147e40189c70f42)) (q (w 0x200c3f089c70c95 0x15c43ad451f8a3e 0x271e215851e8c97 0x20e4555c32d0eb5) (w 0x1e1c2bf895710fa 0x45c3f083eb1062 0x179428f84070006 0x45e4e388110c96))) (q (q (w 0x164404d895f0329 0xc842e28513047e 0x225c378816f17f6 0x9dc5a741959082) (w 0x94c28f81950b23 0x192c2f288a712aa 0x45c3d0852b0b9a 0x268a0cac9c71022)) (q (w 0x1e840ca82d303fe 0x45e32585e5022e 0x1ee40ff802b0e09 0x147426885cd114e) (w 0xac09187a08057 0x1f8432585e507d6 0x2072015c1170e76 0x1cec231802b12d2))))) (q (q (q (q (w 0x1f844e38811022e 0x1fca015c51f085a 0x65a08bc02b0866 0xa1c46181239236) (w 0x35411287a71072 0x56448d8190832b 0x84c41c8a79049e 0x7fe45385e50f4e)) (q (w 0x1e8224ac49518ed 0x173406a801303fe 0x1fcc29184271006 0x200c06a89930056) (w 0x45c3f087f3084e 0xac49541ff8056 0x45c49487a08a3f 0x48a08bc51f1006))) (q (q (w 0x63a091c21d0d86 0x2e437888c302de 0x8f412089e104ee 0x6542f287870246) (w 0x7fc2ee85db0026 0x200c01587f301aa 0x1a74015c1170a3e 0x48e02c874a822f)) (q (w 0x1f9208bc253022d 0x161c572419594d2 0x147e14388aa83ff 0xaa2edc9cf0055) (w 0x27ea2eec4d116fe 0x1e3a2c8c4610b22 0x7ca34ec78d05b6 0x122c39647058c4a)))) (q (q (q (w 0x1ee6485878e8f4f 0xb320f8c01103e1 0xb543cf48418e66 0x1b36366874e85ab) (w 0x1fda44bc8830fe9 0x2a043a648c39456 0x242c3cf491b80ca 0x137c2aa89f29253)) (q (w 0x15ec54f84cb0552 0xac291862b16fe 0x201421687d305b6 0x14ac453492b8856) (w 0x10ac49587e492d3 0xf2c13a492b8bba 0x16f430c841d0e26 0x17343158b7f0af6))) (q (q (w 0xac3fa80d50a52 0x1fd40ca80930f26 0x24ac2ee8809086e 0x26ac12980728127) (w 0x24c2039c4350bca 0xc041e98b5d0ec2 0x3542088073060e 0x4bc60c419587a6)) (q (w 0x139452982110136 0xb6c1e985b316ba 0x6542a4854b0a8a 0x1ce2fb85e500e6) (w 0x1e440cac2531355 0x179403987d10f52 0x25a43c84073886a 0x18cc02c87d10f52)))))) (q (q (q (q (q (w 0x17942e680730232 0x124c3664073886a 0x2dfc2bd85bd0c32 0x1fdc40e86370b9a) (w 0x24ac2ee809300e6 0xaa454f802a80e7 0x19422387e28127 0x9d63f284350f9e)) (q (w 0x1f9413a81950f1d 0x1ce2f2892b00e6 0x6562c384b311b1 0x1e4c219848f0fa5) (w 0x1cc21884270fea 0x86c21c86c480e7 0x45c03942758b62 0x148c11940738bca))) (q (q (w 0xaea08bc0730056 0x179445381170c56 0x11b2183c52b0b9a 0x225c25884b3136e) (w 0xaa425b85e516aa 0x18ac2918307022e 0x29bc249857b166a 0x179459a803900e6)) (q (w 0x5c0f8403980e6 0xaea21cc3e903e3 0x296a01cc1170072 0x1e24163870f03ee) (w 0x15ec119862b0552 0x1fac29180730056 0xe43e7842d0fc6 0x15ec49d8572822f)))) (q (q (q (w 0x1c3c1e5802b0a46 0x1fc41388093083a 0x10b43f180d5022e 0xe4183878f0f9e) (w 0x1f444bd802a8127 0x1cc0498433084e 0x23b2049c0390a46 0x1cc2f288830006)) (q (w 0x15fc35640038072 0x26cc3d88a391612 0x18c4129800309a2 0x17dc02c852315aa) (w 0xe04980730bca 0x45e2ba842d0fbd 0x8ce23085db0979 0x24c1f58003022e))) (q (q (w 0x1f42001c0730072 0x1f8a01cc433084e 0xe601c87cf085a 0x105c258837f1781) (w 0x148c312842d09fe 0x1d2a039c57b15aa 0x29bc12a8073145a 0xa3c01c80af15aa)) (q (w 0x1ce0158003044a 0x17dc55284350fe9 0x24e0018225051e 0x1cc049842b1535) (w 0x24e097894a80e7 0xb6c1fd845501b1 0x1fd421887e3015e 0xa3c3fb807314ce))))) (q (q (q (q (w 0x2a6208bc003044a 0xc147872d130a 0x9541cf800a8577 0x7ac2918ad5168a) (w 0x3242c4898303ce 0xaec2458a2f03e6 0x1dbc039832b0b9a 0x18940018225051e)) (q (w 0x45a005c02b0bd2 0xcac0058437096e 0x9dc425400b80e6 0x17ac08bc6110193) (w 0x10dc31987e30e7a 0xc14780730656 0xa3c08b87e283cf 0x5b412a42bb8006))) (q (q (w 0x17b40da858b0a22 0x27643b781e70576 0x14742688633056a 0x2c039832b086e) (w 0x17340018225051e 0xb4c13b89fc83cf 0x79c2b687730c2a 0xc14787e3015e)) (q (w 0x1cc19584370c66 0x24c3f141e78016 0x992049c003051e 0x79c22a8093127a) (w 0xc14787e3015e 0x10f43fa40938016 0xa3c00580930862 0x115c311400b8006)))) (q (q (q (w 0x109c039832b0c62 0x1542049c5f30016 0x17c4c541e784f2 0x1cc0d7800284ab) (w 0x11f44568b7e80e7 0xac31281950e3a 0x3a406685cd0016 0x9dc14286a30c22)) (q (w 0xac31285e900e6 0x45a039c003015e 0x21a439841178bd2 0x3243518a1908fa) (w 0x24c0018073022e 0x2c0158625032a 0x262454c40738b9a 0x654049caa10e56))) (q (q (w 0x1cc2e6802b0c4a 0x45e001800b084e 0x21b40f984b10781 0x18940ca8073022e) (w 0x2c213802b1912 0xfa2005c5cd09f6 0x141c3f840738442 0x109c001800b022f)) (q (w 0xa110c233032b 0x88421388c715be 0x5645a24195832a 0x10ac14381788443) (w 0x654001800b0232 0xc580874a82f3 0x2e0bc800b1002 0x56c33e84bf15e9))))))) (q (q (q (q (q (q (w 0x15bc10980d5049e 0x12fc33e41798426 0x656109856f117e 0x18ac0018365153d) (w 0x1f3a001c02b0016 0x2bf4218800b886a 0x18b42e588a70bca 0x10d421587d08057)) (q (w 0x1792015c53b0056 0x10d43f0423384a6 0x2e43e3402b8056 0xaac4f7425384a6) (w 0x97e001825e84cb 0x1ac215ac4b108d9 0x289c24e8a7300a6 0x242c52886b91446))) (q (q (w 0x33407683a1003e 0xaee4c085e480a7 0xc1e5d880cf0615 0x1a02185c9f10bc9) (w 0x33442c43659482 0x5940b386ee86ff 0xe7e02a878e82cf 0x27dc23186b30f99)) (q (w 0xf063cc87231016 0x142a1f4c5251631 0x2bc2d785ad09b6 0x107602a8790882f) (w 0xad221ec6b90e81 0x1d7c27f86390bfa 0x15433942b58ba6 0xc1e24d830688af)))) (q (q (q (w 0x10d4217839f0f39 0xe162928384873f 0x12fe3a082d51075 0x1eca26dc09b1459) (w 0x2f42f244e58562 0x160c588861a817b 0x10f63cc843c8a3b 0x109c3c7842d0f1a)) (q (w 0x148c22287908a47 0x14a623089a08a47 0x1792295c2871199 0x116425e421f843e) (w 0x20b402587ea8a93 0x23140dc8c748a97 0x8d614182350592 0x179214ec29d0bc9))) (q (q (w 0x8940e64145828a 0x8f611e85e4839b 0x1792120c2410bc9 0x90c2f2423f847e) (w 0x91612285e48487 0x179205dc0bb0bc9 0x2e42f240b7816e 0x5260a485e48173)) (q (w 0x1792152c2250549 0xa5c2f2421d843a 0xa6614c85e4852f 0x17920a5c14b0bc9) (w 0x89412b414f829e 0x54e112815284af 0x17920abc22502ad 0xa842f24237846e))))) (q (q (q (q (w 0x154644e85e48543 0x17922b6c8a70bc9 0x7242f2458792ae 0x162646f85e48393) (w 0x17922c5ca070bc9 0x1ddc2f245b39402 0x176e58e85e48b9b 0x2b022eec9e10bc9)) (q (w 0x89457745ed844a 0xf1e1e385e48be7 0x1792311c225168d 0x24fc2f2462d956a) (w 0x19ce1128c6e8c67 0x1792356cc6b0bc9 0x2de42f246b3912a 0x1bbe61385e48d9b))) (q (q (w 0x1792016c02d0bc9 0x89404b40f181e2 0x1d8611287b4812f 0x179211dc23b0bc9) (w 0xd042f2402f805e 0xa7e14f85e48683 0x2dda05fc0bf0bc9 0x8946314773844a)) (q (w 0x1a5e34b85e48eef 0x179207fc0ff0bc9 0x10042f247898f4a 0x8961128aa48803) (w 0x17923d2ca390bc9 0x94c2f245918b22 0xb8c45b8b9084a7 0xfe42d8850a85c7)))) (q (q (q (w 0x1fa2285c0230042 0xbc22f2c7ef0006 0x280c07542f189a2 0x2cc01482308f63) (w 0x14bc36a89bc8053 0x16941bd84f88dab 0x2ac09a437b8ac6 0x48e0918748826b)) (q (w 0x1ece2f280590ff1 0x17c62f8821d0b91 0x1ed610e82970485 0x2a2a35fc5d30d7d) (w 0x844b147c784fa 0x84c127822f02ca 0x12a423b8726845f 0x171c49289b888ef))) (q (q (w 0x2e8c15786c50c8e 0x6f443344a98366 0x17bc2588618837b 0x13943a445c78ba6) (w 0xcf602c833c8c33 0x93a433c5bb0481 0x1ff206dc15f01b6 0x13c2330c2db0cc2)) (q (w 0xbb617685630a62 0x2002441c1cf02a5 0x1e9e14382850f4e 0x13e22aec3790ab9) (w 0x30ca44ac5370296 0x1b221a7c34f15ae 0xb0c472826584ca 0x223408746c98166)))))) (q (q (q (q (q (w 0x260c0e3859c821f 0x225e60187f6838f 0x1dec5a7489d8f22 0x1dee230852b050e) (w 0x1572453c0f11005 0x66c5dc8543026e 0x22b42b0884c8337 0x26c43c44918922)) (q (w 0xb3c1dd83168abb 0x235c1f181f10be6 0x12d218bc53105de 0x2d9c3cf44b5817a) (w 0x26c43c87190be7 0x14c417783e116fa 0xe9c1e584c308aa 0x232444184f08e33))) (q (q (w 0xbbc38c82bf115a 0x1c661dd83c30a62 0x6c1a882cf0575 0xeec1e182bf002e) (w 0xafe5b387228577 0x1c0415f84690be5 0xaec331809b017a 0x235c26184550e32)) (q (w 0xaee1e583a705de 0x18423c8a6316f9 0x1e4400387110b86 0xaec2b0804b09e2) (w 0xf2c212853105de 0x1cb2030c3bb0786 0x2f4261846910aa 0x2e1c2128b7d0136)))) (q (q (q (w 0x2e1c2ae8b7c8577 0xbbc1d385310576 0x122c23c84908577 0x13c4097849e857f) (w 0xbbc2b08ba7112a 0x264440043518a62 0x130c260845506a2 0x109415d8061074e)) (q (w 0xf8c1f081f080c3 0x2df423d872e83e3 0xaee43c809b014e 0x203c5f3853105de) (w 0xeec0f8806110fe 0xd4621784250786 0x7c2a78bb30951 0x2eec06a885501da))) (q (q (w 0x6440ac886b176e 0xd440a588950b2e 0xd2429882ef07d6 0x1fd41e587131012) (w 0x1842128be70882 0x10bc1e183bb03e2 0x39425a872e8693 0x203c1e5871317ce)) (q (w 0x1843c9842510fe 0x10bc1e183bb03e2 0x2f9c29882ef0576 0x184212887f101e) (w 0x10bc1e183bb03e2 0x13943a640618692 0xaee40780e59012 0xd26217842510fe))))) (q (q (q (q (w 0xb92035c06b1741 0x180c2ff825d0386 0x269449b8bfd08ca 0xd2c17f84131746) (w 0x57c06a805100ba 0x102c4b7405d81da 0x3545dd824f0b62 0xc1c02e874082bf)) (q (w 0x1760af80d50656 0x17440f81610f31 0x14c4177826702be 0x176025834900c2) (w 0x4c603815902bd 0xbbc1f5805d1692 0xafa02ec0610a62 0x189c595859b0746))) (q (q (w 0xbbc2b085fd0cb2 0x1a4a0afc42f0a62 0x13943a541c38b6e 0x200c0af880104cf) (w 0x109402e815f8ff6 0x310c0a5405d80c2 0x10940af42bf825e 0x144223415f80c2)) (q (w 0x70c15e834b06a3 0x1ac268815f084a 0xbbc298806100ba 0xd440af42bd8b02) (w 0x6442ca80a286a3 0xaf42c683510696 0x174030842500d6 0x13e426885bd0b6e)))) (q (q (q (w 0x2f42035c53105de 0x12f4074809b08aa 0x126c21282ef130a 0x1c72051c34902be) (w 0x115423d8605051a 0x28c3ac897f17a2 0x155403588ad130a 0x12c298810d09f2)) (q (w 0x1ae177842502be 0xafc412828312f9 0x217c1158c2f04b6 0x1344445809f0156) (w 0x3540a58213025e 0x222c04d8bd108aa 0xbbc035812f0296 0x1ae0af804b00ba))) (q (q (w 0x16a44d2840b081d 0x155406a80610bfe 0xbbc1f5801309f2 0x57c02588390a62) (w 0x150c148822e80c3 0x26c05e80eb117e 0x11542348bd10e76 0x13e406a855500c2)) (q (w 0x4c41c8831104e 0xfac26a84d100d6 0x5d41a4853105de 0x1860af804b00ba) (w 0x2b8a035c3e1062d 0x30bc15f88250506 0x5646038b7d08aa 0x230411581dd04b6)))))))) (q (q (q (q (q (q (q (w 0x26c04f80ab1802 0x4c097804b1116 0x52c035821307d6 0x17420485311192) (w 0x57c06a806105da 0x1864ff880c80bb 0x203421289ff0ffd 0x176219805d085e)) (q (w 0x5640b08c071045 0x182462a858880d7 0x4361438a588147 0x4460888ab30da1) (w 0x108c3c8804b097d 0x7763178aec82bf 0x11dc08d808708d9 0x7746108051107e))) (q (q (w 0x10bc3c681f70f42 0xaa40af84230f22 0x2482115c2c30592 0x8be08d8741107e) (w 0x1b2c27682170f2d 0x8bc01784b70c5e 0x10bc0af84810f1a 0x115c115828704ee)) (q (w 0xbe3d084230f22 0x1e4a0afc14f0485 0x1d02017c02f088a 0x250a115c79909ca) (w 0x178c26186e7071e 0x28c2117c4690c06 0xbc3c882b509fe 0xbe3d0822b0f3e)))) (q (q (q (w 0x148c3c9418d831a 0xbe017879d031a 0x8520c6c5cb0e09 0x18c408e421584f2) (w 0x1e845958928823b 0x7ca12dc02f0f1e 0x211431485d3095a 0x19f215ac02f0ebe)) (q (w 0x261c42c80ad0f5e 0x1c1c39c8a87135e 0x1e343cc87270e82 0x249a15ec02f0f1e) (w 0xaf439182d51016 0x1e7c017878f0852 0x1e4c3d084ad056a 0x1e7215ec25b056b))) (q (q (w 0xbc3c7805504be 0x10d441e878c84bf 0x1e441e980550f3a 0x1e3c12d8793057a) (w 0x13a4077425b805e 0xafe01787b8857b 0x1e2c31787c508d9 0x1e44071851b0af6)) (q (w 0x1e74017878f00aa 0xafc3c942d58006 0x1e8459582d50f3e 0x159212dc25b0f2e) (w 0x15ec3d042bf871e 0x17fc35e87a085db 0xbbc2aa80fe85df 0x144426781eb0ef6))))) (q (q (q (q (w 0x134412d849305da 0x1e3c3cf84610baa 0x2cac3d042ed805e 0xb543d042ed85da) (w 0xb5628d82ed0f26 0x2c445a85b1028d 0xbb62148792828f 0x291a177c65b09e5)) (q (w 0x1e3c39183c108c6 0x12743a04317805e 0xd2e595879e8693 0xbc3c787a114a2) (w 0xd2a1a8c4290f26 0x16b4409434b8012 0x27743d783f501da 0x1ac43e680ad0d6a))) (q (q (w 0xd4425c834b06ae 0x13543cc8741092e 0x1e4c19587a104b6 0x1e5c017878f0852) (w 0xd243c9434b85aa 0xd2e1a5825b0852 0x2b441a8c2b310f5 0x1e3c3cf84610f32)) (q (w 0xebc52843bb805e 0x101c12d879f0776 0xd2c3c682d50f2e 0x1e84595802f0f1e) (w 0x96e15a825b0692 0xad6017878f083a 0x10d412fc25f0f19 0x1e7429187930f22)))) (q (q (q (w 0x1d0212dc25b056a 0x190215ac72313ce 0xbc3c787991016 0x120c23a846d0716) (w 0x11543c682b50f3e 0x8ac3cf42b584b6 0xb72115c25b090e 0x1e6404d85cd006e)) (q (w 0xad201bc02f0f1e 0x10442f422b8456 0x2d6c36442b591e2 0xb56143852b0426) (w 0xace24b849d0565 0x1e34115843d0f25 0x1f32115c02f0f1e 0x66216ec3fb06da))) (q (q (w 0x2a0435b8acb0102 0xb7405080ad0e82 0x11543cc84bd071e 0x1e3c115832b04b6) (w 0x96c22a84c3005e 0x1e4c1cf822a8333 0x10a43c8425b8332 0x6643c9825b0693)) (q (w 0x147415141998456 0x8ae1e185671146 0x288c539425b88da 0x1e6426187690722) (w 0x1e5c266802f0f1e 0x96a1a5c1990f2a 0x1d7c27f86270bd2 0x1e6c159425b8ba6)))))) (q (q (q (q (q (w 0x124c35487970696 0x1e8419584611216 0xace3cc802f0f1e 0x3ec2c181030369) (w 0xf9425885c71162 0x189c12d80fb88fa 0x1d043d082b30f3e 0x90a081c2ed0ebe)) (q (w 0x76403c425b8136 0xb2159c2c30592 0xbc3c7809b015e 0x2cc171402d8332) (w 0x228c23e846c8167 0x13fc31385030d32 0x19ec63284ba85c7 0xa2c012813f0cd6))) (q (q (w 0x2d3c54283fb0ffa 0xb8c3cf84610e4a 0x1e5434e8799143e 0x1e3c081878d0332) (w 0x308c3fe42e3805e 0xb8e17187a085db 0x1e3c1bc82ed188d 0xbc081869d0f1a)) (q (w 0x30d2176c1990f2a 0x154c2d686ab0242 0xce42a084df007e 0x1e3c17687690666) (w 0x40c34e878d080e 0xd340cc8795005e 0xa8412c85b2807f 0x2a143cf8635090e)))) (q (q (q (w 0x1e54017878f0006 0x48617187930332 0xdc3fe812f0c65 0x2a8c2ab83790f3e) (w 0x40c34e878d0f1e 0x1e4c0cc8795005e 0x4843cb834d05c6 0x25e432f4037807e)) (q (w 0x2af44ea803f815a 0x8420c412191b6 0x117a075c3f901d6 0x4fc20c879f0cda) (w 0x48407580ad005a 0xdc17187930f32 0x7043c684cd024a 0x1a74551878f11b6))) (q (q (w 0x6643ca802f0206 0x2cc20c83f8805b 0x1e3c3cc802d015e 0xdc017869d0f1a) (w 0x40c0cc8795099a 0x841898448805b 0x19c43528c410002 0x28941ea83570cfe)) (q (w 0xe3422440b38b5a 0xf412740eb8672 0x4fc335863b0076 0x70405980eb0042) (w 0x16b41eb8a2509be 0x101c3c787990b62 0x1e54017869d0f1a 0x40c01680370332))))) (q (q (q (q (w 0x1a741ba8c408043 0x6643ca8c35004a 0x40c3c6802f0f1e 0x4541ba813e807b) (w 0x1e7c012803d0b4e 0xb8c3c9812f0c66 0x1e540108c350136 0x1e34017878f0332)) (q (w 0x169c08a403d8206 0xd5c3388c41027e 0x1e7c55f803d01d6 0x1e6409780250c66) (w 0xdc17187930d3a 0x1e540108c350136 0x1e34017878f0332 0x10c42c403d8206))) (q (q (w 0x2abc44386a70626 0x18d415086148087 0x20604082c88167 0xedc04080430891) (w 0x19fc35386bb0aa6 0x2f0a021cabf155e 0x215c30f851902e2 0x1e84256862f0af6)) (q (w 0x1e82040c5d505fe 0xccc1d587070ec6 0x1e7c33080430102 0x139c26585550166) (w 0xfd422a803d09c6 0x101c3c787990042 0x1e54017869d0f1a 0xdc17187930332)))) (q (q (q (w 0x86081802d0f2e 0x13642fc82271551 0x254c3d189fd12ba 0xbc34e878f050e) (w 0x8408181990f2a 0x18d424380d8805b 0x1e3c010802d0f3e 0x6643ca802f0d3a)) (q (w 0x8608182e30f26 0xb6010839f0f21 0xb4010825f0f21 0xb42948792805b) (w 0x1e3c0108791067a 0x244c3c74021805e 0xd240108723005e 0x23e42418438805b))) (q (q (w 0x23d40f984d30be2 0x4143ae86ad0af6 0x275201bc4ad0ba6 0x1e3434e89a90152) (w 0x1e3c0cc8795005a 0xb60108723005e 0xbc3c7831712e5 0xb43c980210e46)) (q (w 0xb624188a08043 0x2052017c4a70f81 0x154201ec7d900e2 0x27e43968487139a) (w 0x1c611984310fc6 0x1c402c89750fe5 0x48c1198431019a 0x12c41b40718862))))))) (q (q (q (q (q (q (w 0x20603888b91006 0x10ea059c83b0245 0x18d419580710102 0x9dc02580b280e3) (w 0x1fcc11989748103 0x10c43ab40b390b6 0x16413b883b0166 0x9dc34880710102)) (q (w 0x10c4242407180e2 0x2ce21887fe8103 0x1d2a040c0710102 0x1df43a440d98ae2) (w 0x1f8a08ac0590207 0x20408a80d981b2 0x84c43a408180e2 0x48a090c071022b))) (q (q (w 0x204090804b0f86 0x2ca038c0710426 0x3f43d9408181ea 0x20442d88c30006) (w 0x20603880210656 0x82059c17d01d5 0x842478071147e 0x34431d407180e2)) (q (w 0x25b447840d1818e 0x1fcc02c88028243 0x13cc2de860e827f 0x5c62b0852f0c62) (w 0x175c04084350fa1 0x66631888031422 0x6643fa88971529 0x9dc61842278a5e)))) (q (q (q (w 0x2664396848b044e 0x13345498bdd00ca 0x14e43fb8a950fa2 0x18c400187f90a5e) (w 0x89e0ba81990fea 0x18c44618b6313d1 0xc3fc84cd09aa 0x2bc01c425f826e)) (q (w 0x8245ce800685c7 0x1dbc3088b990bd6 0xe2c3d642099146 0x82422a847d000e) (w 0x228c3fd8b670e22 0x89c01c82e30fa2 0xa14396825f0c62 0x714311420984ee))) (q (q (w 0xc47181710daa 0x8243fb41718c62 0x5d4113827702e2 0x2272104c23102e3) (w 0x1b943f1848b0bda 0x97e0b88175015e 0xd0c3f142098412 0x47427c845507fa)) (q (w 0x8240978bdd0ac2 0x89c0ba817104be 0xff4453843682e3 0x4742b0876f09f2) (w 0x5d40cc87f5152a 0x229a08ec22702e2 0x1fd454a876f00ba 0x24020b8c1710332))))) (q (q (q (q (w 0x1f420ccc87d046e 0x47409781711246 0x15b208ec0030ff2 0x8429d8631111a) (w 0xd45c24171823a 0x21840e281570062 0x9dc3d3888f0c22 0x8429d86310006)) (q (w 0x5c44728171023a 0xcfc36b4031825e 0x1b9411640358766 0x122c10987a702af) (w 0x8cc433856c82e3 0x14ec31883ff02e2 0x5c6018811d0042 0x17740c7816b0ded))) (q (q (w 0xd0414f85bb0d86 0x1dbc119856d04a6 0x820e2c53b0c62 0x43e2ec811d021e) (w 0x1fc2c28b2303e9 0xf8c16781f102d6 0x1dbc0d68207012e 0xc40e2800309a6)) (q (w 0x43c2198a5d0ace 0x18c4306811d0042 0xa8c0ab407f82e2 0xc40e282130ede) (w 0x18c4308811d0042 0x634401415782e2 0x7c42c285730736 0x1fc00681cd0b92)))) (q (q (q (w 0x159c0ab81ad040e 0xc269876f0c1a 0x714318853b021e 0x474010803102e2) (w 0x342f48802801b 0x191c5018994801b 0x2e640ea8b750cfa 0xa1413c82830e5a)) (q (w 0x81401a800d04aa 0x5c40e284330fa2 0x18c43b787fb0062 0x364006c11d0042) (w 0xc411988a48063 0x3408e80210a76 0x18d45088802801b 0xd60cb80208063))) (q (q (w 0xcf203fc14b0041 0x91c38140d992e2 0xfbc541410f8e8e 0x52e17f8220823b) (w 0x70c15481b304a2 0x17442bd80d5182a 0x5c64dd861a82af 0xfa20cbc62d0485)) (q (w 0xe1c00341ad8afe 0x2a449340078896 0x71600187f88153 0x1c3a0e6c7a90fa1) (w 0x7d6388871700aa 0x8261e48531115d 0x2202016c6350059 0x237454a42218a66)))))) (q (q (q (q (q (w 0x1a5421486fb044f 0x8437c86dd080e 0x175418c8ac2845b 0x8b6168822d0a4a) (w 0x158429882ef17e5 0x1b7a116c2d1045a 0x8de06a80211326 0x924129c2590511)) (q (w 0x175c42388d70dba 0x17dc16580210d2a 0x92637b823701aa 0x8dc12484350efd) (w 0xb2a11bc2cb0dee 0x4b40ee42499206 0x92417b807705ea 0x1f2421482cb0ba6))) (q (q (w 0xd5a096c6f10856 0x156455f8887076a 0xfe41ea8a708493 0x9243c186431796) (w 0x195419a838d0612 0x108c37182f706d6 0x146c01086f900ca 0xb4c34a812d0a66)) (q (w 0x10a436f84b70596 0x4b421182fa825b 0x12c040412d8852 0x2f3c36786f88103) (w 0xd641918129046e 0xbac36f80810dd6 0x18bc179812d0dee 0x1be2040c2cb0f0e)))) (q (q (q (w 0x10bc17c42498bce 0x18bc36740818102 0x235c36f878718b2 0x1bdc165808109aa) (w 0xac11b4081825a 0x14bc48182f70656 0x1b8c02a877f067a 0xb2c09686f70102)) (q (w 0xac21a82fa8057 0x20437180550efe 0xae165812d0dee 0x28a2040c8f31529) (w 0x3cc40b8a6b007e 0x29aa01fc1c1099a 0x2bc1fd846101e6 0x2a8c0e08081007e))) (q (q (w 0x1be42668a1f11b6 0xb2c16986951136 0xbf41b586dd05f6 0xfe371802b0df6) (w 0xac37d82d301b1 0x1bc201fc03f0dc6 0x1bdc01f812d9196 0xcd211bc2cb0f06)) (q (w 0x1bfc4a080211606 0xb4428a826305fe 0xb2c094865b05a6 0x2a5212ac02b0df6) (w 0x95429380211662 0xb4c2ea889b0dbe 0x1bec11b86dd0dee 0x152212ac2cb0056))))) (q (q (q (q (w 0x1a1c33f825f8886 0x2b9c15382c90406 0x1a5436f812504c6 0x704266803f0596) (w 0x1bec551855711b6 0x1b7437c82d30056 0x95437c8081084a 0xac37d82d3046e)) (q (w 0x20601f86f70dba 0x12c37583070e7d 0xfc19580810d2a 0x8de165802b0df6) (w 0x8dc12ac4330efd 0x92211bc03f0596 0x92604082d30006 0x9240ba8b3104a5))) (q (q (w 0x8dc36f80f50dd6 0x1b7416582d302ea 0x1a2a11bc081007e 0x1be436f84cd024a) (w 0x1440c885270a7a 0x155c06a849501da 0xa9c164895303ee 0x196c169804b0dd6)) (q (w 0xfc36e82cb0252 0x84040802b0df6 0x10cc3b34249846e 0x64410786ff00c6) (w 0xfc094865b00a2 0x1dfc11b80210a76 0x20201fc2cb0492 0x1cfa01fc03f1336)))) (q (q (q (w 0x258437582cb1602 0xb4432d803f0a5e 0x263c0b080208103 0x1bdc18282890466) (w 0xb4432d8961084e 0x1b7c00186f90a5e 0x20401f82cb11ae 0x10b406c86f68103)) (q (w 0x240c04086e305ee 0x1bec16582d30a5e 0x96a040c03f0056 0x11845a783fb04ee) (w 0x366095846111a2 0x1b7c010864308a1 0xb443c189491572 0x1b8c165803f0cb6))) (q (q (w 0x196c16986e301b2 0x366165802b0df6 0xfc165851b0e65 0x36415382ca846f) (w 0x13a44d880ec8493 0x11641ab86b10c92 0x169c302812508ca 0x27c05582490c02)) (q (w 0x1b7c11b86f90aaa 0x1bec01f80d911ae 0xb2c34a82d30056 0x6440288ac48493) (w 0x1a3c2bc80210a02 0x22ec16487ed03ee 0x169c09286af0de6 0x304c300846508b2))))))))) (q (q (q (q (q (q (q (q (w 0x92412182770c0a 0x4a4095855509d6 0x1b7c11b86f90136 0x1bec01f80d911ae) (w 0xb4c32d82cb0056 0x20412c41258d2a 0xb2c095865b0482 0x178c5ac8a7e8493)) (q (w 0x1924374835708b2 0xebc124809f0156 0x250432a83030612 0x49446785330042) (w 0x1a5404d82370df2 0x36446b86df05a6 0xfc26a802b0df6 0x257c0c841258596))) (q (q (w 0x11440108533041e 0xb4c13186ff0252 0x36446b86df0cb6 0xac37d803f0596) (w 0x4b4385402b824a 0xb2c06c802b0f06 0x28d2015c0810f92 0x1944cc872116be)) (q (w 0x108c37d8a9507d6 0xfe01588fd080e 0x8401f822d0ecd 0x1c2c12a80f4807f) (w 0x1b7a01fc03f0dee 0x1bdc116864308a2 0x8401f86e3067a 0x1b1c378403f8dd6)))) (q (q (q (w 0x123415240818dd6 0xda42b386a30c1a 0x15b43c385e909fe 0x18c42e7853b0f6e) (w 0x69c16880810efe 0xfc37581b10256 0x1dc15c8368807f 0x6c40d585cb0bfa)) (q (w 0x1dfc3b586f10c62 0xfc37b870b00b2 0x1bbc378403f8dd6 0x1f0421980f50a76) (w 0xd6c1b083670096 0x25a03bc6eb007e 0x17a42e586990536 0x2a64378801d1702))) (q (q (w 0x12c3e0807701aa 0xd84167802b05a2 0x1bac01f835b06ce 0xb3435f86f080ef) (w 0xea450186b08103 0x124c25e84c108b6 0x30c02f86690102 0xfc34a80e901de)) (q (w 0x1e2400e84230df6 0x109436f86eb0056 0x23d204bc0770dee 0x107c37886270be2) (w 0xb4425e84930102 0x1dc37b84230df6 0x25c04d840508aa 0xac01f82cf0dd6))))) (q (q (q (q (w 0x1dcc47186f080ef 0xb44110856109ee 0x2e0420240818056 0x1bc204bc09b014e) (w 0x9dc1428b810d32 0x3bc074803b0566 0x25c34a80810dba 0xfc167836100ee)) (q (w 0x8203bc02b0dd6 0x15c43a240818a7a 0x152a06cc6e3012f 0x6401f40f5867a) (w 0x49626387b2807f 0xcf2095c35908e1 0x174078412d9216 0x69e410833c81e3))) (q (q (w 0x71a0d5c5450dc1 0x182c05141b18c4e 0xde31480368147 0x205a0e3c0ad0a15) (w 0x14ec0104221899a 0x82e1058020845b 0x820a2c1450041 0x14fc01042378a6a)) (q (w 0x94e29980208493 0x8212ac5210041 0x149c01042598a6e 0x98e296802084b7) (w 0x82107c20f0041 0x6240104207840e 0x1a603480208313 0x820a4c1490041)))) (q (q (q (w 0x5b4010416b82d6 0x5be0b7802082db 0x820a6c14d0041 0x62c010406d80da) (w 0x61e0c380208317 0x82119c2330041 0x644010418f831e 0x6460ba88fa8043)) (q (w 0x54a0aac17502a9 0x5d453e415382ea 0xa26063899482eb 0xfea14dc547066d) (w 0x23e0478aa314da 0x17243a282110b1d 0xb4437885d30bd2 0xd841b3873d059e))) (q (q (w 0x1bac01f835b00ee 0x84622c8a0a80ef 0x13d2152c4230df5 0x73c0a942a780fe) (w 0x13d20a9c4f109ea 0x4bc62141cf84a6 0xa1c03b42b380ee 0x31c447082308573)) (q (w 0x2c6c470810c8597 0xb2c09784f70aaa 0xb8e0f581908597 0x22fa175c5cb165d) (w 0xb3428742b98572 0x1bc4168857b0e66 0x2ee4020865c859b 0x4dc4ce81851812)))))) (q (q (q (q (q (w 0x57437c404180ca 0xa04114851b0302 0x1b7416581530522 0x11444c9809f0082) (w 0xb44015869500ca 0x25c37184c507be 0x109436f415380ee 0x54e04b86e302a6)) (q (w 0x2faa0c2c25b0599 0x1e41b8809f08ca 0x133411080f3027a 0x76412f81850df2) (w 0x73c36e82c90586 0x54c37885d30566 0xb440158695050e 0x25c37182a500ee))) (q (q (w 0xc0457489da812f 0x124c20789df0b5a 0x21dc42c86ff0352 0x1bdc03b8695019e) (w 0x1c2437c413d812e 0xb3c41e81270252 0xb4401582cb07a2 0x1dc143842f0dbe)) (q (w 0x1d12093c0970dee 0x124c09386dd027a 0x10bc36f83990992 0xae4053801d0156) (w 0xd143a24127812e 0x2ee2094c11b0dfe 0x1b74044854314ee 0xb2c03189af133e)))) (q (q (q (w 0xf141e681f10dfe 0xac34a83a7077a 0x2ac21786df05a2 0x1dc14382b9013e) (w 0x1bc209ec0970dee 0x4a409e81270c5e 0x1b7c15c80a7003a 0xa4c04b86f7085e)) (q (w 0x156c302401d80ee 0x66c2da412788ca 0x27c32389370d1e 0x2acc26286e90f7e) (w 0x742088c2870222 0x1a1c2da820308ca 0x27c31f89370c92 0xa1c12f80790156))) (q (q (w 0x61203ccadf03b2 0x88437c81298ba2 0x4440e786dd00f2 0xacc56f823503b2) (w 0x1dc34a89170de2 0x7437d82d10056 0x7606c80970dee 0x1d12015c68d02a1)) (q (w 0x1de03b869509ca 0x88457389370b69 0x25e09486f080f3 0x1b4c1ec88850de9) (w 0x3665d283050d16 0x143c28c819104b5 0x4a656e857b0b7a 0x4f64148003103d))))) (q (q (q (q (w 0x54610582070369 0xba0a9c4611635 0xbcc27c402f8956 0x1a8406941858ac6) (w 0x25bc27e88c08323 0x4920d4c5ad01aa 0x496203828f0096 0x2620e7c04b0f9d)) (q (w 0x9dc122409981ee 0x74615488e881ef 0x5be18d816f0a25 0x954268814d123d) (w 0x1684421808083e3 0x35c18642298b4a 0x10441c9840e848b 0xa4634d82e884ab))) (q (q (w 0x7f434789b90f09 0xa9611689668527 0x1ef2159c22d05d5 0x1472002c005013e) (w 0x2da4306858906fa 0x134a15cc5e90ace 0x1edc510826b142e 0x12c456e86ad11ea)) (q (w 0x17a43b882b917ce 0x203c43f85d309fe 0xaa4605880684d7 0x21fc2588a2115ba) (w 0x51c40242cb8bd2 0x1f940588b0b026e 0x13fc1658be70bfa 0x300c40240b190fe)))) (q (q (q (w 0x1cbc45183ad04ee 0x9ac1658be70162 0x203c43f84ff0bd2 0x4de2c185c68163) (w 0xfe0078015007d 0x51e040857b02dd 0x1240da81450069 0x5b448e404982d6)) (q (w 0x584477416b84b6 0x5c00d807682df 0x120c23a80118022 0x2584432839c802f) (w 0x9bc2de815109e2 0x17dc01f888f0766 0x113200dc2530ac2 0x15fc0b582070996))) (q (q (w 0x32044b0426b84b6 0x94c03f80a304df 0x13e2165c5f7007e 0x158c166c25300fe) (w 0x1ddc3f842cf85ea 0xba628d87c485a3 0x15ec16f891503c9 0x72e0e587f083cb)) (q (w 0x42024c049031d 0x1345e142df877a 0x215c2e881290a32 0x12b456e85bd0af6) (w 0xf142b585a08253 0x4a6094831d0022 0x6400780150039 0xbae0ac88c0803b))))))) (q (q (q (q (q (q (w 0xb52176c5af0db1 0xec216ac72508c2 0x1d1c177c2b1019a 0xbde177874c85e7) (w 0xbe6313825308cd 0x10fa17dc2b90021 0x2c4c51b42fd8bae 0xb4c26582a68603)) (q (w 0x2912153c26901e6 0x30cc05080ad00f2 0x166444840ad957e 0x97c1558265061e) (w 0xa1c56f82350652 0x310c0128213149a 0x6f44dc4265920e 0x1abc3e382c90586))) (q (q (w 0x1c543a4430386ae 0x1d22186c7e3060f 0x128a187c7eb05de 0xbbc3ac43178752) (w 0xc9407c80e08633 0xd8c1ae85ef07ca 0x25e415e40e18ba6 0xb1c48786810cfa)) (q (w 0x5a07cca1d040a 0xb4415ec1f3020a 0x174c256801d0c5e 0xc6e2b3801085a3) (w 0xb4445f432381f6 0x6bc3f342d185fa 0xb443e885750062 0x1852168c2fd00aa)))) (q (q (q (w 0x18bc27f8569002e 0x6d41398b14864b 0xb419285830022 0x141c3d5875d09fe) (w 0xbf400e82d104ee 0x1f440388574805b 0x241417e8055005a 0x13fc00b801a805b)) (q (w 0xc6200dc62f006e 0xfc00d8037905a 0x74a00dc02d05fa 0x17bc008856b00ea) (w 0x7744eb861d028a 0x1d62e984ad0c5e 0xdec00883bd1649 0x74e317825300fe))) (q (q (w 0x275a139c29d00e9 0x174c256862f1646 0x82c4b2827285a3 0x20ec054871d05a2) (w 0x2a600d82fd005a 0xdfc565819f06bd 0x1d420cfc4e51502 0x28740cf875301f2)) (q (w 0x82c03a40f98552 0x12b431780f913ae 0x1cd427240758ba6 0xa3413e80750e3a) (w 0xbf405482770516 0xbca00dc01b005a 0x1da00dc01b0fb2 0x3e00c800f002a))))) (q (q (q (q (w 0x5640f82ef0ea1 0x1d2a00cc00f0035 0x6400dc7fb05de 0x18bc15e401980aa) (w 0xc3a016c5d3095a 0xb5c3a440198032 0x3ec115801080eb 0x174c2f4862709fe)) (q (w 0x19344c3867c8153 0x71c51380cb0f5e 0x3a40578b131092 0x207a07cc0af01de) (w 0x26e41a985471266 0x7dc3558417058e 0xd432486470db2 0x14401d80c70cd6))) (q (q (w 0x3a458980d1025e 0x2bc33c894b01de 0x84c203832b0102 0x20600c85d704ae) (w 0x5020e3ca4301d1 0x70426e82e718a6 0xa411889fd08d6 0x2bc1438593021a)) (q (w 0x1fc4054872a8053 0x18f400e8287050a 0x203a040c0810032 0x1d2a014c87f0052) (w 0x1fec00c832b01f2 0x1f8a07cc08100aa 0x20604080f90206 0x4425886ad0f6d)))) (q (q (q (w 0x189c07882b909a6 0x2a8a07cc5d309fe 0x1da081ca6d07da 0x2b41a8410d8292) (w 0xe3c0048a7505ba 0xda004c4c31216 0x283201fc03f01f2 0xf54081808f07e2)) (q (w 0xb641558261058e 0x3cc1108ae712d6 0x9c1a7408f899a 0xe3c43d82dd157e) (w 0x294448583a114ea 0x30bc02a832b05de 0x1d42013c5f708c2 0x30450680a100f2))) (q (q (w 0x1184617802705de 0x280a013c03f0bee 0x3bc074820300b6 0x19f432289790d0a) (w 0xb2415581bd0d02 0x202417b403f8586 0x20400c802700b7 0x884573803e804f)) (q (w 0xbe43fb808f099a 0xfe02a87fb0aea 0x1fd401f84610011 0xcac01387f90ff6) (w 0x2602a80810032 0x2600484290031 0x2600480550035 0x66230895b10c5)))))) (q (q (q (q (q (w 0x42004c009061d 0x1543fa401b8962 0xad40dd81e6804f 0xac4565883b03ae) (w 0x4744ae403f931a 0x2060e3867c80f3 0x1432047c8731655 0x56412d81210ef6)) (q (w 0x286004808f180e 0x189c2e381710021 0x1d62056c5e909fe 0x2b4060c82d007e) (w 0x96c2bd85d109f6 0x1e44a940f98012 0xb543e9880505b6 0x84c6218907113e))) (q (q (w 0x28407c8079850e 0x174405681208143 0x2841f4815904b6 0x28648280090af6) (w 0xefc0038b9f023d 0x1c4410785a30b3a 0x1fdc16d826b048e 0x2dc446c808f0926)) (q (w 0x15d43fa87d10c4e 0x96c2bd85d1067a 0x96c3bd40078012 0x24003802700f2) (w 0x11f40a140078142 0x2bfc18a8a8f0022 0x2dc45f482a9052a 0x96c2bd85750c4e)))) (q (q (q (w 0xc9c01440798012 0x1c1958079050e 0xf1400840078142 0x2b742de81e50eda) (w 0xa63c5862f095a 0x1f4403889050ae9 0x1e6007802900aa 0xf241c281e5166d)) (q (w 0x18bc2bd85d100f2 0x3c004825b000e 0xae42e38010800f 0x90203cc4ff0c4e) (w 0x5ac01981b5043a 0x3c26887a500fe 0x87411e403384b6 0x15ec03c80368143))) (q (q (w 0x24440e840f98ba2 0x7dc1058207058e 0x21ec61985550b3e 0xe841d38493071e) (w 0x15ec5288053097a 0x14e2308c2f04b6 0x17442bd8079080e 0x24003800f01f2)) (q (w 0x15ec03c82ba81f3 0x3c00485d1000e 0x1adc3a640f981f2 0x1fec17781228207) (w 0x47607c833d0aea 0x2b6c0da8073012d 0x1fc22982f102d6 0x96c2e884d10f4a))))) (q (q (q (q (w 0x1540294073828e 0x474004800f0bee 0xbea013c0f9004e 0xca029c62f020a) (w 0x301c0e980730312 0xce3c585d1001e 0xf140f2862f02e1 0x14c0198acd0022)) (q (w 0x15ec12d878b0c5e 0x1c00485d1001e 0x19dc49b4007804e 0x27c15b40278cea) (w 0x334048801f01da 0x1ce1098a2d149e 0x19f40c78a0305d5 0x8d415782ab03ee))) (q (q (w 0x9412b8adf0592 0xa1c6218907025e 0x17442eb80ad0fe2 0x96c2bd80070fd6) (w 0x30b43f140258012 0x960038213004a 0x1e43f887eb0c31 0x242e880250af6)) (q (w 0xc34048c007001e 0x217204bc0070fca 0xf1412681e50326 0x1d2452480dd0562) (w 0x18bc0198053159a 0x96c2e880970f16 0x2401280910fc6 0xb0a003c007001e)))) (q (q (q (w 0x22aa004c2c715f6 0xac40ad885f048a 0x9610980db131a 0x57a029c5f10369) (w 0x303c3ef4091853a 0xc4c4734097904a 0x97406d817b01ae 0x224435382191752)) (q (w 0x7e40fe8ac90d62 0x2b2c511883b0c0e 0x2ac44bc8450815b 0x5844a2829301af) (w 0x39c335818281b7 0x15d2068c82f01a2 0x1543a540dd942a 0x2bc509808081f3))) (q (q (w 0x1d4c15782ab000e 0xae400d41058562 0x174c3138a8909fe 0x286c0df81a28037) (w 0x6c54a82c912d6 0xaa40078753020a 0xabc15582b1000e 0xddc0d54105880e)) (q (w 0x1c940a98b4f0ade 0x130a08ec2870426 0x1a0c1d084bd057e 0x118461782af0556) (w 0x4e40bf411f8bee 0x279426689d30266 0x47a090c1611412 0x2a5416484d50516)))))))) (q (q (q (q (q (q (w 0xabc082811d080e 0x3e2082c0070556 0x93a07cc1050562 0x2462082c21b0116) (w 0x10a404b40f981f2 0x18841c48730812f 0x10a45b7823d029e 0x175c0d585ff08aa)) (q (w 0x1d4208ec3c506d6 0xa1c146811d1412 0x4404b82c904ee 0x15ec2e085e10bde) (w 0x275c30f861d0aee 0x3c2e987ab095a 0x1d2c00381dd0c5e 0xaa415882ab055e))) (q (q (w 0x275a04bc0f900aa 0x28f431785d3095a 0x3e402a8097036e 0x25e163800f0552) (w 0x3e6603804f05c5 0x2c60588627101d 0x23e5b2808f0fbd 0x4764a889350355)) (q (w 0x1ee544807b1655 0x130c04e83a90ac9 0x1a0434186c10742 0x297a04ec461151a) (w 0x189c5f8411f8502 0xac403d87588247 0x1ee0038c0b0552 0x1ec40f80250ea1)))) (q (q (q (w 0x162203dc007183e 0x174c47180790b06 0x191c4bc8b388267 0x286c41682928283) (w 0x4cc5588a910282 0x1c04b800f00f6 0x1d4446e874e80f7 0x5060038c1f004a)) (q (w 0x151c40a8163103d 0x1c04b81410a8a 0x154003807b152a 0x124c1548a9c80f7) (w 0x176c2c48a050586 0x3c47182770192 0x1fda064c62700aa 0x1fec2ba80c9044e))) (q (q (w 0x1c058807b0ff2 0x1354553407b80aa 0x15410081f9013a 0x118453085f7185e) (w 0x47204ec007012e 0x224c2d585b10432 0x157c12583950432 0x584404891902de)) (q (w 0x1aba064c1fd121e 0x2a144f281211836 0x58448782930192 0x1ec04e8809100e) (w 0x1d6203dc007012e 0x23c5b8882d015a 0x1ec27d800701f2 0x159c284408f80aa))))) (q (q (q (q (w 0x13bc2e384930022 0x15ec0fb862709fe 0x3260578b8a815b 0x23c056881b152a) (w 0x1c02a807b012e 0x28144f68550811f 0x214c56e80c90926 0x15d407c85e90c4e)) (q (w 0x1ec27d808f01ba 0x1c058800700aa 0x20aa04ec09d011f 0xb6c3fe8c1b0166) (w 0xb02056ca8503f2 0x2c662182871232 0x2ce04e8007011e 0x442f784b111d1))) (q (q (w 0x38c07c80ff0ac6 0x3ac35740c98af6 0xb6c0bb817d0526 0x5ec073824e81bb) (w 0x26b42d7804301d6 0xb6c06e866109c6 0x2a14404805509f6 0x1ec433e404388ba)) (q (w 0x137c32b817d07e6 0x167c09c855509c2 0x149404a83cb0996 0x15ec0fb80430fa6) (w 0x1c4c0fe81f91012 0x32440280970402 0x23c02a87f50166 0x10e04e800700f6)))) (q (q (q (w 0x4e42aa8a030829 0xf2c0ac84cb0b3e 0x1f4c29283e9012a 0x10c54680ad0cfa) (w 0x1c4c05980c9100a 0x1fd410081f903fa 0x154047809d1012 0x15ec04b81f7000e)) (q (w 0x3c016404380f6 0x1f7a03dc043005b 0x584214829301ae 0x25c03d8825105a) (w 0xc6203dc0070086 0xe143ae851b007a 0x3c03d857b0052 0xf6021809703ee))) (q (q (w 0x48411482e1089d 0xf343e883851496 0x7d4018807110a6 0x7e401e87fb0aea) (w 0x25c0fb85d70402 0x1c021862f00aa 0x15ec3c58128807b 0x36a03dc1a50c5e)) (q (w 0x1c00a81610676 0x2762728746811f 0x23c01e80ad8fb2 0x552047c0430852) (w 0x9dc5b7823d0616 0x16842aa88c50c02 0x146418e8011078a 0x17042f0891103d6)))))) (q (q (q (q (q (w 0x1ec30f851b0b7a 0x15ec014878b15ba 0x7dc00785d7011e 0x25c003803d0c5e) (w 0x1e02184ad0ba6 0x1543fd82670079 0xa1c0ca4007800e 0x1d2201ec2af0556)) (q (w 0x7e408840438d6e 0x1c3f582ee80f7 0x1ea003c0070e92 0x4203dc2c9046a) (w 0x15ec317878b05d2 0x181c1948666811f 0x3a204bc2111326 0x2ce1098a4d0602))) (q (q (w 0xbfc197892f0d7d 0x35e031835e8193 0x17c3238b750f79 0x3a407780cb018a) (w 0x11e400840cb9626 0x17f427f863901b7 0xaac44840dd8ba6 0x97c4f181d90652)) (q (w 0xa1c48b82350586 0x3fe146822e81d7 0x193c011800501ad 0x1d42002c3a904d2) (w 0x3ac4f1860704ca 0x8e53d831915be 0x19e445f82790165 0x4460dc89b88167)))) (q (q (q (w 0x37453d802305ed 0x37200ec007003a 0xdc011c0070d8e 0x30ec0268420823b) (w 0x1fc12980208243 0x1a443d810e8043 0x54400880210882 0x94c15387b5030a)) (q (w 0x1c05e874700fe 0x29d4064890880d3 0xc0c22c8a8d0986 0x1c57384cd01e6) (w 0x48403441298652 0x101c008847b01c2 0x94c0c283df0ba6 0x82034c07f000e))) (q (q (w 0xc7c210804d008e 0xf740648106808f 0xfac07680ef0c9e 0x13600383df0ba6) (w 0xe94042810b032d 0xefc0d286b30106 0x1c0c0b9858d03da 0x13402880630042)) (q (w 0x5440348581008e 0x4a43a7807f0f6a 0x1c7419480bd040a 0xf7c2e982ef0e8e) (w 0x11e00a80ff000e 0x1a61588a1d033d 0x11c0ce87d90ea6 0x8c15d801d023a))))) (q (q (w 0x8e04e87de803b 0x1b412c814d0069 0x1094007801c808f 0xabc002401d800e) (w 0x2b7c16480eb046a 0x29ec01f8747050e 0x3741ef85d30182 0x3c003842509f6)) (q (w 0x7400380dd0576 0x5ac4884005801e 0x3c2bd88e90386 0x90c2e088e8807f) (w 0x1b60a28965053a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,77077286141694954663485480),(3,17114497145),(4,1819512527735136297),(5,1121520016501145672),(6,139104932773974),(7,163),(8,14631420108),(9,17047003220),(10,1884262),(11,139103322218702),(12,563003285440004116),(13,9408979006507848056884),(14,77077507511634893032333352),(15,180229),(16,8449401510561984184360),(17,138551887741000),(18,477410700311126020),(19,14647174209518815985668),(20,9408884439714115543202),(21,563008233376751657),(22,140204712927447),(23,9150598493086072537208),(24,1139536614907363414),(25,77077544427642687653838888),(26,8560118009300698333224),(27,2064508),(28,136894969708616),(30,563008231765876777),(31,77078097838970447452274728),(32,2535563674272857712229155063611396),(33,14227767334),(34,47834393460764),(35,8449514110450958114856),(36,4705979597358883394684320961953832),(37,139102516093015),(38,5172564159292845912092122120519686),(39,140203236565127),(41,631423777312324412800318586932),(42,8120885333),(44,16979255381),(45,1835104),(46,15369674953),(48,136354475212887),(52,562990088548843551),(53,9408956496201593987111),(54,631419243692760262817563967528),(55,9150490359409638965264),(56,139103322161225),(57,56078650114079),(58,954819751690534985),(59,9798992004),(60,77078356160950271567216692),(61,4612163447820671950889),(62,385046),(63,125905154768936),(64,3910970981544957935636),(67,7563957791726800871560),(68,262469584678947758278638190596),(70,74357129229057795260227625),(71,1148544913942257870),(72,8449410521610939695156),(73,9335047913376739655733),(74,1148544913740849353),(75,37782843009590086915579908),(76,7748474770410060284051),(80,846779546632224820),(81,626467785730337810705343070260),(82,32038674262801896899411984),(84,9408979006508586254493),(86,13422796872),(88,1008875042450612265),(89,58281028919316),(91,86321663205428),(92,117107988783156),(93,86321663090740),(94,117108525670452),(95,8560320691626237272116),(100,77077212323192360237867079),(101,3911038535539368386580),(104,3689583024465072283669),(105,97926681115942210632744964),(107,22064704196075980773801993),(108,31133566489235644213698564),(109,1139532216055480524),(110,9408979010357816893602),(111,47833655091207),(113,127008962699471),(114,15033409632),(117,7379260637717868429365),(120,9408979014205167648820),(121,56631426293839),(122,68177841971287),(123,828752501322260532),(124,1148544913941979177),(125,77380661434344975730229405),(126,56630687899689),(127,8389402653),(129,15033172006),(130,2550308883),(132,495452589698629695),(134,743174211857973288),(135,900799096821628958),(136,1819512527802212389),(138,14362001461),(139,138552693194805),(140,138555176222816),(143,68725651234869),(145,9408979015856314515632),(146,1139477233024032821),(147,563003284903133229),(149,1040457422635442381),(150,53332622893141),(153,9408979014206107172916),(154,29140413915141),(155,1153061707037991087),(157,53332421566534),(158,8053940326),(159,139654957023444),(163,1148544912062472232),(165,1148545463831027751),(168,102266460979240),(171,1148545463832264791),(174,262474420308376188456381071364),(179,32040334631904714414153749),(180,459414994304696340),(182,127005338427432),(186,12415574057),(188,37782842964554091782905897),(195,101716034101288),(197,101716705189928),(198,9408979025201693687970),(199,8560118009300832780328),(200,123314123327849423301574660),(204,76473745600614878980382772),(205,13429792686745225437225),(208,53332622827593),(211,53332153114655),(212,56631493320757),(214,1040449724912885926),(215,454910296508039221),(216,631425893670504636228209975458),(217,5839044670),(218,102266259734690),(221,507949),(222,55531914272813),(226,136903559790678),(228,9445872477611964604468),(229,76170739305850545184874537),(230,7896107239004271452201),(231,9334953287748799856712),(233,77077470622648143599534120),(239,9408902454662783434928),(241,56629546967087),(242,633902378396425620482678194338),(247,125351506649129),(248,1040457422299242536),(249,77380661434359819607441570),(253,262470492148165809933201653809),(255,9445881510652964102334),(258,598023),(259,11879702568),(260,1139541562978214089),(262,9445777926760881823889),(263,11879456808),(264,68725987041311),(266,3959857172),(267,56631291994185),(271,12013690932),(273,436896997912944662),(274,8523359642333554999349),(278,16712015912),(281,136901613223976),(282,8389042221),(283,136904835899432),(284,16643981350),(285,5192923327529778987907505672716340),(287,846777896961998900),(288,828760198978109492),(289,846774597487591476),(292,136904835670056),(297,15638241320),(298,47834259382294),(301,15638257704),(303,68725987041340),(305,128108608430120),(310,1144040762611785769),(311,9445872504003733455012),(312,1157562007659970644),(314,215426956971326925026759974916),(317,477404102435971078),(319,8265145769249046364316),(324,434195),(327,139103723774005),(328,14647165200672710238212),(331,103916399468596),(332,139100906020916),(333,33551012259560135124697106),(335,9445872497402972487732),(336,139100905775156),(337,1139514621251829917),(338,1139547611432681512),(342,3910993494594285658116),(345,140204444155944),(348,77380661434359818466115636),(354,56631627317295),(357,633901773121809521683376537640),(358,1062975419294580776),(359,69219046912733641701752872),(363,56630687899679),(367,123709689569484),(370,32038674240281149647765508),(374,88255274626568174516207620),(375,868383),(378,1031444175731146949),(385,309517050082248561533980868654),(387,116554742816852),(392,98530332314965985013850118),(395,436899746692014111),(396,16912449642),(397,139104127500494),(401,633902378470235105978284785821),(404,68725986926665),(406,37782843009596686132912159),(408,122601385541654),(414,8322211925),(417,414377898989232148),(419,224855966539780),(426,1116978477548609557),(427,1837526928123871308),(434,32038674249289997498884102),(439,139652204798039),(441,1139548160047980764),(447,4899201041),(450,1148544913673625776),(472,7114047510),(473,1153060609606852828),(476,55528894382125),(483,1139536614906896436),(487,262474420308416725801299705877),(499,1139536614907257008),(500,1071983719337238694),(512,70126147105804338179899444),(518,56630687965263),(525,9408965508355027689662),(552,4899282964),(569,56080931921960),(583,5839069225),(586,53332421566486),(594,136353804779617),(610,3557105669),(611,1139537163924217958),(617,15436906723),(619,3288719382),(621,1220639),(626,8389476383),(628,218257957208073),(630,9408879935014238273736),(639,140204712845519),(643,138546787295285),(651,140204444524728),(655,68723637919785),(661,68725651185684),(678,17046446167),(679,5838544903),(696,5704687647),(698,138552828133500),(702,46734143561745),(707,851275997957562420),(709,8117535783463230349364),(711,409631),(712,55615199843208263807565876),(713,68725651447861),(730,217711691661358),(732,222108462686237),(754,116556286443604),(755,463918595274473513),(762,68725986992181),(765,53332488675359),(766,140204712829133),(796,9408979023552426246306),(799,216057591799814),(803,222652312633348),(804,224851335888900),(805,17046347829),(806,21762140573662811898560516),(808,3252489),(809,3350793),(818,3350805),(820,53331481927709),(825,1008859098793811989),(828,434181),(830,1783483730447679532),(832,1819512527466643500),(836,121332028120386467543837097988),(838,1024059),(843,1044961022799355956),(844,140204712886460),(847,3318085),(851,3252551),(854,9445881522747390451764),(856,1783483732595425356),(859,311327),(860,477434892520071199),(866,25389360799403214108672004),(870,611612505554079163135789662260),(872,224853684822022),(877,1116958684795887703),(886,1153052362329948220),(894,139648446406677),(902,76170738909516186595696660),(906,6510272543),(911,6912548895),(915,9408852909568585605265),(929,3911038539387323539460),(938,2150175607069896729350563697115180),(944,860291444220592181),(946,1153058410315161784),(954,1139534415615606868),(956,1139534415682314385),(958,5838905375),(960,8388976681),(965,140203236532443),(973,68725986926609),(978,127008962355252),(979,8154424768003639320629),(986,842263300809064500),(987,9335160511064878801074),(989,123315045764145496264917068),(992,1117012568181407864),(995,1842040974185308206),(997,139652338819157),(1005,6912925703),(1011,1139536064412590180),(1049,138551150108828),(1053,491551),(1056,8560329691126360490116),(1061,5704745013),(1063,463922444504735766),(1064,56629009915935),(1066,712724),(1068,4899127313),(1069,1139547059529613432),(1076,434205),(1078,1148557009912430812),(1079,7181320242),(1080,1067469668241670228),(1086,9335174023512558469308),(1092,138546787311669),(1093,3557064724),(1096,32039854985043497118449708),(1097,309517049787042102961060036652),(1100,139652406779988),(1103,8389484597),(1105,1153060606586618013),(1108,74961886858860704769318934),(1113,1117002666804060180),(1118,139103724937380),(1120,3557081110),(1129,16643981332),(1130,8389001245),(1137,140204712960188),(1138,4026966052),(1141,14462706748440755486726),(1147,126450683011125),(1151,16912449574),(1157,68725987065941),(1158,6308945990),(1161,5839167517),(1163,8389042224),(1165,123151745359913),(1170,4026900497),(1174,43985364631593),(1179,218254266122244),(1180,454914145604149268),(1184,40136872591401),(1187,454914145604149301),(1190,68725986951197),(1191,53332488560657),(1194,17249017980),(1196,1143993476699529289),(1199,1122324),(1200,1139538264443338916),(1202,1564845),(1207,5839142982),(1211,1148557009912316090),(1218,1753111),(1223,5839044646),(1225,4899282966),(1227,1134975281657356329),(1230,454903698095939622),(1233,1144039663100141637),(1235,495452589698629654),(1242,4161134609),(1244,222108462866476),(1247,463918595878494230),(1248,218257957240850),(1249,9408956492909435781240),(1250,136905774145577),(1252,53332153065545),(1253,1040457422433992870),(1256,16644546680),(1259,77380661402821425928437922),(1265,13422362687),(1267,8388861981),(1269,16643981335),(1274,126455515504777),(1278,382843355748802580),(1279,136347495702615),(1287,109957001838645),(1291,1153060608197230779),(1293,9408974510600371904551),(1294,507923),(1297,53332421550111),(1302,253972),(1305,56631627227183),(1306,990910129817288852),(1309,463926292795433001),(1312,222653050953734),(1318,6912622639),(1320,68725986992208),(1321,16912310332),(1322,123314344747337198137344031),(1323,140203236565190),(1330,68725987041367),(1338,8389361709),(1341,16912310325),(1344,253960),(1348,1148557008100319422),(1354,1026874047126208553),(1355,463924644064911433),(1356,3557007382),(1363,8412278300897062854697),(1365,76771401708982272501817385),(1368,335879),(1369,5838807047),(1379,25841275027464),(1381,393247),(1385,117654657089577),(1390,1153061709118496990),(1391,8389115957),(1392,8389115949),(1395,6913040431),(1402,47833655091220),(1403,574468863618817452035002777672),(1406,5839167541),(1408,8389042207),(1417,3557138452),(1427,56630687735849),(1428,1139536614907412668),(1429,140204712960220),(1444,1040457422299799716),(1448,1139538264443093156),(1450,6308945982),(1463,16644513833),(1464,140204712976574),(1466,1819512527668027438),(1469,1148554809748234424),(1473,109957673050184),(1477,55528894308372),(1481,123151745458229),(1489,5839044627),(1490,56630687899667),(1499,5838782483),(1501,6308945958),(1521,1148557009912447198),(1527,1139540463332327612),(1531,136347495620646),(1534,14610298741271156154444),(1536,5838979125),(1537,55529364168745),(1539,140203236565158),(1547,238717171281338376),(1563,40135395975204),(1566,56630687998025),(1572,77078319064778147395240038),(1579,129757876101316),(1587,15033172021),(1590,434207),(1593,139653077966920),(1598,1117002668415320073),(1601,76473745614135025456554168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752866 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbbc0ce80690fb1 0x1ed404c810c80d3 0x10840ea8321036a 0x6ec50e80c30d12) (w 0xfc15483b1058e 0x1c05e83df0ba6 0x17c031806d001e 0x81438e804d017a)) (q (w 0x1a43a9874701fe 0x7421280dd006e 0x3940078007000a 0x3c00380dd006e) (w 0x1e940b68052800b 0x760078c0709a2 0x27c15680d701d9 0x76406582350156))) (q (q (w 0xfe14389170586 0xa6007825b0051 0x1600384230009 0x114201ec03d0a3d) (w 0x22029c065182e 0x7f406386471372 0x4d402989931562 0x20b43ef80098426)) (q (w 0x3c00380dd000a 0x1ac4020829080a7 0x97c04f83a91282 0x131404680c90652) (w 0x174c143899308a2 0x1400383df07d6 0x1f6401e4063913e 0x1094029800500c6)))) (q (q (q (w 0x13143a14053800e 0x203c058800480c7 0x3c00380dd00a6 0x2ac413d804c80a7) (w 0x20b4002806508a2 0x3c029800701ba 0x1b406e87de80db 0x1c212800f000e)) (q (w 0x2d433286a080db 0x22c064800101a6 0x11440468993009a 0xf7c1f585d301fe) (w 0x2a5426a8065000e 0x1b40298005080e 0x4056806c8003 0x108c02d8007084a))) (q (q (w 0x17f401b4001800e 0x425984b10022 0xbd451a4005800e 0x16c0d080ea809b) (w 0x12b4249889f0656 0x77a029c0050002 0xcac034406d84b6 0x13341814069800a)) (q (w 0xe0c036801515ce 0xe9c1d4820f0b16 0x43c38e845508b2 0x1d3c07f84bd0982) (w 0xdac24980690ea6 0x14c16780050656 0x425984b10022 0x1425680e5000e))))) (q (q (q (q (w 0x29ec18c40058002 0x12cc25880110bfa 0x1d3a029c0070002 0x29ec02980970082) (w 0x13144c980110bfa 0x114404d804d013e 0x124c00284bd08aa 0x1c00084b30962)) (q (w 0x11540268a948083 0x114425e80410136 0x12cc2498007080e 0x10600280010962) (w 0x12b4020891b0009 0x1f6401140058002 0x442fe80050083 0x1c00084b30962))) (q (q (w 0x1f84000c007084a 0x1365f78960800b 0x18c427f832310d9 0x1a63258053801e) (w 0x228a036c5710ead 0x13fc07d87c113a2 0x115403488370c4e 0x94c5a84069801e)) (q (w 0x8c440c82d3025e 0x20e05781af13fa 0x174c31c85fd1385 0x163c3ab4085801e) (w 0x21441b408b8426 0x1154034808d8fde 0x109c02987f2812f 0x14e04b806908aa)))) (q (q (q (w 0x115439b84630119 0x15c438e406980a6 0x12c418d408d88c6 0x3c27f886d031a) (w 0x115404687f3012f 0x1a4213805300d2 0x1a611b85de80a7 0x109c046cc6d0e91)) (q (w 0x45a04cc08b08c2 0x14c0458099084e 0x38c09587c080a7 0x27605388b28133) (w 0x2a641b800f0151 0x14c213842b0fc9 0x14c2158b92815b 0x108c3f740ad815a))) (q (q (w 0x2c602980ad101a 0x2bc05ac4291165 0xbc4af8086817b 0x1c5c3bc811b041e) (w 0x1f74017c0af0afa 0x1c5a043c0bd0852 0x10a439387dd0afa 0x11540588837095a)) (q (w 0x2c60568053101a 0x29c02980b51019 0x2d605680b10e6e 0x11bc14280831069) (w 0x108c21487ef0fba 0x20340588737016a 0x1fa2029c0ad00a6 0x2952056c82508c2)))))) (q (q (q (q (q (w 0x192425e8669062e 0xec02f8757018a 0x20a402980e901de 0x1f744068737014e) (w 0x2162458084814f 0x21441a8b010ead 0x1b43f74085906e 0x44c4e0406d810a)) (q (w 0xc5c1088adf0d62 0x29a042c4bd0652 0x2a441a406d80da 0x1cdc21287ef0bea) (w 0x1b6406806d10d2 0xa8a053c00f0369 0x3c2c340a9801e 0x2d600789d68163))) (q (q (w 0xa7a05ec00f01e1 0x3c31c40c1801e 0x31e00781f28187 0x28a064c00f0361) (w 0x3c15c40a3801e 0x376007815081af 0x792024c00f0091 0x3c03c40e1801e)) (q (w 0x6e007801a80f3 0x1fba007c00f0265 0x20c3f740e38b26 0x20e3ee806d0846) (w 0x20d4071842300d9 0xa14029808301c7 0xbc3f740838e6e 0x20c071806d0846)))) (q (q (q (w 0x1cda017c7dd00a6 0x1fba017c02f013a 0xbc0368423010e 0x1b4214805301c6) (w 0x1b62fa87de805f 0xd60c789f50069 0x20e2041c84b0fe5 0x20c13b887d050e)) (q (w 0x251c40e4083884e 0x20c21387e10fe6 0x17d4057870c8107 0x1b603687ce810f) (w 0x20e0298083005d 0x13e204ec9650ec1 0xdf41c081230316 0x2a404e8a8904fe))) (q (q (w 0x21f42b080c90b06 0x109c25b85cf012e 0x141a04ec517045a 0x109c04e808d0bea) (w 0x1d1c49c874e813b 0x24c054c0af0ae2 0x232071c4ff012e 0x274071806d010e)) (q (w 0x27c0424087884e 0x2163f887490a56 0x27604381750a2d 0xbc04b84ff0125) (w 0x20c04e84270152 0x212049c02f00a6 0x1b40e58aa70fd6 0x101c043809d0126))))) (q (q (q (q (w 0x14c0178083084e 0xb45c987e480db 0x1f943398342805b 0xb408c82870856) (w 0x20c029806d084e 0xb6017842d005e 0xd5c27486d101dd 0xc1409d849917fa)) (q (w 0x14e36d812c805f 0x2002036c77d0e39 0x33c3a8400d801a 0xbc093867c8107) (w 0x1a34055809f126e 0x84c42a8205149a 0xb408a402f850e 0x29941948356810b))) (q (q (w 0x23da043c0d50446 0x24e042808b0006 0x258204bc8550109 0x207204ec3b30b7a) (w 0x30044dc809d0772 0x1cec24582050c8e 0x8b441c88310026 0x35454c82130116)) (q (w 0x2a604f80ab010a 0x30a036c06d0109 0xc14036848b0662 0x222404280d51532) (w 0x21404980970152 0x172c054809680db 0xb4195843700da 0x10cc3f0402d8116)))) (q (q (q (w 0x22c2198a0e80db 0xc1c3f24097810a 0x21401680970153 0xc14017890c805b) (w 0xbe41388311022 0x814368889f010d 0x21442a8c67010a 0x10cc4f18ade810f)) (q (w 0xb4046808b010e 0x31c2c080da805b 0x21e2fe85cb17c6 0x1fa2046c4310115) (w 0x22c001808d00ea 0x2a03ac085005a 0x1d4016808b011a 0x1d657e8084805b))) (q (q (w 0xb60428afd0059 0x25543f9802f00d9 0x18dc315800300ea 0xb6042808b005a) (w 0xbe3f0805d1039 0xbc28b84330fa9 0xb4593808480eb 0x20c4c9402d8126)) (q (w 0x2161a381908107 0x1f5a045c1e10a09 0x23600187e90866 0x24e3b285b71905) (w 0x23aa04bc4c71049 0x5a406a82050c7e 0x39c04240c38426 0x47c374819a810b))))))) (q (q (q (q (q (q (w 0x2bd406f81790da2 0x33e107818e818f 0xb400080730eb5 0x37c039874a81bf) (w 0x209c00087f880e7 0x1fec000883081bf 0x20e4000880081c7 0x30e061807281cb)) (q (w 0x272a073c81f0012 0x6044a0815905fe 0x22f462b812f05a6 0x22075c0650ac2) (w 0x30c07580c303de 0x1fec00440e781ce 0x22073c0c301ce 0x2607380c3105a))) (q (q (w 0x30c0048125132d 0x43ad4009805a 0x440840e78e96 0x1fec01f40f18fea) (w 0x4418803e81f7 0xfe01680e701f6 0x18c07dc0e70059 0x24143803f113e)) (q (w 0x564067871a807f 0x30c44f80c680c7 0x9ba004c009007e 0x84c1e7403f84a6) (w 0x31e1e282de8187 0x1a7c323830901a5 0x34e3d38698819f 0x76c33782ed0a01)))) (q (q (q (w 0x2b9c163864703ae 0x3ec06582ad018a 0x3a4077805700be 0xb407180091626) (w 0xb2408882c280bf 0x8143238b7511ca 0xb40718213149a 0x2402f809f0156)) (q (w 0xf6454b829a80bf 0x25bc42789a703c6 0xc1406a8c010352 0x22c14d40c5974a) (w 0x269c2d683d9072e 0x2e94182884f137e 0x24062805e8117 0x33a062c45100bf))) (q (q (w 0x1940ae8681133a 0x32e04f80ab015e 0x33e09881fd186d 0x194065815d158d) (w 0x39a065c09f0156 0x2ac06582790e86 0x314067802d01c6 0x212062c05f0012)) (q (w 0x22c22880ab01b2 0x154496840d06da 0x17c06283050bce 0x36a004c02d0012) (w 0x3e40ff405f8912 0x3ba042c62f09da 0x1f8201dc0e90076 0x202045c8031132))))) (q (q (q (q (w 0xbbc0734081842a 0xabc4da864c818b 0x3bc040803b0512 0x19e421287f3015e) (w 0xee01680010fc2 0xaa4161827701a5 0xec401800716e2 0xb4072802d01be)) (q (w 0x11cc01680e30012 0x206057808a8077 0x420380091626 0x2bda045c03b005a) (w 0xa0c1dc88e5025e 0xec58980af0fc6 0xa3c004822504c6 0xb4109808b012e))) (q (q (w 0xec23988008077 0x38c062403b8116 0x2be01684070117 0x222c3fb812f1691) (w 0x9407340cb9716 0x1c3fd80cb0156 0xec016828f1006 0xb40578097044a)) (q (w 0x2d2440d40258012 0x2ae4728c03025e 0xaac04f828305c9 0x300407480ab1182) (w 0xec262882d01aa 0x15d40048097044a 0xb405780251002 0x38c04080b2804b)))) (q (q (q (w 0x240168001080e 0x9e40614009804a 0xee1098a4d0506 0x23940dc82ab0185) (w 0x2cc01d82c90586 0x1fea01dc213149a 0x24016803b01ea 0x73c3e84009804a)) (q (w 0x1600287d0804b 0x222040c0070fe5 0x5a433c82ab013e 0x8d444f8adf050e) (w 0xea039c00900e6 0xee0398009113e 0xf2039c4650f75 0xec004802d01c6))) (q (q (w 0x24143807a805b 0x2444f802d0076 0x12bc0708adc8013 0xb6317808f077a) (w 0x200a01dc83b01cd 0x7dc565403d800e 0x2e9424a829a80f7 0xc140d982af0212)) (q (w 0x2102044c0d50446 0x94c0f8801d07c6 0x240278a570ba2 0x184c2018242803b) (w 0x9dc01d404f8012 0xb342de85c5009e 0x12c2b0825312c2 0xee01b800900fe)))))) (q (q (q (q (q (w 0xbe00084d5005d 0x2422880d11325 0x3ac26a882702c2 0xec0178001006e) (w 0x13e4c28992805f 0xec1f5805d004a 0x20d2017c037005e 0x20da01dc02f084e)) (q (w 0x24213808f801e 0x27201dc02f0076 0x2403f863504a6 0xec02e84a4812f) (w 0xef42c286ec813f 0x16fc2f5823b05ea 0x2ca41b980c104ee 0x203423f85610c6a))) (q (q (w 0x240178835013e 0x8cc3188092805f 0x17a049c009046e 0x2cac04380c90746) (w 0x172c2b0852f11c6 0xa6450b405f8c4a 0x17c13640878012 0x17e001805d0126)) (q (w 0x1a6004823300d1 0xbc006805f006d 0x214411402f8076 0x87c05c8240806f) (w 0x17e27280e68077 0x372042c0e3005e 0x17401087290f6a 0x2edc0ac800900fe)))) (q (q (q (w 0x26c028854f0d8a 0x3fc07480ed003e 0x21406a802f07d6 0x21bc35840938012) (w 0x9d4362802707b6 0x2724076801f00ae 0x22407f80e90652 0xbc00480d5092a)) (q (w 0x9e042809307d6 0x1f4c00e8217100d 0x214013881100ba 0x17dc02e8040803b) (w 0xb400a4027805e 0x9c10b82530eb6 0xac40224027896e 0x9c020c9e7005b))) (q (q (w 0x74042802f07d6 0x8e2013c9eb003b 0x15e00e804582b2 0x14463e820f0041) (w 0x9c07640518012 0x7402e805700a2 0x9e004803a803b 0x2edc5d182550621)) (q (w 0x354353893707b6 0x19f402e87d88077 0x2acc3c080650076 0x3b403e868d003e) (w 0x74042802f01aa 0x740b0823880a3 0x17bc20d405780a2 0x26452b857b01f2))))) (q (q (q (q (w 0x7402b8823106e 0x7424780510ffe 0x76028805d0fba 0xacc4014051884e) (w 0x144004801d0466 0xc02887f915a6 0x81c0244051803a 0x15e00480b1052e)) (q (w 0xd410789591299 0x204402b873b1066 0x17dc26a82b300ea 0x10c42008003005e) (w 0x2fc03f802700ee 0x2400e8233046e 0x3544f18250804f 0x174017c0fd02c2))) (q (q (w 0x23201ac051004e 0x741f580351326 0x7602880d5004e 0x1ffa013c0830fad) (w 0x1c1b74035807a 0x1a5c2e28090807b 0x20c406240518012 0xf601e800700af)) (q (w 0xa84026405d803a 0x115423088350ac2 0x94c03f801d0fde 0x7ec163404d8012) (w 0xe3c1588a230d1a 0x1e6c3ab84bd14a2 0x13400e87ef1052 0x83c0228020809b)))) (q (q (q (w 0x1f74026871700de 0x1ae43ab40218012 0x743f78021008b 0x23c3ff40219052) (w 0x1fbc010833d106a 0x8e2010c009003a 0x84026c83700d6 0xa3400c402180ba)) (q (w 0x20d400787fe80df 0x2400e87ef067a 0x1fbc41b806f00eb 0x8439b8355003a) (w 0x8602e801d0fde 0x1fc421680bd027d 0x32037c009003a 0x84037833d085a))) (q (q (w 0x9fc4bb87f280df 0xa8404e84f90702 0x1fc443e80870332 0x12dc26a887104e2) (w 0x20e004801d0a5e 0x21600482970141 0x342e7895500d1 0x1f82046c083067a)) (q (w 0xcf400687df001e 0x1bf4077408f8012 0x7441c887d0542 0x286c47f40918012) (w 0x23c0328091001e 0x234041833d001a 0x3e010806f0012 0x7411982b30fe5)))))))) (q (q (q (q (q (q (q (w 0x584021406f8012 0x742f2806f0087 0x87c03b406f8bae 0x37412080470092) (w 0x1cec1fb80850136 0x10b4401891307a6 0x14bc03f82330566 0x11e004806f08c2)) (q (w 0x1260018ad30ff1 0xaa041c42d008e 0x2360d380858ea6 0x8403780470106) (w 0x26c07b4047801e 0x1d6c0048a2d1076 0x2403f82330566 0x58435b87468107))) (q (q (w 0x23e04180030fae 0x4f2048c8311555 0x24e19686b702c2 0x2d415480d104a1) (w 0x124c381820d01de 0x2944485894f074e 0x1354230875102c2 0x18ac049800900ca)) (q (w 0x20c04789c50122 0x14bc2eb800300de 0x3e0108047001e 0x1fba006c33d0019) (w 0x2411f40218102 0x1be0048242808f 0x722041c0090161 0x24362408f8012)))) (q (q (q (w 0x24e0048a948123 0x1ab204cc009078d 0x24366409b8012 0x27e00480b6813b) (w 0x2ea050c0090b21 0x243da40ab8012 0x28e00480a2815f 0x1fa058c0090465)) (q (w 0x2406b407f8012 0x2d600481d28167 0x6a05bc0090595 0x2403c401b8012) (w 0x26004803280f3 0x2042019c0f11019 0x2e6007801d000e 0x3c05882b31021))) (q (q (w 0x2f60b081028177 0x203400188070176 0x2da007c00f0172 0x18d404b8775077a) (w 0x28a05bc01d0fe2 0x25c01f8017077a 0x5e129807f0c6a 0x5c41a840701c9)) (q (w 0x17a00bc00f0856 0x2d201fc40701c6 0x2bc06e80a7026e 0x18bc129807f00a2) (w 0x146215875709b6 0x20dc028835511a5 0x10ac00e803f0fde 0x29a00bc017001e))))) (q (q (q (q (w 0x8241f3808f03d2 0x1da028c635010e 0x114400240778156 0x20404c80510dfa) (w 0x1600e800701ca 0x101c0028075106d 0x5c01f842b16de 0x10ac00b804d001e)) (q (w 0x3f40054005801e 0x216c02c80b70bca 0x2e00e85750062 0x18dc058809d00d1) (w 0x5e129807f003a 0x5940b3889307ed 0x2d541e984a115c2 0x354128868d0562))) (q (q (w 0x208c3ab80318562 0x20a43ff88370012 0x2c00e84350fde 0xf4c00488a88017) (w 0x1ffc3ee883701aa 0x7400580170fde 0x20dc0358bf68013 0x2e21a80090ffe)) (q (w 0x1f7441b80fd006d 0xbc01340178ffe 0x2c00b80030092 0x3c002805d0012) (w 0x15d4006885a800b 0x2e0e287fe8013 0x1da007c16d0359 0x2f44034017813e)))) (q (q (q (w 0x206a013c003003b 0xbe00288190fce 0x354558801f0075 0xee272874e806f) (w 0x1f7201fc0651501 0x12642d8071085e 0xbc00288150075 0x1440c881d0002)) (q (w 0x4404d87b6805f 0x189c27f80b30c2e 0x134c2e980790036 0xc62008c83709f6) (w 0xf4045804b01ea 0x1ffc00888348037 0x2032008c01b000a 0x101c3ab87150092))) (q (q (w 0x4600d88350022 0x1ffa00dc0e300be 0x2b840b3403b884a 0xac4516868d0d6e) (w 0xec01088290eae 0x6201dc0110036 0x8439b828d06aa 0xdfc51980a48033)) (q (w 0x1a3441d8acb0516 0x1f7441480110eae 0x6e00d803b005e 0x1cc44887c71249) (w 0x29d43aa403b88b2 0x3cc3cd803b097a 0xee266868d15ce 0x194c32880730b69)))))) (q (q (q (q (q (w 0xf6c437803b00ce 0x7c04480910436 0x3cc0748ae701da 0x1f6c06a8055099a) (w 0xec217805a8077 0xec10b87470202 0xb602a8101005a 0xb1434681bd06c9)) (q (w 0xa3446a80e914a6 0x10438e85f7099a 0x15406a87db005a 0xbc00880550042) (w 0x10bc030402d8036 0xc2017c01b005a 0x6c01780211052 0xb43ab802d0022))) (q (q (w 0x1f7416b801a8023 0xb43ab802d0022 0x20e4272875a8023 0x15c02a80210096) (w 0x52c209401b9062 0x96c0ab84931776 0x6c008801501aa 0x135c052401b8116)) (q (w 0xb0c3468acb0516 0x1d5c1bf82b1019a 0x1e441a801b1052 0x10943ee85d10af6) (w 0x6c41188370ffe 0x61c037402d8022 0x17140418017008e 0x254007814707d2)))) (q (q (q (w 0x1143ee400f8af6 0xb42f28829001e 0x4441180290066 0x6400d88370ffe) (w 0xcc03c8835005a 0x208c2e880290af6 0x6c3ff88370022 0x168a007c01b13fe)) (q (w 0x1e2c063875700f6 0x208c12d857b0c5e 0x3c40688370022 0x1b43f9400f8036) (w 0x21640314011801e 0x3540088305131e 0x2c411684271006 0x4c0078003104e))) (q (q (w 0x3c05882b30fe6 0x2c415288388023 0x3c008800d0b9e 0x4e00780b10566) (w 0x3c008842d0f95 0x5c4d180a0802f 0x4400780b1103a 0x2c415980050026)) (q (w 0xc43ad4017801e 0xc41888271006 0x3c21680130022 0x1fd4018874c8033) (w 0x645bd88071012 0x2c4001842d0492 0x4c00780170022 0x1f4401887468033))))) (q (q (q (q (w 0x1f4c3eb87d90856 0x5c00880030032 0x200a009c013001e 0x209c408842b187a) (w 0x4c05882b30006 0x3e0078011002e 0x1f401b87810cf9 0x3c04980d50d1a)) (q (w 0x15340494011800a 0x2042009c005001e 0x3122009c01318e6 0xbfc0ac81610022) (w 0xf6c5d1810510de 0x2acc00f80910436 0x3c04980d501d2 0x20b42dc4011800a))) (q (q (w 0x445598a4101fe 0x3c04980d501d2 0x4c049804b000a 0x4602d8005001e) (w 0x5e00780050125 0x4400b843313fd 0x5c219880c802f 0x2e0c04940118022)) (q (w 0x443e98005001e 0x8a00bc42f0023 0x663ec8001004a 0x4c00c84310fb9) (w 0xe2008c0170022 0x843e784350152 0x123c04940118022 0x1400788110027)))) (q (q (q (w 0x13c00740178022 0x4c00840018002 0x2032009c00f000a 0x40078013004e) (w 0x3a000c011002e 0x261407640138e3e 0x5e00780650846 0x5c04080430bc9)) (q (w 0x600780010022 0x3c00280930065 0x5e1f580008023 0x441b805500ad) (w 0x203402980108033 0x5c0008019000e 0x1c3ee84290023 0xe1200dc0170032))) (q (q (w 0x20a4018882300f6 0x5c00080070fba 0x1c00480350eae 0x4400d8001002e) (w 0xfc00740098032 0x6400380090eae 0x21440074007802e 0xc049801c8013)) (q (w 0x1c002800f080e 0x1fda008c0070856 0x4400688150056 0x14000800f000e) (w 0x3c04680928033 0x1d3200dc0050002 0x44006801b0026 0x212009c001000e))))))) (q (q (w 0x201c00580ad0bf6 0x17dc2eb80030026 0x3c0038011001a 0x732005c0170002) (w 0x1c00887f7086a 0x14000800f0016 0x2c21a80068003 0x2e51d800e800b)) (q (w 0x143a389e30011 0x5400080190016 0x70006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h12 h16 h27 h28 h32 h33 h44 h52 h56 h58 h59 h63 h64 h79 h91 h108 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 Z1199 32),(R u108 Z2158 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z372,Z1507,Z2368,Z3524⟩,⟨Z671,Z1770,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3896⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u120 Z2840 120),Z4013⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4149,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1280 121),Z2222,Z3262⟩,⟨(R u12 Z463 12),Z1545,Z2400,Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,Z2677,Z3942⟩,⟨(R u21 Z1057 21),(R u101 Z1996 101),(R u120 Z2909 120),(R Z4033 u63 63)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1338 u122 122),Z2276,Z3321⟩,⟨(R Z507 u76 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3694⟩,⟨Z906,(R u108 Z1855 108),Z2697,(R Z3963 u79 79)⟩,⟨(R u21 Z1083 21),Z2048,(R u121 Z2941 121),Z4086⟩⟩,⟨⟨(R u12 Z158 12),(R u21 Z1456 21),Z2341,Z3417⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1729,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3810⟩,⟨(R u27 Z945 27),(R u101 Z1894 101),(R u120 Z2790 120),Z3984⟩,⟨(R u21 Z1142 21),(R u121 Z2096 121),Z3105,(R Z4113 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4135,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u120 Z1218 120),Z2181,Z3200⟩,⟨Z406,(R u32 Z1514 32),Z2372,Z3547⟩,⟨Z709,Z1775,Z2630,Z3901⟩,⟨Z1020,Z1957,Z2850,Z4017⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4156,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1305,(R u108 Z2254 108),Z3293⟩,⟨(R u12 Z472 12),Z1553,Z2411,Z3649⟩,⟨(R u85 (R u65 Z868 65) 85),Z1817,Z2681,Z3949⟩,⟨(R u85 Z1062 85),Z2016,(R u57 Z2924 57),Z4040⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1358 27),(R u37 Z2291 37),Z3327⟩,⟨(R u12 Z516 12),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2485,Z3745⟩,⟨Z923,(R u108 Z1862 108),(R u37 (R u21 Z2719 21) 37),(R Z3970 u79 79)⟩,⟨(R u85 Z1106 85),(R u120 Z2054 120),(R (R u121 Z2945 121) u122 122),Z4098⟩⟩,⟨⟨Z173,(R Z1470 u157 157),Z2345,Z3449⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R Z1737 u33 33),Z2577,Z3817⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R u120 Z2794 120),Z3995⟩,⟨(R u85 Z1159 85),(R u121 Z2109 121),(R u121 Z3132 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4140 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨(R u1 Z417 1),Z1518,Z2379,Z3602⟩,⟨Z723,(R Z1788 u33 33),Z2642,Z3908⟩,⟨Z1038,(R u37 Z1961 37),(R u120 Z2894 120),Z4024⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4160 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 Z2261 108),(R u120 Z3301 120)⟩,⟨Z478,(R u32 (R u27 Z1559 27) 32),Z2420,Z3665⟩,⟨Z894,Z1831,(R u120 Z2685 120),Z3953⟩,⟨(R u85 Z1069 85),Z2026,(R u57 Z2928 57),Z4044⟩⟩,⟨⟨Z141,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3353⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3750⟩,⟨Z929,(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101),(R Z3974 u79 79)⟩,⟨(R u85 Z1111 85),Z2064,(R u121 Z3036 121),Z4104⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1484 85),Z2353,Z3496⟩,⟨(R Z642 u5 5),Z1754,(R Z2588 u122 122),Z3823⟩,⟨(R Z983 u91 91),(R u37 Z1908 37),Z2798,Z4000⟩,⟨(R u85 Z1169 85),Z2126,(R u121 Z3144 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u108 Z2202 108),Z3258⟩,⟨Z455,Z1533,Z2387,Z3633⟩,⟨(R (R Z749 u16 16) u143 143),Z1799,Z2646,Z3916⟩,⟨(R u21 Z1044 21),(R u101 Z1985 101),(R u120 Z2905 120),Z4028⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4167 u63 63),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1328,(R u108 (R Z2272 u76 76) 108),(R Z3313 u96 96)⟩,⟨Z495,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2437,Z3689⟩,⟨Z899,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 Z2690 120),Z3959⟩,⟨(R u21 Z1077 21),Z2042,(R u121 Z2937 121),(R Z4049 u63 63)⟩⟩,⟨⟨Z151,(R (R (R Z1445 u76 76) u91 91) u96 96),Z2332,Z3385⟩,⟨(R u27 Z528 27),Z1725,Z2548,Z3756⟩,⟨Z936,(R u101 Z1889 101),Z2771,(R Z3979 u79 79)⟩,⟨(R u21 Z1131 21),(R u57 Z2076 57),(R u108 Z3088 108),Z4108⟩⟩,⟨⟨(R Z323 u5 5),(R u32 Z1501 32),Z2361,Z3517⟩,⟨Z651,Z1761,(R Z2593 u122 122),Z3866⟩,⟨Z992,(R u37 Z1913 37),(R (R Z2830 u56 56) u63 63),Z4004⟩,⟨(R u32 Z1187 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3166,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4132 u63 63),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1205 u56 56),Z2161,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z402,(R u32 Z1511 32),Z2369,Z3525⟩,⟨Z681,Z1771,(R (R Z2617 u52 52) u179 179),(R Z3897 u79 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u120 Z2841 120),Z4014⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4151,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1282 u91 91),(R u108 Z2250 108),Z3263⟩,⟨Z469,Z1546,(R Z2406 u63 63),Z3642⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,(R u120 Z2678 120),Z3943⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),(R u120 Z2910 120),Z4037⟩⟩,⟨⟨(R u1 Z103 1),(R Z1339 u122 122),(R u37 Z2278 37),Z3322⟩,⟨Z512,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3696⟩,⟨Z908,(R u108 Z1858 108),Z2700,(R Z3964 u79 79)⟩,⟨(R u21 Z1085 21),(R u120 Z2049 120),(R u121 Z2942 121),Z4088⟩⟩,⟨⟨(R u12 Z159 12),(R u21 Z1458 21),Z2342,Z3418⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z1732,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3811⟩,⟨Z946,(R u101 Z1895 101),(R u120 Z2791 120),Z3992⟩,⟨(R u21 Z1144 21),(R u121 Z2100 121),(R u57 Z3111 57),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1221 120),Z2188,Z3204⟩,⟨(R u1 Z408 1),(R u32 Z1515 32),Z2374,Z3551⟩,⟨Z711,Z1782,Z2636,Z3905⟩,⟨Z1026,Z1958,Z2851,Z4021⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4157,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2255 108),(R u120 Z3295 120)⟩,⟨(R u12 Z473 12),(R u32 (R u27 Z1554 27) 32),Z2413,Z3651⟩,⟨(R u85 (R u65 Z873 65) 85),Z1818,Z2682,Z3950⟩,⟨(R u85 Z1065 85),Z2018,(R u57 Z2925 57),Z4041⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3328⟩,⟨(R u12 Z517 12),(R u101 (R u65 Z1692 65) 101),Z2488,Z3746⟩,⟨Z924,Z1867,(R u37 (R u21 Z2720 21) 37),(R Z3971 u79 79)⟩,⟨(R u85 Z1107 85),(R u120 Z2056 120),(R u121 Z3026 121),Z4100⟩⟩,⟨⟨Z177,(R u85 Z1475 85),Z2346,Z3488⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1749,Z2579,Z3818⟩,⟨Z968,Z1905,(R u120 Z2795 120),Z3996⟩,⟨(R u85 Z1166 85),Z2117,(R u121 Z3137 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨(R Z429 u137 137),Z1519,Z2382,Z3603⟩,⟨Z743,(R Z1791 u33 33),Z2643,Z3909⟩,⟨Z1039,(R u37 Z1969 37),(R u120 Z2899 120),Z4025⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4161 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1316,(R u108 Z2263 108),Z3302⟩,⟨Z479,(R u32 Z1561 32),Z2425,Z3666⟩,⟨Z896,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2686 120),Z3954⟩,⟨(R u85 Z1073 85),Z2029,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4045⟩⟩,⟨⟨(R u12 Z146 12),Z1435,Z2325,Z3359⟩,⟨(R u12 Z521 12),Z1712,Z2537,Z3752⟩,⟨Z930,(R u37 Z1880 37),(R u101 (R u85 Z2746 85) 101),(R Z3975 u79 79)⟩,⟨Z1128,(R u57 Z2067 57),(R u121 Z3037 121),Z4105⟩⟩,⟨⟨Z288,(R u85 Z1487 85),Z2354,Z3500⟩,⟨(R Z643 u5 5),Z1755,(R Z2589 u122 122),Z3824⟩,⟨(R Z988 u91 91),(R u37 Z1909 37),Z2799,Z4001⟩,⟨(R u85 Z1170 85),Z2135,(R u121 Z3150 121),(R Z4123 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u108 Z2204 108),Z3259⟩,⟨Z459,Z1536,Z2389,Z3635⟩,⟨Z818,Z1801,(R u120 Z2674 120),(R Z3917 u63 63)⟩,⟨(R u21 Z1046 21),(R u101 Z1986 101),(R u120 Z2906 120),Z4029⟩⟩,⟨⟨(R u1 Z90 1),Z1331,(R u108 (R Z2273 u76 76) 108),Z3317⟩,⟨Z502,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3690⟩,⟨Z901,Z1845,(R u120 Z2691 120),(R Z3960 u63 63)⟩,⟨(R u21 Z1078 21),(R u120 Z2043 120),(R u121 Z2938 121),Z4080⟩⟩,⟨⟨(R u12 Z152 12),(R u21 Z1449 21),Z2333,Z3412⟩,⟨(R u27 Z529 27),Z1726,Z2551,Z3757⟩,⟨(R u27 Z941 27),(R u101 Z1890 101),Z2773,(R (R Z3980 u63 63) u79 79)⟩,⟨(R u21 Z1133 21),(R u57 Z2080 57),(R u108 Z3095 108),Z4109⟩⟩,⟨⟨Z333,(R u32 Z1503 32),Z2362,Z3519⟩,⟨Z654,Z1762,Z2594,Z3868⟩,⟨Z995,(R u101 Z1932 101),(R u120 Z2837 120),Z4007⟩,⟨(R u32 Z1190 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3167,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4133,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1214,(R Z2168 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z404,(R u32 Z1512 32),Z2370,Z3545⟩,⟨(R (R Z693 u16 16) u142 142),Z1773,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3899⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u120 Z2842 120),(R Z4015 u63 63)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4152,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1288,(R u108 Z2251 108),Z3291⟩,⟨(R u12 Z470 12),(R Z1547 u96 96),(R Z2408 u63 63),Z3644⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,(R u120 Z2679 120),Z3944⟩,⟨(R u85 Z1060 85),Z2009,(R u120 Z2911 120),Z4038⟩⟩,⟨⟨(R u1 Z104 1),(R Z1340 u122 122),(R u37 Z2287 37),Z3323⟩,⟨(R u12 Z513 12),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u108 Z2462 108),Z3697⟩,⟨Z920,(R u108 Z1859 108),(R u37 (R u21 Z2710 21) 37),(R Z3968 u79 79)⟩,⟨(R u85 Z1103 85),(R u120 Z2051 120),(R u121 Z2943 121),Z4090⟩⟩,⟨⟨(R u12 Z161 12),(R u21 Z1461 21),Z2343,Z3420⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R Z1734 u33 33),(R (R Z2566 u58 58) u178 178),Z3813⟩,⟨(R u27 Z954 27),(R u101 Z1896 101),(R u120 Z2792 120),Z3993⟩,⟨(R u85 Z1156 85),(R u121 Z2102 121),(R u57 Z3112 57),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4138,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u120 Z1224 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨(R u1 Z411 1),(R u32 Z1516 32),Z2375,Z3598⟩,⟨Z719,Z1785,Z2639,Z3906⟩,⟨Z1030,(R u37 Z1959 37),Z2858,Z4022⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4158,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 Z2257 108),Z3296⟩,⟨(R u12 Z474 12),(R u32 Z1556 32),Z2414,Z3661⟩,⟨(R u85 (R u65 Z875 65) 85),Z1822,Z2683,Z3951⟩,⟨(R u85 Z1066 85),Z2020,(R u57 Z2926 57),Z4042⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2307 101),Z3351⟩,⟨(R u27 (R u12 Z518 12) 27),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3747⟩,⟨Z925,(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101),(R Z3972 u79 79)⟩,⟨(R u85 Z1108 85),(R u120 Z2057 120),(R u121 Z3027 121),(R Z4102 u63 63)⟩⟩,⟨⟨Z183,(R u85 Z1481 85),Z2347,Z3491⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1750,Z2583,Z3820⟩,⟨Z969,(R u37 Z1906 37),Z2796,Z3997⟩,⟨(R u85 Z1167 85),Z2122,(R u121 Z3138 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1242 57),(R u108 Z2198 108),(R Z3210 u122 122)⟩,⟨(R u65 Z434 65),Z1525,Z2383,Z3613⟩,⟨(R (R Z745 u16 16) u143 143),Z1797,Z2644,Z3913⟩,⟨Z1040,(R u37 Z1970 37),(R u120 Z2900 120),Z4026⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4165,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1319,(R u108 Z2266 108),(R u120 Z3304 120)⟩,⟨Z484,(R u27 Z1565 27),(R Z2430 u79 79),Z3668⟩,⟨Z897,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2688,Z3955⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2034 u56 56),(R u121 Z2935 121),Z4047⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R Z1441 u76 76) u91 91) u96 96),Z2329,Z3380⟩,⟨(R u27 (R u12 Z522 12) 27),Z1723,Z2541,Z3753⟩,⟨Z932,(R u37 Z1885 37),Z2753,(R Z3976 u79 79)⟩,⟨Z1129,(R u57 Z2070 57),(R u121 Z3039 121),Z4106⟩⟩,⟨⟨Z293,(R u85 Z1488 85),Z2358,Z3501⟩,⟨(R Z644 u5 5),Z1758,(R Z2591 u122 122),Z3825⟩,⟨Z989,(R u37 Z1910 37),Z2804,Z4002⟩,⟨Z1180,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3155,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4147 u63 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1268 121),(R u108 Z2205 108),Z3260⟩,⟨(R u12 Z460 12),Z1543,Z2391,Z3637⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1808,Z2675,(R Z3940 u79 79)⟩,⟨(R u21 Z1048 21),(R u101 Z1987 101),(R u120 Z2907 120),Z4031⟩⟩,⟨⟨(R u1 Z91 1),(R Z1336 u122 122),(R u108 (R Z2274 u76 76) 108),Z3318⟩,⟨Z504,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3691⟩,⟨Z903,(R u108 Z1849 108),(R u120 Z2692 120),(R Z3961 u79 79)⟩,⟨(R u21 Z1080 21),(R u120 Z2045 120),(R u121 Z2939 121),Z4082⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1452 21),Z2335,Z3413⟩,⟨(R u27 Z531 27),Z1727,Z2560,Z3773⟩,⟨Z943,(R u101 Z1891 101),(R Z2776 u56 56),Z3981⟩,⟨(R u21 Z1140 21),(R Z2086 u33 33),(R u108 Z3097 108),Z4111⟩⟩,⟨⟨Z336,(R u32 Z1504 32),Z2365,Z3521⟩,⟨(R (R Z665 u69 69) u79 79),Z1763,Z2610,Z3871⟩,⟨Z1001,(R u101 Z1933 101),(R u120 Z2838 120),Z4008⟩,⟨(R u32 Z1193 32),(R u108 Z2154 108),Z3178,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4134,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u120 Z1215 120),Z2170,Z3188⟩,⟨Z405,(R u32 Z1513 32),Z2371,Z3546⟩,⟨Z700,Z1774,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3900⟩,⟨Z1017,(R u101 Z1939 101),Z2849,(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4153 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1296,(R u108 Z2252 108),(R u120 Z3292 120)⟩,⟨(R u12 Z471 12),(R Z1550 u96 96),Z2409,Z3645⟩,⟨(R u85 (R u65 Z862 65) 85),Z1815,(R u120 Z2680 120),Z3948⟩,⟨(R u85 Z1061 85),Z2011,(R u57 Z2923 57),Z4039⟩⟩,⟨⟨(R u65 Z116 65),(R u27 Z1355 27),(R u37 Z2290 37),Z3325⟩,⟨(R u27 (R u12 Z515 12) 27),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u108 Z2466 108),Z3742⟩,⟨Z922,(R u108 Z1861 108),(R u37 (R u21 Z2716 21) 37),(R Z3969 u79 79)⟩,⟨(R u85 Z1104 85),(R u120 Z2053 120),(R u121 Z2944 121),Z4093⟩⟩,⟨⟨Z164,(R u21 Z1462 21),Z2344,Z3446⟩,⟨(R u12 Z567 12),(R Z1735 u33 33),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3816⟩,⟨(R u27 Z956 27),(R u101 Z1898 101),(R u120 Z2793 120),Z3994⟩,⟨(R u85 Z1157 85),(R u121 Z2106 121),(R Z3129 u63 63),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4139,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u120 Z1227 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨(R u1 Z415 1),Z1517,Z2377,Z3599⟩,⟨Z722,(R Z1787 u33 33),Z2641,Z3907⟩,⟨Z1037,(R u37 Z1960 37),(R u120 Z2890 120),Z4023⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4159,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2260 108),(R u120 Z3298 120)⟩,⟨(R u12 Z475 12),(R u32 (R u27 Z1558 27) 32),Z2416,Z3663⟩,⟨Z883,Z1825,(R u120 Z2684 120),Z3952⟩,⟨(R u85 Z1068 85),Z2022,(R u57 Z2927 57),Z4043⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3352⟩,⟨(R u12 Z519 12),(R u101 (R u65 Z1703 65) 101),(R Z2511 u33 33),Z3749⟩,⟨Z927,(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101),(R Z3973 u79 79)⟩,⟨(R u85 Z1109 85),Z2059,(R u121 Z3028 121),Z4103⟩⟩,⟨⟨Z186,(R u85 Z1482 85),Z2348,Z3495⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1752,Z2586,Z3821⟩,⟨Z972,(R u37 Z1907 37),Z2797,Z3998⟩,⟨(R u85 Z1168 85),Z2124,(R u121 Z3143 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4143,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1245 57),(R u108 Z2201 108),Z3257⟩,⟨(R u65 Z440 65),Z1532,Z2386,Z3632⟩,⟨(R (R Z747 u16 16) u143 143),Z1798,Z2645,Z3915⟩,⟨Z1041,(R u37 Z1972 37),(R u120 Z2901 120),Z4027⟩⟩,⟨⟨⟨Z88,(R Z4166 u63 63),Z88,Z88⟩,Z1325,(R u108 (R Z2271 u76 76) 108),(R u120 Z3307 120)⟩,⟨Z491,(R u27 Z1570 27),Z2435,Z3670⟩,⟨Z898,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2689,Z3958⟩,⟨Z1076,(R Z2035 u56 56),(R u121 Z2936 121),Z4048⟩⟩,⟨⟨(R u12 Z150 12),(R (R (R Z1443 u76 76) u91 91) u96 96),Z2330,Z3384⟩,⟨(R u27 Z524 27),Z1724,Z2547,Z3755⟩,⟨Z934,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2770,(R Z3978 u79 79)⟩,⟨(R u21 Z1130 21),(R u57 Z2074 57),Z3052,Z4107⟩⟩,⟨⟨(R Z298 u69 69),Z1500,Z2359,Z3505⟩,⟨Z650,Z1760,(R Z2592 u122 122),Z3854⟩,⟨Z990,(R u37 Z1911 37),Z2806,Z4003⟩,⟨Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1271 121),(R u108 Z2206 108),Z3261⟩,⟨(R u12 Z462 12),Z1544,Z2395,Z3639⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,Z2676,Z3941⟩,⟨(R u21 Z1052 21),(R u101 Z1995 101),(R u120 Z2908 120),Z4032⟩⟩,⟨⟨(R u1 Z92 1),(R Z1337 u122 122),(R u108 (R Z2275 u76 76) 108),Z3319⟩,⟨Z505,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3692⟩,⟨Z904,(R u108 Z1853 108),Z2693,(R Z3962 u79 79)⟩,⟨(R u21 Z1081 21),(R u120 Z2047 120),(R u121 Z2940 121),Z4084⟩⟩,⟨⟨(R u12 Z156 12),(R u21 Z1455 21),Z2340,Z3415⟩,⟨(R u27 Z532 27),Z1728,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3774⟩,⟨(R u27 Z944 27),(R u101 Z1892 101),(R Z2777 u56 56),Z3982⟩,⟨(R u21 Z1141 21),(R u121 Z2093 121),(R Z3100 u122 122),Z4112⟩⟩,⟨⟨Z345,Z1506,Z2367,Z3522⟩,⟨(R (R Z670 u69 69) u79 79),Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3872⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u120 Z2839 120),Z4012⟩,⟨(R u32 Z1196 32),(R u108 Z2156 108),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
