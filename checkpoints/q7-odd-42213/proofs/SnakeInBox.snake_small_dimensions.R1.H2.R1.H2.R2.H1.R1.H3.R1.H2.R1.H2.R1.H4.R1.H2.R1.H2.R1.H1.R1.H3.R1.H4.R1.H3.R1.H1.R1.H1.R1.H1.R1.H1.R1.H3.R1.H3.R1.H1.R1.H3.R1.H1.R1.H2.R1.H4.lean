import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14227955796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 14430134419) (lf 3326211)) (node (lf 11745222791) (lf 1387137825643986964) (lf 139103053652125) (lf 3227973)) (node (lf 1286173) (lf 4228309039) (lf 1007723) (lf 3539313)) (node (lf 125905424130181) (lf 1679437) (lf 1666398938913718322) (lf 15302156388))) (node (node (node (lf 4630683653) (lf 16644833376) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 9076798001593970114710) (lf 3211543)) (node (lf 1543675923) (lf 105015642841255) (lf 1843297) (lf 3342673)) (node (lf 8117414157133615939724) (lf 680003) (lf 139104396091621) (lf 3383707)) (node (lf 3691307015) (lf 15906480269) (lf 140754200477928) (lf 125355600674856))) (node (node (lf 10134560903) (lf 7583703057) (lf 14967070875) (lf 3424553)) (node (lf 47832446984211) (lf 9224227824150620029082) (lf 9445746397716005126304) (lf 3277149)) (node (lf 10805813393) (lf 954875284410613892) (lf 7584211023) (lf 125353990062096)) (node (lf 92919941079177) (lf 13893165199) (lf 1711436585126035516) (lf 16644472884))) (node (node (lf 92918464454789) (lf 3691405331) (lf 51132995575837) (lf 3408183)) (node (lf 14429642887) (lf 139100906021045) (lf 7449894951) (lf 3359079)) (node (lf 1859747) (lf 180324605132808) (lf 132507057856689) (lf 16644276252)) (node (lf 1925293) (lf 123709085573265) (lf 141304224751857) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 138552693194836) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 51132995510293) (lf 3514795)) (node (lf 1187857) (lf 12617949362) (lf 53332690034775) (lf 3424585)) (node (lf 51129505521685) (lf 4228358193) (lf 2056427) (lf 3252619)) (node (lf 125906229436549) (lf 6241755205) (lf 2023603) (lf 16107462768))) (node (node (node (lf 13221568645) (lf 131956697071716) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 1843415) (lf 3293467)) (node (lf 14161207443) (lf 1107986125593821334) (lf 53332555735073) (lf 3473749)) (node (lf 14966841499) (lf 1728707) (lf 139104396091565) (lf 3506559)) (node (lf 100616656707719) (lf 6376005711) (lf 8389615675) (lf 16644374568))) (node (node (lf 11208417415) (lf 97318390276241) (lf 68725987057755) (lf 3162411)) (node (lf 1252047979033059334) (lf 8389107771) (lf 59930162520101) (lf 3408225)) (node (lf 15100813457) (lf 647239) (lf 7449731119) (lf 138548129792016)) (node (lf 128104447385737) (lf 7583965263) (lf 139104127525053) (lf 116560447045686))) (node (node (lf 9887797121270329483268) (lf 12148170899) (lf 139103322218715) (lf 3522871)) (node (lf 10738647176) (lf 139100905971869) (lf 196819158614054) (lf 3506535)) (node (lf 29139809902597) (lf 745551) (lf 9445818464107210014928) (lf 12080021539)) (node (lf 1925307) (lf 132505178579089) (lf 141304157634800) (lf 15302418532)))) (node (node (node (node (lf 1335443) (lf 15772336214) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 1531274456545656852) (lf 3211529)) (node (lf 82209907429036952849055752) (lf 1499191) (lf 6510338127) (lf 3162443)) (node (lf 51131384569869) (lf 175926021685296) (lf 68727060930637) (lf 3375485)) (node (lf 1368103) (lf 100344827939109294114897932) (lf 1859795) (lf 16912769148))) (node (node (node (lf 882795696314450053) (lf 16108052592) (lf 882795696314450053) (lf 882795696314450053)) (lf 62125695688745) (lf 2040021) (lf 3293473)) (node (lf 46732801122323) (lf 4228341811) (lf 1585320401323032608) (lf 3408215)) (node (lf 999903581619536014) (lf 6778626117) (lf 139104127393965) (lf 10939924496)) (node (lf 1384489) (lf 5302181903) (lf 16980598971) (lf 13087703092))) (node (node (lf 1140924421) (lf 797232803100295312) (lf 68725718605853) (lf 3227955)) (node (lf 1499287) (lf 8389107765) (lf 1603336999258325028) (lf 3514795)) (node (lf 1335331) (lf 5839118407) (lf 62129856946257) (lf 13087506460)) (node (lf 1044928033423917192) (lf 5436448785) (lf 1139548160517701820) (lf 12214689846))) (node (node (lf 95118293049477) (lf 6863008549520194945170) (lf 139103053766813) (lf 3375425)) (node (lf 10537361555) (lf 1135011022429847708) (lf 136904835899561) (lf 3342701)) (node (lf 55528894275589) (lf 1794253) (lf 9445818464106941382832) (lf 1335363)) (node (lf 4094042157) (lf 5839167571) (lf 3162371) (lf 16107724912)))) (node (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 1540282755446358086) (lf 3358995)) (node (lf 7674638256168252850316) (lf 1396149973036711958) (lf 15101321423) (lf 3342667)) (node (lf 121508719730829) (lf 175925887369248) (lf 110016824881924623630630956) (lf 3473789)) (node (lf 3691323431) (lf 14832738501) (lf 16712130743) (lf 13087604776))) (node (node (node (lf 4764803079) (lf 16913358972) (lf 4764803079) (lf 4764803079)) (lf 62125695672361) (lf 6376087635) (lf 3227943)) (node (lf 46732801122309) (lf 12685107379) (lf 15101305041) (lf 3539287)) (node (lf 6509830173) (lf 55531042086981) (lf 1957999) (lf 13087408144)) (node (lf 1333088032240467976) (lf 14027448519) (lf 1711436586065690716) (lf 125356405981236))) (node (node (lf 9731907719) (lf 3691421747) (lf 68725987057741) (lf 3473717)) (node (lf 14429905047) (lf 33538661785629) (lf 1062977070778040484) (lf 3424613)) (node (lf 811043) (lf 4765294601) (lf 13577312605488510795824) (lf 125354795368476)) (node (lf 10994736881380318609442) (lf 7583965201) (lf 210014909087806) (lf 138550679928886))) (node (node (lf 918828892453732493) (lf 33538661720085) (lf 139103322218653) (lf 3506497)) (node (lf 12550627475) (lf 4228309039) (lf 136355549880488) (lf 3441009)) (node (lf 95119098552453) (lf 1925327) (lf 1007667) (lf 14362632278)) (node (lf 7315234853) (lf 5839151123) (lf 3252619) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 15772319828) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 8043744303020015894674) (lf 3350935)) (node (lf 13892706439) (lf 11363464594523139899412) (lf 9298167940976811344076) (lf 3342661)) (node (lf 51129505521691) (lf 12819325111) (lf 1941739) (lf 3359091)) (node (lf 99517413499013) (lf 5436448837) (lf 2056439) (lf 1925155))) (node (node (node (lf 4630814725) (lf 138553498501216) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 16711868629) (lf 3277079)) (node (lf 1812111379) (lf 855784546461073558) (lf 53332690051153) (lf 3375445)) (node (lf 990895282853224588) (lf 811075) (lf 132507057823949) (lf 3408255)) (node (lf 88858040197222780681601030) (lf 8707854109071898083468) (lf 2056315) (lf 11275165736))) (node (node (lf 11208302727) (lf 97318524493969) (lf 9224371956933029675162) (lf 3457321)) (node (lf 47832446984199) (lf 1548349) (lf 1859683) (lf 3342685)) (node (lf 15100813469) (lf 1026932878448541828) (lf 7584210991) (lf 15771762704)) (node (lf 97318121824393) (lf 16040714383) (lf 139105067049149) (lf 138550545711156))) (node (node (lf 11342520453) (lf 92484965266054652776169490) (lf 68725718556701) (lf 3424567)) (node (lf 14429905047) (lf 139100906021021) (lf 7449665575) (lf 3408231)) (node (lf 1351717) (lf 180325276237832) (lf 141303419347121) (lf 138548935098396)) (node (lf 1433763) (lf 132505178595473) (lf 141304224751841) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 1531274456545771588) (lf 3547567)) (node (lf 26940249612297) (lf 12148162724) (lf 6510338139) (lf 3457353)) (node (lf 51131384602653) (lf 4228358177) (lf 1941613) (lf 3449251)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 2056419) (lf 2031651))) (node (node (node (lf 11074117765) (lf 16644866148) (lf 11074117765) (lf 11074117765)) (lf 16040452239) (lf 2040023) (lf 3326235)) (node (lf 945853788618670227) (lf 1107989974220062870) (lf 1585320401457348688) (lf 3490133)) (node (lf 855771900466610318) (lf 1859779) (lf 139104127590605) (lf 3539327)) (node (lf 819750800968704162) (lf 7449747535) (lf 1007707) (lf 138549740404776))) (node (node (lf 7305658333200028598407) (lf 132503030833321) (lf 53332555816989) (lf 3244331)) (node (lf 1237139) (lf 68723570860085) (lf 59930162274341) (lf 3440993)) (node (lf 10805813393) (lf 712775) (lf 132507191861423) (lf 10940022812)) (node (lf 792726454291169416) (lf 62128917192783) (lf 1153060609606910172) (lf 117659958689846))) (node (node (lf 86321394720901) (lf 12550856883) (lf 123709890977949) (lf 3359035)) (node (lf 1270046982634954770) (lf 139100905906333) (lf 196819963920422) (lf 3539303)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 12080930868)) (node (lf 1053944579064430754) (lf 132506252353681) (lf 141304157634784) (lf 1597547)))) (node (node (node (node (lf 1597587) (lf 131955757547606) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 120960574963908) (lf 3178765)) (node (lf 6493974569610265067656) (lf 30239992635415) (lf 6376087639) (lf 3244363)) (node (lf 85837127663781805736280084) (lf 175926021685280) (lf 68727060930605) (lf 3391869)) (node (lf 30239724216359) (lf 14027432133) (lf 1859763) (lf 98967321215016))) (node (node (node (lf 1105927) (lf 2031723) (lf 1105927) (lf 1105927)) (lf 3288719377) (lf 2040033) (lf 3178789)) (node (lf 29139004465157) (lf 8254906427) (lf 15101321437) (lf 3424599)) (node (lf 999903581216882830) (lf 6778691653) (lf 8855504637150434525356) (lf 98965710602256)) (node (lf 22542605918217) (lf 7449862223) (lf 1135045110511911098) (lf 116560312827956))) (node (node (lf 2751537157) (lf 1080961229026328744) (lf 53332555767885) (lf 3375413)) (node (lf 1761431) (lf 4094009373) (lf 1603340847750348836) (lf 3539297)) (node (lf 303139) (lf 5839052807) (lf 62129856946225) (lf 116558702215196)) (node (lf 1044931881915957384) (lf 62128917192781) (lf 1153060608667254972) (lf 15772074038))) (node (node (lf 112710479093893) (lf 1482805) (lf 139103322218709) (lf 3408193)) (node (lf 12550643867) (lf 1564735) (lf 136905372803241) (lf 3285391)) (node (lf 88253503491431971867082756) (lf 1925325) (lf 9445818463007429755056) (lf 14227767331)) (node (lf 7315267629) (lf 6107603027) (lf 3187075) (lf 2031683)))) (node (node (node (node (lf 4630585349) (lf 15033262176) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 1540282755446358038) (lf 3178773)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 14967070935) (lf 3391821)) (node (lf 846764701413228684) (lf 1597507) (lf 110016382146554406048989228) (lf 3506557)) (node (lf 2751782919) (lf 15906480325) (lf 16577650871) (lf 116559507521576))) (node (node (node (lf 2617434119) (lf 16644964464) (lf 2617434119) (lf 2617434119)) (lf 7583703085) (lf 6107586587) (lf 3309863)) (node (lf 10182836931262867980292) (lf 12685107355) (lf 17248821469) (lf 3391835)) (node (lf 6509830161) (lf 55531042021381) (lf 925807) (lf 116557896908816)) (node (lf 1333091880732508168) (lf 14966989007) (lf 1711436586065690684) (lf 12080472116))) (node (node (lf 92918464454791) (lf 3959857203) (lf 53332555702301) (lf 3506485)) (node (lf 12282159251) (lf 68723570810925) (lf 1044961022799544484) (lf 3457381)) (node (lf 1351843) (lf 5436383241) (lf 1657386792661942320) (lf 10469859356)) (node (lf 1433773) (lf 62128917192721) (lf 210014908956734) (lf 14227767363))) (node (node (lf 9731956871) (lf 11363464594523139899412) (lf 139103053717709) (lf 3522881)) (node (lf 14698111123) (lf 516151) (lf 893035) (lf 3457393)) (node (lf 125905692598437) (lf 1794243) (lf 811091) (lf 15033172003)) (node (lf 7315365933) (lf 14698586323) (lf 3260675) (lf 117661971955796))))) (node (node (node (node (node (lf 1204357) (lf 131955623329876) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 1744981) (lf 3416479)) (node (lf 13892968591) (lf 1387141674136010772) (lf 9298167940976811278492) (lf 3375433)) (node (lf 33537051025429) (lf 12819292335) (lf 1958123) (lf 3391859)) (node (lf 125906229502117) (lf 6241787981) (lf 2023651) (lf 1335403))) (node (node (node (lf 9463472261) (lf 15301697636) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 1761493) (lf 3293463)) (node (lf 1812127763) (lf 1107989974220161190) (lf 53332690051105) (lf 3391829)) (node (lf 10403111055) (lf 1614019) (lf 132507057823917) (lf 3441023)) (node (lf 100617059377319) (lf 1695823) (lf 1024123) (lf 15771959336))) (node (node (lf 11208351879) (lf 132503030849705) (lf 1810525) (lf 3506473)) (node (lf 1252030384766599174) (lf 4094124085) (lf 827491) (lf 3318163)) (node (lf 1319057) (lf 1630279) (lf 909391) (lf 131951059927056)) (node (lf 128104984289447) (lf 1712209) (lf 141304224653501) (lf 12214362166))) (node (node (lf 11342585993) (lf 12282405043) (lf 105180088500219139439820828) (lf 3473719)) (node (lf 1237129) (lf 103915996946589) (lf 196819964149830) (lf 3424615)) (node (lf 29140078370853) (lf 180325276221448) (lf 141303419314385) (lf 11274616867)) (node (lf 1532079) (lf 132506252353741) (lf 141304224686305) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 125358687682646) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 1531274456545771540) (lf 3383707)) (node (lf 82209907429036952849072140) (lf 103366241173668) (lf 53332690001999) (lf 3490121)) (node (lf 33537050976269) (lf 4228259873) (lf 68727060930661) (lf 3187075)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 2056403) (lf 2031779))) (node (node (node (lf 13221601413) (lf 138553766936676) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 16711950549) (lf 3522845)) (node (lf 29139004465171) (lf 9076653868811560468630) (lf 1585320401457348640) (lf 3539285)) (node (lf 999887088542466190) (lf 1613893) (lf 139104127590573) (lf 85771570872336)) (node (lf 783718705347707014) (lf 6375989319) (lf 1007675) (lf 100067638165556))) (node (node (lf 1122313) (lf 132503030833297) (lf 68725718605909) (lf 3309867)) (node (lf 12282159251) (lf 4094074925) (lf 1603340847750594628) (lf 3473761)) (node (lf 15100813469) (lf 5839052807) (lf 131407344681134) (lf 98966515908636)) (node (lf 1044931881915957412) (lf 6510223437) (lf 1153060609606910140) (lf 123157516910646))) (node (node (lf 95118293082253) (lf 12282388627) (lf 139103053766869) (lf 3391803)) (node (lf 1270064574820999186) (lf 851282596235411612) (lf 136905372803301) (lf 3178861)) (node (lf 55528088969221) (lf 1695949) (lf 8892402629997261095088) (lf 12214255651)) (node (lf 1417261) (lf 1008921229322190992) (lf 141304157569248) (lf 1925315)))) (node (node (node (node (lf 873787397950718084) (lf 16644751446) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 1761367) (lf 3490065)) (node (lf 7674566190327676371080) (lf 34638307581975) (lf 6376054863) (lf 3260747)) (node (lf 85837127663781805736230924) (lf 1441185969645944864) (lf 68726792429645) (lf 3416479)) (node (lf 3154452519) (lf 14832771277) (lf 1728691) (lf 100066832859176))) (node (node (node (lf 1543577607) (lf 2031851) (lf 1543577607) (lf 1543577607)) (lf 7583703087) (lf 136354475983060) (lf 3227941)) (node (lf 46731190509573) (lf 94905178124558541550665754) (lf 15101321425) (lf 3473751)) (node (lf 1318945) (lf 5704818693) (lf 9298240007368015970476) (lf 100065222246416)) (node (lf 26940786647049) (lf 7449731087) (lf 2072701) (lf 117659824472116))) (node (node (lf 2751602697) (lf 1080961229026328720) (lf 68725987057749) (lf 3391797)) (node (lf 12282159239) (lf 8389107757) (lf 130307497435301) (lf 3375461)) (node (lf 319523) (lf 118211393151111) (lf 1657386792662171728) (lf 117658213859356)) (node (lf 1044931881915941000) (lf 7584096337) (lf 7449862207) (lf 131953610063926))) (node (node (lf 112711552966797) (lf 33538661834789) (lf 139103322218701) (lf 3440961)) (node (lf 14698127515) (lf 4228341815) (lf 136355549880548) (lf 3375473)) (node (lf 88255274378863047984037892) (lf 1695939) (lf 1007715) (lf 14228414548)) (node (lf 4094009381) (lf 5704933395) (lf 3195139) (lf 2031811)))) (node (node (node (node (lf 2483134469) (lf 15772418144) (lf 2483134469) (lf 2483134469)) (lf 7449468943) (lf 1540278906820018198) (lf 3326229)) (node (lf 7674638256168252833928) (lf 1396149973036613654) (lf 14967038159) (lf 3359055)) (node (lf 990879889489084556) (lf 565315) (lf 110016824881924623630434348) (lf 3539325)) (node (lf 30239724199943) (lf 13758931085) (lf 16712130793) (lf 117659019165736))) (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 3288670225) (lf 104576584825608357357961242) (lf 3375401)) (node (lf 10182981046450943836164) (lf 16845873339) (lf 15101304993) (lf 3440987)) (node (lf 1297089471455658000) (lf 97926681115943859833552900) (lf 7584211023) (lf 117657408552976)) (node (lf 1333091880732491784) (lf 16040730831) (lf 1711436586065559612) (lf 15772057652))) (node (node (lf 11342520455) (lf 3557187603) (lf 68725987057693) (lf 3522869)) (node (lf 14429642899) (lf 68723570810909) (lf 1062975421309026468) (lf 3506533)) (node (lf 1368227) (lf 180325276237892) (lf 1657386792527724592) (lf 15771861020)) (node (lf 1417379) (lf 101553901350691461298487312) (lf 210014103650366) (lf 14228676692))) (node (node (lf 11745239183) (lf 1387141674136125476) (lf 121510330736797) (lf 3547567)) (node (lf 14698373275) (lf 516143) (lf 909419) (lf 3482023)) (node (lf 99517145063557) (lf 1925339) (lf 811059) (lf 15033720928)) (node (lf 11879686309) (lf 14295916691) (lf 3293443) (lf 123159530176596))))) (node (node (node (node (node (lf 1335429) (lf 16644735060) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 51132995625029) (lf 3449251)) (node (lf 927837190414786694) (lf 103366241173668) (lf 1826911) (lf 3408201)) (node (lf 33537319477269) (lf 105015844192430) (lf 1925347) (lf 3424627)) (node (lf 125905692565637) (lf 7315529805) (lf 2023635) (lf 16107044899))) (node (node (node (lf 11074084997) (lf 15772450916) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 16711950551) (lf 3326231)) (node (lf 82814444134824463330082835) (lf 1107989974220161174) (lf 53332689952801) (lf 3424597)) (node (lf 14966546575) (lf 1630403) (lf 139104396091597) (lf 3473791)) (node (lf 96218610196615) (lf 5436465223) (lf 8389615707) (lf 131952670539816))) (node (node (lf 13355835527) (lf 132503030849681) (lf 53332555817045) (lf 3522857)) (node (lf 1252047976952643590) (lf 4094124061) (lf 1876069) (lf 3375457)) (node (lf 1843361) (lf 5839118407) (lf 909359) (lf 16644177936)) (node (lf 128104447402121) (lf 6510223439) (lf 141304224522429) (lf 13087719478))) (node (node (lf 756683911430455428) (lf 12550840499) (lf 105181121531399715726917660) (lf 3506487)) (node (lf 1319049) (lf 139100905971885) (lf 196819964149798) (lf 3457383)) (node (lf 55528357437477) (lf 647245) (lf 141303419314353) (lf 11275624488)) (node (lf 1925295) (lf 123709085556881) (lf 141303956250849) (lf 15301640259)))) (node (node (node (node (lf 1597575) (lf 14362173526) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 1531270608053633044) (lf 3178761)) (node (lf 82209907429036952849072136) (lf 12617949348) (lf 6510338135) (lf 3539273)) (node (lf 51131384569877) (lf 4094042145) (lf 62129722662989) (lf 3219847)) (node (lf 8412526040113556504708) (lf 7315496973) (lf 2056371) (lf 16912449571))) (node (node (node (lf 13221798021) (lf 16107044971) (lf 13221798021) (lf 13221798021)) (lf 3288719401) (lf 1843413) (lf 3244321)) (node (lf 46731190509587) (lf 4228358203) (lf 1585320401457250336) (lf 3359063)) (node (lf 999903581619568790) (lf 5704884293) (lf 130307497500845) (lf 9663963152)) (node (lf 819750800901554310) (lf 7449731143) (lf 16980599003) (lf 12080144436))) (node (node (lf 2751537159) (lf 132503030800529) (lf 51133398294557) (lf 3326251)) (node (lf 1237127) (lf 4094074909) (lf 1603340847750594596) (lf 3490145)) (node (lf 123705863938193) (lf 581639) (lf 1974385) (lf 100066027552796)) (node (lf 8560081976655523119240) (lf 7583965261) (lf 1153060609606779068) (lf 125356540198966))) (node (node (lf 112710479126669) (lf 12550824083) (lf 121510733455517) (lf 3350935)) (node (lf 1270064576834273307) (lf 1135011022429913260) (lf 132506789388457) (lf 3309933)) (node (lf 55528894341157) (lf 1679555) (lf 9445818464107209818288) (lf 12215148598)) (node (lf 3288703013) (lf 1728595) (lf 141303889133792) (lf 16107044931)))) (node (node (node (node (lf 1409359877) (lf 138552827412566) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 52232641372183) (lf 3522833)) (node (lf 7674638247921714299016) (lf 1396149973036711974) (lf 15101321435) (lf 3293515)) (node (lf 103914386186381) (lf 175926021586976) (lf 68726792429613) (lf 3441021)) (node (lf 30239321546759) (lf 15906513101) (lf 1126035161941164210) (lf 11274838056))) (node (node (node (lf 2617319431) (lf 16912449643) (lf 2617319431) (lf 2617319431)) (lf 3288703017) (lf 6376104027) (lf 3309861)) (node (lf 46732801187861) (lf 12819341499) (lf 17248821471) (lf 3490135)) (node (lf 2214830097) (lf 6778560517) (lf 9298226494919463764140) (lf 9664225296)) (node (lf 1333091880732508196) (lf 100949364644900102929432590) (lf 68727732019293) (lf 123157382692916))) (node (node (lf 9740061023700435124228) (lf 1466419) (lf 53332555767837) (lf 3424565)) (node (lf 14429642887) (lf 8389107741) (lf 1062977070778040516) (lf 3391845)) (node (lf 417827) (lf 113263053914246) (lf 1657386792662171696) (lf 123155772080156)) (node (lf 385069) (lf 6510223377) (lf 210014909087838) (lf 16644489270))) (node (node (lf 918828891648401540) (lf 29140480991253) (lf 123709890863261) (lf 3473729)) (node (lf 102814874558611) (lf 516155) (lf 136355080077480) (lf 3408241)) (node (lf 99517413531813) (lf 1794255) (lf 1007699) (lf 14362001443)) (node (lf 3020201997) (lf 6107619411) (lf 3227907) (lf 16912449603)))) (node (node (node (node (lf 2483200005) (lf 131956428636256) (lf 2483200005) (lf 2483200005)) (lf 11879702695) (lf 1540282755446259734) (lf 3162391)) (node (lf 1204243) (lf 11437260579116744491030) (lf 1008928926708973774) (lf 3178833)) (node (lf 990895282853224602) (lf 581699) (lf 110016824868412175078228012) (lf 3359103)) (node (lf 3691372583) (lf 15906611405) (lf 17249018089) (lf 123156577386536))) (node (node (node (lf 4765048839) (lf 16913465468) (lf 4765048839) (lf 4765048839)) (lf 7583703081) (lf 14832853147) (lf 3408169)) (node (lf 1237015) (lf 12819325083) (lf 17248821409) (lf 3178845)) (node (lf 1319069) (lf 125907840311429) (lf 7584210991) (lf 123154966773776)) (node (lf 97318121824421) (lf 14027448463) (lf 14020088513050138345532) (lf 131953475846196))) (node (node (lf 9731907717) (lf 3959873587) (lf 68725718556749) (lf 3359031)) (node (lf 118209782145171) (lf 103916399665309) (lf 1062977070777794724) (lf 3539301)) (node (lf 1466531) (lf 1477224662940811272) (lf 132507057856721) (lf 131951865233436)) (node (lf 1532077) (lf 132506252353743) (lf 1720442135247568958) (lf 14362001475))) (node (node (lf 13892722831) (lf 1387141674136125460) (lf 139103053717661) (lf 3178821)) (node (lf 981886983818403986) (lf 4228341815) (lf 876643) (lf 3506545)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 679987) (lf 15301640227)) (node (lf 12685025453) (lf 14698602707) (lf 3318163) (lf 125358553464916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1062420c34b0831 0x1d82421c351091a 0xb0c16785d108fe 0xa8c2c482aa908b) (w 0xaae38586ca8547 0x60e0c182e5051d 0xa3a423c265054d 0x16942ed484982fa)) (q (w 0x21361f8841a9097 0x213e10182050235 0x21462dc85770815 0x1b5a429c5770bb5) (w 0x1c8435748558e2a 0x197a42cc68510af 0x1c54389485b8e42 0x16e442fc6c910bb))) (q (q (w 0xa5a431c4ad10c3 0x5d40ec83010326 0x17cc2fc86330c96 0x219600085f10bee) (w 0x1762115c22b010d 0x15e414c48678a76 0x182439286670bb6 0x21a635986b70c0e)) (q (w 0x1032435c57f0835 0x1c8438f486d87e2 0x52438c71110df 0x1bda439c0cb019e) (w 0x15542dc887590ba 0x1f0c29087b890ef 0x160c2e548798f7e 0x21f626284e490f7)))) (q (q (q (w 0x1abc43fc7210d45 0x220e38a86729103 0x1c7c442c7210d8d 0x103a444c4af110f) (w 0x1c0c2c0488b9102 0x1bf435a47038c1a 0x216c329488d8dce 0x22462bd84d0911f)) (q (w 0x1b24449c7150d49 0x225e29084d6912b 0x1064442c8850d5d 0x226e36886ce9133) (w 0x227e257889d8cf2 0x1a9a450c8830ca9 0x15dc2eb48a38e16 0x209c0f548a58832))) (q (q (w 0x229e0ad817702fe 0x19c2454c2fb0bb5 0x188406248ab8e42 0x22b642d86708c43) (w 0xa22457c13f0255 0x4fc09648b18b12 0x22d61d085d09167 0x9ea45bc65f052d)) (q (w 0x1c8437a427b84b2 0x174a45dc6e11173 0x17fc31248bd8a42 0x18962c785cc8bff) (w 0xdac32686c50d2d 0x9a414448bf83b2 0xec41da88a49183 0xed616185ce8763))))) (q (q (q (q (w 0x193e0ec86030c9d 0xa8a452c8530831 0x15f426848c38352 0x231e17485ce918b) (w 0x189a464c2650511 0x7f40f546278c06 0x233638a86549197 0x1fd63c687f50029)) (q (w 0x196a467c5270ba5 0xa04468c6ab0da2 0x235612c88d3881e 0x1b6c46bc6fd0d51) (w 0x236e268840f11b3 0xa2246ec8950961 0x69415148df85d2 0x22ae455871e91c3))) (q (q (w 0x1042471c8a10631 0x1b4435548dd91ba 0x239e468840e91cb 0x23a60ad815d03a1) (w 0x1b54475c7210dc1 0x23be2d585da91db 0x23c62c385950551 0x762479c57f081d)) (q (w 0x22e438f464d8c9a 0x23d62ee855b1173 0x15ca47bc479118d 0x106a47cc5290496) (w 0x1f8443948fb90a6 0x237a439c0d30ef2 0x22b418948df84ca 0x23fe385871691fb)))) (q (q (q (w 0x24a480c45d0b79 0x16942de490380d6 0xa5c42d8710920b 0x241e2d282fb0b7a) (w 0xc4a484c2fb052d 0x23f414b490b8ce2 0x220c38948fd85f6 0x18fa486c3131107)) (q (w 0x6dc487c6550e2a 0x24460b5823f04fa 0x244e320870b0ce9 0x127a48ac39b0a69) (w 0x15fc13f44418882 0x1c9435b88a4922f 0x198c33386070c12 0x229617d848f052e))) (q (q (w 0x1c9448cc70b0d65 0x22a448ec4191237 0x123c45285790afe 0x247e3858688914b) (w 0x248e1b189218d96 0x1c2c3314925895e 0x176c14b86638e4a 0x24a638485f6924f)) (q (w 0x14d2495c0010c96 0x24b626b84db040e 0x7aa497c20703a9 0x1c2c320493185ce) (w 0x24c617089309267 0x24a434949358512 0x12aa494c36b0002 0x1c4c2de486190c2)))))) (q (q (q (q (q (w 0x217c2de49378c0a 0x9f249dc4b11273 0x1c24349493d84b2 0x2506132828a927f) (w 0x1a1a4a1c48f0831 0x22da4a2c6a50e2a 0x11c422148b78c1a 0x14ac26c444381ea)) (q (w 0x25262be8296928f 0x7aa4a5c259052d 0x13424a6c2e305d6 0x221c2ed494f82d6) (w 0x4b415f830692a3 0x180c30042bf8262 0x180613480aa860f 0x136c10085631229))) (q (q (w 0x158e0bf84d903aa 0x1b5c205857b0999 0x7aa301c6050d4a 0xa2c14483030406) (w 0x1c4236bc265108e 0x1b4435b491590ae 0x6da4aac66712a7 0x9ac0f5495782d6)) (q (w 0x16f4185884a92b3 0x1b1c3888725095a 0x1acc306860712b7 0x16941f884190d5e) (w 0xbec4a5460d88aa 0x115c05b840c8d67 0x257e44e831292bb 0x102a44cc8990959)))) (q (q (q (w 0xb4413f49618afe 0x25961f8841892c7 0xc4a486c90d0b79 0x25a613f89679142) (w 0x15a24b5c9390959 0x15a429b85710402 0x25be44185ba92db 0x19144b8c23f0375)) (q (w 0xf541b1868d0c12 0x25d64aa829a92e7 0xb444bbc5130b75 0x25ee368868c92f3) (w 0x6ec1b1897d8c8a 0x26062a985ba92ff 0x10424c1c3db095d 0xccc20549858666))) (q (q (w 0x26264518716930f 0x262e2de85770819 0x181c30487170d56 0x2304c6570cb6) (w 0x10322fbc5f90bee 0x15fc2fcc6070d4e 0x18242de827f0e2e 0x103444089428caf)) (q (w 0xfb42b446a787e2 0x15c41cb853687db 0x3cc09743978ad6 0x1836247860c8a6f) (w 0x1f3a4c6c3330f71 0xe2c2dc498f8666 0x181c344835c9323 0xa1a303c4b10d96))))) (q (q (q (q (w 0xaac320499384ca 0x190630586468557 0xd8a323c60b0cd1 0x3cc090466987aa) (w 0x1976305865c8243 0x12c2495c92b03b1 0x182413f49959242 0xd724ccc579132f)) (q (w 0x192c0ec499b87aa 0x26764c4840c8c97 0xdaa4cfc5750999 0xb7c0f546938d26) (w 0x15dc2de42e585ca 0x181435287130816 0x1bee37e86fa9343 0x12c42ae89a38d9a))) (q (q (w 0xf541998606934b 0x26a6199835c934f 0x1a1a4d5c58f0519 0x8fc4ab49ad90aa) (w 0x26c642a863e935f 0x19ec2ae860b0e01 0x26ce10182888c17 0x103a4dac6fd0d15)) (q (w 0x1ac09149b7928a 0x181435284109373 0xb0607982c09377 0x176a4dec52d09b1) (w 0x114c20549bf8af2 0x17cc2f880009383 0x17ce33983188be3 0x12b2321c6fd0c85)))) (q (q (q (w 0x25d420e49c388ae 0x271e196840a938b 0x250a4e4c48f1131 0x115c3a749cb87e2) (w 0x273e36384ac939b 0x27462d282fb1219 0x6e24e9c2d10b75 0x3c408f49d582d6)) (q (w 0x2766036809893af 0x1c4c13f85790b79 0x12ba302c6050caa 0x26232ac41f110a) (w 0x25f44ea4713849a 0x277607880aa93b7 0x12c24efc57904fd 0x278e18b89e1913a))) (q (q (w 0x134a4f2c7210d09 0x3a24f3c6d10dba 0x17c04a49e981a2 0x27b6390863c93d7) (w 0x19404d465f8cbe 0x27c62f0857093df 0x265a4f9c0f5023d 0x9f24cbc2dd016e)) (q (w 0x14342dc496792ce 0xf5c36784b093eb 0x8f418c86790da2 0x27e644284aa93ef) (w 0xbba4f5c06b13d5 0x19e418c42ef8576 0x1b3e25886cf0da2 0x10724fdc23d0631))))))) (q (q (q (q (q (q (w 0xbc214fc29f12aa 0x93c4f749558406 0x2a6054840293df 0x22a24fec0d1054d) (w 0x280624789ff8b4a 0xa7618b88ad0539 0x102a501c97d06c1 0xccc502c5c11312)) (q (w 0x265e2318996940f 0x133a504c7210da9 0x26242de4a0b8afa 0xb7405b846310da) (w 0x13942ba85de941b 0x1fb40548596941f 0x2a6284837d0a0e 0x10743f6c57b09c9))) (q (q (w 0x163c0fe82869423 0x26a509c2010b9a 0x14ec2eb4a1580fa 0x2866231840c942f) (w 0x1c9250dca090e3d 0x25141b24a1d8e16 0x23fe47f86d8943f 0x288642688810819)) (q (w 0x16f2511c6d10dd1 0x223420e499d933a 0x288c3464a2589d6 0x1c54371468d89d2) (w 0x289e4d683609447 0x22fa514c2050245 0x13a2515c5450a8e 0x21641b04a2d8af6)))) (q (q (q (w 0x28c638586f8945f 0x23c415382230359 0x1bd42ad4a338b2a 0x21b4440841c946b) (w 0x13a251bc3f10696 0x1adc2be86d10dd2 0x28e62ba84e48d6f 0xa7e20e86b7053d)) (q (w 0x133235bc70b0db1 0x142c2e646d991b2 0x287650e86e49477 0x1b9a38fc87f0e3d) (w 0x288c35246e78dfa 0x21fe4f686e08d4b 0x1aaa4f6c50d0b75 0x23fc2df46ab93ce))) (q (q (w 0x2fc15445bf89a6 0x1bf436d49e78322 0xa2415b89548db7 0x28c434446fd8516) (w 0x173c2c782888d13 0x134a4aac40b088a 0xa240b1858f1476 0x28b420e4a23851e)) (q (w 0x28ee19684d09463 0x173251ec87f09d5 0xd2c4094a3f8a42 0x134450486ae9483) (w 0x13141a58333083a 0x232e11088ca8d5f 0x28262dc88750ab9 0xd92521c593050d))))) (q (q (q (q (w 0x164c1454a4587b2 0xc1e1838000948f 0x102a504c5a51411 0xd92345c68b11ae) (w 0xd2c14f48d780aa 0x292e03e81309493 0xbc2526c4630b79 0x62414541e583ca)) (q (w 0x211c11182a8949f 0x22ac2ee4a5184ca 0x16c452881ea94a7 0x1a241b14a558b06) (w 0x295e1ec853b0ab6 0xa2a52cc4c509cd 0x26dc1b049b39366 0x64417982a2936f))) (q (q (w 0x19ee33e867a94b7 0xc1415182250261 0xa8a52fc14714bb 0xf642ae4a61843e) (w 0x29961f5809c94c7 0x299e1a584c509d1 0x289236bca510dad 0xd82512c53b0696)) (q (w 0x299c19986e113ca 0x1b9638586e48dc3 0x28824f2c0b71431 0x1aac2054a2187e2) (w 0x29a62d285d88d57 0x1a061b5893f0d01 0x24fe2e5858b09b9 0x632535c3331059)))) (q (q (q (w 0x8aa536c02b040a 0x56c536422b8786 0x6ae0ae81aa94db 0x16ca138c15f04e1) (w 0x14142a645b38a12 0xc9e19383568a9b 0xd021abc3290805 0xc941a14341864a)) (q (w 0x6be0ae81ae8687 0x14ca0d6c15d0359 0x140c29a44038a06 0x6360ad818c8a67) (w 0x63a0c5c15b0315 0x1664423418f82b6 0x29be2cc85a08a6b 0x147a465c15b1195))) (q (q (w 0x13ec28e451f89f6 0x146e27d851a8a3b 0x68a28cc4fb0a31 0x55c13141a382aa) (w 0xcf618e833c84c7 0x5d20b9c15302e5 0x16644fe417582a6 0x27ae0a589ea93fb)) (q (w 0x28ca509c2e71425 0x12541d84a338b0e 0x28ae27e8a2a8763 0x2432c15310c9) (w 0x17d400045fd8bfa 0x62fd80008beb 0x762053c619014d 0x194413141d98c92)))))) (q (q (q (q (q (w 0x17ee33582b484c7 0xdaa15ac66d0569 0x1a541b546198d22 0x194634b836a8c93) (w 0xe421b5c69906d5 0x1a741db43918d36 0x19ae35d843c876f 0x160221ec6bd0879)) (q (w 0x1c1c2c0466d8e0a 0x29e39080a68b03 0xeda2fdc7210bf5 0x1c5415a43b78e42) (w 0xe4638a8390856b 0x19b2335c7150cd5 0x1c2c2c0466d8e2a 0x185636886148b03))) (q (q (w 0x185a316c67d0c59 0x1c3430f46178cfa 0x76638681d88c3f 0x17d230cc70d0c31) (w 0x1c2431a45f58e1e 0x18e638486388c6b 0x2131c70904c5 0x1bcc32440018de6)) (q (w 0x18a636286288c93 0x17f2318c6c50c61 0x1b1432845fd8d8a 0x18ae337862a8ca3) (w 0x5230ec66f0c39 0xca400a437586ea 0xc9619280148653 0x52337c7eb0029)))) (q (q (q (w 0xcac00a431b8636 0xdbe1b780148657 0x521bdc37b0029 0x1fa400a467d8f32) (w 0x1a563ee80148d23 0x5234bc7f90029 0x1f8400a46998fe2 0x1a763e380148d37)) (q (w 0x5235dc7e50029 0x1ce400a46bd8f62 0x563a880148d8b 0xdfa009c01306fd) (w 0x3c1bf40098012 0xdfe3c2866e801f 0xcaa18dc7710635 0x1d9c33e432b82c2))) (q (q (w 0x19f63c086908cdf 0x1a5a348c7750d29 0x1e2434c46958f22 0x1a663bc869a8d2f) (w 0x1aea34dc76f0d39 0x1dac35e469d8efa 0x1af639886c48d77 0x158a00ac74b0029)) (q (w 0x142c26e456389e2 0x5ac462827c8d8b 0x97412d892a8da3 0xa1413f81690de7) (w 0x26cc013818c8e0b 0x215436847078516 0x4c3fa46d1919a 0x1c2641a8009001e))))) (q (q (q (q (w 0x1c2e06a80cd0fe9 0x197435b8a0b04f9 0x14342dd871d0e2e 0x191c14c470d82d6) (w 0xa2a38ac72b0e1f 0x298a390c17f04d2 0x1efa398c2410a1a 0x5f414547398a76)) (q (w 0x21a4426474b84ca 0x196436d84ce8ea3 0x5ac386827d0aea 0x238c13e47998a1a) (w 0x1c342bc87988f63 0x1e662d688a88e1b 0x1f1e11082290125 0x1f761478a6d0245))) (q (q (w 0x1f861fa83f31251 0xd923f2c3d506c9 0x58c26847e9932a 0x2154205857b051e) (w 0x23cc13f47eb9126 0x195a3f8c8cd1126 0x66c49546579332 0x99c1444195832a)) (q (w 0x231624588ee8ff3 0xf2e1e583d306d5 0x1742052c0a501d9 0x66452c40ed8b1e) (w 0x13ec27e855687a7 0x5540a981b691c7 0x126c1ff844291df 0x37405543ff8b5e)))) (q (q (q (w 0x110e07882690802 0x147a479c44706d5 0x12b2494c6510dde 0x122c4628995910e) (w 0x98414c4999888e 0x298e223840a9417 0x111c538c48b0959 0xe7e1cf840294e7)) (q (w 0x29c253ac5b10b9d 0xbc1a14a718896 0x6642744a778736 0x127424d870894f3) (w 0x131429d84e48937 0x29f633d831894f7 0xa6a53fc579052d 0x133c3bf4a81832e))) (q (q (w 0x1332541c15302b2 0x14042dc4a858a1a 0x2a262d485bc950f 0x37606e80e10fe9) (w 0x2a2e10a82170bb1 0x2a36190831d0815 0x85e10a82170bb9 0x13ec30c86ed0a39)) (q (w 0x1a7a548c1f3151f 0x7cc28e469f8c32 0x2a4e27f84ce8a3b 0x98e15882630c95) (w 0x57428282271261 0x2a562be84e88563 0x6e2543c4fb150d 0x180a54bc15502a6)))))))) (q (q (q (q (q (q (q (w 0x2a2254cc5150672 0xf42744a9b8592 0xeb41d984e4953b 0x2a7601d8a9c953f) (w 0x173a550c4c50999 0x1bc2146c28d0b1e 0x147627d851d0c9e 0x2a8e28084fd0bad)) (q (w 0x2a9617b85ad0bb5 0x2a72553c38d0999 0x142c2e54aa9898a 0x12bc1d585d69557) (w 0x13ec5494aad8922 0x2abe17b83129527 0x6e2558c02f0649 0x3c33e4ab3803e))) (q (q (w 0x176a55ac0090026 0x56c5584ab785e6 0x2ae607182ac9563 0x2aee1c183870c05) (w 0x2af627d84ff0999 0x26255fc5ad0bb1 0x146a560c07f07c6 0x83a561c6510dde)) (q (w 0x2aba107c06d0a52 0x8dc3264aaf8592 0x3c34c4ac5845e 0x2b1e40880130012) (w 0x2486257892106c9 0x2b26338886f0bb5 0x244e18b89130375 0xc4a491c9230961)))) (q (q (q (w 0x2a9445f4ac99592 0x2b2e1f9840a954b 0x1c22529ca53062d 0x6ea566c48108e2) (w 0x16bc3844acf90fe 0x2b4e180864c95a3 0x25215ec2bd0ff1 0x1fc1f184850282)) (q (w 0x2654425409586ee 0xb5428b85be890b 0x224420545bf82ce 0x26562d2896a9123) (w 0x243256ac6470dd5 0xc4a486c45d05ae 0x122c328496f92de 0x224c2074ad78922))) (q (q (w 0x298e1f98a6295b3 0x2af245bc8b70c79 0x22742564adb90aa 0x66456784e895bb) (w 0x6441544adf898a 0x2b8e22a84ac95c3 0x1f62572c45d0959 0xb0c4d04ae788aa)) (q (w 0x14343014ae98fd6 0x21542664aeb88aa 0x2bbe15581ba95db 0x12b4578c8950819) (w 0x2bd644d84ac95e7 0x2bde25688870bad 0x48a57cc5a50bad 0x1f404c4afb80de))))) (q (q (q (q (w 0xb941444afd848e 0x2c06443884a95ff 0x2c0e19885150999 0xd72582c39b0685) (w 0x12ba583c31f063a 0x23942054a9f953e 0x67c14b4b098dba 0x68414d4b0b85f2)) (q (w 0xeac1d384e4961b 0x26254fca9f161f 0xa92012c09b004a 0xf5c2574099834a) (w 0x270e09c89c29623 0x2c4e29d85a510ed 0x4bc0968229010d 0x165a043c377092e))) (q (q (w 0x14842e5435786ae 0x2c5e39485dc962b 0x295a58cc6fb0ab5 0xd2c4924a578696) (w 0x12b4442841a9637 0x2c7e1a58898963b 0x212c2d289370e45 0x2102590c45d05ba)) (q (w 0xf6c4d24b2390ae 0xd242724b258482 0x14ec2ee4b278a7a 0x156c4d184b09653) (w 0x23fe47f85c09657 0x2cb614589b30319 0x13aa597c3fb0825 0x28b44204b319176)))) (q (q (q (w 0x1aae19986aa945b 0x210429d8953162d 0x2cce18289fc962f 0x2cd64208881130d) (w 0x168259bc34b0c19 0x17c0744b3989da 0x2ce62f08b389677 0x15ba59ec8eb14cd)) (q (w 0xd2c20f4b3f878a 0x2d0e0c882a29683 0x2a3a4a8c9510959 0xec41db4b4583f2) (w 0x21bc42b8541068e 0xede44684e48763 0x21ec59c4b47883e 0x13145424b498a42))) (q (q (w 0x107c44684e8950b 0xa9c15280bf0322 0x2d3645c85549697 0x2d3e262833311b5) (w 0x284642b88eb1421 0x17625a8c68506c5 0x1b642074b53943a 0x2d5e1f88a2496ab)) (q (w 0x1032267c4c5099d 0x9fa21cc4370872 0xb443864b5984b2 0x2d6e2d2866c8e1b) (w 0x2a325aec20b05e1 0x9a45584b5f88aa 0x2d86209828f0512 0x2d8e24782fb10d1)))))) (q (q (q (q (q (w 0x1fbc2798a790f2d 0xc7418f835d07aa 0x2d9637389b50646 0x17625b3c8571285) (w 0x1c8c38883111302 0xb4433687030ce6 0x1694191832104b2 0x4e44e4498185f6)) (q (w 0x123c4e14b6988ae 0x2dae468827e9387 0x2db62f283eb0981 0x4c2034c61300d1) (w 0x5fc1474085810a 0x2dbe02683608c27 0x2dc626083c506b9 0x1fa25b9c0b704fd))) (q (q (w 0x81c0c54b7587ae 0xc8c18f8a7896ef 0x2dee26a841296f3 0x1742042c4990109) (w 0x1c3c35c4b7d88fe 0x2dfe32e827e8e1f 0x1b7a5c0c6a3081d 0x286c2664b838cba)) (q (w 0x51403280e8970b 0x196436d84d0970f 0x2e2e16182889713 0xd825c6c23d062d) (w 0x148426c4b8f936a 0x251c1a084da9723 0x2e4e4408b5e928f 0x9645cac2fb0531)))) (q (q (q (w 0x2e4e5c987f6972f 0x1bac5ccc6471211 0x22960cc88a49737 0x2e76190831f1285) (w 0x1cdc3f7824f0ae1 0xf141eb83d50a72 0xc7418f835d09ca 0x246c50045718646)) (q (w 0xc7c2f087f71286 0x2d9c34247378642 0xc8418f83d506ba 0xd542104b9f863a) (w 0x2e861e284aa86ab 0x103a5d1c2590cd9 0xb544bb4b6b96d6 0x9041ec855a92ef))) (q (q (w 0x1ba44bd8b06974b 0x14ec191831f09ca 0x2ea648f8674974f 0x156a5d5c4330fe5) (w 0xb442e04bad847e 0x156637d8558975f 0x2e9a5d8c2d104f9 0x2e9e5d587e307aa)) (q (w 0x16825d9c8890bb9 0x1fbc21587df0e6e 0x1f145d587e3174e 0x25ec2518b06976b) (w 0x1ad43748841130e 0x2d945bc87e70d52 0x1f8c1908bb509da 0x1f6c5d387ef1756))))) (q (q (q (q (w 0x1f1421587df0862 0x1e5c27985a0960f 0x10ac3ef8737160e 0x2eac3f18ba70fde) (w 0x15c43cb4b078f8a 0x1ad44da86e716f2 0x1cdc583859d1286 0xc8418f842b0fbe)) (q (w 0x1fbc5d587e30f8a 0x1bc04e4571974e 0xba445e459d87d2 0x1e5e0d884f68e6f) (w 0x1fca3e2c1390625 0x6440dd45718ae2 0x2d9613682a8960f 0x2dde26d8b7709ad))) (q (q (w 0x2de624383c50981 0x2e725d3c5e51179 0x15c42cc8b391726 0x2e4c5cf87ee9727) (w 0x10c43f187df0fb6 0x2e4e3f984330856 0x2e7626684451555 0x168c5d5c2770cd9)) (q (w 0x58c4a085cb0f5e 0x134422287f70a16 0x2a342078b5f099a 0xc7419084310fb6) (w 0x2d2a3d7c5710646 0x1694179866d04ae 0x1ebc2f087f71096 0x250c35889530e52)))) (q (q (q (w 0xc7c35186d5091e 0x15c42cc83230642 0xc7e190831f16ce 0x1fca191c5e10b41) (w 0x1f9c5cf87ef063e 0x10ac3f9431f9726 0x1f8a18fc31f0fbe 0x6f218fc31f0866)) (q (w 0xc7c3f947af847a 0x2a362d28702863f 0x2d2e153825704fd 0x25025afc14d01d1) (w 0x4c3484b9382fe 0x2e7e401800f0012 0x11dc5dac06f0239 0xbd4050892a976f))) (q (q (w 0x2ee614b8b0b0536 0x23f448384a5124d 0xa1a483c2fb0b4a 0xd825ddc17f04ce) (w 0x2ef6533834b0366 0x2efe1c6843706d5 0x218e22a85a510c5 0x80c5e0c02f0315)) (q (w 0x68a5e1c4d909ae 0x2f1627284e90432 0x2bde22a85a515ed 0x2f1e05880b9060d) (w 0x18025e4c4551341 0xadc0f54bcb87fa 0x1bce379827e979b 0x24062d282dd1201))))))) (q (q (q (q (q (q (w 0x18d40618a8102e9 0x2a06326864b0bfa 0x2f3e17d848f11f5 0x8fc274887f11dd) (w 0x55427687870696 0x10cc3bd487f82b2 0x2f4e19984d097a3 0x2ec60a981571761)) (q (w 0xfc4381858112b5 0x1ddc3b9848f08aa 0x55c2d2842b0862 0x2c8c363458182b2) (w 0xd924adc3f1091e 0x2e1c3b28a9712fa 0x4ec074872f009a 0x12ac2578409026a))) (q (q (w 0x1dcc1ea848f12b6 0x1e1c21584310eee 0x2f442c0878f0bc2 0x256e33883108e5f) (w 0x1cac3338953179d 0x55c0aa829b0c8e 0x34c3b6877717a2 0x196a54bc0bf01a2)) (q (w 0x2a5c3974af595ea 0x1abe1f886ae8e5f 0xd2c533888d083d 0x117416b896a952f) (w 0x1e0c1828934979f 0x14d20a8c26502a2 0x13a20a8c15101a2 0x14d60ac81550696)))) (q (q (q (w 0x1dca3c1c2f313f9 0x10ac3bb47738862 0x5442c0878e8eef 0x139a0a8c4330ef6) (w 0x54c5e945818a76 0xc14151493582b2 0x2d6e1f88b5a97a3 0x1e2a51dca3b0825)) (q (w 0x2e6c29a415182a2 0x1ae25cdc15702aa 0x2e6c3b64b999732 0x5463c5877702a2) (w 0x156a5eac6630bb1 0x16241454bd787aa 0x5640aa858097b3 0x169424785d68b03))) (q (q (w 0x2f7622a886c97b7 0x12c25efc51b0b75 0x1740744be187ae 0x23345d84be381aa) (w 0x7525d8c1510ed2 0x14d20bcc06302f2 0x24d25d8cbb10dc6 0x1dfc533893591da)) (q (w 0x9f20aac15509da 0x8342014be58cba 0x1340dc4be78742 0x19b4371858097d3) (w 0x5660ac81570b46 0x14d22c0c30904f9 0x1684278877f126a 0x29bc3b645358b32))))) (q (q (q (q (w 0x2a0a3bfc78b1736 0xb0c2e6850b10fe 0x18fc466885504fa 0x1e1c11f815911de) (w 0x14d43b2877f02aa 0x54c0ab8b9b0eda 0x1e2c0a8876907e2 0xa020aacbb10f1e)) (q (w 0x1da40a981570e5e 0x2c8c329415182a2 0x1dec24783f102a2 0x1e3c3c581550bc6) (w 0x191c35941519762 0x5443b941538dd6 0x5561218a1482a3 0x1e2a0abc5ab0cd9))) (q (q (w 0x15dc4a1415182a2 0x15720accaad074e 0xb0229ac38d070a 0x234420642c184d6) (w 0x5460a887768e5f 0x15ac2b983bd0a99 0x1d960178340877b 0x1da629383e50ae5)) (q (w 0x1e2a3b6c22d0ad5 0x17845a4415182a2 0x1dde0a78bb68ee7 0x2a623bdc4fb177d) (w 0x13ec494477f88be 0x1e2e09c890c8f0f 0xec204ac36d0129 0xe1455d43b1892a)))) (q (q (q (w 0x21fe2478b168f1f 0x102a1d8c3c90761 0x13c3f08bc711e6 0xd741b083cd078e) (w 0xdaa477c1510172 0x253a479c44708a6 0x11e439b490d898a 0xa342c68b7a8e6f)) (q (w 0xba423f85cf0ba6 0x163453b84129253 0xba4463828d0ba6 0x2eac207493588fe) (w 0x2a0e5f3812294ef 0x2a744954a998ba6 0x9f410a82af0142 0x252c14d81b70502))) (q (q (w 0x96432386410cba 0x9f210ac1510332 0x197410a81b703e2 0x7c60cc82590c82) (w 0xa0210ac8b7036d 0x96432e81f1002e 0x13420f8c2910ae2 0x13f40f886df06b2)) (q (w 0x66427481b907a6 0xabc51541f1898a 0x16e442585d703f6 0x254c42e866b0e52) (w 0x304051884d0d62 0x5441f882910ae2 0x7ec1578ad28147 0x1ca454385b91096)))))) (q (q (q (q (q (w 0x544358895310ba 0x30c2fe88410cd7 0x22de0a882910ae2 0x194421e810501d5) (w 0x764376851b0a82 0x175c0fd82af0602 0x18a454385b91096 0x2464335885d0e52)) (q (w 0x22dc42686b112a6 0xfc414885710146 0x54419783350666 0x1c4435185bd081a) (w 0x1a8a051c3f11646 0xfc4051840b1646 0x3ae0b882808147 0xa12082ca1f0815))) (q (q (w 0x1114161840d11a2 0xa6a0fdc5cb0b9a 0x50c091443d8332 0x11c4463462994da) (w 0x13cc191466b8b5e 0x231e3528a66916f 0x1b6c495cbbd09a1 0x1a8c35488eb136a)) (q (w 0x287e26283f1130e 0x1d92543c39b0ba5 0x1dcc26b84d90732 0x2f1c4794aad8a42) (w 0x2aee0a88987081e 0xa02569c4f314dd 0x262450c4b499712 0x28662bc857f0b7a)))) (q (q (q (w 0x13924a4c94909cd 0x2e262628b7b8696 0x174a55ac8271569 0x10725cdc52905ce) (w 0x4fc07f4bb18696 0xa6a07fc1310266 0x102a099c0c104c2 0x2174449845f1322)) (q (w 0x17c430d80ba9323 0x32c34e40bb82a2 0x23fc2674bb7819e 0x964168890691ff) (w 0x30406180ba977f 0x2fae23c85d097cf 0x2fb61f284770981 0x15542ad81f30f0d))) (q (q (w 0x22264448a1697df 0x47c11482091799 0x82609788b3023a 0xa6414b803b018d) (w 0x16ac24985d6818f 0x124c24a88be979b 0x5445154bf182a2 0x1c160a887049457)) (q (w 0x17c20cac1510329 0x54400045f182a2 0x17d60a885f48003 0xc1a3f0c1510fc1) (w 0x5442fb430782a2 0x17f60a885fc8bef 0x193a326c1510c99 0x544325464f82a2))))) (q (q (q (q (w 0x7660a881d88c97 0x22fa552c1511549 0x54413148bf82a2 0x2b160a88ac484c7) (w 0x2ee228ec1510a39 0x5443794bb982a2 0x2f1e0a88bc68de7 0x20520a8c1511501)) (q (w 0x74a540c431084a 0x1fea5f9c05d0352 0x17844024bf58856 0x10c44024bf79012) (w 0x2fee2f08ad297f3 0x2a742fe863b0345 0x2a045fa41a38142 0x20340b5879c8c77))) (q (q (w 0x2ff61eb874897eb 0x15b25ffcbc706d5 0x6940f5454d8a9a 0x160c2c785b10552) (w 0x5d42fe86368adb 0x300e24a85dc9803 0x2bca47ac3d511e9 0x1772602c489088e)) (q (w 0x3c34e4c07891e 0x302640e80130012 0xe9c605c30706d5 0x8419c80a1007a) (w 0x102c20c884d0956 0x224c48c889b081a 0xfc439187250e52 0xbd456243a7891e)))) (q (q (q (w 0xd72606c3130632 0x2b92607c3c7068e 0x2f544a54ae58272 0x2f560cf85470602) (w 0x22fa543c399150d 0x9c0e64c118a2a 0x15e44cb4c1383a6 0x82c0914c15941a)) (q (w 0x289c2664c17841a 0x186435f84649833 0x9fc00f8c009837 0x61c26f4c0184fa) (w 0x18862fa8620830f 0x307624684890d25 0xa8c15381a512b1 0xb3c5b949598b32))) (q (q (w 0x307e1978c0a96e7 0x13624a7c57d129d 0x140c1b984d70eca 0x123c0514c218a0e) (w 0x6644a540a38b4a 0x3040618c0a9847 0x309e2d28866984b 0x287a614c57d16f5)) (q (w 0xd2c1ae4a1f8666 0x243e48781bc9857 0x1d7641c8b7d0eb9 0x172a5bec16309b1) (w 0x135a616c5030a12 0x106a5e0c4d91782 0xfac2b44c2f8182 0x2f9a618c81d0bce))))))))) (q (q (q (q (q (q (q (q (w 0x107a619c40b0042 0x2cb261ac48f16c6 0x11843494b2d84ca 0x30de2fb80bb089e) (w 0x30e624784251021 0x79c41388a709b1 0x7a6283850303d2 0x229e433857516f5)) (q (w 0xbcc61dc0d10545 0xb3c168875c987b 0x1d7628185090586 0x47a0b9c01f02e5) (w 0x2a415441298252 0x20d2054c59904ca 0x14ec5eb4c3f8866 0x93c2f083ec9883))) (q (q (w 0x21fc30688311072 0x10ac40883f10696 0x140c1bc83730a0a 0x200c17d8373903a) (w 0xfb607182a286f3 0x310e16282cd0c9d 0xde43e98c3d06e5 0xdce61f88351006)) (q (w 0x215c43788531081 0xdca61fc67106f3 0xc421b9c8350862 0x30b441c48a19142) (w 0x15145e3877a988b 0x9fc2dd89050342 0x21744a585d91152 0x19cc42d886f119a)))) (q (q (q (w 0xbec12c83110ce2 0x652623c2d10b4a 0x2e82624c25b04ba 0x17846168569088a) (w 0x183442b88390d8e 0x123c1f8834b1082 0x10c421588031022 0x94c5d0c5030a0a)) (q (w 0x30c40f381e106e6 0x94c12885030a0a 0x9460f381e106e6 0xdce16482d5117d) (w 0x20d2618c3331219 0xd2c516425184a2 0xd4c0618a30945b 0x111422a8c449463))) (q (q (w 0x312e0658b86988b 0x23ac54aca95052d 0x2f943954c4d8c8e 0x250c40188530eba) (w 0x200a5f2c48f1396 0x21541888c310eba 0x2f9435c86b10cf6 0x95c13287bd02d6)) (q (w 0x8b415182a905e6 0x3441a588a50fa6 0x209c1a588a50fa6 0x22943e9859909da) (w 0x94c1a58433103a 0x1e9412881e703c2 0x2f9621588108ebb 0x261c401475d8eba))))) (q (q (q (q (w 0x219c61c84a50aee 0x19ec449886f062e 0x23d438086f70dea 0x8b4213881d17ae) (w 0x20c429d84f1104e 0x109e128875d09e6 0xbcc17d83ed0fa5 0x261a213c42707db)) (q (w 0x11ce239880307e2 0x20e42f18c2d088a 0x2f5c2ab881d0a1a 0x1b8c47588930dea) (w 0x209c262822d16f6 0x13cc418853b09e2 0x2042128c2510eba 0x94641a8251084e))) (q (q (w 0x6da213c8571761 0x2c4310475d832a 0x10c0e181ac985b 0x215c4758a2c9873) (w 0x7140df84d8945b 0x313e12885070a06 0x6ba628c53f117d 0x9440df81e71282)) (q (w 0x299c53e86ea98a7 0x10ac0748811026a 0x314c024828f0586 0x30e40c8822d03d2) (w 0x6fc0e2883503ce 0x216c484404984a2 0x7162158356837f 0x93c4bd899b1061)))) (q (q (q (w 0xd2c53387430dd2 0x2074413813b0666 0x200c0c88433189e 0x204441a82510862) (w 0x20d20f4c8350856 0x9e418c43578856 0x215420784d11337 0x1bac371867b1126)) (q (w 0x209c1998a67098a 0xd5c40883f1189e 0x8b4218880303d2 0x1ef412888350322) (w 0x26c44ab40498092 0x8b427688271862 0x1e9441a82510322 0x1240f381e104a6))) (q (q (w 0x179c5d0881c83d3 0x79c02481e104a6 0x16640f485a1106a 0x9440f380490356) (w 0x9940e241e1906a 0x6ac2cc85070a12 0x2c41a81e10f7a 0x9440f38049035a)) (q (w 0x20d2024c40506fa 0x12602488030862 0x21fa0d5c4311005 0x2074401881107e2) (w 0x20c421984310856 0x140c28280490ad6 0x29bc3e941c585f6 0x21644d441c5838a)))))) (q (q (q (q (q (w 0xf541a58841104e 0x20c440183f11842 0x10ac408848f0bc2 0x10c40e285e3103a) (w 0x15d44758b7a838b 0xf5425788890d8e 0x200a0f0c48f0a76 0x71441c8431166e)) (q (w 0x30020e2c42b1022 0x308c13f82990142 0x25dc4f681a104b2 0x191c2d282d10d66) (w 0x1c8c42e872b0cba 0x1aca0f3c2fb184e 0x10cc40e41e98322 0x7520e2c1c504a3))) (q (q (w 0x58c142425382c6 0x21042bd8b7a86af 0x2f6c39289190dca 0x123c255437d891e) (w 0x11cc40e450787aa 0x1ba4449889b0a0e 0x14ec2228b890dc6 0x140c28485cb17ca)) (q (w 0x13cc41884f1104e 0xc244334473838a 0x1bd439389ed0aae 0x1b8c47586e710ba) (w 0x14262d2853b0a1a 0x200c61383331709 0x20440c8842307da 0x14ec2848b8914b2)))) (q (q (q (w 0x20c423988390a1a 0x13c441384c509e6 0x22ec5bd43ed838a 0x13344d6835c88e7) (w 0x1e942cf83ec8bcf 0x15fc42043ed838a 0x215c4e581aa8f4b 0x31140d548398d8e)) (q (w 0xf1424788390956 0x12428185050ade 0x6ae41888110696 0x30c40c880a90f79) (w 0x1a1c32088550376 0x200c199835d0d1e 0x8f456f87d3085a 0x20741f5874300aa))) (q (q (w 0xfb4408834b0356 0xf140e284ed104e 0x140c41885050ade 0x7142cf842b0092) (w 0x2a656e83188093 0x6ae51680d11685 0x229437a82f30fa6 0x14ec1a58bd711ea)) (q (w 0x123c02483ed047e 0x1c52024c42b1022 0x7164ff886910d6 0x16e41f6c989130d) (w 0x141648e8a168a07 0x2dea38ac50914f5 0x1414392857b0dca 0x14161a5853b142e))))) (q (q (q (q (w 0x9f2024c04904a1 0x94612c8c23111e 0xc423a1c16b04f9 0x1f4e61387bd9156) (w 0x103a023c047064d 0x96c13e43278666 0x12442a285d69007 0xccc2268aca9023)) (q (w 0xfdc2498418903b 0x76437648278696 0x20e60ca84e89063 0xf7242cc5fd1589) (w 0x36c4ee469f8d3e 0x21a61fe80db84da 0x21ae0b6833b09a1 0x12aa444c2f7157d))) (q (q (w 0x65c2fb488f87aa 0x8fc2ae49778c96 0x26c611f83109313 0x16ea565c3f90bed) (w 0xc4256ec5a90596 0x12ba56fc2d50476 0x114c2584b858796 0xbf417b864c9743)) (q (w 0x2f9629d84ea97b7 0x14ec51cca3910cd 0x26461f889909843 0x30e614281650e09) (w 0x2a3a024c0491069 0x15d4273483594e6 0x313e29d8a17188b 0x17da629c06301d1)))) (q (q (q (w 0x6845184c558186 0x31c00086229463 0x6440b181ca8003 0x315e13689dc8c47) (w 0x25725c6c13b1719 0x17da62ccb730afe 0x59c3264c5b8172 0xecc1d4855a82cf)) (q (w 0x41e083831098bb 0x23da526c2d71499 0x2a9c20548f78bca 0x1b042334aa78672) (w 0xda423346498c92 0x1b061f8832686d3 0xc9a62fc5170b75 0xfc0dc4c619126))) (q (q (w 0x1cde2f2873698c7 0x2f7e37685a917bd 0x20ba632c53b17dd 0xcbc1b54c678aaa) (w 0x13ec28089d298d3 0xb340b7828498d7 0x317e16a8c5e98db 0x31be19a83471815)) (q (w 0x2ca2638c5a3142d 0x2952639cc4f14b6 0x2adc1534a558092 0x302a55bc5830b46) (w 0x31d605a844f08c2 0x6f2559c0171565 0xa1263bc017003e 0x30b263cc165059a))))))) (q (q (q (q (q (q (w 0xdaa616c31f0172 0x17742ed83af0b56 0x188618f8620875f 0x1ec0254c7b807a) (w 0x1afc1a386188097 0x147a1c4c38908ce 0x11343494467871a 0xb143ae4c7d88be)) (q (w 0xb2c4014c7f859a 0xd9e1b383689007 0x102a1b4c0a10c41 0xacc3814c6998d2) (w 0xa5418842b3852e 0xb0c1ab893e852b 0xd5e2908ba70bca 0x31ba5d3c03506c5))) (q (q (w 0x318a637c32f069a 0xd40dc4c638072 0x318e631841d0076 0x317421b85350c91) (w 0x9d613a8702886f 0xb660b282d90509 0x66461185d509d5 0x1c0e197840a8a6b)) (q (w 0x31761a6804f06c1 0x1a72640c19909d5 0x162c26b4c8381aa 0x31d60578c74990b) (w 0xd72505c0c11415 0x1240f543a98752 0x1b5e02486d683d7 0xe5a2b1c0490ac5)))) (q (q (q (w 0x1244a643978092 0xb9602482e4929b 0x25b2496c0491259 0x124465496d8092) (w 0x24c602489309197 0x3a004c0490011 0x124009400f8092 0x2bfe0248afe8027)) (q (w 0x2562104c0490411 0x1242b649598092 0xace12f82b28093 0x6e22b6c0cd1905) (w 0xbe43264c839686 0x32264498986990f 0x27a2645c3331579 0x59a383c2650e0e))) (q (q (w 0xeb41d441678bfa 0xeb64408bb08753 0x22060af815b0515 0x13bc0bd852509bd) (w 0x323e37d8556991b 0xc25e2ca9d1789 0x15e413e4c9180d6 0x30040f783109927)) (q (w 0xb3432641ef84fa 0xd3420e4c01858a 0x13142684c958186 0x1b40378402992f) (w 0x1a6a201c1230ba2 0x1a6a64cc011000e 0x3cc07881eb00e2 0x1c664c8123023e))))) (q (q (q (q (w 0x326609f81470ead 0x1cb609f81450e59 0x4944a682430125 0x496035811d0246) (w 0x230a64dc07d0125 0x92c0f548c381aa 0x25340384c9d848a 0x3cc0f540718ede)) (q (w 0x2534091811f00da 0x32860bf8992993f 0x328e182830303d5 0xa3c2c7817f0805) (w 0x1da652c2e90512 0x23dc20185d10742 0x48c147858f02ee 0xba442482890c26))) (q (q (w 0x100e60b85d08743 0x24009800f0029 0x23de09d8982802b 0x1af24c1c0f10411) (w 0x19403187410e42 0x5bc13e46bd80ba 0x14b403c4ca7859a 0x302a018c0310a56)) (q (w 0x163c45a40798676 0xa24652817700ee 0x22d6424828f0246 0x24c4470cca311c1) (w 0x31d41838c68994b 0x17406780e898d3 0x260e06589829953 0x31a605a80af18d1)))) (q (q (q (w 0x329260fc335183d 0x1d2c46489b30ada 0x307a2b6c2650efa 0x150c2ec431d863a) (w 0x32ae0088982994b 0x2a9a61dcca31875 0x2a9e42a8893098a 0x3a2656c5750bb5)) (q (w 0x32c605b8caf9932 0x32ce2f283df0981 0x14de651853703d5 0x2a2c1884cb5991a) (w 0x32de2a185569517 0xc14651894d0805 0xab62c58593055a 0x2c405c85f718f9))) (q (q (w 0x1062201c40f0816 0x321265cc34b145e 0x321658a84ef0a42 0xa0413f81f502e9) (w 0x32ee24a8c1e83eb 0x10cc3e082e51191 0x23260a680d114ba 0x2e4c48283ed1055)) (q (w 0x1d843e0846305ae 0x25043b54cbd8866 0x232465e476b82b6 0x34436b48c98ed6) (w 0x20843db8599197f 0x262464c76b1192 0xa244d982e51946 0x211a04cc2650b32)))))) (q (q (q (q (q (w 0xa3c0bb88b11946 0x2643858a5d05ca 0x22345334cc18e96 0xfc44644cc39762) (w 0x208a464c48f090e 0x24c22b6c7b70ada 0xa2441f870b14be 0x328c0be89fd04ca)) (q (w 0x297e13289b30516 0x297c662c4330f81 0x123c464856d0ed6 0x22345d8456d890e) (w 0x297e1a5887d1193 0x3302663c9a30ab5 0xb940944cc18286 0xb92094ca51108e))) (q (q (w 0x4a445889b311c2 0x126424b870908ee 0x50c3a58cc10e16 0x101421a82650ed6) (w 0x2aac41f4129882a 0x12fc25e84cd156e 0x3a442a8729197a 0x106402686b112a6)) (q (w 0x9941a583331972 0x20ac1f880d1098a 0x101409484351726 0x262094c56d082a) (w 0x11543ab40998ed6 0x208a25ec90508c6 0xa9225fc7631386 0x12fc49881a5060a)))) (q (q (q (w 0x1b1c04c8433097a 0x2134358885710ba 0xa2436b82c3017e 0x1dac13281290b32) (w 0x4a666280998ada 0x1ccc026813b1635 0xf5409f8b8701d2 0x1f0c5fd87bf01a2)) (q (w 0x15b409487b7166e 0x2722094c0990f82 0x1edc22b81390696 0x264094874d198a) (w 0x115c578409987e2 0x13aa094c3f11386 0x12f629d8c27143a 0x344154815d0dad))) (q (q (w 0x15b62cc84bf84ca 0x1cce14489310df9 0x1eda3a6c13f17c5 0x1a9453d476b8866) (w 0x1cc443a89ec8d4b 0x90c12287471076 0x72c0c88cc28e63 0x18c16182e50e62)) (q (w 0x33c3fa817d1092 0x1cc605f878d0196 0x118c470c3ed1209 0x33c3fa4a1d85ae) (w 0x1cc43b04aab8196 0x1cc62d283f1143a 0x13141a58a2709a1 0x1fd4134828b02c6))))) (q (q (q (q (w 0x32a4074804d00c6 0x2bc62358708944f 0x10d40a18333144d 0x1cc63988415080a) (w 0x1cc4513ca1d0ec1 0x4ec5f0473187e2 0x2f8612281d49727 0x32f609a83a1107d)) (q (w 0x1f43848931119d 0xfac4f78499092e 0x233e3c68b6d0bca 0xccc5b6c3ad081d) (w 0x1d840848cc187e2 0x32f62228821197a 0x1922664c4990e11 0x50c1d04ccb8672))) (q (q (w 0x33362228821107e 0xfc435786231985 0x58c3574623848a 0x1743fa82690516) (w 0x1e34498862300c6 0x32ce24c8cb28c47 0x174c2d785270e12 0x51c2f286230b9e)) (q (w 0x3254634840e8c47 0x19cc42b83b11126 0x1aba667c3f10ce2 0x19426384f504a6) (w 0x20ec11682410e8e 0xbec667831484a7 0x1d84161825309eb 0x2e92129c3331076)))) (q (q (q (w 0x1bec04688bf043a 0x1a8c35486170762 0xb1c088840f0d5a 0x90427a810f05a6) (w 0x113c23083f107b2 0xa3c0be8aaa811b 0x94c0468747170e 0x20ec3b0844f0666)) (q (w 0x333441084450c46 0x21a087c83f197a 0x7243b4408781f6 0x9a4043828b0e12) (w 0x3a4031805d0fea 0x51c3c68931048a 0x1c22043c83f0bca 0x173c2e985af0a4e))) (q (q (w 0x20fc2f28cb3010e 0x23441d4087828e 0x2e1c3a38137010e 0x51c1d087610666) (w 0x15c4222810f017e 0x3ee410883f0fae 0x43e1f883ad130d 0x51c41f88cf010d)) (q (w 0x9142a5856e810f 0xf7c51189310b92 0x21c23484750e12 0x21e41f878d0bca) (w 0x3a43a3804d1489 0x2fc043883b170e 0x1aa44da86db021e 0xfc40a38333130e)))))))) (q (q (q (q (q (q (q (w 0x2c72043c0fb1042 0x128421a40fb891e 0x87620284150223 0x94e2478b631099) (w 0x1d1a043c21d010d 0x1cc404343a18482 0xbec52440878132 0xb9412281cd0322)) (q (w 0x5fc277828f0f1a 0x254c3948c26875b 0x13d61f882fb1762 0x1d1c35e82430395) (w 0x20ea30bc82b02fe 0x118c3b083ad09ea 0xeb641587d707e2 0x241427ac4270e21))) (q (q (w 0x31a2311c2c307e2 0x188c30946bd8926 0x1fd21d6c3ad1056 0x188e65480e900c6) (w 0x2fc398c1470e42 0xeb64158821075a 0x1da620a84050869 0x21c04c821d0759)) (q (w 0xec41a38b50875b 0x2916174828e919f 0x2d5a5a8c5e51629 0x1e3449886170322) (w 0xcb401884dc8c2f 0x185c0448137011a 0x51c3118aab00c6 0xa3c3908a450ec2)))) (q (q (q (w 0x163c5a8883b148e 0x20ac222817f0516 0x13bc26c4031907e 0x1af420640898a42) (w 0xec4449884d192a 0xc54338867310ae 0xfc430b81370482 0xb0c17d8a450ec2)) (q (w 0x291c044883b051e 0x20fc018882b02fe 0x7aa018c7d70ae2 0x4e407d408d8a5a) (w 0xfc4522876108ae 0x20ac018882102fe 0x8840984031907e 0x137444989c681f7))) (q (q (w 0x2c94258850b0d92 0x2243a3883b07b6 0x4e422b8a47170e 0x185e0bf8a450ec2) (w 0x185a4dec9bd03d5 0x2fc398882107e2 0xe661cc83408c2f 0xeb441f86170061)) (q (w 0xc604c80871056 0x24c45dd8a431379 0x21e0e881d5043e 0x1a6a1d6c0c1183d) (w 0xfb42de46178196 0x32546018c7487db 0x254c3938987081e 0x1b8c37486e71126))))) (q (q (q (q (w 0xbec1a5853b14f6 0x1cc621980308dd3 0x169c2d485171821 0xb941f68a070422) (w 0x28722d4c28f0586 0x267c4fa49bd87e2 0x16a40b18c96933f 0x1a1c607876f0ae2)) (q (w 0x261c35486db15d2 0x16a604c845507e2 0x1f342d489bd0e9d 0x131c04c87d9131e) (w 0x13cc5f045a98e62 0x207c27a89ec937b 0x18c07480bf137a 0x115409f8ca90d3a))) (q (q (w 0xb9416183f107da 0xa2c1348881051e 0x121c65c44f58b4a 0x1341f684451306) (w 0x32c46080e90586 0xfc409f8ca90d3a 0x28a065c33302fa 0x169406580a388aa)) (q (w 0x22042d4873109ea 0x28743ab40cb8062 0x267a27ac3f10146 0x1aa447286db0e36) (w 0x13d24cfc9870a1a 0x32e2d487310196 0x13d6031805d0d29 0x13d44de887f1079)))) (q (q (q (w 0xa2c172826905f6 0x26f64118791051e 0x2d3c65c801717cd 0x26f40b183f10d5e) (w 0x29ac2b883f1091e 0x26f60808823098e 0x261c44986c91385 0x208c4de876308ae)) (q (w 0xfc439885a90196 0x2812065c0310132 0x136422a832d0a16 0x291c16187cd09b6) (w 0x13c40bf86130866 0x16822d4c3f10f9e 0x1a742c480630ac6 0x1c846548a470516))) (q (q (w 0x206409f84f102fe 0x2642d484330146 0x2d722d4c0cb0062 0x291c14584d904ce) (w 0x184e0bf84f10c26 0x21bc61347318f9e 0x28c40c49bd8e22 0x16a439886130866)) (q (w 0x16a604c80310196 0x184c398c2e5051d 0x13d40ea81d1043e 0x20b4278817f0e42) (w 0xc406585a90f22 0x13d609c81e08197 0x16a63a787cd0faa 0x1d5c40f83330dd1)))))) (q (q (q (q (q (w 0x29ec5a2461387e2 0x298c26884cd181e 0x215455389b50dce 0x210435886b51126) (w 0xfc419984c50696 0x15c42d48613091e 0x29142da84f30b53 0xc8c2d446138866)) (q (w 0xa2c2c484330c26 0x103a2d4ca450b6a 0xeb2309c34b0d4a 0x210c5d8835d0912) (w 0xfc464a834b1082 0x1b1c3658857123e 0x115c09c83d50962 0x22dc40c83ad9052))) (q (q (w 0x1d6414585890866 0x19ec38046a5948a 0x16a435287ce8dd3 0x26b44d445a98ae2) (w 0xf54262834b09a2 0x10cc4c787cd0faa 0x23644aa46a5916e 0x5c61b48d99446)) (q (w 0x25941b089870752 0x1b7442b897b11ca 0x134406080c30daa 0x13141a58b4f0d5e) (w 0x15c44aac33307e2 0x13424d6c1630132 0x26b435249c39612 0xc406585a902c6)))) (q (q (q (w 0x225428346a58132 0x299a4d6c987112b 0x2d436a88eb0346 0x13145a786af09a2) (w 0xccc2b883f10e9e 0x2642b881b112aa 0x24c410882e902c6 0x1a940ad80cb1162)) (q (w 0x26401880cb0b52 0x78409a8ca88347 0xba414482690cfa 0x20a4219881902fa) (w 0x22144a141e1916e 0x22dc1d646a58a0e 0xeb40f08758875b 0x20620f0c4331032))) (q (q (w 0xba43ac843316d2 0x7841a583f11162 0x15c42d481a30f9e 0x68e06580310132) (w 0xa3c52385c509b1 0x5fc474808683c3 0x1741958946810f 0x5fc390808700c6)) (q (w 0xc420281a309e2 0x6440e840318196 0x68e4468b888197 0xeb65d8891b10cd) (w 0xa7a2d4c2e911b1 0x7aa2e2c3530342 0xa24147826702ee 0x67c273488585ca))))) (q (q (q (q (w 0x28bc5d844e78a7e 0x58c065488d8696 0x32e1f886af1986 0x23a623584770025) (w 0x1eb421980a30f6d 0xc43e087c30132 0x1b6636c840a928f 0x1efa4e3c6e9062d)) (q (w 0x1342a881d109e6 0xd7426681630322 0x1abc52f8cc3111a 0xfc43dc898d098a) (w 0x33122a8c34b0f82 0x26d42a8488d8062 0x213435886b510aa 0xc444687b7091e))) (q (q (w 0x261c60788f28aa3 0x1ad41838893136a 0x210465c80190d62 0x30c4aac3f112aa) (w 0x15c424785510182 0x22343db80990f5a 0x266018898d0f72 0x22426b81810731)) (q (w 0x21e43b98b390b0a 0x13c426385b50f7e 0x15461a589ca8733 0x285c2ba873916f5) (w 0x1ad44a986e70e52 0xe642a7848f0aa2 0x251c04c84050f82 0xc6018888d0f6e)))) (q (q (q (w 0x267a04ccb9d0815 0xd3451743998666 0xd044964551992a 0x1b9c3948a0e8e73) (w 0x151420c86b512a6 0x207a3d6c351092a 0x1f3243ccad30866 0x251e43c888d8866)) (q (w 0x13c40bf8bd90b41 0x18c02e832a933f 0x1c8427780870112 0x11dc578408782fe) (w 0x29ac5b780ca8113 0x1ad44da834b105a 0x1b62065c3f11762 0x30a414c46d98666))) (q (q (w 0x1ae435a86470dce 0x224c53b4a059762 0xfc45d886af0d62 0x1342357c4c50666) (w 0x2154336840f04ee 0x2f1c5a742779126 0x6440e8836b02c6 0x299c54e804d161e)) (q (w 0x1a1c371836106ba 0x1314357834b04ee 0x281e199803107e2 0x2f1c507c17111a9) (w 0x117c63e836b0bee 0x246c4b24a17889a 0x246e24a834713fe 0x285e06080c3142e))))))) (q (q (q (q (q (q (w 0x281e22f844d140d 0x285e19983f1142d 0x1bcc50ec2fd1515 0x19741428c6d02e2) (w 0x1fc433987230d5a 0x8d465b4a23881e 0x290e1a58a7a945f 0x103c46d82750d45)) (q (w 0x12541a88b4684eb 0x154e2a989d294bf 0x3443c689830c45 0x53425d84b714ef) (w 0xc42d28a0d0ec2 0x2d943fa4a7b907e 0x3a45f18063038e 0x199c4a98bb09517))) (q (q (w 0x9641f88ae98532 0x12dc4c14af185f6 0x50c3c686230976 0x1d8457880bf096f) (w 0x12ee0188259132e 0x188e33d865d03dd 0x100c482844d183d 0x246c31186ad0e3a)) (q (w 0xbec57880c30182 0x100e12c82d107e2 0x20fc53d84bb0fad 0x29ee65189588977) (w 0xeb225dc4330975 0xa8c5bd82f30aea 0x2d5c35a81910dce 0xeb629d83f11762)))) (q (q (q (w 0x299a30bc0cf0c2d 0x12ec2f54b098322 0x241448a884c8bd7 0x28c47087ce922b) (w 0x238622a82d107e2 0x245622a848f1229 0x245440c85a50d5d 0xc7c5034b0f85a2)) (q (w 0xfc440c85a507da 0x17e2503c03105a2 0x241401e8717185a 0x115416883f10c1a) (w 0xa445878a070bf3 0x16ea503c4f30062 0x2174336827d0992 0x285c1f644c9919a))) (q (q (w 0x13243308299142f 0x206412c85a505f6 0xc7c16883f10f9a 0x238647080308993) (w 0xc42f68a070992 0x248a503c5eb0976 0x2d4c52c4b0f809a 0x2c961998b5494b3)) (q (w 0x17e616885f91229 0x1ac401a8c2d0fe1 0xccc42080cb1972 0x32e247882d07e2) (w 0x28ac0d1c1a31081 0x111c06582cd058a 0x20b43fb83f108a6 0x4a2065c48f0522))))) (q (q (q (q (w 0xfc459a4915816e 0x13cc24780cb166b 0x12ec41180310bda 0x32e2f58a07105a) (w 0x103c20e8a9d1859 0x1a14449885711d6 0xf541a589a90d0e 0x26a626283f10666)) (q (w 0x1341a3813b1249 0x3a44798bfd0e92 0x1fdc0188bc7170e 0xc1c1d789ca968f) (w 0x1a8c0b8872910ae 0x2d1c20788d511ca 0x123c3fb83f108a6 0x30c06080bf05f6))) (q (q (w 0x24543b1813f04a6 0x2a920b8c3330062 0x303c2558219079a 0x242465385dd118a) (w 0x197443789b50d92 0x1a8c35488930c8e 0xccc0b889870d5a 0xc412c87f707e2)) (q (w 0x208c0b8c2fb091e 0x32c3ec882d0976 0xdc4e240cb940e 0x2dca10cc34d0aa2) (w 0x222c4204a0791a2 0x1a72445c3f10666 0x4fc3a6898318a6 0x32c23a6c77d090e)))) (q (q (q (w 0x10243a68cb9009a 0x32d25a3c3f1088a 0x102c243832d14ba 0x4fc42b88a30832) (w 0xfc448287110e2e 0x32344ac4b558efa 0x103c2ed832d05e6 0x1ac44a988930e52)) (q (w 0x11145a3874d0832 0x28341a5875716aa 0x16943be82d107e2 0x32c01880d10bda) (w 0x314a3a6c4bb0bd6 0xa442fc4b47827e 0x100a3a6c0310e9a 0x1f3401884c70362))) (q (q (w 0x1d342b880cb0976 0x2d7610f81ae96ab 0x1caa5b7c1d503a2 0xbec500803b0c46) (w 0x2c412c8bbf04a6 0x2e7622a82d10cae 0x2eee2b881b10bf2 0xf5c09d8b0f01d1)) (q (w 0x2c3e3af8745027e 0x2d5401884c71775 0x32e23a6c0cb0e9a 0xcb40ea8b55809a) (w 0x2eee1258c8d02f6 0x29ea5f0c2cd1455 0x13c42f6848f1776 0xfc406887911046)))))) (q (q (q (q (q (w 0x17ac3a684bb0196 0x307c479840a8bd7 0xb1458588c50c9e 0x191c4498729059a) (w 0x1ae435889530c46 0x272c3d680c10186 0x6c41f882fb186a 0x188e1a5803104b2)) (q (w 0x17ac3ec87f7098e 0x32c3a684bb1046 0x12ee2a088be8197 0x21022f5c8310a35) (w 0xeda3a6c3d513f2 0x14141a588410aea 0x20c629d848f076f 0x254c373872918e5))) (q (q (w 0x2d7c41049f98d6a 0x8ac646896c97c7 0x260c45983410972 0x8ae078814d17da) (w 0x12cc25a8c170ae5 0x2a2c0e18ca30456 0x2ac2c388f1054e 0x1943fa826d01e2)) (q (w 0x1e342028be300ba 0x70e410814d18a6 0x1d1c115c24114ad 0x20ec074804d00ca) (w 0x28343b0814d0386 0x20fc2d2882101a2 0x100a0e1c0310196 0x169416883f1142e)))) (q (q (q (w 0x6c40e187d715e2 0x70e018883f0fe6 0x12d612c8a0713c9 0x130407a83df0e11) (w 0x5345f6878d0412 0xc405185f892db 0x24144388a00940f 0x20fc50381c290e3)) (q (w 0x281e0658ad30387 0x29ba50bc4330385 0x3d408e4a8b89e2 0x14262848a4295a7) (w 0xe625f1c5f9103e 0x2f8c018439988aa 0x20625f1ca070522 0xa440188be30bf2))) (q (q (w 0x285c06581c31516 0x131c264803097c7 0x132426388e08993 0x6c420187cc8993) (w 0x15c45ce44038ae2 0x100c2fc80310362 0x2f8c50b80310992 0x281c4d4883c8807)) (q (w 0xc41488a8b105a 0x32c0e18a171046 0x5c43ec40cb8806 0x100c50b88230196) (w 0x208c06587d90c46 0x32e20187f7142e 0x5c60ad815d0399 0x70e05b84b70ec1))))) (q (q (q (q (w 0x184a201c8eb1485 0xccc1f880d10386 0xc441085e51076 0xe8225bc21d0196) (w 0x261c3b08437024a 0x233444986fb16e6 0x1d4414c86610cca 0xfc405f8aab01ca)) (q (w 0x1e343f980cb0b6a 0xc40a382fb04b2 0x70c3b084791042 0xc42f2883b016e) (w 0x20ec30988210196 0x32c1f888210bca 0x12dc3eb81110666 0x219a088c415080a))) (q (q (w 0x13ac2ba8191187a 0xd2c475886f16f6 0x9240e543a18a76 0x12de0328c3b02f6) (w 0x1bd45d28b870e8d 0x179441d853b0742 0x27e420c44c981a2 0x184e41d85f98696)) (q (w 0x101420a84c90869 0xfc405f8ae88993 0x641b048e184b2 0x191c4da88650033) (w 0x1ab435482cd058a 0x96446a840f16d6 0x124c2d5850490cb 0x30c0608865183e)))) (q (q (q (w 0xd2c29d87ad140a 0x70c46ac2fb07e2 0x32c2f2883b0fe6 0xc417d88e10062) (w 0x20843f986228387 0x32c26487d70386 0xdc1b141118222 0x4ec1208316806f)) (q (w 0x132630583108387 0x182e5e383cf06d5 0xe141ae86890aa9 0x307c1b5840b071a) (w 0x14ec50280c3178e 0xc41f880b10696 0x224c249849505f6 0x103419786488d13))) (q (q (w 0x224c34489a9881e 0x125406585b507e2 0x182c43249f98926 0x325420b8c1f06ba) (w 0x1a1c35882991416 0x125424989f90cc2 0xbec018825907e2 0xfc417d8b168c17)) (q (w 0x27144da803693f3 0xde64a834d0d6a 0x2dcc2078ccb0819 0x1e2502c8cd1126) (w 0xe2420e40798672 0x254c5b9840f081a 0x198433388cd1126 0xce612c83f10532)))))))))) (q (q (q (q (w 0x283a0abc1570e45 0x138c5b3433b8676 0xe9c20585dd0d46 0x1eb4479438987e2) (w 0xbec1f886b30712 0xc412980c3178e 0x272c22983ae8713 0x224c4a9872b0816)) (q (w 0xfc433086670c8e 0x231438f8a62874f 0x2f1c17d83a70712 0xe2601882530186) (w 0x17721d3c70f1099 0x215c43789cb09c6 0x1ab435186470d66 0xebe17d83f1081e))) (q (q (w 0xc2c3278c051709 0x288a271c3f1059a 0x1e42be857904ea 0x143c517427584ba) (w 0xc1c2fb836b0c96 0xb34162865d01d6 0x1e42078b6b0d5a 0x9fc16280ee80f3)) (q (w 0x3be11a855c81d7 0xfc44268c610d61 0x281437b80788e1f 0x3bc326407984ea) (w 0x11e42438a7681df 0x2a9c3304275829a 0x124c17d836b0532 0x96401b8bc7092a)))) (q (q (q (w 0x13041e282750fae 0x2dc3b08479029a 0x1fcc065803107e2 0xde41084870222) (w 0x1c7e46d857d0505 0x20ea01bc0371981 0x1a144b688eb1486 0xccc26083c506ba)) (q (w 0x2dc3b08479029a 0x272e20b80bf090e 0x4dc3a382491875 0x58c0e5822d062a) (w 0x11e43b082cf0e3e 0xf1402682f30982 0x2c241ae83610546 0x19ec32e88eb136a))) (q (q (w 0x103c35686a30d52 0x121c3c683f10666 0x20844e58417017e 0x1d8423c8b708e3f) (w 0x2dac35482cf136a 0xccc503c821081e 0x51c38f87d704b2 0x208401b84171396)) (q (w 0x444065803107e2 0xd4c4e24037890e 0x123c01b43538342 0x1c7e0688cb0806f) (w 0xccc4e5c3f116aa 0x1ae43238b970fae 0x1c3c01b8031109a 0x70f806e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287759922768338584462920419164164),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(12,1477219165248200709),(18,7674638256168252850309),(24,761166616981053492),(27,74959636293041014874759253),(35,13826056335),(36,76473819180403598646591638),(37,7305658333200229924999),(52,14315015698960621871108),(56,626464157513879780840472363062),(60,92798138988254999523696018582166367882436578895872006),(66,8301967182757513920662),(67,1139543212245295273),(68,1117016417478754461),(70,9335119980315284979874),(74,623994625845600194305648066696),(76,59157542465595771808195836590479261764),(81,563003285574426679),(82,1270064574820999191),(83,124824616366432827151122451),(84,3579091739246187642912),(93,19949194611137382822494212),(99,93702007797182400056147986),(101,1135000021944164437),(109,115461003124883),(110,136353871487108),(117,762656296790729732232317198356),(118,1139540462862303411),(119,1000366777087442415700165476396),(125,8191151602079091572878),(127,67103426624814250410000526),(130,3394583760616229994504),(131,11806195456741503901717),(135,454914145738465302),(136,9482743439510144213077),(144,8117414171977224265868),(146,42041297915283468525894343825541890181),(148,436896998315237396),(153,1396163716931960851),(168,28317776298909169624835092882556359134184931999748),(169,197366028607526),(170,7674633757517434462344),(171,1724932539460239410),(172,945892588104166460805685567520),(179,17614319630945720442027993338986151940),(184,127555161366691),(185,10773132750418941878293),(186,10773348923201055662084),(188,1044931882184417413),(193,99517413433477),(195,8707908163811694452869),(197,810742502202318980),(198,1026915284316102788),(199,1026919682631049348),(202,262463237744544753136515039236),(209,495451490656903250),(213,1860091111990345815),(214,95668787273862),(215,100067236438150),(223,227052842532902),(225,1441214009675595793),(226,4612109404625277739030),(236,1751958533056086060),(240,9482765992151152500900),(242,1135011021691650204),(243,563012080257916981),(244,170435509936181),(245,102266259734690),(247,435612606965043339685143058709363996901382),(248,108209781782894749682049060),(250,762659319474213650280250245124),(253,5192923331761277002917761473871892),(260,67103500285675462500499606),(263,626470504595802700874704461969),(266,18740379571081232657989668),(267,210013029539887),(268,26297162148921287502905351),(270,136345952116821),(277,62128245579784),(296,2287666511357753499684),(297,436896998315450390),(305,262462330902642123870004674578),(312,837769598330101906),(314,76473708689096388052754527),(315,1032478868728189097843257540661),(317,11363464595622852853780),(326,9445872497403912167588),(330,11806186453391546572823),(334,2287643989510319243286),(335,26297162157932335384018966),(337,104465886920854),(341,2892073),(342,42041825401551738299404656301013442710),(344,1139542110049312935),(345,124833028297934009629335590),(346,126035017979635242799349786),(350,16845856949),(351,8191174119527472611470),(352,9224227824150620070045),(364,11363433064927097757716),(370,851279847053607069),(375,1135011022027194523),(387,1842008532686258180),(397,80273342496835),(398,32039855016569794759639046),(399,67),(401,1139547611433148648),(402,887298196832829572),(403,1531279404348096532),(404,950348591616016516),(405,124804368744580),(412,1382790497985034694394301073494039308166938644),(413,30528513261087326856183813),(414,11953940565911115702276),(416,116561924366468),(417,125358017388676),(425,3210102794234831749127),(426,74357129229057803783684231),(427,6247608628430823146992894694826004),(435,12839492374438441771036),(436,243207025671061508),(437,15053020595190753755202),(439,923326993851793540),(441,309517049676330112222436499502),(442,932334193106534532),(444,227055460081726),(445,986377388634980484),(446,68726859505751),(447,80273342496875),(452,230048494358262110185964163915394054545429),(456,126034501605920164077404172),(459,633901471333153050184327233708),(460,4612194980717128228946),(463,1080994217999442092),(464,227061432983639),(467,28412966877252667945926678),(468,180326282944580),(470,6752183933050047602710),(471,240188780588241029296910934036),(472,227056735150159),(474,1153060609606778941),(475,508967237341339730),(478,9445818463007429492910),(485,123314603042287727034376258),(489,1612349146516611113),(502,37783433323425292444385340),(511,139102919516317),(513,227056735264855),(531,227054990278678),(539,61147003104703471915626179280941482012),(540,1531276106215890964),(542,1396146124410396694),(544,1008928926440472731),(545,118209647976595),(563,13429788191944442880044),(569,202867278102615),(578,4612122919274463871008),(589,136354408882380),(602,4612068869479382556701),(603,8449433037410657386641),(605,2292187139941215088357867306467372),(606,563012080526409766),(607,16510279861),(612,4169450593402741030960),(615,195720318328868),(625,263407994123709837732882790018842788530753029989056532),(627,1612350795582726191),(634,62128917241885),(641,37783433354955438108090450),(642,67077793366103),(643,1585329197751697495),(644,68727060865111),(652,13429788193594314358828),(653,13429734148748914294828),(654,307042983687456031321362907180),(655,13429788191944442740780),(665,1135039063399170220),(666,108210298264715462256795689),(667,549700692219197857197966205078),(678,72846488539933675269521582),(680,3210102801381992759303),(681,114852565098909483380678705),(684,15680241429891399680048),(689,636377351706831180215142916232),(694,16711606453),(696,1491011),(704,11363478105322022117412),(718,72845344589573134576918664),(724,633901771350633801399048749124),(729,138555311210682),(735,37783433323425291303231529),(738,3210102798083457990663),(755,3984951637365066612804),(757,277331515939669825596911108140),(760,1751936540138848260),(761,228702445502496),(762,1769950938648330244),(763,1787965337157812228),(764,6752183933050517381202),(765,124826092160020613624643610),(766,1823994134176776196),(767,3318039),(768,945855437886111891),(769,15385071001765033975876),(770,15385147558008749203476),(771,3579082725450534387744),(772,11400650838089163833364),(773,230049657534177898250605085876996494778396),(774,563003285574426694),(777,74962256077503590906388562),(778,3514641),(779,100065692647478),(780,14352044320389790793794),(782,3350805),(783,3186967),(784,243207025469734916),(785,418455773502464032329259565111),(786,1153060608666992819),(787,3350807),(788,68917073743762315646640285),(789,3350811),(790,3547421),(792,3318049),(794,3252517),(796,3252519),(797,16710811732),(800,3547433),(801,3481897),(803,3547447),(804,2515281263158786803703400460992540),(805,1783483730447679532),(806,1819512527466643500),(807,1842030525603495980),(808,14942340130748496445506),(810,29319919505397767626555414),(811,4612100396326377136148),(814,3547445),(815,2548009),(817,3137847),(820,1477242806694625288),(821,1153060607526084765),(822,1878068121400131634),(823,756685010740740136),(829,3547457),(830,1026900988382969956),(832,11990861078954968186946),(836,69289437287318245925401553808981942293),(837,1481734860644696132),(838,180876240011302),(840,954843394345042004),(841,14610298737421724516418),(842,1134987379439861884),(843,1080944183911415920),(844,963850593599782998),(845,819735405523927094),(846,1008886589873487968),(847,2271892347914856037619194541916176),(850,4169401060405587624006),(851,3579082729299831734292),(853,3984951634066867372068),(855,4501460465381955510294),(857,170427993727014),(859,3449189),(861,810728206269186100),(862,462801633210464800051949072149589895847942),(864,1531279404482338836),(866,1031448572636463213),(871,3579082725449863135264),(872,15385039458423552778281),(875,1107986125795115158),(876,3984951637365872042066),(877,3481957),(880,3726634162790852771848),(882,3449191),(883,3481959),(884,3023169),(889,51177427936563469212387987540404125700),(893,3481969),(894,1135012121605980316),(897,1531274456545771597),(898,51177427936563469212387987541813526534),(899,1026921332502495392),(900,136354073264332),(901,136351724003460),(902,563012082606710825),(903,614069340512591994403783614486),(905,72845455256526777146785932),(906,68727060865094),(911,6752120873309281099797),(912,125906229469331),(918,10804756496),(919,1391662868097286164),(920,815247201072857245),(921,7047471485557815918748),(923,9335137994716411764893),(924,623994323909329235074583462020),(929,11363649245956354228265),(933,100617462030469),(934,4169401061505434837074),(936,3468379745758382317590),(942,49183585942885490755646020050852397060),(946,116561924366501),(948,136354474942549),(949,136901278040116),(950,9445818464107210014769),(953,1139547611097506012),(955,1013422626637562001),(957,15053034108739421585474),(959,1878069770868924493),(961,136901480038463),(963,307042076661112988414421516332),(965,563017030140674077),(967,1878056575655616589),(971,136355080077353),(972,210013029621815),(978,188022797295667),(982,47834259382334),(983,1333088032106094600),(984,2213848007116409045024),(990,210560637960240),(994,1441205211233746973),(995,7047444454062500708488),(1001,563012079989522480),(1006,68916889132202542184530077),(1008,262468981064678267941168398340),(1010,1477242806694608904),(1012,3579082725450399875080),(1013,126037453485803870320500804),(1014,196819964026950),(1016,15384967400829514850324),(1018,136349240836228),(1020,12617998517),(1025,1387177408666705956),(1032,210014908981327),(1038,1531292599561445461),(1043,22951977047),(1048,62128917241938),(1050,479138177930515798609600180125229056884768),(1052,59485102989450378726519544947023167492),(1056,188022797295698),(1057,1540284404713799759),(1058,76473782579684614330622005),(1059,1107989974220185750),(1060,103366241099909),(1061,210015110283326),(1062,1540282755446382614),(1063,779213455983091866),(1064,114860497212369227316109380),(1065,210013029818430),(1066,3416421),(1067,3383639),(1068,262463237744567271133242507268),(1069,3383607),(1070,3416445),(1071,3121505),(1072,37783433354953239219109968),(1073,4612172460519766794272),(1074,1182075622593602188021168678975681586599706630),(1075,210014909112382),(1076,117110270566547),(1077,13134536697925339521029),(1078,1531274456680013844),(1079,3383679),(1080,4612122918174616682551),(1081,10134519894),(1082,3121521),(1083,37783433377478385121067088),(1084,9445854462663161938016),(1085,1153060609405583580),(1086,196819964174406),(1087,508960090045956158),(1088,1482915),(1089,3121473),(1090,815247201408401565),(1091,3137889),(1092,25636487227),(1093,454915245250093076),(1094,136901412257846),(1095,1585329197751713884),(1096,107606942186586264648056868),(1097,3416405),(1098,1535789601850622039),(1099,9335137996365948010692),(1100,29319919527919614859722784),(1101,3514721),(1102,2892097),(1103,1445708813008764960),(1104,169878707732528),(1105,3449173),(1106,436896997308817449),(1107,14094924823110485729342),(1108,210014908956727),(1109,3137857),(1110,2629943),(1111,855770251199168654),(1112,16577429685),(1113,999885439275024526),(1114,626470203544993465528732614813),(1115,1139547611433148585),(1116,3137905),(1117,3023207),(1118,9445872508951536042172),(1119,262470492037476332793191841836),(1120,12617949331),(1121,104465886945415),(1122,210013231210558),(1123,187473511243814),(1124,197368176328726),(1125,105015844151461),(1126,3416373),(1127,508954592018030600),(1128,2793781),(1129,25692699239112873404039188),(1130,2292174758727322865201128740921364),(1131,1477224662806372369),(1132,633901771608996304822039363652),(1133,30528992889958886600376340),(1134,29319845709414273399390228),(1135,139100503318685),(1136,5571308570161271201845),(1137,202317723689008),(1138,3514709),(1139,1391659019605147668),(1140,1013431426018943123),(1141,3383655),(1142,2941285),(1143,462838519510479095907933468170666729873429),(1144,116010759012502),(1145,123314344747336099095494722),(1146,4169459609949992108080),(1147,1585329197751713809),(1148,77380587593332631719485609),(1149,14094852755069543628822),(1150,270246217567748128),(1151,4612172462718655627300),(1152,1711436584387518493),(1153,53198639728292136364343429),(1154,208915598639164),(1155,4612122900580283072550),(1156,170427993702438),(1157,226503556562976),(1158,1603336997244936233),(1159,1391638675888308232),(1160,34155880916661281571020838),(1161,2287612460464636952584),(1162,436896998315434013),(1163,1387154318989631508),(1164,3449175),(1165,562997787882020919),(1166,1724930340168548422),(1167,3449161),(1168,3579091732649654616072),(1169,3579082725450534092808),(1170,3579091732649788833800),(1171,4501428926438655279142),(1172,9445872502353392214173),(1173,886472674627797008622060863529),(1174,76171182117838041390874820),(1175,8744801622820511883400),(1176,1139514621721690274),(1177,3449129),(1178,9445872501803636400285),(1179,1878069772278267964),(1180,1589839396126556220),(1181,37783433305410893599178784),(1182,1387141674270367780),(1183,77380587570812985120686244),(1184,12282405028),(1185,1540284404713799750),(1186,2793801),(1187,9445854454962755207222),(1188,13209264933137824538662),(1189,1396149973036736550),(1190,1139514621251829917),(1191,13134536681430517702697),(1192,4501442454832206561312),(1193,3514711),(1194,1182076985717155296462739506147717784069619718),(1195,10920927384338698674214),(1196,75262642858011976906588310),(1197,226503556562992),(1198,12544222866021097578525),(1199,194067963543584),(1200,1531274456545656883),(1201,1387177408264028180),(1202,1540282755446382662),(1203,2287666510258040504352),(1204,2287666510258040471572),(1205,37783433305411993916112928),(1206,633900262407274883261901545622),(1207,4612235516959716245536),(1208,1333127614860410888),(1209,4169401048307872350216),(1210,1544764912113598486),(1211,17613609726801645310645872814238875652),(1212,14020088513050473570349),(1213,3514697),(1214,2695465),(1215,2951794330158475034632),(1216,563012080325025845),(1217,8191345249716242981011),(1218,1531279404817883156),(1219,1531279404817883218),(1220,1657386792527724585),(1221,114860497212360430753120276),(1222,1026919676791791668),(1223,1026920776303419446),(1224,15385147574503235821645),(1225,103366375415972),(1226,4612122919274463854624),(1227,562996686222671901),(1228,436899197338763296),(1229,11806154924345126027285),(1230,37783433282889047305846804),(1231,1153058409173917865),(1232,15385147558010427047996),(1233,3023201),(1234,34156139337732942207516704),(1235,34155881083315910609518624),(1236,462804624196584106184806590227570263031828),(1237,138001327235236),(1238,34155881083315910743859282),(1239,10920981453922841731110),(1240,1441214007326769193),(1241,12148162733),(1242,3481929),(1243,3136315826187538694152),(1244,8117414157133615865989),(1245,1878051627853185044),(1246,209465354625086),(1247,210013029646387),(1248,12544222866021097775172),(1249,30528992921485734199197732),(1250,26297162157928486757777430),(1251,202864056467488),(1252,3579082729299630407712),(1253,453115072066499677472057368597),(1254,6715317457704702353462),(1255,1855536379099578400),(1256,563000534983172128),(1257,1711436586065690677),(1258,10920927384338228887560),(1259,990895282853224595),(1260,62870636653085369849487502),(1261,12138412493203059294216),(1262,945853788819996819),(1263,1387176309222187028),(1264,1445708812874547232),(1265,3579082725449997352992),(1266,12544348966810663952413),(1267,1107986125592780823),(1268,12282232968),(1269,936835043887792261),(1270,14020088513050473963580),(1271,8892267485169968095374),(1272,76473745654672370307825840),(1273,990912327162527901),(1274,14020088513050473963612),(1275,3579082714453471658001),(1276,508958440778539063),(1277,1441184868859117585),(1278,136901949841586),(1279,210015110283319),(1280,1720443783642538039),(1281,163282174902280),(1282,38091769213435473229577181088898287817836544278548),(1283,23386847579159058122963595527472018523122307579924),(1284,4612194984565083340848),(1285,1396163717401862163),(1286,4612235505416387600413),(1288,1860047125082587158),(1289,1153060604975915181),(1290,7674638264415596716168),(1292,37782326446705681365180436),(1293,3137893),(1294,1720550987703746607),(1295,454914145738465321),(1296,3468402264857574031380),(1298,508954592151912470),(1299,9150287690828062826578),(1300,8117414164280978440349),(1301,4095582550115855319084),(1302,227055460081702),(1304,1612476688925908999),(1305,7785350250207089180806),(1306,1855545176266244144),(1307,414379000178327572),(1308,14094924823110485590078),(1309,107602515472476604881190948),(1310,163284859273254),(1311,9445872513900143747260),(1312,131955757547591),(1313,196820165501015),(1314,139100368961693),(1315,15235195044),(1316,3210102798083458121750),(1317,8191210148874247389329),(1318,1711436586065502237),(1319,125906229543045),(1320,1107986125795221654),(1321,495447640218402848),(1322,76473819180408546650243222),(1323,508954589870039048),(1324,549499634457231398),(1325,100615380787239),(1326,999899734335553686),(1327,495449840919633942),(1328,855784546394038422),(1329,1531277205727518788),(1330,72846082459336082153635976),(1331,196819360079910),(1332,210015110414398),(1333,1135032458745126981),(1334,125355601207437),(1335,140754200363191),(1336,1585320401255530525),(1337,1585320401255964704),(1338,1153060607593251003),(1340,1612342547366469673),(1341,9187302802008508219542),(1342,238048294338592),(1343,1396183508611162150),(1344,1744982),(1345,72544293960510362747142301),(1346,1603350194404761668),(1347,1153060606586691772),(1348,1711436584052031547),(1349,1153058409173934249),(1350,1860055372158091314),(1351,307042983687519092713074475052),(1352,307042983687519092713074475057),(1353,195720251220004),(1354,13209264911147591983142),(1355,454915245249708054),(1356,633901773527669423098173849757),(1357,208915598639163),(1358,196819158228999),(1359,13209454077727453339680),(1360,195720318328900),(1361,25636462686),(1362,7748142940296344128765738736795692),(1363,1878056575655624781),(1364,196819359555591),(1365,16644235396),(1366,76473745654669071571763412),(1367,175930249535520),(1368,108312969494662),(1369,1333088032240345093),(1370,1026940575633997924),(1371,14094442976437827977310),(1372,9076766462650871070886),(1373,462801633332184016474644802299873380966406),(1374,195720251220036),(1375,210014103388219),(1376,8892262985418631422092),(1377,2271899778577775274351287710793772),(1378,1819512527466668073),(1379,981902380337037398),(1380,549490835746947104),(1381,14647106653327127003140),(1382,1139547059999326365),(1383,1616818657256849416),(1384,1139548711078707404),(1385,990912325283455116),(1386,2941239),(1387,14942340134597927993410),(1388,1878047779361161236),(1389,229255355867204),(1390,1711436585125765173),(1391,1441220607819104301),(1392,1107986125593690151),(1393,12987070831177568526368),(1394,1585335794821480477),(1395,9297978721614351212598),(1397,126035128889805808591347780),(1398,1878060425020194884),(1399,1589797059492626440),(1400,391859900516835350),(1401,29319919527918515347783700),(1402,1391665617480417312),(1403,4612181467719021535264),(1404,210015110414430),(1405,8117490733720645378193),(1406,8892267488468502978700),(1407,815249400767201437),(1408,194072191680574),(1409,1603350193599430733),(1410,130307430326404),(1411,1333157302144147464),(1413,170427993702447),(1414,1396146124410241031),(1415,594256558888384830264736006172),(1416,1585320401456857105),(1417,563012083076792400),(1418,9445872513900143747292),(1419,508958440778514494),(1420,1914091971422060592),(1421,3579091736498750619656),(1422,29319919527919614859411478),(1423,3579091739247999860768),(1424,4612122919272450531357),(1425,227055460081746),(1426,3984951637365402255380),(1427,196820165476431),(1428,210014304976958),(1429,34156213124709237045723168),(1430,1026921332502495364),(1431,120960977641668),(1432,202867277873190),(1433,136901480038575),(1434,454915245585653845),(1435,68725987008597),(1436,1139547611433148645),(1437,87970997739653),(1438,227055929843750),(1439,9445818464107209556049),(1440,188022797295638),(1441,104465886789671),(1442,307042983687519092713074475045),(1443,92919269867653),(1444,30528992813381748808515604),(1445,762645420148287538240942415892),(1446,1724940787072729168),(1447,454910297111822356),(1448,9335178533710396661980),(1449,197370525368382),(1450,617044831835406404),(1451,508954592353239062),(1452,1387141674270367764),(1453,15385147561309096288306),(1454,100067437764742),(1455,123705595445384),(1456,8117526774614171492486),(1457,1544788004340949014),(1458,1107986124788383891),(1460,3579060210201981927453),(1461,25692699239116721896177684),(1462,3210116319878328795156),(1463,8560108998253152895110),(1465,1387155418031472669),(1466,3579082718850914066440),(1467,70126147164355531113824388),(1468,9445746396612466040913),(1469,196819964149847),(1470,1062977070778040357),(1471,1950091627557437460),(1472,1855529781224308756),(1473,2924853),(1475,11342626961),(1476,196819964174423),(1477,12148162621),(1478,1441205211233591313),(1479,233650919079944),(1480,9335137996365948010660),(1481,193520556802065),(1482,170427993702422),(1483,170427993726998),(1484,188569935560742),(1485,9445872508950931742893),(1487,981901280825409620),(1488,12986944723789992796192),(1489,15385134050509878386741),(1490,202317723713553),(1491,1477224662940442631),(1492,2695489),(1493,126035018141776923609833493),(1494,1657386792661942313),(1495,1711436585126035509),(1496,188022327492630),(1497,4058720597062372016160),(1498,8117490718327281238161),(1499,123155436830816),(1500,51509734935508186912649946079026003972),(1501,596757225082478942403062063186),(1502,108210962374533060286029861),(1503,563003283426680870),(1504,71335183677961894102401192),(1505,71335183677961894706446504),(1506,108209707982415902366040087),(1507,15089819494550180372486),(1508,15385147560759206117436),(1509,959366236768223379),(1510,210014103625815),(1511,4612235510914549547037),(1512,100617059352726),(1513,1603336999258464292),(1514,67073900716079),(1515,1657386792662081584),(1516,16577372324),(1517,222108462866476),(1518,12544348973408069525524),(1519,7870515798429769397531877688434732),(1520,33551012250549086975377461),(1522,196820165247014),(1523,215421516141055859897210675204),(1524,1333140808999944228),(1525,9335178530961348853917),(1527,61147003104704680988997221355635703874),(1528,262472003526792244406432153644),(1529,1044935730676441223),(1530,8412679160296561352741),(1531,9482747966750479745108),(1532,136905304703060),(1533,1139547611097129129),(1534,1134986279256858705),(1535,2150158272886700134584118252052486),(1536,1819512527668027438),(1538,29319808824936074953621524),(1539,1720435537305329726),(1540,1008926177124515936),(1541,262470492037476332790507159556),(1542,122113314174699270299787296),(1543,1477234009930588228),(1545,1044931881915957381),(1546,562997787881807901),(1547,1067474069577007261),(1548,3984951637364395507720),(1549,2150173130585465956269840052797468),(1550,119687567288493311217205314),(1551,262470492295739758674184388614),(1552,1720571877820776510),(1553,1396149973036736553),(1554,2150158273491163044391432973639684),(1555,210015110438974),(1557,180325746081860),(1558,3136189716049103593478),(1559,12617996332616565317651),(1560,1603336998385786921),(1561,462799306899207946952516221462738133770261),(1564,6247244621162532862840330308976646),(1567,176477925204030),(1568,202317723607088),(1569,1842030525804879918),(1570,196820836663334),(1571,4612068860683289534512),(1572,262463237560108839246212947972),(1573,11342602385),(1574,15976740392965643886630),(1575,1720571877820973094),(1576,2292187139941215097370564656316460),(1577,92919471194245),(1578,119989097627488584571437060),(1579,945856537599066259),(1580,12545173132139743846429),(1581,119989023840511190087385094),(1582,1477228511097069575),(1583,1711436586065633325),(1585,103374078441400680801665031),(1586,7464233777429401648616731715403842),(1587,13577884562641187070032),(1588,56494339979131811446129343967487238150),(1589,208915598762037),(1591,262470492369558261266127536146),(1592,210023566155870),(1593,14094924861596077269086),(1594,262471398990104467994314973190),(1595,1333091880732368901),(1596,1387137825308483604),(1597,319785261900906500),(1598,119688268305299409180672066),(1599,49183585942886397634496186158338424836),(1600,1612349144436236329),(1601,89467521238471766490513416),(1602,77380587593330983257538729),(1603,14905446627756328017964),(1604,1878056576125411410),(1605,195720251220053),(1607,1914091971422289968),(1608,7231862353554427674757),(1609,1387176309222187044),(1610,1540278906819895303),(1611,195719848296484),(1612,10805313564),(1613,6494042131851214160008),(1614,1085469776657326242),(1615,76472675441733133845897361),(1616,1031427681043259561),(1617,105015642783906),(1618,1720442135448633391),(1619,1387164214124494893),(1620,11342708871),(1621,999920074294010003),(1622,210013365452862),(1623,82472499675164),(1624,5534635764444450693141),(1625,9335137992517053178016),(1628,423386199232118792),(1629,2150170653798582344832527269773318),(1631,135252212621474),(1635,1589832798251384880),(1636,1117016417613070540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc1f88b5501d1 0xccc05b8761029a 0xc4410870f017e 0x1c3c01b888a8e1f) (w 0xccc1c44037843a 0xebe19983ae8713 0x2382387c2f5190d 0x238613a87d705f6)) (q (w 0x19844b686891075 0x121c23c88e1172e 0x1d843f982750fae 0xc40658111016e) (w 0x3443eb46899042 0x124c17d833891c3 0x1fcc2da88e10673 0x32141d6883a941f))) (q (q (w 0x10341968445142f 0x2ec43588893081e 0x20ac08887d707e2 0x283c19c80cb006e) (w 0x1fcc2da80310d12 0x9d43b046898196 0xf945684275816e 0x2fba507ccb316a2)) (q (w 0x1a1437a835d065e 0x283c41d83a10a76 0x1fcc2da84c1078a 0xf0c0984a239056) (w 0xf7c47c85691946 0x20ea1e1c4ef0a42 0x1c2435183c30742 0x11142348475081a)))) (q (q (q (w 0xfc424a84931446 0x51c243882b0f1a 0x105c05f87d704ea 0x25b4305883a84eb) (w 0x1fcc05b876108f2 0x208413a80bf090e 0xc40658111006e 0x10e465d43c38d12)) (q (w 0x18dc0fa865b11ca 0xf0c50383350bfa 0x96406180c1028e 0x121c344841704ea) (w 0x1fcc01881b107e2 0x208406580370222 0xcb423c8a1683eb 0x1f5c05b89cb0ec2))) (q (q (w 0x321430942759042 0x28842078445065a 0x2134358889304ea 0x9d647087d707e2) (w 0x11e420680b70ec1 0x1ac42e58893088a 0xd2c5dd84190092 0xfc430984ef0a42)) (q (w 0x1f5c13a80bf0f1a 0xbec1d340499042 0x16c464e427584b2 0x14845078b510ae6) (w 0x1221e1c78d09de 0xdc41581f513f2 0x20ec01880cb0222 0x20ac41081470786))))) (q (q (q (q (w 0xf0e0658111006e 0x1d8405b872f16e5 0xf0c2b9c44508f2 0xfc40fa804904b2) (w 0xdc41581110062 0x10d201bc8210196 0x87401b4049882a 0x7540bd8818806f)) (q (w 0x1c7c207859f0666 0x2e9439f80650492 0xe8429d86a30dea 0x1df41f880d114f6) (w 0x178c2f0881f0062 0xd92088c0370196 0x10dc1c2824100ae 0x1bec1b5860f130e))) (q (q (w 0x2f1c2f88893136a 0x2e5c10c86610cca 0x32c2da81b107e2 0x2c412c8493092a) (w 0x2dc30583330172 0x111408241f58062 0x1cfc4c183d9020b 0x32c45c3869d009a)) (q (w 0xccc0fa80bf168e 0x1d5c64c8ca90c16 0x1f8c3be83f1016e 0x1f3424385e1103e) (w 0x32c2f180310222 0x4043054219806e 0x178440f80c300f2 0x124c24a83390182)))) (q (q (q (w 0x1f8c08887cd0432 0x32c2da80370bc6 0x2daa03cc3f10062 0x1e43ab82cf183e) (w 0x86419c80c30182 0x124c24a87e307e2 0x4443e6803104b2 0xdc06585e30b6a)) (q (w 0x207c1f88b1680f3 0x1f342f182fb0bc2 0xdc2f180790222 0x44624780798196) (w 0x1341a583d706c5 0x4fc5c380e90e8a 0x8663ea875f01a2 0x1ad437380d118e5))) (q (q (w 0x213410ec9530e52 0x111409243c38222 0x862283c6170a0e 0x167e06580370bc2) (w 0x26d401880b700f2 0x184e088884d0d6a 0x141c5c343c38786 0x1d3c39a872d00ca)) (q (w 0x2dc06583c30ede 0x215c36388f70062 0x1e4088884d0c26 0x1ad44da82188787) (w 0xfc420a8a410832 0xf410e84188a0f 0x1cd210ec3f1185a 0x23dc05f821d170e)))))) (q (q (q (q (q (w 0xf420c88570d8e 0x178428383f1185a 0x44403c80cb006e 0x8761e18031016e) (w 0x1e451084570b3d 0x44442686b5136a 0xfc403c8831043a 0x141e48a85068787)) (q (w 0x167e08883f10bf1 0x27c602803d183d 0x4ec4678921124a 0x32a439a804d0d36) (w 0x4441f88b8701d2 0x1d3c09f83d5168e 0x1e405f8031122a 0x178401885070b3e))) (q (q (w 0x44403c80cb006e 0xf0c05f821d063e 0x1ae43238b96843b 0x87408882748787) (w 0x266463742758062 0x4ec1eb8921124a 0x2e1c0748745009a 0xbec060831f0222)) (q (w 0x24543af821d027e 0x9d405f803100f2 0x44606580370bc2 0x1e410ec3f11061) (w 0x2bc444640798222 0x4144c1411190f2 0x1cfc3be875707a2 0x17403284330d3a)))) (q (q (q (w 0x3264658804d00c6 0x30c5e3836b016e 0xc7c1f88111017e 0x22342498495090e) (w 0xc4247807910f2 0x30c1e14105806e 0xfc40828c1f192a 0x124c24a831f0162)) (q (w 0x123c03c8879111a 0x1922082c0370062 0xd74088c40b079e 0x1cfa13ac6a30d0a) (w 0x1df43e68819096e 0x1b9c5d28a430866 0x284435a81910dea 0x14ec1f88bb116ae))) (q (q (w 0xdc247834b020a 0x194115873e8787 0xda465880350866 0x2e401b83c3017e) (w 0x8ae082848f0062 0x105c199840304e9 0xfc411581f50c16 0xc7c05b80cb0b6a)) (q (w 0x124c24a848f0062 0x16240554105820a 0x1d5c07888b70b0e 0x174219869d103e) (w 0x2fc05b8cb100c6 0x96408282fb074e 0xdc03c8879111a 0xeda0fac0310196))))) (q (q (q (q (w 0xede1f8822b8a76 0x7d60fa83c3820a 0xf5c03881550e69 0xd740268445078a) (w 0x224c1a58cb90816 0x210435a89b50d62 0x225c4c7407187e2 0x4fc6548071065a)) (q (w 0x2fec45b874f0b0a 0x1ad44da821909e6 0x188a038c3f11082 0x32c01b80710712) (w 0x414018831f016e 0x15a038c3c303ea 0xdac1b0835d07a2 0x17c418386870c1e))) (q (q (w 0x307c432833b140a 0x105c082c259063e 0x124c19c80c30182 0xc40d883f1092a) (w 0xc7c03880cb0b6a 0x177c27086b282ab 0x16ac32387290cda 0x41435c86b112a6)) (q (w 0x3041a587ad12ca 0xbec0aa83a70186 0x6c41f8894704b2 0x32c01b85b50062) (w 0x1fba082c07100f2 0x20a20fac57117f6 0x8664458bfb1516 0x1a9c3e784451629)))) (q (q (q (w 0x16842c1834b1116 0x8643ea84f3091e 0x32c01b807100f2 0xeba10cc105091e) (w 0xc410c8623091e 0x32c01b81f500e2 0xe845c040cb820a 0x2a2c21988190666)) (q (w 0x1e401b888d07e2 0x32c41880cb00e2 0x554115407187e2 0x20c403880cb07e2) (w 0x262038c0cb07e2 0x1ac42d1889310aa 0xccc1f88bb10d5e 0x168c04c4079898a))) (q (q (w 0x266449885504ee 0x32e2aa89a3095d 0x26626283330131 0xd4a082c9750835) (w 0x14d420c41558186 0x7d642d885711d6 0x8660b5833311a5 0x235a13bc2ab0379)) (q (w 0x225420642ab87ae 0x216c159433987e2 0xcee1f889ac8567 0x24aa1a9c33311b1) (w 0x1ad442a89b50dce 0x26344a184c50d62 0xfc43c987b70f72 0x20c43df43898696))))))) (q (q (q (q (q (q (w 0xe9e2be88da8743 0x8660b583330432 0x20921d7ca6d1355 0x2040f543c3964a) (w 0x30c0cb81048103 0x65e36484aa820b 0x199432186e703e1 0x21bc627440382d6)) (q (w 0x91c50a44b791d6 0xb0616081ea89c3 0x100e17d84031845 0x3a2283c54b0ad1) (w 0x22ac4df453597d2 0xbec47e83130ad3 0x6dc6518b428b3f 0x16145e18a3e8bbf))) (q (q (w 0x13b42f085210b06 0x2f040fe84d88bf3 0x97412d88388c17 0x287c3ac460f8afa) (w 0x175c17b8a2a8c27 0x28ac5bd46238bb6 0x31e431185750b5a 0x111c32e86e70e52)) (q (w 0x1ae435a895308a6 0x18de1a588410d4e 0x123c1f882190fce 0x1aae0b586aa8d13) (w 0x1e0465180f1115d 0x17c02c807f0cfa 0x34409d80e90e82 0x2ad41a5813f1392)))) (q (q (q (w 0x111430984710d56 0x14a4285891507e2 0x328c4fe45298a4e 0x1ca43c185da8c27) (w 0x163c2d1884112a6 0x123c1f885290b9e 0x34455b45298bc2 0x163c42089530e52)) (q (w 0x123c1f885290b9a 0x943a045298bc2 0x9b4112813b0cfa 0x27f415189c90086) (w 0x344182840901d2 0x1d64477894d027e 0x2644da88250f02 0x210435886b51126))) (q (q (w 0xfc42af85610696 0x1a2418f8915091e 0x2752012c5e114de 0x89c59f455f8322) (w 0x102415184ab043e 0x23bc4a680d1060a 0x1b1c41287810eb2 0x215c4498099136a)) (q (w 0xd2c42086b10d6a 0x1a2418f8529004a 0x17841f8848f122a 0x1f42012c4a10712) (w 0x317413e8abb04b2 0x1a1c32e88e5181e 0x134c36886df0dba 0x15c41f8816b0666))))) (q (q (q (q (w 0x270c2be827c843f 0xc1c35688f30cba 0x1a1c6078c5d1576 0xccc10f86d109f6) (w 0x2e42b883f102d6 0x2c8c36a421f8162 0x5ac24783f109a6 0x111459a42278666)) (q (w 0x1784113850b0ba6 0xd2c4524227891e 0x89c294c7cf09a7 0xfc410f8218844f) (w 0x87e11382c30a52 0x9410f84a10711 0x1a1c62e8c2c804b 0x86419980790132))) (q (q (w 0x1e614885e107e2 0x1e410fc4331031 0x10cc20187cc80f3 0x9410f802500f2) (w 0x1d92012c0250ed6 0x162c26b84d9150e 0x13b429085e1147e 0x87e2fc8b3880f3)) (q (w 0x92113cca30261 0x10cc3cf4025843e 0x26435889428713 0xe242f083f10696) (w 0x87c3d040998f26 0x2aea012c0250132 0x25ec4728c0f18ba 0x30c204cc33307e2)))) (q (q (q (w 0x1fcc41980990dba 0x10645bc835c8133 0x1b5436e885712f6 0x11e40a6834b1862) (w 0x1d8404c88210bca 0xfc41998219016e 0x114c2238aa48133 0x87e24786a718f2)) (q (w 0x2042201c0250ed1 0x87e10f827f0af2 0x3174382854716f5 0xa140b184dd065a) (w 0x197447589b505b2 0x103435686a30d52 0x15f43b080b7059e 0x162c222857308f2))) (q (q (w 0x20cc1f88a3f117a 0x26441585210fe6 0x125432442d98bca 0x239420c886d0872) (w 0xd5c329865b10ae 0x16d41f8832d065e 0x197461c43578942 0x103c4db86ad009e)) (q (w 0x1c221abc3f106ae 0xac5078cb30746 0x16bc290893f0316 0x10e62f28479162a) (w 0x106405f848712d9 0xf7226bc34b1762 0xe1435086c306ce 0xd841ae8bc700aa)))))) (q (q (q (q (q (w 0x224c4da840b18ba 0xcb426b86b10d6a 0xd2c1ab814d0872 0x11e4175894d0422) (w 0x153c2da83f10202 0x20ac3c687f31066 0xb0c2f284a10132 0x1f043d4840305b2)) (q (w 0xd2c41c4357804a 0x1a8c0b2816911d6 0x15f412e825b03f6 0x11142b985c3081a) (w 0x14843f9883307e2 0xb642f280991056 0x26dc029819483f7 0x15f412e825b09d2))) (q (q (w 0x1fc45b5834b0dc6 0x7b4101893f065a 0x7ec58a85b105da 0x14843f9883307e2) (w 0xb0c2f280991056 0x1f043b080b705b2 0x943d4840306ae 0x266106811a804b)) (q (w 0x2f1c320885718c5 0x2a8c50d8a9283f7 0x26bc32f894a841b 0x213216cc2f90326) (w 0x233442b8673052a 0x300413e89110ca6 0x8fc1f881050bfa 0x41616c825902d6)))) (q (q (q (w 0x106c2a08b190d69 0x2f1c61688f30796 0x111c247831f07e2 0x18fc3588c62852b) (w 0x190448c8c6285b3 0x12ea1abc72b0e4a 0xd5c2eb83678a86 0x134416682c50aea)) (q (w 0xa5416c88550da2 0xfc42048453088e 0x5ac1068105047e 0x2e4058831f091e) (w 0x2362d8808c820b 0x17442968ca30581 0x14ac24085ca841b 0x172c2c58bc0852b))) (q (q (w 0x1b3423385588583 0x301457986ed0796 0xc2c0ec864f09c6 0x123c2da83f105fa) (w 0xd5e16282cd063e 0x193c2a088f315e5 0xfc416683570616 0xbf417b831f091e)) (q (w 0xe161c3878686af 0x6da1e5cbad0aae 0x28c4273886b02ce 0xf7632e8c7882cf) (w 0x25342e7808d0ba5 0x100e19a860e811b 0x20a213acc1f04e9 0x168c1da441b8456))))) (q (q (q (q (w 0x31e41088623043e 0x111c32e8729011a 0x1ae44a9844508a6 0x20bc1a588410d4e) (w 0x20c424783f10f12 0x864247841b063e 0x20c43af421f87e2 0x87e1f88915043e)) (q (w 0x197437d8c790795 0xed611f86ad0d52 0xbb465182b913f9 0xae62e585cf0a5a) (w 0x27f417987bd10cd 0xb3c15c858f0b46 0x21b44d484450202 0x125424987cd076a))) (q (q (w 0x8fc29d822b11aa 0x1f8c3be881b1032 0x8642da821f103e 0x14c42e9421f87e2) (w 0x26a215cc94d03d6 0xbb624a8493076a 0xed433d85d50621 0x238a1e5c23f0d5a)) (q (w 0x106e27e84ff08e6 0x210412c81991731 0x10cc10f44398faa 0x416082833a843f) (w 0xcee1f8834b0d49 0x16434b8a3318ad 0x23bc2048b0f00be 0x4fc44989b501d2)))) (q (q (q (w 0x10e435886b501a2 0x1d7c247834b1082 0xfc43c4882f103e 0x13aa21cc31f016e) (w 0x30b401d804d159e 0xa4406883ad1962 0xeb629d834b047e 0x9640fa815504e9)) (q (w 0x124c0fac3ad0f9a 0x8741a5822b092a 0xfc421c823f0836 0xc7c05880b70b6a) (w 0x121c115421f843e 0x87e219821e84eb 0x1e9c1f888310711 0x303c5ff421f843e))) (q (q (w 0x1024229844718ba 0x119e0278668875b 0x12342448c1f18de 0x226c1d6840b0956) (w 0x1be437f8893123e 0x2c41ea83f10dee 0x109e616842688e7 0x123c3f783f10c6d)) (q (w 0x87c2f18439103e 0x1e1c5ed84c88873 0xf7438044bb8ca2 0xf7611f855b0976) (w 0x328c0f5826b13f9 0x155c37483108977 0x12ec0f6878717b6 0xf6439f814514ba)))))))) (q (q (q (q (q (q (q (w 0x1184167865107ba 0xed443689a901a2 0x121c24a84930f9a 0x206c29d822b11aa) (w 0x86410e87e30efa 0x8fc2f185b507e2 0x1a140b281fa876b 0x15043c3836b0d1e)) (q (w 0x15742298447075a 0xfc4239833b175a 0xf5418f823f0b6a 0x22e44714105820a) (w 0x8fc24781051546 0xec42a08a34820b 0x7b45e041fb8792 0x155c1e7850b0f0e))) (q (q (w 0xd7219dc23f175a 0xd2c0fa43ad879e 0x2c405b85b507e2 0xedc249881b063e) (w 0x8fc1da810503f6 0x7d610f85e30872 0x1e7a1dac2351801 0x1e9c10f85e3043a)) (q (w 0x25f43f241f583ea 0x87e00b8c77043b 0x2321d0c3f10741 0xe843b5408d88f2) (w 0x9f20fac02503ea 0x23345dc83a182ca 0x964338867310b6 0x9e463f44398332)))) (q (q (q (w 0x11ce450828488c3 0xbb226bc56912d1 0x23d2176c5b507e2 0xd5c229844718a2) (w 0xb340fd848f0672 0x235c09e4339858a 0x18c419783cf062e 0x30045f8867b136a)) (q (w 0x150c2ea86ad0d52 0x16d424982ed1352 0xb1416682cf03f6 0x8fc1f882190672) (w 0x1fcc41983f10456 0x7d441d87a90f82 0x26fc13f42ed804a 0x19c4339886f119a))) (q (q (w 0x228413f43398622 0x323a1abc25905f6 0xc440b286770f0e 0x31e2239c23f08e6) (w 0x11cc5ed8165121e 0xcbc32883dd06b6 0x8ac24983cb081e 0x8640fd82ed0a76)) (q (w 0x1fcc41985b507e2 0x20ec3d4823f0f82 0x1fd210cc02503ea 0x65451e42ed80b2) (w 0xb141a5853b08c2 0x8fc3f98833059a 0x2e4012883b0f52 0x7d43e082190162))))) (q (q (q (q (w 0xf2e1328a4e86b7 0x1f821eec0d10c2d 0x7cc28e43218642 0x2ee18f80ba88c3) (w 0x1b5a239c8811109 0x118c50c44e39102 0x147606185c489cf 0xd9a294c4ed1559)) (q (w 0x4fc104436789fa 0x14c644087328413 0x7c22acc2e91169 0x238c21b41f182d6) (w 0xab62c282ac886f 0x2302092c0070249 0xc582456185d2 0x165420984d516c2))) (q (q (w 0x11fc144858f0ba2 0x24d226ac2e9051e 0x253410645699252 0xab60b082ac841b) (w 0x2cf2092c1410249 0x2d3c4db86a30366 0xba44584573864e 0x2ce42c285288b2b)) (q (w 0x168e1f88af28a53 0xacc36d813302cd 0x191c320885711d6 0xfc435686a30d52) (w 0xc9a0b3c4c50332 0x6cc159c3f1118e 0x1d622d7c3f1169e 0x16c61f8881916d2)))) (q (q (q (w 0xd2c2d883330ae5 0x101429483f111be 0x123c2d78cb88ae7 0x15cc3e687cf131e) (w 0x15ce1f884050a52 0x1f541f888310f99 0x10cc2b9856d0b5f 0xd4c26988188ae7)) (q (w 0x14a42f083f105d2 0xacc2d845c5880a 0x14a42e281990696 0x14c60545b1880a) (w 0xe142ad45d5879e 0x104435486fb0aae 0xc4418b82d30216 0x42c56c86728217))) (q (q (w 0xe16269881e8217 0x134c40c8167064d 0xe1411f83f10836 0x42c21b841082cf) (w 0x23ac18e88930dea 0x13ac24980c10dc6 0x147458b853b144a 0x131c26981990696)) (q (w 0x8fc0b381fb0836 0xfc42da85b1070a 0x42e2b982fb063e 0x42a0b3c1990565) (w 0xc9c3d0410b8866 0x1ac43d388930a52 0x101424788410456 0x7d4085838907e2)))))) (q (q (q (q (q (w 0xace3e880708217 0x1c427d84ff0785 0x1b6c55e8070870b 0xfc419983270d52) (w 0x106e41280708787 0xe161f884f10709 0x10cc41788311035 0xfc403887d117f6)) (q (w 0x123c3918aa2886f 0x13fc3dd881b1746 0x10dc1f880710a02 0x1406219810b086f) (w 0x7860bf81e1133d 0xe140f083c30835 0x3322085c10b0a02 0xdc10c41e1892e))) (q (q (w 0x1d8210cc10b1066 0x42c10c88df0252 0x4a608587d71042 0x51c52e893106a5) (w 0x215c420848701a2 0x1e341f883270d46 0x4a42f287d70432 0x61452a43538216)) (q (w 0x6161328a3f050e 0x152c2b788cb14c1 0xd0438484dd07be 0x161458a847508d2) (w 0xb841738a5114aa 0xf2c38581851262 0x17941a9882b0a42 0x1f5c10c878d080a)))) (q (q (q (w 0x14da0c2c1290216 0x2fc21a9cca31496 0xedc41d4385879e 0xa220c2c10b030a) (w 0x3440a38a5d1262 0x9940948185090e 0x42c10c878d0fae 0x61608587688253)) (q (w 0xede3568c4d0d45 0x1ea20b3c1670251 0x20cc0b383c3806e 0x113c18e41678216) (w 0xedc060840f081a 0x66428e87ad053e 0x1cdc3d487610696 0xfc40b3882b010e))) (q (q (w 0x4a417d82191066 0x21e085883b030a 0xdaa0b3cad509d1 0x1aa418389b5075a) (w 0xc744db840f00a6 0xfc406080c3082e 0x8ac0cc8493053e 0x1fcc41983f10696)) (q (w 0x8fc0fd812905f6 0xd82043c10b010e 0xf0a094c35d0baa 0x21e0858833010e) (w 0xc4a085c0f5025d 0x12fc0fa418589ae 0x16a44e642198b32 0xfc43e7898f143e))))) (q (q (q (q (w 0x14a42f084d3053f 0xccc4aa43ad880a 0x1e8c3ca87a10186 0x9cc18f80a1075a) (w 0xeb62028529091e 0x1e5214fc253053d 0x14a41d6829f04a6 0x16ba14fc4050bc2)) (q (w 0x8ac3d343ad89a6 0xfc4247829f075a 0x14743d68c74853f 0x171440c8757143e) (w 0xc7c1f884050a52 0xc5a1d6c2fb1036 0x66410a4107820e 0x2914144816304ae))) (q (q (w 0x207c11f82fb05d2 0xd2c0cc8be4842b 0x1d5c083867111d6 0xeb440f823f042a) (w 0xa7c3cf87cd05f6 0x7d604381f50432 0x1f0401281051075 0x2c72082c7a9010e)) (q (w 0x4e422b89c918f6 0x237c3b080b5015e 0x123c04383f10522 0x2d426987d6816b) (w 0x7d441087a9020a 0x4161f88b1e816b 0x6f20fac2e10ff1 0x27840e14215843a)))) (q (q (q (w 0xa3210cc13b07b6 0x87623c82e90c52 0x287a14fc04f0aa1 0x2d2170c7ad18ea) (w 0xc7409443ad8866 0xf3e1f084c08787 0x1d421edc1991491 0xa442b883f10d7a)) (q (w 0x1b443718a4287bf 0xd6c01283331076 0x106e1d687c10f52 0x21544378cad09a1) (w 0x20aa227c63f0c7a 0x2faa20dc3ad0836 0x11e45418123075e 0x50c10e85e505d2))) (q (q (w 0xafa10ec41b016a 0xa7c17040fb81f6 0x51c38387d705f6 0x106c3f9883307e2) (w 0x2d419987a90ec2 0xeb44158087043a 0x50c0f084c0843b 0x2d442598a5c8287)) (q (w 0x26cc1448a551262 0x1e3413283cb0e16 0x1b9c54a429f828e 0xb8635c86b50c8e) (w 0xedc17086bd1081 0xbec0cc87ad0a3a 0x1d841a5829f0fae 0x21c1f880250e6e))))))) (q (q (q (q (q (q (w 0x8743d487f31066 0x1882012c3ad016a 0x23ac50884eb0076 0x2eb417d86f5053f) (w 0xb041e2850b0992 0x23424381db0982 0x8ac1a5853b08f2 0x2c405c84f90ec2)) (q (w 0xfc43e0835b016e 0x51c10e878d010e 0x1ea4012883b047e 0x1c22160c3ad016a) (w 0x14ac03b814307c2 0xa342e981230312 0x234174866b03b6 0x297203bc78d08f2))) (q (q (w 0x344144893104ea 0x31a2046c78d04ca 0x105c1e141438b56 0xf7c0a185db0926) (w 0x21bc449891f192a 0x19c4339867510ae 0x2343eb82fb020e 0x1dc3b080af011b)) (q (w 0x20ec11f82c103f6 0x21c1f88147004a 0x1ea43f98833016a 0x832012c21d075a) (w 0x162c1568131044a 0x1bd4188833b05e6 0x1f5c068829f0ce2 0x131c3c687f30b6a)))) (q (q (q (w 0x1de1a587a9047e 0xbec28e84390621 0x8ac243849300ee 0xd6c0fd84f90a76) (w 0x8743f9883307e2 0x179441d87a9047e 0x11e405c80b1004a 0x2d405b8761029a)) (q (w 0x1de1d680870f82 0x176c1b285ab0221 0x1914449886f12f6 0x5c63b863f0c7a) (w 0xfc43a88be70042 0x280c63b411183f6 0x2f9c20b831d002e 0x124c28e83db0142))) (q (q (w 0x1f5c17d81fb0222 0xfc42da810111be 0x1fcc41984a1010e 0x179441d87a9047e) (w 0x9cc1d680b5004a 0x3114433411180ee 0x51c0fd808c8287 0x8fc3f9883307e2)) (q (w 0x942f2883b0f52 0x1d840578077016a 0x9604383ad0222 0x2a8a03bca6f0565) (w 0x20bc24783d5169a 0x1c427d84fd1036 0x10cc21b8024810f 0x1dc2f08086811b))))) (q (q (q (q (w 0x115c0824077804a 0x1d6c01840878272 0xc2043c48f010e 0x165404380af9036) (w 0xc2043c2730646 0x9cc1f8887f105e 0x234043807705f6 0x23413980af004a)) (q (w 0xccc2f34077804a 0x20bc41283d50696 0x1c427d84ff1036 0x9403b84f109e6) (w 0xccc56d86e280ef 0x1c427e88251712 0x23403b85e3133e 0x8d43274077804a))) (q (q (w 0xdc01240878476 0x277a012c0771066 0x164c15340378616 0x29d40f540778b0a) (w 0xb14230408d9262 0x2d612d8460815f 0x12ba082c3fd13b9 0x5741544111998e)) (q (w 0xed418b415f82be 0x4c2106cbdb0626 0x89624c821d80fe 0x1fc09883bb0135) (w 0x304c103818e84eb 0x11ec384428d839a 0x8840f5429f88da 0xab62228af48443)))) (q (q (q (w 0x492159c23b17b5 0xb4c326412580c2 0xacc18c42c1858e 0x75c60042b38626) (w 0x12a0ebc20d0566 0x96c13f420d80b6 0xb3411d83568567 0x5ac0b281508677)) (q (w 0xd6e4cd81bc82a3 0x2e5c5b1866311f5 0x2b121d6c48f05f6 0xebe18c831305ee) (w 0xa442b8825902a1 0x19ec320835a82a3 0x17c430d80bc86b7 0xf0e00b83b5863e))) (q (q (w 0x327a1efc3f9185d 0x15fc13e43e18282 0x86010821e87fb 0x1d0a10fc42f1041) (w 0x15ec51d441b9142 0x1104098443787de 0x9d603e82750256 0x215c3a1857f1285)) (q (w 0x10e636f86d50cba 0xa9c0c880bf152d 0x15ec0b342a5854a 0x299a0b3c9c50536) (w 0xcdc268429b8332 0x279c533444182da 0xd2c42b88eb083e 0x2365cd808c88c3)))))) (q (q (q (q (q (w 0x3032234c24f03a5 0x116c25844758582 0x8bc18b445b879a 0xbe623a82f908f3) (w 0x11e223ac0550f5d 0x91c0f5447985fa 0x14142bb822a892f 0x12ce02c80e88457)) (q (w 0x132629e835110f9 0x21bc42b8159095d 0x2f612e80bc82b3 0xc6226bc3c7095d) (w 0x13fe16984f9846e 0xed2280c24704e9 0x1f44f74505803e 0x30462a4551828a))) (q (q (w 0x15be27e8b888aaf 0x15ce27d84fd18cd 0xd8c1ae801b0679 0x16161fc86208037) (w 0xda22d4c2f70329 0xe1c54745af98ee 0x229a2d8caa106ba 0x171629d88eb10de)) (q (w 0x1ea22eac0a10769 0x178e218882109a6 0x107c55480530b09 0xde418481bd1082) (w 0x10e4320885711d6 0xd2c0b586df0daa 0x2a4453e4309891e 0x68c22586b90a8a)))) (q (q (q (w 0x8ac1a589c91286 0x104a21cc139091e 0x15fc1f7827d055a 0xc7c16781390872) (w 0xed2156c48f02d6 0xa14533825d0336 0x211432e86e70e86 0x250c2c686b90d6a)) (q (w 0x1d8423f84370826 0xcb4198850b055a 0xc242688441099e 0x1f04262816b0696) (w 0x16d4410882b0f52 0xab62f18431004a 0x55e1fb81571189 0x54e0cc81530535))) (q (q (w 0xab221bc48f0455 0x10c43d442ad885e 0x1184179890a8873 0x152c3b64441854a) (w 0x111414f85c90152 0x4e422085870826 0xa2416185690ec2 0xa2c55881eb04ca)) (q (w 0x1400189b303ea 0x22943eb8b2d04ca 0x1e3441584f7091e 0xab421c834b1042) (w 0x13d441d40058862 0x10c441085690ec2 0x1102002c2ad000a 0x171c09c84130b0e))))) (q (q (q (q (w 0xa243b0802f0586 0x20ac59688df0516 0x123c45287d704ca 0xab42f088210f52) (w 0x12054c0050696 0x10bc21880a90bde 0x15413b84ae800b 0x2a609d823d07ae)) (q (w 0x16c213bc6d10be5 0x17743d68a2b0662 0x8ac1a5879910a6 0xa7e1bc86d50d0a) (w 0x16c419883371849 0x1c943728b890a8a 0x1a1436a8ca7053e 0x55c11583790ca6))) (q (q (w 0x96424782fb075a 0x2baa0abc4c50696 0x10fc241429f8666 0x48c08d83950972) (w 0xf542b942ad813a 0x15fc46d4395905e 0x10fe0b583331692 0x1032220c42b1065)) (q (w 0x1104407444b922e 0x117416e896a8883 0x64e0c989768907 0xed225cc50b13a5) (w 0x17dc3498c7d08a2 0x154c2ec4451863e 0x194c32e886f0e3a 0x169412c827f06ae)))) (q (q (q (w 0xe2e1c5851a86af 0x13d60db8c4904f9 0x13de180819f14b1 0x152e3d980250f69) (w 0x1dd22a9c3331541 0x2e7a2b4c779004a 0x17722b9cac7004a 0x2fc22c2c4910a82)) (q (w 0x174a2d8c2d50592 0xb6c1d045d38bde 0x193c378851e8bc7 0x19742c089568a3f) (w 0x299c0b586eb0c82 0x211c12b81910f66 0x166417989fd0546 0x11e4057458181a2))) (q (q (w 0x19c41988313062e 0xc241bc890d099e 0x16d4148816b091e 0x11141bc89ce815f) (w 0x1ecc528808d091e 0x1dd40688581015e 0x16d45fb88050b32 0x17b42d0408d8ffe)) (q (w 0x6dc2c78ae0815f 0x1796161830f0b9a 0xc443a1822f0169 0x194c198850b0bca) (w 0x243426786710c7a 0x1604046830906f2 0x1ffc0b580d10522 0x1e6c2cc863b1672))))))))) (q (q (q (q (q (q (q (q (w 0x153c5fb84330ffa 0x20245fd856d0f66 0x10cc3fe863b091e 0x1d0c48c87a4811b) (w 0xde442586530e4a 0x16042b687b305a2 0x7cc63b80bc816b 0x187428d8c790bc6)) (q (w 0x1164328836b0dde 0x24042de89d30892 0xb44388863d0ca6 0x296c1bc40bd8b4a) (w 0xdf42a280bd145a 0x1ecc40087db016a 0x234068854f0ada 0x5e4348408d891e))) (q (q (w 0xa9c4ac826d0496 0x3442cc87751186 0x304c34840b589e6 0x9ac1508c9d17e6) (w 0x27205ec77504da 0x1940ea8205028a 0x5e61e283d70e76 0x11840ea817b0ffd)) (q (w 0x12bc49286c7009a 0x2f40bc848f0696 0x1e6c2798599016a 0x312c39d4179811a) (w 0x1dd453d42058276 0x8146298690845f 0x92c0bc4205826a 0xaa40d4822f040a)))) (q (q (q (w 0x34427980b5017a 0x1ff4046879b0b32 0x2f5a046c63b0866 0x10dc31d40b59662) (w 0x10cc3fe808d100a 0xdb41c9854c811b 0x5e62768b76817b 0x816216842b0ad1)) (q (w 0x9520b8c4f302e1 0x7740e68b6f00ca 0x78c0ae815b001a 0x7765c18bd282bb) (w 0x78e0b582fb04a1 0x8be6118ad50535 0x55c1bc82d112b5 0x5c43be822d091e))) (q (q (w 0xbec11787670866 0x57a0b8c7850ee2 0x4434d859907ba 0x5c40afc00d000e) (w 0x220435d842b0ef2 0x1e340088007001a 0x308c0d081ee82e3 0x191c32e86b31416)) (q (w 0x9642dd871d0cf6 0xb440af82fb0b4a 0x136428585210f22 0x56c0b8878109da) (w 0x10ac3bc877102c2 0x343c688810d76 0x19f20adc011000e 0x814278877d02ae))))) (q (q (q (q (w 0x10ac3bc878502ba 0x57c0f387910522 0x1e3444086bb0ee2 0x1e240088007001a) (w 0x1cac0a1415782b6 0x308c33286470dce 0xbec0ab866f0332 0x220435d853b02be)) (q (w 0x1e240088007001a 0x2003c78d02b6 0x3612c80b10172 0x2f5a008c0b118b5) (w 0xa7c0cb4157938e 0x21420adc3d508aa 0xd4a0aec32f0a22 0x10ac3fa415f81c6))) (q (q (w 0x5c622685bc82c3 0x12aa0aec45f02b9 0x5bc649419788aa 0x104a0f7c97905b6) (w 0x10c43484205888a 0x2b1c139837f0062 0xdec1b7837502c2 0xaf42d9422f800e)) (q (w 0xcac2cc82650b2e 0x58421885730652 0x1c1ba836f06f6 0x11542198c0884a3) (w 0x10c434885730d2a 0xdec1ba836f02c2 0x1a2c0944255800e 0xfc406180c1063a)))) (q (q (q (w 0x8ac5ab84950926 0x1a6c1a5819904aa 0x19bc218869104a2 0x2b1c18d837f045e) (w 0xdec1b7837502c2 0xc6c0f34129800e 0x9434a81290d76 0xdd41b78161158e)) (q (w 0x19ba117c00706f6 0xdfc038425180e2 0xdbc1ba8161158e 0x137212ac00706f6) (w 0x28a20c5c18b0a66 0x80e60b84dd0406 0x6b415182f30fa5 0x1c3455a818b03b6))) (q (q (w 0x95433782d1047e 0xcac2a7822f0d36 0x1a5409486bb064a 0xdd40b08ac7004a) (w 0x2fc003837b06de 0xdfc3868250845f 0x58456380250d2a 0x1c1bd836f06ea)) (q (w 0x103c201827e84a3 0x58c3628bae84ab 0x2e410184f5088a 0x8fc18c813504aa) (w 0x1b9c4f2801505a2 0x190432e889310ba 0x1ae435886b50cf6 0x62c1a58bb103da)))))) (q (q (q (q (q (w 0x153c49684f10cde 0xc9418d837f0656 0x1a5409486bb07e2 0xdd40b08ac7004a) (w 0x8bc003837b06de 0x54128867c802b 0x2b1a00ac1290d76 0x1a42094c161086e)) (q (w 0x302200ac015085a 0xdbc1ba80150252 0x2dea00ac00706f6 0x543fa41298a76) (w 0x102c4a28c2a802b 0x15d436c416187e2 0x80e2dc818b8aee 0x8be06680d50d31))) (q (q (w 0x94602f80590d31 0x95602e80630d31 0xd843c7834f0641 0x267214dc33306ca) (w 0x182414185790afe 0xa7e09d89fa8507 0xa8644988551121 0x76c0fe82070779)) (q (w 0x2741df809283fb 0xaf611f81b6840f 0x59a184c2d112cd 0x19520b3c1990696) (w 0x27b218dc48d078e 0x197438c827d0af2 0x143426786df0db6 0xcae09f8caa864b)))) (q (q (q (w 0x47608e82ef0245 0xc62091c3830679 0x2652177c2d7026e 0x2d4c1e9433d891e) (w 0x13342bd850286df 0x16944fa87170d6e 0xdee02a87e886eb 0x21dc37b857515d9)) (q (w 0xdba1bfc50d0aaa 0x1bac323819914fe 0x10c42a5436f87a6 0x1ed21c9c7c3082a) (w 0x22fa1c9c3930856 0x219c55f85770e06 0x1b24363889310de 0x2cac258823b046a))) (q (q (w 0x14ec5d984911332 0xfa457e43bd87aa 0x191c3728948877f 0xf7622a85a287a7) (w 0x1c92201c9390955 0xf4e2ec872b07a6 0x2aa11cc2390ab9 0x21bc51c426f84de)) (q (w 0x2c32216c53b11d6 0x1cc1d14461953a 0x154c5538b4480e7 0x2702266c85517a6) (w 0x5040af44cf865e 0x12441e384aa82bf 0x14ce18e840a89eb 0x15144208acb0d25))))) (q (q (q (q (w 0x11bc569454b891e 0x38607083548a9b 0x120a1aac2fb1719 0x245c4ae44838b4a) (w 0x224c369865d016e 0xe741a045698d92 0xe34328402d805a 0x16f424a839d97b6)) (q (w 0x2f3457c85d90b76 0x194c32e886f0e3a 0x123c0ac45818b4a 0xadc0ff822082b3) (w 0xade09c8bce8443 0xcdc1fb8aa90a95 0x2c0c2688841083e 0x1c9442a89190dca))) (q (q (w 0xd2c262848f0e46 0xcdc00c459786fa 0x2c0c01d83f70a96 0x299c4208b89083e) (w 0x2154247834b0b2e 0x1b9448f89190e46 0xc7c2b784c50e4a 0x11a200cc7250dca)) (q (w 0x1bb428c446980ca 0x5434b451983b2 0x1e744b888128a97 0x265c05b84e68adf) (w 0x201c012881489cf 0xdb41b8849e8b2f 0xdc606784b286db 0x62414482690029)))) (q (q (q (w 0x7cc2dd4015851e 0xd72259c2d50622 0xec41d5851b066e 0x17da1d8c4fd0ca2) (w 0x22fc1d883ab174e 0x107c20c83f707f2 0x192c5f886f115f2 0x21bc42b864d0c9e)) (q (w 0xfde44189048763 0x26e2117c0d9045d 0x524112451b8296 0x168e2cd8ab8844b) (w 0x79a234c4f308d1 0x120415c41e79302 0x147e27d851e8573 0x139a28cc4fb0a31))) (q (q (w 0x151452f44e785ba 0xd4e0a083528b67 0xc6a05ec39b0179 0xccc150431b868e) (w 0xd1e09d89f68543 0x2f7a006c31f0019 0x13f430c8a2b0b62 0x242a544fd8a8e)) (q (w 0x7960ed81e48a97 0xf4a2d8c3cd1741 0x48c1b045bb85f6 0x4fc085412386c6) (w 0x17961f88b6c8217 0x295a038c83700e1 0xc722f8c23d00aa 0x234a2f9c493092a))))))) (q (q (q (q (q (q (w 0x9b44fe43a7874e 0x300411b83108bef 0x23142a38651154a 0x17e62478c070f5a) (w 0x244a304c433107d 0x2294411460f847a 0x185e3d5834b0c12 0x1ac42a284470999)) (q (w 0x131442081a3143e 0xfc43fb84ed105a 0x123c2a787ab107e 0xe4a0d1c6091046) (w 0x20fc30b87d90ada 0x185c06887d8899b 0x2a9416684f88adb 0x19ec18d847914e6))) (q (q (w 0x1ca442b86c70d72 0x1ac444984cf12a6 0xc6e1f8848f109a 0x1e0c5ed82570741) (w 0x17e21d0c8370622 0x1fdc41b83a10616 0x185c3ec883f07e2 0x182441187ab099a)) (q (w 0x85c11b8aa48617 0x1fdc41b86510616 0x1824411848f0f56 0xbcc03b81788617) (w 0x298c462832d14d6 0x5e426185b28743 0xc2c607832d14d6 0x4ec3a48b3b0742)))) (q (q (q (w 0x133c3b1813f0636 0x224c4da872912ba 0x1ad44a9867b0cba 0x123c42686b90d62) (w 0x208c1f887f7106e 0x1eac26682730c12 0x20fc30b87d90ada 0x1b402180928617)) (q (w 0x328c0d68045049a 0x164c03b82a91666 0x297405e40458b32 0xd041cd836d0c16) (w 0x11659d804502f2 0xec01a89db18b9 0x29ac0b583a7185a 0x1d8c3a48045105a))) (q (q (w 0x1e4409a81390276 0x208c1f88405082a 0x185c3ec883f0c12 0x15b43d584cd04e6) (w 0x113c2af40938616 0x1a5413687830552 0x2cec074804d00b2 0x1d2405b87630296)) (q (w 0x29ac0b580a9074e 0x2c6a054c599105a 0x208c3a48bfd00aa 0x1120bcc7ab0c12) (w 0x101420a87910296 0x15b4054817904e6 0x1eac30b87d9099a 0x123c04983f1107e))))) (q (q (q (q (w 0x1d8a049c6091046 0x18244118093122a 0x208a049c1a3099a 0x24c41e8609086e) (w 0x394271407180e2 0x2a6218883e8127 0xc720bcc14506e1 0x104420683f307ea)) (q (w 0x205c215883e8347 0x2a6054880900e2 0xa2c161816311fd 0x133a185c50d0512) (w 0x21ac190431b87ea 0x113422f869e86db 0x15ec581836c8743 0xf5c199837a86db))) (q (q (w 0x2dea1bdc13b101a 0x117c281436786ce 0x93424b43f38a2a 0x1cac33d8354881b) (w 0x19e444d8158889f 0x117436741598ce2 0x29e224bc13905ae 0x59c2be857f1192)) (q (w 0x113e2278a00899b 0x10cc3db860d0725 0x15dc49b43938696 0xbec3e244f98d92) (w 0x145644985328a07 0x1ed421883930f65 0x1b242d843938856 0xd2430345338efe)))) (q (q (q (w 0x1b4389455f878e 0x16ce09d8b108adb 0x212c259849309f9 0x16e227ec5450b4a) (w 0xe1e22c84ab070e 0x1f0211cc5130471 0xf0402343938726 0xf2c1178846808f)) (q (w 0x16e619089868783 0xad22fcc25101d1 0xad62d6825f05fe 0x27ca17fc58709c5) (w 0x3294561460788de 0x212c2ec83b3117e 0x22fc11a8ac28c13 0x25742bb893a8c17))) (q (q (w 0x12c4364889305ba 0x64425461788aa 0x205c03888088c37 0xf7624783dc8c3b) (w 0x10602180410545 0x213c26c820b0131 0x11e460083ae8133 0xcfe19f80088417)) (q (w 0x202a1d7c57913a5 0x2b5c0eb4579804a 0xaac1ad868e8c53 0x193a318c0550276) (w 0xebc13f463785aa 0x1d4c0128754875f 0xb1417b841a8c93 0x15ec1d3441b84b6)))))) (q (q (q (q (q (w 0x13c1b6443f887e 0xccc4da86db06ca 0xccc0b5843e86db 0x12fe25f8392887f) (w 0x1c232ac25912c5 0x107a32fc02517ba 0x100a1a6c0c3069a 0x7a2201c4490b4e)) (q (w 0x224c2dc41e98c8e 0x143c2a080510072 0x269459587e90d92 0xccc1ea8b93134e) (w 0x32028c2410276 0x1acc140800d8076 0xbec323865d172e 0x494439450f84b2))) (q (q (w 0x2f72092c06501d2 0xb4444982531866 0x15c450088710e46 0x94e22a83f10522) (w 0x1c74323800d172d 0xb4417d8bbf120a 0xa6400682968b73 0x198e323800d84b2)) (q (w 0xe4a2bcc5790ff9 0xdb438c42898512 0xe641bf82030766 0x1154286833302b6) (w 0x203c409880d07aa 0x1c3c14c415b8f3a 0x1fac1618bc88407 0x10fc3fd429988aa)))) (q (q (q (w 0xdfe16b875486db 0x11ac1ccc00f0a95 0xe62235c47711d2 0x14341ba43998026) (w 0x152e2a08bb286eb 0x11541bac33306e9 0x11242d388608cd3 0x15fc48444498912)) (q (w 0x19f644981a28cdf 0x1a2623884810731 0x2df2345c2c512d1 0xb444b783090a16) (w 0x7bc56e80ee8613 0x1994466885d0df6 0x25a2077c50d0cc2 0xaf20f7c25905f6))) (q (q (w 0x34459d42bd8332 0x8040c346958282 0x1cac3758c20830f 0x1434288801a8d2f) (w 0x1a86323894a8d37 0x135a185c30b0725 0x2cdc3ce46a5891a 0x1eac218879b0856)) (q (w 0x1aae0aa80108d4f 0xe4a32bc2d10cad 0x1c744c5426984d2 0x18b408a46af8d5a) (w 0xe4a357c4630d5e 0x9cc138417782ee 0xa1e143839284e3 0xe4a145c28b0725))))) (q (q (q (q (w 0x211c1c941838306 0xa3e14783928d77 0xe4a35ec8490725 0x9941c9417d82fa) (w 0x99e133839284cb 0xe4a16fc2df0725 0x6241c9417f82fe 0x63e139818e8313)) (q (w 0xe4a174c2e90725 0x264c1c942e785ce 0x138e27183928d87 0xe4a2b1c5630725) (w 0x25041c942e585ca 0x1b3e50983928d8b 0xe4a36bc9b30725 0x24c41c946d98dfa))) (q (q (w 0x1ba652783928dcb 0xe4a377ca470725 0x1fac1c944438886 0xac615883928de3) (w 0xe4a37ecaff0725 0x1f741c947039162 0x180630083928e0b 0xe4a383cbcb0725)) (q (w 0x19ac1c9470d8e42 0xf2e1e583928cd7 0xe4a387c8df0725 0x23041c945318a62) (w 0x1c7e65083928e27 0xe4a2acc5590725 0x2f641c947218e62 0x1cc652283928e5f)))) (q (q (q (w 0xe4a399c99f0725 0x16541c944d589aa 0x15862b083928b2b 0xa320fac1f50725) (w 0x2e2c1c9428d84e6 0x476139811c8e6b 0xe4a39bccbf0725 0x9cc0224015802a)) (q (w 0x9ce3a58392808b 0xe4a049c0930725 0x11cc1c943c18782 0xbfe17f839288e7) (w 0x3a214cc2990725 0xfa404e4393845e 0xa36146887a8e83 0x1dea314c67b0c51))) (q (q (w 0x2ecc18984b11886 0x21cc03f89028e8b 0x1d540928b870d12 0x19411681350272) (w 0x2ecc2488744824b 0x1cf411a879d024a 0x70c5eb8bad0aaa 0x203c33886c70dea)) (q (w 0x4961ea854f0fbe 0x70e13382df050d 0xc9216fc2c90c6d 0xada16dc2db02de) (w 0x21741d743258aee 0x10cc40343af919a 0xa5c2be8a788c6f 0x94038474591d6)))))))) (q (q (q (q (q (q (w 0xc2e22a830a80e3 0x112e46688930895 0x2ba3a4c199177d 0x1f2c2cc84a10b6a) (w 0x30c440640af8e92 0x1cf438b80450d6e 0x1d541a385bd027e 0x2a0406884e708aa)) (q (w 0xb443bc80af0c76 0x1d243e584a10b4a 0x8fc62040458f3a 0x20342768813015f) (w 0x1c6435b86fb1862 0xb4422a85bd0e2e 0x10c43fd44e78b4a 0x1e7402284e70e33))) (q (q (w 0x1b9c6224045902a 0x1d2e33283d309cf 0x1d3e17d86b30a76 0x158a2ddc1990b75) (w 0x20522b1c70d04aa 0x11a439e470d8866 0x2efc18481910276 0xbec386880b04b2)) (q (w 0x158c40a84f30b4a 0xa2a184c5b5102a 0x16e432b446982fe 0x18ec22a84690ac7) (w 0x1c3440583090b26 0x11542b14309902a 0x5f443980e888d3 0x194127814503aa)))) (q (q (q (w 0xa643648b930e7a 0x1fec22a84690666 0x13cc386880b0862 0xfdc18a4563902a) (w 0x1cf4239813b06fe 0xc56116824f048a 0x17b418485631019 0x1c62184c5b50e1a)) (q (w 0x1c34405881508d2 0x15ac497839688e7 0x176439e853900ca 0xc5436487231726) (w 0xccc409829909e6 0x1ccc22a880d06ea 0xc242398a810ff6 0x16d440a82fb0b4a))) (q (q (w 0x2dba14cc70d1016 0x32a414d8163009a 0x4fc4c384f509a2 0x1ab436986df0cc2) (w 0x198c00687550d1e 0xa4440780b70172 0x202c19984c505f6 0x23444c2429b8e1a)) (q (w 0xa6e12c829b04fe 0x154c14681e90dbd 0x1d54171850b193a 0x111422b85cf0b96) (w 0x160c27985e10ef2 0x11840d141e9901a 0x1b8c1d288e5001a 0x180c2b986dd0cc2))))) (q (q (q (q (w 0x142c29384710aa6 0xb3c2e685cf0eaa 0x9640f4829b0586 0x160c27985e1101e) (w 0x22dc17d870d1016 0x14a44068333098a 0x15420f4c815080a 0x2e4c258873d078a)) (q (w 0xa840b1872e851b 0x1c0c372828d0d92 0x16543aa84570272 0x22dc294880d03d2) (w 0x2054386880b0ef2 0xbec1de41e9880a 0x1f7c4078139051b 0x1cf409a83708537))) (q (q (w 0x5fc4068051051a 0x1cc417486bd0d32 0x203c14d87550ac2 0x202c0f488130fbe) (w 0x4fc2ac40518e1a 0x14422284570eaa 0x1460f4870d1016 0x2afc006833b117d)) (q (w 0x67c42d886f0b0a 0xbec29d874f024a 0x111c22987df101e 0x7a4409870d1016) (w 0x2d1c34c42e380a2 0x2e5c1a280bf041a 0x1cf442d842d1896 0x1d3c10c81250322)))) (q (q (q (w 0xa6c3aa82fb0a76 0x7a440982e300a2 0xa6440b870d1016 0x90409d815680a3) (w 0x2054028863a824b 0x15ec5938c6480a3 0x1bec089895d0876 0xcbc316889311d6)) (q (w 0x1b2436386cd0666 0x12c430b88dd0da6 0x4e422b87df07aa 0xa0a089c0b7059e) (w 0x93c40b81d502c6 0x44c40988b709e6 0x7a622b82cf016e 0x1a540a580650725))) (q (q (w 0x18ec03281e90eaa 0x202c02887cb0b32 0xe4a0f4c8150e1a 0x83602887cb027e) (w 0xaa40d2894d13ad 0x83412a80e704da 0x1de42228455102e 0x18ec2cc870d1016)) (q (w 0x1443e5822f102a 0x90429d8b2a81cf 0x4ec40a8bfb1026 0x202c0f4873d07ae) (w 0x39c02887cb0e1a 0xb442d2893a841b 0x4ec073820d102e 0x202c0f4873d07ae)))))) (q (q (q (q (q (w 0x3445a340e78e1a 0x39e02887cb01ce 0x204c45b8617102d 0xf5c07387550226) (w 0x18ec0f4873d0276 0x1f2c2cc870d1016 0x138a073c81500a2 0x39c1398113845e)) (q (w 0x205402887cb0b32 0x39e36d8c9680a3 0x2e4a0f4ca810a51 0xbbc33c889b08ba) (w 0x1cf411e813f0eaa 0x202c028879d028a 0x115c1bd420d8e1a 0x202c117c8150c76))) (q (q (w 0x1cf409f87550e1a 0x906028879d028a 0x19dc37d853b1759 0x1d54167829f04ab) (w 0xf5c028879d027e 0x1c3440581450e7a 0x205c12081e91026 0x1e72139c815041a)) (q (w 0x1f2a12ac81304aa 0x15bc0b181990d86 0x147a0dec79d037a 0x23c2ae838f0436) (w 0x190430a87010122 0xabc16181bd0c8a 0x9545c6831909fe 0x9cc409879d047a)))) (q (q (q (w 0xf5c12084c703d2 0x1c34405881500aa 0x1d5409a80510f3a 0x205c0a2873d027e) (w 0x2c1c151408f841a 0x34438082f30c82 0x15429d8bad024a 0x202c1eb80510f3a)) (q (w 0xccc31840918e1a 0x10c4406863b06da 0x202c04888131672 0x1664028879d0e1a) (w 0x19043ae4091902a 0x2c413b86df059a 0x106c1998c310172 0x20345fa863b06da))) (q (q (w 0x1f7c4078b390862 0x20542cc80510f3a 0xbcc2fb85f8824b 0x204c29d815701a2) (w 0x202c048873d024a 0x24640a808f0e1a 0x2a7c53185b10ca1 0x23ac472889b0416)) (q (w 0x1b7c36a86dd0cf6 0x18ec26283331862 0x8fc4098b39101a 0x202c3ef880f0122) (w 0x1664028879d0e1a 0x315c34c4091902a 0x1443bc83711466 0x1cf434a80d1011e))))) (q (q (w 0x24409c813b0eaa 0x2b1a048c70d1016 0x11c408c822d1582 0x170c3aa8311052a) (w 0x18ec03c8c590586 0x7c440687730862 0x19c42f083550e7a 0x233444986430dce)) (q (w 0x1984332885b1026 0x66417d86b30e9e 0x202c40a80910f96 0x144047879d0e1a) (w 0xf3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287759922768338584462920419164164),(2,1139536064345866327),(3,163),(4,119860593524869),(6,93694924242954495960981525),(7,119860593524871),(8,14647097636781151133702),(9,119860593524883),(10,1031427677754368052),(12,1724947383538425943),(13,99143871148965503710101574),(16,4169401036213244305413),(18,16979255381),(22,14228693133),(24,761166616981053492),(27,11363748326797423681556),(32,104465886683271),(34,7895963137011073335349),(35,1630351),(36,136354475966551),(37,7305658333200229924999),(40,14362681430),(52,14315015698960621871108),(56,8322211925),(57,71334740861516989099909253),(59,124807321936022),(60,139102582915125),(64,837764099563708551),(66,8301967182757513920662),(67,1842034377115516977),(68,1117016417478754461),(70,136903426236500),(71,14362615894),(73,135252212260916),(74,623994625845600194305648066696),(76,70126147164342885387837594),(81,563003285574426679),(82,1270064574820999191),(83,124824616366432827151122451),(84,2064508),(87,202317723607081),(90,4169459609948381380646),(93,1918587496001439842308),(94,8892375591354717569198),(99,93702007797182400056147986),(101,34156213174251582665654304),(109,115461003124883),(110,136353871487108),(112,9076798001593970188423),(115,233652999454756),(117,762656296790729732232317198356),(118,1139540462862303411),(119,1000349550337257283003001471029),(125,8191174121176740053134),(127,67103426624814250410000526),(130,959364587702108307),(131,1441185968840482837),(133,999919526551462038),(135,454914145738465302),(136,34156213124710336557350944),(137,1107986122506158132),(142,76170443977821177584386101),(144,8117414171977224265868),(145,99143871148965503038455812),(148,196820165476439),(153,1396163716931960851),(161,14094924823110485524518),(168,421967749017621098016838501415330152333316),(169,454911394811650089),(170,391858251249369095),(171,4169459609947844509728),(172,1445708812538994720),(173,594280135524663702825611214933),(174,14021056788619625930829),(175,67103315912816914985099409),(176,414379000178802756),(179,391843407506776086),(184,14020088513048997437500),(185,10773132750418941878293),(186,10773348923201055662084),(187,95119098552372),(188,1187975),(190,92919806599220),(191,125905424130100),(193,95118292983860),(194,3468267142023198539796),(195,8560320682279919001733),(196,125905155432500),(197,554002134573219925),(198,1026915284316102788),(199,1026915284114505781),(201,2150098843603716459575852614696964),(202,262463237744544753136515039236),(203,12987070831177568526416),(209,102762605791365006471888902),(213,1860091111990345815),(214,95668787273862),(215,100067236438150),(223,227052842532902),(225,102815344336948),(226,4612109404625277739030),(235,14906410425567597207584),(236,1751958533056086060),(238,1391667816772050980),(240,136354543165644),(241,454896551404675113),(242,138551150108828),(243,68727060488245),(244,1139547611097505878),(245,102266259734690),(247,270246217769025556),(250,16980074548),(253,62128246087728),(254,1153054011328667813),(257,122112945239815046994165782),(258,117112082825309),(259,7637744768020833730696),(260,8191345249716041629846),(263,626470504595802700874704461969),(266,34155733378734739530481672),(267,210013029539887),(268,508960090381336593),(270,8191286718314249896081),(271,16644743264),(272,105016045478050),(274,1013423728363749521),(275,67102135271651103980306574),(277,7584071767),(279,68916667361393856252977169),(284,13577366650331427348521),(296,963850594338021462),(297,4612122915425703354396),(305,262462330902642123870004674578),(306,12282388532),(307,12550823988),(308,12013690932),(311,945858736420995219),(312,837769598262722613),(314,4543789646985258791548578461524104),(317,11363464595622852853780),(321,37782326446705681499455508),(323,103366039732276),(324,12617924660),(325,11946721332),(326,279806488991798457999376703520),(327,12617809972),(334,2287643989510319243286),(335,1441205211099373585),(336,1878056576125411364),(337,104465886920854),(338,74355948493304298996482135),(341,1477234008655208465),(342,5111692163522885444535043300098184),(344,1139542110049198132),(345,1387141674538803220),(346,1878034033922203674),(347,563017030140936221),(348,77380587431177754084917405),(350,1333127615799959588),(351,8191174119527472611470),(352,1819512527667970077),(364,15348082927576656674823),(365,563012082606710829),(367,1842040974185308206),(368,1544773159256252454),(370,851275997957562420),(371,139100905906228),(372,139100905775156),(374,1116972981668618372),(380,122113314174696520581120029),(383,116010758881332),(387,1842008532686258180),(389,53801811167831715402653748),(397,1531277205324800019),(398,32039855016569794759639046),(399,67),(400,32039670540121858879045636),(401,1139547611433148648),(402,563003286044172317),(403,1531279404348096532),(404,950348591616016516),(405,122060555919507),(412,3468267142023198670868),(413,508936998019768340),(414,4612122918174616682528),(415,1031444175261311109),(416,116561924366468),(417,125358017388676),(419,436899745416683537),(422,1540282755446136839),(425,67102135271651103778979985),(426,1441205210763829265),(427,37783101106373986005458964),(429,130868175544350745624223752),(435,7261382442178179894061879114809388),(436,243207025671061508),(437,15053020595190753755202),(439,495451488509157417),(441,309517049676330112222436499502),(442,563012082607030357),(444,227055460081726),(446,68726859505751),(447,963856090553565245),(450,2292174757216165572668443964325932),(451,114860939934234693262360653),(452,136900472733736),(453,13429734148748914237484),(456,126034501605920164077404172),(458,202326246514785),(460,131956026753228),(462,269902968529932452162961924140),(463,1080994217999442092),(464,20771459326487225480858085001590751248),(467,30528513261094473681895444),(468,180326282944580),(470,436896996302168086),(471,15385147566804842225684),(472,4605550354733372429246883586282656626857328684),(474,3099179116718851145732),(475,1535765960001511462),(479,8892253977669620867212),(480,9076829513045653504052),(481,3099179116718851170310),(485,125906363392052),(487,77379554490089513927573649),(489,549499631839928358),(493,3210102798083458146326),(494,4612122915425703165972),(495,1540282755446136851),(496,9335043388883439165585),(502,37783433323425292444385340),(505,4612235513112969232461),(507,176480005619772),(510,1387154318989631524),(511,139102919516317),(513,4612122919274396909628),(518,1085469776657268881),(531,1022564769722616542641665515526),(539,7584096343),(540,14295564328),(542,1396146124410396694),(543,454910295165706260),(544,876630),(545,118208037281844),(548,4612172460519565484112),(549,15384998935372755279892),(551,4612122915423689973777),(552,2535563671855190644012429787316228),(557,1585320400316006429),(563,12101573072442370629639),(564,4612122914875947540533),(565,1080987620459790493),(570,162730472669201),(572,175925014896672),(577,4612122919271846379549),(578,4612122919274463871008),(587,563003285104361501),(589,136354408882380),(601,14020966716627682312237),(602,4612068869479382556701),(603,227056735207462),(604,1711498158918287413),(605,1121496924207546530),(606,563012080526409766),(607,16510279732),(612,1612350795784314959),(614,391851654179528726),(615,1531277205324841037),(617,53332152868905),(618,139102516387892),(619,1585320401457242144),(624,8892267488468502978696),(625,135252212367412),(627,233654476193830),(634,193520556802127),(635,549499634457174063),(636,1589839394113216572),(638,520014601475674347708373788524727341957182),(639,1441176622521909277),(640,4888615376302194322883018631553160),(641,1441205211099488285),(642,3099219652963989602310),(643,77380144848956864553672879),(644,68727060865111),(647,15975267724133361164324),(650,8458027275819689715325074676006918),(652,37480832969673354212917292),(653,990895282651799685),(654,391858251719172103),(655,37480722248663321169739820),(660,1139547611097506004),(664,860285397040857140),(665,4612140935321771155488),(666,10921193150042557693988),(667,549700692219197857197966205078),(677,34155733495845924578508832),(678,986405427121201292),(681,195720318328917),(683,14647106643980540108804),(687,436899746691973152),(688,139098758209588),(692,13023838211936069525533),(694,72845455256526777952116878),(695,89469366052500624518725640),(696,1491011),(700,1139533865390080096),(704,765084727268989092659156451372),(706,1720437186572705854),(714,139104798089268),(715,139104865665236),(718,72845344589573134576918664),(719,423371354012958752),(721,968378385771675814),(724,262463237929012193873610555396),(727,89462503116037843205660678),(728,1585320400853245984),(729,193520556818449),(733,67077591719977),(735,37783433323425291303231529),(738,227056735150142),(745,76473708756679523212951740),(746,3099179117818564100100),(751,732915817959602118987337768996),(753,11363757328498919055401),(754,391859901388996628),(755,3984951637365066612804),(757,277331515939669825596911108140),(760,62128245776401),(761,32040039493021579400593414),(762,1769950938648330244),(763,136901949841555),(765,124826092160020613624643610),(766,1823994134176776196),(767,3318039),(768,945840594210676788),(769,15385071001765033975876),(770,15385147558008749203476),(771,986405429000274077),(772,4259612494375747470105333765986047986839797804),(773,18112881625602677411431079099358388268),(774,563003285574426694),(775,2287580933617575141384),(777,1121496924475981986),(780,14352044320389790793794),(781,4612140935322375217214),(782,138552828133500),(783,3186967),(784,243207025469734916),(785,115456917202138919411925036),(786,1153060608666992819),(787,3350807),(788,8782563164870165105533010263318560),(789,3350811),(790,3547421),(792,29318960121565953266982929),(794,3252517),(795,15101231188),(796,3252519),(797,16710811732),(800,3547433),(801,3481897),(803,3547447),(804,1139528367697264668),(805,1783483730447679532),(806,1819512527466643500),(807,1842030525603495980),(808,14942340130748496445506),(810,1387177408398270484),(811,563000536660877332),(814,3547445),(815,1531277205459083284),(820,563012082607071317),(821,1153060607525888052),(822,1878068121400131634),(823,170429872791590),(829,3547457),(830,126034427818946618084982790),(832,11990861078954968186946),(836,1139542661952815261),(837,2287662006658413101076),(838,180876240011302),(840,954843394345042004),(841,14610298737421724516418),(843,237502095474750),(844,963850593599782998),(845,812186593374793230411278975046),(846,1008886589873487968),(847,2271892347914856037619194541916176),(848,1950092727203307558),(850,1585320400987480096),(851,1135044006570106920),(853,8052332039909248044581665070530581),(855,37782068079683264107937804),(857,170427993727014),(859,3449189),(861,1107989974219931700),(864,1531279404482338836),(865,103366375276596),(866,12282265652),(871,1153060604707446836),(872,15385039458423552778281),(875,11946795060),(876,1135012121404473396),(877,3481957),(880,3726634162790852771848),(882,1139514621251829812),(883,3481959),(884,125906027847732),(887,15235055668),(888,126037453125510951858634804),(889,51177427936563469212387987540404125700),(893,3481969),(894,801736402056486964),(897,16577429556),(898,68916889132195394822053940),(899,959351393092788276),(900,136354073264332),(901,136351724003460),(902,15101247574),(903,139100503121972),(905,12617670708),(906,68727060865094),(911,1031427681043161140),(912,783716505988866100),(918,10804756496),(919,16577232948),(920,139099228053556),(922,11945877556),(923,135252212465716),(924,623994323909329235074583462020),(928,72845344589573133771571336),(929,11363649245956354228265),(930,124833028171822224678133798),(932,563003283426680873),(933,1400679961412952102),(934,4169401061505434837074),(935,62126098391078),(955,1013422626637562001),(965,563017030140674077),(971,136355080077353),(972,210013029621815),(984,2213848007116409045024),(994,1441205211233746973),(995,7047444454062500708488),(1001,563012079989522480),(1010,1477242806694608904),(1014,196819964026950),(1016,15384967400829514850324),(1018,136349240836228),(1025,1387177408666705956),(1032,210014908981327),(1038,1531292599561445461),(1043,22951977047),(1050,479138177930515798609600180125229056884768),(1056,188022797295698),(1057,1540284404713799759),(1061,210015110283326),(1066,3416421),(1067,3383639),(1068,262463237744567271133242507268),(1069,3383607),(1070,3416445),(1071,3121505),(1073,4612172460519766794272),(1075,210014909112382),(1076,117110270566547),(1079,3383679),(1081,10134519894),(1082,3121521),(1091,3137889),(1092,25636487227),(1095,1585329197751713884),(1097,3416405),(1100,29319919527919614859722784),(1101,3514721),(1102,2892097),(1103,1445708813008764960),(1105,3449173),(1108,210014908956727),(1110,2629943),(1111,855770251199168654),(1113,999885439275024526),(1116,3137905),(1117,3023207),(1119,262470492037476332793191841836),(1122,210013231210558),(1126,3416373),(1134,29319845709414273399390228),(1138,3514709),(1139,1391659019605147668),(1141,3383655),(1142,2941285),(1144,116010759012502),(1145,123314344747336099095494722),(1146,4169459609949992108080),(1150,270246217567748128),(1152,1711436584387518493),(1154,208915598639164),(1155,4612122900580283072550),(1156,170427993702438),(1158,1603336997244936233),(1164,3449175),(1165,562997787882020919),(1166,1724930340168548422),(1167,3449161),(1169,3579082725450534092808),(1170,3579091732649788833800),(1171,4501428926438655279142),(1177,3449129),(1181,37783433305410893599178784),(1182,1387141674270367780),(1189,1396149973036736550),(1190,1139514621251829917),(1191,13134536681430517702697),(1192,4501442454832206561312),(1193,3514711),(1195,10920927384338698674214),(1199,194067963543584),(1200,1531274456545656883),(1202,1540282755446382662),(1205,37783433305411993916112928),(1209,4169401048307872350216),(1212,14020088513050473570349),(1215,2951794330158475034632),(1218,1531279404817883156),(1219,1531279404817883218),(1220,1657386792527724585),(1224,15385147574503235821645),(1228,436899197338763296),(1232,15385147558010427047996),(1240,1441214007326769193),(1242,3481929),(1245,1878051627853185044),(1246,209465354625086),(1256,563000534983172128),(1257,1711436586065690677),(1258,10920927384338228887560),(1259,990895282853224595),(1260,62870636653085369849487502),(1262,945853788819996819),(1265,3579082725449997352992),(1268,12282232968),(1269,936835043887792261),(1272,76473745654672370307825840),(1278,136901949841586),(1279,210015110283319),(1280,1720443783642538039),(1281,163282174902280),(1284,4612194984565083340848),(1286,4612235505416387600413),(1288,1860047125082587158),(1294,1720550987703746607),(1299,9150287690828062826578),(1301,4095582550115855319084),(1302,227055460081702),(1307,414379000178327572),(1312,131955757547591),(1318,1711436586065502237),(1321,495447640218402848),(1329,1531277205727518788),(1330,72846082459336082153635976),(1331,196819360079910),(1332,210015110414398),(1334,125355601207437),(1336,1585320401255530525),(1344,1744982),(1346,1603350194404761668),(1348,1711436584052031547),(1350,1860055372158091314),(1351,307042983687519092713074475052),(1356,633901773527669423098173849757),(1357,208915598639163),(1360,195720318328900),(1362,7748142940296344128765738736795692),(1363,1878056575655624781),(1365,16644235396),(1367,175930249535520),(1369,1333088032240345093),(1376,8892262985418631422092),(1377,2271899778577775274351287710793772),(1378,1819512527466668073),(1380,549490835746947104),(1382,1139547059999326365),(1387,14942340134597927993410),(1391,1441220607819104301),(1393,12987070831177568526368),(1394,1585335794821480477),(1395,9297978721614351212598),(1399,1589797059492626440),(1403,4612181467719021535264),(1405,8117490733720645378193),(1408,194072191680574),(1413,170427993702447),(1417,563012083076792400),(1421,3579091736498750619656),(1422,29319919527919614859411478),(1424,4612122919272450531357),(1428,210014304976958),(1429,34156213124709237045723168),(1431,120960977641668),(1433,136901480038575),(1434,454915245585653845),(1436,1139547611433148645),(1437,87970997739653),(1440,188022797295638),(1445,762645420148287538240942415892),(1447,454910297111822356),(1452,1387141674270367764),(1453,15385147561309096288306),(1454,100067437764742),(1455,123705595445384),(1458,1107986124788383891),(1466,3579082718850914066440),(1471,1950091627557437460),(1476,196819964174423),(1479,233650919079944),(1480,9335137996365948010660),(1481,193520556802065),(1482,170427993702422),(1483,170427993726998),(1492,2695489),(1493,126035018141776923609833493),(1494,1657386792661942313),(1495,1711436585126035509),(1496,188022327492630),(1497,4058720597062372016160),(1498,8117490718327281238161),(1499,123155436830816),(1502,108210962374533060286029861),(1506,108209707982415902366040087),(1507,15089819494550180372486),(1512,100617059352726),(1513,1603336999258464292),(1514,67073900716079),(1515,1657386792662081584),(1517,222108462866476),(1520,33551012250549086975377461),(1531,9482747966750479745108),(1532,136905304703060),(1536,1819512527668027438),(1541,262470492037476332790507159556),(1546,562997787881807901),(1548,3984951637364395507720),(1549,2150173130585465956269840052797468),(1550,119687567288493311217205314),(1553,1396149973036736553),(1555,210015110438974),(1557,180325746081860),(1558,3136189716049103593478),(1567,176477925204030),(1569,1842030525804879918),(1571,4612068860683289534512),(1579,945856537599066259),(1582,1477228511097069575),(1583,1711436586065633325),(1589,208915598762037),(1592,210023566155870),(1596,1387137825308483604),(1598,119688268305299409180672066),(1600,1612349144436236329),(1601,89467521238471766490513416),(1604,1878056576125411410),(1605,195720251220053),(1608,7231862353554427674757),(1610,1540278906819895303),(1611,195719848296484),(1612,10805313564),(1613,6494042131851214160008),(1617,105015642783906),(1623,82472499675164),(1624,5534635764444450693141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202c03c8045102d 0x3222022c0510e1a 0x1f1447e86730afe 0x66417d813908ae) (w 0x1f2c3aa82c300f3 0x1e742cc85950e06 0x11440a84310ff6 0x1c34405880d00a2)) (q (w 0x4660b1828a8123 0x1b9436141258542 0xf1404e84e114da 0x24c09286c90962) (w 0x103403c87cb04ca 0x4e422b822f0e7a 0x10c43fd808f0ef2 0x1440fa880d0f3a))) (q (q (w 0x7a4048870d1016 0x242203cc815008a 0x111415082570cc2 0x1c140b182890332) (w 0x1c3c17487310f96 0x1443ce8045011e 0x62c2ec4091901a 0x19445158a8f17b6)) (q (w 0x1b24391845b14e2 0xb0c16982c70de2 0x4e422b80790abe 0x1f7c40780910eaa) (w 0x2034199870d1016 0x205c21887fb03d2 0x1e640a80451026 0x1c3440584550c75)))) (q (q (q (w 0x18ec40a4091902a 0x99421e87ca8127 0x22fa092c79d04ae 0x15fc12f8237099e) (w 0x241c4628811036e 0x21bc451819905f6 0x1c4438b87cb0c82 0x24141088b330e3a)) (q (w 0xa240b182c305ca 0x1f7c3bc880f0516 0x2442d280510f3a 0x1c344058815008a) (w 0x16c418781b68317 0x28ac321889b02c6 0x122c3328667051e 0x242416182d50592))) (q (q (w 0xbec483892707a6 0x95c13287cb0332 0x1f7c04985a50316 0x1c344058079008a) (w 0x23f2049c0510f3a 0x95c13287cb0332 0xdfc028879d008a 0x24c3aa813900f2)) (q (w 0x2f4a0c5c70d1016 0x1c5c35b863b0232 0x24440684c5120a 0xf0208cc815008a) (w 0x20542cc81190db2 0x1e41bf80450b6a 0x1f2a08cc18b0126 0xdfc09c811913a2))))) (q (q (q (q (w 0x1c3440580930eaa 0x94203cc0790122 0x14fc32685fd013e 0x2f5c11c80210e7a) (w 0x1c040d18a9b1726 0xd24449885d1136 0x18fc3228641069e 0x203c026856f12e6)) (q (w 0xf5411f854f0fbe 0x244386880b00f2 0x1443e5879d0332 0x3242010c8150c76) (w 0xd1c4d0873d065a 0x5409282c30cc2 0x21cc00186e90312 0x1d5401080e9017e))) (q (q (w 0x23c31d849702b6 0x1e7411f854f102a 0x202c03c83d500a2 0x5602280910e1a) (w 0xf2c31d830b1019 0x1c344058079102a 0x44c022801504ca 0x205402280150b32)) (q (w 0x1de42cc8736802b 0xa32010c815008a 0x1f2c03c87df101e 0x23e386880b0042) (w 0x23a048c2e90511 0x1c34405813908ae 0xaf40df863c811f 0x1cc4048816304ae)))) (q (q (q (w 0x5440b8079008a 0x843e5879d0332 0x23c31d401580a2 0x5640a80150eaa) (w 0x308a010c4e70cc9 0x412022c1990e96 0x328c151405184d2 0x171c28386e480f3)) (q (w 0x23ac3f68418811f 0x123429e835110ae 0x27e01c83068127 0x19742c0871d12f1) (w 0x1a9c1c441058b4a 0x1ea2089c7a90b6a 0x1e6c038879d0856 0x65a089c1130872))) (q (q (w 0xf242aa411987aa 0x276016809c824b 0x35e02c80d701d1 0x56e19783cd06b9) (w 0x22220c5c1910b45 0x65e56185eb0766 0x7ba0decc1500e1 0x37c21041bf859e)) (q (w 0x252a06fc59b0802 0x68a0f4c301033a 0x94c03841f18022 0xea42d9805683eb) (w 0x442fa86930c22 0x114c1ae80390162 0xe61ea8a630fca 0x205202bc499079d)))))) (q (q (q (q (q (w 0x10bc2cb420b9682 0x8466458824841b 0x127c3fa83bb13d5 0x4ac09880f501e2) (w 0x1603280048437 0x261419980e70d51 0x17341cf85ce81cf 0x8e60518070845f)) (q (w 0x44c030805b0fe9 0x188c2478c1a80b7 0x16945c48c5f0a8a 0x23ac437814280c3) (w 0x1c7c08941438a76 0x5c62d381708483 0x27a128c0550c1d 0x27e1b2835d002e))) (q (q (w 0x2052129cae70f91 0x55422842558456 0x169442e8991120a 0x2e412c83f105a2) (w 0x22c1af41558162 0x1a4c18e813d07a2 0x155c24984170c5e 0xc445cb8c951152)) (q (w 0x1a1c35887230626 0x2c40aa86730cc2 0x28341f882d10172 0x22e48d80a30b4a) (w 0x103c4e984b30715 0x19cc38e86ed064e 0x233432e861911ca 0xd5c226845f0cb6)))) (q (q (q (w 0x246c045865716b2 0x22e1f882d10b4a 0x28e39d80250e79 0x178426c858b0b99) (w 0x1c0209ec52109da 0x8fc5d681110c52 0x55601f83608223 0x44a139c1450439)) (q (w 0x5fc08941d583aa 0x9de134828a82ff 0xa22146c3e30e11 0x23440342958b1e) (w 0x17602e81128533 0x44a14dc19912fd 0x35c3fa41d183a2 0xabe0698b3b0886))) (q (q (w 0xc6417b82370c9d 0xb4e23c8c430626 0x1d1a00fc01f0ba9 0xaa42cc8761026e) (w 0x34413280590086 0xb56068813501d2 0x3e438986d705e1 0x10bc3fa85970c02)) (q (w 0x3e602f84330852 0x1b5c0b18ca31905 0x1d1a171c2650d8a 0x10cc3b0813701f2) (w 0x34416a89e905fe 0x328a07cc13504ca 0x4de13280410dae 0x9c651872f0d75))))) (q (q (q (q (w 0x315c09b87f50306 0x3442198b5f05fe 0x138a07cc0f9000e 0x34441081838b32) (w 0x4e43b042d581f2 0xbbe06882d50306 0x4dc182807d0435 0x99421286fd0e8e)) (q (w 0x3a409d80f9000e 0x34416a8183026a 0xabc21a413785de 0x60c17781370e8e) (w 0x3e409a82d50276 0x52c06b40f981a2 0x4de0a58b3a81af 0x1c20c1c60d00e1))) (q (q (w 0x17c648421b87ba 0x15e0a48056855f 0x1c20a4ca0d00e1 0x264403842d595c6) (w 0x83e175820e85df 0x13da178c2d10e69 0x13ec56143018a8e 0xc2e48d80708613)) (q (w 0xe8218ac2d1075d 0x169450e431988aa 0x23e2e4808e864f 0x182a0a8c16902a1) (w 0x8f431841f383e6 0x154c2db8baa868f 0x44c01884c5021e 0x1ad437389b5177a)))) (q (q (q (w 0x325c2f284c70422 0xfc45d886b110aa 0x44a018c33300e2 0x924089410f89e6) (w 0x92612581128423 0x44a0bbc1770225 0x13bc089424b89e2 0x93e127811286af)) (q (w 0x44a122c2450225 0x19408942438486 0x18e031811280cb 0x44a0bec17d0225) (w 0x69408941c7838e 0x69e0d38112834b 0x44a0bdc17b0225 0x72408941818302))) (q (q (w 0x7060e081128393 0x44a0d4c1a90225 0x72c08941cd839a 0x74e0e981128397) (w 0x6b2089c1cf0225 0x6c40c641ad8362 0x19e0d88066831b 0x136a0d8c4fb0c11)) (q (w 0x23b45e941cf82fe 0x21621b2c4c514ce 0x994144436d809e 0xdee1a5818286e3) (w 0x10c4348842b0d32 0xdfe3fa84330d3a 0x1b441d382d91859 0x5ac19983f10062))))))) (q (q (q (q (q (q (w 0x29920f1c2d103c6 0x6a41bf414f829e 0xe26127874085b3 0x12c4257849111e5) (w 0x92412281ea8717 0x85611f8214871f 0x52c28d80dd01d1 0x111416183470e8e)) (q (w 0xccc41082a10da2 0x10fc05b876102d6 0x27541b689568727 0xb14166863f032a) (w 0x10fc05c88330162 0x13c0aa81b886db 0x261a0aac6870c7e 0x1b6c354865907fa))) (q (q (w 0x2f1c1a488f3121a 0xccc0b58155087e 0xe5e18f883306da 0x197436d894f04f9) (w 0x23cc20586ad0d52 0xd740ad83c70642 0xdb40aa8bc7072e 0xccc419831f0d0e)) (q (w 0x55621f80b902d6 0xdfa0adc455175d 0x18c02e81c716ca 0x3c004837e838f) (w 0x14f409240098026 0x6a438582a2801f 0x49602e837e8027 0x35606a80cd06fd)))) (q (q (q (w 0x54207bc0f704dd 0x4cc58582bd05ea 0x196442d8643052e 0x4ce0cc82590ca6) (w 0xa3a0a8c17d0d89 0x1b843fe426f82fa 0x9b415484310322 0x174031869d019a)) (q (w 0xa5e2cc834b009a 0xaf60ea8b5d03a1 0x3440678bb70302 0x39401888190496) (w 0x33e21887fd017e 0x396087824903a9 0x13640e7839b0e71 0x118c1ba88190496))) (q (q (w 0x164c13887210eae 0x77c0ed87fd0efa 0x174072881f0016 0xcb447386548017) (w 0x80414384df1962 0x73e12581d503fe 0xccc53388ed1509 0x207c00581cf1032)) (q (w 0x6440d7805d01ca 0xfc403884150af2 0x76c06784310ffa 0x9240e6400b8f9a) (w 0x29343ab41af821e 0x79c2e287210e22 0x2c17d81af103e 0x16940ed877d0f9a))))) (q (q (q (q (w 0x2e21887fd00e2 0x168438a824b1031 0x16640d7881f0bda 0x13642c880da835f) (w 0x20640a485250eae 0x43c07282970d8a 0x17dc17984bd103e 0x6bc0c881a90d3a)) (q (w 0x15e41a585a50016 0x10c43fe8071082a 0x7ac0d3837e8017 0x1df4145826704d2) (w 0x22e0458070835f 0x22a0e7c1a50975 0x206c3f181af05f6 0x73c3e684310ffa))) (q (q (w 0x20620d7c77d0016 0x43c125881f0e2a 0x9dc1bf805d03a2 0x10c43fe80710696) (w 0x79c03841db835e 0x311a0f3c4310ffa 0x207c08781cd045a 0x1ff403887e303ce)) (q (w 0x76e0ed81af0862 0x6bc0ed80790f99 0x2e067877d0016 0xcc0188c2d169d) (w 0x9b40bd837f1032 0xa8c1548ca304ca 0xfc43be87cd0b32 0x13140ee407982c6)))) (q (q (q (w 0xb4412c881904fa 0x6be0b1817702f6 0x3c4079808106fd 0x22a040c12f0262) (w 0x2594243808105e6 0x1d5c64c865310ae 0xb4412c84b504fa 0xd2c40d877d0fc6)) (q (w 0x2a320edc07107e2 0x2f4c1b286d50526 0x5fc40c84c50062 0x1c41f881af03b6) (w 0x58c06784310ffa 0x2d3c40c41af8016 0x5dc0bd81db9962 0x1f3403c81c1039e))) (q (q (w 0x1df40058163035e 0x33c21887fd07e2 0x5f40c081da8017 0x10c43fe83f102c6) (w 0x1e60058063019e 0xf64261868d1855 0x61c39f84d9065a 0x7540c882110402)) (q (w 0x207c1a5824b03a2 0x142403840cf81ca 0x61e0e781d08303 0x61a072c10f01ca) (w 0x60440c824b019e 0x1ff43be80e5103e 0x1e400580630862 0x207c0c08818819f)))))) (q (q (q (q (q (w 0x33c15e810f0496 0x2c001806300f2 0x12fa001c4310ffa 0x280c559400b8b32) (w 0x118c05d8017802e 0x30418e840b081e 0xfc418583db0a3a 0xb8441383b700e2)) (q (w 0x1e60cc834b05f6 0x1f3403c84310ff9 0x2e001881b0016 0x208c16181630279) (w 0x96432a827f0502 0x24f40da812280f3 0xed46008683020e 0x1e455985fd060e))) (q (q (w 0x1b9c3388c810a8e 0x3044668643136a 0x1984332885b0186 0x2064045881f02ce) (w 0xbec3a782590d66 0x206c3f1819902a6 0x12e441140798696 0x15d42768b3909b2)) (q (w 0xe743e940bb8986 0x15e2067c90513a6 0x41e41180e58862 0x8ac0fd8493019e) (w 0x15d405d881f047e 0x166420a881b0fc6 0xc00580790f9a 0x222417e83848177)))) (q (q (q (w 0x1bd439389b10ab6 0x1bac47586e70cf6 0x8fc29d822b0252 0x33e40d87e3103e) (w 0x10c44118b5b0ff9 0x217405d80cf1672 0x2c03c87cd0b32 0x2c418e40bb8006)) (q (w 0x151421883610ffa 0x13a4272819b0366 0x2c001834b1036 0x8f41c1869e8247) (w 0x13ac0dd83630a76 0xda40cd804f18ba 0x15ec20e8841092a 0x1ac437188270246))) (q (q (w 0x59405d863f0d0e 0x9f440c816302d2 0xd2c40d87e30e86 0x2ee001800b00f2) (w 0x2ec091c2d1020d 0x184a05dc4150016 0x1f343be80cf03da 0x95c001800b00f2)) (q (w 0x10c0d640cf8afa 0x34459980e90552 0x10c43fe80b71932 0x1e43e682570b32) (w 0x392094c0030016 0x14ec08240e5882a 0x8dc0cd85ae820b 0x23ac2c084eb1422))))) (q (q (q (q (w 0x4f632c86430ca6 0x11942048c5d178d 0x186416986bf0212 0xe3409e854506d6) (w 0x208c2d2890513a6 0x19cc38e882701ca 0x233432e8857136a 0x4a405d86530cb2)) (q (w 0x105440d87e30246 0xc00580790696 0x17641c684fc8177 0x217418a86050e4e) (w 0x1b8c37382f30cf6 0x153c27489fd0dd6 0x33c0b58169032a 0x95c2be825d04b6))) (q (q (w 0x1f8c63c827f050a 0x1e43e6834b1036 0xb442d280bb0006 0x40c03040cf8016) (w 0x2f6c12d85fb0d82 0x23ac1a583b10612 0x24141c6865110de 0x209c2d289d305a2)) (q (w 0x8dc2ef406190ae 0x2aba072c1ed02ca 0x16041d8854500c2 0x274c068838d01ca) (w 0x19cc38e8327120a 0x21bc32189b511ca 0x196c466865d020a 0xb4406786530cb2)))) (q (q (q (w 0x206c3be87e30b4a 0x2c03c87cd0696 0x105408380bb0006 0x2e0bf86c48007) (w 0xdfa001c0031041 0x17403181c904ee 0x1e6087832280c3 0x2ee17e854714d1)) (q (w 0x752067c1990e9d 0x69c02181eb02ee 0x3960d081a28087 0x1362021c0430399) (w 0xdfa081c52d02f6 0x41e02e810580c6 0x42617381770d85 0xdaa091c0031015))) (q (q (w 0x102401c4087810e 0x2c4204809e8073 0x10c08281d4813f 0xd5c39081c3048a) (w 0x22021c17f04ee 0x14442e0410580fe 0x4a663e81710d26 0xa1a09ec2670515)) (q (w 0xd3c233415384ce 0x61e0a58afa8303 0x7ac0db81630385 0x62a0d1c1910446) (w 0x5942f181b704ae 0x6be027831c8317 0x1bca0d9c2cb1511 0x11b400441b59802)))))))) (q (q (q (q (q (q (q (w 0x7060378388836f 0x37a0e1c14b0b39 0x1340838363068a 0x73e06c80e88393) (w 0x5040e181050135 0x76e032824f020b 0x4140eec3e30011 0x73a082c24f0b3a)) (q (w 0xa9c13681e7820e 0x3c408341fb8b36 0x7240e74201823e 0x175c01b85dc8393) (w 0xb346518b4a806f 0xda108c00703da 0x12740af4037894a 0x14ac29683ff0732))) (q (q (w 0x88c15f422b800e 0x9c604f8c78848b 0x127408b83bf0011 0xc1403e815f0256) (w 0x504071894d05d6 0x89a08bc00707fe 0xf8c03f856d093a 0x4ae003814101c6)) (q (w 0x12940afc2d311e5 0x9c447942278922 0x114c22385451456 0x129c169836a84e3) (w 0xd8a140c48b079a 0xaba0d7c35d035e 0xfc19481b902c6 0xcb418e83590066)))) (q (q (q (w 0x108406f83ef0816 0x122c14081af068a 0x1c06c859b090e 0x242408186807f) (w 0x37e095811707fe 0x32412e80eb014d 0xcd4203834f060e 0x111c02a82ab06c6)) (q (w 0xf5c04f86270c56 0x150c1188bd6814f 0x3ae12d868a8193 0x45e4668211117d) (w 0x75c0ab86730a86 0x32a095c651010e 0x2f6c45f8ad70a82 0x7ac2e881ed0a16))) (q (q (w 0x163c13581a5129a 0xbdc17982a70546 0x152a065c00705fa 0x3ac09541af8922) (w 0x75c33a891f013e 0x111c0d788f30ca2 0x147a095c3d508a6 0x15543f882850996)) (q (w 0x1bec187823b046a 0x1c8c39388f50cba 0xf542c285410e56 0xce42a18c428423) (w 0x844479808711ea 0x8462528453088e 0x2e401c42318566 0x224c48f889b0462))))) (q (q (q (q (w 0x1c94394830f0cba 0x2ca447a872b0e46 0x105422084a50a76 0x11042cd812b063e) (w 0x4ae071831f082a 0x12dc29d86f517ad 0xa8c252830d0322 0x111409582f30196)) (q (w 0x166c22984470b6a 0xc7c1ea84150882 0x10ac41d40cb81c6 0xe2065c0cb01c7) (w 0x224c48f80399136 0x2e433986750cf2 0x22fc2a181568257 0x4ac075833b010e))) (q (q (w 0x111c0d7865103ae 0x1caa043c3d508a6 0x8443cc82c516fe 0xe2095c4a504b2) (w 0x19943338893136a 0x4ac00680b90cc2 0x10ac3eb4039810e 0x10542b88039010f)) (q (w 0xe417d80868073 0x32c2da84150882 0x504082403981c6 0xc4c456800c810f) (w 0x84c35040cb85f6 0x15242ee8a530e56 0x2eca071c2fb0922 0x22fc56b83c71456)))) (q (q (q (w 0xbec075812b9802 0x2f520a0c1ef059a 0x28ac585819f0042 0x2e3c332402184b2) (w 0xf60f48035007a 0x3ac16680210281 0x10ac3f9883303de 0x8617d844708a6)) (q (w 0x143c1e386d30715 0xb141668c43117e 0x27c25182168283 0x191c14e89b50e56) (w 0x7a40ce803d0cca 0x50407188f3178e 0x8420480cb04f2 0x10ac3f98833082a))) (q (q (w 0x8617d844708a6 0x1d1c03283ff0209 0x8401ec1350276 0x10ac3eb80390856) (w 0xbcc09f81fa8043 0x124408b40cb81b2 0x20cc18981850ce6 0x4aa071c0eb0fe6)) (q (w 0x1fcc41980e3059a 0x38e07580d90b36 0x226c25784870391 0xc5c33a8679123e) (w 0x4fc3a383d70466 0x38c082c0cb01be 0xe421580210196 0x27a071c44708a6)))))) (q (q (q (q (q (w 0x37c48f874707ae 0x20cc62183130cea 0x15145d9409f8fe6 0x27a08bc491078e) (w 0x45c47980e3020a 0x1fcc41980210196 0x73a010c0390856 0x7ec182894d0402)) (q (w 0x27e00380d9027e 0xe4215803d0041 0xf5c0ed87468043 0x10944034039878a) (w 0x18ea082c02101c7 0x860828021082a 0x843b0845701c5 0x115407140218856))) (q (q (w 0x862158021107e 0x328c0f5826b054d 0x1d241294105800e 0x115407184230532) (w 0xe4a095c0210b6a 0x5ac0aa8215009a 0x4dc1bf41418942 0x37c3eb415582f2)) (q (w 0x129463885ca82af 0x1bd4088822b10de 0x33c057853b0fae 0xd1c41587470bde) (w 0x128422284090282 0x4ac41f87f31066 0x8422b876108a6 0x50641d83d501c6)))) (q (q (q (w 0x44432e886f006d 0x2bc29d87010dea 0x1fcc41983d50282 0x8441d80e308a6) (w 0x3c45da849a806f 0x5e409b837f0656 0xd1c3a3814b01a6 0x115c3b08021088a)) (q (w 0x57a088c0e30812 0x249436983490cf6 0x5061eb80550b66 0x23cc466891f014d) (w 0x124433886730cea 0x37c3a38141044e 0x1fcc41984150522 0x8407184570ec2))) (q (q (w 0x29e095883f006e 0x1140f780eb17c1 0x1fcc05387d705f6 0x4440718453088e) (w 0x26d413840a78042 0x198433285ad119a 0xbec4a58045124e 0x37c3eb82590332)) (q (w 0x4ec25484a50e8e 0x1fcc4198021014e 0x115c3b0812b107e 0x1f22010c03701c6) (w 0x10ac0104037811a 0x40c0d281048043 0x70203bc0770546 0x10a441040a780ca))))) (q (q (q (q (w 0x84075c42b01bf 0x40e1218c9a8043 0xf5c30c80690229 0x122c248862d079a) (w 0x1694241871d1276 0x22034c2dd1202 0x1c22082c47d08de 0x19ec14041119582)) (q (w 0x24ec4b5871d078e 0x45616885a5120a 0x2532095c00703d5 0x1c1724141800e) (w 0x5ae00386e482bf 0x8220c2c0070df9 0x1c651419d800e 0x7060038536835f))) (q (q (w 0xd4a0e7c0070571 0x1c1f041d7800e 0x7a6003822083b7 0x23a0f5c0070819) (w 0x1c171408f800e 0x206003808083df 0xe3a021c0070085 0x1c0d14201800e)) (q (w 0x12c42b48806800f 0x4e401084151502 0x12c20d1c3d5059e 0x68c41042098ad2) (w 0x68e21487611076 0x2108c139037d 0x84412c80ad0166 0x23f433881a110b6)))) (q (q (q (w 0x1fcc20a82fb0a06 0x1d8409c8259059e 0x20d4550400181be 0x157c36d86c9079a) (w 0x5bc354889311ba 0x2b607389850666 0x137c03180bd0681 0x6bc124817b03aa)) (q (w 0x14841ab8077060a 0x13d4339828080ef 0x15a42258209095a 0x2f605b8139059e) (w 0x16d403b80ad1055 0x1de403854f0fe6 0xa0c0fb801d00d1 0x2f403b883f0d5e))) (q (q (w 0x4e416787f31066 0x166c06c8807016e 0x840d180010fae 0x10a43b084251042) (w 0x108402388b28003 0x76069840101e2 0x1ac1dc804b0fe9 0x3ec07887c70136)) (q (w 0x1fc139812d057e 0x11e069813f093a 0x40c0a08121039d 0x11c566870900de) (w 0x6443a383ff00ca 0x11a43a78219107e 0x8420a87d705f6 0x10944038001027e))))))) (q (q (q (q (q (q (w 0x7600e81e68097 0xc0c2cd81cf0936 0x4fc06981fb060a 0x26f448240698002) (w 0x32c034883f05a2 0x20ec00080210096 0xfa025c5ef1042 0x122c3a386930636)) (q (w 0x6045c9880703e2 0x8421284f50956 0xf5400088330fe6 0x190433d80cf0fae) (w 0x247c37b88930e02 0x2bc37f889b0df2 0x12e410883b0096 0x1a6408888709e9))) (q (q (w 0x1acc08b800d01c9 0x12740e4400d85f6 0x343eb809f159a 0x1b2c3238893123e) (w 0xe425886d30d92 0x8420a803d07fe 0x4fc21288071066 0x121c00e400d8002)) (q (w 0x166c065886f1096 0x11a448287d70e22 0x4fc006883f05a2 0x201c0008021082a) (w 0xe04552400d884a 0x1f409684870936 0x3dc078820f0256 0x8b411b81630802)))) (q (q (q (w 0x17c0dd81b90fea 0x3a43a3804d00b2 0x226c3958b93118a 0x191c2a285470c86) (w 0x242402286650cce 0x4fc0cc825905f6 0x1fcc41980d30002 0xd6c33e401d8042)) (q (w 0x1b4c364834f0692 0x8f409d8b931246 0x55a01cc05507ae 0xe43a38001003a) (w 0x7c200ec0211066 0x65432581bb009e 0xbcc17b830d0316 0x247c05d803f0bb6))) (q (q (w 0x190432e886f1146 0x1c7438887170cf6 0x1a43eb80b10172 0x11a432b8115120a) (w 0x7441f82d10b4a 0x201c00680390e8e 0x1fcc0108415084a 0x1fd2000c0011066)) (q (w 0x12a006c179026e 0x621488210002 0x4a200ecb010231 0xd2431f801110ba) (w 0xb444b981bb069e 0x10ac0004011847e 0x8616785028003 0xe603a852f0745))))) (q (q (q (q (w 0x21201ec1ff13b1 0x7f40c7403f860a 0x240442f888e808b 0x14f4340404b88ba) (w 0x13e2ae855b0d36 0x1d3202cc31d02c1 0x1d61ea84ab09f2 0x175a03bc27503b5)) (q (w 0x227c0104085923a 0x10dc40a409b8272 0x302a04fc83b0002 0x5641e680b30b56) (w 0x8404d81bf1592 0xbec2478139059e 0x861d680c30182 0x26e09d895f0b65))) (q (q (w 0x1a1413d83c306bd 0xbec1a583790ca6 0xd0c1ab811302c6 0xf141fd8413065a) (w 0x1384043822300d6 0x29c03280770206 0x26c3a3824f03b6 0x27c03882fb091e)) (q (w 0xeb406180c1017e 0x4fc41f859708fe 0x1fcc41980210ec2 0x1de00088150942) (w 0x1d1c2d983790d8d 0x275c3038107010e 0xbec24780770586 0x20fc2cb847f013e)))) (q (q (q (w 0x20cc0108761027e 0x134c00088150fe6 0x7a03bc001102a 0xeb432a827d0186) (w 0x2c8439581f50cba 0xbec03b82d11402 0x440a848f04b2 0x123c61f87c4803f)) (q (w 0x51403280e880ef 0x1b1c2d980878e8e 0x29e24783790137 0x29c17981ab0135) (w 0x440a848f01a2 0x2c6a04dc01f0fae 0x1ec2053c05507ae 0x18842ff8169158a))) (q (q (w 0x66c2bf83f9018a 0x215c516820b1082 0x4e400f848f1066 0x26c167807705ee) (w 0xdaa056c001102a 0xb4c22d8a710d4a 0x2ce09c86710d8e 0x2de2d9889d053d)) (q (w 0x20cc3f980ad0165 0x2b604d8001102a 0x41202fc05f05d9 0x16740884095812a) (w 0x2ce2a6811d049a 0x76a05ec3050a01 0x25405940c588fe 0x3cc45740958942)))))) (q (q (q (q (q (w 0x1fd40d7812b00f6 0x31404a806b00da 0x201c434805f017a 0x1cb4068834b0306) (w 0x1f5c24780b70e8e 0x12840008815003e 0x2b43b0809b013e 0x2ce09d80a6812b)) (q (w 0x17c0f5830504e9 0x275c08f80f3018a 0x165c23f80d1027e 0xb4441f80b30e8e) (w 0x2b43b080950586 0x123c250809f0136 0x7c3eb8001102a 0x1f407e812a803f))) (q (q (w 0x9cc098812f0e12 0xc9444c4095828a 0x141204dc13908ba 0x201a04fc3df069a) (w 0x20cc3f9808b085e 0x7c4108001102a 0x202045c7d705f6 0x87a01cc0730072)) (q (w 0x3d40ce4073803e 0x16940a48cae8103 0x1cc4038071003e 0x22c0688001102a) (w 0x264370882a815b 0x71c1538191035e 0x2ac2c3859111e2 0x52464c876101e2)))) (q (q (q (w 0x201c038801f0b4a 0xd2c136804d00e6 0x22c0568107019a 0x31f204cc001102a) (w 0xd2c14d40ab8aae 0x7840408708815b 0x102c413831c8103 0xd2c1f883b705c2)) (q (w 0x2f60398806816f 0x1304093803d0239 0xf9c3bb806f030e 0x17c43a380570102) (w 0x9404580d10bd2 0x20ec0de8761029a 0x440a80bd0132 0x89201ec01f1042))) (q (q (w 0x19ec3a389b105e6 0xb44482871d0be2 0x1d8401e844508d6 0x26441d8071037a) (w 0x440a801f1042 0xf604580bd01a2 0x205421781bd100d 0x1d8400f88210002)) (q (w 0x20c0d682a280af 0x77c195837701fe 0x34401f84990382 0x7c4108057029a) (w 0x274a040c0990116 0x217417788270612 0xc44338867310ae 0x7040f6808105e6))))) (q (q (q (q (w 0x153c1d28499007e 0x1fcc0f1823d029a 0x205403882d10b4a 0x208401e80570002) (w 0x1cc40380d1003e 0x1fc2040c08b0132 0x1a1c3428033084e 0xcb419f83610fea)) (q (w 0x1c241f285230072 0xd2c0a682910216 0x205403882d107e2 0x7c410803d0002) (w 0x15c195808b01a2 0x2ec0cb89d28067 0xde442e82ef104e 0x19c4339885710de))) (q (q (w 0xbcc0d7831103da 0xe603882d10b4a 0x11d40b881650c45 0x254c320885d0e52) (w 0x21041c086b90d62 0xfc43f9848703c2 0x201c03882d10b4a 0x440a809900e6)) (q (w 0xca041c01f1042 0xe441580550102 0x153c11e807103c6 0x440a808b007a) (w 0x201c04187f31066 0x6ea019c09900e6 0x19040f683110b52 0x2c405c81c10cf6)))) (q (q (q (w 0x241432b803f0e3a 0x20c01984450112 0x201c03882d101a2 0x1fcc02a823d00e6) (w 0x53400088151066 0x22c00f882100ae 0x9340a740338132 0xcac0eb805f00da)) (q (w 0xeac18c403981a2 0xcb4205835d0bae 0xe8c44989b50e52 0x148c35886b512a6) (w 0x121c0f0884100de 0xfc40f1882b0072 0x20cc3f98073100e 0x83441f85a50a9e))) (q (q (w 0x20541a5808b00ae 0x1d1c1f580990002 0xf400f88210066 0x1fc2b681d68073) (w 0x11dc04480d103c2 0xcc3a383eb0072 0x208401e8057029a 0x24ea00fc08b003e)) (q (w 0x1d7a019c2dd08ba 0x12c3aa4039886e 0x120c01c403d9026 0xca01ec001007a) (w 0x1694409875507aa 0x10dc41e4033902e 0x4019848f007a 0xf621b8bf88067))))))))) (q (q (q (q (q (q (q (w 0x7a01fc4370029 0x400a8025007a 0xc01c81390066 0x7a019c001002a) (w 0xce01980398866 0xed42fe8c790369 0x4cc05a80530a7e 0x66406180ad0182)) (q (w 0xf541a5831f047e 0x401f8122807b 0x54038804b97f2 0x7c2198001003e) (w 0x31ac43a839480af 0x132445d800e80db 0x24f404f827e801f 0x1a3c342865d10ae))) (q (q (w 0xf40b3406f84b2 0x24c30c403d84b2 0x6c027867f0dea 0x7a027c34b07aa) (w 0x12e21784050096 0x9642ab86ab146d 0x194c401407387e2 0x18640ec81630126)) (q (w 0x8d411d867f03aa 0x134027801b045a 0x1d4201836308b2 0x92c3e4848f00de) (w 0xc7c16887ff011a 0x56a00dc3d50696 0x23940ba871b0a26 0x1154168865f0506)))) (q (q (q (w 0x144c2ba8366809f 0x1b9c0ad85bd0366 0xb4435886b510ba 0x12241ea8161065e) (w 0x1be22a83f10e9a 0x23ac2de85751789 0xd8c343868510ba 0x2f1c0378bb1006a)) (q (w 0x18d431c8073009e 0x12242468c1d06d6 0x5843a6832f066a 0x1b400d83f108aa) (w 0xc7c168834b07aa 0x12c0198101003e 0x400a812300ae 0x3bc16d82028037))) (q (q (w 0x1a4c32882590aae 0x23419b83310f92 0x19a400785e70892 0x12c00f834b07aa) (w 0x15c03684c50a1a 0x54091831f0036 0xf401b400f8002 0x1b402580330202)) (q (w 0x400a8057003e 0xd401d80108037 0x2ec4058848900b2 0x1bc32b874d1086) (w 0xf5400d83f108aa 0x1b40008015063e 0x4091800f00ae 0x20145208182801f))))) (q (q (q (q (w 0x12c40f80011026 0x3e00f8433001e 0x22008c89d1725 0xd44042401b87d2) (w 0x24f2019c4950a8a 0xd612c827f0a0a 0xd201dc431003d 0xde406080c30ca6)) (q (w 0x26c16882fb075a 0x400a834b091e 0x93c02281d4806b 0x16cc39d8065026e) (w 0x2fdc40486c70a52 0xd41bc80bf0ea6 0x123c17d83ad0042 0x153c01d8801006e))) (q (q (w 0x43c0008015063e 0xda007c01f001e 0x7c01d802189a6 0x3e0008015001e) (w 0x400780390245 0x3e000801506f6 0x3c01ac4330245 0x1942000c01f0002)) (q (w 0x116c5388ad709ae 0x11ec0db400f8272 0xe624e821c803f 0x2e4201dc0e106fd) (w 0x40bf83570dde 0x11606c84e2807b 0x10c441d8437043d 0x12e269803d807a)))) (q (q (q (w 0x3a431e804d03dd 0xa8c0c88145145a 0xf2c385807705e6 0x424780b30e8e) (w 0xdc43b082c3009f 0x10c402587d70e1e 0xf600a8001007a 0xf4025c42f0245)) (q (w 0x1d1a01ec0a9084a 0x4d409d80e900b6 0xbec0e28ac9017e 0x9dc161848f0b4a) (w 0x40bf803d051e 0x2a0420a804b1502 0x16629d85ba80af 0xa32028c00100a1))) (q (q (w 0x3ec07a84e10386 0x16e0a288b3057e 0x2b943b080510019 0x1ca43a380bf1136) (w 0xbec500844f038a 0xf601e806d891e 0x2a0401e842f0005 0x216c3a2400380ae)) (q (w 0x6643e28671007b 0x42cd804480af 0x7440f48040808b 0x552037c1a9039a) (w 0x2cc3b0874700a2 0xf2c385848f009e 0x20541b882c30016 0x400187d7008a)))))) (q (q (q (q (q (w 0xc3eb80450096 0xd2c26640038862 0x6e401183608017 0x8e342863d00a6) (w 0x1740ea813d0401 0x12e000835702fe 0x13e1bf80630579 0xd5c0bf82770096)) (q (w 0x54c095404b8002 0x74436781a702d6 0x13c000805d03aa 0x50a027c00104ee) (w 0x8b436381cb0322 0x115c09c8b2b0962 0x1d8429d82fb07aa 0x18440387d71076))) (q (q (w 0xc0548731009e 0x128402585ef02fe 0x7cc5eb404f8002 0x122c42e86fb1536) (w 0x219c00e87230e4e 0x2c4c28880690a76 0x115417d85a507aa 0x201c41987d71076)) (q (w 0x15c400184c7009e 0x3c17c404f8096 0x77427040518272 0xba40a281db030e) (w 0x52c10340538002 0x26d415580290e8e 0x1994196802d0682 0x13742b38481159a)))) (q (q (q (w 0x189407689091722 0xba414382570b26 0xa600080030a42 0x17c0f585650139) (w 0x99c3128b9109ba 0x1484001859304d2 0xcbc4dd402d8002 0xbe402886510d92)) (q (w 0xbec09c899908ae 0x4016828680c3 0x9841a78514805b 0x23f402b86730afe) (w 0x51401682c30a06 0x266408b82510e8e 0xa43b084570272 0xc40382fb1066))) (q (q (w 0xf341c840298332 0x1464364810d065e 0x11e403082c70ca2 0x140c17c84ff00a2) (w 0xbec09c899908ae 0x8f45778b92805b 0x441aa405180aa 0x110c069800d0e8e)) (q (w 0xbec2d2878b0ec2 0x1f5c05484550002 0x36001804f100e 0x66402880d70e8d) (w 0x624076837f088a 0x1cc417480910ac2 0x14d2008c0010a42 0x37433a81451266))))) (q (q (q (q (w 0x58c0c4802d0e8e 0x664014811700a2 0x16d4419854f098e 0xc403845705f6) (w 0x400887610272 0x13c2b887d7001a 0x62401d400d902a 0xa1c2c1858d093a)) (q (w 0x174c31285cd0d12 0x4600082e90886 0xb7c0d888b90191 0x144428985a50592) (w 0xa41fb89b08053 0x1244245851106d6 0x8fc22a801d1412 0x1904003401d87aa))) (q (q (w 0x243808095008e 0x14b429589890936 0x44335805f0a16 0x1d1c09c87610886) (w 0x20ec11f8355062e 0x12842f787d705f6 0x2ba003c00101a6 0x2a400386770df6)) (q (w 0x15c426382fb003a 0xc40387d71066 0x3440a883b07aa 0x8e43eb4007809e) (w 0x1e0038003100e 0x10ac004c0710029 0x2a40018529100a 0x23f44498960801b)))) (q (q (q (w 0x3400340118ce6 0x10c04d8752801b 0xc010834b091e 0xdec000842b002a) (w 0x1c006842b002a 0x8e42158014801b 0xc00687d5100a 0x10ac003400d800e)) (q (w 0x1ff2003c00d007e 0x3600380030c6e 0x99200ec0010511 0x417440298002) (w 0xee00084e2805b 0x1b1201fc00102bd 0x436b40438002 0x146000816a809f))) (q (q (w 0x98a02ac0010885 0x415840578002 0x18e000818480c3 0xf2a034c0010e0d) (w 0x429840738002 0x1de000871280eb 0x1cc2040c0010e5d 0x426a40838002)) (q (w 0x22600084be810b 0x242045c00105fd 0x404740918002 0x24e000817e811f) (w 0x5f204ac0010529 0x407c40998002 0x27600081768137 0x90204fc00104ed))))))) (q (q (q (q (q (q (w 0x41b840ad8002 0x2c6000826e815f 0x5ca059c0010211 0x40a840b58002) (w 0x1c407580148003 0x208205cc007001a 0x2f609180bb8856 0x5c22840c5800e)) (q (w 0x17cc05b840f08be 0x30417083b70832 0xf6c419834b0186 0xfc40cc84330066) (w 0x5e00a82fb0b4a 0x5a01ec1990079 0x2e402580c50852 0x8c055400d801a))) (q (q (w 0xcc17d803d016e 0xd2c1f881990b4a 0x2e00580c10186 0x1c40f84331075) (w 0x27741bf400d801a 0x5e2c485871556 0x8e3e684330fad 0x2ea006c007001a)) (q (w 0x2042d04033800e 0x24c006854f0bda 0x1c2bc88210496 0x169402c80030066) (w 0xc01985790c3a 0x10a4019c00d000e 0x18ac0528b94807b 0xdac12f82c9056a)))) (q (q (q (w 0x29340ae804b917e 0x1c8c0cf864715be 0x1a5c33887110d46 0x17142498c2707a6) (w 0xbec185853b0696 0x20cc30e85a504aa 0xc00a8597100e 0x10cc01e800d0ae2)) (q (w 0x1c011400d8066 0x27c1bf4007801a 0x36003809300e6 0x72a011c24b00de) (w 0x1740d4801303d2 0x2b40498073001a 0x24c011400d800e 0x36003800d015a))) (q (q (w 0xc0468003100d 0x1c2c01d4003800e 0x4e003859b00e6 0x6e04b83e30035) (w 0x72009c42b0025 0x4c00a40238586 0x8e011896a8067 0x1c014848f08aa)) (q (w 0xea01ec0710b4a 0xa8c0d681e5002e 0x13c07481af0082 0x48c3858147003a) (w 0x26c0068029007a 0x1c03980250026 0xd2006c0330006 0xc006803d0026))))) (q (q (q (q (w 0xe003809b0066 0x3a2003c3e3011d 0x15409f8099024a 0x52006c0d30106) (w 0x14400e401381c6 0x2cc0d782a3034a 0x138415f40178052 0x761f1849d00fe)) (q (w 0x2d4063861f0c65 0xa842bf83f503f2 0x224c20584110c06 0x11545ba40258666) (w 0x3a40548747009a 0x15409f800d02aa 0xc069882b0666 0x1b243238024801b))) (q (q (w 0x2e4c04340258da6 0x343b08457004a 0x3600180d31056 0x1d843a3805502a9) (w 0x34c00681390276 0x14a006c7d705f6 0x15402f83ff159a 0x14cc1b989d08067)) (q (w 0x7401980a908aa 0x151c128874700be 0x15c41b78199022e 0xbec4cc882b1066) (w 0x4fc02a80d30fae 0x2ea415540358006 0x2a9c328403d86aa 0x12b416085770d92)))) (q (q (q (w 0xbec4cc859f12a2 0x191c337405388ae 0x2b5c36986c9154e 0xb04008400f801e) (w 0x151c029800f05f2 0xbec1b78199022e 0xd43b084570666 0x20ac3eb88330ae2)) (q (w 0x3e001883b001a 0x15fc1fa8193124d 0xa842058a9b02da 0x27fc391889310ba) (w 0x462d2833305f6 0x46c15680f303d5 0x1ec01f837f00d6 0x44243805b00fa))) (q (q (w 0x2a42d284550b7e 0x34c02f801d0066 0x4d409c876100aa 0x3401e8747001e) (w 0x20cc3eb8571080a 0xc41d882b0666 0x25404e822e801b 0x3e001802d0106)) (q (w 0x1fc01c8245008d 0x17c54c8acd093a 0x1d1c39680d300aa 0x404016800f007a) (w 0x3e001854f0fae 0x12c44f1823f0049 0x3c3b084570272 0x19a41ea85ef0152)))))) (q (q (q (q (q (w 0x4c199800d0a9e 0x20843eb82fb1056 0x3640a80450006 0x3e03b80b106fd) (w 0x32008c0bf0075 0x1694011400d8856 0x3400a40138052 0x7616b83ec801b)) (q (w 0x3a011c0031055 0x5140bc84e100a2 0x16cc1e28747000a 0xbec1bc86c7095e) (w 0x123c04287610272 0x1c44038003001a 0x2802002c00d0152 0x8c002800d0032))) (q (q (w 0x35400b40059076 0x1405487d70002 0xa8c179861a801f 0xb6200bc48f034a) (w 0x1d415d82a300d2 0x35400b812b00c6 0xa400080af009e 0x145c02b866c8003)) (q (w 0x2c7405086c90a8e 0xb5457b8863090a 0x201c1f884550436 0x169424784c50002) (w 0x1f5c04d882b1066 0x14006800f0006 0x160d28bd08003 0x173a007c4310001)))) (q (q (q (w 0xf144f881d300c2 0x12bc1278065088a 0x16cc09c80a3095a 0xde404886c70c92) (w 0xbec08785830b12 0x18744028bf700f2 0x4004848f001e 0xda00bc00d082a)) (q (w 0x105400480170862 0x29200bc00d0002 0xdac16482b50c56 0x317c2a28a2b083e) (w 0x20041be834b104e 0x226c1c382390ffe 0x1c94394885d1232 0x123c4ff82b70e46))) (q (q (w 0xc14885710b4a 0x6600b800f001a 0x1664011cb350f9d 0xc01140258006) (w 0x8c04d80128047 0x4e01b8455091e 0xfc422a80111639 0x4c0064011891e)) (q (w 0x400b8019001e 0x3e269800c8003 0x161c00d82290549 0x91c0148413165e) (w 0x4c003801e8027 0x20ac05387970e8e 0x9c00180af00a2 0x13c0c6802f0056))))) (q (q (q (q (w 0x1f5c014809b0086 0x123c054883b001e 0x1e001800d0002 0x340038071100d) (w 0x8142c38088800f 0xbc40c6833d005e 0xa404d8043009e 0xc006806d0fae)) (q (w 0x32003c0070002 0x10c4003c0070092 0x10540048020801f 0x8c04d80108013) (w 0x8422a8239004a 0x4006848f0012 0x3421b800f000e 0x1e2148001817a))) (q (q (w 0x2004c42f0001 0xc415800d8866 0x1e00380148007 0x191c449881d0095) (w 0x306434786870a2e 0x2fc5af804d06c2 0x1314180834b0062 0xfcc19981010002)) (q (w 0x1c400183f10b4a 0x492007c0070616 0x2c45558b5f00ee 0x2fc00287d68023) (w 0x4401f8031001e 0x20cc18f80030002 0x289c0038009100e 0x2440383f100e2)))) (q (q (q (w 0x72002c003000e 0x2007c76108c6 0x201a008c415041a 0x20cc3eb80090016) (w 0x1c00280110152 0xd2c1b0400b8fe6 0x4e18b8675123e 0xa9c03380270101)) (q (w 0x4a00ac0290082 0x1d1c11e801505e6 0x3a009c04d0136 0xccc009805f01b6) (w 0x51c068808b01d2 0x2c004880707e2 0x400880a90b4a 0x3400280070006))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h74 h76 h79 h92 h100 h108 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4118,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R u121 Z2106 121),Z3327⟩,⟨(R u79 Z343 79),(R (R Z1312 u28 28) u58 58),Z2375,Z3635⟩,⟨Z671,(R u63 Z1571 63),(R u37 (R u21 Z2720 21) 37),Z3832⟩,⟨Z925,Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4002⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4138 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1157 85),Z2222,Z3424⟩,⟨(R u1 Z408 1),Z1378,Z2435,Z3696⟩,⟨Z721,(R u37 (R u1 Z1677 1) 37),Z2790,Z3881⟩,⟨(R u51 Z956 51),(R u101 Z1941 101),(R (R Z3100 u92 92) u122 122),Z4026⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1202 32),(R u101 Z2317 101),Z3510⟩,⟨Z528,Z1496,Z2485,Z3746⟩,⟨(R u79 Z805 79),(R Z1760 u100 100),(R u63 Z2814 63),Z3910⟩,⟨Z1018,(R u101 Z1997 101),(R (R Z3184 u58 58) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨Z179,(R u57 Z1251 57),Z2347,Z3574⟩,⟨(R u79 Z556 79),Z1533,(R u51 Z2607 51),Z3784⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2898,(R Z3958 u60 60)⟩,⟨(R u85 Z1064 85),Z2046,Z3301,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4122,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),Z2135,Z3337⟩,⟨Z353,(R (R (R Z1337 u74 74) u92 92) u122 122),Z2383,Z3654⟩,⟨Z684,(R u32 Z1608 32),(R u101 (R u85 Z2746 85) 101),Z3854⟩,⟨Z929,(R u37 Z1910 37),(R u121 Z2938 121),Z4010⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4144,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),(R u108 (R u76 Z2256 76) 108),Z3447⟩,⟨(R u65 Z447 65),(R Z1391 u92 92),Z2450,Z3712⟩,⟨(R u79 Z766 79),(R u101 (R u65 Z1703 65) 101),Z2794,Z3885⟩,⟨Z970,(R u37 Z1960 37),(R u57 Z3112 57),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z1220,Z2332,Z3517⟩,⟨(R (R Z537 u12 12) u15 15),(R u32 Z1504 32),Z2548,Z3759⟩,⟨(R u79 Z812 79),(R u51 (R u36 Z1771 36) 51),(R u63 Z2826 63),Z3916⟩,⟨Z1031,(R u36 Z2017 36),Z3204,Z4054⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1271 121),Z2358,Z3579⟩,⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z1545,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3791⟩,⟨Z897,(R u37 Z1879 37),Z2906,Z3983⟩,⟨(R u85 Z1073 85),Z2053,(R (R Z3312 u96 96) u127 127),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R (R Z2143 u44 44) u58 58),Z3352⟩,⟨Z379,Z1341,(R u63 Z2390 63),Z3661⟩,⟨Z691,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2767,Z3873⟩,⟨Z936,Z1931,(R u121 Z2942 121),Z4014⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4155,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1189,(R u108 (R u76 Z2265 76) 108),Z3473⟩,⟨Z469,(R u21 Z1458 21),(R (R Z2461 u44 44) u64 64),Z3718⟩,⟨(R u79 Z775 79),(R u36 Z1724 36),Z2799,Z3899⟩,⟨Z989,(R u37 Z1971 37),(R u121 Z3138 121),Z4037⟩⟩,⟨⟨(R u36 Z154 36),(R Z1229 u96 96),Z2339,Z3557⟩,⟨(R u79 (R u76 Z544 76) 79),(R u32 Z1513 32),(R (R Z2565 u52 52) u58 58),Z3763⟩,⟨Z830,(R u51 Z1782 51),Z2862,Z3948⟩,⟨(R Z1039 u92 92),(R u36 Z2024 36),(R Z3209 u122 122),Z4059⟩⟩,⟨⟨Z290,Z1282,Z2365,Z3614⟩,⟨(R u79 Z645 79),(R Z1550 u96 96),Z2688,Z3817⟩,⟨Z903,(R u101 Z1891 101),Z2910,Z3991⟩,⟨(R u21 Z1078 21),(R u57 Z2067 57),Z3317,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R (R Z2191 u44 44) u59 59),Z3401⟩,⟨Z403,(R (R Z1364 u28 28) u59 59),(R u79 Z2417 79),Z3670⟩,⟨Z717,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2775,Z3877⟩,⟨(R u51 Z945 51),(R u101 Z1936 101),(R u121 Z3029 121),Z4021⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4159,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1195,(R u37 Z2287 37),Z3501⟩,⟨Z479,(R u85 Z1478 85),(R u108 Z2472 108),Z3724⟩,⟨(R u32 Z793 32),Z1729,Z2806,Z3905⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1985 101),(R (R Z3179 u58 58) u64 64),Z4042⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1239 57),Z2343,Z3568⟩,⟨(R u76 Z548 76),Z1517,(R Z2589 u122 122),Z3778⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1822 36),(R Z2883 u64 64),Z3953⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2030 36),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4063⟩⟩,⟨⟨(R Z297 u69 69),Z1305,Z2371,Z3618⟩,⟨(R u79 Z656 79),(R u32 Z1558 32),(R (R Z2698 u100 100) u115 115),Z3828⟩,⟨Z921,(R u101 Z1896 101),(R u57 Z2925 57),Z3998⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),Z3322,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4119,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),Z2112,Z3328⟩,⟨(R u79 Z344 79),(R Z1313 u58 58),Z2376,Z3641⟩,⟨Z675,(R u79 Z1591 79),(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨Z926,(R u37 Z1906 37),(R u121 Z2935 121),Z4006⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4139,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1166 85),(R u108 Z2252 108),Z3427⟩,⟨(R u1 Z411 1),(R Z1388 u92 92),Z2437,Z3707⟩,⟨(R Z723 u74 74),(R u37 (R u1 Z1678 1) 37),Z2791,Z3882⟩,⟨Z957,Z1957,Z3105,Z4028⟩⟩,⟨⟨(R u65 Z117 65),Z1214,Z2325,Z3512⟩,⟨Z532,Z1500,Z2488,Z3749⟩,⟨(R u79 Z807 79),(R Z1761 u100 100),(R u63 Z2815 63),Z3913⟩,⟨Z1021,(R u101 Z2000 101),Z3194,Z4048⟩⟩,⟨⟨(R u76 Z181 76),Z1256,Z2348,Z3575⟩,⟨(R u79 Z557 79),Z1536,(R u51 Z2613 51),Z3786⟩,⟨Z883,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2900,Z3959⟩,⟨(R u85 Z1065 85),Z2047,Z3302,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R (R Z2138 u44 44) u58 58),Z3339⟩,⟨Z370,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u63 Z2385 63),Z3656⟩,⟨Z687,(R u32 Z1609 32),Z2753,Z3861⟩,⟨Z930,(R u37 Z1911 37),(R u121 Z2939 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4145 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1171 85),(R u108 (R u76 Z2259 76) 108),Z3449⟩,⟨(R Z455 u74 74),(R Z1392 u92 92),(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1704 65) 101),Z2796,Z3886⟩,⟨(R Z984 u115 115),(R u37 Z1961 37),(R u63 (R u57 Z3117 57) 63),Z4032⟩⟩,⟨⟨Z139,Z1221,Z2333,Z3521⟩,⟨(R u79 (R u76 Z539 76) 79),Z1507,Z2560,Z3760⟩,⟨(R u76 Z814 76),(R u51 (R u36 Z1773 36) 51),Z2842,Z3942⟩,⟨(R Z1036 u92 92),Z2019,(R Z3205 u122 122),Z4055⟩⟩,⟨⟨Z284,(R u121 Z1274 121),Z2359,Z3589⟩,⟨(R (R Z639 u5 5) u15 15),Z1546,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3792⟩,⟨Z898,(R u37 (R Z1888 u5 5) 37),Z2907,Z3984⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2057,(R (R Z3313 u96 96) u127 127),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4129,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R (R Z2168 u74 74) u122 122),Z3372⟩,⟨Z400,Z1355,(R u63 Z2394 63),Z3665⟩,⟨Z694,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2768,Z3874⟩,⟨Z941,(R u101 Z1932 101),(R u121 Z2943 121),Z4017⟩⟩,⟨⟨⟨Z88,(R Z4156 u60 60),Z88,Z88⟩,(R u32 Z1190 32),(R u108 (R u76 Z2268 76) 108),Z3488⟩,⟨Z476,(R u21 Z1462 21),(R u108 Z2462 108),Z3719⟩,⟨(R u79 Z776 79),(R u36 Z1726 36),Z2802,Z3901⟩,⟨Z992,(R u37 Z1972 37),(R Z3155 u127 127),Z4039⟩⟩,⟨⟨(R u36 Z157 36),(R Z1230 u96 96),Z2340,Z3563⟩,⟨(R u79 (R u76 Z545 76) 79),(R u32 Z1514 32),(R (R Z2567 u52 52) u58 58),Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R u51 Z1785 51),Z2863,Z3950⟩,⟨(R Z1040 u92 92),Z2025,(R Z3210 u122 122),Z4060⟩⟩,⟨⟨Z291,Z1288,Z2367,Z3615⟩,⟨(R u79 Z647 79),Z1553,Z2691,Z3823⟩,⟨Z904,(R u101 Z1892 101),Z2911,Z3995⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),Z3318,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4135,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),(R (R Z2193 u44 44) u59 59),Z3412⟩,⟨Z404,(R (R Z1365 u28 28) u59 59),(R u79 Z2421 79),Z3672⟩,⟨(R Z718 u74 74),Z1659,Z2776,Z3878⟩,⟨(R u51 Z946 51),(R u101 Z1937 101),(R u121 Z3041 121),Z4023⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4162 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1197 32),(R u37 Z2294 37),Z3505⟩,⟨(R Z480 u12 12),(R u85 Z1481 85),(R u108 Z2473 108),Z3735⟩,⟨(R u32 Z797 32),Z1732,(R u63 (R u51 Z2811 51) 63),Z3907⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64),Z4044⟩⟩,⟨⟨Z173,(R u57 Z1242 57),Z2344,Z3569⟩,⟨(R u79 Z550 79),Z1518,(R Z2591 u122 122),Z3780⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1831 36),(R (R Z2884 u52 52) u64 64),Z3955⟩,⟨(R u85 Z1060 85),Z2031,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4081⟩⟩,⟨⟨(R u79 Z331 79),(R Z1309 u28 28),Z2372,Z3619⟩,⟨(R u79 Z657 79),(R u63 (R u32 Z1560 32) 63),(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨Z922,(R u101 Z1898 101),(R u57 Z2926 57),Z3999⟩,⟨(R u21 Z1085 21),(R u121 Z2096 121),Z3323,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4120,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),Z2117,Z3331⟩,⟨(R u79 Z346 79),(R (R Z1314 u28 28) u58 58),Z2379,Z3652⟩,⟨Z677,(R u79 Z1596 79),(R u101 (R u85 Z2742 85) 101),Z3835⟩,⟨Z927,(R u37 Z1907 37),(R u121 Z2936 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4142,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),(R u108 (R u76 Z2253 76) 108),Z3428⟩,⟨(R u1 Z417 1),(R Z1389 u92 92),Z2439,Z3708⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1692 65) 101),Z2792,Z3883⟩,⟨Z967,Z1958,(R u63 (R u57 Z3106 57) 63),Z4029⟩⟩,⟨⟨(R u65 Z126 65),Z1215,Z2329,Z3514⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1501 32),(R u57 (R u51 Z2490 51) 57),Z3756⟩,⟨(R u79 (R u76 Z808 76) 79),Z1765,(R u63 (R u51 Z2823 51) 63),Z3914⟩,⟨Z1022,Z2011,Z3199,Z4051⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1265 121),Z2351,Z3577⟩,⟨(R u108 (R u76 Z600 76) 108),Z1543,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3787⟩,⟨Z894,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2902,Z3981⟩,⟨(R u85 Z1066 85),Z2051,Z3304,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R (R Z2140 u44 44) u58 58),Z3341⟩,⟨Z377,(R (R Z1339 u74 74) u122 122),Z2387,Z3658⟩,⟨Z688,(R u32 Z1614 32),Z2764,Z3866⟩,⟨Z932,(R u37 Z1913 37),(R u121 Z2940 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4146,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R u108 Z2261 108),Z3458⟩,⟨Z465,Z1393,(R (R Z2458 u44 44) u64 64),Z3715⟩,⟨(R u79 Z772 79),Z1712,Z2797,Z3896⟩,⟨(R Z985 u115 115),(R u37 Z1969 37),(R u63 (R u57 Z3118 57) 63),Z4034⟩⟩,⟨⟨Z141,Z1224,Z2335,Z3524⟩,⟨(R u76 Z541 76),(R u32 Z1511 32),(R (R Z2562 u52 52) u58 58),Z3761⟩,⟨(R u76 Z816 76),(R u36 Z1774 36),(R (R Z2858 u115 115) u127 127),Z3944⟩,⟨(R Z1037 u92 92),(R u36 Z2022 36),(R Z3206 u122 122),Z4056⟩⟩,⟨⟨Z287,(R u121 Z1277 121),Z2361,Z3591⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1547 u96 96),Z2684,Z3810⟩,⟨Z899,(R u101 Z1889 101),Z2908,Z3985⟩,⟨Z1076,(R Z2059 u100 100),(R (R Z3314 u96 96) u127 127),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4130 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),Z2170,Z3397⟩,⟨Z401,Z1358,(R u63 Z2399 63),Z3666⟩,⟨Z697,(R (R u32 Z1630 32) u64 64),Z2770,Z3875⟩,⟨(R u51 Z943 51),(R u101 Z1933 101),(R u121 Z2944 121),Z4018⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4157 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1191 32),(R u108 (R Z2270 u100 100) 108),Z3491⟩,⟨Z477,Z1470,(R u108 Z2466 108),Z3721⟩,⟨Z777,(R u36 Z1727 36),Z2803,Z3902⟩,⟨Z1001,(R u37 Z1974 37),Z3158,Z4040⟩⟩,⟨⟨(R u36 Z160 36),(R Z1232 u96 96),Z2341,Z3564⟩,⟨(R u76 Z546 76),(R u32 Z1515 32),Z2586,Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,(R (R Z2880 u52 52) u64 64),Z3951⟩,⟨(R Z1041 u92 92),(R u36 Z2028 36),(R u63 Z3231 63),Z4061⟩⟩,⟨⟨Z293,Z1293,Z2369,Z3616⟩,⟨(R u79 Z648 79),(R u32 Z1554 32),(R (R Z2694 u100 100) u115 115),Z3826⟩,⟨Z906,(R u101 Z1894 101),(R u57 Z2923 57),Z3996⟩,⟨(R u21 Z1081 21),(R u57 Z2074 57),Z3319,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4136,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1145 21),(R (R Z2194 u44 44) u59 59),Z3420⟩,⟨Z405,(R (R Z1366 u28 28) u59 59),(R u79 Z2426 79),Z3680⟩,⟨(R Z719 u74 74),(R u37 (R u1 Z1666 1) 37),Z2777,Z3879⟩,⟨Z953,(R u101 Z1938 101),(R u108 Z3086 108),Z4024⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1199 32),Z2299,Z3508⟩,⟨(R Z481 u12 12),(R u85 Z1482 85),(R u108 Z2474 108),Z3737⟩,⟨(R (R Z799 u12 12) u15 15),Z1737,(R u51 Z2812 51),Z3908⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1987 101),(R (R Z3181 u58 58) u64 64),Z4045⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1245 57),Z2345,Z3570⟩,⟨(R u79 Z551 79),Z1519,(R Z2592 u122 122),Z3782⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z3956⟩,⟨(R u85 Z1061 85),Z2035,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4082⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1310 u28 28) u58 58),Z2373,Z3620⟩,⟨(R u79 Z660 79),(R u63 (R u32 Z1562 32) 63),(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z923,(R u101 Z1901 101),(R u57 Z2927 57),Z4000⟩,⟨(R u85 Z1103 85),(R u121 Z2100 121),Z3325,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4121 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),Z2122,Z3333⟩,⟨(R Z349 u69 69),(R (R Z1336 u92 92) u122 122),Z2382,Z3653⟩,⟨Z683,(R (R Z1601 u96 96) u127 127),(R u101 (R u85 Z2745 85) 101),Z3837⟩,⟨Z928,(R u37 Z1908 37),(R u121 Z2937 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4143,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),(R u108 Z2255 108),Z3430⟩,⟨Z429,(R Z1390 u92 92),Z2444,Z3710⟩,⟨(R u79 Z765 79),(R u101 (R u65 Z1698 65) 101),Z2793,Z3884⟩,⟨Z968,(R u37 Z1959 37),(R u57 Z3111 57),Z4030⟩⟩,⟨⟨(R u65 Z127 65),Z1218,Z2330,Z3515⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1503 32),Z2541,Z3758⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z1770 36),(R u63 (R u51 Z2824 51) 63),(R Z3915 u60 60)⟩,⟨Z1025,(R u36 Z2016 36),Z3200,Z4052⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1268 121),Z2353,Z3578⟩,⟨(R u108 (R u76 Z609 76) 108),Z1544,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3789⟩,⟨Z896,(R u37 Z1873 37),Z2903,Z3982⟩,⟨(R u85 Z1068 85),Z2052,Z3307,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4127,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,(R (R Z2141 u44 44) u58 58),Z3351⟩,⟨Z378,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u63 Z2388 63),Z3660⟩,⟨Z690,(R u32 Z1620 32),Z2765,Z3868⟩,⟨Z934,(R u37 Z1915 37),(R u121 Z2941 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4154,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1187 32),(R u108 (R u76 Z2262 76) 108),Z3471⟩,⟨Z466,(R u21 Z1449 21),(R (R Z2460 u44 44) u64 64),Z3716⟩,⟨(R u79 Z773 79),(R u36 Z1723 36),Z2798,Z3898⟩,⟨(R Z988 u115 115),(R u37 Z1970 37),(R u121 Z3137 121),Z4036⟩⟩,⟨⟨(R u36 Z151 36),Z1227,Z2336,Z3525⟩,⟨(R u79 (R u76 Z543 76) 79),(R u32 Z1512 32),(R (R Z2563 u52 52) u58 58),Z3762⟩,⟨Z818,(R u51 (R u36 Z1775 36) 51),Z2859,Z3945⟩,⟨Z1038,(R u36 Z2023 36),(R Z3207 u122 122),Z4057⟩⟩,⟨⟨Z288,(R u121 Z1280 121),Z2362,Z3613⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1548 u96 96),Z2686,Z3816⟩,⟨Z901,(R u101 Z1890 101),Z2909,Z3986⟩,⟨(R u21 Z1077 21),Z2064,(R (R Z3315 u96 96) u127 127),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4131,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),Z2188,Z3399⟩,⟨Z402,(R (R Z1363 u28 28) u59 59),(R u79 Z2412 79),Z3668⟩,⟨Z705,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2771,Z3876⟩,⟨Z944,(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122),Z4020⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4158,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1193 32),(R u37 Z2278 37),Z3495⟩,⟨Z478,(R u85 Z1475 85),(R u108 Z2467 108),Z3722⟩,⟨(R u32 Z791 32),(R u36 Z1728 36),Z2804,Z3904⟩,⟨(R (R Z1011 u28 28) u52 52),Z1983,Z3166,Z4041⟩⟩,⟨⟨(R Z162 u12 12),Z1235,Z2342,Z3566⟩,⟨(R u76 Z547 76),(R u32 Z1516 32),(R Z2588 u122 122),Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1814 u100 100) u115 115),(R (R Z2881 u52 52) u64 64),Z3952⟩,⟨(R u21 Z1044 21),(R u36 Z2029 36),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4062 u60 60)⟩⟩,⟨⟨(R Z296 u69 69),Z1296,Z2370,Z3617⟩,⟨Z650,(R u63 (R u32 Z1557 32) 63),(R (R Z2697 u100 100) u115 115),Z3827⟩,⟨Z920,(R u101 Z1895 101),(R u57 Z2924 57),Z3997⟩,⟨(R u21 Z1082 21),(R u57 Z2076 57),Z3321,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4137,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),Z3422⟩,⟨Z406,(R Z1367 u59 59),(R Z2429 u127 127),Z3689⟩,⟨(R Z720 u74 74),(R u37 (R u1 Z1672 1) 37),Z2778,Z3880⟩,⟨(R u51 Z954 51),(R u101 Z1939 101),(R u108 Z3095 108),Z4025⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4165 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1200 32),(R u101 Z2311 101),Z3509⟩,⟨Z512,(R u85 Z1487 85),(R u108 Z2480 108),Z3742⟩,⟨(R u79 (R u76 Z804 76) 79),Z1757,(R u51 Z2813 51),Z3909⟩,⟨Z1016,(R u101 Z1988 101),(R Z3183 u58 58),Z4046⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1248 57),Z2346,Z3572⟩,⟨Z554,Z1532,(R Z2593 u122 122),Z3783⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 Z1840 36) u44 44),Z2897,Z3957⟩,⟨(R u85 Z1062 85),Z2045,(R u63 (R Z3237 u59 59) 63),Z4083⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1311 u28 28) u58 58),Z2374,Z3632⟩,⟨(R Z669 u69 69),(R u63 Z1566 63),(R u37 (R u21 Z2719 21) 37),Z3831⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4001⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),Z3326,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
