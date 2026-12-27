import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2753176 : Store4 := (node (node (node (node (node (lf 57349) (lf 828761849185206420) (lf 1062977070777794724) (lf 1925283)) (node (lf 11342651529) (lf 15503909063) (lf 1859763) (lf 16643981419)) (node (lf 14429642899) (lf 6510223377) (lf 3227925) (lf 14429642899)) (node (lf 127004935774343) (lf 123709890977949) (lf 92368640737296) (lf 127004935774343))) (node (node (lf 4630585349) (lf 12416524441) (lf 16712016103) (lf 14228553812)) (node (lf 1812111379) (lf 127557309087880) (lf 136905708339384) (lf 1812111379)) (node (lf 102814874558611) (lf 14430134419) (lf 3309863) (lf 102814874558611)) (node (lf 8560081976655523119240) (lf 69825498701855) (lf 125354526933016) (lf 8560081976655523119240))) (node (node (lf 4764803079) (lf 17114325179) (lf 893029) (lf 16644595832)) (node (lf 1243039678052057092) (lf 6241755205) (lf 69827176546398) (lf 1243039678052057092)) (node (lf 811043) (lf 1761367) (lf 3293509) (lf 811043)) (node (lf 15906218149) (lf 140202699612375) (lf 1278059) (lf 15906218149))) (node (node (lf 22541666164741) (lf 13758931077) (lf 1144045712696787118) (lf 139652339056726)) (node (lf 117110136283269) (lf 7449862223) (lf 3187075) (lf 117110136283269)) (node (lf 125906229502117) (lf 14967087323) (lf 3293535) (lf 125906229502117)) (node (lf 401455) (lf 15504023779) (lf 16643981342) (lf 401455)))) (node (node (node (lf 1106053) (lf 12819308695) (lf 61029808136231) (lf 12080971816)) (node (lf 1171471) (lf 118211393151111) (lf 16712130791) (lf 139654620758136)) (node (lf 13745439023113) (lf 14027432081) (lf 3211543) (lf 13745439023113)) (node (lf 1384489) (lf 123709890863261) (lf 136349106503696) (lf 1384489))) (node (node (lf 4630814725) (lf 136901614280857) (lf 16712016041) (lf 15436513382)) (node (lf 10134659219) (lf 876621) (lf 1007707) (lf 10134659219)) (node (lf 720662262378037388) (lf 51132995510293) (lf 3244331) (lf 720662262378037388)) (node (lf 163834346455074) (lf 69825364418639) (lf 136349643374616) (lf 163834346455074))) (node (node (lf 9597689991) (lf 507952) (lf 1957999) (lf 125358553464916)) (node (lf 99516339626131) (lf 14832771277) (lf 141304358756543) (lf 99516339626131)) (node (lf 1859747) (lf 51682885550102) (lf 3260743) (lf 1859747)) (node (lf 4228259887) (lf 6510329948) (lf 286750) (lf 4228259887))) (node (node (lf 9731907719) (lf 125908377247941) (lf 7248412720) (lf 15772418144)) (node (lf 17044108140551) (lf 16040730831) (lf 3260675) (lf 17044108140551)) (node (lf 8412526037914533249156) (lf 14698569883) (lf 3228003) (lf 8412526037914533249156)) (node (lf 97318390276241) (lf 59930162520101) (lf 1474595) (lf 97318390276241)))) (node (node (node (lf 1335431) (lf 1107989974287270054) (lf 60480052314150) (lf 123156577386536)) (node (lf 26939175854089) (lf 14027382981) (lf 17114783959) (lf 26939175854089)) (node (lf 1677885448) (lf 6107603027) (lf 3195173) (lf 1677885448)) (node (lf 22542538801160) (lf 53332690034775) (lf 10200834072) (lf 22542538801160))) (node (node (lf 11074117765) (lf 16845856923) (lf 909419) (lf 17047126142)) (node (lf 12013723795) (lf 1794253) (lf 1144052309766652090) (lf 12013723795)) (node (lf 88521223381137) (lf 414377900465750036) (lf 3227955) (lf 88521223381137)) (node (lf 1532079) (lf 105784551419033653416149022) (lf 11275567144) (lf 1532079))) (node (node (lf 11208351879) (lf 1859779) (lf 8523735119) (lf 136353669906516)) (node (lf 99516339658901) (lf 15906611405) (lf 9445881521099734106302) (lf 99516339658901)) (node (lf 1315106069256880132) (lf 1108007568553951382) (lf 3244363) (lf 1315106069256880132)) (node (lf 11879702671) (lf 1153045214564942032) (lf 1597470) (lf 11879702671))) (node (node (lf 92918464454789) (lf 1630279) (lf 811091) (lf 15301697636)) (node (lf 47830836371463) (lf 16040714383) (lf 3350935) (lf 47830836371463)) (node (lf 56628003282983) (lf 6510321755) (lf 3309935) (lf 56628003282983)) (node (lf 12550840499) (lf 59380406698020) (lf 14228414548) (lf 12550840499)))) (node (node (node (lf 873787397950718084) (lf 1107989973884518550) (lf 9076870068535266164902) (lf 15771959336)) (node (lf 7674566190327676371080) (lf 127557309087940) (lf 2023639) (lf 7674566190327676371080)) (node (lf 828746454143238280) (lf 14430150867) (lf 3326245) (lf 828746454143238280)) (node (lf 101716168319113) (lf 69825498701911) (lf 13087473688) (lf 101716168319113))) (node (node (lf 7231862348606289805445) (lf 8523341871) (lf 1958123) (lf 15302418532)) (node (lf 1220629) (lf 1053962173398220994) (lf 893021) (lf 1220629)) (node (lf 1335331) (lf 120960574963860) (lf 3277119) (lf 1335331)) (node (lf 11879686309) (lf 140202833862875) (lf 14362574934) (lf 11879686309))) (node (node (lf 7305658333200028598407) (lf 1459212463857246212) (lf 110621361574202983892762670) (lf 126458199326806)) (node (lf 117110136316053) (lf 6376005711) (lf 17249059064) (lf 117110136316053)) (node (lf 99517145063557) (lf 6376104027) (lf 3342673) (lf 99517145063557)) (node (lf 16040452239) (lf 1153045214430625952) (lf 15301640222) (lf 16040452239))) (node (node (lf 11342520453) (lf 1468229558850871302) (lf 2056419) (lf 15435915366)) (node (lf 118207768879251) (lf 53331750412305) (lf 3293449) (lf 118207768879251)) (node (lf 11745435815) (lf 6510321741) (lf 3219847) (lf 11745435815)) (node (lf 12550824083) (lf 1062977070778040516) (lf 15302156388) (lf 12550824083))))) (node (node (node (node (lf 155653) (lf 99517749035156) (lf 1892455) (lf 16644333688)) (node (lf 147339658502148) (lf 14430036103) (lf 1728691) (lf 16644923512)) (node (lf 14429642887) (lf 12396644407632502292496) (lf 3277077) (lf 14429642887)) (node (lf 15503581351) (lf 121510733455517) (lf 12080775184) (lf 15503581351))) (node (node (lf 4630618117) (lf 16711622825) (lf 15638257833) (lf 14362771542)) (node (lf 3422724115) (lf 127557309071496) (lf 140754200363192) (lf 3422724115)) (node (lf 120407060603027) (lf 14698569875) (lf 3326247) (lf 120407060603027)) (node (lf 8560118005452542083208) (lf 69825364451415) (lf 126454038577176) (lf 8560118005452542083208))) (node (node (lf 2617434119) (lf 17114325167) (lf 893005) (lf 17047249022)) (node (lf 86321931657363) (lf 7315497029) (lf 69827176546366) (lf 86321931657363)) (node (lf 1351843) (lf 51682885648454) (lf 3342661) (lf 1351843)) (node (lf 15906218125) (lf 140202699579599) (lf 1925276) (lf 15906218125))) (node (node (lf 22541666230281) (lf 15369674949) (lf 7382859856) (lf 125359358771296)) (node (lf 1237015) (lf 6375989263) (lf 3195139) (lf 1237015)) (node (lf 125906229436549) (lf 16846135515) (lf 3318163) (lf 125906229436549)) (node (lf 3288670225) (lf 8634112179769926238370) (lf 17046683678) (lf 3288670225)))) (node (node (node (lf 1204357) (lf 12416508055) (lf 60480052543558) (lf 13087604776)) (node (lf 17043571204103) (lf 127007486173319) (lf 16712130775) (lf 17043571204103)) (node (lf 1677901844) (lf 15101206673) (lf 3277079) (lf 1677901844)) (node (lf 26940786663461) (lf 121510330736797) (lf 139647641436176) (lf 26940786663461))) (node (node (lf 10000343173) (lf 1116994424494424216) (lf 1117020816129425576) (lf 1474667)) (node (lf 12013707411) (lf 876623) (lf 8523833435) (lf 12013707411)) (node (lf 990878240020267148) (lf 50583239802948) (lf 3260715) (lf 990878240020267148)) (node (lf 1433773) (lf 52232641437727) (lf 139648178307096) (lf 1433773))) (node (node (lf 10134560903) (lf 1614019) (lf 8523735143) (lf 126458065109076)) (node (lf 117108525670547) (lf 15906513101) (lf 140204578824383) (lf 117108525670547)) (node (lf 1351717) (lf 122609976533143) (lf 3342663) (lf 1351717)) (node (lf 7449485359) (lf 6510329936) (lf 1335326) (lf 7449485359))) (node (node (lf 92919001325703) (lf 125907840311429) (lf 1007715) (lf 136354475212896)) (node (lf 47830836387863) (lf 14966972615) (lf 3293443) (lf 47830836387863)) (node (lf 8412526040113556504708) (lf 9224371956933029675162) (lf 3309923) (lf 8412526040113556504708)) (node (lf 1466419) (lf 55531981545509) (lf 1474723) (lf 1466419)))) (node (node (node (lf 1597575) (lf 1107989974287270038) (lf 9076870068535266394310) (lf 125355600674856)) (node (lf 216182128902242312) (lf 13356277897) (lf 2089207) (lf 216182128902242312)) (node (lf 88520954929301) (lf 5704933395) (lf 3227941) (lf 88520954929301)) (node (lf 26391030841352) (lf 69825498701915) (lf 10939990040) (lf 26391030841352))) (node (node (lf 11074183301) (lf 1126004372998078618) (lf 876643) (lf 14228676692)) (node (lf 14161207443) (lf 1695939) (lf 8255283293) (lf 14161207443)) (node (lf 123705863938201) (lf 50583239688212) (lf 3277107) (lf 123705863938201)) (node (lf 1925295) (lf 105785658228184424664121374) (lf 1474716) (lf 1925295))) (node (node (lf 11208417415) (lf 1613893) (lf 8523735087) (lf 139652204838996)) (node (lf 117108525703317) (lf 15906480269) (lf 9445881521099733975230) (lf 117108525703317)) (node (lf 99517413531813) (lf 1108003719927611542) (lf 3293515) (lf 99517413531813)) (node (lf 12819226791) (lf 1013431976714698912) (lf 14227767326) (lf 12819226791))) (node (node (lf 9731907717) (lf 56630687948871) (lf 67076786634802) (lf 15772450916)) (node (lf 10256524826167014998022) (lf 8781650092566125265038) (lf 3178761) (lf 10256524826167014998022)) (node (lf 56627600613383) (lf 6241869909) (lf 3342703) (lf 56627600613383)) (node (lf 12148170899) (lf 55531914428452) (lf 14362001443) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 12416622761) (lf 9076870067985174806694) (lf 136350717116456)) (node (lf 7674638256168252833928) (lf 114362498449544) (lf 2039929) (lf 7674638256168252833928)) (node (lf 828750302635278472) (lf 14698586323) (lf 3211559) (lf 828750302635278472)) (node (lf 128105521160357) (lf 53332690001951) (lf 116558433779736) (lf 128105521160357))) (node (node (lf 1006706695) (lf 8523341855) (lf 1925347) (lf 15436636262)) (node (lf 46730922074131) (lf 5436448837) (lf 8188166236) (lf 46730922074131)) (node (lf 303139) (lf 117112082825364) (lf 3350935) (lf 303139)) (node (lf 11879686285) (lf 123710025162959) (lf 15033663584) (lf 11879686285))) (node (node (lf 1122313) (lf 1459221259950268420) (lf 140203773452495) (lf 14362173526)) (node (lf 99516339626117) (lf 7449747535) (lf 17249059040) (lf 99516339626117)) (node (lf 125906229469349) (lf 6376087635) (lf 3178845) (lf 125906229469349)) (node (lf 1450033) (lf 1859683) (lf 15435874334) (lf 1450033))) (node (node (lf 92919001391241) (lf 14430101703) (lf 2056403) (lf 15772467302)) (node (lf 10268893319) (lf 5436465169) (lf 3293453) (lf 10268893319)) (node (lf 127005338443943) (lf 6241820749) (lf 83572547584016) (lf 127005338443943)) (node (lf 101716973625493) (lf 1062977070778040484) (lf 15436374118) (lf 101716973625493))))) (node (node (node (node (lf 155655) (lf 101167217803412) (lf 61029808365639) (lf 17046683683)) (node (lf 86321394720901) (lf 15503777927) (lf 1126035161941164210) (lf 17046683755)) (node (lf 963853893275631750) (lf 15101206735) (lf 3293461) (lf 963853893275631750)) (node (lf 15503515783) (lf 123709890928845) (lf 13087408144) (lf 15503515783))) (node (node (lf 2483200005) (lf 16711622809) (lf 16712016101) (lf 15033860192)) (node (lf 5570207763) (lf 647245) (lf 2056315) (lf 5570207763)) (node (lf 119859250946194) (lf 8043744303020015894674) (lf 3162411) (lf 119859250946194)) (node (lf 8560118009301034123400) (lf 52232909938719) (lf 10201423896) (lf 8560118009301034123400))) (node (node (lf 4764917767) (lf 139650796044462) (lf 7315693645) (lf 117661971955796)) (node (lf 99516071190675) (lf 7315628109) (lf 69827176415294) (lf 99516071190675)) (node (lf 1368227) (lf 51682885648406) (lf 3211591) (lf 1368227)) (node (lf 1062946280693858444) (lf 1843297) (lf 16644276344) (lf 1062946280693858444))) (node (node (lf 9739988966106397196292) (lf 14295801989) (lf 7382859824) (lf 126458870415456)) (node (lf 17044108140563) (lf 14027448519) (lf 3227907) (lf 17044108140563)) (node (lf 6641602578041397330052) (lf 14832853147) (lf 3342687) (lf 6641602578041397330052)) (node (lf 401449) (lf 1876069) (lf 11274616867) (lf 401449)))) (node (node (node (lf 1335429) (lf 12819161239) (lf 60480052543526) (lf 116559507521576)) (node (lf 9961593105864873598982) (lf 127008023044231) (lf 2040055) (lf 9961593105864873598982)) (node (lf 13745371906056) (lf 1728595) (lf 3293463) (lf 13745371906056)) (node (lf 22542605918217) (lf 1008927827197264028) (lf 10470227992) (lf 22542605918217))) (node (node (lf 11074084997) (lf 16845889723) (lf 1925227) (lf 1925300)) (node (lf 14161191059) (lf 1486246157188972620) (lf 17114816731) (lf 14161191059)) (node (lf 990879889489035404) (lf 50583239802900) (lf 3309867) (lf 990879889489035404)) (node (lf 1532077) (lf 69825364418591) (lf 1277982) (lf 1532077))) (node (node (lf 11208302727) (lf 1630403) (lf 7449927759) (lf 14227955796)) (node (lf 117110136283283) (lf 14832738501) (lf 140203773386943) (lf 117110136283283)) (node (lf 55528088969221) (lf 1108007568553951430) (lf 3162443) (lf 55528088969221)) (node (lf 4228243495) (lf 6510313552) (lf 11274616862) (lf 4228243495))) (node (node (lf 10268778631) (lf 125908377182341) (lf 1007699) (lf 139653010145376)) (node (lf 47830433718279) (lf 16040714439) (lf 3318163) (lf 47830433718279)) (node (lf 1368103) (lf 1810525) (lf 3342691) (lf 1368103)) (node (lf 168228701880338) (lf 59930162274341) (lf 1597475) (lf 168228701880338)))) (node (node (node (lf 1335443) (lf 1107986675349635222) (lf 9076870068535266394278) (lf 126455112319016)) (node (lf 360314359609671692) (lf 15637995657) (lf 16577781975) (lf 360314359609671692)) (node (lf 720660063086346376) (lf 6107619411) (lf 3260709) (lf 720660063086346376)) (node (lf 26391030824968) (lf 53332690034719) (lf 92369177608216) (lf 26391030824968))) (node (node (lf 13221666949) (lf 1564735) (lf 1007723) (lf 14362894422)) (node (lf 14161240211) (lf 1794255) (lf 1007725) (lf 14161240211)) (node (lf 123705863938193) (lf 117112149942421) (lf 3309875) (lf 123705863938193)) (node (lf 1925307) (lf 105785658223678075989245982) (lf 1597596) (lf 1925307))) (node (node (lf 13355901063) (lf 55531042086981) (lf 69826438291535) (lf 123159664394326)) (node (lf 99516071190661) (lf 1695823) (lf 9408965512754617893054) (lf 99516071190661)) (node (lf 95119098552453) (lf 1108007568553853078) (lf 3342667) (lf 95119098552453)) (node (lf 16040452263) (lf 1153045214564941984) (lf 14362001438) (lf 16040452263))) (node (node (lf 92919001325701) (lf 56630687883271) (lf 2023635) (lf 136354743648356)) (node (lf 10256777031044682629126) (lf 1712209) (lf 3211529) (lf 10256777031044682629126)) (node (lf 10846892702916925472774) (lf 53332555767885) (lf 3252619) (lf 10846892702916925472774)) (node (lf 1532083) (lf 59380406452260) (lf 14362632278) (lf 1532083)))) (node (node (node (lf 1409359877) (lf 12416622745) (lf 15638257893) (lf 139649252048936)) (node (lf 1204243) (lf 1044949476048404616) (lf 140754200477928) (lf 1204243)) (node (lf 828750302635262088) (lf 14295916691) (lf 3227943) (lf 828750302635262088)) (node (lf 6789194545579406164104) (lf 69825498701903) (lf 117657945423896) (lf 6789194545579406164104))) (node (node (lf 1543577607) (lf 69823216607263) (lf 2056427) (lf 1597547)) (node (lf 46730922074117) (lf 6241787981) (lf 2089087) (lf 46730922074117)) (node (lf 319523) (lf 990909030104334484) (lf 3178821) (lf 319523)) (node (lf 15906250925) (lf 140202833862871) (lf 15302099044) (lf 15906250925))) (node (node (lf 13745036271623) (lf 14295867589) (lf 140203773452463) (lf 15772336214)) (node (lf 117108525670533) (lf 6375989319) (lf 17249009888) (lf 117108525670533)) (node (lf 125905424130181) (lf 8255168603) (lf 3211615) (lf 125905424130181)) (node (lf 3288719401) (lf 6913040483) (lf 876574) (lf 3288719401))) (node (node (lf 10268844169) (lf 15503843527) (lf 2056371) (lf 136354877866086)) (node (lf 118207768879239) (lf 6510223437) (lf 3293455) (lf 118207768879239)) (node (lf 11342766215) (lf 12839366271999406669900) (lf 9663922192) (lf 11342766215)) (node (lf 101167217918116) (lf 1044961022799544484) (lf 1925155) (lf 101167217918116))))) (node (node (node (node (lf 1161947396767268868) (lf 12819308711) (lf 56631493189671) (lf 17046986878)) (node (lf 95118293082253) (lf 127008023109831) (lf 17114800375) (lf 17047576702)) (node (lf 1253401) (lf 15101206733) (lf 3326229) (lf 1253401)) (node (lf 8486285992611741450374) (lf 123709890928797) (lf 116557896908816) (lf 8486285992611741450374))) (node (node (lf 4630683653) (lf 101716973658265) (lf 15638241449) (lf 15302295652)) (node (lf 3422740499) (lf 745549) (lf 1040507) (lf 3422740499)) (node (lf 121506840682645) (lf 1744981) (lf 3195179) (lf 121506840682645)) (node (lf 876591) (lf 69825364451359) (lf 15771828248) (lf 876591))) (node (node (lf 4765048839) (lf 516145) (lf 130307833036972) (lf 123159530176596)) (node (lf 117108257235091) (lf 14027432133) (lf 69826371108926) (lf 117108257235091)) (node (lf 1466531) (lf 47834259308566) (lf 3227975) (lf 1466531)) (node (lf 3288719399) (lf 53332622934096) (lf 17046929534) (lf 3288719399))) (node (node (lf 9740061023700435124228) (lf 15369543813) (lf 7382630448) (lf 15033262176)) (node (lf 47830433718291) (lf 14966989007) (lf 3252619) (lf 47830433718291)) (node (lf 8412490009117514285188) (lf 16846151899) (lf 3162467) (lf 8412490009117514285188)) (node (lf 401425) (lf 59930162520133) (lf 11275624488) (lf 401425)))) (node (node (node (lf 1597573) (lf 855785096216887446) (lf 56631426072614) (lf 117659019165736)) (node (lf 113261375774854) (lf 8486466157489704943750) (lf 17114783975) (lf 113261375774854)) (node (lf 1677901832) (lf 5839167571) (lf 3178789) (lf 1677901832)) (node (lf 26391030841380) (lf 1826911) (lf 10200793112) (lf 26391030841380))) (node (node (lf 13221568645) (lf 12550824091) (lf 893035) (lf 16644472952)) (node (lf 10403111059) (lf 1679555) (lf 17114816699) (lf 10403111059)) (node (lf 279240221072211982) (lf 46734747664404) (lf 3326251) (lf 279240221072211982)) (node (lf 1925293) (lf 69825364353055) (lf 1335452) (lf 1925293))) (node (node (lf 13355786375) (lf 1728707) (lf 7449927727) (lf 15772319828)) (node (lf 86321931657349) (lf 15906480325) (lf 9445881521099734106334) (lf 86321931657349)) (node (lf 1315073083908046852) (lf 999917328870719638) (lf 3195211) (lf 1315073083908046852)) (node (lf 7449600047) (lf 141302345474257) (lf 1474590) (lf 7449600047))) (node (node (lf 11342520455) (lf 8412670172895966150788) (lf 1007667) (lf 126459138850916)) (node (lf 47830836371475) (lf 16040845519) (lf 3326211) (lf 47830836371475)) (node (lf 25841275035655) (lf 53332555817045) (lf 3285391) (lf 25841275035655)) (node (lf 1482931) (lf 59380406698052) (lf 1597603) (lf 1482931)))) (node (node (node (lf 1597587) (lf 1107989974287171734) (lf 9076843046387410583718) (lf 11275165736)) (node (lf 360314359609671688) (lf 15638077577) (lf 2023655) (lf 360314359609671688)) (node (lf 828750302635278484) (lf 5839151123) (lf 3309861) (lf 828750302635278484)) (node (lf 92919941079177) (lf 53332690001999) (lf 12080840728) (lf 92919941079177))) (node (node (lf 13221798021) (lf 4228243487) (lf 1941739) (lf 15033983072)) (node (lf 7748434236364146507923) (lf 1794243) (lf 1007709) (lf 7748434236364146507923)) (node (lf 123705863905425) (lf 120960574963908) (lf 3211583) (lf 123705863905425)) (node (lf 1053944579064430754) (lf 123710025195735) (lf 14228357204) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 55531042021381) (lf 69826438291503) (lf 125358687682646)) (node (lf 117108257235077) (lf 5436465223) (lf 141304358969569) (lf 117108257235077)) (node (lf 125905692598437) (lf 9076798001593970114710) (lf 3244369) (lf 125905692598437)) (node (lf 16040583343) (lf 1153045214564843680) (lf 15033171998) (lf 16040583343))) (node (node (lf 10268778629) (lf 1468220762757849094) (lf 2023603) (lf 139653278580836)) (node (lf 10268893331) (lf 6510223439) (lf 3227913) (lf 10268893331)) (node (lf 10847144907794593103878) (lf 6510321749) (lf 3187075) (lf 10847144907794593103878)) (node (lf 1466515) (lf 128108474179749) (lf 15033720928) (lf 1466515)))) (node (node (node (lf 2483101701) (lf 16711622837) (lf 128108608659625) (lf 1597620)) (node (lf 1543675923) (lf 127556637982856) (lf 140754200477880) (lf 1543675923)) (node (lf 1269787) (lf 14698602707) (lf 3260711) (lf 1269787)) (node (lf 8560118009301034123428) (lf 53332689936415) (lf 123155503644696) (lf 8560118009301034123428))) (node (node (lf 2617319431) (lf 1432213954964602910) (lf 1941613) (lf 1925315)) (node (lf 1243006692703223812) (lf 7315529805) (lf 69827243532351) (lf 1243006692703223812)) (node (lf 417827) (lf 120960574849172) (lf 3227973) (lf 417827)) (node (lf 11611185293) (lf 140202833862863) (lf 15436316774) (lf 11611185293))) (node (node (lf 22541666164743) (lf 15369609413) (lf 1076488969238724782) (lf 136353804124246)) (node (lf 117110136348821) (lf 7449731143) (lf 3162371) (lf 117110136348821)) (node (lf 99517413499013) (lf 4501428942933745877018) (lf 3277151) (lf 99517413499013)) (node (lf 3288719377) (lf 13060772241828668530722) (lf 1925150) (lf 3288719377))) (node (node (lf 11342585993) (lf 13893165191) (lf 1859795) (lf 139653412798566)) (node (lf 14429659287) (lf 5436448785) (lf 3178773) (lf 14429659287)) (node (lf 15503532199) (lf 123709890978005) (lf 10939924496) (lf 15503532199)) (node (lf 101167217918100) (lf 1062975421309026468) (lf 1335403) (lf 101167217918100))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2e13983970685 0x83e1078477042d 0x57e06d815f0409 0x81210bc1ef0425) (w 0x1a3e06d868d82b2 0xd12348c4a70989 0x11b41954693861e 0x11b426246958976)) (q (w 0x1a66211829c8d2f 0xd3234dc39b0691 0xf2234ec4910786 0x120420a469f86f2) (w 0x112c261447788ee 0x1a8e187832c8d43 0x7fa352c49106a1 0xd520ccc2030332))) (q (q (w 0x9ec1a7c34f08ea 0x99419d43558776 0x3ac34d46a781c2 0x147e2b7851e8d37) (w 0x128a354c3dd0815 0x15e42a744a38852 0x1ab621383f88d57 0xa0424a817f082d)) (q (w 0x1ac614084168d5f 0xcda359c28106a5 0x19cc0db46b584ba 0x1ade0a1815302b6) (w 0x1ae61de8283069d 0x16da284c50901e5 0xcfa35dc5b301b2 0x123425046bd84ba)))) (q (q (q (w 0x1432360c4290d7f 0x98c31344ed89da 0x14b42b185528a1b 0x852361c1a9055a) (w 0x123424f46c582fa 0x1b260f981fe8d8f 0xa0c00c46cb819a 0x1b3e0a982048d9b)) (q (w 0x14be0d484f10a5d 0x84a368c3190671 0x5f402c46d38926 0x1b5611a824880b3) (w 0x1aec06880d30c41 0x87411086088d77 0xa7c16382a08daf 0x180c3208018858f))) (q (q (w 0xe2c065833e8c07 0x7dc00c464184ba 0x106624b84188db3 0x9040db46db82fe) (w 0x1b3612686cc8483 0x131236ec1330229 0x120c10a44ab8956 0x124c10a46df88ea)) (q (w 0x14b629681a88dc3 0x692243c487093d 0x852371c4230302 0x5fc24b82850db2) (w 0xc8c091836a8db3 0x172c2e880188247 0x172e24c821486d7 0x7fa2e8c145028e))))) (q (q (q (q (w 0x3dc00c46e583de 0x1212373c64301f6 0xe2c35e46e986c6 0x89410f85968dd7) (w 0x1bbe067811c8ddb 0x1282378c26307f9 0xe641e446f3843e 0x1bde11d82488deb)) (q (w 0x14a437cc57509c9 0x70422346fb800e 0x154237ec3f907fa 0x1be615680070df2) (w 0x80237fc5750aa1 0x13c4277470183de 0x13c60f980b689df 0x1c0e195847107dd))) (q (q (w 0x1b22382c1f50909 0x7d40db46c98192 0x1c2606d86e48e0f 0x1272385c4a70975) (w 0x794124470d8912 0x1c4625781b68e1f 0x1a389c0eb021d 0x12ea272c4e709ca)) (q (w 0x11041f744e78882 0x1c5e19584710e2b 0x1c661e483a10b9d 0x42a38dc063021d) (w 0xb0c25d471d81c6 0x1c8605c83328e3f 0x1212391c1ef03f9 0x5ec0db4725845a)))) (q (q (q (w 0x1bee37d81a882f7 0x6a2393c1610e45 0x11ac1f745298a52 0x15462a882ac8e53) (w 0x1c8a395c03303fd 0x87c10b472d843e 0x138426f80068e5f 0x138605c81fe89bf)) (q (w 0x1c42398c39b0b9d 0xe3c1e44711887a 0x79437b85d48e67 0x92411d85ce8e6b) (w 0x2e4085473783ca 0x1cee11d870e8e73 0x43a39ec2350e1d 0x9b41fe473f80b6))) (q (q (w 0xc740fb84848e83 0x1d1611284a08e87 0xd423a3c23b0989 0x8bc24247498632) (w 0x1aac2ae422f8462 0xed61da8231855a 0x1282355c0810239 0x114c260474b8452)) (q (w 0x1d3e129833e8e9b 0x1d1a3a8c3190675 0x440824747875a 0x11c42054753802a) (w 0x1d5e22584c08eab 0x1d660d581ad0489 0x1d6e00580090209 0x1cb23aec45d036d)))))) (q (q (q (q (q (w 0xd32395c1ef0e56 0xd4a3afc31f076e 0x126408087618642 0x1d9608086028ec7) (w 0x8523b3c4250941 0x8123b4c05500ae 0xbb4230476b8296 0x115422b86c28edb)) (q (w 0x115e1f0841488ab 0x61a3b7c4210941 0x1b7c109877183a6 0x1da43b847738906) (w 0x3fc1a982150426 0x1dd625384c08ee3 0x1dc42e8c0ff0ba1 0x1bbe03b86ee8ee3))) (q (q (w 0x1dde08d802b022d 0x8123bcc0d10409 0x105a015c02b005a 0xeb42d6477b809e) (w 0x36419d477d8d22 0x1e0624081fc8eff 0x1dfa3c1c48f082d 0x13bc00347858632)) (q (w 0x1e1e1de834e89df 0x9023c4c1850429 0x58c10042418486 0x1e3622484d08f17) (w 0x8523c7c1d50421 0x74e0f7821703a6 0x85a3c8c3dd0819 0xa141504793892e)))) (q (q (q (w 0x1e5e1de86a48f2b 0x1e660b68235041d 0x103a3cdc241042d 0x129c3a3479d87ba) (w 0x1e6e249879a8e8f 0x14fa029c0530421 0x1bfe12d82ad0dfe 0x50c01881bf02cd)) (q (w 0x12c621e84b08f3f 0x117a147c24d051d 0x9441f1445f8872 0xc96127832487c7) (w 0x61a137c24b04dd 0x10e42304187828a 0x111e21b844688c3 0x5920b3c14302cd))) (q (q (w 0x50c0b441658286 0x5ae0a1816a82d3 0x1db2397c48d0e5d 0x4f40ba476d8872) (w 0x5de09e817682eb 0x53a09fc13f03d9 0x10c422c414f8276 0xf7e21983de83db)) (q (w 0x1b8a0a8c13b02a1 0x181c373445980de 0x1b9e10f872a8dc7 0x1b02395c4890edd) (w 0x11d43b946c18446 0x1b6612686d88edf 0x1a22ac43108a9 0x138c00344eb89d6))))) (q (q (q (q (w 0x1e274800689c7 0x6a2274c5250351 0x14ac0d445258a4e 0x149e298813e8353) (w 0x4fa295c533027d 0x1534156413f8a6a 0x14ce2a782ac8a63 0xab229ac5530559)) (q (w 0x15a41ef42ad8aaa 0x153e2b683de8a9b 0xf7a2a9c56b07bd 0x15dc27443df8ace) (w 0x14c62bb853089d3 0x14421efc57707bd 0x15e427145118af2 0x14962bc852489c7))) (q (q (w 0x13da299c5790a65 0x15d428044f78aea 0x144e2ba85128a03 0x14fa28ec5750a39) (w 0x15d42a3453f8aea 0x149e2ba85268a8f 0x14522a6c5750a99 0x15bc2a445158ade)) (q (w 0x1e2b780068a93 0x13e20d4c56f0351 0x158c27d44f98ac6 0x13f62b184fc89f7) (w 0x1502282c5630a09 0x158c2b045418ac6 0x13ae2b184ea8aab 0x146229ac5630a69)))) (q (q (q (w 0x14ec29145198a76 0x141e29d85068a47 0x6229dc63f0031 0x93c00c42b38566) (w 0x92e1258018849f 0x622b0c5ed0031 0x93400c45638c7a 0x9461288018849b)) (q (w 0x62157c2af0031 0x182c00c42b7856e 0x15a631c80188acf 0x622b5c6330031) (w 0x18d400c456d8c86 0x15d631d80188adf 0x622bbc5990031 0x187c00c45798c6e))) (q (q (w 0x16162c280188b33 0xae200cc5b50031 0x17bc15c4017802e 0x3e00782b88b6b) (w 0x16d2009c0130571 0x180429d42b98c02 0xf8e0a483e28a77 0x158a2b0c1390ac1)) (q (w 0x52412845638bfe 0x153e0a0854e84a3 0xf7a2a9c1410aa5 0x5042a643df8282) (w 0x15362f385668283 0x15aa2b3c5f90ad1 0x181c2b645698be2 0x15b62fa856e8ad7))))))) (q (q (q (q (q (q (w 0x15da2b7c5fb0ae9 0x17dc2bc45758b26 0x15e62f585988aef 0x622bfc57f0b09) (w 0x12643b840198b5e 0x4c00b86028b0b 0x180a2ccc683001e 0x105a2dac0fb01ee)) (q (w 0x17be0bf85ed892e 0x11640d181b902d5 0x7fa22cc1810846 0x90436945f188fa) (w 0x17ee22586288bf3 0x8022ffc1e70491 0x5f4127460182b2 0xc74125460b8dbe))) (q (q (w 0x3ec07b854c8c3f 0x3ec07b85788c67 0x18de01981fc8c6b 0x53431cc53d04b1) (w 0x18ee1f883ef0a62 0x18f6102879f0259 0x18fe1f8846b0975 0x190e18983110df1)) (q (w 0x127a341c2fd0799 0x5cc37d47718916 0x1bdc2e9477382e2 0x10fc22484648f3f) (w 0x52c0b6818e8f43 0x12ae1c984aa8f47 0x1e9617b82fd0559 0xf223d3c0c90ad1)))) (q (q (q (w 0x7943cf47a9872a 0x10bc21884648f3f 0x4f409d818e8f57 0x3d4003850a8277) (w 0x64c05e80bb0086 0x3d609d8111021e 0x2f405d80e909dd 0x3d6088810f01ea)) (q (w 0x42a09ec36f0f51 0x11ca072c0bb01ca 0x39427247ad87ce 0x1e9407a806100be) (w 0xbf417b813d0aa2 0x92411d85e081eb 0x1ec61cf83ca8f5f 0x140a3d9c3750d05))) (q (q (w 0x37c19c47b5800e 0x1a7613d869c8f6f 0x1a1c00780130ad5 0x214039809a8f73) (w 0x17c074810e8f77 0x1ef61f8867681d3 0x1efe217843108c5 0xf323e0c1030ad5)) (q (w 0x14bc3d247c386ee 0x1f1625d83cd0952 0x1f1e22083770c7d 0xab423382e10795) (w 0x18ea3e4c7ab0f4a 0x1f1231dc46b0952 0x11042328249039e 0x17623e5c3770f56))))) (q (q (q (q (w 0x1f2c1e6813b01ea 0x3d63d5813b06ee 0x14bc3e283710f91 0x11a423282fd039e) (w 0x3d432484410492 0x3d60f2813b0f56 0x16f23e2c4350975 0x1f361b6833901be)) (q (w 0x14bc3e7c1cf0491 0x18ec25d83710f92 0x11a423282f705fa 0x18ee3d5813b0882) (w 0x14bc3e483950bb1 0xbf41e487ab0276 0x8dc2ec47c9879a 0x13523e4c7c90492))) (q (q (w 0x18ec3e447d18922 0x1f3407a832703ca 0xc9c18c81e50c76 0x1f2c31d40f581ea) (w 0x3d42f9865703ca 0x18ee0b7819281eb 0x1eda3b2c1030ec9 0x72c26147c98632)) (q (w 0x72c26347cb8392 0x7bc10141c98392 0x1254140834c8f9b 0x1f5621983f08fa7) (w 0x1c0a3e2c42f0f89 0x12ea3ebc44504aa 0x1ca622282bb0e52 0x103a3dac7b50181)))) (q (q (q (w 0x71c3c847d9808a 0x2f408841cb8396 0xf741f847db80c2 0x1f7e170840a8fbb) (w 0x9623ecc0430fb1 0xf741f747e18576 0xb0416283f48fc7 0x10d421884c08fcb)) (q (w 0x1fa616283ee8fcf 0x1f623f5c2810825 0xb6c26047d987ba 0x1f523f6c39d0796) (w 0xfa423947d5885e 0xdc12543e98966 0x1fbe01281908967 0x3c00b80130acd))) (q (q (w 0x53403081948fe3 0x1fd618c86b28fe7 0x1fde18c80df0679 0xd3a259c1430965) (w 0x24a3fcc0e3071e 0x8dc124408d811a 0x10bc21983ee8ff7 0xcec166838c8ffb)) (q (w 0x200600b824c8fff 0x1a5615d82bf0d29 0x15b2401c1dd0a59 0x197400b800f0026) (w 0x14e629c823e900b 0x1264141810306a5 0xc46188832a900f 0x59a3e9c3190fa5)))))) (q (q (q (q (q (w 0x1b9e10f87230dce 0x3a407287db09c9 0x202600984b281d3 0xe4e1ce83930a69) (w 0xe7634380170f71 0x1b923dcc16d0325 0x1104234480b8172 0x203e1bb83c8901b)) (q (w 0xd5e1ab847f082d 0x6238bc3770e2d 0x2002408c0df01c2 0x932400c27b0506) (w 0xc643534813819a 0xc2413082a28d4f 0x205625484ba8613 0xa8240bc281069d))) (q (q (w 0x9bc14f481980d2 0x33440842c7858e 0xc2603983089023 0xa621f1c43b07c5) (w 0xa6240dc2a1005e 0x33419d426f84de 0x18de31b81fe903b 0xa6a40fc1d708bd)) (q (w 0xd8c25848218096 0xa0c081834e9047 0x209e190824e904b 0x184a414c0df03fd) (w 0x77c3fd482b8436 0x1fee17a83cc83bf 0x102a416c1cb0491 0x692417c2db05ae)))) (q (q (q (w 0xf041a6483183b6 0x20d613181669067 0xf5a41bc0d103fd 0x112c3ba4839860a) (w 0x121e26b84869077 0x47241ec44108c9 0x1e2241fc07701aa 0x1343bd4789892e)) (q (w 0x210618c88068ef7 0xf22421c06d049d 0xc041e648458736 0x212622584c6908f) (w 0xf3409e85190f49 0x472425c257029e 0x20d2426c1170096 0x14f412d483584ca))) (q (q (w 0xe6c1e5484f89be 0x1e3e0eb878e90a3 0x1532429c31906a5 0x20d419f48558192) (w 0x1234029872e906b 0xf7438a405383de 0x215e14082988e5f 0xcda42cc253066d)) (q (w 0x98c19b485b8632 0x217e081885290bb 0xf2242ac0db10a9 0x130a430c3710722) (w 0xd6c1964863894e 0xf84242435b86b2 0xcdc01a833890cb 0x374132833e90cf))))) (q (q (q (q (w 0x116c13e841290d3 0x7040b2486b891e 0x706040811882cb 0x1aca436c45b0835) (w 0x98c19d46b3892a 0x9be40d826e90df 0x1c32114c22903fd 0xb3419d470d8842)) (q (w 0x1ffc19c48718672 0x21ce0f182488fff 0x21d61a6805506a1 0xfba144c289069d) (w 0x207c2694877896a 0x66c101481f899e 0x6043c1419b83fe 0xf4a3c1c28507c2))) (q (q (w 0x98c19f4879860e 0xce243ec0d910f7 0x70c223487f863a 0x220618e886e8387) (w 0x1aca441c1e508cd 0x98c14c48858642 0x22261bb832a910f 0xd4242dc26310b5)) (q (w 0x5941fc488b863e 0x68a0b2c47f07fa 0x31c440488d82fe 0x2246036811a911f) (w 0x4cc08b489381f6 0x11ec36a84d4912b 0x226624c8218912f 0x80244dc17f0429)))) (q (q (q (w 0x12643a4489d81b2 0x12342128744913f 0x2286040811a8e8b 0x5da451c1db0491) (w 0x56c38048a58a3a 0x1e40d148a78436 0x1cc14d48a98846 0xd4414688269157)) (q (w 0x842413c495069e 0xc3c1a348ad892e 0xb141ac82ac915f 0x1fd624a87f4858b) (w 0x128a382c4970e09 0xf842f744a38446 0xc1418380129163 0x124418f88329167))) (q (q (w 0x5540f481a0863f 0x3fc1a7407180e2 0x22c620f88b09067 0x117a35ac3850d69) (w 0x9e20ecc1d905e2 0x7bc11442f185ae 0x8ec34b83448453 0x79409d4697875a)) (q (w 0x40c362413b8bca 0x1b1610d86e48bcb 0x1b4a45ac3bd1065 0x3ec10a48b78daa) (w 0x31406a856102fa 0x3dc2b048b98d8a 0x8d43be48bb81f6 0x3542b0817d041e)))))))) (q (q (q (q (q (q (q (w 0x181410d80c501a2 0x1b1424c85f30926 0x22ec06a86008efb 0x22e410d81ef0efa) (w 0x1c92300c21b03de 0x54c0ad81b707c6 0x1c8a09cc5fd0272 0x4e40fe45fd8436)) (q (w 0x5fc10b81d3015a 0x4e610d81ef042a 0x5f409c86370ac1 0x1c7410d81ef042a) (w 0x4e605c86010b22 0x17242b0c0eb0d2d 0x124c24c86050be6 0x1b1430085910272))) (q (q (w 0xe3c1a241398276 0x60c22b413b89aa 0x164618c886e88af 0x1faa2e4c47f0de1) (w 0xe643ab45f387c2 0xddc3514601894e 0x60414284168c0b 0x1c7616583f88d2f)) (q (w 0x127e2468225093d 0x128624682230941 0xf62392c2210d55 0x125c22b477d85ce) (w 0x1abe1f086ae88af 0x17a23f5c0f91109 0xb4c0e141398272 0x14e10f80528387)))) (q (q (q (w 0x217a169c21b0d19 0x12642f245e98932 0xb1621782c48bcb 0x1f5a346c41f0d5d) (w 0x2422c46af86f6 0xaf4394445980de 0x1a561bd86948e53 0xb1e14f8035058d)) (q (w 0xab23b0c0a90ec1 0x20221b7c36f06ea 0x4e44274375802e 0x1b1e10f86c69013) (w 0x213e18b80e7068d 0x12123f8c6730fe1 0x39c1a2485f8926 0x3f407c856a910b))) (q (q (w 0x39c13986f881f3 0x1be609c86930686 0x22e6299855d0765 0xce4409c0e11025) (w 0xab41b9832a9177 0x22f609c84ef1012 0x1c7e1bd871f0655 0xcb419580270df5)) (q (w 0x13fc05f46fb8272 0x198245fc13909be 0x178a460c3a10736 0x230646085d50732) (w 0xf523aec4390eb9 0xa043af477d8efa 0x994455475f892a 0x3ac1d283449157))))) (q (q (q (q (w 0x23162a582789187 0x4e41d183a90d85 0x115609c8454918f 0x137a3b9c1390ee5) (w 0x4e400344df8272 0x138e09c84e2800f 0x13ba321c1390c85 0x4e427244ef8272)) (q (w 0x13ae09c84ea89cb 0x14ba296c1390a59 0x4e4294452f8272 0x13a609c84e88a53) (w 0x6a2292c1390a49 0x4e436141a98272 0x200e09c88028d87 0x1ed2074c13901d1))) (q (q (w 0x10742f941398272 0xc4092812a8be7 0x13ca3dac00b0066 0x5d2464c06709be) (w 0x15da465c5290a3a 0x19a400b800f0026 0x233e27782ac919b 0xc8424c810106a1)) (q (w 0x5ee0a2817a91a3 0x227a0e9c21d03a5 0x156c1be489f81fe 0xb64231437d8a62) (w 0x14222adc4510982 0x3ac085450989c6 0x235604f88be91a7 0x235e1cb83910aa1)))) (q (q (q (w 0x83c2fc81790e0d 0x35410e878a8e0f 0x236e12084d491b3 0xcfa44dc4971135) (w 0x106a46ec26501ae 0x2b429d48df82fe 0x10f431b81ff090a 0x151c13c453b8876)) (q (w 0x3442e148e18aa2 0x46c054811c91c7 0x239e25386a091cb 0x13423b3c48b0ecd) (w 0x18c0c944d18926 0x231627788c491d3 0x219a475c6f70bbd 0xef426a48ed8632))) (q (q (w 0x862477c439087a 0x12ea478c23501c6 0x1f84479c4a906e6 0x15ce29785728fc3) (w 0x1afa47ac44f0d85 0x186235fc62d043e 0x18b2214c6bf0852 0x10a40c481af0dce)) (q (w 0xffa0d7c6bf084a 0x2ec08644298296 0x95c1f946bf81ce 0x9d43ce46e7829a) (w 0x149c239479d82e6 0x18640f288ea8a4f 0x23a60e688e891d7 0x11a247bc30b07a5)))))) (q (q (q (q (q (w 0x3ac2ef48f983ca 0x139247ec69311f7 0x17c294813b062e 0x8dc38980eb00c2) (w 0x10b421c843d0bbe 0x23ba09dc493046a 0x8d409d865d0922 0x18642d388eb0d0e)) (q (w 0x18640f282490cd2 0x12a41ac84ba8277 0x10f426e84d08cd3 0xf1447586870872) (w 0x4ee11a81af0276 0xf241e583710f49 0x39c07684ee835f 0x79409d824889a3))) (q (q (w 0x86c10b413b8c32 0xc5c00e81388c33 0xd241a2810b0082 0x23f42ef871301d6) (w 0x179429d48eb8b4e 0x18b429dc21b03de 0x23ac32e84990276 0x19cc35b83fe8bcb)) (q (w 0x23ae02388ca8d6f 0x1ada477c1e10d85 0x19a4188844104a6 0x10dc0da81b306b2) (w 0x10de2f2813b0876 0xca428c814f07e9 0x129c1d484bb055a 0x179409d8189085a)))) (q (q (q (w 0x10ee22085a7017a 0x8d41d588ef0491 0x1a1c24984d50bbe 0x10b421c843d0876) (w 0x1abc21b85e5071e 0x4ec05c88a70ce6 0x23ec085442d8c5a 0x10b62d3865d085a)) (q (w 0x170a21bc6c50275 0x18b4327843701be 0xaf4231442d885a 0x19ea21bc4430976) (w 0x8ec10888e702fe 0x7bc24c85df048a 0x4ec0da81b30436 0x4ea0d9c42d097a))) (q (q (w 0x1a1c21684910a76 0x14b209dc62d0366 0xc3c38f41b38472 0x10b6471813a836b) (w 0x100221cc2451131 0x7fa21dc2950526 0x7bc09d821d085a 0x11ac206413b8c5a)) (q (w 0x10f62258757085b 0x103229dc2db0d85 0x1b0a2d3c1cd039e 0xbd414d42f985f2) (w 0x9e416f84668b87 0x3b4271854505e2 0xc3c349834301ce 0x17c076810c85e3))))) (q (q (q (q (w 0x177e0238192821b 0xd1c2f2c2790082 0x14cc156854509a2 0xb8416c84668c5b) (w 0x18b61ad862d0c9f 0xd0c32ec04511a9 0x22ba339c30f0d26 0x151c05f85e5013e)) (q (w 0x141e15685510a0e 0xcbc160862d05e1 0xbc63d5830f065a 0x14b2316c2dd068d) (w 0x9240c984eb039a 0x63a33dc10901da 0x2024195468782a2 0x119c23282bf058a))) (q (q (w 0x13bc28b86870812 0xd1c327827509d6 0x2f4187867b0d26 0x1ade0f287ab0176) (w 0x13442778275068d 0x96c1ac83108e3f 0x22ba188c543055a 0x5cc13a8193007a)) (q (w 0xcac16283ee82e7 0xb741ae855104aa 0xc3c33d8693068e 0x11cc21a80bb017a) (w 0x1c7c27584e5027e 0x5cc05d80bd061e 0x1fa4195417387ba 0x14ac23942c584aa)))) (q (q (q (w 0x1e423f4c4350a57 0x238e21887d5031a 0xab437c82730fbd 0x13ac09f8473086a) (w 0x1b0a37cc30f0e3e 0x11543c847df82e2 0x6343ea87de88ab 0x238c299418d88aa)) (q (w 0xb740c683b30aba 0x39c35f8693068e 0xf7418783730df2 0xcb416088d30f3a) (w 0x176c187832f04ae 0x95c178418d91a6 0x794201830f065e 0x1a2c1b7418d831a))) (q (q (w 0x13440f287ab05e2 0xcbc12b832d0216 0x17320c6c18d061e 0x6360c682f191a6) (w 0x5ce0c681e502e5 0x13bc1a3805f0bbd 0xb742f2436f89a2 0x11561878693068e)) (q (w 0x146c0bb81a70cf5 0x424076819309c6 0xc3c1b7854b08aa 0x1fa21b7c0bb017a) (w 0x17c08744558866 0x7941b745df81da 0x17320b9c18d02e6 0x230c2e6436f81d6))))))) (q (q (q (q (q (q (w 0xdbc1a38273055a 0xc3c1ee871f058a 0x5cc1b742c58c2e 0x10438985cc8cf7) (w 0x1a4c1a382dd118a 0x2f418782c50cf6 0x5ce0b9818d0176 0x6440ca81c702ed)) (q (w 0x71e0238190831b 0xb16076805f068e 0x3b433dc0e71011 0xcb419787db0582) (w 0x63235fc693061e 0x146c28b86b702a2 0x42435bc4e309d6 0x39c0b986bf017a))) (q (q (w 0x19ea35fc69301da 0x43419682c10fb6 0x42c187832f02e6 0x2f405d86b6821b) (w 0x5cc086810901da 0x19ee0f281948213 0x13bc162c1510589 0xb1400346b78a32)) (q (w 0x11ca162c4550a2a 0x1a1c09f84bf080e 0x231428b88030492 0x12fe087805f09d6) (w 0x1adc162837b0559 0xd6418780bd0176 0x42435f834705ba 0x1be61878173021a)))) (q (q (q (w 0x238e1d982a70621 0xb141a382dd097d 0x238c18780bd0176 0x15941a382dd058a) (w 0xc3c05e80bb0d6e 0x5cc08681090d7e 0xf3415d825a858b 0x2ec35b8543058a)) (q (w 0xcac0b9810d017a 0x1a1a162c30f0df2 0x96c15488030ee6 0x145c35b85430656) (w 0xd1c02f88c509d6 0x1c4c05d80bd061e 0x4340b986f9058a 0xc3c084834705ba))) (q (q (w 0x5440c841098d7e 0xaa60108808821b 0xbc2162c0210221 0x4241b742f18212) (w 0x19c0f38468897f 0xaa427a82bb0586 0x1734389804109c6 0xbc405d80bd02e6)) (q (w 0x42418784bf068e 0x13bc020810e82e7 0xb7430b82ad0553 0xcac1bd8359068e) (w 0xbc405d80bd02e6 0x42418784bf0d26 0x5ce15d83cc8213 0x3ac2e742f18656))))) (q (q (q (q (w 0x19fa271c693097f 0x13d610a84970926 0x4fa35bc7130b9d 0x134408546bf89d6) (w 0x62e0c587908df3 0x1dce16f82d71105 0x29c441c4b708e5 0xf7413982ad09de)) (q (w 0x1dcc47048e3808a 0x114160830f11c6 0x1a4c187834304ae 0xc3c197832d06e6) (w 0x29c00387e88ee7 0x1dcc21a843308e6 0xd0c022832f04ae 0x19ea003c693061e))) (q (q (w 0x1b923b9c0210052 0x238e06887e9843a 0x220a47dc21d0dc1 0x9cc053853d07be) (w 0xb0437f880904b6 0xdcc1878773008a 0xc3c1a1832d065e 0x1eaa003c0070d26)) (q (w 0x1e00387ab83ca 0x14a23efc2730fbd 0x238c2e348a5914a 0x10f43cc884891c7) (w 0x1e660c28416887b 0x6523f7c01d0fdd 0x79447ec01d004a 0x23ea339c67311ff)))) (q (q (q (w 0x254032490183de 0x10d42198472812b 0x1c08486729207 0x19ce47185aa800f) (w 0x14d2482c8030491 0x11bc260813f05be 0x14740c6413f8fce 0x14a429f825a88df)) (q (w 0x24262498218920f 0x242e1bd83730aa1 0x1972486c2370a51 0x1a4c1958343004e) (w 0x1040e3465d861e 0x10c01e8190838f 0x11a20c8c1c7068e 0xd1a0e3c2bb0586))) (q (q (w 0x147c0c6490f81e6 0x244e07d85769223 0x145a48ac3ad0bb9 0x10c086825b0a82) (w 0x416e8347007a 0x246600086ff122f 0xeac48dc0270dfd 0x71e0f281c7074a)) (q (w 0x64248ec3ad0b9d 0x28c35f87010296 0x2e42d28903043a 0x5ce0b9891a8e03) (w 0x6da214c43f0851 0x4ec37e41b78276 0x90609d82408dfb 0x17e23cdc13b0f35)))))) (q (q (q (q (q (w 0x4ec00745f98276 0x4e09d8012801f 0x200200bc13b002d 0x4ec45948018276) (w 0xdd609d83749167 0x5ea46dc13b11b5 0x4ec383417b8276 0x1c1e07b89128277)) (q (w 0x143c28a83df0a55 0x1f1448d835d02a2 0x64400280270652 0xc3c0c48007122e) (w 0x14f41ef84728a57 0xd7445e825b0146 0x624003830f1236 0x14221efc52b004e))) (q (q (w 0x1c0431548bd813e 0xf7c45e862c8e03 0x9c38080070a56 0xf7e18781890212) (w 0xd1c021803d0219 0x14ae0a88190821b 0x14ac45e8279068d 0x15742af85110a92)) (q (w 0xa9c161870b0766 0x42418783df054a 0x9c1948189000e 0x145416e810c8587) (w 0x1c0427f85030a62 0x4360028001017e 0xd1c1efc2dd11c1 0xb74487452b917a)))) (q (q (q (w 0x146c290853309da 0xc00e8025031a 0x542276c10d0a56 0x22fc28181910a2a) (w 0x624084830f017e 0x245c45e83468a07 0x15e228dc2a505ba 0xe5c0b94521801e)) (q (w 0xddc3e280070722 0x5ce18788890312 0x14940a88171031d 0x15742aa85111006) (w 0x5cc00382c30766 0xc3c0c4832b004e 0x14ae10e81fe8a23 0x62419581c7000d))) (q (q (w 0x7740c741c7861e 0x101c28c852f02a2 0x28c1a384730622 0x140c153835d013e) (w 0x1c0e382c30a22 0x624195802702e6 0xeac28d4173861e 0xc3c195802702e6)) (q (w 0x5ce0c480070212 0x11cc0c784070aa5 0x144c25b880302a2 0xd1c16e890b0a6a) (w 0xc3c45f88d50146 0x62400383590212 0xdec08688ff06f6 0x1c187817306b2))))) (q (q (q (q (w 0x14aa0b9c1890212 0x1694315890303d6 0x624084830f02e6 0x50423941738172) (w 0x218a0a0c4b70a52 0xd1c23984050366 0x43428188d50146 0xeb427683a90a6a)) (q (w 0xc3c1d184a7036a 0x624003810902e6 0x91c47e410d91fe 0x434218870110c6) (w 0x5cc0c48109061e 0x63c0e68248821b 0x77428c815102e7 0x12dc23981410a9e))) (q (q (w 0x10440b889068283 0xd1c28480a70282 0x246445c82dd05c2 0x5041d586fe8283) (w 0x1c1ad832f0212 0x434196837b0c0a 0xcba0a0c189061e 0x71e187810d0ee6)) (q (w 0x71c0a083a90dfd 0xdec003835b065e 0x624187810d065a 0x7ac10e8836821b) (w 0x169431589030b82 0x624084830f021a 0x64c01e8346821b 0x71e3b5863e8283)))) (q (q (q (w 0x72e3ef81cb031d 0x64423980a3117d 0xd7433483ed07ce 0x1b9c1ee818c83d7) (w 0x2fc000801d004a 0x72e0e5852c831b 0x64c0e7887300c9 0x14bc00281710f22)) (q (w 0x140440180bf0a0e 0xab429a825709ee 0xe44444860511ae 0x424003830f072e) (w 0xb0e0c4810d0d5e 0xc460ef80650325 0x1b0c45c84f71006 0x23843ef85510a6a))) (q (q (w 0x1404f834705ba 0xb740b7814087cf 0x141429884e91006 0x2fe05f88bf09fe) (w 0xf9c25387ad0e15 0x95c0f580bf0146 0x42418786a30656 0x62408686af000e)) (q (w 0x1f7c18841418586 0x13dc29a88030d86 0x3bc1a388e10aa2 0x3be00283591172) (w 0x5be40181730a59 0x11ba04ac0950329 0x7740f1852900ca 0x13e427d8083012a))))))))) (q (q (q (q (q (q (q (q (w 0x220a032c25702de 0x29c354806507d6 0xb6417182e1068e 0xc3c00280ef05ba) (w 0x62435780070212 0x43412b81410586 0xd1c40185e480cb 0x151c27280f10f3a)) (q (w 0x2562a885351172 0x77425b85270a51 0xf40c8819307d6 0xeac1a385090086) (w 0x95c032809505ba 0x4343578109061e 0x1c0a083590586 0xfa41f7403d8312))) (q (q (w 0xf7a021c3dd0396 0xb7429a804306b2 0x1404f80a3068e 0x14740c6404386b2) (w 0x244428540658a02 0x64445f80f3003a 0x25401280be812b 0xb841d583470d52)) (q (w 0x10c032890b05ba 0x424187803d065e 0x5041ac810d0d5e 0xfd2012c189000e) (w 0x6cc482403d8882 0x43435783a90a6a 0x1c012814106b2 0x1de42e040078312)))) (q (q (q (w 0x18ac3ea821d0296 0x62408480070b4a 0xeb42c74007821a 0x1c0848594804b) (w 0x19621182988087 0x148204ac441038d 0xeca05fc0170026 0x1532077c2a5054e)) (q (w 0x1c7a078c00f002e 0xc3c2cb86290176 0xe6c00385cc81e7 0x13bc02083468213) (w 0x229c04a85d8821b 0x1a8c05c839b0212 0x10a04ac39b0b9e 0x254084c21d0436))) (q (q (w 0x43438940958e62 0x43618780bb01d6 0xab20a0c3ab0b9d 0x1a8a0b7c8b9021a) (w 0x5ce08481ef09c2 0x9542cb814102dd 0x1a8c1958027012a 0x165a0c6c30f02e6)) (q (w 0x3b4404419182e6 0x2ec0b782dd068e 0xcac01380950322 0x3b60c686a3061e) (w 0x14a427981df00cd 0x3bc27284df0e26 0x3cc314856504ea 0x165c05d82711162))))) (q (q (q (q (w 0x13442b280ee80cf 0x189c033834701d6 0x1c0c680ed0b2e 0xc3c1958027012a) (w 0x9e02181730d46 0x5cc01383a50b9d 0x1aac09985b2804f 0x5cc30440678c4a)) (q (w 0x5cc03340ed800e 0x88404a86a30172 0x1aaa013c02701da 0xf741f940678266) (w 0x7bc08481fe812b 0x3be1bb802681db 0x3ce46980bd0219 0x234c2eb410d855a))) (q (q (w 0x18442cf86c50172 0x1e6a0b7c0ef000e 0x17dc0a981590e0e 0x1c308816f0bfa) (w 0x45a0b7c10901de 0x18f208bc83f0c66 0x4cc08b41738e4e 0x1c02185b101a2)) (q (w 0x10442ed41178212 0x38c10a889b02da 0x22e416e82e1115e 0x124c013837b06b2) (w 0x6360f78109022e 0x6460a287530429 0x9040a988a30339 0x5f40258211046a)))) (q (q (q (w 0x7bc2498191020a 0x234c2ba817d042a 0x1b1405c80c901b6 0x3bc0b7818d022e) (w 0xd040f781090926 0x436086858c8097 0x4320c8c6cf0481 0xd640c683ab0096)) (q (w 0x9c0b7837b01de 0x19e06880668097 0x64410840ef8212 0x462086c49303de) (w 0x112426a8081041a 0x5b40bf85bf0f22 0x229c2f885bd021a 0x23ea086c5af0926))) (q (q (w 0x44c00c818d82fa 0x7bc08680c501aa 0x6407d818c821b 0x43435580c501aa) (w 0xe3c08b804b01de 0x12e0b7810903de 0x3cc45c40ef8e62 0x3ce0138359055a)) (q (w 0xdec07785970282 0x1822086c04b004e 0x43409980070e4a 0x12c07786250b66) (w 0x15e4035811a8227 0x88406180cf0c6a 0x434089806b8266 0x189400386090b66)))))) (q (q (q (q (q (w 0x17f2025c04b01de 0xeac2f140ef82b6 0x3cc03385aa821b 0x18743188109021a) (w 0xddc336837b000e 0x9e02580270b8e 0x16c2e1404b901e 0x4ea033c1110796)) (q (w 0x64430c40f38482 0x1b82086c49301a2 0x15d2089c147028a 0x45e2c680c901b6) (w 0x3241b5411b8322 0x3ac2d6815f0322 0x85c10a817d0236 0x10c24981ef01e6))) (q (q (w 0x9c34980e30226 0x46c27185968237 0x12fc2cb411b804e 0x9c08d86930212) (w 0x41c32e832c8237 0x89c086413b861e 0x43630885f70b76 0x1e6c068813302e5)) (q (w 0x7040a0c1130b62 0x7bc0c6415b800e 0x34406280d50032 0x1c36b814102b6) (w 0x1c086836d01c6 0x43609d869301c6 0x182436b806b0381 0x38c08686250b66)))) (q (q (q (w 0x1b92035c0070d26 0x1ac08d410d8dae 0x3c2025c0270096 0x3ac2f1406b8026) (w 0x9c2d5869301e3 0x7bc44d40278096 0x12c47180268237 0x226c24085ee804f)) (q (w 0x9c318413b8846 0x5fc45640278096 0x43406885b08097 0x13ba021c0070086) (w 0x1be2086c0bb017a 0x940134141858a 0x1a8c16082ad0282 0x2e419783a90746))) (q (q (w 0x960768027061e 0x70407b80fb06d5 0x9c1d6822705a6 0x16b2021c043004a) (w 0x9c1d6804301a2 0x202c1974025804a 0x1bea021c109061e 0x4fa04fc09f0652)) (q (w 0x23842028473014e 0xb7c04f86a306e6 0x1a443ba81b50472 0xc3c1a18045094e) (w 0x94022c0270d26 0x247401340258086 0x1b5c0e04043804a 0x2e407180070c12))))) (q (q (q (q (w 0x10c1878693065e 0x15842e7409f804a 0x9404f8597014f 0xf243124025804e) (w 0x10c0228024804f 0x10e2298464804b 0x1afa022c6d90275 0x19c404e83ef04ae)) (q (w 0x170434780ef0ac6 0x27e3158433085e 0x9d433888b10cf1 0x3b61a387d504e2) (w 0x10c421a89150981 0x103433c413b804a 0x10cc218816d02fe 0x5d42068278827f))) (q (q (w 0x27a0a0c51f0a92 0x28c46985a501f6 0x17741a3814108aa 0x11cc09f821501c6) (w 0x69c1558435061e 0x1c30b84330862 0x7bc09d86850926 0x27e012862b0212)) (q (w 0x8540a780e301d9 0x422a813f0a2a 0x185c187809f000a 0x4ec3428493000e) (w 0x94315810903de 0x105c3b68414800b 0x961bb85ba800f 0xa6a04fc7470b9d)))) (q (q (q (w 0x111a076c30704c2 0x4261fe83fb059e 0x1b0a09dc7cb0085 0xe2400b413f8886) (w 0x23942bc41418702 0x11920adc1330dde 0x16620afc46905b6 0x10a0b7c3b9077e)) (q (w 0x1d1c2c7417383c2 0xa8c172828e831b 0x99c20041b5853e 0x9320e0c42702ba) (w 0x107c44641c78ed2 0xdec1b986c28397 0x89e07b821483d7 0x98613a8273119d))) (q (q (w 0x22b40fa875d08ed 0xa9e2138782854b 0x42a160c23b1091 0x38c21e40f181e2) (w 0x109424e42c3868a 0xb4e0368602858b 0xb7e133816307f9 0x5a2171c45d0829)) (q (w 0x5ec17143118066 0xb4a0bdc48f036e 0xe6c2e642d380ee 0xca622e845685c7) (w 0x1eba1acc44d11e9 0xda419243a383ca 0x7d43828233016a 0xda624a85f2816b))))))) (q (q (q (q (q (q (w 0x46a1d2c1ef11b1 0xc54461411b8436 0xeb624988da8753 0x6421abc49506ad) (w 0x10bc09f41918436 0xd662188358827f 0xa821d9c21f0e55 0xc1400743df80da)) (q (w 0x15cc0f643e7860e 0xefe1df883887d3 0x1a821f5c8450bc1 0x15842ec43ed885a) (w 0x12040fa817a87e7 0x5fc12088ad080b 0x10460d98248880f 0x5da216c23b0b99))) (q (q (w 0xcc19f4177807e 0xf8420e86f0885f 0x6a60d48538886b 0x5761f0815d0e81) (w 0x92a21ec0cb0af1 0x9a415c8013002e 0xae4126426984da 0x99412e831d0636)) (q (w 0xa8c19c827d050a 0x93a22ac4210542 0xc7420b877b028a 0xcfc017829308fe) (w 0x122421084550672 0x115618a83448527 0x11760f281e70b01 0x11be0f286f70bad)))) (q (q (q (w 0x3c2244c7370c11 0xae412740f18172 0x7760ee82488983 0x7720c5c18b0fb9) (w 0x5dc0c744df8472 0x1d5c23682c282ef 0x13860e781a88587 0x134200fc01f02a1)) (q (w 0x9cc35444d180c2 0x34c19f44e3889a 0xffe23f83fe89db 0x13be21382630539) (w 0x18c2279c1e11195 0x3c12740a7814e 0x13e62ff830289ef 0x4de09b85ff0b15))) (q (q (w 0x2212280c0e10ae9 0x4d447b4503862e 0x3c607886c48a0b 0x11fc23a84230d2d) (w 0x142607f86b28a0f 0x105a285c3bd0699 0x1062288c2810846 0x185a1abc357099a)) (q (w 0x19e433887ab0d1a 0xa0403244cd8cb6 0x94c33c87bf05ea 0x196c3d586170ffa) (w 0x3843c54065899a 0x148c3d58174899b 0x103402382770a96 0x10c40d382ab0816))))) (q (q (q (q (w 0x131a032c0650866 0x3fc10c41758476 0xb642388342834f 0x1f8c32c4277905e) (w 0x10ce02b82188557 0x14561dd827b0699 0x12541a6847f0835 0x142e248850a8a37)) (q (w 0x147e08181010495 0x76087801d0215 0xab203ec07d0b05 0xe6437a869f06e2) (w 0x14dc11f84a70fda 0x103a290c52f0a4a 0x1f64087803f0082 0x934127834c807f))) (q (q (w 0x148e1c78690881f 0xddc2b487f70031 0x1aec0ff452786da 0x188435d82288a57) (w 0x41605481048453 0x5260a28149082d 0x14ce1e183c1017d 0x174215cc3810571)) (q (w 0xe2415c42218442 0x17ac35d82028573 0xec229cc143028e 0x8ec1b542318462) (w 0xec610e889c86d7 0x14e62c980050a71 0x69c110873d0a99 0x15b40a381450932)))) (q (q (q (w 0x69e0088015001a 0x69a110c38910f1 0xcb20d3c5930a72 0xdc440a45398626) (w 0x18603081108a93 0x1d222a7c387067d 0x135c3634553877a 0x157624c85148aab)) (q (w 0x4400a800d0031 0x42c47882488033 0x17f424c854d03ca 0x50c0a382030172) (w 0x4400a800d028a 0x144624a85108abf 0x69a2b1c3870f91 0x37c10141a78abe))) (q (q (w 0x50c0a380050ad2 0x3400a81a70bea 0x342bc80190022 0x142a006c011002a) (w 0x46006824f049a 0xd3200cc38f081d 0x93412585270e66 0x444668491049e)) (q (w 0x3415b82af0566 0x112446f40118af2 0x94442484c70ade 0x7942a6800d049a) (w 0x3400c41438492 0xdac0a140198932 0x1264008856b0032 0x2ec05e84ea8023)))))) (q (q (q (q (q (w 0x104c0ea84608033 0x109437e4143882e 0x69e185857e828f 0x15a21b5c4270df9) (w 0x17f2207c337000a 0x131e220863f0296 0xdb4263836b0fe1 0x9440028569066e)) (q (w 0x44402824f0496 0x3415782b3056e 0x69c14d436b8af2 0xe34088805b00c6) (w 0xcec2ba80b901be 0x93412582b70efe 0x15a42a6824f055e 0x20141b58579000a))) (q (q (w 0xadc15782b30022 0x15a4127885d001a 0xadc0088805000a 0x69e00682af0566) (w 0x12942b581ef10bd 0x159c22084e70e16 0x341278251034e 0xdb420741a78af2)) (q (w 0x2014127824b034e 0xabc15982b70022 0x89424341a7801a 0xc543348342849f) (w 0xa6438e86fc84a3 0x193c2288774855f 0x31406a856c856f 0x3dc07d856c862b)))) (q (q (q (w 0x1ca447c814e86d7 0x13a436184b50a1e 0x169c41640038006 0x12d41f8414f87ba) (w 0x240c1ae814f0006 0xf7408580a308e6 0x28e00781a68007 0xd7618388b3002e)) (q (w 0xf543be83d90772 0xde41e643b989ae 0xdc1fb816887b3 0x219c131816887e3) (w 0xc4419f43f7866e 0x10ba188c3f1084a 0x98c0b243f1806e 0x5a41fb8311081f))) (q (q (w 0x103c437431187e2 0x103e019833a87ef 0x11ce18c842f806e 0x1ad41bf855d0739) (w 0x1fe408544878632 0x201c2b5406780ce 0xcc18c85ab111e 0x19a25ac6530b22)) (q (w 0x18c4066856b0506 0x98c25a84870cda 0x164401980b910b6 0xbac13440338ca6) (w 0xc64413835306c2 0xbbc1a64067892a 0x1f02175c4950826 0xe0c00744878202))))) (q (q (q (q (w 0x10bc24344b58716 0x25433f442f8632 0x1e1412986b3012b 0x52c0b480f50b56) (w 0x187433b83190682 0x11cc3298033085e 0xc6420744c78ca6 0x15ac1dd8288881f)) (q (w 0xe141bf80cd073a 0x103c0b483370676 0x12641a841698632 0xedc35a83748513) (w 0x5a418c82890776 0xcc21784c70cda 0x1f4c04a41698ca6 0x252144c67706c2))) (q (q (w 0x10621cec6770296 0xb9c17782a1032e 0xdd41ce87d30846 0x97419c82891002) (w 0x94c18c814b0c0e 0x5fc21c4197806e 0x2ac0b581ab035a 0xd4c146856b1026)) (q (w 0xdc18c8607092a 0x19dc0a58095032e 0x194c019816904a6 0x16ac39c8196812b) (w 0xdc04a80e301f2 0xde0b480330ca6 0x1bc2b587610675 0x12541408423053e)))) (q (q (q (w 0x11043ee40958632 0x52c20780950cfe 0xcc0b480370cee 0xd9409240338ca6) (w 0x25618e881c806f 0x3e614280690539 0x20d2092c4410ced 0x171c06f86c502c2)) (q (w 0x73427441698c62 0xfd412c82490a7a 0x19dc3f987e5031e 0x1a1425d836d02d2) (w 0x171c06f86c50c3a 0x5a6329814b0c62 0x19b40cbc38710f5 0x149429b823f108a))) (q (q (w 0x1a140c78249039a 0x12dc3de861d0296 0x37c362816908d6 0x19840a586310b8e) (w 0x4920b4c6530066 0xe1c41a412582c2 0x12e44228520847f 0x734342823f0cda)) (q (w 0x52c30e8249031e 0x19842e3812501e2 0x18c40b485c701be 0x1872078c0330ca6) (w 0x18c406f86c503ca 0x3c62e380f10ca6 0x52c03d867b0c39 0x78c0ca407b80b6)))))))) (q (q (q (q (q (q (q (w 0x162c040805b0c3a 0x45203dc14b00f6 0xbe2092c0d30dc6 0x214434f81df06e2) (w 0x178c460858b108a 0x1a1409981310cda 0xdb409641318cc2 0xc601885e3108a)) (q (w 0xc4336838707e1 0x34c03d8131024a 0x198407885ab0b8e 0x222a018c6530066) (w 0xe0c19c4033876e 0x3c6235887680f7 0xce2092c0d30a9d 0x187a098c31d019a))) (q (q (w 0x213408e8339005e 0xbe0998387024a 0x3a4294890d03b9 0x7761c7880e82d3) (w 0x221a0efc90d0491 0x1fc2c141e3884a 0x200413d800e80ff 0x33e0678114847f)) (q (w 0x1dc004815b0b65 0x224c2bc4115844a 0x1bb409988950186 0x16cc08a8635020e) (w 0x45622881ea8187 0x18c20adc6c10c11 0x4042bc42898912 0x206c2bc42ef8206)))) (q (q (q (w 0xd4e14685e885f3 0x2da1b2c2f70769 0xd9c24240b783f2 0x2a4055835103f3) (w 0x19c05884848157 0x2ac19c833b06c6 0x2c1f084950632 0x219c1b087d28017)) (q (w 0x17ac00583530af2 0x10741fc400b8632 0x2fc134833705a2 0x2e1f083190016) (w 0x2c143841d05d5 0x1a92005c3e10632 0x8ec34840678a66 0xdb43fd40ab8b9e))) (q (q (w 0xc143af80be8163 0x2fc1c085b2850f 0xb240588625060a 0xb461c385b28163) (w 0x21bc131847f028d 0x794111860885d7 0x1822111c62f0492 0x243437684a101d2)) (q (w 0x88e317862b0446 0x5d21a9c4ed0b65 0x9c420541758742 0xd861868471069a) (w 0x210a1bac38f0e91 0x2c41ea439d80ee 0x190c19543d587ae 0x40410a43f1817a))))) (q (q (q (q (w 0x2aa1fac49903ee 0x10be44f840f871e 0x10bc31880ff0f2d 0x2104008442f8632) (w 0x19c43880d7018e 0x1b72033c0ff0632 0x1a4221cc5b301a6 0x8ec21786250742)) (q (w 0x19e2e780670c62 0x1c6206ec0dd0879 0xb44368862506da 0x1b0a217c3190672) (w 0x129c2628775039e 0x10bc42080dc887b 0x12b440f442f8b66 0x210406e83388913))) (q (q (w 0x53c36144a18632 0x92411b86c2896f 0x1282263c8ef098b 0x1182250c5b306da) (w 0x147c3fa44ed83ae 0xbfc041452184ca 0x13ec04580970126 0x8dc486852d09ca)) (q (w 0xb5c13b408383ce 0x8601082588117 0x1e62049c23709d1 0x1ba204bc497050a) (w 0x13b420a42778646 0x2d40ff82070482 0x13c2191c1ef092e 0x82e0f781ff0416)))) (q (q (q (w 0x60c22b81d70431 0xbb419141d7892e 0x6b400a83e10bda 0x2b4190831d08f6) (w 0x7bc10381fe8647 0x11ec1f080b4840f 0x105205ac321063a 0x2b405a82070646)) (q (w 0x1a05ac3e1092e 0x7bc05a84850e22 0x6c400a849707c2 0x7ec0844007835a) (w 0x1c10580a90f26 0x2d4242822f045a 0x7bc1f08497035a 0xad443584b0800f))) (q (q (w 0x12ec01285b6816b 0x13640a1829107a2 0x5c1b18367095a 0x2b424284a5016a) (w 0x80c39680c9019a 0xff41fd82cf087e 0x125c0c181b702c2 0x1c00a81ef07c2)) (q (w 0x121426584ec804b 0x7bc05480ad0432 0x9420a85ed05da 0x80a056c49707c2) (w 0xd2433040b582c2 0x175a084c8c10eea 0x19b432a81ad8e8e 0x1bf414883d10212)))))) (q (q (q (q (q (w 0x12c441182b106ce 0x404059848509b2 0x1e3c0eb821f01c6 0x2b405a81b70652) (w 0x17b420a82710892 0x125c00a8007004a 0x932003c1ef07c2 0x5140c2801585be)) (q (w 0xf8424b84150826 0x25c2594025800e 0xac422386fd07f6 0x125c3888485064a) (w 0x2b600381ef07c2 0xff401a80970495 0x7bc1f08161016a 0x1db42f64109800e))) (q (q (w 0x9601283e1030a 0x9412682b30285 0x2b400383e1092e 0x9ac22340258212) (w 0x940b183fd07f6 0x52012c10907c2 0x60c0eb85ed00aa 0x1c0f783e1004a)) (q (w 0x1d041254015801a 0x9340b1802587fa 0xf8420a8413030a 0x125c00a800d000e) (w 0x940b181a6815b 0x2d419a83fc804b 0x132c120848502c2 0x1540eb82190eda)))) (q (q (q (w 0xf8401281850bda 0x54006800703de 0x1e6200ac0ad092e 0x80a012c497051a) (w 0xd612580350966 0xd41fe81630021 0x1c0f784970292 0xa041f08015004a)) (q (w 0x89c0e34007802a 0x560f783a5043a 0x1e22012c0fb0f11 0x36c0d340358206) (w 0x107400340ad8192 0x18840028622800f 0x125c145886c816b 0x35c15940c9830a))) (q (q (w 0x33428040c7818e 0x50e38a86268213 0x51623c84af02f5 0xcca0a4c4910aa5) (w 0xe142cc417b87e2 0x107c0ae41b186fe 0x75e07f836a82bb 0x42206ec0df01b9)) (q (w 0xc1c143410981b2 0x82e3f3843c840f 0x26c04c81d1011d 0x26e0068240811f) (w 0x1ac20e8c4a709cd 0x89e24a83e1083a 0x1542116c0cb10fd 0x1dc067422f81d2))))) (q (q (q (q (w 0xa64166826e819f 0x9ae1c388688497 0x2172137c221047d 0x71a143c31b06fe) (w 0xa2e0f780d5018a 0x172a07ec0fd1121 0x9fc150428d83de 0x203c1c783508523)) (q (w 0x126410984830932 0x8d40c481070456 0xdd41e442b18e1e 0x126415886210942) (w 0xace06e85b28563 0x1884311830f05e1 0x139446b83c8859b 0x2ec166862b0bbe))) (q (q (w 0x1884187832d017a 0x134408840bb8c46 0x1e941ec40bd8216 0x6bc1cb8391055a) (w 0x10d43d184148223 0x188a0d7c41d07c2 0xef43e942cd813e 0x189439987d2859f)) (q (w 0x7b2167c4a1059e 0x152429a85710f9e 0xb6c0f284410c56 0x14c431c41ed8e52) (w 0x53425480f105bf 0x3c6220863f09ce 0x14942ab81cf09f1 0x9442f285450a8e)))) (q (q (q (w 0x12f40f680f106fa 0x1ca40f2883d05b6 0x1884167862311f2 0x3c631584410c52) (w 0x4d42cb871b0b05 0xd3c1e980e30266 0xddc31283bd040e 0xc9c05a828106da)) (q (w 0x16c3dc851a829b 0x94c41e829b0892 0xa040f284410e06 0xc9c05a83bd040e) (w 0x133a0f6c5b3029a 0x20f4252844903ba 0x7b431284dd09ce 0x123c07885b3029a))) (q (q (w 0x3c624d81e50c52 0x1ca436186690155 0x129c2ad88f90086 0x110431580f10c62) (w 0x112441e404383ca 0x15e414281850832 0x18844348421045a 0x2ae0f285b306da)) (q (w 0x18a2078c4d70e19 0x2ae021862f0156 0xb32078c0f10c5d 0x18840788631085e) (w 0x53626d870c81e3 0x1bac12e80f901b9 0x616142881881f3 0xa641ed825307dd))))))) (q (q (q (q (q (q (w 0xe0c05f827d10d6 0x3e40c280dd0526 0xbd418085830842 0xf34310862f0882) (w 0x3c4312814d0b66 0x18a4021862f0156 0x1d3408a883c8157 0xee41e98631071e)) (q (w 0x2fe1b681e50c56 0xab40f5863b0219 0x4d42c182fb00c6 0x11c4312832f017e) (w 0xfbc38b870308d6 0x165c17a81e50c56 0x2fe394844111e6 0x2ea06ec42110ad))) (q (q (w 0x165a05dc32706ee 0xa8c02d86230d6e 0x108405f825301ba 0x18bc05585b305ea) (w 0x1c5a05fc6290086 0xc0403e82a304a6 0xbd405f80c30c4a 0x10c31780ab0842)) (q (w 0x3a40ef40438c52 0x2ae074890c80fb 0x11040f2804308d1 0x11040c5883c8087) (w 0x18840928624817f 0x1ca41ac88f30a92 0x94c2d988f9017e 0x2fe02184410fc6)))) (q (q (q (w 0x14b436185410fc1 0x5c420640c38576 0x30c47c40dd889e 0x113c22684410fc6) (w 0x165c0f287f30c56 0x79441e8043017e 0x3a60f2883c8087 0x3c61bb84a10c41)) (q (w 0x189a07cc1eb02f5 0x496212810d8086 0x182402182c50c4d 0x135c246814d8946) (w 0x5c404f863082e3 0x188c245814c813f 0x135c144409f813e 0xaba04fc6c1013e))) (q (q (w 0x1b0a0a6c34d08fe 0x3c43124171873e 0x203c31240f1813e 0xe3c04f802682f7) (w 0x1d14313402781e2 0x2fe3608609017e 0x189c13388d10af1 0x1b0430482830086)) (q (w 0x99c0864185804e 0x17ac0c2834f0a3e 0x61601386c10c12 0x100423982230c41) (w 0x135422f81ab088e 0x11e444582090b9e 0x136c2f58147047e 0x15e413d809f093a))))) (q (q (q (q (w 0x126c3b388d10506 0x10c313814d0502 0x9c0c286c10c12 0x211c2c141478916) (w 0x23442bc81470612 0x10c313814d0506 0x3c4245809f0c4a 0x61436080270c12)) (q (w 0x9e3608609024a 0x3c619b83110b91 0x11fc0b2802d0de1 0x51c159833a828f) (w 0x2c40f182a3009e 0x624021862701e2 0x189401380bb0c42 0x1882027c125013e))) (q (q (w 0x2ec021804f0a1a 0x56c013809f0c4a 0x13e1bb8718804f 0x9e01380bf0b2d) (w 0x22a2008c1010021 0x11dc10c409f82aa 0x8c411e80c28177 0x1dd4261846306ee)) (q (w 0x156c12b81d111e6 0x11242208143086e 0x1b6c31383db094e 0xa0434684230a22) (w 0x188c21786210c56 0x2fe31880a702fe 0x1dd42e783a7045d 0x182431584a7086e)))) (q (q (q (w 0x118416a842f0c42 0x188c05f84490306 0x188c1138631014e 0x189c1b48627014e) (w 0xbe2053c0a70c46 0x29a078c2070ec6 0x29e05f86090086 0x13642d9813307a9)) (q (w 0x165c0138631081e 0x188205fc625014e 0x13e05f8631009e 0x18c402780670599) (w 0x112027c0a70b2e 0x17ac079817f013e 0x6f421d4045809e 0x101c0ab819f0396))) (q (q (w 0x29e0bf88b1083e 0x43c124805b1061 0x165c0fb804b046a 0x101c04f86350af2) (w 0x38c053842308b2 0x5fc02785eb008a 0x18941c380b4808b 0x188c095836d108a)) (q (w 0x6840df85b30097 0x27e087805b0846 0x2434053c05d09c9 0x76c0f482490b06) (w 0x173c087801d013e 0x38c08080a9015e 0x1b5c2cb817f0c56 0x27e04e80450312)))))) (q (q (q (q (q (w 0x4bc048803b1191 0x6fc05c804b023e 0x6842d9801d0216 0x43c124805b03b6) (w 0x108c0c48623097e 0xa041ab403b846a 0x24242e7803b0097 0x13c04e81f7013e)) (q (w 0x11436b859702fe 0x4ba048c4230312 0x12fc085803b0142 0x8d402580890c46) (w 0x165c48480590b9e 0x1bc02281890dae 0xa1421180970902 0x1a6201dc04f02fe))) (q (q (w 0x2e4129833d0162 0x2d42e788d30286 0xf6c01d81030c46 0xa1404b806f0a0e) (w 0x1b5c2cb804f054e 0xee21180450312 0xbfc16d80f90c41 0x94c132805d039e)) (q (w 0x924087846508d2 0x18ac08580b90072 0x8d422480ba8097 0x12c071824908ca) (w 0x6f40e086270882 0x6842c181db0376 0x15e40aa807900e2 0x5fc24b80910076)))) (q (q (q (w 0x11436b85970846 0xd24311403b8312 0x1b6c1c7834b04e2 0x24240718145075a) (w 0x9040bf8423080a 0x12e02785eb0076 0xfbc17b81e10185 0x1104312846508c6)) (q (w 0xa041ed862701e2 0x11243ad85110d1a 0x11436b862b0096 0x108c20289090312) (w 0x17ac01d824102fe 0x11600d8009009e 0x9c431188af0c41 0x38c458868d02ba))) (q (q (w 0x5fc21184051212 0x13c2f5803b0482 0x15e4059886480b3 0x51424b82a700b2) (w 0x5fc21184051212 0x13c2f5803b0482 0x79c03f81a080b3 0x114232816b03b6)) (q (w 0x112402c86270882 0xec211817f0096 0x11600e81388077 0x12e01d80430c11) (w 0x98c0d787a107f1 0x125c05a81e5083a 0x189c1f0803b0c12 0x2c086404b8096))))) (q (q (q (q (w 0x1fec14e400b8c12 0x99c423858300e6 0x189c20e80f10c4a 0x2401d86090086) (w 0x3c431283770502 0xa040218627083a 0x1884004803b0c12 0x2e01d804b0016)) (q (w 0x10e1c783bd02f5 0x2c17785eb104d 0x12c02780430096 0x165c158862480b3) (w 0x16431080670292 0x9c025800b05de 0x2e01d8609009e 0x4f43d98171101d))) (q (q (w 0x1ecc1cf84c503c2 0xee315813d101e 0x76c0ec88970d39 0x2143dd8099011e) (w 0x12e09a830b00e6 0x17fc48680a70105 0x165c072804b0b06 0x2d402185b30c56)) (q (w 0x33a025c01b064e 0x15e402580ff0266 0x16cc24c88d1104a 0x2d4021803b0c4a) (w 0x218a01dc3270016 0xec31885fb0476 0x189a01dc5cf0016 0x22c42e8043896e)))) (q (q (q (w 0x214434f836d06e2 0x188c1cd862b108a 0x165c2e7862100ce 0x12e01d800b0c52) (w 0x234c13a85030089 0x11634d839b01d6 0xbdc1ca82fd098d 0x188c25083c9079a)) (q (w 0x18a4310862b008a 0x12c01d800b0b9e 0xec31082d10c4a 0xf7442c87148097) (w 0x1884025885d0c4e 0x12e00586290076 0x13e31383dd0285 0x46202cc01d04c1))) (w 0x1b5c30580d700ea 0x12c18e85eb0c12 0x2ec03b0c42 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,255046176974984318072771493907),(2,712789),(3,15504023733),(5,1892532),(6,163),(7,119860593524869),(8,118207634522244),(9,119860593524871),(10,74357387411401296009511065),(11,119860593524883),(12,1824004580007124998),(14,1677901829),(15,160535408844809),(16,1459212463857246217),(18,1040432680938971271),(19,2039988),(21,101167217582213),(23,68009936495049693761577108),(24,139649050722388),(25,1108009218089869462),(26,1040449723772059783),(27,121508518387858),(29,1474645),(30,6778552356),(31,463926293533237255),(33,68915413023338589787373644),(34,3800466176182415777817),(37,1720500),(39,125356406005828),(41,136901949825159),(44,2150190460839210870385625769623570),(46,98966315384872),(48,22541666254853),(50,876630),(53,981897982156013608),(61,986405430476644500),(62,3911092575985782218777),(70,5476443726140886604736308961148934),(73,213862125658143),(74,117111143178387),(77,17114325164),(81,981897982155833478),(85,3911092584232119427097),(86,99516339626118),(88,14832771252),(91,7748474768760792842387),(94,1842020079102009364),(99,7859245309593845407878),(100,1148544913740783751),(110,56631425884201),(114,46731324760083),(116,7382802473),(118,1013422629388877957),(119,15369412777),(122,8412530502476195242009),(126,968375085693083783),(130,963853893275656326),(132,959366236432547864),(136,224307486400599),(137,140200081907862),(138,4685972952561222328366),(139,815235105438089240),(141,127005741097110),(145,9224371956933029240979),(152,120960574726291),(155,9371959387881565306942),(156,378313914779222020),(157,69827176529967),(158,53332421550111),(159,59929424150574),(160,1013431426018943123),(167,6913040431),(168,160535408844804),(175,7248404528),(179,1026915284316102788),(180,477428292497170457),(183,9408956494009484279928),(185,8523710511),(186,69826371133471),(187,88859811093664354722414601),(195,1035923583082487942),(198,83571407249432),(200,9408699764637844127892),(203,1031448024021442708),(204,815249400431542409),(205,1049438230926401684),(211,9798992004),(212,567511831393189918),(214,123153825923159),(216,9150598491986426708088),(217,222109872504895),(218,8560325195776425787526),(219,102266259734690),(225,1941645),(227,74356280539201229489848452),(228,69825296998447),(232,8523653212),(233,1107985025880760470),(235,84122774044758),(239,217710416232479),(245,477432693496856622),(252,9076816020391130185906),(261,572008835762995276),(263,104465954029718),(267,1107989974287294614),(272,1013431975707672733),(276,136903425990740),(278,120960574529683),(279,262470492295739762520797470745),(287,981902929958592674),(288,140200551743650),(293,8560316192426536075462),(294,896305396087570564),(295,140204444491929),(308,1031444175731146949),(309,123709353599109),(311,557140121105158535093331165341),(315,9076816019291618295955),(323,125909182669013),(325,74356280539202878757347477),(326,968375087102476438),(327,1035945575865442438),(328,1044949476651892871),(338,631419546256333135840313393314),(340,15089756421613328416772),(341,8486466103607057629252),(342,1837526928123871308),(347,8523472944),(348,1013431426018992285),(352,69825901346847),(353,828732157337518167),(355,8560316187477793742984),(361,1116976830026424440),(367,32039855012066195602448388),(369,756658070088245288),(373,1121522215592493204),(394,7896021699202881994838),(399,140202431144134),(423,122060220711062),(425,990909029164679321),(426,123709488226454),(428,61029808291916),(429,52232909922324),(430,123709689569486),(432,9076798001587258450003),(434,2555846082668395386435645477584926),(439,756652568838610967),(457,14942434715138039472204),(462,950348592085876873),(465,136347965653033),(466,125906229338245),(468,50033617788953),(472,959366238378950809),(473,16711999669),(474,311992929939422362203222278174),(476,1148554809278431392),(479,1153061707440578720),(495,1044949476048052359),(497,15436906723),(499,123709689569413),(500,4649079464414407147566),(501,1116958684795863127),(502,572017632728301606),(505,1026890540740435993),(506,118209849376915),(507,70126147105799939059515524),(511,1062975420302393508),(520,222109872504880),(532,1031448572636012581),(534,92367500075048),(537,9076694405056497369223),(539,8188182605),(540,8301994198856243527816),(554,51683154124822),(558,11275468849),(567,123153825923113),(579,1144032512986611838),(580,77380661402825826122817742),(591,17181909145),(597,69825498669118),(601,108312969494662),(602,995412629462950021),(607,98961885175831),(608,65894242622850078675615876),(610,3911115110478942437407),(614,8449568153646822473861),(623,8523210793),(624,567514583058079774),(625,56631627538511),(626,218254266122244),(629,222652312633348),(631,8449568166842102784136),(633,477408501220827142),(634,6789203551128319410278),(635,65894242622850079749456006),(638,3318031),(641,51682885181459),(642,1013431976714281105),(644,127008023134361),(645,1148541614467727558),(649,3252517),(650,1108009217821393103),(652,3350821),(653,8781690632659889864870),(654,3252519),(655,968382232652865668),(656,1040449725718372514),(657,14966317118),(660,26575978542),(661,828761849185116244),(662,27112849454),(663,27448393774),(666,1824016129241759820),(668,50583239294995),(669,4095654615407481421870),(671,3252549),(676,7248552027),(678,756685010740740136),(682,140204444491957),(685,69827176529999),(686,123709488251087),(688,69824827088921),(689,1013428127954018461),(698,684627416702812184),(699,1008886589873487968),(700,98965845491844),(706,69521167673649961417113753),(712,125908511531156),(730,1116976830361927800),(751,47831507476487),(760,138001058799764),(764,9408668237791386419350),(767,507921),(768,69825901371479),(769,1116972980930379896),(794,98966315393156),(795,101167217918085),(800,117111746961555),(820,7248535643),(825,139650124464152),(833,6510313549),(835,10773348925400146034692),(837,463924093772251215),(840,8523595838),(842,5704917069),(845,436896997308620825),(846,140202162667727),(847,6510329933),(851,118211795656837),(854,1062975421309026473),(860,1148541614467235975),(862,120960574922900),(864,2039977),(865,477431043759636526),(866,12148088980),(868,101167217746067),(869,117110337872019),(870,968383332164452484),(873,1148522370933604502),(874,1564720),(875,12416393256),(879,116010826121366),(882,12349513876),(885,117111746961556),(889,136905708339381),(891,8523218975),(894,1044961022799610052),(900,101167217746053),(901,8523710556),(903,507945),(907,55531847458884),(909,22541666271249),(912,81919790981188),(913,12349513892),(915,125906430894253),(916,6778658893),(918,16711590052),(919,6913040452),(922,117656267702313),(925,8523161631),(927,9194119190),(929,1126035161941188755),(931,8523538463),(932,1108007568553975958),(933,1121531562716209305),(935,120960574455877),(936,118211795779732),(938,60480052420678),(940,17047216301),(943,127008694296791),(945,14430027923),(946,1117010915222388856),(947,136904567349432),(951,69521019982594984262156422),(952,140754200223928),(954,8523726942),(955,828750302635278469),(957,9076843046387410083975),(959,959382182505652377),(960,124806919266468),(963,1148541614467629206),(966,9445881521099733713007),(970,1044962121102721159),(971,1148541614467727510),(973,9408668239440653861014),(975,116556756058153),(978,1837526928593731665),(979,64079746868077093224218708),(980,53332488708127),(981,876585),(984,53331683303455),(985,6510256205),(986,8117549279416625111173),(987,990909030104211613),(993,6510256208),(994,876636),(995,55531847458852),(996,990910129817165981),(997,69827176046639),(998,12148048020),(1000,9408965508355497582782),(1001,127008492937429),(1002,7181475876),(1003,55531511914573),(1005,46731995848709),(1006,59380540940324),(1009,59380540940356),(1010,55531578957860),(1012,12147957908),(1013,127008022667411),(1015,22542538678277),(1023,8265123246852728389780),(1027,14430126215),(1030,6778650672),(1031,6510329941),(1032,117110136283270),(1033,7859209291242790887558),(1035,127008492937366),(1037,127557309087877),(1040,936857587298787463),(1042,14899929223),(1044,959367887847833757),(1045,1026922432013565992),(1049,122060220711065),(1053,8523669598),(1054,7382802480),(1058,53332488675359),(1061,2150185511194858421162162465841183),(1063,47833453633555),(1064,53332153073695),(1065,1108003720128938134),(1066,6678478045741919027240),(1072,6510305367),(1073,8523726910),(1076,120960574529669),(1079,125908377288852),(1080,117112082899092),(1082,1108007568553951367),(1085,125908847075476),(1086,1031445275242569881),(1088,125908376780947),(1093,1108007568822427798),(1095,125908376821907),(1098,8301863581822666064020),(1100,968378385436033174),(1104,828755250907390102),(1106,477437638681616390),(1109,959381083127947397),(1110,1040435979876712614),(1113,123709689569415),(1114,1148541614467629209),(1115,1148519071995838512),(1117,66498779337645340180627590),(1122,3763487110841554223108),(1123,4685950428515368796206),(1128,14899929235),(1129,47830836387860),(1134,120960574496901),(1139,8523669566),(1140,2324505951910792208401),(1141,477420596251394087),(1142,120960709206149),(1145,7248502869),(1148,7248412713),(1150,26391030702085),(1152,1148517421923115158),(1156,1148522370530853014),(1158,217710416355359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753176,get4 s2753176 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753176 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd1c071839d0871 0x188c18e830d0bd6 0xec310804b0632 0x994058829a80cf) (w 0x98c215407191ba 0xf7c0c480738536 0x18d42bc805d1166 0x19c138839d00e2)) (q (w 0xc7400580270bd6 0xec310804b0636 0x94c131804e80bb 0x9c418d88b30536) (w 0xc6431180e3068e 0x2c314804b061a 0x16ca033c03b0c42 0x19c2bc807184d6))) (q (q (w 0xec310804b063a 0x1742cb80e30e7e 0x1e4115876e80cf 0x8ac36f40758012) (w 0x1d42bc806f009a 0xc7400580270bd6 0x17401d86210096 0x1cc150406780ce)) (q (w 0x11d42f5822b038e 0x9c02e800b0906 0xc742bc88b300ce 0xec310804b0636) (w 0x13bc129804e804f 0x12fc1a382710536 0xc342bc88b3004e 0x188c2cb831b063a)))) (q (q (q (w 0x12c18c800b0c52 0x19c01d862100ba 0x9e01d862100e2 0x21142cb836d06a5) (w 0x10a022c621008a 0x11434f837104c6 0x1a2c2e7839b108a 0xc6431180270c4a)) (q (w 0xec310804b061a 0x2e00586290c56 0xde41e382bf0975 0x3ac2818058804f) (w 0x122201dc39b0d36 0x14ec1e54043856a 0x5d40e484ab0d3e 0x4e2022c23b0492))) (q (q (w 0x17c4005404b8fde 0x1660f783b0809f 0x12b41e081230d99 0x12441e0888a80bb) (w 0x1c61c286bc80cf 0xb5c020803b1189 0x218434d83cb0d3e 0x10600e810f0736)) (q (w 0x7dc3f583210b09 0x3f44508777034e 0x13414d407381fe 0x40c008404d80ae) (w 0x16e400285b68023 0x1d8c019823e80af 0x191a03ac4990202 0x8a42cd4079800a))))) (q (q (q (q (w 0x1e003800a80ff 0x20e434822d034d 0x652044c3b30015 0x2f4088408b80be) (w 0x24610f800a811f 0xcb204bc0f50015 0xe0400740998172 0x36c3d3409d8712)) (q (w 0x1a54361409f8b6e 0x2a61c88454814f 0x1e5203dc31b00f5 0x50412640b18ef6) (w 0xf9c40d409d813a 0xc1445984f68167 0x3c26040b5860e 0x28e00980a2801f))) (q (q (w 0x2ee1c481410702 0x3a00bc0170145 0xefc05d400f8026 0x13ca051c4d70772) (w 0xaf41ac4047808e 0xa4205ec46508d2 0xfda05fc0171166 0xe743a581b50012)) (q (w 0x1094044833b08ea 0x10a044c88f04c6 0x9a419b40438922 0x10607580408187) (w 0xe2c1c1869d00d5 0x18dc005406b8632 0x35e23d833a819f 0x112078c0050c1d)))) (q (q (q (w 0x158c00540458742 0x37e06f800a81e7 0x7fc00540f58b62 0x346068800a81f3) (w 0x2a07ec1ef0015 0x54c005410d83e6 0x48e0fe800a823f 0x2a092c2010015)) (q (w 0x364005412b842e 0x4be101800a81b3 0x2a0a0c2050015 0x31400540db81b6) (w 0x336066800a818b 0x2a06ac0d50015 0x7ec00540e181c2 0x5160ac800a8287))) (q (q (w 0x2a0a3c1990015 0x87400541498436 0x54e0f8800a829b 0x2a0aac1610015) (w 0x1b94005415982c6 0x576391800a82b7 0x2a0b0c72d0015 0xac00541638e12)) (q (w 0x5963bf800a8057 0x2a0b5c79b0015 0x1f3400541718f02 0x5ee414800a82eb) (w 0x2a0c1c8110015 0x20ac005405380a6 0x62e3e4800a830b 0x2a0ccc87d0015)))))) (q (q (q (q (q (w 0x1c9c005419f90aa 0x6ae353800a8343 0x2a0d7c8bb0015 0x204c00541b58d8a) (w 0x6f60e9800a8377 0x2a0dfc3a50015 0x240400541c18ce6 0x45e08b800a8393)) (q (w 0x2a08dc11b0015 0x64400540ef81de 0x72e364800a8323 0x2a0e9c7e90015) (w 0x14ac005419b8336 0x4c6098800a83b3 0x2a04ac0950015 0x155400541dd8d96))) (q (q (w 0x426084800a83c7 0x2a056c0ad0015 0x13340054015802a 0x7b6146800a83d3) (w 0x2a0f7c28b0015 0x1bcc005405980b2 0x7ce18a800a83e3 0x2a04fc09f0015)) (q (w 0x1f2c361400b8f6e 0x1dd42ad84650cd2 0x180a0fdc4a7086e 0x1712034c0691156) (w 0x1c443d82eb070e 0x116c3ee867c83fb 0x106c0cd842a83ff 0xbcc0248051017e)))) (q (q (q (w 0x4bc13f814b03fe 0x120c23f80b50026 0xce4041807b08ea 0x342e283870262) (w 0x19d4220807102de 0xd72009c1e303fa 0x52c0974049860a 0x1c60a5814080a3)) (q (w 0x73c16d87290d85 0x2fe22080e911f2 0xfa436182550e5d 0x1f5c361416f839e) (w 0x66e22088f303d6 0x23cc30d8681017d 0x19d422080130ca2 0x186c0f2824903c6))) (q (q (w 0x1d7c021401383c6 0x10e1de83d70092 0xffa061c3190185 0x38401c833b0386) (w 0xe604a860302b2 0x116c28d820d09a9 0x12541a6847b069e 0xc6434e41c38502)) (q (w 0x7fe0a6812a83fb 0xc6440388ed034d 0x208442941318262 0xc642ae80168403) (w 0x4c6098838506fe 0x56a101c73b0cc1 0x3442dc420581b2 0x197c11280fd01f2))))) (q (q (q (q (w 0x5540b58202840f 0x3bc30781d702ba 0x75e2fa815b01aa 0x472101c10d01f1) (w 0x75c2ea411d81a2 0x8260ac812e83af 0x120c13f80c7049a 0x223c006839d0536)) (q (w 0x11d400a40c784c6 0xc64063828f009a 0x98c14d82a3083a 0x56447800d073a) (w 0x3a026c2c90719 0x1ab414f82cb05ca 0xc6c23f8263084e 0x54447800d073a))) (q (q (w 0x8362258466818f 0x1844332866d03ca 0x85e1b682f5079a 0x107410b84dd099d) (w 0xba417282e7053e 0x3641648089001e 0x5405a80c70332 0x11ec18d8319073a)) (q (w 0x223c131800d08ea 0x3c1318164801f 0x5602a8432801f 0x1752013c0270415) (w 0x32c4404089808a 0x8d43c68688816b 0xc042ff820d08ce 0x19f403481e50b12)))) (q (q (q (w 0x107414b82950c36 0x19ac37e84dd028e 0xe1c23a848308fe 0xcfc43780d70dd6) (w 0x171413180df016a 0x6ac06681a680d3 0x9fc01c40b58b22 0xa1c024829b0362)) (q (w 0x171201cc06904c6 0x98c19f806981be 0x1a6034815a818f 0xe41b683eb0cd5) (w 0x1a40a185910cbe 0x1a606f81748073 0xe606380390b8a 0xd0a01dc3a90075))) (q (q (w 0xe5c22682730eaa 0xf41318612818f 0x5d419f814b04a6 0x32e2d8838701ea) (w 0xe5c28180410b99 0x10606586110c2e 0xdbc1a4801d0551 0xf2434f8371055a)) (q (w 0x32c30886170a06 0x32c30882e30082 0x33636b82048083 0x62a020c0410b2a) (w 0x1734022861d00d6 0x1844020860f0c2e 0x1732020c5b10196 0x7c2035c61d008a))))))) (q (q (q (q (q (q (w 0x1732065c425091a 0x10b434840d78582 0x104407860c81eb 0x67c0ac81748287) (w 0x51e46888250a9a 0x50c30885b1077a 0x183407880d70c3a 0x3c430640d78082)) (q (w 0x97c03a41658082 0x2cc05882990a9a 0xf842f3875f0092 0x1261408495083a) (w 0x59402481430c21 0x3e2024c0d70c2a 0x51c2d840758172 0x18340788049071e))) (q (q (w 0x1c8409740498082 0x1c5c42587c68163 0x49c00940b386ee 0x92c215849b0146) (w 0xe0405d823f0386 0x12402085e70712 0x5bc2324013877a 0x110412488f302be)) (q (w 0x185c009850508ba 0x12430980410c1a 0x2032009c3bd097a 0x4c17a830b08ba) (w 0x4ba009c0490c26 0x15241b240a38172 0x11043e1880f0166 0x12f400986110f66)))) (q (q (q (w 0x183402486130c2e 0x1ac009c3410082 0xdb40e8406b8c2e 0x3d2059c0490c26) (w 0x11440fd40d7871e 0x110430b84110a6a 0x141422e80490c26 0x744479837b01ae)) (q (w 0x1ac30880410c1a 0x187402486130882 0x4c30e80b30026 0x5cc2ad819a8027) (w 0x3c2024c441094e 0x16c4020860d0026 0x10606c81d28027 0x20ec21b8239118d))) (q (q (w 0x1ae253844b11ce 0xfb2059c18d0b55 0x9bc1a740d78896 0x1b0c1bc859e81b3) (w 0x1634334859b01e6 0x1684220804903a2 0x168c05980070b3a 0x218c170844b08a6)) (q (w 0x8d42d284bd0d22 0x2ce38780128093 0x166c078c0df036a 0x49e11a80f58b1a) (w 0x64408d81030159 0x16ac2c685930166 0x142ce82350092 0x1407a40b3824e))))) (q (q (q (q (w 0x11c20540f5846a 0xd640748465081a 0x3c42cd88f304aa 0x16841ee84410e5e) (w 0xef428240478b4a 0x1e9416a859f0176 0x7842bd852f0d86 0xd64232846303ce)) (q (w 0x3bc00940f18b4a 0x3c415d88f901df 0x21c0e2411b91e6 0x79c009857b02ae) (w 0x10fc36a81db03ca 0x11c07a859d0236 0x164c12080b30b46 0x21e11a80490b56))) (q (q (w 0x3f40aa84b90161 0x90405985a3008e 0x8d402485ab0b26 0xcc2058c59b010e) (w 0x11b407e81550146 0x23cc078837b0976 0x16742cd80870162 0x2cc2d1804701ea)) (q (w 0x1242d585930482 0x5540344087846a 0x90411a8047010e 0x168c2c980490b56) (w 0x75a023c58d0166 0x3141014049829a 0x21e07f81bc80d3 0x92058c1530465)))) (q (q (q (w 0x34c017402581fa 0x2ce0d18012805f 0x34e07f814d02d5 0x3a2078c1770329) (w 0x1b0400940f589c2 0x191c02285d28237 0x27e0c1809e824f 0x272012c14d0049)) (q (w 0xf0c0e1409d8572 0x51e0a681ee8287 0xfa0aac43107d1 0x44c2fc403f87ba) (w 0x47c009411381fa 0x55e2118012823f 0x4a040c0810025 0x514009406f80de))) (q (q (w 0x5260a48012828b 0x4a0b2c1790025 0x5fc009416b8302 0x5d60be801282df) (w 0x4a0bbc19d0025 0x6240c34013834a 0x59e0c4816682f3 0x28a0bec1890855)) (q (w 0xdc43d4417f8296 0x1b5c04080b28303 0x6429c84ea830f 0x6ac04a85768313) (w 0x7dc0fc823e8317 0xd442bb885307c6 0x99412e851f0a42 0xc6440384990bee)))))) (q (q (q (q (q (w 0x64625a8868831b 0x64418f838300b9 0x3dc0d3405d83fa 0x90c0bc40f781f6) (w 0x1fac0fb83f50da6 0x1dc040806d034e 0x2da036c0ff0232 0x20940bc40b78242)) (q (w 0x1660a280588243 0x62a0cac26d0ea1 0x5bc36f418b831a 0x63636b80ff0a12) (w 0x3540ccc1450281 0x201c05a818a833b 0x5940db418b8632 0x17e412081f5041e))) (q (q (w 0x1e60208078833f 0x68e1a382dd0689 0x6960a680fd03b1 0x5720d8c14703a5) (w 0x40c0f641b5823e 0x6d20dec14902ea 0x1e432a41c38292 0x74e36b81d6838b)) (q (w 0x1ec209ac1350af9 0xaf401d41d785ee 0xee2e98851108a 0x70c2fc80cf0021) (w 0x76600680fd0292 0x53c09e81d70d85 0x19640e986570baa 0x42a0e9c7b30cb6)))) (q (q (q (w 0x17e403ac0e300ea 0x16740a480fd0386 0x1432a85f503a6 0x6c445a41c383b2) (w 0x2f20d8c00d0922 0x11a205ec3730972 0x29e479815f014e 0x16e208ec1330239)) (q (w 0x20436b811d000a 0xfc275852c8267 0x74e3978257029e 0x195c0e980e50ba9) (w 0x1674002865b01de 0x76432c8133000a 0x56a072c0050386 0x166a099c6d701a2))) (q (q (w 0x193432381330076 0x39432581d90c8a 0x20436b811c8077 0xc5c00185028267) (w 0x3ac469801d0272 0x192427185d3007e 0xec099859b01de 0x39432581d90c8a)) (q (w 0x167a001c0e50b6e 0x26c152403b838a 0x1b5c0c380130372 0x4e0b781570102) (w 0x2cc0a0806f0209 0x8544568241023e 0x3f40a4816f0026 0xc0068157091e))))) (q (q (q (q (w 0x5f4163400383b2 0xfe03e85d68027 0x135448481d502f1 0x3fc45b4015802a) (w 0x794072c0fd029a 0x8ba09cc0030267 0x5e63d981d7027a 0x4f609e8237027d)) (q (w 0x7340c7817f06b5 0x12ec09e83b50352 0xb64269847d094a 0xf241e68235071e) (w 0xd0425e87b30492 0xddc3e281e50922 0x4f6001849b09ba 0x167c33381e5007d))) (q (q (w 0xfe09e80030266 0x54c14d84b3025d 0xe041e78037047e 0x5a01bc12d0252) (w 0x142a094c75f0286 0xef423d84ad04de 0xef403380d8825b 0x110c12d832a80cf)) (q (w 0x29c07483610a7e 0x2f411b8449121a 0x4412487d10036 0x19424885a3008e) (w 0xef40b481e50682 0x19c00dc34100ca 0xfc001800d025a 0x88409440a78272)))) (q (q (q (w 0x29e01f83bd014e 0x4e400181690b19 0x29e053834100ca 0x18c01b80850af9) (w 0x44056810f00b6 0x19c071882511a2 0x342c780430442 0x4e401f83bd0006)) (q (w 0xde05385ad014e 0x1e5c3c3847b0029 0x1ed200ac3bd0922 0x12bc09785150176) (w 0x5400d847b095a 0x11c07e858f0922 0x234441281a7015a 0xb40974015877a))) (q (q (w 0x1d7c0a1801701da 0x2b40d380150502 0xc07e882511a2 0x163401f8139077a) (w 0x23a40d440158272 0x12f41248169026a 0x6e1a0806503ca 0xd0403281690b59)) (q (w 0xfc00a80370036 0x1c40c740158006 0x84407d816d03e6 0x6e07e814d0256) (w 0x17c0a881890a2d 0x11940c9818f0972 0x6a40e781cd01d2 0x16743ed81e502d2)))))))) (q (q (q (q (q (q (q (w 0x12f412482350036 0x1424981e50cb6 0x63a00ac0150006 0x27c104401b803e) (w 0x7e07e81030022 0x24240b6801b0325 0x25c28783e5003e 0x9242cd82350126)) (q (w 0xd0432680fd01ca 0x174c001801503ca 0x1a0a00dc0150c8e 0x274282402d86f2) (w 0x1ae41aa85870f0e 0x22640b6819300c6 0xdb41af4037877a 0x161c05080a50a0a))) (q (q (w 0x24c27f871b0182 0x19a42e985b70c9a 0x192422080bf0952 0x38c00f801d0216) (w 0x3f41248235006e 0xef432681e50b6e 0xc00d81b10b36 0x3a4343401b802a)) (q (w 0x14bc47e81cf039a 0x924088808f0a32 0x540d2401f83ca 0xfe09f8464806f) (w 0xde00a80370b35 0x3c41d58409007d 0x544281884f031e 0x2fc289851d09ca)))) (q (q (q (w 0xea40ef8237003a 0x79412485df01d6 0x191432685d3003b 0x5401b80030036) (w 0x5612d832e8007 0x8fa00dc0ff03fd 0x64402e86cd0c82 0x1ffa01bc00d03fa)) (q (w 0x6bc08683e304ee 0x1b3405a80370376 0x1f4c0d58875069a 0xde00683190922) (w 0x79401681d70989 0xdc001403f8302 0x69a01bc0030262 0x37c02686cd0402))) (q (q (w 0x9744388337012a 0xc18c84910356 0xf0c1e08017077a 0x30a01bc00d006e) (w 0x452021c3b70776 0x340db404d88a6 0x17600681c680b7 0xba02fc00d028d)) (q (w 0x34069402f801a 0x36006819e80c7 0xeec0218385002d 0x116022858e8087) (w 0x19e20588eb0819 0x178a038c1650421 0x19b2042c5d5006e 0x16e2047c655006e))))) (q (q (q (q (w 0x194a049c5c7006e 0x4c42e940958006 0xe1c43d85d8813b 0x29604e85d48143) (w 0x1560b58055082d 0x2dc10981650489 0x12640fb832107ea 0x63c2148464814f)) (q (w 0x3740e6844f07b6 0x3840ca40b58352 0x4c406f85ba816f 0xcc02140bb8b22) (w 0x1242ce40338e92 0x16ac022859e8087 0x10c01b8065029a 0x40408185748093))) (q (q (w 0x104023812b017f 0x3f424c804903d2 0x2fc01940498086 0x12405b84990082) (w 0x37c0cb40338086 0x63a024c58d0087 0x5b40f280df00a2 0x3f407789090b1a)) (q (w 0x8dc2c74051808e 0x794124802d0d86 0x38c05485a501de 0x180406385ab00a2) (w 0xec003800f0b46 0x122019c0330682 0x1752007c033001e 0x10c2c88655007e)))) (q (q (q (w 0xce06f806501de 0xe4a01fc0bb0b71 0xfc0d9883b005a 0x79412480930b7e) (w 0x4c40c5402d800e 0x19401680ee807f 0x1ac2ed402d8066 0x740d440338ac2)) (q (w 0x4bc0a5818f039a 0x1eac01981e50492 0x3c07780fd000e 0x2d2019c0df005a) (w 0x16fc035801d04c6 0x1c3d581e50492 0xb4007803301de 0xe1c00540078072))) (q (q (w 0x1e06580068017 0x19aa007c0950ca1 0xc330402d811e 0x1e401640338cbe) (w 0xc2d540398b3e 0xc33540438b52 0x1e7c00740498cda 0x1d9a028c00701de)) (q (w 0x14602880958122 0x18e0a681a100c5 0x624189837b0029 0x20ca00ac01909d6) (w 0x3f40df814d00ba 0x1a411a85230932 0x163c24c814d0036 0x6607781e50dee)))))) (q (q (q (q (q (w 0x79404583e50029 0x14b4289853f02a2 0x6426f87db0a52 0x1441a0806507ca) (w 0x344049401581de 0xd0400a814d02b6 0x10c0b485e28033 0xd0403280510032)) (q (w 0x54003800301de 0x541d180ee802b 0x5e403185a88033 0x19400380490bc2) (w 0x6434480510682 0x4ba024c0ef002a 0x69c0ac80fd015a 0x1241de882511a2))) (q (q (w 0x171400a80190d12 0x3ba00ac095002a 0x1400740198e76 0x3c00280328093) (w 0x32c00a80070032 0x6400a85d48033 0x1c00c85d2802b 0x112003c015000a)) (q (w 0x33c0d340158082 0x514092401983ba 0x7740d3404581c2 0x3f40a481bd008a) (w 0x19404b801480a3 0x5601f800700a2 0x92432581e50319 0x5b400d823501ae)))) (q (q (q (w 0x3f40a680ff042a 0x54093403f8932 0x1042ce401580ca 0x18e044865480bb) (w 0x69a00ac065002a 0x20408c80c501aa 0x1c2ec408181fe 0x205c09081ec8113)) (q (w 0x21e24c814d010e 0x742045c75902cd 0x203c1d085d906ee 0x69a00ac015000e) (w 0x6f40a481cb02c6 0x5600a846f0b76 0x5600a865b00c5 0x18e0568199034d))) (q (q (w 0x69a04ac0970b39 0x19bc012805900d2 0x56a012c0070dae 0x61416140598122) (w 0x1c1cc85a1004a 0x156c2a48026804b 0x9e22084a70732 0xfca012c015004a)) (q (w 0x540128027000e 0x1c0d285a0804b 0x2a6193802700d3 0x9c0038671003d) (w 0x9600a80250152 0x9c00380050c91 0x582012c015004a 0x940d640278116))))) (q (q (q (q (w 0x68c13c4015802a 0x177c0738317109e 0x1b5c01785bc804b 0xbe00385a1002a) (w 0x5407980410b19 0x2a606888948117 0xdec2cd80f30b19 0x2d600a84450e16)) (q (w 0x69a04ec09d0029 0x6f404040a7814e 0x139402580608103 0x14a4452854b004a) (w 0x62012c5df0a5e 0x6604880fd00a6 0x114c228819b0b79 0x2a411a803f10c6))) (q (q (w 0x126402080ff0036 0xfe003814d002a 0x1914385804d03f5 0x19432b805d0882) (w 0x1144361404b800e 0x7ec2cd837308a6 0x110405a808b0e16 0x194025803f0b42)) (q (w 0x53c033403f800e 0x16da025c44b07ba 0x234403185bd0336 0x218c1c783af08a6) (w 0x1440de81490d22 0x292026c0070476 0x7442ad817303d6 0x5402680890882)))) (q (q (q (w 0x1762026c4a700ca 0x1bdc032809d0336 0x13426f81e5056e 0x1d410a404d800e) (w 0x196424b816f00a3 0x196c32b803f0096 0x1c0a480fd009a 0x192201fc04d0e6a)) (q (w 0x1c01f8005005e 0xbe003803f07e6 0x8400080230119 0x91c234830304b2) (w 0x150c2ac84fd0d22 0x1f94297852d118e 0x141e2803d0faa 0x129c09d8747002a))) (q (q (w 0x572000c03f0882 0x1c2c2ad80010296 0x129c0a4802f0882 0x163406f812e8003) (w 0x52c0ae814d0b36 0x14a4012851d01e2 0x79426f87ab00d6 0xfc00280fd0002)) (q (w 0x5606f80a08003 0x42ce80370b55 0x8e15d82de8043 0x8406680810065) (w 0x1d0a012c0010292 0x424017c1a7009e 0x16ac249821102ea 0x3f40a48045008e))))))) (q (q (q (q (q (q (w 0xde0a482050002 0x100c1f180250092 0x1c2012c001000e 0x124c0a480fd0486) (w 0xbe0c1802e807b 0xc409280df0b8d 0x4193814901fa 0xbe249802e807f)) (q (w 0x124c017817500a1 0x100c1f18045007e 0x1c012814901fa 0x52424380a6804b) (w 0x66400081bd015a 0x19840de8093015a 0x940078003000a 0x26a012c0010292))) (q (q (w 0xbc0ba8211036a 0x124c0a480fd008a 0x5143b2800c805f 0x43448149023e) (w 0xfe0568140801b 0x6f400680458b8a 0x1a2401780330292 0x420183e3004a)) (q (w 0x3140a0400d800e 0x44c0ba811f034e 0x1a240a485b50392 0x16a40a4819d0002) (w 0x5d401f4049804a 0x3f40898215023e 0xcb2025c4930292 0x5dc05c81db017a)))) (q (q (q (w 0x84404d811f0282 0x52407e817500de 0x3c006830f0926 0x100c1f18689005e) (w 0x1360038001004a 0x47c04d80b100b5 0x69c01f804f015e 0xf4025804d020a)) (q (w 0x52434481070682 0x40068049004a 0x112006c0250b8a 0x5240068009028a) (w 0xdc0014009804a 0x1c00083e30cfe 0x960ce80f6801b 0x5bc27a88ad008e))) (q (q (w 0x40a480fd001a 0x19fc0178002801b 0xbe003800107c6 0x5240a2802b0165) (w 0x2e40a0402b82de 0x1984243810b028a 0xde00080e30292 0x1408580310145)) (q (w 0x5bc27a80e3006e 0x34017814901fa 0x48a006c0010012 0x22b4006809b023e) (w 0x3f4004802f02de 0x524012400d8292 0x440ab802a804b 0x3f433e816f09ea))))) (q (q (q (q (w 0x152008c0010292 0x5040b8810502ae 0x47c01280110926 0x13d445686890136) (w 0x52407e867d02de 0x46c0008009001a 0x3f404c80f88013 0x3f40bd400d861e)) (q (w 0x3c127859a8023 0xa401140258002 0x1cbc3ee880d0a92 0x168401084e30882) (w 0x1c0f280410f56 0x73c0aa40218012 0x1104232802382be 0xe401080690492))) (q (q (w 0x2400081e50936 0x244008858c8043 0x8601080410b52 0x4010807f001d) (w 0xe1c3a787e28043 0x16842c6844101be 0xa600380210082 0x1684220802301d1)) (q (w 0xa40f280410492 0x8e00380090002 0x8401180250ca5 0x25c04740218002) (w 0x8e0008009000e 0x7c00e80f50cc5 0x8c0f282490f56 0x8400380010012)))) (q (q (q (w 0x6636a8018803f 0x1e92011c70f0011 0x8c11b880d0a5e 0x2404b886103ca) (w 0x73c41e4023800e 0x19d401182490352 0x8400f81e50d02 0x6400380010012)) (q (w 0x16ea00cc00903ca 0x6433580910022 0x742f14011803e 0x409886850cc2) (w 0x32415540198012 0x20c23f801704a6 0x2c03d86eb067e 0x4c432b80df070e))) (q (q (w 0x195c22085b9000e 0x2e00380190262 0x73c41e80150b79 0x9243d5801d0352) (w 0x4004800703ca 0x2e00880210016 0x244029809f01f1 0x794124823501fa)) (q (w 0x4004800b001e 0x404b802c8017 0x2a007c009000e 0x40e04011864e) (w 0x560058005001e 0x6c11a813700e5 0xcc000814d0932 0x440008015000a)))))) (q (q (q (q (w 0x2ac00440158016 0x79412480850016 0x2400080050d0a 0x1a2400a80430016) (w 0x4a002c0010022 0x3140d382d3006a 0x53403680d500be 0x3f432f800f0b52)) (q (w 0x2400280030926 0xfaa007c011000e 0x4400583770006 0x14001866b001e) (w 0x1a0403e400f8022 0x6c42d485e103ca 0x44004800b0006 0x3da009c005001e))) (q (q (w 0x53408e80a900ee 0x240b4800a802b 0x542d485e1002f 0x15c00880030d02) (w 0x4400780050026 0x36c01380528007 0xc2e38059015a 0x600080070012)) (q (w 0x3fc00d84c9010d 0x16004848b093e 0x1dc441284c900a5 0x25c07c8117001f) (w 0x1404880fd0682 0x2b2002c0070012 0x1402c85bb001e 0x78c00080030122)))) (q (q (w 0x32002c0030002 0xddc24d8207044a 0x1e40058003000a 0xc002849b040e) (w 0x240038094801f 0xddc048800c800f 0x14003800b0006 0xec00b85d6800f)) (q (w 0x1400780070cce 0xc0f18000800b 0xa 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h27 h28 h30 h32 h33 h36 h44 h52 h56 h58 h59 h62 h64 h79 h91 h100 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753176 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1338 u122 122),(R Z2593 u122 122),Z4008⟩,⟨(R u100 Z187 100),(R u100 Z1799 100),(R u121 Z2943 121),Z4156⟩,⟨(R u91 Z554 91),(R u56 Z2031 56),Z3415,(R u91 Z554 91)⟩,⟨Z972,Z2359,Z3900,Z972⟩⟩,⟨⟨(R u1 Z39 1),(R u91 Z1428 91),(R u100 Z2681 100),(R Z4039 u26 26)⟩,⟨(R u1 Z411 1),(R (R u100 Z1869 100) u108 108),(R (R Z3102 u108 108) u122 122),(R u1 Z411 1)⟩,⟨Z650,(R u121 Z2106 121),Z3505,Z650⟩,⟨Z1038,Z2392,Z3932,Z1038⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1592 91),(R u62 (R u56 Z2764 56) 62),Z4098⟩,⟨(R (R Z484 u14 14) u26 26),(R u37 Z1910 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z484 u14 14) u26 26)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2170,Z3639,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1109 85),Z2420,(R Z3955 u14 14),(R u85 Z1109 85)⟩⟩,⟨⟨Z155,(R u100 Z1751 100),(R Z2856 u120 120),Z4132⟩,⟨Z505,(R u37 Z1972 37),Z3318,Z505⟩,⟨Z927,(R u101 Z2304 101),Z3755,Z927⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u121 Z2516 121),(R Z3978 u79 79),(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1373 91),Z2613,(R Z4017 u26 26)⟩,⟨Z300,Z1809,(R u121 Z3027 121),Z4166⟩,⟨Z567,(R u100 Z2050 100),Z3424,Z567⟩,⟨Z989,Z2370,Z3915,Z989⟩⟩,⟨⟨(R u1 Z45 1),Z1436,(R u100 Z2693 100),(R Z4043 u26 26)⟩,⟨(R u65 Z434 65),(R u37 Z1876 37),(R u62 (R u57 Z3111 57) 62),(R u65 Z434 65)⟩,⟨(R Z718 u94 94),Z2135,Z3521,(R Z718 u94 94)⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),Z2399,Z3937,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2806,Z4116⟩,⟨Z491,(R u101 Z1933 101),Z3247,Z491⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3647,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1131 21),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R Z3961 u79 79),(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1755,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4136⟩,⟨Z517,(R u101 Z1987 101),Z3323,Z517⟩,⟨Z933,(R u101 Z2320 101),Z3769,Z933⟩,⟨Z1220,Z2548,(R Z3983 u26 26),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1389 91),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4025⟩,⟨Z359,(R u100 Z1845 100),(R u121 Z3037 121),Z359⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u57 Z2070 57),Z3489,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2383,Z3920,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1493 85),(R u37 (R u21 Z2716 21) 37),(R Z4049 u26 26)⟩,⟨(R u65 Z446 65),(R u101 Z1891 101),(R Z3155 u126 126),(R u65 Z446 65)⟩,⟨Z814,(R (R Z2142 u58 58) u170 170),Z3557,Z814⟩,⟨(R u85 Z1066 85),Z2404,(R Z3943 u14 14),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 (R u65 Z1704 65) 101),(R u56 Z2814 56),Z4121⟩,⟨Z497,(R u101 Z1939 101),Z3259,Z497⟩,⟨(R (R Z908 u22 22) u26 26),(R Z2219 u108 108),Z3665,(R (R Z908 u22 22) u26 26)⟩,⟨(R u85 Z1158 85),(R Z2482 u108 108),(R Z3968 u79 79),(R u85 Z1158 85)⟩⟩,⟨⟨Z179,Z1765,(R u57 Z2926 57),Z4142⟩,⟨Z530,(R u101 Z2000 101),Z3328,Z530⟩,⟨Z943,(R u62 Z2332 62),Z3824,Z943⟩,⟨(R u121 Z1268 121),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3996,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u91 Z1393 91),Z2645,Z4029⟩,⟨Z401,(R (R u100 Z1865 100) u108 108),(R u121 (R u91 Z3041 91) 121),Z401⟩,⟨(R Z615 u108 108),(R u121 Z2093 121),Z3496,(R Z615 u108 108)⟩,⟨Z1029,Z2388,Z3927,Z1029⟩⟩,⟨⟨Z87,(R u32 Z1562 32),(R u101 (R u85 Z2742 85) 101),Z4088⟩,⟨Z459,(R u101 (R Z1904 u69 69) 101),(R u62 (R u30 Z3178 30) 62),Z459⟩,⟨Z830,(R (R Z2166 u108 108) u122 122),Z3610,Z830⟩,⟨(R u85 Z1103 85),Z2411,(R Z3951 u14 14),(R u85 Z1103 85)⟩⟩,⟨⟨Z139,(R (R Z1734 u33 33) u36 36),Z2832,Z4126⟩,⟨Z501,(R u37 Z1960 37),(R (R (R Z3312 u96 96) u120 120) u126 126),Z501⟩,⟨Z923,(R u37 Z2278 37),Z3696,Z923⟩,⟨(R u85 Z1171 85),(R Z2487 u108 108),(R Z3973 u79 79),(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1788 u33 33) u36 36),(R u121 Z2939 121),Z4148⟩,⟨Z542,Z2020,Z3357,Z542⟩,⟨(R u91 Z967 91),(R u62 Z2343 62),Z3868,(R u91 Z967 91)⟩,⟨(R u121 Z1280 121),(R Z2588 u122 122),Z4002,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1339 u94 94) u122 122),Z2594,Z4012⟩,⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R u100 Z1800 100),(R u121 Z2944 121),Z4157⟩,⟨(R u91 Z558 91),(R Z2033 u36 36),Z3417,(R u91 Z558 91)⟩,⟨(R u91 Z980 91),Z2362,(R Z3901 u26 26),(R u91 Z980 91)⟩⟩,⟨⟨(R u1 Z42 1),(R u91 Z1429 91),(R u100 Z2683 100),(R Z4040 u26 26)⟩,⟨(R u1 Z414 1),(R (R u100 Z1870 100) u108 108),(R (R Z3104 u108 108) u122 122),(R u1 Z414 1)⟩,⟨Z651,(R u121 Z2109 121),Z3506,Z651⟩,⟨Z1039,Z2394,Z3933,Z1039⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1597 91),(R u62 (R u56 Z2767 56) 62),Z4102⟩,⟨Z486,(R u37 Z1911 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z486⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3641,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1112 85),Z2425,(R Z3956 u14 14),(R u85 Z1112 85)⟩⟩,⟨⟨Z158,(R u100 Z1752 100),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4133⟩,⟨Z512,(R u37 Z1973 37),Z3319,Z512⟩,⟨Z929,(R u101 Z2310 101),Z3756,Z929⟩,⟨(R u32 Z1199 32),Z2537,(R Z3980 u79 79),(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1375 91),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4021⟩,⟨Z305,Z1810,(R u121 Z3028 121),Z305⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u100 Z2055 100),Z3427,(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z990,Z2373,Z3917,Z990⟩⟩,⟨⟨(R u65 Z63 65),(R Z1446 u96 96),(R Z2695 u120 120),(R Z4044 u26 26)⟩,⟨(R u65 Z440 65),(R u37 Z1880 37),(R u57 Z3117 57),(R u65 Z440 65)⟩,⟨(R Z722 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3522,(R Z722 u94 94)⟩,⟨(R u85 Z1060 85),Z2400,Z3939,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1692 65) 101),(R u56 Z2811 56),Z4117⟩,⟨Z492,(R u101 Z1934 101),Z3252,Z492⟩,⟨Z883,Z2214,Z3651,Z883⟩,⟨(R u21 Z1133 21),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3962 u79 79),(R u21 Z1133 21)⟩⟩,⟨⟨Z175,Z1757,(R u57 Z2923 57),Z4138⟩,⟨Z519,(R u101 Z1995 101),Z3325,Z519⟩,⟨Z934,Z2325,Z3773,Z934⟩,⟨Z1235,Z2551,(R Z3984 u26 26),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1390 91),Z2641,Z4026⟩,⟨(R (R Z374 u16 16) u136 136),(R u100 Z1848 100),(R u121 (R u91 Z3038 91) 121),(R (R Z374 u16 16) u136 136)⟩,⟨Z592,(R u57 Z2074 57),Z3491,Z592⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2385,Z3921,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1496 u94 94),(R u37 (R u21 Z2719 21) 37),Z4082⟩,⟨(R u65 Z447 65),(R u101 Z1894 101),(R u62 Z3166 62),(R u65 Z447 65)⟩,⟨Z816,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3559,Z816⟩,⟨(R u85 Z1068 85),Z2406,(R (R Z3944 u14 14) u26 26),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1712,(R u56 Z2815 56),Z4123⟩,⟨Z498,(R u101 Z1941 101),Z3260,Z498⟩,⟨Z920,(R Z2220 u108 108),Z3668,Z920⟩,⟨(R u85 Z1166 85),(R Z2483 u108 108),(R Z3970 u79 79),(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1782,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4143⟩,⟨(R Z533 u27 27),Z2009,Z3351,(R Z533 u27 27)⟩,⟨Z946,(R u62 Z2335 62),Z3825,Z946⟩,⟨(R u121 Z1271 121),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3997,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1422 91),Z2646,Z4031⟩,⟨Z405,(R (R u100 Z1866 100) u108 108),Z3052,Z405⟩,⟨(R Z616 u108 108),(R u121 Z2096 121),Z3500,(R Z616 u108 108)⟩,⟨Z1030,Z2389,Z3929,Z1030⟩⟩,⟨⟨(R u1 Z89 1),(R u32 Z1563 32),(R u101 (R u85 Z2745 85) 101),Z4090⟩,⟨Z463,(R u37 Z1906 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z463⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2167 u108 108) u122 122),Z3613,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1105 85),Z2413,(R Z3952 u14 14),(R u85 Z1105 85)⟩⟩,⟨⟨Z141,(R (R Z1735 u33 33) u36 36),Z2849,Z4127⟩,⟨Z502,(R u37 Z1961 37),(R (R (R Z3314 u96 96) u120 120) u126 126),Z502⟩,⟨Z924,(R u37 Z2287 37),Z3742,Z924⟩,⟨Z1182,Z2488,(R Z3974 u79 79),Z1182⟩⟩,⟨⟨Z184,(R u100 Z1796 100),(R u121 Z2940 121),Z4149⟩,⟨(R u91 Z546 91),(R u56 Z2021 56),Z3378,(R u91 Z546 91)⟩,⟨Z969,(R u62 Z2346 62),Z3895,Z969⟩,⟨Z1328,(R Z2589 u122 122),Z4004,Z1328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1340 u94 94) u122 122),Z2606,Z4015⟩,⟨Z284,(R u100 Z1801 100),(R (R u121 Z2945 121) u122 122),Z4160⟩,⟨(R Z560 u79 79),(R u100 Z2042 100),Z3418,(R Z560 u79 79)⟩,⟨(R u91 Z982 91),Z2366,Z3905,(R u91 Z982 91)⟩⟩,⟨⟨(R u1 Z43 1),(R u91 Z1430 91),(R u100 Z2687 100),(R Z4041 u26 26)⟩,⟨(R u1 Z415 1),(R u37 Z1873 37),Z3105,(R u1 Z415 1)⟩,⟨(R (R Z670 u69 69) u79 79),Z2112,Z3517,(R (R Z670 u69 69) u79 79)⟩,⟨Z1040,Z2395,Z3934,Z1040⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1603 u79 79) u96 96),(R u62 Z2770 62),Z4114⟩,⟨Z488,(R u37 Z1913 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z488⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3644,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1128 u94 94),Z2435,(R Z3958 u14 14),(R Z1128 u94 94)⟩⟩,⟨⟨(R Z163 u36 36),(R u100 Z1753 100),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4134⟩,⟨Z513,(R u101 Z1985 101),Z3321,Z513⟩,⟨Z930,(R u101 Z2311 101),Z3757,Z930⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2541,Z3981,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1384 91),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4023⟩,⟨(R Z326 u5 5),Z1811,(R u121 (R u91 Z3029 91) 121),(R Z326 u5 5)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2064,Z3428,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z992,(R Z2379 u126 126),(R Z3918 u14 14),Z992⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1488 85),Z2700,(R Z4045 u26 26)⟩,⟨(R u65 Z441 65),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z3143 121),(R u65 Z441 65)⟩,⟨(R Z723 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3524,(R Z723 u94 94)⟩,⟨(R u85 Z1062 85),Z2401,(R (R Z3940 u14 14) u79 79),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 (R u65 Z1698 65) 101),(R u56 Z2812 56),Z4118⟩,⟨Z495,(R u101 Z1936 101),Z3257,Z495⟩,⟨Z899,(R Z2217 u108 108),Z3661,Z899⟩,⟨(R u21 Z1140 21),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z3963 u79 79),(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z176 100),Z1758,(R u57 Z2924 57),Z4140⟩,⟨Z521,(R u101 Z1996 101),Z3326,Z521⟩,⟨Z936,Z2329,Z3774,Z936⟩,⟨(R (R (R Z1256 u26 26) u27 27) u29 29),Z2560,Z3990,(R (R (R Z1256 u26 26) u27 27) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1391 91),Z2642,Z4027⟩,⟨(R (R Z377 u16 16) u136 136),(R u100 Z1854 100),(R u121 Z3039 121),(R (R Z377 u16 16) u136 136)⟩,⟨(R Z613 u108 108),(R u57 Z2076 57),Z3493,(R Z613 u108 108)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2386,Z3922,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),Z1553,(R u37 (R u21 Z2720 21) 37),Z4084⟩,⟨(R u65 Z450 65),(R u101 Z1895 101),(R u62 (R u30 Z3167 30) 62),(R u65 Z450 65)⟩,⟨Z818,Z2152,Z3560,Z818⟩,⟨(R u85 Z1073 85),Z2408,(R Z3948 u14 14),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1729,Z2823,Z4124⟩,⟨Z499,Z1958,Z3263,Z499⟩,⟨Z921,(R Z2221 u108 108),Z3670,Z921⟩,⟨(R u85 Z1168 85),(R Z2484 u108 108),(R Z3971 u79 79),(R u85 Z1168 85)⟩⟩,⟨⟨Z181,Z1785,(R u121 Z2937 121),Z4145⟩,⟨(R Z538 u27 27),Z2011,Z3352,(R Z538 u27 27)⟩,⟨(R Z957 u27 27),Z2340,Z3854,(R Z957 u27 27)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3998,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 Z1423 91),(R u100 Z2676 100),Z4033⟩,⟨Z406,(R u100 Z1867 100),(R (R Z3099 u108 108) u122 122),Z406⟩,⟨(R Z617 u108 108),(R u121 Z2100 121),Z3501,(R Z617 u108 108)⟩,⟨Z1036,Z2390,Z3930,Z1036⟩⟩,⟨⟨(R u1 Z90 1),Z1573,(R u101 (R u85 Z2746 85) 101),Z4093⟩,⟨Z474,(R u37 Z1907 37),Z3211,Z474⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2168 u122 122),Z3632,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1106 85),Z2414,(R Z3953 u14 14),(R u85 Z1106 85)⟩⟩,⟨⟨Z146,(R u100 Z1749 100),Z2850,Z4128⟩,⟨Z503,(R u37 Z1969 37),(R (R (R Z3316 u96 96) u120 120) u126 126),Z503⟩,⟨Z925,(R u37 Z2290 37),Z3752,Z925⟩,⟨(R u32 Z1187 32),(R u57 Z2490 57),(R Z3975 u79 79),(R u32 Z1187 32)⟩⟩,⟨⟨(R u100 Z185 100),(R u100 Z1797 100),(R u121 Z2941 121),Z4151⟩,⟨Z547,(R u56 Z2025 56),Z3388,Z547⟩,⟨(R u91 Z970 91),(R Z2351 u14 14),(R Z3897 u79 79),(R u91 Z970 91)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z2591 u122 122),Z4006,(R (R Z1336 u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u91 Z1372 91),Z2610,Z4016⟩,⟨Z287,Z1808,(R u121 Z3026 121),Z4161⟩,⟨Z565,(R u100 Z2048 100),Z3420,Z565⟩,⟨Z985,Z2368,Z3907,Z985⟩⟩,⟨⟨(R u1 Z44 1),Z1434,(R u100 Z2689 100),(R Z4042 u26 26)⟩,⟨(R u1 Z420 1),(R u37 Z1875 37),(R u62 (R u57 Z3106 57) 62),(R u1 Z420 1)⟩,⟨Z710,Z2117,Z3519,Z710⟩,⟨(R u21 Z1052 21),Z2398,Z3935,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 (R u30 Z1608 30) 32),(R (R Z2803 u120 120) u126 126),Z4115⟩,⟨Z489,(R u101 Z1932 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z489⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3645,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1130 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3960 u14 14),(R u21 Z1130 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u100 Z1754 100),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4135⟩,⟨Z516,(R u101 Z1986 101),Z3322,Z516⟩,⟨Z932,(R u101 Z2316 101),Z3765,Z932⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2547,Z3982,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1388 91),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4024⟩,⟨(R (R Z352 u69 69) u79 79),Z1817,(R u121 Z3036 121),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u57 Z2067 57),Z3488,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2382,(R Z3919 u79 79),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1490 85),(R u37 (R u21 Z2710 21) 37),(R Z4047 u26 26)⟩,⟨(R u65 Z443 65),(R u101 Z1890 101),(R u121 Z3144 121),(R u65 Z443 65)⟩,⟨(R (R Z745 u16 16) u143 143),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3525,(R (R Z745 u16 16) u143 143)⟩,⟨(R u85 Z1064 85),Z2402,(R Z3942 u14 14),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 (R u65 Z1703 65) 101),(R u56 Z2813 56),Z4119⟩,⟨Z496,(R u101 Z1937 101),Z3258,Z496⟩,⟨(R (R Z904 u22 22) u26 26),(R Z2218 u108 108),Z3663,(R (R Z904 u22 22) u26 26)⟩,⟨(R u21 Z1144 21),Z2475,(R (R Z3964 u26 26) u79 79),(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1763,(R u57 Z2925 57),Z4141⟩,⟨Z525,(R u101 Z1998 101),Z3327,Z525⟩,⟨Z942,Z2330,Z3823,Z942⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3992,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1392 91),Z2644,Z4028⟩,⟨(R (R Z378 u16 16) u136 136),(R u100 Z1863 100),(R u121 (R u91 Z3040 91) 121),(R (R Z378 u16 16) u136 136)⟩,⟨(R Z614 u108 108),(R u57 Z2080 57),Z3495,(R Z614 u108 108)⟩,⟨Z1018,Z2387,(R Z3923 u26 26),Z1018⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1561 32),(R u101 (R u85 Z2736 85) 101),Z4086⟩,⟨Z455,(R u101 Z1898 101),(R u62 (R u30 Z3168 30) 62),Z455⟩,⟨Z821,(R (R Z2164 u108 108) u122 122),Z3608,Z821⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2409,(R Z3950 u14 14),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1732,Z2824,Z4125⟩,⟨Z500,(R u37 Z1959 37),Z3296,Z500⟩,⟨Z922,Z2222,Z3691,Z922⟩,⟨(R u85 Z1170 85),(R Z2486 u108 108),(R Z3972 u79 79),(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1787 u33 33) u36 36),(R u121 Z2938 121),Z4147⟩,⟨(R u91 Z541 91),(R u56 Z2019 56),Z3353,(R u91 Z541 91)⟩,⟨(R Z962 u27 27),(R u62 Z2341 62),Z3866,(R Z962 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2583,Z4000,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u91 Z1424 91),Z2677,(R Z4037 u26 26)⟩,⟨(R u1 Z408 1),(R (R u100 Z1868 100) u108 108),(R (R Z3101 u108 108) u122 122),(R u1 Z408 1)⟩,⟨Z618,(R u121 Z2102 121),Z3503,Z618⟩,⟨Z1037,Z2391,Z3931,Z1037⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1579 u27 27) u29 29),Z2753,Z4094⟩,⟨(R (R Z480 u14 14) u26 26),(R u37 Z1908 37),Z3227,(R (R Z480 u14 14) u26 26)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2169 u108 108) u122 122),Z3635,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1108 85),Z2416,(R Z3954 u14 14),(R u85 Z1108 85)⟩⟩,⟨⟨Z149,(R u100 Z1750 100),(R Z2855 u120 120),Z4130⟩,⟨Z504,(R u37 Z1970 37),Z3317,Z504⟩,⟨Z926,(R Z2299 u173 173),Z3754,Z926⟩,⟨(R u32 Z1190 32),(R Z2511 u33 33),(R Z3976 u79 79),(R u32 Z1190 32)⟩⟩,⟨⟨(R u100 Z186 100),(R u100 Z1798 100),(R u121 Z2942 121),Z4153⟩,⟨(R u91 Z548 91),(R u56 Z2027 56),Z3412,(R u91 Z548 91)⟩,⟨(R u91 Z971 91),Z2356,Z3899,(R u91 Z971 91)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z2592 u122 122),Z4007,(R (R Z1337 u94 94) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
