import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2695783 : Store4 := (node (node (node (node (node (lf 57349) (lf 30239925518358) (lf 1062977070778040484) (lf 57349)) (node (lf 1286291) (lf 4094042145) (lf 62129856946257) (lf 1286291)) (node (lf 10773348923201055662084) (lf 5302181903) (lf 8255299679) (lf 10773348923201055662084)) (node (lf 15906349229) (lf 14698569883) (lf 3228003) (lf 15906349229))) (node (node (lf 13221798021) (lf 16711622837) (lf 9076870067985174806694) (lf 13221798021)) (node (lf 118759605141640) (lf 6912794631) (lf 1007699) (lf 118759605141640)) (node (lf 56628540203047) (lf 62128917192783) (lf 3195139) (lf 56628540203047)) (node (lf 11745419407) (lf 139103322218701) (lf 126453501706256) (lf 11745419407))) (node (node (lf 2751537159) (lf 8389107771) (lf 68727060930661) (lf 2751537159)) (node (lf 14966841505) (lf 5369282568) (lf 1126035161941164210) (lf 14966841505)) (node (lf 26391030841352) (lf 1080987069898670284) (lf 3178789) (lf 26391030841352)) (node (lf 7583703057) (lf 15101321431) (lf 1474612) (lf 7583703057))) (node (node (lf 113811198713999) (lf 139100905971869) (lf 139104127393965) (lf 113811198713999)) (node (lf 15100813469) (lf 14832771277) (lf 8389615675) (lf 15100813469)) (node (lf 12483674284) (lf 999917878962176198) (lf 3178821) (lf 12483674284)) (node (lf 12550840499) (lf 141302345441489) (lf 126458199326806) (lf 12550840499)))) (node (node (node (lf 1204357) (lf 1107989974287311026) (lf 1892455) (lf 1204357)) (node (lf 1482909) (lf 4161142816) (lf 62129789599792) (lf 1482909)) (node (lf 125906229469349) (lf 14027448519) (lf 8188182590) (lf 125906229469349)) (node (lf 4228259887) (lf 68725987057755) (lf 3309933) (lf 4228259887))) (node (node (lf 4764803079) (lf 4094124083) (lf 136905372803303) (lf 4764803079)) (node (lf 14698127515) (lf 118211393151111) (lf 679987) (lf 14698127515)) (node (lf 96218610196615) (lf 53331750395921) (lf 3318163) (lf 96218610196615)) (node (lf 16040452239) (lf 1826911) (lf 1277980) (lf 16040452239))) (node (node (lf 92918464454791) (lf 8389107765) (lf 68727060930605) (lf 92918464454791)) (node (lf 122056529363086) (lf 1794253) (lf 16577781975) (lf 122056529363086)) (node (lf 6789194545579406164104) (lf 5839151123) (lf 3227943) (lf 6789194545579406164104)) (node (lf 132503030849681) (lf 1008928926708973774) (lf 125356540198966) (lf 132503030849681))) (node (node (lf 927837190414786694) (lf 516155) (lf 62129856897103) (lf 927837190414786694)) (node (lf 10805813393) (lf 15906480325) (lf 16980598971) (lf 10805813393)) (node (lf 7315267629) (lf 1108007568553951430) (lf 3162443) (lf 7315267629)) (node (lf 1482805) (lf 9445746397715736690848) (lf 131956428636256) (lf 1482805)))) (node (node (node (lf 4630585349) (lf 101717107974313) (lf 60480052314150) (lf 4630585349)) (node (lf 47832446984211) (lf 6778560517) (lf 132507057660081) (lf 47832446984211)) (node (lf 1026915284316102788) (lf 16040714439) (lf 141304224751841) (lf 1026915284316102788)) (node (lf 7449468967) (lf 53332555702301) (lf 3342703) (lf 7449468967))) (node (node (lf 11208302727) (lf 12819325083) (lf 132506789388457) (lf 11208302727)) (node (lf 33537319477275) (lf 117661570228358) (lf 2023635) (lf 33537319477275)) (node (lf 127005875364007) (lf 101553901350691461298487312) (lf 3227927) (lf 127005875364007)) (node (lf 62125695688745) (lf 6510338135) (lf 126454307012636) (lf 62125695688745))) (node (node (lf 11342585993) (lf 33538661785629) (lf 13429788191944442740780) (lf 11342585993)) (node (lf 122058542629006) (lf 5436448837) (lf 1153058410315186392) (lf 122058542629006)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3195179) (lf 8560118009301034123400)) (node (lf 132503030800529) (lf 53332689952801) (lf 1753174) (lf 132503030800529))) (node (node (lf 7674638256168252850316) (lf 4228341815) (lf 7449927727) (lf 7674638256168252850316)) (node (lf 29140078370853) (lf 15906480269) (lf 68727664902204) (lf 29140078370853)) (node (lf 11879686309) (lf 16711950553) (lf 3293515) (lf 11879686309)) (node (lf 3557179428) (lf 194620404039779) (lf 136354877866086) (lf 3557179428)))) (node (node (node (lf 13221568645) (lf 136901614297257) (lf 9076870068535266394278) (lf 13221568645)) (node (lf 1777825) (lf 13691822212) (lf 9445818464107209818288) (lf 1777825)) (node (lf 56628003282983) (lf 16040714383) (lf 141304157569248) (lf 56628003282983)) (node (lf 11879702695) (lf 12839492372788972978204) (lf 85771570872336) (lf 11879702695))) (node (node (lf 13356032135) (lf 9224227824150620029082) (lf 1117020816129425576) (lf 13356032135)) (node (lf 10537361549) (lf 5436383241) (lf 2056371) (lf 10537361549)) (node (lf 1035927981531652230) (lf 132506252353741) (lf 3293467) (lf 1035927981531652230)) (node (lf 7583703085) (lf 12913153249393756520526) (lf 1376296) (lf 7583703085))) (node (node (lf 918828892453707908) (lf 95509714816837451367415836) (lf 139104396091597) (lf 918828892453707908)) (node (lf 6509830161) (lf 7315497029) (lf 1153058409375531192) (lf 6509830161)) (node (lf 163831125229612) (lf 51682885648454) (lf 3326251) (lf 163831125229612)) (node (lf 3557187603) (lf 53332488618016) (lf 1966192) (lf 3557187603))) (node (node (lf 1812127763) (lf 105015844192430) (lf 132507191861423) (lf 1812127763)) (node (lf 29140078338053) (lf 6376005711) (lf 1153060609606910140) (lf 29140078338053)) (node (lf 12684992677) (lf 6376087635) (lf 3277149) (lf 12684992677)) (node (lf 30239992635415) (lf 59380406698020) (lf 30239992635415) (lf 30239992635415))))) (node (node (node (node (lf 155653) (lf 34088551759894) (lf 1044961022799544484) (lf 155653)) (node (lf 1482899) (lf 4161241136) (lf 62129856946225) (lf 1482899)) (node (lf 10773348927599370608644) (lf 7449862223) (lf 8255168575) (lf 10773348927599370608644)) (node (lf 15906218125) (lf 16846119067) (lf 3309923) (lf 15906218125))) (node (node (lf 1105927) (lf 16711622825) (lf 132506789404901) (lf 1105927)) (node (lf 1270064576834273307) (lf 56630687948871) (lf 1007667) (lf 1270064576834273307)) (node (lf 10846928735012546469894) (lf 6510223437) (lf 3227907) (lf 10846928735012546469894)) (node (lf 16040452263) (lf 123709890863261) (lf 131951059927056) (lf 16040452263))) (node (node (lf 2751537157) (lf 68723570860085) (lf 62129722662989) (lf 2751537157)) (node (lf 14966841499) (lf 5369266184) (lf 16712130791) (lf 14966841499)) (node (lf 26391030824968) (lf 1080978823360118928) (lf 3227941) (lf 26391030824968)) (node (lf 91882494582086001678942224) (lf 15101321423) (lf 1490998) (lf 91882494582086001678942224))) (node (node (lf 11745222791) (lf 139100905906333) (lf 1080994217999302828) (lf 11745222791)) (node (lf 1319057) (lf 15906513101) (lf 1007707) (lf 1319057)) (node (lf 1417261) (lf 1108007568621101266) (lf 3227973) (lf 1417261)) (node (lf 12550856883) (lf 8302034753247350751392) (lf 131955757547606) (lf 12550856883)))) (node (node (node (lf 1204359) (lf 1107986675685277862) (lf 60480052543558) (lf 1204359)) (node (lf 1482885) (lf 4026925088) (lf 62129655382064) (lf 1482885)) (node (lf 125906229502117) (lf 14966989007) (lf 8188051518) (lf 125906229502117)) (node (lf 7449485359) (lf 53332555816989) (lf 3342701) (lf 7449485359))) (node (node (lf 2617434119) (lf 4501284810151336230938) (lf 132506789404841) (lf 2617434119)) (node (lf 14698373275) (lf 127007486173319) (lf 67076786634802) (lf 14698373275)) (node (lf 100616656707719) (lf 7584096337) (lf 3326211) (lf 100616656707719)) (node (lf 8781505959783715618958) (lf 53332690034775) (lf 117658213859356) (lf 8781505959783715618958))) (node (node (lf 11342520455) (lf 4094009373) (lf 62129722466349) (lf 11342520455)) (node (lf 122058542678170) (lf 1794255) (lf 16577781943) (lf 122058542678170)) (node (lf 8560118009301034123428) (lf 14698602707) (lf 3309863) (lf 8560118009301034123428)) (node (lf 97318390276241) (lf 1843297) (lf 126456051843126) (lf 97318390276241))) (node (node (lf 6493974569610265067656) (lf 4228309039) (lf 7584211023) (lf 6493974569610265067656)) (node (lf 15100813469) (lf 13758931085) (lf 138555311210682) (lf 15100813469)) (node (lf 4094009381) (lf 136904298930391) (lf 3195211) (lf 4094009381)) (node (lf 33538661834789) (lf 9445746396616225063072) (lf 126459138850916) (lf 33538661834789)))) (node (node (node (lf 4630814725) (lf 12416639157) (lf 128108608413863) (lf 4630814725)) (node (lf 47832446984199) (lf 1459221259950268420) (lf 9445818464107210014928) (lf 47832446984199)) (node (lf 1026919682631049348) (lf 13893165199) (lf 141304224686305) (lf 1026919682631049348)) (node (lf 4228243471) (lf 68725987057693) (lf 3252619) (lf 4228243471))) (node (node (lf 13355786375) (lf 16845889723) (lf 136904835899561) (lf 13355786375)) (node (lf 51129505521691) (lf 126457663250566) (lf 2023603) (lf 51129505521691)) (node (lf 127005875298439) (lf 132506252353743) (lf 3277079) (lf 127005875298439)) (node (lf 7583703087) (lf 6510338127) (lf 131951865233436) (lf 7583703087))) (node (node (lf 86321394720901) (lf 68723570810925) (lf 139104396091621) (lf 86321394720901)) (node (lf 1318945) (lf 6241787981) (lf 1153058410315186360) (lf 1318945)) (node (lf 8560118009301034107016) (lf 52232641470487) (lf 3244331) (lf 8560118009301034107016)) (node (lf 1466419) (lf 53332622934096) (lf 1835104) (lf 1466419))) (node (node (lf 7674638256168252850312) (lf 4228309039) (lf 13503521126143398363182) (lf 7674638256168252850312)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 68727664771132) (lf 29139809902597)) (node (lf 12685025453) (lf 136354476007638) (lf 3342667) (lf 12685025453)) (node (lf 4026966052) (lf 15504023779) (lf 138553901154406) (lf 4026966052)))) (node (node (node (lf 1155205) (lf 16711622839) (lf 8781695141208057757862) (lf 1155205)) (node (lf 1515657) (lf 1630279) (lf 9445818464106941382832) (lf 1515657)) (node (lf 30239321546759) (lf 1712209) (lf 141303889133792) (lf 30239321546759)) (node (lf 12819243183) (lf 139103322218715) (lf 92368640737296) (lf 12819243183))) (node (node (lf 891803995215036551) (lf 1548349) (lf 1117024664621465768) (lf 891803995215036551)) (node (lf 12684861595) (lf 5369282628) (lf 1859795) (lf 12684861595)) (node (lf 1384489) (lf 123709085556881) (lf 3244321) (lf 1384489)) (node (lf 3288670225) (lf 123710025195735) (lf 117659019165736) (lf 3288670225))) (node (node (lf 9731956871) (lf 139100906021045) (lf 139104396091565) (lf 9731956871)) (node (lf 1297089471455658000) (lf 7315628109) (lf 2056315) (lf 1297089471455658000)) (node (lf 1433773) (lf 51682885648406) (lf 3178801) (lf 1433773)) (node (lf 3959873587) (lf 123710025212065) (lf 2031736) (lf 3959873587))) (node (node (lf 3422740499) (lf 4228358193) (lf 131407143362735) (lf 3422740499)) (node (lf 55528894341157) (lf 7449747535) (lf 1153060609606779068) (lf 55528894341157)) (node (lf 11611185293) (lf 6376087579) (lf 3293533) (lf 11611185293)) (node (lf 34638307581975) (lf 55531914428452) (lf 34638307581975) (lf 34638307581975))))) (node (node (node (node (lf 141838207991812) (lf 105015642841255) (lf 1062975421309026468) (lf 141838207991812)) (node (lf 12147990675) (lf 4161241120) (lf 62129789829200) (lf 12147990675)) (node (lf 99517413531813) (lf 7449731087) (lf 7449862207) (lf 99517413531813)) (node (lf 1433647) (lf 9224371956933029675162) (lf 3342691) (lf 1433647))) (node (node (lf 1543577607) (lf 1116994424628740264) (lf 136904835916005) (lf 1543577607)) (node (lf 10537361555) (lf 12027736550504854511622) (lf 811091) (lf 10537361555)) (node (lf 10847144907794660253702) (lf 7583965261) (lf 3252619) (lf 10847144907794660253702)) (node (lf 12819226767) (lf 139103322218653) (lf 92369446043676) (lf 12819226767))) (node (node (lf 2751602697) (lf 4094074925) (lf 62129722662957) (lf 2751602697)) (node (lf 14966841487) (lf 181425459019852) (lf 16712130775) (lf 14966841487)) (node (lf 101716705222823) (lf 1728595) (lf 3309861) (lf 101716705222823)) (node (lf 97318524493969) (lf 14967070935) (lf 117659958689846) (lf 97318524493969))) (node (node (lf 13892706439) (lf 1564735) (lf 1957999) (lf 13892706439)) (node (lf 1843361) (lf 14027432077) (lf 1007675) (lf 1843361)) (node (lf 3288703013) (lf 1108004270019068102) (lf 3293509) (lf 3288703013)) (node (lf 12282388627) (lf 9445746397716005191840) (lf 138552827412566) (lf 12282388627)))) (node (node (node (lf 9798992004) (lf 1107989974287311014) (lf 60480052543526) (lf 9798992004)) (node (lf 12147990661) (lf 1613893) (lf 141303419363565) (lf 12147990661)) (node (lf 125906229436549) (lf 16040730831) (lf 7382745150) (lf 125906229436549)) (node (lf 4228243495) (lf 68725718605853) (lf 3211631) (lf 4228243495))) (node (node (lf 4764917767) (lf 12819341499) (lf 136904835915945) (lf 4764917767)) (node (lf 981886983818403986) (lf 127008023044231) (lf 2056439) (lf 981886983818403986)) (node (lf 127005875314855) (lf 6510223377) (lf 3350935) (lf 127005875314855)) (node (lf 1450033) (lf 6510338139) (lf 123155772080156) (lf 1450033))) (node (node (lf 9731907717) (lf 8389107757) (lf 68726792429613) (lf 9731907717)) (node (lf 999903581619568782) (lf 14631420108) (lf 16577650871) (lf 999903581619568782)) (node (lf 8560081976655523119240) (lf 14430134419) (lf 3326247) (lf 8560081976655523119240)) (node (lf 132503030833321) (lf 53332690051153) (lf 131953610063926) (lf 132503030833321))) (node (node (lf 7674566190327676371080) (lf 516151) (lf 7584210991) (lf 7674566190327676371080)) (node (lf 15100813457) (lf 15906611405) (lf 2072701) (lf 15100813457)) (node (lf 7315234853) (lf 15101272279) (lf 3244363) (lf 7315234853)) (node (lf 32988906012708) (lf 1859683) (lf 131956697071716) (lf 32988906012708)))) (node (node (node (lf 9463472261) (lf 136901614297269) (lf 127008828350631) (lf 9463472261)) (node (lf 1252030384766599174) (lf 125907840311429) (lf 9445818464107210014896) (lf 1252030384766599174)) (node (lf 1368103) (lf 16040845519) (lf 141303956250849) (lf 1368103)) (node (lf 7449600047) (lf 68725718491165) (lf 3187075) (lf 7449600047))) (node (node (lf 11208351879) (lf 12550824091) (lf 136905372803241) (lf 11208351879)) (node (lf 33537319477261) (lf 5436399685) (lf 2056419) (lf 33537319477261)) (node (lf 819750800968704134) (lf 123709085573265) (lf 3293463) (lf 819750800968704134)) (node (lf 3288703017) (lf 6376087639) (lf 136349911810076) (lf 3288703017))) (node (node (lf 95118293082253) (lf 68723570810909) (lf 132507057823949) (lf 95118293082253)) (node (lf 2214830097) (lf 7315529805) (lf 1153058410315055288) (lf 2214830097)) (node (lf 385069) (lf 47834326425623) (lf 3260715) (lf 385069)) (node (lf 3691421747) (lf 53332622934048) (lf 1867876) (lf 3691421747))) (node (node (lf 7674638256168252833928) (lf 12819325111) (lf 132507192058063) (lf 7674638256168252833928)) (node (lf 55528894308389) (lf 1695823) (lf 141304224768237) (lf 55528894308389)) (node (lf 11879686285) (lf 1794139) (lf 3178833) (lf 11879686285)) (node (lf 846777897163571364) (lf 1876069) (lf 138554572243056) (lf 846777897163571364)))) (node (node (node (lf 1351813) (lf 12416622761) (lf 9076843046387410583718) (lf 1351813)) (node (lf 1777801) (lf 5839118407) (lf 9445818463007429755056) (lf 1777801)) (node (lf 56628540153895) (lf 6510223439) (lf 3162371) (lf 56628540153895)) (node (lf 16040468655) (lf 123709890977949) (lf 1179664) (lf 16040468655))) (node (node (lf 1122313) (lf 4094124085) (lf 1117024664621449384) (lf 1122313)) (node (lf 14832345229) (lf 43985163288584) (lf 1859763) (lf 14832345229)) (node (lf 26940786663461) (lf 132505178579089) (lf 3293473) (lf 26940786663461)) (node (lf 7583703081) (lf 15101321435) (lf 125355600674856) (lf 7583703081))) (node (node (lf 11745239183) (lf 139100906021021) (lf 139104127590605) (lf 11745239183)) (node (lf 1319069) (lf 3984911095072614285324) (lf 1024123) (lf 1319069)) (node (lf 1532077) (lf 47834259308566) (lf 3277117) (lf 1532077)) (node (lf 3691405331) (lf 141302345490649) (lf 2064508) (lf 3691405331))) (node (node (lf 369322658980085779) (lf 4228358177) (lf 131957436039342) (lf 369322658980085779)) (node (lf 55528894275589) (lf 6375989319) (lf 1139548160517701820) (lf 55528894275589)) (node (lf 15906218149) (lf 4501428942933745877018) (lf 3211615) (lf 15906218149)) (node (lf 34088551858214) (lf 59380406452260) (lf 34088551858214) (lf 34088551858214))))) (node (node (node (node (lf 1106053) (lf 855785096552530086) (lf 1062977070777794724) (lf 1106053)) (node (lf 1286277) (lf 34088887386144) (lf 62129789829168) (lf 1286277)) (node (lf 125905692598437) (lf 4058707078566841466894) (lf 8188182622) (lf 125905692598437)) (node (lf 3288719399) (lf 1810525) (lf 3178861) (lf 3288719399))) (node (node (lf 2617319431) (lf 4228358203) (lf 128108608659625) (lf 2617319431)) (node (lf 12550643867) (lf 127008023109831) (lf 811059) (lf 12550643867)) (node (lf 10847144912193109417990) (lf 62128917192781) (lf 3293443) (lf 10847144912193109417990)) (node (lf 16040583343) (lf 139103053652125) (lf 100066027552796) (lf 16040583343))) (node (node (lf 9731907719) (lf 4094074909) (lf 68727060930637) (lf 9731907719)) (node (lf 104464343318670) (lf 1695949) (lf 16712130743) (lf 104464343318670)) (node (lf 128104447402121) (lf 6107619411) (lf 3211559) (lf 128104447402121)) (node (lf 132503030849705) (lf 14967038159) (lf 123157516910646) (lf 132503030849705))) (node (node (lf 13892968591) (lf 4228341815) (lf 7584211047) (lf 13892968591)) (node (lf 15100813457) (lf 14832738501) (lf 16980599003) (lf 15100813457)) (node (lf 4094042157) (lf 1108007568621101254) (lf 3342663) (lf 4094042157)) (node (lf 837769598330101906) (lf 9445746397716005126304) (lf 126458870415456) (lf 837769598330101906)))) (node (node (node (lf 2483101701) (lf 1107989974220161190) (lf 56631426072614) (lf 2483101701)) (node (lf 98966516678788) (lf 6778626117) (lf 132507192107217) (lf 98966516678788)) (node (lf 810742502202318980) (lf 14966972615) (lf 141304224751857) (lf 810742502202318980)) (node (lf 3154436111) (lf 68725987057741) (lf 3285391) (lf 3154436111))) (node (node (lf 4765048839) (lf 16845873339) (lf 136905372803301) (lf 4765048839)) (node (lf 1286173) (lf 126458200178887) (lf 2023651) (lf 1286173)) (node (lf 127004935774343) (lf 7583965201) (lf 3211543) (lf 127004935774343)) (node (lf 3288719401) (lf 53332690001999) (lf 125354795368476) (lf 3288719401))) (node (node (lf 11342520453) (lf 8389107741) (lf 13429734148748914294828) (lf 11342520453)) (node (lf 122058542678158) (lf 1679437) (lf 2039929) (lf 122058542678158)) (node (lf 8560118005452542083208) (lf 119861130453138) (lf 3162411) (lf 8560118005452542083208)) (node (lf 132503030833297) (lf 53332690051105) (lf 138550679928886) (lf 132503030833297))) (node (node (lf 7674638247921714299016) (lf 516143) (lf 7449927759) (lf 7674638247921714299016)) (node (lf 1351717) (lf 14832738445) (lf 68727664902236) (lf 1351717)) (node (lf 7315365933) (lf 16711885015) (lf 3260747) (lf 7315365933)) (node (lf 4026966066) (lf 6913040483) (lf 131956831289446) (lf 4026966066)))) (node (node (node (lf 1122437) (lf 12416639145) (lf 9076870068535266394310) (lf 1122437)) (node (lf 1252047976952643590) (lf 15302492357) (lf 8892402629997261095088) (lf 1252047976952643590)) (node (lf 30239724216359) (lf 14966972559) (lf 141304157634800) (lf 30239724216359)) (node (lf 4058562945784431820814) (lf 12839366271999406604316) (lf 3219847) (lf 4058562945784431820814))) (node (node (lf 13355835527) (lf 16845856923) (lf 1080992019110461608) (lf 13355835527)) (node (lf 51131384602653) (lf 5436399625) (lf 2056403) (lf 51131384602653)) (node (lf 1035923583082487942) (lf 132505178595473) (lf 3326231) (lf 1035923583082487942)) (node (lf 62125695672361) (lf 6376054863) (lf 138548935098396) (lf 62125695672361))) (node (node (lf 112710479126669) (lf 68723570745373) (lf 132507057823917) (lf 112710479126669)) (node (lf 6509830173) (lf 6241755205) (lf 1121531562716496056) (lf 6509830173)) (node (lf 483373) (lf 52232641372183) (lf 3309867) (lf 483373)) (node (lf 3959857203) (lf 53332622835744) (lf 1884262) (lf 3959857203))) (node (node (lf 1204243) (lf 12819292335) (lf 132507192058031) (lf 1204243)) (node (lf 55528088969221) (lf 5436465223) (lf 1153060609606910172) (lf 55528088969221)) (node (lf 15906250925) (lf 6376104027) (lf 3178845) (lf 15906250925)) (node (lf 1499191) (lf 59380406698052) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1613957) (lf 136901614280873) (lf 9076870068535266164902) (lf 1613957)) (node (lf 14564139145) (lf 6912925767) (lf 1007715) (lf 14564139145)) (node (lf 56627600613383) (lf 7583965263) (lf 3187075) (lf 56627600613383)) (node (lf 12819226791) (lf 139103053766813) (lf 123154966773776) (lf 12819226791))) (node (node (lf 22541129293831) (lf 4094124061) (lf 1941613) (lf 22541129293831)) (node (lf 8117414157133615939724) (lf 4698177544) (lf 1728691) (lf 8117414157133615939724)) (node (lf 26391030841380) (lf 132506252353681) (lf 3326241) (lf 26391030841380)) (node (lf 62125695639569) (lf 123710025162959) (lf 131952670539816) (lf 62125695639569))) (node (node (lf 13892722831) (lf 139100905971885) (lf 139104127590573) (lf 13892722831)) (node (lf 10805813393) (lf 14027432133) (lf 8389615707) (lf 10805813393)) (node (lf 1532079) (lf 51682885550102) (lf 3350935) (lf 1532079)) (node (lf 12282405043) (lf 141302345490593) (lf 125358687682646) (lf 12282405043))) (node (node (lf 14161240211) (lf 4228259873) (lf 1974385) (lf 14161240211)) (node (lf 10773132750418941878276) (lf 7449731143) (lf 1153060608667254972) (lf 10773132750418941878276)) (node (lf 12684992653) (lf 14967070875) (lf 3318163) (lf 12684992653)) (node (lf 34088551858198) (lf 1062977070778040516) (lf 34088551858198) (lf 34088551858198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8322fbc29f06b1 0x822103c2070966 0x1374285420d83be 0x17ee250850a8bf3) (w 0x7f22fec29f06bd 0x4040ac8273022e 0x147c29285410aa6 0x17fe002851d0a46)) (q (w 0x180625984bd0831 0x7fa301c4670a11 0xef416646058946 0x12a41ad46078786) (w 0x182e0ea81fe8c13 0x20c306c08b0019 0xd8425883668c1f 0x177422985d486c3))) (q (q (w 0x12b427b43678bb2 0x184e07280a08c23 0x15aa30ac3ef0815 0x1284283456b8b2e) (w 0x9b4285461786b2 0x186e29780948c33 0x25a30ec0dd018d 0x63c0fe461f8a5e)) (q (w 0x374064418f8326 0x18860ea81f08327 0x14d2311c45309fd 0x15fc2b845298a52) (w 0x14d60ac82c50aae 0xc0618083050c2d 0xc160ac852d0ab1 0x81a2acc5fb06b1)))) (q (q (q (w 0x129c1fd46178256 0x189e13084fa8c4b 0x1702298c5930a61 0x18ae2d486298112) (w 0x25604a852d0a6d 0x13fa29bc17102c1 0x18be1d3862d88b2 0x13fa1efc3df09f5)) (q (w 0x138c2854631887e 0x12c425f820a8c67 0x155e2ab81588c6b 0x54231bc4670a19) (w 0xe943134639825e 0x18ee266820a8c4f 0x7ba31ec0f503e5 0xe4c279463f83aa))) (q (q (w 0x9b40de82888c83 0x191626e84f28c87 0x170a323c2210b81 0x9b40fe46498436) (w 0x193607a81ec8c97 0xc3c1bfc37f0791 0x1632327c0cf018e 0x11cc2c6c2c50ad6)) (q (w 0x192c25186188ca3 0x164c29146538762 0x58232ac0050aa6 0x10fc245465784be) (w 0x195e12d86568cb3 0xe1232dc3b106b1 0x7f232ec0a9073e 0x7540fe465f894e))))) (q (q (q (q (w 0x97413181608cc3 0x118400f82f284bb 0x324118827885e7 0x14b42954279819e) (w 0x14ae0f184c088c3 0x582296c0f5027d 0x1374277466383c6 0x199e13686608ccb)) (q (w 0x7c2334c4e70981 0x9240f7466b81de 0x6640a281348cdb 0x19be124828a828b) (w 0x924338c44909e1 0x19d624184f08ce7 0x148e29285230009 0x1642292c0a70195))) (q (q (w 0xb642774677860a 0x198e33182088cf3 0x77c0fa467b8262 0x78c11984c08cfb) (w 0x19fe09881610cf6 0xf6232ac65502b1 0x154c0ac4681865a 0x15b62b682c48aa7)) (q (w 0x8e2341c1bd0a59 0x8541064239814e 0x1a1622f8400842b 0x192c343c4a30a15) (w 0x147c28e80048d13 0x147e1d483d48a3b 0x19da345c0a90599 0x142c0ca847304d2)))) (q (q (q (w 0x75410046778a0e 0x58427a852a8d1b 0x1a3e254835c8a57 0x822348c24909e1) (w 0x73c038469383a6 0x19fc0ae84ea8d2b 0x194c2e144eb896e 0x1a5e30785c08cff)) (q (w 0xdbc26b46998072 0x86c20984c30d37 0x136026806c8d3b 0x1004342834f0a55) (w 0xa5c14c80210012 0x14ae1a784c0852f 0x58408781e30012 0xffc20184f508be))) (q (q (w 0x6f429685d489eb 0x143c14b85d909ea 0xb1c16585dd0b72 0xe408a869d0562) (w 0x1a64096813103d2 0x134c2618413082a 0xa5e10d84130986 0x45427ac6670c91)) (q (w 0x104c261836f09ae 0x45433f46498d32 0x19fc33385c48cff 0x192414b8699022a) (w 0x19260de828a852f 0x193c05282050a55 0xf520c9c0dd0326 0x16a4102c39301ae)))))) (q (q (q (q (q (w 0xc3c18984eb0326 0x135c1b782b10596 0x104c01c84c30436 0xa5c27683cb082a) (w 0x64c30c85c28327 0x135a0c9c29709ba 0xec42e8836f09ea 0x104c26181150326)) (q (w 0x8dc11a84c08327 0xb142b5857c846b 0x136029804c846f 0xa1a14bc1a100d1) (w 0x88426b42878382 0x183c0c985c08827 0x137430c41938072 0x1342275c3b1082b))) (q (q (w 0xc4c34544f58986 0x14ae30380cf0196 0xf8a2b5c3710825 0x10fc243457d8612) (w 0x19fe10d82088c0f 0x1a660f884a707f1 0x13e425c817103e9 0x174039417182ee)) (q (w 0x1a7e23385068d3b 0x130c21283f30839 0x1a8e1f7840c8d43 0x5740f0811103e9) (w 0x1a9e01c820a8d4b 0x14d2354c31108f9 0x103a355c46f08e2 0x67c09b46ad894a)))) (q (q (q (w 0x1abe25f86350412 0x1a8a358c0310141 0x127c20546b388ce 0x1ade26e85068d6b) (w 0x13c21f4c3c107d1 0xa6c21046b98882 0x11041fe46bb88ca 0x1afe00b80a08d7b)) (q (w 0x1b06261842509ad 0x13e20d5c05d0355 0x119c2eb46c388a6 0xa7c1ae46c58bb2) (w 0x14de0cd85368d8f 0x7d2364c0330839 0xb8c1f546cb897a 0x1b3e17880588d9b))) (q (q (w 0xb0a230c4610009 0x4cc10546d1808a 0x1b5614f84108da7 0x82a36bc05d019d) (w 0x67e0ef820d033e 0x1b6625684e902c2 0x1b6e19784670911 0x81a36ec4cb0419)) (q (w 0x121a36fc11504ca 0x6ec2d146e188ce 0x68406745a3837a 0x103a371c277040e) (w 0x1b9e14f86e587de 0x1aa374c17d09fd 0xf92375c031006a 0xfcc20b46ed8752))))) (q (q (q (q (w 0x1bc626e85088ddf 0x1bce2e7824f0b4d 0x17ce2f9824f0b61 0xa5a37ac4b50809) (w 0x131c10a4297806a 0x19fe263867e842b 0x5c2026c0e90099 0x132c33d417184be)) (q (w 0x14ae070852a8cf7 0xc02258c4b10d5d 0x149c0024301876e 0x1629080048a4f) (w 0x562290c54f02b1 0x15540ac454f8aa2 0x15462b482c482b3 0xb122aac56f0589))) (q (q (w 0x15cc16245698ae2 0x15be2c083f0858b 0xfc22b8c58507e1 0x165429043f18b06) (w 0x15462ca85508a43 0x153a002c5970009 0x164c2a1454f8b2e 0x15262c985488a87)) (q (w 0x15ba2b1c5930ac5 0x163c0ac456f8b26 0x15562c7855482b3 0x14f229cc57f0a71) (w 0x15fc2b2453d8afe 0x15ce2bf857a8acb 0x15a2293c57f0a4d 0x157c2a645698afe)))) (q (q (q (w 0x14fe2af853e8a9b 0x1a622afc67b040d 0x9242db457b81ea 0x75c32a457f848e) (w 0x7bc079858183b2 0x91c145458383e6 0x4b4265841c8b0b 0x118c0c084fa8b1f)) (q (w 0x16560e082888b27 0x19322c9c59309ed 0x82a2cbc6b90946 0x142232ac4cd0dd6) (w 0x139430c467b88ca 0x1abe00e81f48d33 0xb0a352c6a503c2 0x5f423146f78656))) (q (q (w 0x13e427d81f505da 0x442231c4ad0966 0x12e40fa801d02fa 0x18ca37cc4ff09f6) (w 0xc9c1624633875a 0x110c24243218642 0x1bf625b83648df7 0x139c1e2834b0cb9)) (q (w 0x15a42c484508cbb 0x1c060ee81fe8dff 0x7fa381c3ad07a9 0x13a427d47058952) (w 0x9640ac855c8e0f 0x15761c5870284b3 0x1c0e1f784670815 0x802384c4a303f9))))))) (q (q (q (q (q (q (w 0x154035470b8236 0x137435c470d80b6 0x1c461e383608e1f 0x1422389c4e109e5) (w 0x143238ac1890316 0x1c5238bc1890316 0x1c260c481870e12 0x6aa2bac5510ae9)) (q (w 0x129c20741ab84ee 0x62c0c386a28e33 0x1c761f783f88e37 0xff238fc3ef07ed) (w 0x142a1fec2d705b6 0xa12390c26909ca 0xbec28347238476 0xa12392c3b307ae))) (q (q (w 0x4cc107472784d2 0x1cae132850a8e53 0x1cb614d83a906c1 0x113a397c4e50a11) (w 0x11ca398c5690b12 0x90439345918b22 0x6bc0da85568e4f 0x1cd613782888e67)) (q (w 0x14d239bc4cd06c5 0x13a427e47398e42 0x1cf614d83608e77 0x13e239fc4e909f1) (w 0x1d060b0865708b6 0x1d0e1c9824f09e5 0x1d161d983ad0ad1 0xf623a3c4650a19)))) (q (q (q (w 0xcb41eb43298652 0xda425d841c8e93 0x137e26f84ee8e97 0x107420b81a30269) (w 0x1d3e1a6800c8e9b 0x1d460e4805d00e1 0xa223a9c05b00d5 0xdbc26a471b8e36)) (q (w 0x24c0924755898a 0x1cc00a80588eaf 0x694034401580e2 0x1ada034c0cb0192) (w 0x144426a41a588ce 0xbbc05e80588eb3 0x1b403981750036 0x2f622084868037))) (q (q (w 0x1d620bac3db07bd 0x13da177c371098e 0x132c36943db88a6 0xefc01982b287bf) (w 0x1b22369c36306ca 0xcac1eb46c98062 0x1d7628784d48eb7 0xaca3afc63506c9)) (q (w 0xd341b28363061e 0x14d21b2c4c5061f 0x142c17f846d09ca 0x17da3b0c3590a1a) (w 0x81c08a86ad8d5a 0xa7c2fc876384ca 0x115c08584008ecb 0x1d9e26184d288af))))) (q (q (q (q (w 0x2043b4c0870019 0x105c0c984188ed7 0x1db61f984008327 0xffa3b7c42f09a5) (w 0x1b9a3b8c42507e6 0x143c3b74773822a 0x10941f981928edf 0x109426941938986)) (q (w 0xc0418347758986 0xc1e235829d0603 0x184622986110edd 0x165a260c3f30981) (w 0x137425545978492 0x1de607283e48eef 0xa1233ac6750a11 0x1df606b877b84da))) (q (q (w 0x8ec3bd477f848e 0x144c19f83e68f03 0x1e1603380ce8f07 0x15f23c3c24f0c55) (w 0x91c0f7457d877e 0x1e123c5c1d50f13 0x9b414147858786 0x1e3e0dd82888f1b)) (q (w 0x1e46261842909a1 0x13d23c9c26d0a11 0x9b430144f5884a 0x1e5e15483608f2b) (w 0x7fa3ccc4530801 0x1e760ea879b84da 0x194a3cfc4dd0f29 0xe0c0564653823a)))) (q (q (q (w 0xea420a438389d2 0x12b425b83628f43 0x1b3636684fe8f47 0xa2a3d2c0e507d5) (w 0x114c39f47a781aa 0xefe1df87968e7f 0x2fa3cbc3f30805 0x93433847a980ae)) (q (w 0xe8c07083e28ce3 0x70419784888f57 0x1ebe11084d48f5b 0x135a3d8c34b06c5) (w 0x6f424447b3885a 0xdbc11184d68f6b 0x1d23dbc4c5085a 0x188a3dcc33d00ae))) (q (q (w 0x11e424a47bb84c2 0x10e609d8438892b 0x5023dec0d70509 0x79410547bf822a) (w 0x1f0e32c84fc8f83 0x83a3e2c5130c45 0x143c26947c7899a 0x1f2e0dd81428f93)) (q (w 0x82a3e6c0eb07cd 0xcc3af47cf825a 0x1e1a3afc4cd0062 0xea41f147878492) (w 0x1f2621487c88fa3 0x49a3e9c0d30141 0xab43a747d58a92 0x1d3e264836106c6)))))) (q (q (q (q (q (w 0x7d20cec19d08f9 0x43a3ebc10903c2 0xffc0bc87d98042 0x13dc25a840102f3) (w 0x1f6e28784530c46 0xaea3eec3f30b1d 0x111c19284ef05ae 0x1f8611880ac8fbf)) (q (w 0x13dc0c0822d02c1 0x16040f747e389f6 0x1f963f080c88b03 0x190626e82550c81) (w 0x1f723f3c36d06c1 0x1c2c08047dd884e 0x154c29385430126 0x5cc0a445438aae))) (q (q (w 0x1d961d887648fd3 0xa123f5c3870c89 0x3b403947ed849e 0x14443aa47ef867e) (w 0x1fce16c82ba8fe3 0x12223aac2210ea9 0xba414c47f58656 0x884262869a85d3)) (q (w 0x13741d885068d37 0x1fe618882b08fef 0x1fee263821909ad 0x18c23fec24703d9) (w 0x86c17746318476 0x1ffe0e2869c85df 0x196a400c30b07d5 0xbde39282f70942)))) (q (q (q (w 0xa6211cc1e30471 0xce424e40218042 0xe84366480388b2 0x119421f84928d9b) (w 0x130626184c08927 0xd92308c50f0c21 0xedc18343658016 0x106c257841e860f)) (q (w 0x107e21787da8837 0x1882183c31f060d 0xe943dd47db81ea 0x20162b884aa8f77) (w 0x134a403c0fd03e1 0x1272404c4c70432 0x82405c45b039e 0xffc200880d85ce))) (q (q (w 0x2022308c4530c22 0x197c2064809886a 0x102a32fc18b0312 0x20461f7880f853e) (w 0x204e22d825f09fd 0x20560058007011d 0x33c06880dd0159 0x2440ee820081a3)) (q (w 0x200640083e4902f 0xf9a40cc3a509f9 0x122240dc3390746 0x25a40ec1870322) (w 0x207e0ff81fd0056 0x141a410c03906c1 0x1422411c4e3076a 0xedc29a46058c0a))))) (q (q (q (q (w 0xcd41664825876a 0xb4c1ea48278676 0x924322482987ae 0x20b61b785d09057) (w 0x20be2ee850f0bb1 0x492404c50f1011 0x15e22a5c5270a96 0x10b43fd45558aaa)) (q (w 0x20c6300820a8af3 0xfcc09684270831 0x154c2a481229067 0x20d61d8850c8247) (w 0x1cca41bc4610589 0x1cce142828b04ce 0x7c241cc34d0e6d 0x12e427b483b81ea))) (q (q (w 0x67e109819e907b 0x20fe2a88577072d 0x21063a782b306c1 0x11ac28382f90909) (w 0x186e002861a9087 0x11ca422c2110cf9 0xb8c1f144738316 0x132c3e742ed85da)) (q (w 0x1d76263875c8f9f 0x20ca423c4dd0c05 0xcc15848498996 0x213607a81429097) (w 0x1982427c4b30d5d 0x119c05e4851823a 0x1cf639e841090a7 0x50242ac4490a69)))) (q (q (q (w 0x132c1074857823a 0x10043ec83fe90b3 0x216e1a484aa8fb3 0x34242ec09106b5) (w 0x9e2068c00b006e 0xf043f3485f806e 0x21860d6878c8fcf 0xd8a431c1ad0511)) (q (w 0x127c40748658c6a 0x21a623388678c06 0x80a435c217040d 0x5bc1fc486d86ae) (w 0x924141486f82d6 0x21ce23387f490e3 0x21d611e82450609 0x192a43bc5fb0bed))) (q (q (w 0x14d243cc11d0e32 0x1430f487b849a 0xa7c356461f83ba 0x47438c81fc8d5b) (w 0x1c66069828883fb 0x1a22259c4b303e9 0x474136887910da 0x21f626e84f090db)) (q (w 0x199a43fc3b10eb5 0x9243874881823a 0xd8401c84b09107 0xf4a1b1c86506c6) (w 0x221619584b18762 0x1b9a443c4671021 0x110c29a4889823a 0x1afc3a7488b888a)))))))) (q (q (q (q (q (q (q (w 0xc94245488d81ca 0x1b5608e86d4911f 0xa0a159c0370565 0x75c0f64891837a) (w 0xd1c1da83589127 0x14842c34895853e 0xcc62ba83308b0f 0xc8c16182d707b1)) (q (w 0x225e134872e8aeb 0x148a240c4810de1 0x122a08dc5530236 0x90c2784899837a) (w 0xc9429a44e189c2 0x227623685529137 0x93444fc1b90505 0x228e16d84849143))) (q (q (w 0x151a452c28f0575 0x99414248a78a9e 0x13bc16984849153 0x229c09248ab888e) (w 0x155a456c46d114f 0x180a457c26f04d2 0x22b428646b58d6a 0x81c08a8410915b)) (q (w 0x22ce14f81fc9163 0x21da2cac0d50b29 0x6ec2c248b584ca 0x22de24f840c8b0b) (w 0xf6245cc4670d3e 0xe3c19448bb81ae 0x22f604985228653 0x22fe0c681950819)))) (q (q (q (w 0xa0c330813d03d9 0x74c33548c183aa 0x230e0b7848a8cd7 0x1222462c0d90f1d) (w 0x1ada463c30305f2 0x23261db835905fe 0x141a465c44d09e1 0x1eea466c4fd09b6)) (q (w 0x91c0f947bb8a26 0x7ca468c0f5119f 0x232a469c24501f6 0x84c36e48cb849a) (w 0x4f609e86a28dbb 0x106a46ac0830019 0x40c09f47478e8e 0x1f563ea85528207))) (q (q (w 0x235e45c86df0c6d 0x82246cc1330839 0x236e25684db0e56 0x237602d80470075) (w 0x237e078824503e5 0x1432470c1690285 0x3c42ff48e388da 0xea2ffc0f503aa)) (q (w 0x89c28548e580b6 0x15a41f848e789ca 0x6dc0d8855287e3 0x224e121889291d3) (w 0x7ca475c0250581 0x2012128c0f104a2 0x8040ff811d0a06 0x171c28985cc8403))))) (q (q (q (q (w 0x201621183fe8a07 0x43a380c0910e01 0xfcc40248ed88be 0x14f402280da900b) (w 0x23c6135855691df 0x19603287e5019d 0x7b23f2c02906b9 0x109c3cb48f38946)) (q (w 0x8f412285568f2f 0x37407285ac91eb 0x374071859891ef 0x1e5e084879691f3) (w 0x23ee0e381cd02c1 0x582422c1091089 0x235213ac27704ea 0x1f3a46ac04b009e))) (q (q (w 0x6cc14448fd83ca 0x12f42c748ff84d6 0xb4c15d458f8f9e 0x2406236850885a7) (w 0x132c3ee86a91065 0x20ce247841a8fbb 0xa0a481c16d03d9 0x19cc45785090906)) (q (w 0x241626e824909e2 0x11ce28484730505 0x241e289833307cd 0x149613a852502c1) (w 0xa0a458c2651161 0x11b424349098e2a 0x163e215858e9217 0x7c40f7816b0201)))) (q (q (q (w 0x243635484188203 0x12ce08287e90965 0x1d9a3f4c84b02a1 0x41c3424767885a) (w 0x243e23b8418820f 0xfaa340c0d90d01 0x241a1f5c513067e 0x12438649118786)) (q (w 0x244e28983da8e1b 0x58248ac0d5050d 0x195c3eb86cb0d0a 0x1f5e0a781530332) (w 0x136248bc04b0c25 0xba420049198a2a 0x24761b887589237 0x1e9248fc0d710fd))) (q (q (w 0x1e962c984f705c6 0x248628484650831 0x242a3ebc1090fad 0x130c3d949238e2a) (w 0x100400f82e88f67 0x249625782e98806 0x1c32493c26f0bf1 0x111c42a470d8396)) (q (w 0x24a6003811290ab 0x24ae1ce83a30599 0x32496c81d0a95 0x10c43eb804f0096) (w 0xe84166492f8106 0x23ec3f449318736 0x163c0f186010622 0x24222c7c12d0f9e)))))) (q (q (q (q (q (w 0x6cc48547e984de 0x242e232841a9213 0x32336c1d50cd9 0x66409c46a78d4e) (w 0x161e2c3844e8273 0x242a499c277041d 0x3643a4490b8536 0x24d6271869e8e93)) (q (w 0x7140b04937876a 0xac421041c58396 0x99e13388f09273 0x582055c0ab02c1) (w 0x83c25e81e3121e 0x16b2478c4cb04ea 0x70436d490f8f12 0x3cc2ff459f8b3e))) (q (q (w 0x1b6e01b82b08bff 0x11ec18a831904f1 0x24ee19686d088f7 0x160a3fcc7f90e99) (w 0x18c42bd425184a2 0x139c27d457b83e6 0xffc47684028c63 0x2436486841c91db)) (q (w 0x1a7249ec45b02c1 0x132c418469d8392 0x8e611c81609063 0x33a485c1151215) (w 0x108c3b6493f84ea 0x131c10d84d48edb 0x250613a855e89ab 0x236a4a1c21b0141)))) (q (q (q (w 0x45c34148db8972 0x117c13a82388d07 0xb5437f423989fa 0x251608b86668dff) (w 0x14d24a3c52711ea 0xb8c2c9494983ae 0x10408f814085c7 0xb8e17184f6823f)) (q (w 0x23b22c9c1311265 0x28a004c0090532 0xea430c40a386f6 0xdee3d283e509b6) (w 0x7b23d2c1b311e9 0x132c2c948ed81e2 0x1fc1c0834e8b27 0xe060e9878880ff))) (q (q (w 0x24e2499c0410281 0x18e03380630352 0x200a033c2170c2d 0x13243a541a98a26) (w 0x1d2e26688648c2f 0x2232401c21d125d 0x2c03248658782 0x1846217861080cb)) (q (w 0x197a031c1a100c5 0x9c439741218242 0x163e215858e8343 0x219232fc0df0e19) (w 0xb2c032470d86da 0x8e612e823880cb 0x1842397c4c30f91 0x1bb2257c76f095e))))) (q (q (q (q (w 0x454356461181a6 0xc9402188368ddb 0x1bfe37f84888f93 0x13ec27f84e91279) (w 0x12e4107483784ba 0x5bc2434865895a 0x9d436b8524911b 0x1b5e19288248a4b)) (q (w 0x1f2615d87c9057d 0x322352c25b0d49 0x22dc301492f80c6 0x24f628787909273) (w 0x6ce0dc81b30609 0x196c344890b0a19 0xb7c14c490b8762 0xfcc0bc876c9297))) (q (q (w 0x83c132850c82f3 0x107420d84bd08ca 0xec4265865b0536 0x163e10b858e929b) (w 0x1c1e32b870702c1 0x1f724a7c4b509f5 0x8f40f747dd834e 0x15ee07a857a92a3)) (q (w 0x16024a9c8af0511 0x234e46981f301fa 0x151c013c027024d 0x8f4122818d0a9e) (w 0x49e0de863d0512 0x108c22981790f89 0xcd619a83e282f3 0xa222a3c2650d25)))) (q (q (q (w 0x153e45782850f4a 0x33a349c26f1201 0x1ca3d2c3c300be 0xc2e02f80cf0616) (w 0x50412388ef11e9 0x45414182891202 0x136c104820b04ca 0x250422f84fd0972)) (q (w 0x582477c1bd0996 0xc94242419b8336 0x255e0dc88ae92ab 0x9942328601041d) (w 0x253425085fb0a0e 0x16a2300c4cb0762 0xb64412494d874a 0x1a1c48083fb07f2))) (q (q (w 0x7ae25184a703d6 0x7aa16cc7dd1091 0x7ae0f981f103ae 0x155a3eec8f511a5) (w 0xa2a424c23f0496 0xb72469c28512ae 0xa3e221828f064a 0xed41a384e306f9)) (q (w 0xb14221895485bb 0xa44312437d9046 0xdf207ec0fd100e 0x3ec230858108da) (w 0x110e0f781f303b2 0x153c469815511e9 0x1f4051835a82ab 0x91c11e834903b2))))))) (q (q (q (q (q (q (w 0x14e418384430a4e 0xc94452407d81fa 0x28e1ab83b50ad2 0x1f0a07ec04911c9) (w 0x7ba221c23b0502 0x594145446183ae 0x226229cc24503e6 0x91431f454f8656)) (q (w 0x189639088ac8b03 0x1f0e1d885fb1215 0x1d5e3ce87570ccd 0x12b425a84db1241) (w 0x534425841a900f 0xf9c4838491091e 0x24a4158414d8856 0xf9c4198907029a))) (q (q (w 0x12e442c414d8856 0x1e0a247c4db0e56 0xb4415f449181ce 0x3d407885428e57) (w 0x6f412589528a87 0x7542a1478391a6 0x154c2a487568a87 0x1224225889c8eaf)) (q (w 0x15b447483250916 0x20ce1a4885c8897 0x1d8242cc3910a69 0xc9428585fb09c6) (w 0x1f3a3b0c44304fa 0x217610b81ef03a6 0x166a35dc6bb06b1 0x23f244ec1bd0382)))) (q (q (q (w 0xc6401d48a5842e 0x1432456c2ab0842 0x1b235dc5fb0d76 0x634182406d80b6) (w 0x205c38088330402 0x1f6c2ff83490122 0x188431f816b03aa 0x806049870a82d7)) (q (w 0x16420b5c1d502d6 0x88c3d94591860a 0x5243b088628bff 0x1f74077807d0146) (w 0x12c21f890903e2 0x3413284fd0046 0x21c10381d30972 0x16a4122823b0f9e))) (q (q (w 0x22940968217048e 0x81c16c85d5060e 0x1f62ec8217025a 0x7aa16cc3dd019d) (w 0x14b40a1812704fa 0x49e0de824501ea 0x240416682cf1049 0x7ae26d84e7091e)) (q (w 0x110c3b081850dad 0x7ae14481eb0472 0x1174031852b0075 0x99443284fd0472) (w 0x22b411d835103d6 0x176409984cb07e6 0x91411e876b0136 0x49c2ea81bd0b52))))) (q (q (q (q (w 0x91c4a6807d0b72 0x23bc20481f70bb2 0x7dc20481270baa 0x253403e85b90476) (w 0xee2ec85d3048e 0x1dac46f80230b05 0x1f9203ec85d0b72 0x83c08a8141004a)) (q (w 0x7bc12881d30952 0x994137807d0b52 0x21742dc81bd0506 0x170426585d90076) (w 0x188c2bd85d48077 0x144c11d8247129a 0xffc1d0802080fb 0xfcc21181790eda))) (q (q (w 0x1f431e83670baa 0xec23f858f0b72 0x17042e984ed06a2 0xdf429f80da8077) (w 0x23d40aa846d0f5a 0x17541db82470146 0x24243ab40a38bb2 0x109c40384fd087e)) (q (w 0x4542dc86250146 0x91411e823b0cce 0x18fc12385d3129a 0x1024136879d0126) (w 0x18fc11e816b0bb2 0x116c1de814c8147 0x13fc31785b9059a 0x144c03e86231222)))) (q (q (q (w 0x91c4a685a90146 0x199c08a863f0476 0x17041a8803b0b86 0xee2e980e50ba6) (w 0x1b344a688010599 0x33a03ec23b048e 0x17418580c706fe 0x3dc14883fa8147)) (q (w 0x23ec24a8160824f 0x114c25a84e9020e 0x116c24c41078862 0x5ae4098706829b) (w 0x5e627f84590599 0x17f42fb81fb0bf5 0x72400a41eb8d5a 0x2124399423982b6))) (q (q (w 0xc8c1c883d884a3 0xdf60d782888617 0x1f2a128c25104d6 0x4f438e426b808a) (w 0xdf6137837c827b 0x6ae0e486ed0355 0x4fa1bfc1c902c1 0x119c09e4027804e)) (q (w 0x164c12e413d8dc2 0x1e0c2ae856887f7 0x12842fb44439052 0x45445c445b8d3e) (w 0xa140dc8266891f 0x15541cc42678516 0x11a41518614892b 0xbde17b83d688d3)))))) (q (q (q (q (q (w 0xf5a11cc05d0471 0x6d414544a1863a 0xfcc21d452b8496 0x10fc0778405080e) (w 0x1b442458143051a 0xf520dfc1bf008a 0x28a21dc3ab0716 0x35c31540a38392)) (q (w 0x99c47f88488393 0x109c3eb42678ad2 0x22f229fc051043a 0x4414945558122) (w 0x9d22bdc2c10576 0x12aa2c7c0cf039e 0x204443b850106a6 0x1c14363450187de))) (q (q (w 0x164c0fc85008b27 0xd5c20541f98dce 0x1814284850d093e 0x219a280c46704da) (w 0x75c4a8459384da 0x181613782828bfb 0x189632b86e90e0d 0x116a34fc043128d)) (q (w 0x14842ad46cd8762 0x9a429a41c38386 0x1b461d883d68ab7 0x22bc1be88490509) (w 0xc74191855d0ad2 0x1b4629580d70da2 0x166606b80d90b31 0x14320f5c3b103d5)))) (q (q (q (w 0x1d2c13286d78752 0xd3436946e9840e 0x1b4e23a86ee869b 0xcd208dc1170235) (w 0x73c0b043358786 0x17c06487ef0462 0x3b4199869d0f4a 0x77c259820a8463)) (q (w 0x19c095881504ea 0x202432085dc80cf 0xa1c2ec44b38ba6 0x91c2e980d70966) (w 0x1b1435185d4850f 0x4543fd84350866 0x12ce2bc85d710d6 0x184c2598265050d))) (q (q (w 0x17042d480e30b3a 0x37410c80670c1e 0x51c3fd40679286 0x12c00681e50416) (w 0x8642638067009e 0x105c01c813480cf 0xe6c3bc41358832 0x226429f85b88433)) (q (w 0xec27b82e3087e 0x11fc43483430bae 0xe6c27382c90596 0xc6c1b685d10796) (w 0x13ec06a8722850f 0x175c01d86270b52 0x12442ea859d03f2 0x9b414385d91226))))) (q (q (q (q (w 0x17441e580e507ce 0x139c1cd821906da 0x13ec371865683f3 0x2ac06542878426) (w 0x139c27b87e30302 0x1672055c4e709f6 0x33c2dc805d008a 0x2ac3718277042e)) (q (w 0xec2eb829f0582 0x3941f3831b050e 0xdb42e881f90b86 0x8641cd83cb09ce) (w 0x60606a85848157 0xb320fcc8b70a11 0xeec10c42878612 0xb8e25686fc8433))) (q (q (w 0xc261d9846b0a19 0xd0e12682411049 0xb12259c25311d9 0x14543c844e78712) (w 0x6fe19781be89ef 0x1142055c3bd0155 0x1bea197c3050b16 0x1dcc1034327864e)) (q (w 0x21da228c21b04ca 0x11462ea84510762 0x39410586b10c1d 0xdc410d84c703be) (w 0x208406086b08a7f 0x77c10582150c1e 0x174441684c70436 0x175c45a867e8183)))) (q (q (q (w 0x14fc2e983b103be 0x4cc30740c18182 0x86c06081df0416 0x91c3de40c1898e) (w 0x3042e083710ba6 0x131c10d820904ca 0x30446885c0842b 0x1b042ea87cf0b72)) (q (w 0x1dac2d4821b042a 0x86c263820b0266 0x175446885b8842b 0x170410d86c10f66) (w 0x1094201453f8182 0x190448f882e8807 0x170410d84c709a6 0x247c2ec44d38182))) (q (q (w 0x20b42e984d30852 0x20ea269c53f06e2 0x10b42dc821503a6 0x174a10ac0c10b82) (w 0x14fe1b8882d0c02 0x4cc263821509ae 0x86c26985a90ed6 0x109429f86c0842b)) (q (w 0x1dac09982150baa 0x85610d84d30b52 0x4c42af81a71061 0x1dbc228413182b6) (w 0x131c41682150bae 0x86c17785d30eba 0x1b7c43b44518bba 0x8542eb821b0d5a))))))))) (q (q (q (q (q (q (q (q (w 0x145426a44d38762 0x134c2e9453f86e2 0x1d7c00644d38a7e 0x16a22afc6bf0142) (w 0xd942af80dd0c82 0x174c22885c10436 0x174406082150a7e 0x1742060c4d3105a)) (q (w 0x123c103436386c6 0xd8a228c50d04ca 0x1b1422883a90762 0x131c2ee82ef0ba6) (w 0x176410a85d70436 0x1352033c0670182 0xbbe27680c10a32 0x7941b1c6b10019))) (q (q (w 0x99400b8209040e 0xbbc423861301ca 0x8542eb821b098e 0x19e03380c10bb2) (w 0x8542eb86cd1059 0xdc42e980c10bb2 0x114c3b6406780ce 0x85619d87aa8183)) (q (w 0x20fa169c2d705a5 0x8dc1dc42ef85b6 0xd8414d8878846f 0x11461b683c10773) (w 0x9b443c872d0d11 0x1174202448f823a 0x134e2378236898f 0x32217ec2fd0a69)))) (q (q (q (w 0x1a61b080690626 0x137a056c0ad0191 0xb841f244d58712 0xbac16f807485c3) (w 0x19d43c640758532 0x13fa16fc4dd04da 0x2232175c83d07f6 0x68c23e43fb8372)) (q (w 0x203a0d1c41d082e 0x4b421e441d88ce 0x19221ec421082e 0x1ada032c3c301ca) (w 0x13c226fc8c708d6 0x95e182885504ae 0x14fe1f788bf0e35 0x1b4a2afc0490c71))) (q (q (w 0x6f44384579854e 0x18060ad847c8b0b 0x5be0b781690515 0xa4a307c2430235) (w 0x10bc26c42d185a2 0xeec3d846138a2a 0x100e1f984028777 0x1d3a313c3c11081)) (q (w 0xac43a646398f42 0x18ac12786b88563 0x1fac1f3464189ba 0x1b840b2871c8ceb) (w 0x1fc11a4445888a 0x8d60ed811a80ff 0x122a242c32b0909 0xe40a241b7836e))))) (q (q (q (q (w 0x15e20a2c4170832 0x115440244178992 0x13141b787b088ab 0x158e2b1857a8af3) (w 0xb322bdc4670d69 0x108c20b467f80be 0x141c17f82ba882f 0x1b2283c3b3063a)) (q (w 0xa4152406d808e 0x1492351c2bb0586 0xc741e9452581be 0x5fc02c46ad8766) (w 0x1ac626687c082ff 0x1adc0ca88e710f5 0xa2235ac4dd0a16 0x9b446246b982ce))) (q (q (w 0x1cc07480588da7 0x69c23e46df80de 0xbde1d882f68dc7 0x5ce11681730335) (w 0x66e1a383490f91 0x8b633884a30965 0x2362376c24f0b51 0x19a2377c4cb055a)) (q (w 0xa5426346698696 0x1ca2263c10d059a 0x84c1ef46fb8996 0x1836041860d03be) (w 0x1bf6042808d0019 0x120c18183770ca1 0xa0c28585090316 0x191426e869105b6)))) (q (q (q (w 0x78c29b44838492 0xb1c16483c88a6f 0x201440680c08ca3 0x128c325470588a6) (w 0x11cc16d858c8e0f 0xddc26e864509e2 0x17e418184dd09e6 0xc9411b44738de2)) (q (w 0x16361dd8826846f 0x934141816909e1 0x113c14882ba8e17 0xaee2b4830705f6) (w 0xb4c33282d50fe5 0xbec47585228e37 0xd1c1a485350576 0x162c35b835f06b2))) (q (q (w 0x155c1828553104a 0x9b412782828577 0xf161e2857886bf 0x8c22bcc0e70f49) (w 0x132c21e42318786 0x1c8e265820a887b 0x6fa221c0d70885 0x66409a41bf8276)) (q (w 0x1f3209ac4970832 0x12aa0ccc39d077a 0x42448d43f187e2 0x199224bc3f30f2e) (w 0x137442a8257072e 0x95e2a88577058a 0x89e114822703fd 0x434084894b0269)))))) (q (q (q (q (q (w 0x20143b683f30992 0x3543c7410d8846 0x87e10f87b2826b 0x8a61e082e107d1) (w 0x1afc05080330c4d 0xce3f3836d01ca 0xb8617d82f90d6d 0x6360c681950821)) (q (w 0xafe16082d1057d 0xe1217cc7af0b81 0x193a17dc0a9073a 0x18e3548063034e) (w 0x99a0d3c4650341 0xf641d783ab0722 0xe1606b832b0eb6 0xa7c1d8876310ed))) (q (q (w 0x22c04186a6872f 0x77c31d439d83be 0xebe1d889268757 0xd62160c72b0581) (w 0x1a3c0ff42b5856a 0x73e0e7837e8aa3 0xdfe42586c90e99 0x1a522bbc16f10f9)) (q (w 0x814315462780aa 0xf4c16a84ee8c77 0x4c0a143d3871e 0x11240db40118022) (w 0x60e0c186ce836f 0xaca224c0870e9d 0xb5c33c42b38626 0x474383850889df)))) (q (q (q (w 0x18cc445467984da 0x193411e87f508d6 0x6f4341826d03aa 0x2242d5454f8a9e) (w 0x153c2e080d70d07 0x108c22b454f8c86 0x9c4115445787e6 0x8d2115c4e503b6)) (q (w 0xef417d423583ba 0x65e384819684e3 0x31e0658317018d 0x21f217dc1d910b5) (w 0x138429a431784aa 0x1a563a085c08d1f 0x94c43e816d03e5 0xe4e1c985a88d4f))) (q (q (w 0x1aa623e815b0fb1 0xd020a2c1450935 0x19c2e14341861a 0x1afe3a281548937) (w 0xf8a364c24d0609 0x16ba2c6c3c10b1a 0xec42fc45978b2e 0xa9c1e383688d9f)) (q (w 0x1ca6124863c8e0f 0xb32102c2050b4d 0xaea1cfc39f074e 0x106a14ec677053a) (w 0x176215dc475054e 0x92436085d50e1e 0x1edc2e843a78446 0x145427585d28837))))) (q (q (q (q (w 0x14641b883a68a2b 0x13b424d841b0a2a 0x18ea1d3c2230ece 0x87c416841b8762) (w 0xe9c2e0856b0ba6 0x44a10fc42d0986 0x53c155819d0326 0x4bc472855f0cbe)) (q (w 0x1440408087001a 0x3642d4859d0112 0x174c416887f01ae 0x1cbc48e85ff0bb2) (w 0x10b4261821f0bba 0x19cc34741138446 0x199c08a8616833b 0xaae36b874e843f))) (q (q (w 0x8d60ff82350405 0xaf21d3c26d0935 0x222c44742a5854a 0x11b4235886f0a6a) (w 0x142c286849f09c6 0x1f6c2e042bd8d32 0x127e44e8288885b 0x16ba28ac0d301da)) (q (w 0x91c2d4455f8f16 0xdec1d2855f0c9a 0x176428a85b903aa 0x144417c84f5127a) (w 0xbe624d83710986 0x17621bdc2491181 0x13de2e9837109ee 0x13dc0f486410ba9)))) (q (q (q (w 0x44c1d382f90bba 0x14562e983710d82 0x170444185850b79 0x13dc1b886c10a2a) (w 0xe9c2e982f90bba 0x19b42e044f78226 0x177424d84f70442 0x44c1d385d305f2)) (q (w 0x13de129860e85f3 0xdea036c0e300d9 0x264065451584da 0x78403f84c10466) (w 0x1464328847702c2 0x8842098775069e 0xf2c08984c3021e 0xbe40c9842507e6))) (q (q (w 0x13ac24d407f8592 0x1fc14c410f85f2 0x115c24687710802 0x1fe4003800b0eea) (w 0xbe40c981130442 0x126c0fb83f3084a 0x8843ba85190986 0x43c2ef84ed0796)) (q (w 0x145424d407f85f2 0x43c2dd807f0b82 0x44c2dd864d0226 0x1fe124849b03aa) (w 0x170426e87430d05 0x1fe08782f900fe 0x1fc1b786390935 0x742018596821f))))))) (q (q (q (q (q (q (w 0x44c04385a5003e 0x170408782f901ae 0x43e28c8754803b 0x13b417c83cb003a) (w 0xdec2e0401d80fe 0x16fc28c826d0eaa 0xf2c089849b003a 0x7603f84ed05f2)) (q (w 0x13b417c83cb021d 0x9243bd410f80fe 0x7424d810f0b82 0x10a434d807e803b) (w 0x204006410f803a 0x21c19e805700da 0xaec1e28233859a 0xdec08a859b0b4a))) (q (q (w 0x1ef4214807f0cce 0x92417c828501b2 0x741d3810f0b82 0x127a00ec49b0226) (w 0x9b423d80d301c6 0x1fe089849b03ee 0x1bc36f817b0d09 0x11ea037c1ad0b46)) (q (w 0xc4003806f0e32 0xfcc21286a10e9a 0x1fc2fa85bf0bda 0x11d418c8311061a) (w 0x7408981f70986 0x1fe163849b04da 0x1752087c2a70e21 0x1fe17c807f0326)))) (q (q (q (w 0x167215dc93d0d51 0x104c15d430d8da6 0xaee21283f30986 0xc463ec841f0c01) (w 0x1b8c0d1815f01a1 0xc44110872f08fa 0xb3422e877105ce 0x130c1e482b10bba)) (q (w 0x7408983cb03ee 0x10941f9807f0936 0x34617c85d50326 0xaaa15dc45d0575) (w 0xaec28c8455052a 0x126c13683cb0226 0x13d417c819308ca 0x175406882cd06de))) (q (q (w 0x34c031407f80fe 0xd0401b806f0512 0xa643b884530346 0xdfc00385dd0b72) (w 0xf2c0fb84c30562 0x126c136801d0226 0xfcc03f82c90596 0xbe42ea8193084a)) (q (w 0x57c00481e680c7 0x130c49e866908fa 0xfcc03f82c90596 0x126c0fb82f90326) (w 0xdbc212869b0226 0x1dc2004c5d500c6 0x146424684010042 0x18c1b784f50012))))) (q (q (q (q (w 0x17541f984250326 0xbe41e5807f0592 0x18e00e85dc8013 0x1be1eb83770929) (w 0x1fe00481bd1099 0x18e031893d0bb1 0x190c068c0d70b51 0x18e24d806305f2)) (q (w 0x126c03180890859 0x18e08985b90012 0x10b2044c54f0b71 0x2242f1872f0442) (w 0xdbc2ee85b90012 0x126c089801d00c6 0xfb41fc408985f2 0x11d427c8145087e))) (q (q (w 0x20dc0b0839f09d2 0x202c04f869d04ba 0x176441784290e5e 0x7dc261831b0656) (w 0x742ee849b05f2 0xe1c25841458012 0xb320afc69d106e 0x57c19b839f0c62)) (q (w 0x20bc397862f013e 0x742ee82f90bb2 0x57c34f807e82bf 0x24c048864d0476) (w 0x1d2447c859d028a 0x7543fe85a90762 0x3d424d82f90f3a 0x2600481130b72)))) (q (q (q (w 0x1cbc2ec81c90c85 0xbe404480090c8e 0x18c2ee85b90936 0x5aa004c113003a) (w 0x7623a84771262 0x7fc11a84a7024d 0x1fe235885480c7 0x2432044c8a70c95)) (q (w 0x102408a88a7030a 0x94c48184f08227 0x51635785c0824f 0x22ac1db827304ad) (w 0x208c35b86f10342 0x15dc457415f89ba 0x14e44a481ee8327 0x626142828b0312))) (q (q (w 0x49a0d0c38907a9 0x85434541278952 0x12220d1c5790196 0x23ca0f3c46d0e2a) (w 0x5bc145869102ca 0x1d4412e4165848a 0x664166862f00ae 0x39c19f85131222)) (q (w 0x1c20b7c0af129a 0xb3402b80bf02e6 0xf8c1de80c50186 0x175a038c0e7066a) (w 0x174405fc03b10d2 0xcec166865d0187 0x39c1e5833500e2 0x2bc4a685d904ca)))))) (q (q (q (q (q (w 0xf2c0f480be80e3 0x197431585d10bb2 0x30a05fc0af04ca 0x176413283cb06da) (w 0x1b2061c62903d2 0x209c1e182cd00ae 0xf9c06182d880af 0x2534073882700ae)) (q (w 0x15e02d816f015e 0xef405480bf0199 0x5bc073805b00ae 0x1b62e086fd00af) (w 0x3161f080ab104d 0x5bc05480bf0195 0x1ea416640a981ce 0x33402e805f04ba))) (q (q (w 0x58417982cc817f 0x134029805d00be 0x2fc05380a5001a 0x15c0b780a90186) (w 0x31407380af129a 0xec22d85d6809b 0x1341d483c10ba2 0x17641e5806d03d2)) (q (w 0x7a4315404d82de 0x174422d85d70076 0x17641e583a90782 0x68a029c0af02de) (w 0x14c31481e900e2 0x136073816f009a 0x14d412b832b036d 0x13bc19282c280a7)))) (q (q (q (w 0xfc403d835c80af 0xae4291818d0336 0x112c45580bd056e 0x11b438a890103ce) (w 0x10c020830709ba 0x14c192889880db 0x14e183806d10aa 0x12ac44c84410add)) (q (w 0x155c2a9852700f6 0x249c1ad82b7036e 0xd1c1da835908b6 0x10c02084dd00a6) (w 0x1b608285c080a7 0x1702038c1f50b81 0x2342e040a9841a 0x23e0f4808e811b))) (q (q (w 0x1702042c0850b81 0x22c2e040838106 0x2f610e85c08117 0x170205fc2110b81) (w 0x77c2e040c38426 0x32e0f085c0818b 0x1702066c25b0b81 0x42c2e040e78212)) (q (w 0x4260f48224820b 0x1702085c2610b81 0x19f42e0416f84be 0x66e2b585c08333) (w 0x17020b8c1710b81 0x1b2c2e041a38cae 0x77e23185c0836f 0x17020f0c6f90b81))))) (q (q (q (q (w 0x7a440a41f58f76 0x84642785c0841b 0x17020cfc19f0b81 0x1e5c2e042138db2) (w 0x87642285c0842b 0x1702110c8d50b81 0x1a942e042259006 0xee0f4803a846b)) (q (w 0x17020f4c6250b81 0x1b742e0416b82d6 0x97e34d85c084b7 0x1702130c4c70b81) (w 0x18342e04295892e 0x43608685c08533 0x1702155c3ab0b81 0x115c2e042b1873a))) (q (q (w 0x7600e85c0856f 0x176c15cc0090bad 0xb2612086c88577 0xb2e08d89330a4d) (w 0x1ce2054c0c30151 0xe3426942d99052 0xb9e32286f10bf2 0x93c17383950c89)) (q (w 0xb9e070881a849f 0x21f20afc7f702bd 0x3c4129813f02d2 0xdb41e0844882d3) (w 0xbe607888e085e7 0x1a44188c2db089d 0x21ca18cc24909e6 0xe1c3084325837a)))) (q (q (q (w 0xcf631485aa866b 0x1ef41be852b0ab5 0x654330434181ae 0x6c424481958322) (w 0x1640828404869f 0x1cc03a82e50306 0x77404b405980d6 0x7f43258203005a)) (q (w 0x154c2c88531023a 0x3d4188407584da 0x60e0ab889309c2 0x1ad20fec38b10b1) (w 0x10fc33242e587a6 0x64e0c982848623 0x68214ec4dd0539 0xe242b441a1875a))) (q (q (w 0x2843af876a86b3 0x5b4243435b8436 0x5b612281b903da 0x238a017c02f0245) (w 0xdb439b41ed84de 0x13141b583ba86bb 0xdee35c828486d7 0x61e38a8187116d)) (q (w 0x182a159c2b3019d 0x21221bfc6610056 0x1e221c5c2890e12 0xe84316439d8952) (w 0x540308160874f 0xb2c2ab4015858e 0xb34032800c80c3 0x13e404184590736)))))))) (q (q (q (q (q (q (q (w 0x12b410881df09f6 0x194498817883bf 0x5e631486970156 0xea40f480e5125d) (w 0x221c28580710bae 0x12e426d838304da 0x7a62e8894f09f6 0x17640f480651261)) (q (w 0x77c34b81790016 0x2e2ea80bd0c52 0x3f607e87ff10bd 0xf8407e85950b39) (w 0x12c48b812f07ba 0x18a434b80e50b52 0x175c28985d9017a 0x9b428985d9110e))) (q (q (w 0x2c2ea85d103ee 0xcec045817e8017 0x71402e806b0ffe 0x42c066859d00a2) (w 0x1e0406980d50346 0x2c08585a90016 0x1ae1bf854a8017 0xb3207ec3cb0075)) (q (w 0x144c488862f0156 0x3f42eb88110d8a 0x91c2d4894d01c2 0x17542e8863f0476) (w 0x222415d400b8016 0x155414887c881c3 0x18c22580fd86ae 0x1a5c125823f0046)))) (q (q (q (w 0xc1c15e83b50c56 0x1c042ec81bd1122 0x8e2011c5b904da 0xcfc3a8849905e2) (w 0x34c0d681bb0b3a 0x8ec08582850506 0x144c2dc81e102d6 0x73c0a680148217)) (q (w 0x4d4199859d01da 0x42c1d2894d1262 0x8d40118513003a 0x175444485d704da) (w 0x9e200ac00b0b72 0x9e2011c0ed0472 0xb741478535030a 0x2c405a824b047e))) (q (q (w 0x17640de88910512 0x209c1e1805f0046 0x4d417a859d01da 0xe841cd894d1262) (w 0x9b40fb8387074a 0x24c07e40238b72 0x92c11f80630896 0xaf431583b50e02)) (q (w 0x9b40de8891060e 0x18e00585b90baa 0xfac19f809f0d39 0x16a409a859d01da) (w 0x1764289816b0c52 0x9b400a802300c6 0xec00585b90baa 0x16e41e588890bae))))) (q (q (q (q (w 0x2e2e8800b0baa 0xcfc24c801d0bad 0x17641b388b30a26 0x13b40d681bd04fe) (w 0x1a5c04d88e4802b 0x8ec0e9829b00e2 0x9b414181ff0aa2 0x50c0a080ef022a)) (q (w 0x6fc2ec401d802a 0x8e06a85a903ea 0x1e74011801d0b39 0x76267800b07ea) (w 0xc1c16e889b0585 0x92c11f85270026 0x176442480b70162 0x45c0fd80c10506))) (q (q (w 0x215c0a080ef0bae 0x24c048800b0286 0x230400a4063803a 0x16a4031828104fe) (w 0x5600583f5009a 0x3c4079823d0235 0x8c0a181410c7e 0x24400a859d0376)) (q (w 0x56267800b003a 0x119421186d50bad 0x144c19f8499093a 0x6ec2ec83670b3a) (w 0xfd427681ad037a 0x45c081401d8016 0x14ec06d88490496 0x149c291803b0a8a)))) (q (q (q (w 0x175c02280430082 0xa2414188b3002a 0xf2c00e826d0e02 0xa5200ac00b07ea) (w 0xf2c213803b0116 0x1b0c0838930803b 0x1762011c5130f8a 0xa0c11d80230af6)) (q (w 0x16e400e85d7053e 0x18e136800b002a 0x209c039805b0d2d 0x17640e0859d0442) (w 0x6b4055863f044a 0x16e406980630502 0x54a048c00b002a 0x39c10a8019017a))) (q (q (w 0x175c213803b052a 0x24428985d910d2 0xf2c03181ad04fe 0x6600580150b72) (w 0x8ec01188690bb1 0x742eb826d050a 0x2c00a85b90032 0x661328558802b)) (q (w 0x22ac44b826f1049 0x19c42338847034a 0x209414e401d89ba 0x15b419885628047) (w 0x11bc1db830080c7 0x119c49c409185c2 0x27e10e85b88127 0x1772058c26d0905)))))) (q (q (q (q (q (w 0x2c2e240b58726 0x3f633d8498816f 0x64c16487150e69 0xca40d08569058a) (w 0x16e2081c4dd01b2 0x39c2dc410782a6 0x176436287f481cf 0x46e36682ba8217)) (q (w 0x16e2097c0670bb5 0x241b2404b8096 0x53c2dc414d86de 0xb441aa87c8829f) (w 0xd3c2b0868d063e 0x3d42a1851d09ee 0xd240ea820101e6 0x18fc3108243068e))) (q (q (w 0x154c2b7877682a7 0xc120b5c0f503aa 0xa141458269036a 0x16420bcc37d10ea) (w 0x6163c9817f8606 0xcba0c9c4a30d0e 0x9c0a141a185aa 0x16a406a859c804f)) (q (w 0xea42c74143808e 0xfb436285f700b2 0x103c20885d5094a 0x17442eb829f0dca) (w 0x167402d88e5022a 0xabc0a185a901aa 0x1c03283df0066 0x1a5c06180d3018a)))) (q (q (q (w 0x5ec32a40078c52 0x72400385d28067 0x9f42408664800f 0xc6c1f38675070e) (w 0x144c1d3405981a6 0x50e37a84fc80cb 0xac202dc05b0ed5 0x2421e417b8186)) (q (w 0x61e0c58186834b 0x1fa203fc46d00fd 0x13342c641bf89ba 0x24615180908383) (w 0x16e20e2c0f30a85 0x77e26c81c98446 0x16e20f0c4350b71 0x7342dc41cb8396))) (q (q (w 0x1b603685b8839b 0x16e20f4c4330b71 0x109c2dc41f58862 0x80621585b883f7) (w 0x16e20e8c1d10b71 0x1442dc41c7838e 0x13e02785b880a3 0x16e2024c0490b71)) (q (w 0x2fc2dc4211842e 0x51e0a385b8817f 0x16e2094c1290b71 0x4ac2dc412d825a) (w 0x2f605e85b88257 0x16e20a5c14b0b71 0x5442dc41498292 0x4de09d813682a3))))) (q (q (q (q (w 0x10da088c13b0221 0x4ec08442158276 0x94c17c887c8213 0xdbc0e484d68277) (w 0xdc448c4217898a 0x70a10ec1c903c2 0x6440c941c38e2a 0x232c0ff820303b6)) (q (w 0x64e26e826d0f26 0x8861a880150ba5 0x84402786b10019 0x1334108820a8447) (w 0xf340f38534844b 0x8d626e838f0766 0x8e60e681c702c1 0x64602081910fa9))) (q (q (w 0x12c0a387c10019 0x81a0a3c211009e 0xe3442a424b8256 0x99425e86ba84a7) (w 0x132c09682070416 0x9fe122889e84f3 0x892147c0510141 0x208409b4291825a)) (q (w 0x85e0f48216826f 0x1ba41d481150e79 0xd8214ac46711ae 0x78c11c429d8566) (w 0x78e108822502a2 0xa8e31b872d0af5 0x88a157c76b121d 0x12c3b54223825a)))) (q (q (q (w 0x4e40a742b18142 0x14dc0a84139820e 0x5020a8c2070416 0x1bfc37042b38086) (w 0x119c458857a857b 0x9b416f84728587 0x4e0098620858f 0x32165c24308c1)) (q (w 0xb6c2c342d18106 0x126024875285ab 0xbf20a8c151029d 0x142430a86b7117e) (w 0xb7626e83ef0d56 0x3ee22680fb07f1 0xc40b0806d020d 0x6a401040318252))) (q (q (w 0x12d411c83ff0f32 0x114c31183db045e 0xa64086402183ea 0x39c203422f88a6) (w 0xc40a5423983ea 0x7bc2a382848063 0x12c027800c8297 0x8440a380a085c3)) (q (w 0xbc60f282e0828f 0x2fc0b7806d0331 0x2fe0d982c480db 0x2820b3c1671185) (w 0x3c31041b38422 0x41a009c0130dee 0x35c21d42f9838e 0x53c01c813885fb))))))) (q (q (q (q (q (q (w 0x84411181508073 0x7ec1f986ef025a 0xc0617080a08447 0xc0e009832b1259) (w 0xba2148c0c50521 0xfcc0fd831f81ce 0x8041f9831e8653 0x32e0658070863f)) (q (w 0x32024c0490ed5 0x42c1432f8df6 0x93400386488663 0x7542594333845a) (w 0xd2612187128677 0xf62090c1211091 0x1cc4270406f80de 0x4b4103434f82ae))) (q (q (w 0xd9607487b886ab 0x1d6a1c1c65d0bb9 0x6e41348645046a 0x92414582850bb2) (w 0x21621c1c3750706 0x16a40c381b9112e 0xecc08585d70d8a 0xe6e19583d90eb6)) (q (w 0x1afa1bac3750bb2 0xea41b4829b05a6 0xd2c195875b07b2 0xe0c2ec83750992) (w 0x4ac31a836886eb 0x1afa154c4cd0552 0xf64362848505b6 0x10821c1c32b0eb6)))) (q (q (q (w 0x18d425e8369062a 0x1324108812d044a 0x4943304315854e 0x159c23685050a9a) (w 0xb6c3518029090a 0xcac16b82d30aea 0x79c220819c824b 0x49424a84dd07e2)) (q (w 0x170c0ea8369068a 0x1d6c1ec83a906ee 0x102426482a7062a 0x2bc17a83510706) (w 0x16a20cec5d90656 0xc542e1812504ce 0x1d6c1bb82f506a2 0xe6c204832b07b2))) (q (q (w 0xcac3ad83d906ee 0xdd4166819d0bb2 0xb3c35f875a824b 0xb82092c5d9024a) (w 0x80409681e30d62 0x22bc38b8288833b 0x78e29c85690e72 0x59439381030385)) (q (w 0x1daa081c4dd0cde 0x25a0b2c2110552 0x14cc38f81010006 0x14840ac88a70a82) (w 0xdec1428709047a 0x1e6c333826d0512 0xa40b285c303aa 0xb4c2ba82db059a))))) (q (q (q (q (w 0xd4424a82cf05ae 0xeb41d983a9015e 0x1ca001c5dd0cba 0x744014c3650cfe) (w 0x1a0418d859d00a2 0x177432e800307b2 0x3741d9847f0206 0x3a402d80728007)) (q (w 0xcb42ce81d100a2 0x49400183d70636 0xa606f80288007 0x15741d982470311) (w 0x78a02dc5a90616 0xf5c18e85a90aba 0xc2d4830b00b6 0xa419b82cc8007))) (q (q (w 0x13fa014c1d10f72 0x16e11d82810cb2 0x92c10481e50ed1 0x1432039c211099a) (w 0x122074c273032a 0x167413a80550396 0x12603980d301b2 0x176431b827f114d)) (q (w 0x1774028865d0052 0x9b420a859d0056 0x34c06c879b0cce 0xf3c074869903aa) (w 0x180c03c830280ab 0x9b4272823d0456 0x7543cd86670056 0x1504193810080f3)))) (q (q (q (w 0x229c290853508ce 0x4c13f881d00f2 0x197401485d90656 0x18cc33680510bba) (w 0x199c136859d0056 0x75406980d90f36 0x1242e180550d5a 0xe00180d10006)) (q (w 0x197416683c70a49 0x13e2014c45d08be 0x24fa024c4b704c6 0xcdc02f8627078e) (w 0x5e4162405581be 0x1e61d6832307a2 0x15602a865d0465 0x2412053c0a7018d))) (q (q (w 0x11ac17585dd06b2 0x1ed42eb843f05b6 0x146c19583251132 0xe1c1e584cf0bb2) (w 0x24ec02a859c818f 0xd9c2ee8143051a 0x8ec12480ef0baa 0xc0f781f11076)) (q (w 0x15d403740d188fe 0x364022832d0e4a 0x2bc27680550b3a 0x92431e831880df) (w 0xc142c5806f0bba 0xc46f847f04de 0x92403785dc81bf 0x37c34383cf050a)))))) (q (q (q (q (q (w 0xe1c06884a303ae 0x161a037c003018e 0x1fd2063c4b30c9a 0x141a068c46d0362) (w 0x3cc39885650526 0x60c449864d0b12 0x55c0eb84e10486 0x37e1c4838f09ba)) (q (w 0x282037c06f0b85 0x53417080a181ba 0x14405041018392 0x62c2c840518392) (w 0xe642b981548143 0x78441684d08207 0x176c26283510a1e 0x40c1d68934824b))) (q (q (w 0x142081c32b1146 0xd4406c859d105a 0x2bc276810280a3 0x2436285d90576) (w 0x1462ed8051024a 0x91c097877d0b85 0x402028c0510b52 0x1441a880b5105a)) (q (w 0x9d433140518bb6 0x36644085c2815f 0x14602882bb025e 0x126a080c36f06b5) (w 0x37408041039102 0x2408185d68203 0x4963cf85c28207 0x17620a1c26d0545)))) (q (q (q (w 0x19c0924155843a 0x1fc42ee81550576 0x5562e981030392 0x22042e3821b0529) (w 0x146028815482af 0xd2c1dd84ad04e1 0x3b6076828e82ab 0x65a028c0510bb5)) (q (w 0x566139818f103a 0x6720b2c2110e19 0xdb41df41798422 0xda402485248307) (w 0xbac1cf82a7078e 0x502014c4c90052 0xf62024c119030e 0xb840e4836f0fa6))) (q (q (w 0x176c028832b029a 0xa542e3414d8bb2 0x5342f385e90286 0x176c0e4836f0012) (w 0x61e41585dc829b 0xdbc26281c90eb2 0x5362ed8051029a 0x16c20c4c8810571)) (q (w 0xc9400485cb0202 0x40619581891176 0xdbc08081570bcd 0x8a414341018012) (w 0x55e07287e707d2 0x61c1b5836f0a22 0x1442ed814d0202 0x2444085ee80a3))))) (q (q (q (q (w 0x40403385cc8203 0x1460a685db00a2 0x13140e481e109ad 0x21442eb410186de) (w 0x240a6c5c304da 0x176c02880670202 0x40613b878480a3 0x137432282ef09e1)) (q (w 0x193c18986da830f 0x62e10882788313 0x4b410582f102a1 0x54610884cb0402) (w 0x622099c13311c9 0x28a00cc29b0032 0x46c2e840a384ee 0x46e2e985d900a2))) (q (q (w 0x6f423389370579 0xdc40f481de8313 0x63e28885c30016 0x17740c780d90575) (w 0xae206cc0510bb6 0x46c2ed80d9024a 0x126a06cc5d9025e 0x1442e882bb03d6)) (q (w 0x40c10e40518bb6 0x1442e980d90bb6 0x7540ca815880a3 0x16a4026859c81b3) (w 0x102c017840c809b 0x14d40c686f08207 0x225438d86a70d56 0x46e165829f0122)))) (q (q (q (w 0x3a446384e3046d 0x366384869301b2 0x364453823d0c7d 0x192c136827f06fe) (w 0x54c0b540d983aa 0x251419d86210596 0x174c00185d081d3 0x144c3828020824b)) (q (w 0x1d1425085688043 0x4be06b830b0aba 0x91c09788af0509 0xfbc07d415381ae) (w 0x1374093865a81f7 0x56613482d4824f 0x8a06fc0df0691 0x19140df826905b6))) (q (q (w 0x155a011c47310fa 0x14d206fc3af01be 0x18c1a780450092 0x224c16e40498e36) (w 0x15a406f804901ea 0xa7c44a80910e36 0x49c02280628093 0x1c6c02480fb0276)) (q (w 0x11614f88950122 0x122a024c06b0cc1 0x2332035c88b0642 0x143411d827b0c0e) (w 0x4541d487468123 0x37e1368667043e 0x11c408c826f03f1 0x1fc11a866481f7)))))))))) (q (q (q (q (q (w 0x46637885f90c66 0x178a093c38f09cd 0x4ee265822302a2 0xb3428683390fa1) (w 0xeec075892b08ca 0x1e2408a85b70832 0x173c13681d50cce 0x13241f984170042)) (q (w 0x69c20c402186da 0x199c1bf81150226 0x1734089c26d0b02 0x8626483f30042) (w 0x170a0abc21902ad 0x170a0b5c1790162 0x8ec430417982f2 0x16da032c0650352))) (q (q (w 0xb343c580650ed6 0x37c15382ad0776 0x13241b6816b02f2 0x5942e640658402) (w 0xbcc2d940df8162 0x1940b285cd0f16 0x19609285d70ba2 0x5e610883810415)) (q (w 0x5220c6c2110561 0x13f4170817d02ee 0x82c13184b903ca 0x4b426582111282) (w 0x4b40bc85ab074a 0x177c44185e50996 0x220c2f280b70ba6 0x1942f085df0ba6)))) (q (q (q (w 0x5960b285c2816f 0x19406c80b70bae 0x69415682ae82ef 0x81c0e984bd0dc6) (w 0x8440968315044a 0x3642e3417988fe 0x179c05b806502f2 0x5ac06f406582ee)) (q (w 0x1940fd813b0042 0xd52010c5d70ba2 0x120c2e282650422 0x243205bc5e10162) (w 0x844265812d0262 0x171206fc3f303f6 0x11fc2f080df01b2 0x59206cc0650042))) (q (q (w 0xfcc26481fb0226 0x364010847f00ca 0x170a010c5d30bae 0x1772032c5d902a2) (w 0x2c605880d98076 0x362032c0650042 0x1942ea80211106 0x170c0a880de80cb)) (q (w 0x175c01080650162 0x9b43e1812480cb 0x102403283cb0402 0x4c0f680488163) (w 0x1942ec83b10e02 0xf2c058812504da 0x170a009c40900ca 0x1941d880130316))))) (q (q (q (w 0x12620480b70812 0x51c34080e30b39 0x12f43f1890d070e 0x82c0ad851b0972) (w 0x132c4a08151040e 0x17742e18211025a 0x4c26783730092 0x14420480650796)) (q (w 0x4e20480650006 0x882024c66d0b85 0x17742eb85c303d6 0x2c6009804900a2) (w 0x84400987650bad 0x46c03240b78162 0x8441cb4065816e 0x4c2eb80b1016f))) (q (q (w 0xb9c48882cc81b3 0x48a06fc513074a 0x11c4015861b01f2 0x764407840f0d8e) (w 0x233c3c484a70952 0x81a015c5fd053e 0x37c09583a9116a 0x2ac01585a90ed6)) (q (w 0x39416185d90a26 0x2c410881f7053e 0x3642e980130bae 0xae2e880650bba) (w 0x38006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6509994024),(2,216055242866692),(3,12281348129),(4,2040039),(5,1139536065151549495),(8,37936372719621),(9,15502581800),(10,9335065928869056536631),(12,8265105224754281562199),(13,8154397717272777048200),(14,68727060881495),(16,459419944321720360),(17,4612190477666585378860),(19,88859811120687052333850660),(20,633901773195632530621914652817),(21,14361731112),(23,21460573363691889757585447),(24,574460400068223070638363279400),(25,35726734803226544063102980052369940615),(28,574473698805677192465142054952),(29,1139537705760907317),(34,4612190478216341135401),(36,12214837301),(37,9195020328),(38,139103320637456),(39,9195003944),(40,983093),(41,4612194973017929228297),(42,9335137987017011601553),(43,563017031214538760),(44,77379554490037280816373793),(45,77380587498691610012000289),(48,143617669058218433890434039812),(49,277328795487595776311523065872),(51,2039991),(52,67103352950413652873314438),(53,8275502923267716047899143350648878),(54,1139511322648936488),(55,64985555626914350407008309),(56,846777896962129972),(57,968378385771503656),(58,2271904724292491516932163740467241),(60,3579096236799709061161),(62,633901772974222062689710481461),(63,4612194986215491715130),(65,1204276),(66,10537295924),(68,252557299467969041583594340358),(69,1089588),(70,10537181236),(71,85771705942069),(72,9335043355344844341309),(73,62129319690278),(74,1842001935952134150),(79,1031427681042202664),(80,33854018585804027250221100),(81,596754806677482430232664350856),(83,932349589020999837),(84,135252682399796),(86,67103426606785558652010638),(87,1107986675685245100),(90,138548934877277),(91,824215363167903784),(94,12415565864),(95,4169369527510876241969),(96,1139543212379906212),(97,12416639028),(98,12282388532),(99,20771459333908819869865572055300554793),(101,846779546632224820),(102,139100906020916),(104,62128916914217),(112,540487486460583977),(115,125905154768936),(116,37783101286532814507253801),(118,1013428675763380264),(125,6912598057),(126,77380144848943668265959486),(128,1013423727894192288),(129,272377942098461814094416937000),(130,125905692565556),(131,8560118009300698333224),(132,1116994424627699753),(133,131956831166512),(134,596759038729724023150615117876),(135,127008090284239),(136,1026915284114505769),(140,4612194978515755941932),(143,56628070391815),(144,14905433115857732902941),(147,1837537373954220110),(148,96218475716648),(149,100616522227752),(150,127005875298344),(151,27179884573),(153,8523287575395078045831),(154,34087612162065),(155,69521425955105633276846121),(156,574473698252265853157117050920),(158,508966138433806377),(161,972895724596158519),(162,846777896961876020),(164,6789194543930004275240),(165,9076626847205876473888),(166,126456051441705),(167,8560118003803140194344),(169,53329871077405),(170,1013430327178879133),(171,1153060607929024727),(172,33853944789828779830001708),(175,563012083210969143),(179,62127776178221),(180,562979093499682854),(182,508967234589573165),(183,139100905906228),(184,9445872477611964604468),(185,12819341489),(186,9335178524913900683425),(189,135253286379572),(191,33854018585813373099032620),(192,29139809837073),(193,123709488226439),(194,302091223272145661583155380268),(195,4612118413474873704476),(196,307043285697658108430063599657),(198,972878135564673064),(200,274853518469820125193754173449),(201,4612190477667524861974),(204,846777897297674292),(205,1121531562716569652),(207,135252212572212),(208,37480722248666069948809260),(209,139100905914420),(213,596759036774116903571264618583),(217,972878135564501032),(219,1022420481855488052),(223,8389099567),(224,68010194893611052574179473),(225,36876369830154420143587344),(226,215419098289421144135301373970),(227,132503030849576),(229,97318390079528),(230,132503030833192),(231,132503634845841),(232,132503030603816),(244,136904835899432),(245,56631359103031),(250,132506789388328),(253,128108608659496),(254,29319882571365127322697757),(256,132506789404712),(258,6715317473098133651510),(259,104465954168998),(262,10470088757),(264,12416639016),(265,9335183005970855198772),(266,1080992019110461481),(267,136904567349288),(268,9445872500154771898583),(270,136905372737576),(272,1139477232621379639),(274,968374537145335848),(275,33539064520726),(277,32989308706842),(278,563012079385419817),(279,76473450493252543580921908),(280,1085491219147137160),(284,8892393618947298459688),(293,855785096552177704),(295,4612149941971337068573),(296,1819484488779169821),(297,309519165997558267717840388125),(299,309519165517929411003717992494),(300,37478951172067865758367772),(301,127006345191476),(302,139100905914525),(303,136904768675892),(304,76473007717344430653481012),(309,2751758353),(314,12819292332),(316,8523224524996871905320),(328,1040449723703918632),(331,113260906021007),(332,15503646772),(334,8486502191785355755680),(337,972895724596158526),(338,807167736395668423811933470726),(341,968375087236694068),(345,26391030841349),(346,423386199232225349),(347,1085494519158644788),(349,983142),(351,1459221259547115524),(352,5167955976),(355,68726322331703),(356,224858516987950),(360,8993669172),(364,29319919518907465386524704),(366,37782732347149391365619756),(367,68727060529207),(368,9799016488),(369,138003206561990),(370,37783433305411993782042685),(372,127558718603428),(373,77380587570814084632207517),(374,8744770122914773704864),(379,53332153065504),(380,72846340749790158718566440),(381,549493036447866899),(382,53332421566493),(384,972878685320396840),(386,224854020571180),(387,7584014415),(388,62128917176382),(389,53331481591837),(390,79171347210281),(391,9076834030941080019078),(392,15905824860),(395,68726724927517),(399,1085494519157653544),(402,62129319977001),(404,127008961364008),(407,8523251546600273756292),(408,2213848004917117394949),(409,824227458869207081),(410,9445746394409080692769),(414,117653515960348),(416,29319771890910581609537565),(417,4612113908225844682798),(422,74357424422002278481944713),(430,1013431976379170999),(431,68723168116765),(432,122060287959238),(433,7969822193993922003076),(446,3154452512),(450,508960090045734941),(453,14905248468273010573341),(457,85770296369245),(462,5570469917),(463,139103053660317),(471,68725987008559),(476,8191327264450965594153),(477,1108009218089877719),(489,563017030140936269),(504,302088200883787143912926838834),(509,62129789444141),(510,55531578957860),(522,8389378103),(525,68725987008564),(526,62129319985239),(540,1117020816129425449),(545,4169401061504494936093),(546,62129320009773),(552,1013428120571011113),(564,508963389520404559),(569,563011532918079548),(583,972895723924676649),(584,9335137992517187502225),(585,9445818460806795092077),(589,2039862),(599,1139547611097505976),(618,68726725288027),(623,68727060684848),(629,68725987008567),(631,68727664648261),(640,62129319895095),(641,9482765964655509372982),(655,122602056810528),(656,213858904293420),(659,222652312633348),(660,3318039),(661,24741763350557),(662,454892702644117542),(670,3318049),(671,56631627210784),(676,3252519),(681,217707194990636),(682,1787976884513071108),(683,222105241501740),(686,53332421115933),(690,3318085),(694,217709342736460),(695,218259904036963),(696,224307217989731),(702,68010194893611054185111712),(703,138548934582325),(704,3691421741),(705,2213848004917117394950),(706,563012079989465129),(712,33854018585804027250196524),(713,508967237945319479),(716,85771571437601),(719,1008885488952336480),(761,1135033560404377661),(763,56631157776466),(764,8389378110),(765,6308913214),(766,483381),(770,4026925103),(772,51682885394454),(777,9187564042126735638712),(780,8188051511),(782,104464141992078),(783,3173087706696638316548),(784,3691421732),(787,72845455256526777952116878),(788,1286196),(789,426012),(793,6510305342),(798,55529364168745),(802,8389361724),(803,16711622708),(804,62126433837088),(805,3691397158),(809,463924093772029993),(813,53332153090118),(818,8389492828),(819,3691421734),(821,12013838389),(822,8389058613),(828,60480052191273),(832,6510313489),(836,51681207705638),(842,77380587633869974691758132),(843,1097780),(844,6308716599),(853,4095641104608263618604),(854,6510313551),(857,62129320009766),(862,563012082606833700),(866,16108011631),(870,62129319977047),(871,68725987008574),(872,436896995362471965),(880,62129655570480),(883,56631627538470),(885,6494006103054195196039),(886,10470006845),(888,8389509182),(889,1135007172124975158),(897,62129320009798),(898,1139543212379906269),(899,1108012516356276431),(901,68727664525357),(902,127008694263992),(903,68727060865084),(909,8389238854),(910,59380540940324),(912,770107),(913,1040432681274720422),(915,8389091360),(916,68726255165481),(925,1139540462862303419),(927,9445872508951535780027),(932,6510329873),(935,1040453574210543748),(943,7969961814929762754695),(949,1286278),(950,1085497268072390820),(958,53330340929565),(959,53330005368861),(963,1024061),(965,3691421725),(966,4026982448),(969,8188182583),(970,67077793439799),(972,9335137996365948010660),(975,68727060881463),(977,138003609223383),(979,32988570296337),(990,53330475188253),(991,91812442480648),(993,8560329635047307460663),(994,9335137994716412084412),(995,968378385771675814),(1005,55529028624425),(1007,563017031214538822),(1008,981889732597473426),(1011,15101255878),(1014,68723637747741),(1018,62129789739056),(1019,68726859505751),(1032,60480052568151),(1036,9335178530961348853917),(1039,10256777048639016419346),(1042,3505273228957730586668),(1043,123709689569425),(1049,51682885427219),(1050,60479649800254),(1052,999917878961954963),(1057,67077793480783),(1059,68727060881470),(1060,222105442828317),(1062,454892702644117512),(1065,563012082741321776),(1066,37783101318059662709833774),(1078,56630687752233),(1083,56631157776446),(1084,56629546901545),(1086,8389492796),(1088,56628540252201),(1090,62128917282903),(1091,62129320009815),(1093,34156176249234388490338350),(1096,62126568210473),(1098,6912958551),(1099,901179),(1100,62129655382057),(1104,68727060545581),(1108,12818284576),(1120,279256165937225769),(1122,53330475032593),(1124,68725315878991),(1125,68727664844845),(1131,828762944334258270),(1133,138001058816094),(1134,108862792409223),(1135,3557138473),(1138,891803995416363143),(1144,8892375605647429173414),(1146,222105442885678),(1147,10805313564),(1154,222109738344501),(1161,9335178533710396661980),(1162,508940846780096529),(1169,67077793480751),(1170,135805257162916),(1176,139103322218702),(1179,62129319927895),(1186,30240126918697),(1190,139103322218524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695783,get4 s2695783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1764289821900f9 0xdb4075814303de 0x17740ea85a90ba6 0xd4400180210f16) (w 0x140c0ab40658056 0xf0414e82650546 0x173c2e3836d01ca 0xc010801300ca)) (q (w 0x196024802b06a2 0x1334009834d05c1 0x52203ec02b00ca 0x1dac09582250cd6) (w 0x2ae01580650422 0x7340e5859f0bd1 0xdb413a809d0156 0x19406e8073031a))) (q (q (w 0xac1a880030042 0x6cc069814a8043 0xac03284cd0422 0x1d7c18782e080e7) (w 0x4c2d6824700e6 0xac03284cd0422 0x1ca009c0210006 0x1f40d988f7048e)) (q (w 0x4e00180650026 0xc009836d0ba5 0x22042d840038056 0x170a009c0030b4e) (w 0x1dfc2e14021861a 0x534001402b8b52 0x35c295815280cb 0x3415688dc80e7)))) (q (q (q (w 0x23d4294881f00ee 0x9b404381151182 0xac0ea8667128a 0x174c03285c30042) (w 0xa010c3510006 0x6bc302402b80e6 0x1e41ea40658006 0x1ce00186ad07b2)) (q (w 0x3442ea830500d5 0x146c2ec810b0052 0x9f42ee863300aa 0x1ab426782490502) (w 0x1bc03986810b3a 0x840fb802b0b52 0x14400188df0bfa 0xa8401485d680d7))) (q (q (w 0x175402a82bf0a36 0x3cc02085dd0aca 0x160c322855701ea 0x237c035806503e6) (w 0x1a042ce84cf0bfa 0x7dc01585a900de 0x174c02880030042 0xb3419c85168043)) (q (w 0x133c2be83e507c6 0xf043f3836d00a2 0xbb405d88190053 0x1e8c16680c90746) (w 0x1f9c1e08155006e 0x204043800d0306 0xae010836d01d6 0x170a01bc1810005))))) (q (q (q (q (w 0x42438680130f16 0xc010802b099e 0x19142ee401380a2 0x13341dd8029070e) (w 0xac1b6857f0026 0xa5a014c02101ca 0x1f8406787c70626 0x24c2020c83900d2)) (q (w 0x704413801b00be 0x83404780170082 0x20e41ae83bb097e 0xdb40148013099a) (w 0xf0407287e70056 0x25409340138042 0x182432d88c9005a 0x1fc06384a903b2))) (q (q (w 0x21f41e982690712 0x1b3c3fb83b10c8a 0x92400183af09ba 0x6e31e8002802f) (w 0x18842eb80ef0181 0x862ee80031102 0x178c01087db0ba9 0x8600985c30006)) (q (w 0x17ec2c882ff0cb5 0x220413686990a1a 0x251401083b10b02 0x19b42e985c30006) (w 0x4c2e840218b86 0x22042eb803b0053 0xf2c2e180030bba 0x1882010c0490042)))) (q (q (q (w 0xec434c8833038a 0xc2e98029128a 0x8842ee402b8b86 0x3a2016c0510796) (w 0xa4016815f08ce 0xc2e180210056 0xae21f82ea8043 0x189c13a80a702c1)) (q (w 0x174a016c05f066e 0x5e01081f7002e 0x6fc26f826904a5 0x161412a83170c8a) (w 0xf52020c003037a 0x19429582f703fa 0xec4390824701ae 0x12601480030ba6))) (q (q (w 0x1bac13280b90c39 0x142c0e788e5006a 0x13a446d876b0136 0x37401084fd09b6) (w 0x294006405588a6 0x174051861d008e 0x4c131825d04ea 0x6aa02ec0dd0042)) (q (w 0xe7c2eb802d08f2 0x21c02e80550e0a 0x176400c87490b3a 0x16a406e80210762) (w 0x177400985d30092 0x2254355402d8052 0x11c09940559022 0xff402a85d70ed6)))))) (q (q (q (q (q (w 0xc07a80210052 0x20d443b8190808f 0xa0413e884d0a5a 0x1674122804707aa) (w 0x17543a4801b0032 0x1242d480dd005a 0x4c2e983b10e42 0xa4001802103ee)) (q (w 0x3c411d85828027 0x6ec13587c5023e 0xec2eb804d129a 0x6601480030796) (w 0x6e014839d0bed 0x24c4118803d0581 0xea41db849100c6 0x6401b859d0036))) (q (q (w 0x175c07d829f112a 0x177400183f50076 0x4c1e580290bb2 0x1c7419f84928033) (w 0x175c21c859d1022 0x175407a803b04d6 0x4c1e585130032 0x177400184cf0bb2)) (q (w 0x2262009c0510052 0x221419583870056 0x133c28d81bd0216 0xc2e980490b52) (w 0xa42ee801308fe 0x5b200cc02100a2 0x1b1420e8189094e 0xfd401d83070bae)))) (q (q (q (w 0x11fc01485dd0006 0x6e00c83cb0026 0x175401d88870bad 0x4c00c83cb0036) (w 0xa2009c0290bba 0x23c200bc013002e 0x108c0b18169022a 0x92402285d70046)) (q (w 0x176401080030026 0x1ca400140198052 0xfc3df401b8026 0xbec0e98527041e) (w 0x154c1a3856f0956 0x9a40c380db0996 0xcc429e85d704ca 0x8b42c2864909be))) (q (q (w 0x6f40208905003a 0xf2c00d85d50032 0x137412481bf002e 0xa400180210026) (w 0x4e1d483b88007 0x19e200bc8490681 0xacc002401988ce 0x25c03a852f036a)) (q (w 0x80c15081db00f6 0x47443c84710c96 0x16136867908de 0x1cfa00dc4c90e0d) (w 0x57a010c003019a 0xd4c1f8402388ce 0x137412b81db03fe 0x89c0294029876a))))) (q (q (q (q (w 0x1f7c02b887d06ae 0x13742fc8029088e 0x57c23683070046 0x1c9c0c284148053) (w 0x2262015c4dd06fa 0xc12f402d90aa 0xee00180bc806f 0x7c0e3803105a1)) (q (w 0x8e40db81a3019a 0x7d407384530f32 0x147c1b4401f8006 0x7442cc82e90976) (w 0xe4c02581070072 0x7d40738925063e 0x4e2018c0030c52 0xc401cc00d009e))) (q (q (w 0x7d40738083063e 0xec00f85dd0006 0x32c0b0401f8ba2 0x53c0b881290346) (w 0xc6001804b020e 0x20c018808b0019 0x8fc05f40318006 0x1fd414283ad0722)) (q (w 0x35c286830907b2 0x16a4362832b04da 0xa2201ec5d90b86 0x35c3be812f0242) (w 0xfe13685ef0b66 0x18a401881fb0079 0xc601d80e70bba 0xc1e5801f0a36)))) (q (q (q (w 0x170c16f85d8807b 0x11600186288083 0x1bcc2f98795007d 0xe4c27684dd0c8a) (w 0x7c01e8329008a 0x4c2fc401f8006 0x142eb401384da 0xf3c188403d88fe)) (q (w 0x1c2c232802b021a 0x137413684150f26 0xf4001840908fe 0x18a42d8402b8bba) (w 0x35c0978250807b 0x11e39d8160807f 0xc2c2ae837d002d 0x169a00bc0d7025e))) (q (q (w 0x1200bc017008a 0xfc2d8404988fe 0x114c3b686290092 0xfc01e40498006) (w 0x11a002c003000a 0x1c1411784770346 0x114c0248105000a 0x170c001847f0056)) (q (w 0xfc19e4005803e 0xc00f80050b8a 0x90408c85d8800b 0x9b426e80410e16) (w 0x12dc00d402b8bba 0x16c21f84f9073e 0x16a408582890476 0xfc0de88911132))))))) (q (q (q (q (q (q (w 0x146c13685d90656 0x1400f802b0796 0x11ac00b401b8ba2 0x6c2e681bd0fea) (w 0x68a002c005003e 0xe40db804b05f2 0x20c0fa80c10f32 0x81200bc00301ce)) (q (w 0x5c2ee83b109d6 0xc002803b0c52 0x21b43e185d68037 0x194c2eb842304da) (w 0x6e002801b0b86 0x170a00fc0030061 0x96200fc01f09d6 0x1e3434c832b02ce))) (q (q (w 0x1a24144811701ae 0x13ac13685d9037a 0x7c2e180030762 0x141e5801b0a36) (w 0x176432384ae800b 0x6e00280030bba 0x10bc12f841b0ba1 0x1764002801b0006)) (q (w 0x174419282168037 0x6c26782bb0d9a 0x1e9c2ce4005800a 0x1bb408381ad03a2) (w 0x20c01c85dd0096 0x39c0fa80bd002e 0xc02285a90812 0x9b4436824e802f)))) (q (q (q (w 0x88422885d08037 0x16a400b801b0bba 0x5e00285d3008a 0xc32383710c25) (w 0x8bc00a85d08037 0x144c010816108ee 0x5600182b70bba 0x5402286ed08e5)) (q (w 0x176c00b826d0bae 0x142ec85d30036 0x5e0018070802b 0x22a00dc0030105) (w 0xc07f401f8006 0xc600180c48057 0x5ba01cc0030209 0xc315403d8006))) (q (q (w 0x1060018198807f 0x68a023c0030335 0xc04240498006 0x13e0018694809b) (w 0x84a028c0030289 0xc12d40538006 0x15e001826080ab 0xaaa02dc0030531)) (q (w 0xc0bd405d8006 0x18e001869680bf 0x39a032c0030185 0xc00340698006) (w 0x1ae001819e800f 0x1b2037c003013d 0xc194406d8006 0x1ce001808c80e3))))) (q (q (q (q (w 0x2a203ac0030521 0xdb40ab40038006 0x249402340778a26 0x9340bf404783d2) (w 0x11cc2fc86f10482 0xeec02b874e80f3 0x13241b683f30782 0x1d3a02bc36d021e)) (q (w 0x542e1407b803e 0x1f600285d2802b 0x1f41b681430bad 0x20e0388081802a) (w 0x11fc2eb86c50cf1 0x1f402b8080810b 0x4415240578bba 0x77403080010086))) (q (q (w 0x226403f83790956 0xb2402c85670ae2 0x224445082890482 0x17e426f846d0752) (w 0xfd426786f10a2e 0x13b403e835108fe 0x20c3ca81bd04da 0x4600a805709ba)) (q (w 0x20400480450b69 0x20c0de801106be 0x175a008c01500ae 0x8842ee802300e2) (w 0x442e88015000a 0x1c428085f08047 0x4400a85d10046 0x8e03e8069008e)))) (q (q (q (w 0x1862008c0110ba1 0x13740af80290a0a 0x141fa82210bba 0x442ed80150046) (w 0x140048084800b 0x162e180150046 0x4ac12581730291 0x84403480630096)) (q (w 0x2ba008c00500de 0x1ac02480410072 0x177400284cd00ca 0x1b841fd81a0802b) (w 0x19241be88970912 0x140de800707ea 0x22a2011c4670022 0x133400380030f0e))) (q (q (w 0x3f200ac005002a 0x542e8402989b6 0xbdc17e82d8802b 0x40449840438762) (w 0x840028913009e 0xf402040218a26 0x39401080530072 0xdf429580430ba6)) (q (w 0x5400380450b52 0x1403280110bb2 0x6bc0da81588043 0xa2c43e82850c8a) (w 0xfd401085dd0f0e 0x4600280070022 0x175c008801d0045 0x1600a800500b6)))))) (q (q (q (q (q (w 0x35c097838b0f79 0x174c2e1803f04da 0x2d437686448023 0x5603680450bba) (w 0xc4020803300c5 0x6b42ce80e300ca 0xa1411d8289118a 0xc1328275002a)) (q (w 0x174400884cd000e 0x6f403a40118ba6 0x1c04982890bae 0x82c08a800304ca) (w 0x56266803100ca 0x57404c834b0159 0x4441b08369006a 0x7c02f8041001a))) (q (q (w 0x1ac02e801b0092 0x3600284cd00ca 0x42010c0050ba9 0x8043e1402383d6) (w 0x8c00885d704da 0x2dc2e140238bb2 0xd609687228067 0xec01880330bae)) (q (w 0x8e01180110b86 0x1b42019c2110495 0x44011803f01ae 0x8c1c2803e8047) (w 0x9e42eb40398022 0xcba01ec21111ae 0x994362804d00e6 0x110c14480910b52)))) (q (q (q (w 0xe1c01e81bd0c92 0x177400382f707aa 0xec401c85c30062 0xe6011847f0022) (w 0x210c38784d505c9 0x8422084dd0762 0x174c01180110072 0xc02011c0770023)) (q (w 0xdb401d80e50036 0x1ea01ec0110073 0x123c03b85ef0782 0x177401e801106da) (w 0x5d41b1403f8ba2 0x1741718049003e 0x1ac00d805f001a 0x1734266804500ca))) (q (q (w 0x36008836d0046 0x44289802909f1 0xfc006803c8037 0x1742006c5dd0ba2) (w 0x9430f4023807a 0x50409f864b001e 0x1e40c981af022e 0x84006826d0026)) (q (w 0xea42048136801f 0x82c13285f900f2 0x1941be800300d6 0xdb40188007099a) (w 0xdb400785c30022 0x1744011800d0022 0x2cc11581c28007 0x1fb4322828301aa))))) (q (q (q (q (w 0x177426e86ed0e16 0x16a41e5826d0442 0x18a006c0110006 0x177403682750066) (w 0x15416e85d6801f 0x19141328395071a 0x1fb439388cb0027 0x1c00784dd0dda)) (q (w 0x1142d4800d0b86 0x2a006c5db0042 0x1400885dd06a2 0x4440be801a801f) (w 0x16740288017067e 0xa2409a823b035a 0x5e0028011050a 0x45402a86e70bad))) (q (q (w 0x16a400b8265040e 0xc40328007008a 0x842ee800f0b86 0x1c6c2b6400f8006) (w 0x45c09f80f70aaa 0xed412080a106ae 0x1e4c0c98079076e 0x21b41368415058e)) (q (w 0x8400184dd1196 0x1bb400987ec802f 0x1c39380450b52 0x137446580170b86) (w 0x36010800d001e 0x42005c0050015 0xa007c00d043a 0x34267802101c2)))) (q (q (q (w 0x1764006849b001e 0x175a006c0190007 0xdb401c800d00f6 0x4400580110782) (w 0x3e2e1800b8bba 0x17e432283350509 0x1d3c2f940138022 0x441b68045003e)) (q (w 0x1e7c00985f90752 0xdb413684ed0006 0x11fc27685170022 0x170c00785d10006) (w 0x174400a8002801f 0x85401c400f801e 0x24001847f006e 0x14008800f0ba2))) (q (q (w 0x17243cf85ea801f 0x40a002c0050006 0xfbc29f8445112e 0xaea009c00308ce) (w 0xaa006c5c3001a 0x3a00ac5210a82 0x5e00184670b26 0x24dc44b888b0279)) (q (w 0x1c29f801308d2 0x170c00184670042 0xd2009c00f002e 0x2c2e180310422) (w 0x15200bc0130bae 0x1c0de828904ca 0x2c2e180130bae 0x222005c0170006)))))))) (q (q (q (q (w 0xfdc00a84a70002 0x11b441284ef07fa 0x1bc42fc8241049a 0x3c220866510fa) (w 0x2c001879f09ba 0xb2000c02104da 0x2244144824100b2 0x137c23683a9076a)) (q (w 0x40de86f10bf2 0x145c007801104da 0x2c276800308fe 0x122a000c5c3099e) (w 0xd0c2fc827b056a 0x1af41fc83fd094a 0x2c22084dd1246 0x102009c003001e))) (q (q (w 0x21f411d801301de 0x84401084410cca 0x4e000800b0006 0x9c07780650081) (w 0xdf400e85530a92 0xccc145823b0482 0x7dc0038013037a 0x2c00780030002)) (q (w 0x3c44380028003 0x2e00085da800f 0x24542d0837101d9 0x9b400385b10be6) (w 0x13b401d80030022 0xba003c009002e 0x1acc13782690372 0x172c381884710a6)))) (w 0x240228005000e 0x3400180170016 0x580670002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h28 h32 h36 h42 h44 h52 h58 h59 h63 h64 h74 h75 h76 h79 h100 h106 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695783 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2589 u122 122),(R u1 Z3 1)⟩,⟨(R u76 (R u74 Z486 74) 76),(R u32 Z1620 32),Z2862,(R u76 (R u74 Z486 74) 76)⟩,⟨(R Z906 u17 17),(R u37 Z1971 37),(R u63 Z3225 63),(R Z906 u17 17)⟩,⟨(R u85 Z1111 85),(R u101 Z2320 101),Z3769,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u76 Z1436 76),Z2646,(R u65 Z71 65)⟩,⟨(R u76 (R Z616 u75 75) 76),(R u36 Z1775 36),(R u57 Z2924 57),(R u76 (R Z616 u75 75) 76)⟩,⟨Z954,Z2019,Z3319,Z954⟩,⟨(R u85 Z1167 85),Z2369,Z3911,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1504 32),Z2764,(R u36 Z151 36)⟩,⟨(R u79 Z760 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R u121 Z2945 121) u122 122),(R u79 Z760 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2058 u100 100),Z3488,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1202 32),(R u79 Z2415 79),(R (R Z4039 u42 42) u106 106),(R u32 Z1202 32)⟩⟩,⟨⟨Z336,Z1545,Z2799,Z336⟩,⟨(R u79 Z807 79),(R u101 Z1933 101),(R u57 Z3112 57),(R u79 Z807 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2218 u75 75),Z3632,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1268 121),Z2478,Z4126,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1390 u75 75),Z2594,(R u65 Z21 65)⟩,⟨(R u76 (R u74 Z497 74) 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u76 (R u74 Z497 74) 76)⟩,⟨Z924,(R u101 Z1985 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z924⟩,⟨(R u21 Z1131 21),Z2332,Z3816,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1452 21),Z2678,(R u1 Z92 1)⟩,⟨(R u79 Z648 79),Z1809,(R u57 Z2928 57),(R u79 Z648 79)⟩,⟨Z968,Z2026,Z3326,Z968⟩,⟨(R u85 Z1171 85),Z2382,(R (R Z3950 u42 42) u106 106),(R u85 Z1171 85)⟩⟩,⟨⟨Z173,(R u32 Z1513 32),Z2768,Z173⟩,⟨(R u79 (R Z772 u75 75) 79),(R u101 Z1891 101),(R u121 Z3039 121),(R u79 (R Z772 u75 75) 79)⟩,⟨Z1036,(R u57 Z2080 57),Z3501,Z1036⟩,⟨Z1218,(R Z2429 u127 127),Z4057,Z1218⟩⟩,⟨⟨(R Z349 u69 69),(R u63 (R u32 Z1557 32) 63),Z2812,(R Z349 u69 69)⟩,⟨(R u76 Z814 76),(R u101 Z1937 101),(R u121 Z3138 121),(R u76 Z814 76)⟩,⟨(R u21 Z1080 21),(R Z2222 u75 75),Z3661,(R u21 Z1080 21)⟩,⟨Z1288,Z2486,Z4137,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1422,(R (R (R Z2619 u52 52) u59 59) u179 179),(R u1 Z39 1)⟩,⟨Z528,(R u36 Z1728 36),Z2901,Z528⟩,⟨(R Z932 u81 81),(R u101 Z1996 101),Z3302,(R Z932 u81 81)⟩,⟨(R u21 Z1142 21),Z2344,Z3825,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1487 85),Z2686,(R u65 Z117 65)⟩,⟨Z674,(R (R Z1813 u97 97) u100 100),(R u121 Z2937 121),Z674⟩,⟨Z980,Z2035,Z3425,Z980⟩,⟨Z1189,(R u63 Z2388 63),Z3954,Z1189⟩⟩,⟨⟨(R u76 Z184 76),Z1517,(R Z2778 u53 53),(R u76 Z184 76)⟩,⟨(R u79 (R Z776 u75 75) 79),(R u37 Z1906 37),(R Z3099 u122 122),(R u79 (R Z776 u75 75) 79)⟩,⟨Z1040,Z2170,Z3519,Z1040⟩,⟨Z1227,Z2444,(R (R Z4114 u42 42) u106 106),Z1227⟩⟩,⟨⟨Z403,(R u63 Z1566 63),(R u63 Z2824 63),Z403⟩,⟨Z894,(R u101 Z1941 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z894⟩,⟨(R u85 Z1103 85),(R u76 Z2268 76),Z3668,(R u85 Z1103 85)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4151,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1429,Z2642,(R u65 Z65 65)⟩,⟨(R u76 (R u74 Z604 74) 76),(R (R (R Z1760 u97 97) u100 100) u106 106),Z2909,(R u76 (R u74 Z604 74) 76)⟩,⟨Z943,(R u101 Z2000 101),(R (R Z3314 u96 96) u127 127),Z943⟩,⟨(R u85 Z1156 85),(R Z2354 u42 42),Z3896,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1496,(R Z2697 u100 100),(R u65 Z130 65)⟩,⟨(R u74 Z702 74),(R u36 Z1831 36),(R u121 Z2941 121),(R u74 Z702 74)⟩,⟨(R Z988 u81 81),Z2051,Z3447,(R Z988 u81 81)⟩,⟨(R u32 Z1197 32),(R Z2404 u15 15),(R (R Z4023 u42 42) u106 106),(R u32 Z1197 32)⟩⟩,⟨⟨(R Z298 u69 69),Z1525,Z2793,(R Z298 u69 69)⟩,⟨(R u32 Z797 32),(R u37 Z1911 37),(R Z3104 u122 122),(R u32 Z797 32)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3525,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4120 u42 42) u106 106),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1601 u96 96) u127 127),Z2842,(R u1 Z417 1)⟩,⟨Z900,(R u37 Z1960 37),(R Z3206 u122 122),Z900⟩,⟨(R u85 Z1107 85),(R u37 Z2287 37),Z3746,(R u85 Z1107 85)⟩,⟨Z1355,(R (R (R Z2563 u52 52) u58 58) u178 178),Z1355,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2591 u122 122),(R u1 Z5 1)⟩,⟨(R u76 (R u74 Z488 74) 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2863,(R u76 (R u74 Z488 74) 76)⟩,⟨(R Z908 u17 17),(R u37 Z1972 37),(R u63 Z3227 63),(R Z908 u17 17)⟩,⟨(R u85 Z1112 85),(R u101 Z2322 101),Z3773,(R u85 Z1112 85)⟩⟩,⟨⟨Z88,(R u76 Z1440 76),Z2674,Z88⟩,⟨(R (R Z642 u5 5) u15 15),Z1782,(R u57 Z2925 57),(R (R Z642 u5 5) u15 15)⟩,⟨(R Z957 u17 17),(R u36 Z2022 36),Z3321,(R Z957 u17 17)⟩,⟨(R u85 Z1168 85),Z2370,Z3914,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1507,Z2765,(R u36 Z157 36)⟩,⟨(R u79 Z766 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z3027 121),(R u79 Z766 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2060 u100 100),Z3491,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1205,(R u79 Z2417 79),(R (R Z4054 u42 42) u106 106),Z1205⟩⟩,⟨⟨(R u79 Z343 79),Z1546,(R Z2802 u117 117),(R u79 Z343 79)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1934 101),(R u63 (R u57 Z3117 57) 63),(R u79 (R u76 Z808 76) 79)⟩,⟨Z1076,(R Z2219 u75 75),Z3635,Z1076⟩,⟨(R u121 Z1274 121),Z2483,Z4129,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1391 u75 75),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u65 Z25 65)⟩,⟨(R u76 (R u74 Z499 74) 76),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u76 (R u74 Z499 74) 76)⟩,⟨Z927,(R u101 Z1986 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z927⟩,⟨(R u21 Z1133 21),Z2333,Z3817,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1470 u157 157),Z2680,(R u1 Z102 1)⟩,⟨(R u79 Z660 79),Z1810,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z660 79)⟩,⟨Z970,(R u36 Z2028 36),Z3327,Z970⟩,⟨Z1180,Z2383,Z3951,Z1180⟩⟩,⟨⟨(R u76 Z175 76),(R u32 Z1514 32),Z2769,(R u76 Z175 76)⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 Z1895 101),(R u121 Z3040 121),(R u79 (R Z773 u75 75) 79)⟩,⟨Z1037,(R u121 Z2102 121),Z3505,Z1037⟩,⟨Z1220,Z2435,Z4058,Z1220⟩⟩,⟨⟨Z400,(R u32 Z1558 32),(R u63 Z2814 63),Z400⟩,⟨(R u76 Z816 76),(R u101 Z1938 101),(R (R Z3155 u117 117) u127 127),(R u76 Z816 76)⟩,⟨(R u21 Z1081 21),Z2255,Z3663,(R u21 Z1081 21)⟩,⟨Z1293,Z2487,Z4141,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u76 Z1423 76),Z2630,(R u1 Z45 1)⟩,⟨Z532,(R (R Z1737 u33 33) u42 42),Z2906,Z532⟩,⟨(R Z934 u81 81),(R u101 Z1997 101),Z3304,(R Z934 u81 81)⟩,⟨(R u21 Z1143 21),Z2345,Z3854,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1488 85),Z2688,(R u65 Z118 65)⟩,⟨Z675,(R (R Z1814 u97 97) u100 100),(R u121 Z2938 121),Z675⟩,⟨Z982,Z2045,Z3427,Z982⟩,⟨(R u32 Z1191 32),(R u63 Z2390 63),Z3957,(R u32 Z1191 32)⟩⟩,⟨⟨Z284,Z1518,Z2790,Z284⟩,⟨Z777,(R u37 Z1907 37),(R Z3100 u122 122),Z777⟩,⟨Z1041,Z2183,Z3521,Z1041⟩,⟨Z1235,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4115 u42 42) u106 106),Z1235⟩⟩,⟨⟨Z404,(R u63 Z1571 63),(R Z2829 u53 53),Z404⟩,⟨Z897,Z1957,(R (R (R Z3181 u58 58) u64 64) u190 190),Z897⟩,⟨(R u85 Z1104 85),(R (R Z2270 u100 100) u106 106),Z3670,(R u85 Z1104 85)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u121 Z2516 121),Z4152,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u76 Z1430 76),Z2643,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u76 (R u74 Z605 74) 76),Z1765,Z2910,(R u76 (R u74 Z605 74) 76)⟩,⟨Z944,Z2011,(R (R Z3315 u96 96) u127 127),Z944⟩,⟨(R u85 Z1157 85),Z2358,Z3900,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z139 u75 75),Z1500,(R Z2698 u100 100),(R Z139 u75 75)⟩,⟨(R u74 Z703 74),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2942 121),(R u74 Z703 74)⟩,⟨Z989,Z2052,Z3471,Z989⟩,⟨(R u32 Z1199 32),Z2409,Z4024,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z331 79),Z1533,Z2794,(R u79 Z331 79)⟩,⟨(R (R Z799 u12 12) u15 15),(R u37 Z1913 37),Z3105,(R (R Z799 u12 12) u15 15)⟩,⟨(R u85 Z1060 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3545,(R u85 Z1060 85)⟩,⟨(R u57 Z1248 57),Z2465,(R (R Z4121 u42 42) u106 106),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1608 32),Z2851,(R u1 Z420 1)⟩,⟨Z901,(R u37 Z1961 37),(R Z3207 u122 122),Z901⟩,⟨(R u85 Z1108 85),(R u37 Z2291 37),Z3747,(R u85 Z1108 85)⟩,⟨Z1358,(R (R (R Z2565 u52 52) u58 58) u178 178),Z1358,Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1378,(R Z2592 u122 122),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u74 Z491 74),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u74 Z491 74)⟩,⟨Z920,(R u37 Z1974 37),(R u63 Z3231 63),Z920⟩,⟨Z1129,Z2325,Z3774,Z1129⟩⟩,⟨⟨(R u1 Z90 1),(R Z1442 u96 96),Z2675,(R u1 Z90 1)⟩,⟨(R u79 Z645 79),(R Z1791 u33 33),(R u57 Z2926 57),(R u79 Z645 79)⟩,⟨(R Z959 u17 17),(R u36 Z2023 36),Z3322,(R Z959 u17 17)⟩,⟨(R u85 Z1169 85),Z2371,Z3943,(R u85 Z1169 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1511 32),Z2766,(R u36 Z160 36)⟩,⟨(R u79 Z770 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3028 121),(R u79 Z770 79)⟩,⟨Z1020,Z2064,Z3495,Z1020⟩,⟨Z1214,(R u79 Z2421 79),Z4055,Z1214⟩⟩,⟨⟨(R u79 Z344 79),Z1553,Z2806,(R u79 Z344 79)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1935 101),(R u63 (R u57 Z3118 57) 63),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1077 21),(R Z2220 u75 75),Z3639,(R u21 Z1077 21)⟩,⟨(R u121 Z1277 121),Z2484,Z4131,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1392 u75 75),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u74 Z502 74),Z1712,Z2887,(R u74 Z502 74)⟩,⟨Z929,(R u101 Z1987 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z929⟩,⟨(R u21 Z1140 21),Z2339,Z3820,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1475 85),Z2682,(R u1 Z103 1)⟩,⟨(R Z669 u69 69),Z1811,(R u121 Z2935 121),(R Z669 u69 69)⟩,⟨Z971,(R u36 Z2029 36),Z3328,Z971⟩,⟨Z1182,(R u63 Z2385 63),Z3952,Z1182⟩⟩,⟨⟨(R u76 Z178 76),(R u32 Z1515 32),Z2771,(R u76 Z178 76)⟩,⟨(R u79 Z774 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3041 121),(R u79 Z774 79)⟩,⟨Z1038,(R u121 Z2106 121),Z3506,Z1038⟩,⟨Z1221,Z2437,Z4061,Z1221⟩⟩,⟨⟨Z401,(R u63 (R u32 Z1560 32) 63),(R u63 Z2815 63),Z401⟩,⟨(R u76 Z821 76),(R u101 Z1939 101),Z3158,(R u76 Z821 76)⟩,⟨(R u21 Z1083 21),(R u76 Z2256 76),Z3665,(R u21 Z1083 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2488,Z4144,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1424,Z2636,(R u65 Z62 65)⟩,⟨(R (R Z533 u12 12) u15 15),Z1757,Z2907,(R (R Z533 u12 12) u15 15)⟩,⟨Z936,(R u101 Z1998 101),Z3307,Z936⟩,⟨(R u21 Z1144 21),Z2349,Z3866,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1490 85),Z2691,(R u65 Z126 65)⟩,⟨Z685,(R u36 Z1819 36),(R u121 Z2939 121),Z685⟩,⟨(R Z983 u81 81),Z2046,Z3428,(R Z983 u81 81)⟩,⟨(R u32 Z1193 32),(R u63 Z2394 63),Z3958,(R u32 Z1193 32)⟩⟩,⟨⟨Z287,Z1519,Z2791,Z287⟩,⟨(R u32 Z791 32),(R u37 Z1908 37),(R Z3101 u122 122),(R u32 Z791 32)⟩,⟨(R u21 Z1044 21),Z2185,Z3522,(R u21 Z1044 21)⟩,⟨(R u57 Z1239 57),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4116 u42 42) u106 106),(R u57 Z1239 57)⟩⟩,⟨⟨Z405,(R u79 Z1591 79),Z2838,Z405⟩,⟨Z898,Z1958,Z3186,Z898⟩,⟨(R u85 Z1105 85),Z2276,Z3689,(R u85 Z1105 85)⟩,⟨(R Z1336 u122 122),Z2541,Z4163,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u76 Z1434 76),Z2644,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u76 (R u74 Z606 74) 76),(R u36 Z1770 36),Z2911,(R u76 (R u74 Z606 74) 76)⟩,⟨Z945,(R u36 Z2016 36),Z3317,Z945⟩,⟨(R u85 Z1159 85),Z2359,(R (R Z3907 u42 42) u106 106),(R u85 Z1159 85)⟩⟩,⟨⟨Z141,(R u32 Z1501 32),(R Z2699 u100 100),Z141⟩,⟨(R u74 Z715 74),(R (R (R u36 Z1841 36) u52 52) u164 164),(R u121 Z2943 121),(R u74 Z715 74)⟩,⟨Z990,Z2053,Z3473,Z990⟩,⟨(R u32 Z1200 32),(R u79 Z2412 79),Z4026,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z334 79),Z1536,Z2796,(R u79 Z334 79)⟩,⟨(R u79 (R u76 Z804 76) 79),(R Z1931 u166 166),(R u63 (R u57 Z3106 57) 63),(R u79 (R u76 Z804 76) 79)⟩,⟨(R u85 Z1062 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3602,(R u85 Z1062 85)⟩,⟨(R u57 Z1251 57),Z2467,(R (R Z4122 u42 42) u106 106),(R u57 Z1251 57)⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R u32 Z1609 32),(R (R Z2856 u117 117) u127 127),(R (R Z429 u10 10) u137 137)⟩,⟨Z903,(R u37 Z1969 37),(R Z3209 u122 122),Z903⟩,⟨(R u85 Z1109 85),(R Z2299 u173 173),Z3752,(R u85 Z1109 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1388 u75 75),(R Z2593 u122 122),(R u65 Z19 65)⟩,⟨(R u76 (R u74 Z496 74) 76),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u76 (R u74 Z496 74) 76)⟩,⟨Z922,(R Z1983 u167 167),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z922⟩,⟨(R u21 Z1130 21),Z2329,Z3810,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1449 21),Z2677,(R u1 Z91 1)⟩,⟨(R u79 Z647 79),Z1808,(R u57 Z2927 57),(R u79 Z647 79)⟩,⟨(R Z962 u17 17),Z2025,Z3325,(R Z962 u17 17)⟩,⟨(R u85 Z1170 85),Z2375,Z3945,(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z172 76),(R u32 Z1512 32),Z2767,(R u76 Z172 76)⟩,⟨(R u79 (R Z771 u75 75) 79),(R u101 Z1889 101),(R u121 Z3029 121),(R u79 (R Z771 u75 75) 79)⟩,⟨Z1025,(R u57 Z2076 57),Z3500,Z1025⟩,⟨Z1215,(R u79 Z2426 79),Z4056,Z1215⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1554 32),(R u63 Z2811 63),(R u79 Z346 79)⟩,⟨(R u79 Z812 79),(R u101 Z1936 101),(R u121 Z3137 121),(R u79 Z812 79)⟩,⟨(R u21 Z1078 21),(R Z2221 u75 75),Z3651,(R u21 Z1078 21)⟩,⟨(R Z1282 u81 81),Z2485,Z4134,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1393 u75 75),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u1 Z38 1)⟩,⟨(R (R u74 Z510 74) u106 106),(R u36 Z1724 36),Z2888,(R (R u74 Z510 74) u106 106)⟩,⟨(R Z930 u81 81),(R u101 Z1995 101),Z3301,(R Z930 u81 81)⟩,⟨(R u21 Z1141 21),Z2343,Z3823,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1482 85),Z2684,(R u1 Z104 1)⟩,⟨Z671,(R (R Z1812 u97 97) u100 100),(R u121 Z2936 121),Z671⟩,⟨Z972,(R u36 Z2030 36),Z3424,Z972⟩,⟨(R u32 Z1187 32),Z2387,Z3953,(R u32 Z1187 32)⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1516 32),(R Z2776 u53 53),(R u76 Z181 76)⟩,⟨(R u79 (R Z775 u75 75) 79),Z1905,Z3052,(R u79 (R Z775 u75 75) 79)⟩,⟨Z1039,(R (R Z2112 u97 97) u106 106),Z3517,Z1039⟩,⟨Z1224,Z2439,Z4063,Z1224⟩⟩,⟨⟨Z402,(R u63 (R u32 Z1562 32) 63),(R u63 Z2823 63),Z402⟩,⟨Z883,(R u101 Z1940 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z883⟩,⟨(R u21 Z1085 21),(R u76 Z2259 76),Z3666,(R u21 Z1085 21)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u57 Z2490 57),Z4150,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u76 Z1428 76),Z2641,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R Z1759 u97 97) u100 100) u106 106),Z2908,(R (R Z534 u12 12) u15 15)⟩,⟨Z941,(R u101 Z1999 101),(R (R Z3312 u96 96) u127 127),Z941⟩,⟨(R Z1154 u151 151),(R Z2351 u42 42),Z3868,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1493 85),(R Z2696 u100 100),(R u65 Z127 65)⟩,⟨Z687,(R u36 Z1825 36),(R u121 Z2940 121),Z687⟩,⟨(R Z985 u81 81),Z2047,Z3430,(R Z985 u81 81)⟩,⟨Z1195,(R u63 Z2399 63),Z3959,Z1195⟩⟩,⟨⟨Z288,Z1520,Z2792,Z288⟩,⟨(R u32 Z793 32),(R u37 Z1910 37),(R Z3102 u122 122),(R u32 Z793 32)⟩,⟨(R u21 Z1046 21),Z2188,Z3524,(R u21 Z1046 21)⟩,⟨(R u57 Z1242 57),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4117 u42 42) u106 106),(R u57 Z1242 57)⟩⟩,⟨⟨Z406,(R u79 Z1596 79),Z2839,Z406⟩,⟨Z899,(R u37 Z1959 37),(R Z3205 u122 122),Z899⟩,⟨(R u85 Z1106 85),(R u37 Z2278 37),Z3742,(R u85 Z1106 85)⟩,⟨Z1341,(R (R (R Z2562 u52 52) u58 58) u178 178),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z1435,Z2645,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u76 Z611 76),(R u36 Z1773 36),(R u57 Z2923 57),(R u76 Z611 76)⟩,⟨Z946,(R u36 Z2017 36),Z3318,Z946⟩,⟨(R u85 Z1166 85),Z2365,Z3909,(R u85 Z1166 85)⟩⟩,⟨⟨Z147,(R u32 Z1503 32),Z2753,Z147⟩,⟨Z721,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2944 121),Z721⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2057,Z3475,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1201,Z2413,Z4030,Z1201⟩⟩,⟨⟨(R u79 Z335 79),Z1544,Z2797,(R u79 Z335 79)⟩,⟨(R u79 Z805 79),(R u101 Z1932 101),(R u57 Z3111 57),(R u79 Z805 79)⟩,⟨(R u85 Z1066 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3613,(R u85 Z1066 85)⟩,⟨(R u121 Z1265 121),Z2471,Z4125,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z450 65),(R u32 Z1614 32),Z2859,(R u65 Z450 65)⟩,⟨(R Z904 u17 17),(R u37 Z1970 37),(R Z3210 u122 122),(R Z904 u17 17)⟩,⟨(R u85 Z1110 85),(R u101 Z2317 101),Z3756,(R u85 Z1110 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2588 u122 122),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
