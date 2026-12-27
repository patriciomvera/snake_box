import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315365933) (lf 16846151899) (lf 3195173)) (node (lf 11745239183) (lf 33538661720085) (lf 8707908163813707907236) (lf 3309935)) (node (lf 12282175639) (lf 69823216672815) (lf 69826438291535) (lf 1966192)) (node (lf 99517145063557) (lf 6375989319) (lf 17114816699) (lf 99517145063557))) (node (node (lf 11074084997) (lf 4058562945784431820814) (lf 2072789) (lf 3178801)) (node (lf 172051) (lf 3691298838) (lf 9076843046387410583718) (lf 139647641436176)) (node (lf 18143619751945) (lf 12953518256) (lf 62129856946281) (lf 125359358771296)) (node (lf 56628540203047) (lf 1712209) (lf 9445881521099734106334) (lf 56628540203047))) (node (node (lf 11208302727) (lf 35737416572945) (lf 140202833862871) (lf 3227973)) (node (lf 10182981044251920580612) (lf 106115288703145) (lf 132506789404841) (lf 117659019165736)) (node (lf 1794203) (lf 1630279) (lf 9445818464107210014896) (lf 1794203)) (node (lf 22542605918217) (lf 712789) (lf 1157564759124345056) (lf 22542605918217))) (node (node (lf 9740061023700435124228) (lf 106114751766673) (lf 6510329888) (lf 3293521)) (node (lf 14295670933) (lf 68723839311931) (lf 139104396091621) (lf 138550679928886)) (node (lf 53330676293657) (lf 1679437) (lf 16980549861) (lf 53330676293657)) (node (lf 8560081976655523119240) (lf 999917878962077846) (lf 3326217) (lf 8560081976655523119240)))) (node (node (node (lf 1204357) (lf 15906218149) (lf 16980386011) (lf 3162407)) (node (lf 927837190414786694) (lf 32988905898004) (lf 1892455) (lf 3219847)) (node (lf 118209782161559) (lf 11732696719620923932718) (lf 13503584176538181550126) (lf 123159530176596)) (node (lf 125906229502117) (lf 4058707078566841466894) (lf 1024108) (lf 125906229502117))) (node (node (lf 11074183301) (lf 16040452263) (lf 53332690034775) (lf 3178813)) (node (lf 12013723795) (lf 828762948696850582) (lf 62129454243941) (lf 1245208)) (node (lf 17593863929864) (lf 140750441873584) (lf 62129722499121) (lf 139653010145376)) (node (lf 96218610196615) (lf 53331750395921) (lf 1153061708850118878) (lf 96218610196615))) (node (node (lf 11208417415) (lf 91880723694654925561987088) (lf 17114603743) (lf 3293511)) (node (lf 117108257235091) (lf 864792845495992488) (lf 131957033582760) (lf 1474612)) (node (lf 1269901) (lf 1468229558850871302) (lf 9445818463007429755056) (lf 1269901)) (node (lf 216195324652584968) (lf 712723) (lf 3162371) (lf 216195324652584968))) (node (node (lf 84122371432581) (lf 132504104607913) (lf 17248821465) (lf 3277139)) (node (lf 47830433718291) (lf 68723839311917) (lf 139104127590605) (lf 117660629778496)) (node (lf 29140078370853) (lf 14027432133) (lf 16443547829) (lf 29140078370853)) (node (lf 385069) (lf 123709622509781) (lf 3293461) (lf 385069)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 2072795) (lf 3309863)) (node (lf 97316510998665) (lf 1098979476296319124) (lf 60480119693350) (lf 1179664)) (node (lf 12282159239) (lf 35738356260913) (lf 140203907735759) (lf 138552693194836)) (node (lf 1026915284316102788) (lf 14027448463) (lf 1153060609606975724) (lf 1026915284316102788))) (node (node (lf 1543577607) (lf 35737416622121) (lf 69825498701903) (lf 3326269)) (node (lf 29138736029715) (lf 1107986675685179542) (lf 62129454243881) (lf 125354526933016)) (node (lf 972861642219094152) (lf 55531042021381) (lf 508966138500743216) (lf 139653278580836)) (node (lf 127004935774343) (lf 132506252353743) (lf 141304359002305) (lf 127004935774343))) (node (node (lf 1122313) (lf 97318524493969) (lf 140202699579599) (lf 3244363)) (node (lf 10268876933) (lf 864792845361676440) (lf 62129722662957) (lf 105565330604086)) (node (lf 14966546583) (lf 127008023044231) (lf 2007219) (lf 14966546583)) (node (lf 468400752277356552) (lf 5704810516) (lf 3252619) (lf 468400752277356552))) (node (node (lf 756683911430455428) (lf 12282405043) (lf 59930162274341) (lf 3342687)) (node (lf 47832446984211) (lf 11658900734477227950124) (lf 1135039063399170220) (lf 131954281152576)) (node (lf 55528088969221) (lf 15906480325) (lf 17114783927) (lf 55528088969221)) (node (lf 1532077) (lf 123159866687700) (lf 3293463) (lf 1532077)))) (node (node (node (lf 2483200005) (lf 3154436111) (lf 1843405) (lf 3244331)) (node (lf 936845489248256136) (lf 1499191) (lf 131407143297191) (lf 125353990062096)) (node (lf 1253401) (lf 35738289143840) (lf 140203773255855) (lf 126458199326806)) (node (lf 30239321546759) (lf 16040845519) (lf 8523726910) (lf 30239321546759))) (node (node (lf 4764917767) (lf 26941055115281) (lf 12913288357382577635406) (lf 3309887)) (node (lf 46730922074117) (lf 101717107974297) (lf 7047258153) (lf 139648178307096)) (node (lf 972878684850651272) (lf 125907840311429) (lf 141303419347121) (lf 138554572243056)) (node (lf 1035923583082487942) (lf 123709085556881) (lf 141304224686305) (lf 1035923583082487942))) (node (node (lf 13745036271621) (lf 132503030849681) (lf 9371954918371161194702) (lf 3178833)) (node (lf 117108257235077) (lf 12550824091) (lf 68726792429613) (lf 123157516910646)) (node (lf 14899429518) (lf 181425459019852) (lf 2056419) (lf 14899429518)) (node (lf 101716168335497) (lf 122610110881991) (lf 3326211) (lf 101716168335497))) (node (node (lf 13758505101) (lf 12282388627) (lf 486445941139210276) (lf 3342701)) (node (lf 10268893331) (lf 35738356211759) (lf 62129856897103) (lf 1753174)) (node (lf 10773348927599370608644) (lf 1695823) (lf 17114833147) (lf 10773348927599370608644)) (node (lf 4094042157) (lf 778331) (lf 3326235) (lf 4094042157))))) (node (node (node (node (lf 155653) (lf 11879686309) (lf 14967070875) (lf 3227941)) (node (lf 13892722831) (lf 4026966052) (lf 9003056068993060733092) (lf 3342703)) (node (lf 14429659287) (lf 11732417495893935570990) (lf 69826438291503) (lf 2064508)) (node (lf 125906229469349) (lf 7449731143) (lf 16846119099) (lf 125906229469349))) (node (node (lf 13221568645) (lf 11879702695) (lf 2072781) (lf 3211569)) (node (lf 188435) (lf 34088551759894) (lf 9076870068535266164902) (lf 92369177608216)) (node (lf 17593863946260) (lf 140750441873584) (lf 62129856946257) (lf 126458870415456)) (node (lf 56628540137479) (lf 62128917192783) (lf 1153061709118619886) (lf 56628540137479))) (node (node (lf 13355786375) (lf 62126769446953) (lf 15101321431) (lf 3293509)) (node (lf 10182981059645083369476) (lf 106115288703129) (lf 132506789388457) (lf 123156577386536)) (node (lf 12550627475) (lf 56630687948871) (lf 8892402629997261095088) (lf 12550627475)) (node (lf 57727112241189) (lf 745557) (lf 1157564759124345024) (lf 57727112241189))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 53332622835744) (lf 3342673)) (node (lf 117110136283269) (lf 68723570860085) (lf 132507057823949) (lf 139650191573046)) (node (lf 53330676293649) (lf 5436448837) (lf 16980549845) (lf 53330676293649)) (node (lf 8560118005452542083208) (lf 1108007568621101206) (lf 3293455) (lf 8560118005452542083208)))) (node (node (node (lf 1204359) (lf 15906218125) (lf 1843419) (lf 3211559)) (node (lf 1187857) (lf 101716973625493) (lf 61029942616103) (lf 83572547584016)) (node (lf 12282159251) (lf 11732696719620923899950) (lf 140203907735783) (lf 125358553464916)) (node (lf 125905692565637) (lf 14027448519) (lf 8389492796) (lf 125905692565637))) (node (node (lf 13221666949) (lf 16040452239) (lf 69825498701915) (lf 3244349)) (node (lf 12013756563) (lf 1107986675685277862) (lf 7047274597) (lf 116558433779736)) (node (lf 119307280507017) (lf 140750441873584) (lf 508967238281003088) (lf 126459138850916)) (node (lf 127005338443943) (lf 62128917192721) (lf 1148555360443678942) (lf 127005338443943))) (node (node (lf 13355901063) (lf 91882494582086001678942224) (lf 140202699612375) (lf 3342663)) (node (lf 12147925139) (lf 864792845495992472) (lf 1941613) (lf 123157382692916)) (node (lf 1220749) (lf 127008023109831) (lf 2023669) (lf 1220749)) (node (lf 468400752277372964) (lf 1522266157846528018) (lf 3187075) (lf 468400752277372964))) (node (node (lf 92918464454789) (lf 132503030800529) (lf 1153045214564909264) (lf 3211615)) (node (lf 30238247673863) (lf 68723570810925) (lf 139104127590573) (lf 123158187999296)) (node (lf 55528357437477) (lf 1712333) (lf 16443416757) (lf 55528357437477)) (node (lf 483375) (lf 119311441764505) (lf 3211543) (lf 483375)))) (node (node (node (lf 2483101701) (lf 4228259887) (lf 15101239501) (lf 3326247)) (node (lf 792713258540826760) (lf 9002839869819446395028) (lf 57181517430822) (lf 116557896908816)) (node (lf 14429642887) (lf 35738356260897) (lf 140203907735727) (lf 139652204838996)) (node (lf 1368103) (lf 14966972615) (lf 2089087) (lf 1368103))) (node (node (lf 2617319431) (lf 62125695688745) (lf 69825364451415) (lf 3211583)) (node (lf 46730922074131) (lf 1107986125593821334) (lf 7047274537) (lf 126454038577176)) (node (lf 972878684850667668) (lf 1459212463857246212) (lf 141303419363565) (lf 131956831289446)) (node (lf 127005875364007) (lf 123709085573265) (lf 141304358904033) (lf 127005875364007))) (node (node (lf 13745036271623) (lf 132503030849705) (lf 14967038159) (lf 3260747)) (node (lf 12147957909) (lf 1531963) (lf 68727060930637) (lf 1490998)) (node (lf 10335993998) (lf 117661570228358) (lf 2056439) (lf 10335993998)) (node (lf 128104447402149) (lf 1098997070629994644) (lf 3260675) (lf 128104447402149))) (node (node (lf 756688309476966532) (lf 12550840499) (lf 59380608049220) (lf 3178861)) (node (lf 47832446984199) (lf 11658900736126696718380) (lf 1135037413527748780) (lf 138551351017536)) (node (lf 55528894341157) (lf 13758931085) (lf 16577781975) (lf 55528894341157)) (node (lf 12483674284) (lf 119311374647448) (lf 3326231) (lf 12483674284)))) (node (node (node (lf 4630683653) (lf 7449468967) (lf 2072801) (lf 3260715)) (node (lf 936845489248239752) (lf 34638307581975) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 18143619768341) (lf 35738289045536) (lf 1080995317645164718) (lf 131955757547606)) (node (lf 56628540153895) (lf 14966972559) (lf 8523595838) (lf 56628540153895))) (node (node (lf 4765048839) (lf 62125695672361) (lf 140202833862875) (lf 3350935)) (node (lf 46732801155093) (lf 106115288719529) (lf 7584161833) (lf 100066832859176)) (node (lf 155037179535378) (lf 125908377182341) (lf 141303419314385) (lf 139654083887216)) (node (lf 1035927981531652230) (lf 132505178579089) (lf 141304224686273) (lf 1035927981531652230))) (node (node (lf 22541666164741) (lf 106114751766697) (lf 1843297) (lf 3211601)) (node (lf 117110136316053) (lf 16845856923) (lf 13429734148748914294828) (lf 125356540198966)) (node (lf 14899396750) (lf 1695949) (lf 2056371) (lf 14899396750)) (node (lf 101716168319113) (lf 135804250415303) (lf 3350935) (lf 101716168319113))) (node (node (lf 918828891648401540) (lf 12550824083) (lf 128108474179749) (lf 3211631)) (node (lf 100615582834835) (lf 69823350956087) (lf 62129856897071) (lf 1835104)) (node (lf 99517413531813) (lf 5436465223) (lf 16980599003) (lf 99517413531813)) (node (lf 7315267629) (lf 1827035) (lf 3178785) (lf 7315267629))))) (node (node (node (node (lf 155655) (lf 15906250925) (lf 16846119067) (lf 3309861)) (node (lf 11745222791) (lf 4026966036) (lf 9003074083391570215076) (lf 3252619)) (node (lf 100615582834823) (lf 96114251527134608856891438) (lf 13503521126143398363182) (lf 2080894)) (node (lf 125905424130181) (lf 7449862223) (lf 1144052860663316666) (lf 125905424130181))) (node (node (lf 11074117765) (lf 16040468655) (lf 1135030266031145164) (lf 3309873)) (node (lf 10134659219) (lf 101717107859607) (lf 9076870067985174806694) (lf 100065759117336)) (node (lf 13745371906056) (lf 17181450424) (lf 62129856946225) (lf 131956428636256)) (node (lf 10847144907794660253702) (lf 53331750412305) (lf 1153061709118619870) (lf 10847144907794660253702))) (node (node (lf 11208351879) (lf 62125695639569) (lf 140202833862863) (lf 3342661)) (node (lf 10268876947) (lf 101716973658265) (lf 131957033582820) (lf 125355600674856)) (node (lf 10403094669) (lf 56630687883271) (lf 9445818464107209818288) (lf 10403094669)) (node (lf 26940786663433) (lf 696339) (lf 1157564759124213952) (lf 26940786663433))) (node (node (lf 92918464454791) (lf 132503030833297) (lf 6510215200) (lf 3162451)) (node (lf 1237015) (lf 35738221977645) (lf 132507057823917) (lf 1572928)) (node (lf 1297089473536073744) (lf 7315529805) (lf 16980549813) (lf 1297089473536073744)) (node (lf 8560118009301034123400) (lf 1108004270018969750) (lf 3178773) (lf 8560118009301034123400)))) (node (node (node (lf 9798992004) (lf 1062946280693858444) (lf 16980336853) (lf 3227943)) (node (lf 44533509398537) (lf 828761849185206420) (lf 61029808136231) (lf 100065222246416)) (node (lf 14429642899) (lf 11732696719070832541742) (lf 132507192058063) (lf 126458065109076)) (node (lf 125906229436549) (lf 14966989007) (lf 1024060) (lf 125906229436549))) (node (node (lf 13221798021) (lf 1071953480082833550) (lf 53332690001999) (lf 3277117)) (node (lf 801725406134829203) (lf 1107986675685277846) (lf 57731273498665) (lf 117657945423896)) (node (lf 119309428007049) (lf 1613893) (lf 508967238281003056) (lf 131956697071716)) (node (lf 100616656707719) (lf 12396644407632502292496) (lf 141304359002353) (lf 100616656707719))) (node (node (lf 13356032135) (lf 91882494649641645491191824) (lf 14967070935) (lf 3162443)) (node (lf 14295408787) (lf 833265998702641304) (lf 68727060930661) (lf 126455917625396)) (node (lf 10335977612) (lf 118211393151111) (lf 2056437) (lf 10335977612)) (node (lf 468396903785332744) (lf 1744981) (lf 3195139) (lf 468396903785332744))) (node (node (lf 92919001325701) (lf 132504104607889) (lf 15504023779) (lf 3293535)) (node (lf 47830433718279) (lf 11658630518499585720364) (lf 130307497500845) (lf 125357211287616)) (node (lf 29139809902597) (lf 15906513101) (lf 17114783975) (lf 29139809902597)) (node (lf 163831125229612) (lf 123709622509721) (lf 3227927) (lf 163831125229612)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 1843413) (lf 3162411)) (node (lf 936828446616682632) (lf 1098977826827436180) (lf 495453140528185382) (lf 117657408552976)) (node (lf 14429905047) (lf 35738221944865) (lf 140203773452495) (lf 123159664394326)) (node (lf 30239724216359) (lf 16040714439) (lf 69826438225983) (lf 30239724216359))) (node (node (lf 4764803079) (lf 62126769446959) (lf 69825364418639) (lf 3244351)) (node (lf 46732801122323) (lf 106115288719541) (lf 7584161893) (lf 131951596797976)) (node (lf 7969822186296669536392) (lf 1459221259950268420) (lf 132507192107185) (lf 138553901154406)) (node (lf 127005875298439) (lf 132505178595473) (lf 141304358904001) (lf 127005875298439))) (node (node (lf 22541129293831) (lf 106114751783057) (lf 17114587351) (lf 3293515)) (node (lf 14295441557) (lf 4228358203) (lf 68727060930605) (lf 116560447045686)) (node (lf 122056126677134) (lf 126457663250566) (lf 2023651) (lf 122056126677134)) (node (lf 101716705222823) (lf 1761367) (lf 3293443) (lf 101716705222823))) (node (node (lf 9731940485) (lf 12148170899) (lf 59380608049188) (lf 3195245)) (node (lf 10256777027746147745798) (lf 35738356244535) (lf 1957999) (lf 139650862661696)) (node (lf 55528894275589) (lf 1941709) (lf 16577781943) (lf 55528894275589)) (node (lf 1417261) (lf 123159866687640) (lf 3244315) (lf 1417261)))) (node (node (node (lf 4630814725) (lf 4228243471) (lf 16980287693) (lf 3309867)) (node (lf 1204243) (lf 4161200166) (lf 9076870068535266394278) (lf 131951059927056)) (node (lf 13745439023113) (lf 35738154827808) (lf 1144046262788145326) (lf 138552827412566)) (node (lf 56627600613383) (lf 16040714383) (lf 69826371108926) (lf 56627600613383))) (node (node (lf 9597689991) (lf 35737416605713) (lf 15101321435) (lf 3178821)) (node (lf 46732801122309) (lf 106115288719513) (lf 132506789404901) (lf 105564391079976)) (node (lf 1269907) (lf 116561924366468) (lf 141303419314353) (lf 139654889193596)) (node (lf 1384489) (lf 132506252353681) (lf 141304224555201) (lf 1384489))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 53332689952801) (lf 3244369)) (node (lf 12147925125) (lf 137451504287898) (lf 13429788193594314162220) (lf 126456051843126)) (node (lf 35736342700049) (lf 1794255) (lf 1859763) (lf 35736342700049)) (node (lf 6789194545579406164104) (lf 122609976533143) (lf 3178761) (lf 6789194545579406164104))) (node (node (lf 1216014783430647814) (lf 837769598330101906) (lf 9003074085041039229124) (lf 3244399)) (node (lf 118207768879251) (lf 69823350956079) (lf 69826572574799) (lf 1867876)) (node (lf 95119098552453) (lf 6376005711) (lf 16980598971) (lf 95119098552453)) (node (lf 4094009381) (lf 2056411) (lf 3293473) (lf 4094009381))))) (node (node (node (node (lf 141838207991812) (lf 11611185293) (lf 15101288661) (lf 3326245)) (node (lf 13892968591) (lf 3557064724) (lf 9003074085041038983332) (lf 3187075)) (node (lf 118207768879239) (lf 11732696719620923932726) (lf 13503584177088541343790) (lf 117661971955796)) (node (lf 99517413499013) (lf 7449731087) (lf 2072701) (lf 99517413499013))) (node (node (lf 13221601413) (lf 11745419407) (lf 1826911) (lf 3326257)) (node (lf 12013707411) (lf 100617327796375) (lf 1908841) (lf 105563317338136)) (node (lf 17593863946248) (lf 17181450416) (lf 62129856716849) (lf 138553498501216)) (node (lf 10847144912193109417990) (lf 62128917192781) (lf 1153061709118554334) (lf 10847144912193109417990))) (node (node (lf 13355835527) (lf 62126769446929) (lf 15101321423) (lf 3227975)) (node (lf 99516071190675) (lf 106115288604825) (lf 128108541542568) (lf 126455112319016)) (node (lf 1269909) (lf 1468220762757849094) (lf 9445818464106941382832) (lf 1269909)) (node (lf 26940786647049) (lf 745559) (lf 1157563658807279808) (lf 26940786647049))) (node (node (lf 92919001325703) (lf 106114751733905) (lf 141302345490649) (lf 3227987)) (node (lf 30238247673875) (lf 68723839311925) (lf 132507057627309) (lf 116561118134336)) (node (lf 1351717) (lf 7315497029) (lf 16443547861) (lf 1351717)) (node (lf 8560118009301034107016) (lf 1108007568553853078) (lf 3227925) (lf 8560118009301034107016)))) (node (node (node (lf 1089541) (lf 1433647) (lf 1794261) (lf 3260711)) (node (lf 2951695233922430500872) (lf 1098979476296319140) (lf 60480119693382) (lf 105562780467216)) (node (lf 118209782145171) (lf 1581121) (lf 132507192058031) (lf 131955623329876)) (node (lf 810742502202318980) (lf 16040730831) (lf 8389492796) (lf 810742502202318980))) (node (node (lf 7231862348606289805445) (lf 1450033) (lf 69825498701911) (lf 3309885)) (node (lf 1220629) (lf 9076626847213796245654) (lf 7584161895) (lf 123155503644696)) (node (lf 828746454143238280) (lf 55531042086981) (lf 508967238012370992) (lf 138553766936676)) (node (lf 127005875314855) (lf 12396716465226540220432) (lf 141304359002337) (lf 127005875314855))) (node (node (lf 7305658333200028598407) (lf 106114751783081) (lf 17114587355) (lf 3195211)) (node (lf 117110136283283) (lf 864792845495894168) (lf 62129722662989) (lf 138550545711156)) (node (lf 10403111055) (lf 127007486173319) (lf 2007267) (lf 10403111055)) (node (lf 468400752277372936) (lf 5704818709) (lf 3227907) (lf 468400752277372936))) (node (node (lf 92919001391241) (lf 8855234388183685070992) (lf 1876069) (lf 3318163)) (node (lf 47832447000599) (lf 11658900736126696767532) (lf 1080994217999302828) (lf 126456722931776)) (node (lf 55528894308389) (lf 1679557) (lf 17114783959) (lf 55528894308389)) (node (lf 1433773) (lf 123709622493337) (lf 3277079) (lf 1433773)))) (node (node (node (lf 2483134469) (lf 4228243495) (lf 16980385997) (lf 3195179)) (node (lf 936845489248256140) (lf 1098979476296204436) (lf 128108608413863) (lf 123154966773776)) (node (lf 118209782145159) (lf 35738289143856) (lf 140203773452463) (lf 125358687682646)) (node (lf 56628003282983) (lf 13893165199) (lf 8523726942) (lf 56628003282983))) (node (node (lf 2617434119) (lf 35737416605737) (lf 12913153249393756520526) (lf 3277119)) (node (lf 29138736029701) (lf 101717107974313) (lf 62129454227497) (lf 138548666662936)) (node (lf 972878684850667656) (lf 125908377247941) (lf 132507192074417) (lf 139653412798566)) (node (lf 819750800968704134) (lf 132506252353741) (lf 141304358772929) (lf 819750800968704134))) (node (node (lf 22541666164743) (lf 132504104607919) (lf 17114587343) (lf 3342667)) (node (lf 99516071190661) (lf 34088887476250) (lf 68726792429645) (lf 117659958689846)) (node (lf 14899429526) (lf 745551) (lf 2023603) (lf 14899429526)) (node (lf 97318121824393) (lf 51682885550102) (lf 3318163) (lf 97318121824393))) (node (node (lf 11611021453) (lf 12550856883) (lf 57181383196708) (lf 3309933)) (node (lf 10256777044238822162438) (lf 69823350956091) (lf 69826572574823) (lf 1736788)) (node (lf 10773348923201055662084) (lf 1679501) (lf 16577650871) (lf 10773348923201055662084)) (node (lf 3288703013) (lf 123159866671256) (lf 3277083) (lf 3288703013)))) (node (node (node (lf 10000343173) (lf 7449600047) (lf 1745101) (lf 3326251)) (node (lf 1543675923) (lf 4161200150) (lf 8781695141208057757862) (lf 138548129792016)) (node (lf 18143619768329) (lf 141300197695665) (lf 1974385) (lf 139652339056726)) (node (lf 30239724199943) (lf 8781650092566125265038) (lf 141304358887647) (lf 30239724199943))) (node (node (lf 10134560903) (lf 62126769446957) (lf 123710025162959) (lf 3195205)) (node (lf 10182836929063844724740) (lf 101717107875993) (lf 128108608659625) (lf 1376296)) (node (lf 1532059) (lf 125358017388676) (lf 9445818464107210014928) (lf 1532059)) (node (lf 26940786663461) (lf 1080987069898670284) (lf 141303419248833) (lf 26940786663461))) (node (node (lf 9739988966106397196292) (lf 132503030833321) (lf 6510329936) (lf 3260753)) (node (lf 14295408773) (lf 35738222026805) (lf 13429788191944442740780) (lf 131953610063926)) (node (lf 53328528744465) (lf 14631420108) (lf 1126035163149254834) (lf 53328528744465)) (node (lf 8560118009301034123428) (lf 1108007568621101254) (lf 3227913) (lf 8560118009301034123428))) (node (node (lf 9731956871) (lf 1482805) (lf 9003074085041039229092) (lf 3285391)) (node (lf 10268893319) (lf 69823216705591) (lf 69826572574767) (lf 1884262)) (node (lf 125905692598437) (lf 7449747535) (lf 17114816731) (lf 125905692598437)) (node (lf 7315234853) (lf 1794203) (lf 3178789) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaa615485570561 0xa5a158c0bb0245 0x61c146c28d0aa2 0x9c4156429781ba) (w 0x1d06103814c8e7f 0x121a3a1c0bb0509 0xa72240c4810a9e 0x7b4243c301032a)) (q (w 0x17442ff861902ee 0x1c2e485cf0b96 0x155c2ae849c8e8b 0x1d2627b85988e8f) (w 0x10f6223843d06bd 0x40c3a5c56f07c5 0x4f4065814c8e9b 0x3e407f800c8e9f))) (q (q (w 0x183e33f860e8ea3 0x1d4e16282c30d79 0x193a3aac5130459 0xfbc37b47578d12) (w 0x12bc29747598df6 0x1bec1f686f88eb7 0x1d7e2b882ac8ebb 0x1d8635e82bf0da1)) (q (w 0x1d8415e82c70d75 0x1a8c15d86a68d77 0xab235dc6bb0d4a 0x110c1f147618aee) (w 0x1a8c16086a68ec7 0x15e42c847538ea6 0x1d9e17d859a8ecb 0x3d23b4c5570521)))) (q (q (q (w 0x96c0f9476b8bd6 0x87410c829c8edb 0x1dbe06d86c88433 0x175c2f847718dee) (w 0x15442ad85908baf 0x1dce0c9829c8be3 0xd6430e866f0ca9 0x9d4148477583da)) (q (w 0x165a3bcc0cf0eef 0x176c30f4387870e 0x11543a6461f83da 0x17b634285ec8e9b) (w 0xc6a2f9c5db0be5 0x4f4056477b85f6 0xa423bfc2790efb 0x1e0e070878184e2))) (q (q (w 0x7b23c2c44307c1 0x15dc157461d8c3a 0x9c42b282908f0f 0x41407d800c8f13) (w 0x1e2e1a586f881f7 0x323c6c2fb0539 0x1e46068878f818a 0x4e23c9c2470639)) (q (w 0x100c22c479581a2 0x56c0a983930807 0x1e5e2c1855e88b3 0x14141ac87570cf5) (w 0x1e6e2bc85a08f33 0x18643cec6850b9d 0x1e74328479f800e 0x19423cec359000e))))) (q (q (q (q (w 0x176c2ec47a18d0a 0x176e13a80ac8bb3 0x1dda3d1c2770abd 0x5bc0e547778196) (w 0x1e9e13b81f28f4b 0x157a3d4c0dd0f11 0x139c1af457b8af6 0x1eae2a385410716)) (q (w 0x1eb62a382050a7d 0x7ca279c53f09e6 0xb9c18e47af8b02 0x1ece07783d68f63) (w 0x118a3dac4d50b15 0x132c2c447b78756 0x17442e780068f73 0x174611183228b9f))) (q (q (w 0x55a3ddc223064d 0x133438047bd827e 0x17409347bf8dfa 0x1f0e173858c8f83) (w 0x16223e2c61f0d05 0x1e9c15647c786ce 0xf423e4c1b30f4f 0x9c414747cb815e)) (q (w 0x1f3e11783208f9b 0x7b23e8c0bb050d 0x18640f6479f8f3e 0x1afc0d786d28c33) (w 0x194632883588fa7 0x832055c0ab04f9 0xeac348427d80ee 0x172c2e480068fab)))) (q (q (q (w 0x172e09e81568b93 0x1f5e2bf844f0b55 0xd7a3ecc0eb024d 0x9dc16e47db8282) (w 0x1f7e2bc85a28fbb 0x16223f0c33b0905 0x2dc09447e3899a 0x1f9e21383e28fcb)) (q (w 0x25a3f4c077012d 0x3343be47eb84ca 0x1b440d786bc8fdb 0xb6c16c855e8d7b) (w 0x1354175858a85b7 0xd643ab866a8fdf 0x16aa3abc4390cd7 0x89c04447f18b02))) (q (q (w 0x1fd6120831c8fe7 0x262043c08702b1 0x13dc2cb47f78102 0x1fee28b81f28ff3) (w 0x1ff62bb810f07c9 0x16923ffc05d0d21 0xcb424248018892 0x18fe344863e9007)) (q (w 0x64414748058cb6 0xa320f8c1f104e6 0xe5428e480782ce 0x140428187748a3b) (w 0x202e236849c9013 0x11aa406c3b108d5 0x10fc235480f8886 0x4140dc48118762)))))) (q (q (q (q (q (w 0x204e15582ad0446 0x129240ac4cd0b15 0x4ca40bc4f50682 0xa3240cc137003e) (w 0x204116481b81a6 0x207e09f82dc903b 0xf8a410c5710555 0x84146482387d2)) (q (w 0x12cc37f4825803e 0x20a62708590904f 0xf4a415c0430941 0x15642d1482d81b6) (w 0xa3a417c56d094a 0x20b2418c54f0aba 0x1764003482d8ad6 0x20ce0da82ae8bb3))) (q (q (w 0xa4a41ac08102b5 0x1cfa41bc569031a 0x11043a548398aea 0x20f627b852c9077) (w 0x56a41fc4f50b55 0x168a420c2a9044e 0x91434848438f5e 0x11b424d48458e02)) (q (w 0x169428987ae908f 0x1e8432045138b52 0x1334269833506b2 0x1e8625d87008c83) (w 0x212613881010ebd 0x16a2425c5590909 0x6422d3c5a70aa6 0x1fca012c025040e)))) (q (q (q (w 0xb640554207808a 0xb6615c88488157 0x1f822d4c3eb1059 0x15d43e447e18ace) (w 0xe1e21a83868f93 0x1a2eac5d5000d 0x174c00345cd8b9a 0x174e30a81ec800f)) (q (w 0x7b230ac61703d9 0x19341ac41ed8c36 0x186e32783588c2f 0xd62326c65306b1) (w 0x195c1ac464f8caa 0x194e33383ca86b3 0xf2a32ac6690795 0x1a1c30443cb8cca))) (q (q (w 0x174e34385d28c13 0xf2a30bc6870c2d 0x1a2430043cb8d0e 0x195e34486748c03) (w 0x18522e6c6890b99 0x1a2430d46158d12 0x177e34285de8c37 0x180a2f3c6850bcd)) (q (w 0x1a1430646038d0a 0x191e34286468c1b 0x197a329c6850ca5 0x19fc003465f8cfe) (w 0x7b633f81ec800f 0x178a326c67f0c99 0x19bc2f445e38cde 0x17f633785fc8bd3))))) (q (q (q (q (w 0x1922321c66f0c85 0x19bc33046498cde 0x1996337866c8cc3 0x193a2eac66f0ba9) (w 0x18ec303464f8cde 0x17e631d85f88c0f 0x1782309c63b0c25 0x18ec31845e18c76)) (q (w 0x189e31d86268c63 0xa1a31dc7c90551 0x5bc141466782de 0x19b625c86fc8cd3) (w 0x14fa337c5750941 0x1dd233ac4e3076e 0x91c18d467f86ce 0x1a1e25a86fc8d0b))) (q (q (w 0x1a26122805d03a1 0x9cc3e4c029051d 0xf0c3ce41f183e2 0xe9c23247f3878a) (w 0x65c0ce879e9093 0x21362bc85a4832f 0x1f7c26584f50a59 0x64c0e5484f8eca)) (q (w 0x9c43e682ab02ce 0x174c31482f090a3 0x9cc0f8829085e3 0x98412a81f283e3) (w 0x98607385ce84ab 0x13dc429c19b0921 0x72c0b5861c90ab 0x215e180829b05fe)))) (q (q (q (w 0xd6242cc42b0b35 0xd6242dc3a3074e 0x118c2988431099e 0x175442b885910b6) (w 0x16c02b80e70bb2 0x175242bc1290246 0xa7c17f861d0142 0x5ac0b88199032a)) (q (w 0x48408d81d1039e 0x73c14d812490bb 0x2186065800c90bf 0x165a431c59508bd) (w 0x14aa432c45d0a4e 0x10ac2ca864f099e 0x1874432845f0862 0x46c14f886585fe))) (q (q (w 0x1672433c23b0466 0xa8a293c45d0a4e 0xd7a0e2c125038a 0x17bc07b48698106) (w 0x18cc186486b800e 0x9cc40f430d8c2a 0x954437c57d10db 0xa6c0e74871864e)) (q (w 0x15bc4274873824e 0x14bc2ca8462909f 0x21de121831c90eb 0x21e61d183a70fe5) (w 0x21e443dc8630a5d 0x217442f805b00ae 0x21f61e1885a90bb 0x15c43c487f8c3e))))))) (q (q (q (q (q (q (w 0x6643f9488180b6 0x73c42f80191107 0xe8c1d3888103a2 0x1e7a43dc87b110b) (w 0x5ac0b881990166 0x217e0e881cf10be 0x9d4443c10d0159 0x1b4a444c0cb027a)) (q (w 0x1a32445c2b510f6 0x15dc428488d84aa 0xc8443d888f911a 0x6f40af888b03e2) (w 0x15c3f9488b8aca 0x215c42f80b91123 0xe9c1d182ff0602 0x2224006485790ea))) (q (q (w 0x26c04c807f00ea 0xe8442b86991127 0x21cc02888750756 0xc7c0f8825490e7) (w 0x6f442b88730d32 0x222c43a83ab0aca 0x2cc01b886a90e7 0x4a409381cf0172)) (q (w 0x1d403f800c912b 0x2254028809b0132 0x225e43a83a11112 0x6f418f81f1111d) (w 0x225c15a868c863f 0xc7c43a83ab0642 0x21cc2b288750756 0x1c1218fc6f71116)))) (q (q (q (w 0xad442848738b62 0xc7c43948518aee 0x222e08d829e863f 0x1e72447c45d0b35) (w 0x137a44bc171099e 0xf4226fc64f0cee 0x39c44b84df06ce 0x7fc0cc888b024a)) (q (w 0x225e2c381d1039e 0x225c44cc11f053d 0x223c298852f09fa 0x5c4441489790b2) (w 0x2242441c1d1039e 0x3ac2ec489180b6 0x4a409380b90166 0x39c05981229137))) (q (q (w 0x16c02b85d8913b 0x227644e889b113f 0x2274450c85b08c9 0xa7a452c8591147) (w 0x6642ec88a781ce 0x227c0e881cf02e2 0x225c452489f914e 0x229609d82d6912f)) (q (w 0x187c0d382f3000a 0xd642fc86130c62 0x17e60ff8859099e 0x73a318c8510db5) (w 0x133c44881d10bf2 0x13dc27e84ff0c62 0x9fc44785310a5e 0x17e618785650b0e))))) (q (q (q (q (w 0xad4318c1150559 0x48a428c57704e2 0x15c2ec80b30146 0x2164450889500b6) (w 0xc7c051c8970bf2 0xbcc452431f8dee 0x18bc30e85f706ae 0x6542ea80070a12)) (q (w 0x73c0b8819b0332 0x229c2c3827f03a2 0x21ca179c89f0d06 0x217442b431f863e) (w 0x64410183208bef 0x1f3414880290bf3 0xa636b8271056a 0x17de38b81bd0bee))) (q (q (w 0x1c7c2fb88970051 0x1bdc2b281bd063e 0x21bc44640298b62 0x57c1928327056a) (w 0x18be2158460863f 0xe8c42bc8911129 0x21ec18f8875074e 0x12ec37b80290146)) (q (w 0x217615a83248147 0x28c2fb88970dae 0x12ec37b80290aca 0x17de22a884c8147) (w 0x21c4350486f8ade 0x14c4265876510e7 0x21d62b2815f110a 0x21cc447c56f1099)))) (q (q (q (w 0xc7a448c461084e 0x7ac185487590ea 0xeac4484307860e 0x21ca185c87508ca) (w 0xf42427c565109e 0x222c43c8873803a 0x22040e881cf0332 0xe141e1843890eb)) (q (w 0x1cc444f845f0ce2 0x14c429784cb0eca 0x21f221cc56510ea 0x21e62328671913a) (w 0xeac42744398872 0xc2c21c831f08ca 0x14c444284388617 0xc7e2b287650996))) (q (q (w 0xc7c36b82b50f99 0x1d941ba84ef0412 0x147c051830b0e3e 0x12ec01486f70aca) (w 0x28e1ba84ee8053 0x22142d584f50a5d 0x134444c82f28617 0xc2c43a85310a5e)) (q (w 0xbce0b085790b26 0x13d40e788810a5d 0x45415985ab0326 0x115417986d104e2) (w 0x58437486ed0ade 0x19c442b42f38af2 0xc2e23283a3074e 0x12ec37b802905e6)))))) (q (q (q (q (q (w 0xc7e43d889685e7 0x14bc26784fd0fe5 0x4c02b88810a62 0xaca21cc1cb039e) (w 0x45421c84cf8326 0xc7c368857704e2 0x58437486ed0dea 0x1bdc25d82f30616)) (q (w 0x16c443740298052 0xc2e101819085e7 0x11cc23a81710665 0xa62108028863f) (w 0x165a21cc19b0925 0x3941f144ef89fa 0x39443381c48ce3 0x1bfc2b9842707c6))) (q (q (w 0x2154432859b07ee 0x8ec119845b0232 0xbfc43f41c58976 0x66415045278a4e) (w 0x2cc08d85cf109f 0x14ac1b383d10172 0x10ac21885950c9e 0xbfc30e861908be)) (q (w 0x21d61fb83e290af 0xa740cd872b0ae6 0x166c213829f01ca 0x4640e2852710ae) (w 0x12ec11d823308b6 0x149e2d88326838b 0x1b9442285b110e1 0x714121851f0e0a)))) (q (q (q (w 0x215e42886d2838b 0x7160e282430dca 0x1fca43dc2b50641 0x3ac1e8832f0662) (w 0x219c2cd829f0862 0x219611d823310ca 0x2194433c5270e3d 0x1c5c374887b0dae)) (q (w 0x90c11784bb038a 0x1b4a0e2c6f70052 0x90c372822f10f6 0x21ec29386e290cb) (w 0x21f631788a28a4f 0x91438285b11121 0x219412186e510fa 0x21960e286f70052))) (q (q (w 0x21ee117887b0dad 0x8bc43d887d10cd 0xa443282430dd2 0x982014c1c50dee) (w 0x98615081c581d6 0xa2432c4f70a55 0x18a417640298842 0x163416a88678ba6)) (q (w 0x7b431b487b853e 0xb5443fc30910fb 0x22163f187029103 0x1874448c2d50b31) (w 0x1bf244ac64f0eae 0xa60148885910a 0x166244bc56f0b55 0x167244cc213042a))))) (q (q (q (q (w 0x1d9244fc213042a 0xf0c30b48a38b62 0xd941be84dd0ce6 0x149a452c46508c2) (w 0x198c44e86170c5e 0x149e11783af0cb2 0x4a232cc5bb111d 0xcbc293805d079e)) (q (w 0x186c32d452786fa 0xa5413882ce8cc7 0x16b444748a9851a 0x22b62da83269157) (w 0x1c0434885bb10e1 0x195c311487182be 0x7ec1b2824d09ba 0x58443886e4915f))) (q (q (w 0x19cc26e48718e06 0x7ec1b286178c2e 0x119429384729163 0x18bc382452788c2) (w 0xdf426588b11146 0x1594293846508c2 0x228e0fd88a48a4f 0x198c31788ab0e09)) (q (w 0x149c3728241075e 0xdf41978701084e 0x228c239846508c2 0x149e01488710e06) (w 0xc9a438c4210e1d 0x8bc43888a38b76 0x21c421086e690e3 0x174c310487182c2)))) (q (q (q (w 0x1c0a458c24d114b 0x21c6293802910e2 0x11ca459c663075d 0x226445788b306c6) (w 0x7ec26e48af861e 0xccc2ec864489bb 0x5c43ce46458036 0x3ac30b864508f2)) (q (w 0xad41484479813e 0x10ac23c461784e2 0x17242f280c288f3 0x19162d6879a8187) (w 0x18fc32b84dd063d 0x22ca18fc3af0cb6 0xdf445744dd86fa 0x11e4369463f8856))) (q (q (w 0x8e41d48129024e 0xdf4428863f00ba 0x11e61be831e8473 0xd8c31fc36508e5) (w 0x1c1223cc479115f 0x11e404588450cb2 0x118421384650472 0x8e612086e48117)) (q (w 0x22c11c88af063d 0x11841be85270052 0x22e381887108ca 0x135c126862706b1) (w 0x10c42c4889903f2 0x1b7a18fc58d0856 0xc8415a86e3115a 0xa8a23cc1610dca)))))))) (q (q (q (q (q (q (q (w 0x21ec293c2130422 0x188c108824c8c4f 0xcc423885cd039a 0x46c07380eb07a2) (w 0x16240fd8627023e 0x9fc18f862788f2 0x19660af8161045e 0x135c438c3f90ead)) (q (w 0x22ce109829c90f7 0x163444088a70795 0xf2e0fd824d0c42 0x188610982110539) (w 0x162443d83570796 0x57c32c831f08f2 0x119232cc22f02c2 0x162426b842b09ba))) (q (q (w 0x2254249850489bb 0x2cc07b80370072 0x137402e8129024e 0x17bc2c681f91132) (w 0x10ac32786810c9a 0x11941be858909ae 0x11941be8359113a 0x3de2c484d70856)) (q (w 0x7e444c82e10ee9 0x1936326865489bb 0x1740948127013e 0x135c07b84dd063e) (w 0xa42c6842b0b12 0xeba07bc46506fa 0x1894330858909ae 0x7e42c7431f849a)))) (q (q (q (w 0xeba43dc4d909bb 0x1634176862d0cbe 0x135c19784728c5b 0x187433083ae88e7) (w 0x2256170858c8cbf 0x11941be887b063d 0xdf413f862c863f 0x135c2c4462d88ca)) (q (w 0xc7c0f5862c913b 0x7ae32c889d10f6 0x119444e837d0cbd 0x20141d7431f912a) (w 0x7ac118831e8c5b 0x1c020f5c65910f6 0x7ac11c8705115a 0x8bc014865901ee))) (q (q (w 0xb5445840f78116 0x7ae2c6859b113e 0x189a11cc4550de9 0x57c0b0822f04fe) (w 0xebc1ab83ca863f 0x9342c486250cc2 0x57c0b0862110f6 0x7ac18f8479113a)) (q (w 0x118422f816102be 0xa4045887b01ee 0xe4249408b845e 0x854108849081ef) (w 0x936285873483d7 0xc7e02d80b90251 0xcbe1e8832f0fe5 0xf2e1c08385091d))))) (q (q (q (q (w 0x1bd207bc03701ed 0xcca310c6f310de 0x115439e433386c6 0x196628585468c4f) (w 0x197e2bb81150565 0xdfc2cb480584e2 0x227e17b859a90f7 0x22d62d685b10de1)) (q (w 0x22d437a85bb0e75 0x1bcc2da873c916b 0x169a45ac8b50e72 0x115438248b78a16) (w 0x15bc2d685f69173 0x22ee17a86188bef 0x21ee218887b08c5 0xc6245ec2ff0b35))) (q (q (w 0x115437148bf85ee 0x230e04f80c29183 0x1bf2462c02d0019 0x15c3ec408b8116) (w 0x231e00c81cc8fb3 0x171a26ec1fb09b9 0x23262d285ab0a16 0x742465c20108e9)) (q (w 0x230a466c17100b6 0x73c0938129006e 0x58437248cf919a 0x234e136832691a3) (w 0x9fc46748d58b76 0x235e21383e0919f 0xebc05985cf0cb9 0x197602b805d065e)))) (q (q (q (w 0x235e072834111ad 0x49c0e780370fe5 0x22bc1be831f0cba 0x22c014846508c2) (w 0x22be218859a8cbb 0x22bc23c88051119 0x64c16982d5053e 0x11c431581cb05da)) (q (w 0x16242c685cf0402 0x47c19783d1078a 0x58413f80570242 0x217a197c8cd02be) (w 0x220c2c688af05aa 0x9b40ca88ad0e0a 0x11cc380869110ae 0x18b2197c32f039e))) (q (q (w 0x186a199c33306c6 0xdf41d7865b07f2 0xdf402e83330c7e 0x119423088cf119a) (w 0x1e6a199c08b0052 0x197419944798a22 0x18b612c81f28667 0x25a31fc8d10665)) (q (w 0x114c1da81550292 0x196e089807f06be 0x197604183b5012d 0x196c006807506be) (w 0x107c207826d0cb7 0x57c34887011112 0x57c19786f6900b 0x1044444865a865f)))))) (q (q (q (q (q (w 0x1a44381826d0846 0x57c402832f0e02 0x14341a5839e865f 0xe7e2298083076a) (w 0xa4199832f0c7d 0x44c00640298116 0xa601486fc8117 0xc9a197c3650b11)) (q (w 0xcce2da851304c6 0x18fe327867709b5 0xa232dc6830a09 0x22fa014c6f90cda) (w 0x8dc30e480585c2 0xbf418d48578462 0x143c0d9849c90bf 0x2236210871c9107))) (q (q (w 0x185a45fc45706bd 0xc0443348cd81c2 0x15642d548cf85fe 0x227e44f877491a3) (w 0x210a46cc5b50a25 0x210e2da826304ae 0x124a466c56b1199 0x66c25688530706)) (q (w 0x2376325834691b7 0xcfa46fc075012d 0x33c470c3d306de 0x15f42c840098012) (w 0x10c4215864e91c7 0x10c4215865091cb 0x23a627a859c91cf 0x23ae226845306bd)))) (q (q (q (w 0x1d7a476c4ad0871 0xea423248ef822a 0x98c12b81f291e3 0x23ce2ad829284af) (w 0x23d6072834107cd 0xa7a47bc2e90639 0x1f2414848f985f6 0x13ce28884f28f93)) (q (w 0x23ee12c8081012d 0x24a47ec0e10521 0xadc36d48ff80fe 0x149c18d46c58d8a) (w 0x240607082948a4f 0x118a481c1eb0635 0xec1a343cb8796 0xcd43218676920b))) (q (q (w 0x68414e464389b6 0x68c150467785f2 0x18642ea81c5120f 0xdec24749098c3a) (w 0xf2e1e5890b86fe 0xf7a11ec23d0639 0x2e41e8490d8896 0xb9c2c5490f8662)) (q (w 0x244e1ca83549223 0x2456209840706bd 0x12c1c983dd06a5 0x174c33984da922f) (w 0x246e17d83189233 0x322dec5bd0649 0x15d4419491d827a 0x247e2db83249067))))) (q (q (q (q (w 0x210e2b6850b1085 0x1d8a490c04306a9 0x20aa3b1c3ed0206 0x138c240482b8082) (w 0x24962dd83249247 0x1192493c0630019 0x1a400649298756 0x896112826e9257)) (q (w 0x4e2137c1a10921 0x20ba496c133007e 0x18f419a482f922e 0x1dc04d43358b92) (w 0x20f6257883c8c7b 0x11fa48bc56b0521 0x11fa497c4e50312 0x1a4097493188da))) (q (q (w 0x444006493381a2 0x6e249bc10b126b 0xe1c1c449398092 0xe2612a8320870f) (w 0x11d249dc16708e9 0x37443044a98952 0x24f626e831c90c3 0xb9c40a493f85d2)) (q (w 0xa4413a88c49283 0x5840914943851a 0x15b428585a0928b 0x1d361f5874c928f) (w 0x252628884450b4d 0x12924a5c57307c9 0x115c2d3494d8a2a 0x180c0bb494f8a22)))) (q (q (q (w 0xf8c1c983e492a3 0x25560b0846092a7 0xc6a4abc36f07a5 0x12c1f149598482) (w 0xd341f0495b87be 0x1d0a4afc11312bb 0x44c1f3496185ce 0x2596270847e92c7)) (q (w 0x1eda4b3c42f0ecd 0xd341f3496982be 0x25b62a9895a92d7 0x176a4b7c05d0251) (w 0x238a4b8c0fd018e 0x41c4ae48e389c2 0x4c24b9c43f12bb 0x20a24bac0e500a2))) (q (q (w 0xbec18b48298ac2 0x1ed617487b492ef 0xa0a4bcc2430a5d 0x1e404d497b85ce) (w 0x15e4414497d8776 0x26062f3862a92ff 0x151a263c1bd098d 0x40c09849838a22)) (q (w 0x261e0b18684930b 0xaca4c4c44d07c5 0x15c42d5498b8aee 0x8c0158134931b) (w 0x263e2bb83e2826b 0x264613885690525 0xaca23cc44508f1 0x50c16e49938ae2))))))) (q (q (q (q (q (q (w 0xadc0c189908287 0x265e1738318932b 0x16cc1ad83b109e5 0x7cc3d7886c89e7) (w 0x266e13282591333 0x1db24cec57307c5 0x15d4155476d849e 0x26862b6849a933f)) (q (w 0x1dd23d1c5750f45 0x63a4d1c2ff0602 0x33c2ed49a5805a 0x26a6077829e934f) (w 0x1632486c56f1219 0xfc409949ab85d6 0x26be2768484935b 0x180c079884f02ed))) (q (q (w 0x26c630e86190baa 0x8ae115839d0a35 0x150a4d9c42f0b35 0x6cc40549b586d2) (w 0x142c2b687de9017 0xeac0b184648fbf 0x26e617d8748936f 0x165a4ddc3710679)) (q (w 0x46c1eb49bd885e 0x1842f0885a937f 0x255621789548bc3 0x207a405c5751015) (w 0x205c2cb49c184ee 0xaac072855d07ae 0xc7240bc5750552 0x40c09949c382c2)))) (q (q (q (w 0x271e016833c938b 0x157a4e4c2bd0649 0x1f7a4e5c1410b0a 0x12ac24847df8b5a) (w 0x273e25580f6939b 0x25fa471c56111c5 0x12ac23a497f8b5a 0x262b5800893a3)) (q (w 0xc9247ec56b11f9 0x15b446449d38b6a 0x127c2aa84a29193 0x128e2568852893f) (w 0x275625984b90e55 0x1afa4ebc16f08ed 0x1ffc35449d9904e 0x277608a86d093b7))) (q (q (w 0x1e7a4ebc4ab13ad 0x84c16a809f01ee 0xa840e582870506 0xa0a4efc19b053a) (w 0x66c4ef81cb03f2 0x277c008828693bf 0x5bc0cd84ad039a 0x5d60ba828693bf)) (q (w 0x6760ce80570399 0xa824f0c5af0f35 0xdbc4e349e38336 0x27962b8884c938f) (w 0x12424f3c2d50539 0x11ec19f49e9842a 0x492016c957005a 0x105c1af447b81de))))) (q (q (q (q (w 0x3f400644098812 0xd0c3ce4417820e 0x27ae07882a08f3b 0x27b62e485e5017d) (w 0x5e24f7c1f702f1 0x3bc15049f18bfe 0x27d61f7813893e7 0x16aa4fbc6870e01)) (q (w 0x93c19049f98a2e 0x3fc09749fb8586 0x9cc4fd81f293fb 0xb0c146817b0522) (w 0x324fdc56b01b6 0x1fec25249ff81f2 0xeac38047fb8ada 0x15bc22083e69403))) (q (q (w 0x14bc0fd84de9407 0xfe432a4a058a56 0x281e174858c8cab 0x3d211ec15d0479) (w 0x282614f829d006e 0x282e01f804307c1 0xd7a506c4330b2d 0x2792507c3b90766)) (q (w 0x18440d249e58b5e 0x17242ee46118baa 0x5dc2ea86049423 0x2856208835e9427) (w 0xbd442b4a178846 0xa7250cc319063a 0x1cfa50dc1a10602 0x282c0984a1d8572)))) (q (q (q (w 0xd541f04a0b820e 0x645094a1f933a 0xa72509c283050a 0x1dd4510c5990436) (w 0x5cc1414a239346 0x289e15b87cc944b 0x19424f6c09f13d9 0x1412514c42d0852)) (q (w 0xae441b4215842a 0x157416e4a2b81ae 0x12f424e42dd8ab2 0x24b44a1882c945b) (w 0x126a416c56b01b6 0xd224a1c49d009a 0x258a1a4c6510c8e 0x66c14e496386a2))) (q (q (w 0x28c60cd81ce945f 0x492494c15f1251 0x198c1d64a338176 0x198e26a8774875b) (w 0x24e615589390559 0xa124fac0d913e9 0x15b42d14a3585c6 0x11fc4d2847c946f)) (q (w 0x28e607788f8934b 0xaaa512c2e51449 0x7f44654a3b84e2 0x28f6081812e9197) (w 0x187a51fc1150551 0x1e32520c2df05ca 0xba43ba4a438336 0x1dae2e6876a948b)))))) (q (q (q (q (q (w 0x124a02fca1100bd 0x58418d4a11868a 0x29263018618948f 0x292e2a58557051d) (w 0x29361f289210261 0x1dd2527c7c50a0d 0x5bc2544a5189f6 0x40c4ce4a53899a)) (q (w 0x295e023835494ab 0x2dc52cc0b11211 0x29760e2861894b7 0x165a3d9c42f0f65) (w 0x175252fc4310a02 0x42c3f64a61939e 0xcc423b47ed84f2 0xbdc2cc417182e2))) (q (q (w 0x11de29185988663 0x173a531c217039d 0xc5a532c6190332 0x3b42ec4a678486) (w 0xb8c2c54a6981d2 0x29b615b873e94d7 0xcaa4cbc161132d 0xcc150432b8576)) (q (w 0x182a538c0ef14df 0x134c2c44a738c2a 0x208e08a882294eb 0x208a539ca730349) (w 0xbdc30e48238aee 0x18a41774a7785fa 0x10a43ba4a798ba6 0x29f607985ce94f7)))) (q (q (q (w 0x284253fc3f1026d 0x87c2484a118346 0x11544644a81842e 0xa740df82829507) (w 0x1c2f74a85862e 0x80429840079412 0x25660b189588bdf 0x173a543c04307cd)) (q (w 0x3b40924a89817a 0xdf42974a8b80ae 0x5743424a8d870a 0x279622489e48d0b) (w 0x2132547c01d03a1 0x89c0dc4a918b5e 0x11244c9815b008a 0x89e1c18596808b))) (q (q (w 0x162a549c5b30b4d 0x8440d34a9589b2 0xd7a108c1cd03a2 0x2a662058a978832) (w 0x264a54dc0570249 0x2a7636886f504e2 0x73a54fc2fb0b31 0x54a4f7c1cd13de)) (q (w 0xba454a4aa1827e 0x2a9615c88389547 0x2a9e06982b90f11 0x1b6224fc8e9093d) (w 0xae43c048e985b2 0x2aae0bc81ca9553 0xaa2556c2e10b15 0x545474aaf857a))))) (q (q (q (q (w 0x2ac615e82ac951f 0x231a559c1b50941 0x640e848c78022 0x18c0274ab58022) (w 0x106c36c4ab780fe 0x185e2b486169573 0x2aee0b482e50511 0x12123a2c1690e89)) (q (w 0x5bc3a24abd89d6 0x13e03f804e8e8b 0x268255fc2d50b35 0x2b0625e850b08da) (w 0x2ac2561c3b706bd 0x8cc30c4ab18ae2 0x106c37d423b8476 0x2b1e1718282958b))) (q (q (w 0x2f4564c16d050d 0x1f610e807c9597 0xa3210ec42306bd 0xe742d54acd8586) (w 0x16fc4e4439d82b6 0xd641b38530959f 0x65c2484ad190b6 0x64c02881ce95a7)) (q (w 0x2b5e2858a3695ab 0x15b4236850b1459 0x2b660cd8494945b 0x1bd2474c8e90d5d) (w 0x11f256dc6a705b2 0x3c414f4add897a 0x2b86161832495bf 0x2b72571c2430a61)))) (q (q (q (w 0x7fc0bc4add88da 0x2b862db8ae095cb 0xc9256dcadb0da1 0x23a43944ae78b7e) (w 0x44415446cb8d96 0x2ba617c861c91d3 0x201e266880708e9 0xdc575c031039d)) (q (w 0x86c10b859895db 0xcae134832a95df 0xc82578c2c70d7d 0x152c3b44af38eda) (w 0xbe03a802e8ed3 0x2bd616f82e50c39 0x56a57bc10b0019 0x15b44fc4af98456))) (q (q (w 0x2bee170831893f3 0x49a57ec0810125 0x4fc0f94aff80a6 0x2c0e2ff81769603) (w 0x289e2b48183144d 0x2bca582c2bb0649 0x154440f4af3827e 0x2c2622788be960f)) (q (w 0xc6a585c4fb0a5d 0x692586c2f9046a 0x27ac56f8b0f842e 0xddc133807a9623) (w 0x604579814d0642 0x27f21bbc28d02f6 0x2e42ec49fd80ce 0x7dc18e4af38166))))))))) (q (q (q (q (q (q (q (q (w 0x2c5627f85989627 0xc0a58bc7bd03e5 0x5da58cc6150c66 0xb1c4d64b1b83fa) (w 0x2c7e12b8326963b 0x219a28ec51d0939 0x109c41f4b218402 0x2c8e287849c907f)) (q (w 0x26ea592c5cf1451 0xae241847f0056 0x198a137c4fb04dd 0xdfc296466389a6) (w 0x14642d549bb8a62 0x14542b689e08a33 0x56c11585aa93c3 0x2ca60b183ae964f))) (q (q (w 0xa820ddc2230375 0x85c4404b2b8326 0x26a4597c2a1165b 0x1e4e0ae87929663) (w 0x1e7a3cec3450f39 0x29240bb479f8346 0x2ba617a8ae89667 0x29e202cc05914d1)) (q (w 0xd142474b3583fa 0x1d160b68744966f 0x2132023c04706a5 0x21362bc85a30732) (w 0x1f0259cc5cf0475 0x57c4b747c182be 0xaac2e8893892df 0x24e611482a88ba3)))) (q (q (q (w 0x12f423e89c708fd 0x271e236856109c2 0x1b0e36184b90e41 0x1afa4b2c56112c9) (w 0x12e43584b3b8f42 0x4fc2be87dc967b 0x128628e84a08fbb 0x14763e88b1b0e85)) (q (w 0x1fda471c8e304ad 0x12b423a425984b2 0x2c6e11185428fef 0x532498c4bd1261) (w 0xe94231420b8416 0x2d060808136967f 0x49a5a1c5d515e9 0x6cc1594b4580ae))) (q (q (w 0x2d2611a8af4968f 0x2942405c5171015 0x2be44c644f989f2 0x5a41414a518202) (w 0x2d2e2ba8b4695f3 0x11e2515c2711455 0x115c04344798b5e 0x20062db8800810f)) (q (w 0x28c2441c5751105 0x15cc1f34a318966 0x29562218a54969b 0x27a21bbc2c106ed) (w 0x1458849e98342 0x1dde2b287769623 0x201a52ac3ed14a9 0x34c3b44807896a))))) (q (q (q (q (w 0x249e0348926969f 0x154e2a9855b0565 0x2c5a5a8c2010a59 0x6641a44835906a) (w 0xd261ba87648333 0x14225a9c4b10395 0x5040ab4b558f8a 0x146622b851896af)) (q (w 0xcf2351cb3d0d45 0x15741564b3d86d2 0x12ac37f4b598aaa 0x1e26430878896b7) (w 0x20a25aecb5b0df9 0x12bc37f4b5f8ab2 0xcc0d34b618e02 0x103420e835e834f))) (q (q (w 0x2d96009828696c7 0x217a5b3c3c10ded 0x2d2418d4b698462 0x1c225a4ca770632) (w 0x5b41084b6b8836 0x2db62108b668423 0x5040a78a0f0129 0x2dbe041815a941f)) (q (w 0xe3404c4b71888e 0x29da5b9c08302b6 0x10843844b75847e 0x2de621086f696ef) (w 0xa12507c075141d 0x2dd418e4b7b95ea 0x7a457a4b758632 0x13a0f4cb4916ea)))) (q (q (q (w 0xf243084b4980ca 0x7f416a8a7296eb 0x11ec142821714e2 0x3bc14389a90542) (w 0x336066800c96fb 0x26a4150830116e9 0x2c4c1444b7581de 0x2c040ac4b1385ca)) (q (w 0x2c061c7838d045a 0xa8401dc03b07ad 0xcdc1af4b7f81e6 0x2e0e0b083189703) (w 0x26c25a2c0ed1689 0x2dd24d8c16f02d2 0xee07782a10076 0xc7418c82f710ad))) (q (q (w 0x17242f280c096eb 0x2e1400c8282970b 0x2e261e48b84970f 0x36606480d90019) (w 0x213a5c5c07f0129 0xb1c4fe484f81e6 0x196e30f865a858f 0x56a4fecb870509)) (q (w 0x132c401446788ce 0x2e1e2b089309007 0x1d525c6c1010551 0x3bc4f147558102) (w 0x54c201815a971f 0x2742201c08116e6 0x253c1af4b7382ce 0x2e4e206835e9723)))))) (q (q (q (q (q (w 0x278221dc43b128d 0xbfc30e49e1888a 0x128c46d8506972b 0x280434e44a38cf6) (w 0x19ee0da899e8a0f 0x4ba34ec2c31059 0x16c534482d80c6 0x280602d87e491b7)) (q (w 0x117a534c3b506bd 0x1412594c4611652 0x14162cd8597043e 0x2dba5cbc42f0ff1) (w 0x1aa25ccc35f1612 0x13dc5064b9b82c2 0x2e7e4b386e4973b 0x29ca53ec0f114f9))) (q (q (w 0xa7c15082f905ea 0x2e8e2ac84a49743 0x2e9605b80b10bb1 0x2e9e1b6836908f9) (w 0x325d4c1110565 0x32640c81330192 0xd16076834507ad 0x2ea2070c0e10d91)) (q (w 0x15d451d4ba9836a 0x2e1251dc1af056e 0x22941254bab813e 0x146e1ca851a975b) (w 0x154c1f382290932 0x8a62b885a50b4e 0x7ca1ffc3ff0849 0x1604441849b0f56)))) (q (q (q (w 0x210c51b85590afe 0x123a3d5c5b50a16 0x58c3fa48438966 0x143628688468feb) (w 0x136a423c19514c9 0x9940f9488386ce 0x133425b852c946f 0x2dc4238260896f)) (q (w 0xf40444a658162 0x4ac0ab81530736 0x2262a68b06807b 0x127424d804d036d) (w 0x2ebe4ad8354960f 0x1be25d8c56f1001 0x40c09b4bb38782 0x10c427e859c976b))) (q (q (w 0x14541a589a0976f 0x49c00881229343 0x2eee0d189f29773 0x2ef649f88950c31) (w 0x2a462b784411521 0x136560804d1459 0x1fca57cc2eb15f1 0x4a41e88031002a)) (q (w 0xd42494bbf8246 0xd64e781270066 0x273e2c688951489 0x2b613c810f0159) (w 0x1b52522c55707bd 0x2f0e36b8bc18782 0x2a925e2c3c10dd1 0x1dc41484aa58202))))) (q (q (q (q (w 0x9dc12b477184fe 0x2f261738284978f 0xd7a5bbc3c116ed 0x7ec0e54bcb8896) (w 0xc5a0b5c16b0fee 0x13845c34bcd85ce 0x19ae3358436970f 0x121225bc243096d)) (q (w 0x2f400344e989d2 0xe5c1f34007816a 0xa7a5e7c15b0ade 0x2d45444bd181ca) (w 0xd561c583549513 0x1662124c8a50491 0x24142474bd385fe 0x4544c949058922))) (q (q (w 0x2f5e08a883497ab 0x1e161f681030f09 0x17525ecc45507cd 0x2412059c0b30172) (w 0x241632886478c8e 0x22a25edc0770299 0x9c441b818d056a 0xb6c4d34837932a)) (q (w 0x269e54684ee932b 0x240a06dc0db122d 0xd2c28649039502 0xb601683d28a1b) (w 0x245e04d83910125 0x2f32546c24316a5 0x4340454b538486 0x2f36210873c8117)))) (q (q (q (w 0xf941fd83931701 0xf825eec573133a 0xd7a5efc3950732 0x2f8620f840f122e) (w 0x2f8e20f840f06bd 0x293a5f2c0d50d71 0x124e249848f0436 0x293e10081fb0639)) (q (w 0x22925f3c2e3108d 0x92a452c24b05ea 0x175431180ed15fe 0xc64109861d0c2a) (w 0xdf41d740ed863a 0xa7a1d7c46508c2 0x95c2e04623965e 0x2f361738bcc965f))) (q (q (w 0x13a017c33b005d 0x1fc22c84030446 0x7e40fb82888807 0x287e2218a1e97d3) (w 0x119232cc5b30cb1 0x3f41f24beb865e 0x2fbe1aa83e097db 0x123e247834107c9)) (q (w 0x241642483cb1209 0x2672323c6470c31 0xe5c52b4bf18116 0x20f40fb84a894af) (w 0x115419944a989a2 0xc8e5e3832289a3 0x272a1ddc3bb06bd 0x15bc26849cb85b6))))))) (q (q (q (q (q (q (w 0x2fce09f814c89a3 0x29c1f184010abd 0x2a42af40a7814a 0x29c1e983fd17ba) (w 0x29e23685730ace 0x2b72054c5730a19 0x2ebc48643fd89c6 0x4542bb83e68803)) (q (w 0x2b0402683528a1b 0xf1442382a0921b 0x233e17d88ce975f 0x238a07bc0f7120d) (w 0x15bc42648e38b76 0x16c42b785a4909b 0x21362d8884c920f 0x2412153c2a707cd))) (q (q (w 0x15bc32249058c5e 0x2a2322c51108a2 0x2e43f940a9897a 0xfe4050864c8173) (w 0x1fce2b788d88c9b 0x246a46cc3511295 0x43c157491b82c2 0x3324a5c57704f2)) (q (w 0xba418140cd81be 0x165c10f8abf0eea 0xc0e32786390b36 0x1d446f88fb146d) (w 0x23ee2bf85a48c73 0x25aa45bc5b5116d 0xbec4ac496b8226 0xf641ed85aa946f)))) (q (q (q (w 0x9c1b9833c87b3 0x1b2406986a8804f 0x254c49083e486e7 0x1f9405b8b6487b7) (w 0x1f96550825487cb 0xf8a490c20702a5 0xa942ed4aa1822a 0xd4a152c2710522)) (q (w 0x12741598395021e 0x11b4138800b0cde 0xa2c015400b8aea 0xa9406780a51072) (w 0x11b42ba82db0016 0x32c14a400b8ad2 0x9c40d981f30312 0xaca145c00b0ad2))) (q (q (w 0x15d41458271014a 0xa960c482948517 0x42c5a543538ad2 0x2c145835303e6) (w 0xac14a400b84e2 0x12c159428b831a 0x15d41cac1b50cde 0x2c006827108da)) (q (w 0x15a4138846d0516 0x176e2b4892e8517 0x340c687e10019 0x2c138846d072a) (w 0x2aca005c5750516 0x1c02145c57506a2 0x13a21cac00b097a 0x15a40c6835f0672))))) (q (q (q (q (w 0x9c4087898a89d3 0x63406e82948cdf 0x9c4337892f801a 0xd4400584970ad2) (w 0x252e4a5800c8cdf 0x19be37b866f1765 0x2bda4c5cbb30ded 0x9c40c682b30096)) (q (w 0x125c2b482711202 0x12e33785750016 0x9c42ba8b4703e5 0x9c44ca82a5092f) (w 0x11b42ba8569019e 0x15d45d442a58216 0x15a40c489ae8cdf 0x2656138866e9203))) (q (q (w 0x20da4d7c1051065 0x265400680e31456 0x19ea152c2a50ad2 0x20e233dc271056a) (w 0x1f240064837856a 0x185c33d8837014a 0x2962b48271056a 0x161230bc1171065)) (q (w 0xfdc16d84051406 0x2b63fe80ad0abe 0x28ac15c89af0019 0x133c0e542db84e2) (w 0x129c138857502ce 0x15a413882950016 0xf0437c8243022a 0x43c55480ac880b)))) (q (q (q (w 0x43e2028394815b 0x9c423685750159 0x2b6152804b0ad2 0xace00681b50565) (w 0x9c42ba8295031a 0x12fc36080ad0ad2 0x1b0408a800b0782 0x2c25f83c1021e)) (q (w 0xaca005c2a50dee 0x9c42ba80cb01ba 0x43e06382da815b 0x1be2005c0ad0015) (w 0x2b637b83c1022a 0x1b92005c2a50016 0x1e02005c00b014a 0x1ab2052c2b9021e))) (q (q (w 0x2b2087c6ab0782 0x15a405240ad854a 0xd7c1b78900814b 0xfdc2be843f092e) (w 0x15ec3fe855f07ce 0xa9405680a51316 0x9c42b4800b0096 0xaca16dc57508da)) (q (w 0x2c056857b09d2 0x15d423682710ad2 0x62455e400b85b6 0x10fc1f342b38ad2) (w 0x12c15280ad1316 0x24ba1cac00b0aea 0xfdc5ef84a5036a 0x2944c5800b072a)))))) (q (q (q (q (q (w 0x15a402582a5015a 0xb6c2ba846d04e2 0x12e15e83208017 0x2962b38b8108f9) (w 0x6d42ba834f1299 0x6d616a8b20815b 0x20b2152c2c30641 0x2c3c15042db81fe)) (q (w 0x2e41e8434f853e 0x85444c87c48173 0xc5c0fd858a872b 0x87c2cb440585d2) (w 0x4fc0ac443f8b36 0x133e2da894e892f 0x208a274c56b0ef1 0x4543b0455f8886))) (q (q (w 0xcae2d8832a8af7 0x2f3a2c2c5710f55 0x37c017467b88ae 0x37e256816a805f) (w 0x149a0b5c0b1050d 0x254c52644ad85f2 0xe461c88b008a4f 0xd2247c577091d)) (q (w 0x2ec36740358956 0x88c58346c18d6e 0x10ea3b0c543093a 0x127221dc5b30afe) (w 0x15b42ac87af0446 0x2e00586c88447 0x1622162c2c50d91 0xf0438547798cc6)))) (q (q (q (w 0x1f160fb84748f57 0x72a3fecbc50dcd 0x41c00648239166 0x20ce16a829e905b) (w 0x1d8241bc0d71599 0x15cc0c68183167a 0x12f456e893108da 0xdac40747618ad2)) (q (w 0x4dc0218a1e86d7 0x20e6081878507da 0x22ce1e084210e19 0x1c62497c3f90cd5) (w 0xe0411348b39166 0xdfc1be8596844f 0x85c10f84948703 0x253e2278b56929b))) (q (q (w 0x26560ae82470ef5 0x165a4d7c5170f5d 0xfd4470448d891a 0x15fc22785a4943f) (w 0x293622b8402889f 0x1e1a479c54d11e5 0x3f441d478784e2 0x28b439a483b87da)) (q (w 0x2d0a554c1930336 0x90c10a4ab387ca 0x3ac0e286110cfa 0x341a883e68cfb) (w 0x22bc213867d001e 0x22244f388bd0662 0x7e417d88a705e2 0x1b3c07287350ae6))))) (q (q (q (q (w 0x1c7447c80eb1566 0x226417d88a71236 0x19f651c81610ef6 0x184c34188a10429) (w 0x279c19888af034a 0x2acc0fc885905e2 0x1dec44c88f901d6 0x58448d82fb114e)) (q (w 0x1de41ca46cf8912 0xe562cc82e1115e 0x216444c84890d9e 0x5843bd81f905f6) (w 0x22641ca46cf9236 0xe560fc82fb10b2 0x91c1a68b490d35 0x1a0c1b0821506be))) (q (q (w 0x182c309800d0c36 0x64c30881a5001e 0x10444f38331115e 0x22241ca867d05e2) (w 0x28e438c86cd0d8e 0x2acc07281f910b2 0x1dec44c88f901d6 0x58448d82fb114e)) (q (w 0x17cc50442478d9e 0xf0c1e283591346 0x48c46d81288663 0xe5611b88f6869b) (w 0x182e23084291141 0x136626c88cb0b15 0x14ba309c42f087d 0x168230dc45f107e)))) (q (q (q (w 0x584232467d88aa 0x18b6132862c8d8f 0xd6e1ad835d0849 0x109633c84db0b11) (w 0x6d62c481b50b19 0x3226dc0770fd5 0x1ebc3d146799056 0x45411446cd83e6)) (q (w 0xf9c24c85aa8453 0x1b3e2bc85c68933 0x2c7a38ec32f08bd 0x1ebc4c647a38b76) (w 0x20fe17c85d28fd7 0x150a465c4cf1219 0x10ac33148db89c6 0x14bc0fd824891ef))) (q (q (w 0x3ec39f42498a56 0x654411452b9456 0x2036222880c9047 0x246e36482c313a5) (w 0x7324e9c7df0e31 0x39c4844a2b823a 0x1fee1a887fa9567 0x2af623684bd0bb5)) (q (w 0xb22549c50b1525 0x2afe098813300de 0x30456f82f91175 0x5dc30286030bd2) (w 0x2dfc5c445e98032 0xd7c526800c8c0b 0x4fc0a0813d03e6 0x1dc3a8815302b6)))))))) (q (q (q (q (q (q (q (w 0x259c39848bb80f2 0x1fb449a4a4d8db6 0x22fe20788be926b 0x23ac0a4808b02a9) (w 0x22e040807500f2 0x293256fc9670db5 0x1c840aa8087126a 0x103c20a814906be)) (q (w 0x1c5c040807500f2 0x28e436d40878116 0x100c45d89350d62 0x1cc438b808100ea) (w 0x244020881c8807 0x10f445f808b0806 0x1e4207835f0732 0x1fb456f4091810e))) (q (q (w 0x1cc43908091001a 0x1c5c04388bf087a 0x21e03a80790116 0x2b7a045c45702b1) (w 0x23ac38b8153126a 0x1c840458731092e 0x21c0f9813f082a 0xd7c041807500ee)) (q (w 0x287a043c079081e 0x4fc04481530ea2 0x1d444f986b08113 0x1fb409e86db02a6) (w 0x8b40c98041001a 0x2240f982550132 0x23ac1cc838d0e2e 0xd7c0418075087a)))) (q (q (q (w 0x21c3768079081e 0xe4404c408980ee 0x4f4006803f0092 0x125c0ac815b04aa) (w 0x20c04386ed0112 0x1e403b840f06be 0x1eac024c14b00ea 0x21e03c88eb0e2e)) (q (w 0x342c1827b103d 0x20403f835f03e6 0x1d403c80770106 0x44c1e087168113) (w 0x5640ad813d001a 0x12438580750112 0x41c46c4049810e 0x2263248346810f))) (q (q (w 0xf42045c44b11f5 0x28ac14340919106 0xbfc07380eb0e8a 0x52e0cd829d13c6) (w 0x26ac2cd871d1345 0x6844f4822084f7 0x86618082190a06 0x1632110c3e50389)) (q (w 0x85c59a438d85c6 0xe46150829f1066 0x16aa1ccc3670c85 0x11c432144039746) (w 0xa1c2c483d1003a 0xa8410b879e887b 0xb1c4ff4497853e 0x160e5668181163a))))) (q (q (q (q (w 0x199c0b687c70c85 0x26ac2c4828707a2 0x55c1cd81528c87 0x118404f8b248737) (w 0x1f04478896f168a 0xc8c2e8479f82be 0x17461e087128647 0x2174364481d8e3e)) (q (w 0x10401f82a8903f 0x22ee1e0870c9107 0xf443e383c30c7d 0x1634143820102de) (w 0x106c38183790b12 0x217436484150dee 0x2ec54c87010b7e 0x2c1442e86bf0d92))) (q (q (w 0x1bdc35487010b7e 0x2144364485d882a 0x1c04567885c917f 0x15ec5e3832090bb) (w 0x24d615e8bb311f7 0x40431d82630641 0x24d4380463b857a 0x27fe31d8700926b)) (q (w 0x1bdc50fc8cd0d91 0x24942c687029457 0x65a526c2bd0e02 0x275c3d283c9151e) (w 0x15dc4d286f90dfa 0x14f429c854b0aaa 0xbac11782631026 0x9fc526832105c6)))) (q (q (q (w 0x276451583250d7e 0x27fc49287030dfe 0x14e649a82bd0e02 0x14e413b82570095) (w 0x9a419045398e02 0x1c0429c82bd1027 0x57c46986908a73 0x108443a49358b76)) (q (w 0x10bc37c8577022a 0x1aa449a8461084e 0x1f4437b48758df6 0x274426587650ac6) (w 0xad437e86c902de 0x1bfc19186bf1052 0x15c43ef832b0af2 0x1aa42dd88750e0a))) (q (q (w 0x162c0ff8288856b 0xaec409432385d6 0x1afa2b1c6bf0657 0x9b4134869112de) (w 0x1cc088839a8ecb 0x197404c88df0292 0xd7c039c3b50106 0x1bdc348840f083e)) (q (w 0x1c04321876512de 0x1182321c6bf0d52 0x57c3cf88f10c9a 0x1ca326c6a90d22) (w 0xd7c1bc864d04da 0x2dc37b840f083e 0xad438186430176 0x1aa442e86fb0e02)))))) (q (q (q (q (q (w 0x1c0419586bf0a72 0x1bdc4288bb280e7 0x1ce03986c9119a 0x1e8a136cb770e29) (w 0x11fa15ac7010fba 0x1d0a105c7410416 0x2bd45ba432b85be 0x2c4509464396d2)) (q (w 0xe3c1df464d850a 0x1d0619c835e871f 0x11d23b2c8e503d1 0x44c46c447582de) (w 0x1f76174861e8f3f 0xf9a409c34d0c15 0x1b22414c34b08a6 0x2db437c40298052))) (q (q (w 0x1f0c01448518e06 0xffe1ff814c90eb 0x33e13a80cf0529 0x302466c2f515f5) (w 0x11545f848d99622 0x1e01b800691bf 0xbec47c878d050e 0xa7c003829c926b)) (q (w 0x23e40728b4c800f 0x20b6416899c934b 0xa0c4e8c2eb17cd 0x20b407e899c93b3) (w 0x2d405e89d0905b 0x284e040815893ff 0x284e5098bdb1331 0x1e6a065c0cb027a)))) (q (q (q (w 0x198a228c51508a2 0x2764150479b89fa 0x28ae0e2829e93b3 0x2be41428a650c31) (w 0x2a360cd8a8c949b 0x151241fc2f5107d 0x4342e545458f72 0x4f41cd45cb88aa)) (q (w 0x3541f58132959f 0x1f263e486c895bf 0x22b21cec4570739 0x115c5b74af784ae) (w 0x2c162a683d29603 0xf423a9c7530d91 0x268c181447188e2 0x10c422f43038b36))) (q (q (w 0xc043bc49a38702 0x165c2cc8bd3086a 0x10c1aa4779941a 0x295c03b87e90126) (w 0x24e49e8a768087 0x144a1aac0bb177d 0x34c364451388aa 0x1fa6227835e81a7)) (q (w 0xd761ae844b0801 0x212a13ac2750d91 0x29d41ac44018a9a 0x13fc44c852e9097) (w 0xb8c40a864c927b 0xb0c364464d8fde 0x20f60ff883c8587 0x1b22506ca4f1221))))) (q (q (q (q (w 0x61c364469d8d3a 0x5ee0bd86c8830f 0x1b22147c28f0d91 0xa5c36442938526) (w 0x1cfe39f86c8852f 0x1b22148c2910d91 0xa343644295852a 0x1d3e3a786c8851b)) (q (w 0x1b2206ec0dd0d91 0x35c36440c7818e 0x38e07186c881af 0x1b222b2c5650d91) (w 0x15a4364456b8ad6 0xb0616086c88ad3 0x1b220c0c1810d91 0xae436442b7856e))) (q (q (w 0x9c613886c88573 0x1b22139c2730d91 0x62436441838306 0x6360c686c88313) (w 0xb32168c27f05a1 0x9fc16542cd84fe 0xb2613f82c88597 0x1b220c7c27f031d)) (q (w 0x1e0436447cd8f9a 0x1ea63d486c88f03 0x1b22055c27f0155 0xb643644825904a) (w 0x16a62d486c885b3 0x1b22418c8310d91 0x7c436448899112 0x22a645486c883e3)))) (q (q (q (w 0x1b22004c0090d91 0x224c36448fd91fa 0x1b1636286c89127 0x1b224b8c9710d91) (w 0x266c36449919322 0x27ee4fd86c89337 0x1b22525ca4b0d91 0x29b43644a1d943a)) (q (w 0x29b655386c8949f 0x1b2254eca9d0d91 0x201c3644aa795c2 0x2b6e56d86c8900f) (w 0x1b22430c8610d91 0x289c36449999332 0x1da63b486c8944f 0x1b221bbc3770d91))) (q (q (w 0x2d3c364481b9036 0x1dde3bb86c895c3 0x1b223c4c7890d91 0x1dc43644a3b9476) (w 0x2a9655286c88ee3 0x1b22566cacd0d91 0x13a436440db81b6 0xa9615286c889d3)) (q (w 0x1b22360c27f0d81 0x176c36449019202 0xd4e1a986c88bb7 0x1b22159c2b30d91) (w 0x1e1c36447618ec2 0x23ce47986c88f0f 0x1b2241bc8370d91 0x160c364452b8a56))))))) (q (q (q (q (q (q (w 0x1e0e3c186c88b07 0x1b2213fc27f157d 0x2af436440cf819e 0x32e06586c8957b) (w 0x1b22509ca130d91 0x4c3e846c990da 0x2a6e0758a9a90db 0x16642cd83850cd5)) (q (w 0x1a2634481648cd7 0x190255fc1c50249 0x2f41424b07951e 0x19061e18640961f) (w 0x2976150848714b9 0x12023a2c2ff0e89 0xda6271854906d2 0x29722a4c0b71591))) (q (q (w 0x5b40b4829d05fe 0x2b265e9890894bb 0x15b42d586cf0b4d 0x133449d828c8d9f) (w 0x2c4613982949277 0x2b4e27c816d15a5 0x2b923eec2e10fb9 0x292626684d51492)) (q (w 0x16820fdc1fb0f89 0x16862b7857f0896 0xa23e2cac50e05 0x155c1494ae58016) (w 0x1f1c21e4b1d8a96 0x3dc3b5443d87a2 0x249a3e3c3c50542 0x2c7e0998137018a)))) (q (q (q (w 0xf9a1c5c38b101d 0xd9c198480f8206 0x15c0e84b2187a2 0x2c0e41f8b02964b) (w 0xa7259ec0d30521 0x8cc297821b043e 0x9d43be4b478976 0x2d261f8892c8efb)) (q (w 0x2d3617d8a2f0cb5 0x2d3e17384150e4d 0x1a52585c2331615 0x6242404b7582be) (w 0x123401d4b7789ca 0x2dc21789f30f66 0x15562aa88d0891b 0x173c23188f11451))) (q (q (w 0xd345a28ba491a3 0x28a60c388a8869b 0x2522049c0930631 0xf1c3cc49498b66) (w 0x2dfe0c382948f33 0x2e264cd80750cb9 0x15ac3c1c2b90f05 0x16cc33a835e9747)) (q (w 0x19d625e850b0876 0x1f425d4c1f70505 0x4ba5e2c47f02ce 0x200c1e84bc7820e) (w 0x1e05d80069007 0x16625e7c5771541 0x67c43345038a06 0x67e07588330546))))) (q (q (q (q (w 0xde14e8037053d 0xffe013836f07fd 0xd8e1e88363177d 0x24123e5c7cb0529) (w 0x15f4364483389ee 0x1b2605e81748afb 0x241616081810519 0x2e825dfc03714e5)) (q (w 0x1642002c005013e 0xc0451040a38146 0x28042ea86428b23 0x140421a83868c87) (w 0x7c1e943818702 0x288620a86ae870f 0x186a513ca270d7d 0x4f44434ba18f5e))) (q (q (w 0x39c07585c8910f 0x28cc019834e8b93 0x17fc30485c90542 0x26ac5ca40338a3a) (w 0x1d04491434f8602 0xe6c490460986be 0x1f7444c885e8e83 0x18bc32783590126)) (q (w 0x2712049c16311e2 0x217e3b782c307d6 0xa420f3c1e70d7d 0x157414849218aca) (w 0x60c35f454f8a9e 0x248e11782a48307 0x7440b380d31599 0x248e35f80511246)))) (q (q (q (w 0x138c011885f0679 0x15a423689310906 0x1c04253866d104e 0x9d4149485f8976) (w 0x217c35f40c7818e 0x9d44e5897090bf 0x15cc415800d1236 0x19b4413856908da)) (q (w 0x12ec380885f0042 0x1afc37c8923094e 0x22fc369482b8b0e 0xcc64d1833090bf) (w 0x28f2283c7d50a0d 0x1be4161882b01a6 0x209454380708fab 0x285c0818a3d08a6))) (q (q (w 0x1be416180d315c2 0x20da038c7d50e06 0x9cc1c4482b831a 0x15941618071167a) (w 0xdda038c7d50e06 0x2872038c07101a6 0x640e443778212 0x266c31e89988fab)) (q (w 0xc2c152425984b2 0x27ec2c1430b959a 0x2d222c1c07107aa 0x95c2e0800d0842) (w 0xa44190832504e6 0xf54161830b0ad2 0x26b212bc58300e2 0xf5412b84e901f2)))))) (q (q (q (q (q (w 0x2cba12bc2c300e2 0xfc42b5842103e2 0x20941908139064a 0x1c41ea82571056) (w 0xa420f8c5830586 0x201a12bc54d0ab6 0x246c3d587010586 0x15a4490870301b6)) (q (w 0x36e03882c30522 0x20940a68151025d 0xfc2012c191004a 0x20ac006892d17c6) (w 0xa9422b8203004a 0x1c41ea85ab0b06 0x2a9c16182570ed2 0x9606d8275159a))) (q (q (w 0xa941c482030449 0x2b3455382c30b06 0x9448d80db04e6 0x1db413a8142804b) (w 0x24141638321001a 0x17e206dc2c304ae 0x2b3416182910ad2 0x11a409c414381b6)) (q (w 0x7c40a18825064a 0x1c2a0a1c0250586 0x1c0c1e0870f1276 0x36c59d80710b7a) (w 0xfbc34e40718586 0x214233892c81b7 0x62400681f301fe 0x9cc19282751056)))) (q (q (q (w 0x1c41618acd0286 0x1c601281f101b6 0x1c4573802503e1 0x1afa012c0d30586) (w 0x78c35f406780ce 0x21622a88b680e3 0x127206dc97d06bd 0x19f20a1c0ef1656)) (q (w 0x187a0a8c5790ade 0xc6418e82f7046e 0x8320c8cb691482 0xe1432d41e384c6) (w 0x2192112ca9f03e3 0x645d5426389a6 0xb0e14f8037054b 0x6e2163c2d90d65))) (q (q (w 0x2f5c0ad81ef00fe 0x115c5f141ef88aa 0xfc616c86a88617 0x1d7a022c2710089) (w 0x1161388045056e 0x1c541e0841f0e11 0x2c0452781ef06be 0x11434b8993129e)) (q (w 0x5840ae857104e2 0x10643f4404587e2 0x45420a898a83df 0xfc40b080450df6) (w 0x7cc2a68a28808b 0x2d543f8898d041e 0x12dc55689bb09ea 0x90c2c9830f099a))))) (q (q (q (q (w 0xfc62b887b50d7e 0xf041f884150e15 0x218451d800b0912 0x119e138866f0892) (w 0x11a61e084150e1d 0x12ec2248a9308ce 0x28ec38186bf08d2 0x1be44f284491526)) (q (w 0x19bc08a810b001a 0x119e02282710202 0x53c5c483bb0c71 0x232450987250b02) (w 0x1c24207830b07e2 0x1b0c06e87270782 0x1c8438a893704da 0xc3c0ae81610d2e))) (q (q (w 0x28ec08a800b0912 0x2f8a0a7c04508ce 0x1c0c1f886b51712 0x1a2c35584210616) (w 0x1b2c35181630782 0x1ac4356800d10c2 0x19bc0858a3b029e 0x12242c982710532)) (q (w 0x119c08a80450016 0x15341ce414f85b2 0x340c382951532 0x55c58b8861027a) (w 0x9c43378b4b0892 0x1140a7830b8ae2 0x1ab42a68a828777 0x1aac0c383c1052a)))) (q (q (q (w 0x1d3c50b841f001a 0x1a2c580807706be 0xc3c357886102c6 0x1be21f8c999129e) (w 0x15341e088c908aa 0x107c21182950e12 0x1d3c00680dd030e 0x1a5c580807706be)) (q (w 0x26641f8815d02c2 0xeec3378b4b129e 0x1140a7830f04e2 0xf04349404585b2) (w 0x152c148414f8d2a 0xa461388041055e 0x35c09780211035 0x32157c1010572))) (q (q (w 0x34c09782910efe 0xa4615781010572 0x2e2a157c27111f9 0x54c1af81450772) (w 0x1fc205804116e2 0x1aa40ae814f0552 0x1da406e893710c2 0x5161488577055e)) (q (w 0x1d44128a0f0299 0x1cfa0a9c0dd0e7e 0x5140a78153126e 0x23f414886a902ba) (w 0x45439f414f84e2 0x5160a2814f02a7 0x53e34581610d2d 0xabe0ae81630d5d)))))))))) (q (q (q (q (q (q (q (w 0x1c220a9c57702a5 0x1c5413888fd0782 0xa440a986a902c2 0xa443544145828a) (w 0x99432e8a9882a7 0x1a442218bd700ee 0xd7a1dcc15302ba 0x321ddc11116e2)) (q (w 0x4f409f83bb0c72 0x109c1af808302b2 0x20742c683130b36 0x102c20c84150e06) (w 0x1141dc841b077a 0x54c0ae86908773 0x107c1af43b98772 0x1c0c3f187008777))) (q (q (w 0x80c45485690dfa 0x51c1f9809717ae 0xecc0ac846b0292 0xa4454c84470106) (w 0xee402285c3056e 0x10540a2830f0836 0x1160a9815d0d22 0x163418984770b11)) (q (w 0x58402286fa812f 0x10845e1404582a6 0x21ec317889e828b 0x15bc0818bd8828f) (w 0x54e01286a88293 0x257a067c56b019d 0x15c4227415988a6 0x53e157814e82bb)))) (q (q (q (w 0x22a101c557054d 0x42c3bf408b8ade 0xa462b684508217 0x2cf2153c56f06b9) (w 0x15e448342af8aca 0xece15c852a86bb 0x2c2a1dcc56f0a25 0xb9c3b843bd8962)) (q (w 0xfce03a8be087e3 0x1262223c4ff0f35 0xd0c1c044498ada 0xe060b689b08687) (w 0x1afa12dc25b0d7d 0x97c35f425d84ba 0x5f60be86be84bf 0x1afa0bdc17b0d7d))) (q (q (w 0x99c35f424f849e 0x9a613486be84cf 0x1afa227c4c30d7d 0x130435f4451897e) (w 0xaee15d86be88cf 0x1afa160c2c10d7d 0x94c35f426b84d6 0x94612886be84a7)) (q (w 0x1afa0eac1d50d7d 0x1bc35f41d783ae 0x1b603686be80df 0x1afa035c06b0d7d) (w 0x60435f406580ca 0xafe15f86be8303 0x1afa15bc2b70d7d 0x6ac35f41a98352))))) (q (q (q (q (w 0x6c60d886be8357 0x1afa0d7c1af0d7d 0x61435f417f82fe 0x7660ec86be830b) (w 0x1afa0edc1db0d7d 0x6b435f41d383a6 0xb1616286be835b 0x1afa0efc1df0d7d)) (q (w 0x79435f41dd83ba 0x7860f086be83cb 0x6e20dbc1bd036d 0x6f40c741b9837a) (w 0xb3e0de82ce831f 0xb42234c1bd0991 0x6f416642d1837a 0x6f60de82c8859b))) (q (q (w 0xb262b481830905 0x120c23e8209031d 0x82613481e4831f 0xca61348af10651) (w 0x2845c2446b8b6a 0x2ec23887d08143 0x11f615d832088ef 0x2c6224cc2691159)) (q (w 0x2d1432144bf8646 0x2c42e78bbc8983 0xb9c5a28a01050a 0x132644c8bac8987) (w 0x1ecc38e83830f31 0xe0e2178613137a 0x144e05b8b650249 0x8601081db1295)))) (q (q (q (w 0xe420edc2bb0411 0x15ac14a42098b92 0x2ac42ad84488a57 0x3745bf454b955e) (w 0x1b3a2c1c55b0a9a 0xf142ea45bd8a2e 0x275c1e782868bf3 0x94c0f943cf82de)) (q (w 0xc0bb463984be 0x175c2e980f50bfe 0xa1c57a82df05ca 0x1c14f81a3050a) (w 0x295c40740f5853a 0x40c2b7845502b6 0x6bc15d88208c7b 0x138c19b84808c87))) (q (q (w 0x1976133809a866f 0x16920dcc07f0371 0xa3233ec5a7135e 0x1b44fa469781c2) (w 0x2d04441800c8d3b 0x1adc21086aa8d47 0x1b0e0d788168d7f 0x5da365c0670019)) (q (w 0x5f40ee41778032 0x11d626684748e7f 0x1d3e0d681170551 0x2aba3b6c2e70cd1) (w 0x1f82082c105035a 0x616228846d030a 0x56a3b8c45316dd 0x1e6e1f0877f94ae)))))) (q (q (q (q (q (w 0x35a3d5c33b0b51 0x1f860988137037a 0x35e06b81810519 0xa4a1c3c023070d) (w 0xb1400482750306 0x19c06c40098ad6 0x1fa6099813701b3 0x1c60f381bb00e1)) (q (w 0x26420ddc25f03cd 0x93c0f947f18306 0x203e25c87a4900f 0x3412d806d0e7d) (w 0x15442ae82790d9a 0x2bc43218105035e 0x7400d8286820b 0x1fbc535887e8037))) (q (q (w 0xb8c1c04551899a 0x168a1c0c287050a 0xa7229bc5370a7a 0x21da29ec23715d2) (w 0x11415c827107e2 0x168e03288fe87e3 0xd1217ec2fd0a05 0x2143914345885e)) (q (w 0x140e39287290dd6 0x22c2366c2f304d9 0xd2239fc1cd00aa 0x112c44748178aca) (w 0x9b4322821d04da 0x5ec0f348218e4e 0x20960d4804103e6 0x105e1f584170e95)))) (q (q (q (w 0x20ae23381ab1645 0x259241bc56f0ec5 0x2196227818316be 0x220e270800b0ec1) (w 0x223e22781830901 0x142c32c87ad0445 0x62c19c84008447 0x156c400418b89da)) (q (w 0x77a19cc56d0c86 0x20441af4401904a 0xdae1f4836b080e 0x2a62040c0810371) (w 0x115452841b99022 0x13ac0bf847e87d3 0x1b4006417f8ac2 0x1f32276c06709d7))) (q (q (w 0x1154593464382f6 0x11541f146598ae2 0x1eb608a83f70ae2 0x45c3c347cd8da6) (w 0x190a08bc2b7035a 0x28a321c565056e 0x8a2051c643144e 0x1594051422988aa)) (q (w 0x7e42f740a38af2 0x17be3e187028acb 0x206a321c63d1315 0xb94559478782f6) (w 0x58419583e50562 0x1bfc35486770e86 0x1d41c780949003 0x49c00680510846))))) (q (q (q (q (w 0x2c9c11580e50226 0x22242b785790b56 0xc4c2c6409588aa 0xdf41e187568457) (w 0x212423086c7071f 0xf0438086a902c2 0x1b9437b86430b26 0x25b448983de8c87)) (q (w 0xf7e2b785a50b4e 0x1be2321c6430df5 0x4ba3abc3c10bee 0x1d4444486cb8d96) (w 0xb1406b86f906e6 0x46432187570bde 0x253c1af47578782 0xa9c10e48118cf6))) (q (q (w 0x5745c848258c8a 0x16b441281450846 0x1d5c1fb86431002 0x209640b835e9003) (w 0x1be42d68645054e 0xf041fb86431002 0x2c4c55942a78eae 0x58402286a48c87)) (q (w 0x11941c784609003 0x22a61e0889f97d6 0x15641dc8533112d 0x1154164888f16ee) (w 0x2bc1ff4533889e 0x22a21ffc32d07a2 0xa9c2c987031736 0xb1440d42a78eae)))) (q (q (q (w 0xa9c37b47578306 0x298424b42a78dca 0xc6417a8ae91606 0x125e4bd82e7141a) (w 0x2612153c2a70df5 0x13b41f68285015e 0xc1643e8304911f 0x1be443eca910e05)) (q (w 0x20ec44748a98782 0x223e17383c10df2 0xb9c44787430d51 0x223e15386e51152) (w 0x116c2d780a31571 0x282c27581388147 0x20ec16283ed01a6 0x56c52b8a0289d7))) (q (q (w 0x1ac50745af8882 0x1104089800d1426 0x44c2d748a99112 0x16ba482c86111ff) (w 0x32482c9051152 0x40c41c881912ba 0x116c3ae883b058a 0x1a4241dc6f90882)) (q (w 0x1aa43c98905920a 0x1c04372888f1076 0x1e4e15383c10df2 0xa32275c44109d5) (w 0x21843df86fd16e6 0x45c15b8a270e06 0xf0437c86d30146 0x14c05940a38dfe))))))) (q (q (q (w 0x22a409381230d22 0x23fc2d7886101ca 0xf0437c831315d2 0x14c342890480a7) (w 0x28c20d870305d2 0x1be43c984eb0d52 0xf0444786e50e02 0xa9a029c6f7054e)) (q (w 0x17dc38140a390fa 0xd7c1d8898289d7 0x16cc227818306d2 0xec4288854486d3) (w 0x16cc20c840b06be 0x14c2d983b904be 0xf0437c80a3054e 0x28e430828c80a7))) (q (w 0xa9e16287871331 0x2e82029c0530ded 0xc84117825b049e 0x106631e87cc8817) (w 0x26622a2c2f30e4d 0xb04190825b049e 0x1e1e17987028d0b 0x79380a6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,30830006724624797642432531),(3,3173222820734921252885),(4,65289853261297492416692264),(5,127008962437172),(13,4630945797),(16,64986515060305552884154408),(18,12953264180),(19,14228693133),(20,8412152194057900466201),(21,73753035317191154599231637),(22,9003060565444989853844),(23,8449568142649289932933),(25,252569994295902161458660843524),(26,463926289104052231),(27,4161200135),(29,314467601055266492132563820548),(30,8006670638997772042377),(33,1035937327514755217),(34,100609676443681),(35,117661570228367),(36,125354057506916),(37,106115154444441),(38,1148550411634647175),(39,7305658333200229924999),(41,1148544363045322792),(44,15089828479207433445385),(47,885524789128048197636),(50,79723788034088),(51,84121834545192),(53,79723788017704),(54,84121834528808),(55,84122371432488),(56,574473698252265853157117050920),(57,12953510000),(62,1216014784571498502),(64,1035919733248090153),(66,1148550411634532545),(67,1040450275608043655),(68,1824005133320118278),(69,140754602909911),(72,110016382146551106507210772),(73,4686035998007196393489),(74,42374274409554657678146180489983295513),(75,4686036006803490742305),(80,378315564247990276),(81,101166076706868),(82,71335183677961896652873934),(83,69823915677937673894011027),(84,1085494519158989007),(85,100067571884085),(86,9408879933364500881543),(89,1824004580007124998),(92,3136297815087564136454),(97,3099287203109908037636),(99,9002839860471919697972),(100,7969952807728494854278),(101,1148539960636350516),(102,14295408774),(103,117108995416116),(105,10268876852),(107,828746453001601064),(108,959350843269783592),(109,8892312541508280656008),(110,10000310324),(111,463926289976598566),(112,14295408692),(113,117107988668468),(118,152460957053539787164830354272960368492548),(122,140212952265871653763376019686322193367064),(123,57181517307911),(125,100615582834820),(130,77077544265490008775008296),(133,12282134675),(135,117661972496408),(139,968374534258720808),(154,7969880750134456926341),(161,609138438975003871652071530521),(162,139102583701558),(163,314466089897942439748155310112),(164,140202162569369),(165,38387232159432809629687833),(167,1008889889078911009),(168,1153061709319880919),(169,12952436760),(172,118761685901447),(174,140754602909879),(181,29139474259987),(184,468429892288323589),(186,55528894136325),(187,10773348923201055662101),(189,95118829191208),(190,95118829854760),(191,9335097462319832473640),(192,90718635196456),(193,125905154768936),(194,1040457422299242536),(195,95118829854772),(196,125905692565556),(197,1130529414310109317),(198,125905155432500),(199,604184865318429929678664278057),(200,15090008645184774283296),(203,31131979875570177766735876),(204,252566971723193293342576549927),(206,3837386660635610390535),(207,158475065629483205501621837831),(211,10847144912193109417993),(212,96218475716648),(213,127005338427432),(214,100616522227752),(215,127005875298344),(216,127004801294376),(218,562985142021685294),(219,819750800901324841),(220,1153054010859258071),(221,72846340749789059206938664),(222,864792845494951977),(226,1787959290313760772),(233,128104313167912),(234,101716705206312),(235,97317987360808),(236,101716033871912),(237,72846340790326953545629736),(238,6789194543930004275240),(239,8560118009300832780328),(240,8560081975006121230376),(241,8892393599154546573452),(242,8560118009300832550952),(243,8560118009300698333224),(244,14905541230836763238432),(245,57181517258799),(246,220455974060076),(247,1153061708850012366),(248,33854018585813373099032620),(253,57181383041069),(257,8191322751510859112615),(259,113260906021007),(260,963154829625891898627079741444),(261,73753035317191151981904020),(264,5963285945831363350983996258435077),(266,13503521126143398363185),(268,572014334193360943),(270,16980328654),(272,14646962521644095184919),(273,633902378396466153429483135184),(274,2576143349063675643335792394616876),(275,8523472967),(276,1153061708447277239),(277,68723839328289),(284,1004420927289540672),(285,1783487578738401321),(286,292766964148019217),(291,38387158345440414719606809),(292,2292184663456304618860934349520912),(294,9408974517205159870566),(295,106114751782952),(296,97318524297256),(297,132503030849576),(298,106115355779217),(299,138001058529332),(300,9408924959461008801844),(301,106114751766568),(302,97318390079528),(303,132503030833192),(304,1787959291186192388),(305,38388006967746843095203917),(307,106114751537192),(308,132504104607784),(309,132503030603816),(310,139103255052384),(311,508963939410173999),(312,12282388532),(313,12550823988),(314,12013690932),(317,314474552489441285133971152949),(318,1062946280693858449),(319,534848132125929757003377418293),(325,8560329705974398378119),(326,101166076821556),(327,1098979476094877748),(328,9445881522747994726607),(329,9002839868169239298100),(330,1098976176620339252),(331,101166680678452),(338,3099219650765100589062),(339,1148513572759175208),(340,101167352037526),(343,1139511872741122100),(344,382835107532316694),(345,9335083949869669654580),(346,139101174423664),(347,101717106917416),(348,101717107744820),(349,106115288719400),(351,101717107744808),(352,106115287646248),(353,3099332257799154630677),(354,101715093651496),(355,9408875406118326009880),(356,8560320698773867495464),(357,864792845495762997),(358,833265996822650921),(359,864792845495762985),(360,864792843481686057),(364,140200014716980),(365,828746454008995975),(366,15235244186),(376,4575067281746565644332),(377,140204712845505),(382,69825901109295),(385,314474552378742799696000426028),(386,38083524784860919811653676),(387,1432213955031851062),(389,9408879932813134184500),(390,4648863265240792809516),(399,382828510462550021),(401,68723033874452),(404,1153054008711258152),(405,382841706414252057),(407,8389271629),(408,314466089602835073013366751256),(409,1148553161084747969),(410,3689691126247949647876),(411,8892375604549931081892),(412,9408879932813805543464),(417,69825901289551),(418,4685936918815997894663),(420,1153061709319930061),(422,15089828494601804316697),(423,14905541237433698803765),(425,1031422182813761588),(426,3136297815086557560857),(428,224306412503116),(429,138553499222223),(430,1148557008100319425),(433,3136311326983541956628),(436,631422266265797937140041416744),(437,1153054010859249877),(441,9999646744),(443,1108003718115303476),(448,309511305987302251089151295506),(449,314474553042879639991171342361),(451,1098997070629511301),(452,106115355836561),(453,9445746394417134690503),(454,8389091381),(455,4649007395824112115788),(456,4575080794194916450326),(458,562985690569449504),(460,4132561619850535206916),(461,13892796566),(462,1148555360443424918),(463,1085494518219399313),(470,3542180230654153293840),(471,12396716474022498664464),(473,1108011414696697908),(476,1153061708514386092),(477,14631477454),(478,508963388110790697),(485,468430992605569056),(487,463926292661051433),(492,9408965508355162038471),(493,9076834030941080043657),(495,9445881510103007035607),(498,29139205824517),(500,77078245453459833499345049),(504,4949361075591410827854677457403945),(505,959363487385059461),(510,9003096602489420095684),(511,1135030265628368981),(512,574460400068223070638363279400),(513,77078097870500594793889958),(514,68723839320109),(516,16980385998),(517,5172623573767964072390721249345576),(523,9408839394920943001732),(524,9408875428665898991670),(530,15053106175679778095148),(540,468430990793433129),(541,1148550411634614491),(542,4612190468318454710292),(543,8523595823),(547,38388006967750691788636218),(548,77078245412923038806368406),(551,132506789388328),(552,128108608659496),(556,9371954913422083276942),(563,132506789404712),(564,131957033582633),(565,1148550409083887656),(568,490947890425143316),(569,563007134804648013),(570,4612194982366663843881),(571,490947890425274393),(572,9408979023553701355727),(573,391843405828882440),(574,106115154444328),(576,1062977070777794724),(579,69822679736361),(582,314466089639593440526574231573),(583,65289927183382873105039463),(585,311994743660251719870328553516),(587,2535556235751625540628640400818180),(588,140203907358760),(591,70126220825214540153864254),(592,628947897750361596845895303334),(593,970583076095590595141503926313),(596,572019281996062765),(598,292764215503224854),(603,4612194985665198825513),(607,309504354959009894547738443796),(608,314463066513378650913555816466),(609,309511306356237132563342426137),(611,128108541542441),(612,38387527104672706611970064),(615,140203907473601),(616,140203907539137),(620,68726456885293),(621,1085481871016599694),(622,8389009453),(623,37480722248671019093557292),(628,117110337593396),(629,140203907539068),(630,84122438541352),(631,69826572435535),(633,77078319244940828349309135),(636,34156250045217882449068076),(641,67707778565886061436469312),(642,13503588680687564865614),(643,131951059804241),(646,122060220711095),(649,29138736037893),(652,1148555360443424943),(653,1080995317645107374),(654,88255274563517779733061636),(659,74357424381469327919071380),(661,959364588171853876),(665,77077913362518663212990504),(667,9408965512754819309745),(668,106115154255984),(670,14905261975772955222054),(674,9408848402118855327840),(676,29139809804293),(677,631419243692949433795472466070),(679,124806918996020),(680,311998673001197845845612339246),(681,138000991568022),(682,140203706310878),(687,123709488275639),(689,132504104656936),(690,508963937866719277),(692,16443547700),(693,16443416628),(701,118209849516210),(702,16980074548),(705,138000320208948),(706,9408924972660920164535),(712,8523276335),(720,1153061708313092311),(721,792713258406567976),(723,140754603065566),(724,968391031027605556),(727,1148544363917926550),(734,77077876478042664596930735),(740,1751930493294796804),(741,17114521747),(742,216055242866692),(743,218254266122244),(744,139652204838999),(745,213858904293420),(746,222652312633348),(747,3318039),(748,224851335888900),(749,8892375604550803234868),(751,3252489),(752,2292152472784079615701248995540996),(753,3318031),(755,3252501),(756,16617114724940539780477124055878795285),(758,3252503),(759,16911966261),(760,140754468831411),(761,3350807),(763,140204713058519),(764,222656808927236),(766,3318049),(768,3219749),(769,3252517),(770,28412966872745217947246596),(771,3350821),(772,72846340952475784269037701),(773,1837530776884404256),(774,3252519),(775,3285287),(776,30829305680793252013326340),(777,69825498636335),(778,216057927548972),(779,8523364137141049639047),(780,217707194990636),(781,631424986975576902726079610928),(782,222105241501740),(783,224854020571180),(784,9445701345220748083264),(785,4648867770489754714134),(787,1135029716073300092),(790,132503634845841),(791,69825498669088),(792,1108003718182658226),(796,132503634845736),(797,1085494516742807705),(798,140203169341593),(799,33853944789827131569438764),(800,37783101318056913930854404),(801,140207136325408345824460312590984117649412),(802,1148557009375387855),(803,272378244514510272473317359660),(804,3318087),(806,37783101092859337825787910),(807,222657145061452),(808,217709342736460),(809,1787978535861387282),(810,1801492083522568210),(811,3219821),(812,77078245453459833499345046),(813,33854018585804027250196524),(814,7674714809115245346856),(815,118209782366374),(816,3318097),(817,37783101318059662709833774),(818,3318111),(819,55528894308372),(820,55529364168745),(821,4685905389770248912958),(822,15301681193),(823,127005875388551),(824,1108007568621101079),(826,9408924972111030395086),(827,56629211357231),(828,74357498236005664011919492),(829,140202162643094),(830,9445881518899704086700),(831,32946549349750620708782124),(834,140200684978216),(835,15301746793),(836,5841613771736172951134364904988697),(843,117110337732660),(846,8301994201055266644008),(849,7969822202789545263236),(861,833201119059836952),(862,8523260544995784310824),(863,83571205898264),(864,9297843628468399939605),(865,69822255308792517060386856),(866,8412548518521824772136),(867,53331683188761),(868,55531041890309),(869,55616233081580814924283944),(870,1148557008234356832),(871,77077876509571710413684928),(910,68725987065933),(927,152463781642743466027242173780642995929095),(928,91819556913296),(929,46733271146521),(930,314455812589526081664652034054),(931,1071984270166614182),(932,69826572509246),(933,1148539965267435670),(934,140202162692249),(935,968375087236440104),(936,10268893316),(937,833201118925619224),(938,9408924941870836269201),(939,125904349462568),(940,119307280056404),(941,508967237945262128),(942,119307280056406),(943,1148519072331612310),(944,4888650045273899197649841059971124),(945,135255031472281),(946,314470925711986937148620578848),(947,69825297129527),(948,135802035273780),(949,3172948079714691497988),(950,563005483121025065),(951,117108257234996),(952,118211392749713),(953,11207688247),(954,3320765255823988736044),(955,139100570148916),(956,4686036006805437079607),(957,571992890495336480),(958,82473305399348),(959,126458736992406),(960,1098979476430290996),(961,1098995419348934708),(962,123709488152729),(963,140202162528380),(964,1139511873076510772),(965,127007486173270),(966,69823350890534),(967,84122639843460),(968,10268876934),(969,9408875423717894619176),(970,972878684850552965),(971,9076897086833690108082),(972,33854018585808976394944558),(973,1035949974583173270),(974,31133160660864922755940356),(975,127008090284167),(976,16106987561),(977,139104395731130),(978,3837377660034230853670),(979,9076626847213527859350),(980,1139511873076502580),(981,8449577176787116400692),(982,9408848402120130879640),(983,140204578291884),(984,562985691106377760),(985,4685909891719534927897),(986,68727060570157),(987,508960090515308561),(988,1941629),(989,140750441799847),(990,14899699862),(991,131956697178221),(992,436871705521209361),(993,8389140533),(994,1015904),(995,257522661184436990765755990020),(996,1098979476094623796),(997,9002812838869591425076),(998,9408848402120130625590),(999,12953518129),(1000,46732801245209),(1001,127004800630824),(1002,1771072099552969424901),(1003,140204243271899),(1004,247720521641435143),(1005,13826097307),(1006,1842040971433844782),(1007,140204713058535),(1008,534848132125929757002572013609),(1009,8389533797),(1010,869292044929081486),(1011,1108004270018576479),(1012,7969952807728494854184),(1013,9408911456361258533036),(1014,14295687315),(1015,68727060471853),(1016,8449437548705657290792),(1017,9408924967162288283820),(1018,436884902009708561),(1019,486445391383175204),(1020,69826572509278),(1021,631419243840523382536120090759),(1022,117661972824128),(1023,79167588868105),(1024,5608247083309310836769),(1025,73752924623181821686489108),(1026,572025876515348512),(1027,869296994543566888),(1028,38387490413869084560539692),(1029,9408884439714383716527),(1030,9445881516150522314959),(1031,454892702644117542),(1032,140202162618518),(1033,34155733464299283555754004),(1034,68727060865084),(1035,1153061709319610420),(1036,972878684850667653),(1037,101166076862516),(1038,139652339761278),(1039,140750441865268),(1040,9445881516150454452320),(1041,468404600970747940),(1042,9445881522747122237492),(1043,15435898921),(1044,1108012516356251798),(1045,9076883578784056729640),(1046,8523395679932774555780),(1047,77380661366797578926342295),(1048,124806919127092),(1049,38387564205356127261212704),(1050,122057334636689),(1051,140202833797273),(1052,1013428127484280985),(1054,4685981958108189401125),(1055,1751935993403334700),(1056,999900284628361366),(1057,60480052314153),(1058,131951059410985),(1059,17531453724441157293981700),(1060,62128917159968),(1061,1837537375027937358),(1062,1148557007630491841),(1063,47832447131655),(1064,1753212),(1065,495453140528062505),(1066,4685981958661636284457),(1067,1819489987478298665),(1068,69825498669118),(1069,1837530776884428881),(1070,123708011634800),(1071,118210452439092),(1072,10000318516),(1073,572018182081609791),(1074,9445872508951534665768),(1075,2361457992901419450412),(1076,119860458823823),(1077,3173083187703512612868),(1078,382835107062423557),(1079,140754603188439),(1080,567505785623003212),(1081,46731727372293),(1082,68913383840948737563500569),(1083,508942496047636512),(1084,34155733455299781486444569),(1085,69825498570784),(1086,140202833797244),(1087,4648867771589467684908),(1088,4648867771589669011500),(1089,626470506440724837014913581108),(1090,16913301617),(1091,118209446576275),(1092,14429610036),(1093,279253415681531925),(1094,117662039375958),(1096,69826370838587),(1097,7933036797184355401780),(1098,8389140539),(1099,1148555359906676951),(1100,8523227183),(1101,15089819488501457166344),(1102,8389435469),(1103,4649142509860314325024),(1104,1837530776884428832),(1105,139104395731120),(1106,2271790826856705208398020044193808),(1107,34088551653395),(1109,1148557009375445207),(1110,140203907358896),(1111,69825498570814),(1112,33852284393686771224117264),(1113,139103657705574),(1114,1157494381789184064),(1115,1148550411634589889),(1116,14967038078),(1117,126458065109079),(1118,69825297080375),(1119,118210453495860),(1120,1004420926618452022),(1121,3099287204209620992004),(1122,108312969494662),(1123,468396903785209861),(1124,77078319285472674971369664),(1125,9408924972111030304961),(1126,562985691509088288),(1127,4685756755037546512428),(1128,240186664709563568393329623044),(1129,140753663172753),(1130,139104395731089),(1131,972895723387936791),(1132,48854727042712331440346837525182193668),(1133,72846562326921515114274992),(1134,1837515932202229766),(1135,1148544913069760644),(1136,9003038047446852862084),(1137,1139543212245393585),(1138,1824027674583752780),(1139,1783495277937418316),(1140,101167352037511),(1141,14967038156),(1142,463926291654434857),(1143,1148536114828992690),(1144,53331481591825),(1145,1130504672546816052),(1146,1108007568552812567),(1147,2576175538829759720132764454305838),(1148,69823350890518),(1149,1085485720649793719),(1150,117110337847348),(1152,8449626711987856973876),(1153,468430990457823264),(1156,255033179546521786634096230404),(1157,57181517520975),(1158,9408924972111030304974),(1159,55531041660933),(1160,68726725025845),(1162,15101239502),(1163,932341889620869256),(1164,33853944789819433645621292),(1166,10402971780),(1167,140202833617080),(1170,139104395731128),(1171,84122438606985),(1172,62128916733969),(1173,689131017068421254),(1175,432397796801888332),(1177,828746454143213701),(1178,314462765019847561098163421208),(1179,12282159236),(1180,1076461478293659798),(1182,572019282062999599),(1183,68723839180832),(1184,563012082606809141),(1185,9076870068535266394247),(1186,436884899660742676),(1187,9445881521099398504670),(1188,140203907621071),(1190,468430990793498671),(1191,17114554518),(1192,14647165178680061501444),(1193,1108004270019043478),(1194,572010484829003801),(1195,1098997070630068372),(1196,436884902143926289),(1197,1108007568621101191),(1200,562996687028002841),(1201,1108012516826079367),(1202,9335137996365948010660),(1203,572010484829003831),(1204,508960090515251217),(1205,1108007568553926791),(1207,436871705521192977),(1209,8302007728900203028615),(1210,972861642083852297),(1211,571992890830938160),(1212,4169459613797343305769),(1213,68723839246372),(1214,1085480221950484616),(1215,140204713058533),(1216,2597141),(1219,508960088569397265),(1220,1108005919353659542),(1221,1753300),(1222,1148555359906676919),(1223,999917878961954966),(1226,4685981937217938071569),(1227,4612122903329531928601),(1228,140199410892852),(1229,1148550408010080308),(1230,1040453574210543766),(1231,1040432681274720422),(1232,9408884439714182652111),(1234,69823657405496341939363895),(1235,572019282062991408),(1236,47832917008409),(1237,8389042221),(1241,69825498636350),(1242,72846562344937562689806512),(1243,62128917061649),(1244,572019281995767863),(1246,69826371133527),(1247,3468379737510098706453),(1248,16778748087),(1249,436884902009765913),(1250,972895729361297556),(1251,1139543212379906260),(1252,140750441865369),(1253,76776087812561766127648923),(1254,60480052568102),(1255,4612091385279905538094),(1256,309503447969474753250602401796),(1257,9408979020803109339222),(1258,126459138875433),(1259,463926291520200745),(1260,309501634506904309066553769988),(1261,83572547723273),(1262,968379483134885942),(1263,463926290647785513),(1264,1148557008704381135),(1265,56628540153878),(1267,33539064520742),(1268,468430989786751023),(1269,47832447107091),(1270,1918569482702643314692),(1271,722988418703555085364703068164),(1272,14315123789751604518916),(1273,47832447107097),(1275,16107995241),(1276,1148555359436914863),(1278,3099323249499515797510),(1279,309510701745762383706624155669),(1281,1148541614467629206),(1282,2515298598550983041090666382344268),(1283,8389140525),(1284,10256777048639016206354),(1285,8191327264454321799303),(1286,562985691106353184),(1288,468430991934283783),(1289,9408839361381476212788),(1290,16980230348),(1291,2072782),(1292,14905261978522136944672),(1293,69825901027375),(1295,117110941868084),(1296,117108189691928),(1297,38386715538020300285730860),(1298,55529699713069),(1299,125906362728488),(1301,1787963140617740292),(1302,1148550411634647206),(1303,56629010030633),(1304,463901001410486280),(1306,68723436593172),(1307,4685909879623900274705),(1308,572004985794387993),(1310,968375085223280776),(1311,118209849516198),(1312,1842007985816510510),(1313,572013781887410217),(1314,999917878962077875),(1315,436884902143983641),(1316,309519165997400627436425879556),(1317,135802035404852),(1318,309503145848709327832360493081),(1321,4612194981816908029993),(1322,127008694263961),(1324,2089231806845364739541193338298372),(1325,255033179546553312932274577429),(1326,38385424153325907137044505),(1327,69825901371471),(1329,3837206520499544596488),(1330,982941922646356913473246666773),(1331,508942496182009897),(1332,1085487370991141009),(1334,139100503089204),(1335,30238046232583),(1336,391843405828792327),(1337,30829748429675369062522886),(1338,8389533773),(1339,1819524072808636460),(1340,4575080794195117850668),(1341,240189082819664412155060797484),(1342,1787976884513071108),(1343,67707742059747067812823176),(1344,57181517373487),(1346,2398355985748178935849),(1348,1787975784867209222),(1349,391835709247488007),(1350,4169428067157797052452),(1351,468412297619251205),(1352,140204712927447),(1354,68726255222829),(1355,15101280462),(1356,1843406),(1357,247720521171632135),(1358,58034564336143889590566964),(1359,69826370871351),(1360,1108007568621101239),(1361,68726255263789),(1362,127005875183668),(1364,631425591254541697852643811367),(1365,5922721126019523290836145675747332),(1366,68726725025851),(1368,9408708772937214402710),(1369,255033179546521786634096271364),(1370,468400752277233669),(1371,7305658334849832984711),(1373,292763115857453076),(1374,1085494519158644788),(1375,14646962506250126950404),(1376,1148550411634647238),(1377,1085491219885859022),(1378,2072672),(1379,68723436593188),(1380,2576138397604274131616361812738052),(1381,46732801286149),(1383,13892763795),(1384,1010193228048634083570570797104),(1385,153824911901520430746717127872468486496274),(1386,752176461297090601),(1387,1153061709118578919),(1388,4058752127206894788649),(1389,7084117213045512896536),(1390,9003096605238333579460),(1391,968391030222299286),(1393,4169450606598088564777),(1394,69822218027972258880102425),(1395,132506252222648),(1396,1819489987813892140),(1397,3837138962656239214599),(1398,468400752277250055),(1399,8523210791),(1400,106115288473640),(1401,1842018978516606982),(1402,1819489987679658030),(1403,140203907358906),(1404,68723033874473),(1405,562985691710447648),(1406,792729751416569992),(1407,144128933447737351),(1408,140201625305233),(1410,1130522268021588116),(1411,2535581007852403211568362258038825),(1412,17114587340),(1414,508942495712141344),(1415,46733271146501),(1416,1098981124422664244),(1417,292763115857379348),(1418,69826572173359),(1420,2361467000100808409132),(1421,72846562344937562890952871),(1422,1112490274037334068),(1423,972878684850667665),(1424,2576135916587367776259297260011540),(1426,3837138962656105013255),(1427,77078245480486929828659350),(1428,101553901355202207751438401),(1430,4648867771589668995111),(1432,311987186397950438710744129558),(1433,30225285519868054475153412),(1434,4575080794195117850661),(1435,495453140528324615),(1436,34154294447124747430969348),(1439,436900846203306001),(1441,19647295310230786880356356),(1442,391835709717291015),(1443,508950742049349673),(1446,21103766337807413642610294070893183017),(1447,9298118332651164639285),(1448,4169459613796068098093),(1449,4612194960923569856553),(1451,14899962006),(1452,124806919282838),(1453,15435898981),(1454,15436906601),(1456,16108011625),(1457,16980287694),(1459,1736791),(1460,571992889958408224),(1461,139102448779348),(1462,2072663),(1463,122059683446929),(1466,7895855035226115022873),(1468,2072660),(1469,1819489987142729748),(1470,30830818381368988665061396),(1472,1031444175731146949),(1473,436884902144081945),(1475,1139543212379906212),(1476,9408924958911252963380),(1478,101167352037529),(1479,463918594066292761),(1481,139102516789452),(1483,572019281996030039),(1484,1148537765438341265),(1486,572019281995980887),(1487,864760953953771575),(1489,117110270533684),(1490,1842001386330562566),(1491,9003056068993060839629),(1492,32988906004525),(1495,25691813736845591783325700),(1496,1148555359034204353),(1497,1753173),(1498,972895729361297544),(1499,572019281593229374),(1500,17593863946245),(1501,463918594066161671),(1502,1783494176277905440),(1503,252558508504491638653163208743),(1504,116560447070262),(1505,117661972742198),(1506,604186074354943536038498705433),(1507,7932928698149116117127),(1508,68723839246356),(1509,1148540514956067020),(1510,9371905325438677262389),(1511,122060287959223),(1512,10133946423),(1513,69826370822199),(1514,1148536114761842854),(1515,999917327058567313),(1521,1745102),(1522,1144031413340717080),(1524,29140346839060),(1525,68725986926624),(1526,9076770979995400216723),(1527,69521425955105635625517190),(1528,1040453574210543748),(1529,12550570124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134c00d80f70669 0x16241e283d108ee 0x1a1438086a90176 0x18f43c984190dfe) (w 0x11ac23bc05316c2 0x11541ef479380a6 0x11dc2da879307ee 0xaec48f43df80a6)) (q (w 0x1e4e12d880688ef 0x16dc2d283270b02 0x1104029856f100f 0x8a2029c6f707be) (w 0x14c5d943df8b6e 0x26ac21e40538dee 0x223e0c981dc9077 0x8a2110c2210245))) (q (q (w 0x8fc52c42298b8e 0x2e0c4e1828505ea 0x8fe0b083e5161a 0x1c0c454c97f0e2d) (w 0x2e6247fc2e70782 0x135c4884905929e 0x25ec4d585e889af 0x5ec0dd45e99792)) (q (w 0x2ba404484928377 0x2265c1823d05ea 0x2e0c04481fb1149 0x15743e54089863a) (w 0x15a4240847f065a 0xa5211ec4cb03f7 0x240c04447cb948a 0x2260b083cb006a)))) (q (q (q (w 0xb843ee88dd0925 0xd7a044c08905d2 0x21342b0808b0692 0xf0438a408b8b62) (w 0x124e13383208693 0x16609180590251 0xa1c51a82eb1665 0xdb41df484d850a)) (q (w 0x1dc04d8917041a 0x8362f786e480ef 0x285c1ea878b0291 0x1aa43e187030293) (w 0x1d2a1b6c6e500a6 0x115405d894501ca 0x1b9437d811907ee 0x1da1b6cbb306da))) (q (q (w 0x22e43a543bf84ba 0xdb23c5c3f70b26 0x11b422889a11532 0x2a4435b48a580a6) (w 0x1c0452a86b11282 0x22961b68053114a 0xdb4452896110f9 0xdb61e086f90dca)) (q (w 0x247243ec2210c31 0x1ebc1af81570316 0x39431388c9129e 0x22962c986e10542) (w 0x1c0c0a8c5ad02a1 0xdb43e180530a16 0x6bc3a38bd486db 0xdb61b686e491bb))))) (q (q (q (q (w 0x6bc3a382bf133d 0x2eca3a3c50b08ce 0x2684561436d86da 0x11044a385590446) (w 0x28fa483c43b0b66 0x244e15d8911835e 0x246e1b680530da6 0x16ac1ec83dd026d)) (q (w 0xc8412d81d70f5e 0x127424d81ab15e2 0xa4450b41d78ada 0x1e1c1b642918b62) (w 0x7cc08187bc87b3 0xc84192825b0b3e 0x11b457881d70a2e 0x1f44439803283af))) (q (q (w 0x102c249850687bb 0x1622205caf10ada 0x2ec1ee459f8f7e 0x11bc20583dd8d52) (w 0x102e38084890b3e 0x1a1c25a81d707b9 0xf64380840b094e 0x246c1b680530912)) (q (w 0x13b20ebcbb30df6 0x4e6099813901f2 0x1f7c26585890e05 0x16d428584670a82) (w 0xdb402981d704d2 0x15b4220880683af 0x14c1b681d71766 0x74c3fd800c83af)))) (q (q (q (w 0x35c2a7827302f6 0x34c15787771036 0x74e0eb8053058a 0x340f985171285) (w 0x35c2a7827302f6 0x34c15787771036 0x1c0c0e982c50ada 0xa3206bc1d700a6)) (q (w 0x11440c185690056 0x6bc4cf417b88da 0x1b4c13882b703a7 0x11fa157c1d700a6) (w 0x11b40c185690f72 0x205c2d0835e86db 0xa4a1ecc6450b5a 0x20ac01581f304e6))) (q (q (w 0x11b455e81830ad2 0xefc4cc43dd88ce 0x237c2de818100d6 0x164c4db86911172) (w 0xfdc37d86e50e02 0x35e02981d701ae 0x226c574808d0635 0x5841d283590c9e)) (q (w 0x11441b6408d8752 0x75c029859f06db 0xbb4301862a874b 0x35e1d280d6877f) (w 0xe9628583d90e05 0x15b4415855913f1 0x2322205c455054e 0x150c12f82530f5e)))))) (q (q (q (q (q (w 0xe8421385890996 0x142c0b086c708c2 0x102c354425f88ce 0xe9428583d904be) (w 0x14c06b81d70dca 0x94c0d581e481af 0x35c37d41e588ce 0x35e0eb86851766)) (q (w 0x10220bdc2c102f5 0x44c027425393c2 0x13e1a881b100ca 0x1c0a0d8c9f91331) (w 0x97e02980d704a6 0x64c15080e50891 0x8c14a81e10ab6 0xdc42788205067a))) (q (q (w 0x15a423f84830056 0x14c23684510306 0x94c12f82af0b3e 0x35c0eb80530882) (w 0x2092102c3c10df2 0xf7212fc5b308f2 0x15b4516836903aa 0x88c56b41d58876)) (q (w 0x754279835f076e 0x119c21d85b304be 0x75c029856d040a 0x20fc2f2405381ae) (w 0x30600c80c10586 0x5da029c0530ded 0x2ab45638a35099a 0x283411a86070c3e)))) (q (q (q (w 0xb9c0b089c30c16 0x5cc00280c081af 0x26ac59640058bd2 0x23720b9c2a10b1a) (w 0x2f220bbc4670a16 0x2632002c97b000a 0x146c10141d59272 0x75e154875f112e)) (q (w 0x1f342bc83e90da5 0x7560ea81d68407 0x75e2f782031765 0x278c101c0e5164d) (w 0x15bc22a86ff0af2 0x2aec5868618840b 0x584158831f038a 0x75a11ac0bb0656))) (q (q (w 0x29fa102c053040a 0x278c51880e500a2 0x8d410288b3021e 0xc3c14c81bd0486) (w 0x80a087c05303ae 0x80e4f1856f08aa 0x14c08787330e36 0x43e1e0857903ae)) (q (w 0x43c391820304d9 0x43e02981d70af2 0x75e4f188f50871 0x1b92087c10f0bdd) (w 0x1be4087820385e6 0x8a436842058782 0x81408786e904bf 0x156c0ea426d8782))))) (q (q (q (q (w 0x134c1e18ad283ab 0x154c0408206855f 0x45432c867b02b6 0x9dc12a804a8103) (w 0xeac30d42079562 0x81c2ad8695048a 0x14c25d81011562 0xbac15742458ae2)) (q (w 0x16243e88a35078a 0x91435680bb0b1a 0x81420c8bc30e06 0x9b402983c10976) (w 0x9b622a8080848b 0x1d2a122c2450dfd 0x18f43c542af87ee 0x91402989e301ca))) (q (q (w 0xcd6269833485e7 0x199c54d83d1078a 0x1acc05d85890a92 0x81417987350c7a) (w 0x1f1a179c24500a6 0xda60cd828702da 0x163401c894d1101 0xf041b480bd0ed6)) (q (w 0xf144f18a2f15f2 0xcd41e840398976 0x2ec2c4854901d6 0x294c4f183c50072) (w 0x91417987030e32 0x43c02985930782 0x1baa01cc701040a 0x9b402942058d9a)))) (q (q (q (w 0xd1a122c0390692 0xef44a6864b06f6 0x39c07588810bb2 0x18f435787430a92) (w 0x28bc4f1854515f2 0xf041a482450db2 0x1c8c39286eb0966 0x14c2c9810f0072)) (q (w 0x14c22080808073 0x16ba087c0390da6 0xe408789e301ca 0xe65d986ff00a6) (w 0x1b4c084867b142d 0x4242a5410f8e06 0x43c22a85870452 0xe2087c0390da6))) (q (q (w 0x70414342458292 0x916122870284db 0x9145a9822b0f61 0x1b92122c0530486) (w 0x1c0c12280390522 0x1dac1198aea85e7 0x211c14e82a110fe 0xbcc57c83c5071a)) (q (w 0x46425d83d50b26 0x14c0878acb048a 0x173c1c68618821f 0x11241544245878a) (w 0xfdc55086d285e7 0x43c01c84550ada 0x14c11a86a8866b 0x80e1018335021e))))))) (q (q (q (q (q (q (w 0x1a7c07287bd0711 0x1d0c4b783910de6 0x1b043138287046a 0xb342c982030d6e) (w 0x14c08783350532 0x17c08f8354821f 0xe8c1d383ab0062 0x21fc1198b47039e)) (q (w 0x211c14e82a10f86 0x43c1c68af9078a 0xcd456584bb0b26 0x43e38086fb00a6) (w 0x47e0878a550071 0x1c0c08782530071 0x4542ad82f28407 0xb44369823591de))) (q (q (w 0x94e0298441061e 0xb46166891f0da1 0x94c16883df0dc9 0x47c029810f0072) (w 0x175457582a08073 0x2d417a8ae9108e 0xb9c5e48b53161e 0xe41018af90486)) (q (w 0x1b92101c0530976 0xa641668203123e 0x43c029811f0072 0x2c9a01ccbb30e02) (w 0x15e42b784550206 0x43e38181490e06 0x1aa434881610129 0x1bec01c810f136e)))) (q (q (q (w 0x8041e184de812b 0x47e3ad852d0746 0x47c27a86270b4d 0x5844e1846f1092) (w 0x1adc39a85c70052 0xc3c12180950e4e 0x12ec1ea80390b26 0x1b9204ac10f00a6)) (q (w 0x1aa41ea80290116 0x25401c8053021e 0x22e3818095040a 0x2563678515142d) (w 0x266414b83f711bd 0x2b9414882cf0b7a 0xf5401c80530d52 0x43e22a808b021e))) (q (q (w 0x22c22a830f0129 0x22e381810f040a 0x2561ea8593113d 0x13ec0098a490b11) (w 0x90c4298a8d1462 0x18f435286b30976 0x2540228161112a 0x43e01c80530116)) (q (w 0x97a0a4c4bb03ad 0x12ec2b786ef03ae 0xe442f42038b0e 0x14c045810f0406) (w 0x15bc0a486fe821f 0x43e22a8053021e 0x22a0a4c0250dc9 0x14a45834095812a))))) (q (q (q (q (w 0x80e25d858907a2 0x8160a480450da5 0x117c1c284d310e1 0x80a129c97915c6) (w 0x27b2101c3a30786 0x80c55a829f15da 0x164c121822b04a6 0x1622101c4bb07aa)) (q (w 0x80c0a4422b9006 0x14c01c82050232 0x1aa4101c0950116 0x284c1ba87da840b) (w 0x63406e848506b6 0xfdc34883ff11be 0xe42b4846d0b0e 0x57c08782030116))) (q (q (w 0xf541028029012a 0x2302045c03900a6 0x11540454095808a 0x43e41b808b8df6) (w 0x22c22080810da5 0x454185408180a6 0xe404580810da6 0x15bc0eb86fe8103)) (q (w 0x14c25d80810882 0xd4450142038116 0x95c14b81b0840b 0x8120d8c861001a) (w 0x11040d882058226 0x80c04580391112 0x20414c810f059e 0x9cc3cb408180a6)))) (q (q (q (w 0x160c102800c821f 0x16dc33e88891762 0x80c220856f0102 0x2ecc38080390116) (w 0x20607289048073 0x72c09081670455 0xe437b408b839e 0x48640c86a28073)) (q (w 0x17a0d8c34d0c15 0x4c02f420382da 0x28445468a3113d6 0x17e25d82430336) (w 0x4c0b183ab11a1 0x2a34518805f13d6 0x12ec121819b1422 0x85c25b8aaa80bf))) (q (q (w 0x181c3ee8ab5043e 0x270c305881305d2 0x12ec1218a4702c2 0x87e022831a840b) (w 0x8ae1518975039d 0x1c0a129c9d30e05 0x14c01c88270fbe 0xe740ae835e84bf)) (q (w 0x15e42d684230202 0x1b5c38186ad0ae2 0x13ac47f415d89d6 0x2c4c1868217101e) (w 0xcac05d81611386 0xe42c986fb02ba 0xe2148c0530782 0x1c0a14bc3c102ba)))))) (q (q (q (q (q (w 0xf0401c802912fe 0x17dc39342d180a6 0xa4414b82d10e2a 0x1882148c3c10072) (w 0xa4437c88b50f0e 0xe428f85930782 0x3214bc7c30523 0x12f440587af0316)) (q (w 0x2aaa0c5c8c9009a 0xc3421282170c0e 0xc7c23782e917d6 0x225443a89c302c2) (w 0x1b4c022889e85a3 0xa4414b83d50b26 0xb4416c86ac85e7 0xe428f85930782))) (q (q (w 0x1ac2168c0530da6 0xb1e163800b05b2 0x14c25983c10e31 0xc2c1e08ae48617) (w 0xb4425984b9058e 0x14c14882f30da6 0xc1214bc6fb052e 0xe342c682eb1502)) (q (w 0x1acc2da89c8858f 0x161437242d18dde 0x1b4401286a485e7 0xecc01286ec860b) (w 0xe42da881e8617 0x1cc17986ee8657 0xcd625384b30da6 0x164c36888c10665)))) (q (q (q (w 0x4f40c543338ade 0x277411c881102ae 0x21419985930dda 0x74410b81a6810b) (w 0xb420c5c16f0f4a 0x242042c333010a 0x16342c480bb05d6 0x147c163818b010a)) (q (w 0x18cc32b85870072 0xa5c18386370c1e 0x21614880530b26 0xbcc0c5c4d10ddd) (w 0x21425384b3034f 0xa5c01c80530666 0x7461998038810b 0x16340fe805b02f1))) (q (q (w 0x11bc0c981cb039e 0x2b6c4ee8029153a 0x14c2c981d10656 0x1804042833507aa) (w 0x14c2c983070c66 0xa4414b80390a3e 0x1daa042c6fb1766 0x28c44f18031078a)) (q (w 0x17dc39a42919596 0x22942718b1a852f 0x12f41af854d174e 0x2aa4054804d145a) (w 0x1cbc3eb88c90aaa 0xa5c28587df0c4e 0xe402985930522 0xf54042830f0532))))) (q (q (q (q (w 0x2d4423404d8ade 0x2b2c33387a5144a 0x58455d887c858f 0x14c163804d0176) (w 0x13604282f905ea 0x22ac32288171795 0x134163c7030b5a 0x27c2026c03904be)) (q (w 0x2fac212425f907e 0xbd430f858d0626 0x25f448242f385f2 0x1acc34d81031336) (w 0xcce50382f2860f 0xe428f8085009a 0xdf41e18774866b 0x1634189846108ca))) (q (q (w 0xc4e23982f905ea 0x21402683351546 0xcce25c8332866b 0xe428f804d066a) (w 0x2aca026c08500a6 0xbd44f1829102d2 0x66c0e5801305f2 0x97a148ca310966)) (q (w 0xbe417a86150946 0x97c06f88a884bf 0x66c0e580130522 0x94c38184b31462) (w 0xe428f85930782 0x37e026808500a6 0x1d52129c31305e5 0x266c0e589990326)))) (q (q (q (w 0x1fd42c7869503fe 0xf0412981f505d2 0x21406f87c3009a 0xccc02980390a3e) (w 0x14c01c851f01be 0x21bc379404d810a 0x147c2c988b509a2 0xe41e086f901bf)) (q (w 0x20ea129c04d03ff 0x2b2c018876b0176 0xa0441d425f878a 0xa8412f81c90b1a) (w 0xe341e28af9108e 0x2442c4425f9596 0xa461df81788123 0x163416a8b2d0396))) (q (q (w 0x2a3c55a83d085e7 0xc4e238858885f3 0x2fa04fc09f0541 0xc4c04f82ed1302) (w 0x163416a8b2d0396 0x97c179846f0052 0x8042c440bf85f2 0x2fe05f82018b1a)) (q (w 0xf42148c4b90521 0x1daa176c5890732 0x27c5d78031023a 0x2cb414881c905da) (w 0x12e42c682d504be 0x540e4409f817e 0x443ea4015803a 0x219c0ca801507a2)))))))) (q (q (q (q (q (q (q (w 0x97c2c682d5013e 0x147c2c983d50402 0x13404280530072 0x4637d8bb304a6) (w 0x25242d9856f03dd 0x7601381e2802b 0x1be400ac0150071 0x24040c4801c809b)) (q (w 0x13200ec4e7098e 0x46008804d8782 0xe40298907104d 0x572042c6f9094e) (w 0x27e01c86fb148e 0x24144be807f1255 0x40c4cd80cb02b6 0x256404a88010d1a))) (q (q (w 0x27c17380450db2 0x14c2c9831b062e 0x2561e080110072 0x1b9204fc0df0071) (w 0x2fe01c84d1012a 0x1c0c3ef8a2f052d 0x32e02980110072 0x1a6c1838889124d)) (q (w 0x4b44be40df8d66 0xdcc34882571336 0xf9c1fb834b06be 0x37c464857f07c6) (w 0x256414f80e503ae 0xc3c2b78039148e 0xc5c06582e70b0e 0x1bec05f801100a6)))) (q (q (q (w 0x9342d340cb88aa 0x22d422a88ab145e 0x14c01c851f0b26 0xe341e2884681bf) (w 0x742ed411d853a 0x15642bf802906be 0x169c2d286b30a22 0x1bbc2da87f3004a)) (q (w 0x762b7803900a6 0x47400e88b70dc9 0x164c517850305f2 0x14c1e080390a3e) (w 0x4405f80cb01be 0x2fe26886ea803b 0x1c9a00ec4550039 0x1be2065c8210b5a))) (q (q (w 0xee200ec3c1003a 0x1c0c37c80390b5a 0xf04008831705d2 0x7fa0aec01d03ea) (w 0x7f42c641899356 0x277454e81930396 0x14c2c981d10656 0xf0437c81ff0312)) (q (w 0x1be20c4c01d02ba 0x4410083c101be 0x540c4815d003a 0xc5a00ac3c10df2) (w 0x12e4008803911fe 0x1b4a00ec053002a 0x4404a801d043e 0xe40d386d2803b))))) (q (q (q (q (w 0x2ecc02984b3094e 0x14a00ec015003a 0x1dcc5164095904e 0x37c336805281bf) (w 0x540088039012a 0xf040424011803a 0xe2008c011002a 0x763e1801589d6)) (q (w 0xeba042c039058e 0x19842c6831517d6 0x1eb204ac8950c3a 0x25436c856f0766) (w 0x8c411b801d010a 0xe428f80530482 0x1540e6401d8022 0xa0454482d1032e))) (q (q (w 0x2442c680bb017a 0x18642e988b10ce6 0x13741e280390a3e 0x156029838d0022) (w 0x1540f588ad0ddd 0x44117803903a2 0x8e44ee82ae80ab 0x164c0e8830b0656)) (q (w 0x27c23780550ade 0x90404a401d803a 0x1c82042c2370462 0xddc3d640918eda) (w 0x21436c80910ade 0xe428f8053002a 0x1b72048c01d0022 0xf3c1684095879e)))) (q (q (q (w 0x1540b787d1012a 0x2b6a02ac03900a6 0xa418285930656 0xf040298055012b) (w 0x74048809f017e 0x209c1e086f90072 0x39c4a2401d80a6 0xe202ac5d50166)) (q (w 0x5c43e3409192fe 0x24438b89df0052 0x5438c87030336 0x14c00e80390196) (w 0x1f0c43f40158782 0x2b2c1c6811d0426 0x214008409189ba 0x27e02980390a3e))) (q (q (w 0x27a414e88810b19 0xe205ec4dd0336 0x1be405e80bf8316 0x14c0088593013e) (w 0xc442c6409f8782 0x1c542688a2f0dd6 0xf0400a809f0e46 0x14c00e80110072)) (q (w 0x764bf8734802b 0x275400e8085017d 0xe400884b30a3e 0x5437d8bb300a6) (w 0xe42858150802b 0xf0437c80150e06 0x15fc1fe835e803b 0xe8446d409f8a9a)))))) (q (q (q (q (q (w 0x109c225845f06be 0xd7c27289b4817b 0x23242bf87af013e 0x161c0e885851016) (w 0x142c25e80a9017a 0xe4008822f002a 0x4400e80850df2 0xe41e0851f00a6)) (q (w 0x2f626886ec813f 0x1b94369804b0d51 0x8bc05e816f0fa2 0x4400e80850df2) (w 0xf0401c851f00a6 0x21404f8095013e 0x4401c851f00a6 0x1d82025c01d0782))) (q (q (w 0x5428580958f72 0x164c04886f90532 0x14c008801d0096 0x1b9200ac3c10072) (w 0x21400a802902a6 0x14c2c9804b0122 0xf0400880390a3e 0x1862008c6fb003a)) (q (w 0x1340084015957e 0x8c426140118dee 0x36a00ec1611386 0x2cfa01ccb8900d2) (w 0x2ba41e3864f085a 0x58c1ca895911e2 0x136161897a8097 0x2512029c74d0021)))) (q (q (q (w 0x1a60b086770c86 0xb9416f83e514b2 0x1aa411f867702c2 0x24638086fb0dfe) (w 0x27e2e384210021 0x32026c04d1791 0x14aa05ec06500d6 0x1f8c37e818301c2)) (q (w 0x15bc00885a50ab6 0x1c0438185931172 0x27c369809110de 0x2c9a048c6e500a6) (w 0x2442bc856f022a 0x24622a80910452 0x27e20e86451725 0x1a2029c0530d51))) (q (q (w 0x5841f2828505be 0x2c424b86fe80d3 0x1c0c3698bc907ca 0x136c3d740bf82c2) (w 0xed4041822d0b56 0xa841af81930a22 0x53c08d826b083e 0x2c405b840f092e)) (q (w 0x1c8c36c87271792 0x15bc008809f017e 0x27e02981190122 0x24205fc33b0a65) (w 0x2f8c00840cb89d6 0x240c01a808881b7 0x3405f8b5d0dfa 0x222406d837912d6))))) (q (q (q (q (w 0x442b783d50b26 0x1bfc0b086d30a3e 0x27c02980910196 0x105400840538df6) (w 0x1e52048c0910113 0x2bc420b809f80da 0x1e5400640bf87d6 0x2fc00840cb89da)) (q (w 0x245a05fc0910d52 0x186206fc06b00ea 0x39e2e7838d1356 0x68c2a8884d0162) (w 0x3c14f82a1042e 0x25ac33d800d01ca 0x1bfc36987030b96 0x164c06d835d0e02))) (q (q (w 0x2fc048830f0ade 0x15bc0ea82ac801f 0x3c04882bb022a 0x1b3a007c0910d0a) (w 0x64c20140918a2a 0xd2c1f380e50542 0x36c05fc56f0a2a 0x20b206dc6d3001e)) (q (w 0x2d8c008411b87d6 0x143208ec0db0452 0x36c007811d0696 0x47415d8234823b) (w 0x36c2af80db001e 0x14c372400f8022 0x14c268800e80a7 0x1b4c05f8be280a7)))) (q (q (q (w 0x14e0298011017f 0x45406dc77f0a19 0x3c0bb8053023b 0x16cc1b5405380a6) (w 0x3e008800f00a6 0x14e173816110ed 0x278c072877f07cd 0x1b4c37f800f0ade)) (q (w 0x1432007c011017e 0x107c40840bf8682 0x3e008800f022a 0x10e5eb80430a19) (w 0x3a0a7c4210e05 0x1dbc4ab400f88aa 0x1c9a0a8c56b07d6 0x29020aec2e70842))) (q (q (w 0x29dc18c831b1132 0x170419241719626 0x1b942088af102ef 0x3c382845b0eca) (w 0x21241af84610e02 0x40c5b741898e02 0x11942838461084e 0x1b4a0c4c6a90312)) (q (w 0x109c47381c5131e 0x1c1422d811907ee 0x118a0c5c0e5001e 0xc40c587b70bc2) (w 0x2124317812910da 0x1c1438080bb0562 0x6240c5c00f0dee 0x1bc03c865c8313))))))) (q (q (q (q (q (q (w 0x1b9423283a10a0e 0x1c1438083610eca 0x7a437241a3801e 0x1e4327809b04ce) (w 0xe8428383a300de 0x1aa431781a308c6 0x3c38287010316 0xca203cc18906c2)) (q (w 0x424097409b8b76 0x2cd41424189857e 0x24c264418b850e 0x21a404c41a3900a) (w 0x2bc0b841a792fa 0x5c600787050312 0x13b4085c0c50215 0xbec504417182e2))) (q (q (w 0xd642f681710da6 0x1aa41ea88e711ca 0x5c600787050862 0x1a44037826b034d) (w 0x1c0c20881710752 0xf141d0862f0f86 0x3c38286a908ca 0xcbc1c68a2282e3)) (q (w 0x11f438186d31356 0x5c437282690136 0x1c14317843108ca 0x26e23086a9001e) (w 0x1c14218836308c9 0x1bdc04d84610176 0x69a03cc079001e 0x26e135897d14d2)))) (q (q (q (w 0x13b400680d10311 0x15dc3a782ad04f2 0x1f3c2974171857e 0x93c08a87a68313) (w 0x40c0b841a784b6 0x17cc18a8ad08393 0x2edc50483d1050a 0x1b4c17d8859000e)) (q (w 0x26c38083c50392 0x1a44381806f0822 0x1aa41ea81630f86 0x1aa20e8c00f0e0a) (w 0x16540c441c98392 0xf4400d85cc8313 0xdc50480070bd6 0x18e419041d5878a))) (q (q (w 0x55c0c4813f0e02 0x109c22e810303aa 0x2bc4007870507aa 0x55e35481d10dca) (w 0x26403f87911479 0x2bc4283806f04ce 0xc8204cc3a10dca 0x55c22f809904d2)) (q (w 0x1b9457881c90da6 0x26603c86a903a2 0x279c5e984f70c21 0x55e1c8818b01d6) (w 0x1c0421e88d50e05 0x55c3f1884c8313 0xf4400d85910312 0x1d0c3e881fd078a))))) (q (q (q (q (w 0x1a44133847d0da6 0x57c05d87050dca 0x1e4007809902c2 0x3c38240798dee) (w 0x40c0b886d28133 0xf1443541578d52 0x48c094803110da 0x55c05d83d502c2)) (q (w 0xaec4888b608247 0x48c36986e50ac6 0xbec0ea412380f2 0x55e09183d50132) (w 0x79c117877b0e09 0xb2c094816700a2 0x46405d81610fa2 0x129c007830f02ae))) (q (q (w 0x55e091829900f2 0x4fc3a041718dca 0x99c12784a103e6 0x11b4578817f0642) (w 0x2bc42b9810302ee 0x3c3548b6113ee 0xc820bbc4a708b6 0x9a4354818995e2)) (q (w 0x5c603c817102ee 0x5de05d801b07a1 0x27dc244846f0065 0x10f4104403396c2) (w 0x7f405d851d0bfe 0xcc28f87430fa2 0x3944a9835e8067 0x15cc1c884230822)))) (q (q (q (w 0xcc5ad83130e06 0x1d0c3e883f702ee 0x55c0b881190176 0x1bdc091807908b6) (w 0xd7c22980da8067 0x1ad436f81090822 0x114c05f40798846 0x104427b835f1086)) (q (w 0x108c03c86d30dfe 0x228438040798066 0x1e40b0862f0322 0xcf203cc0990066) (w 0x2d642b0818f0846 0x2fe08482bd1266 0x1c0442285070a5d 0xfdc08a848e81b7))) (q (q (w 0x1bfc27b80db017e 0x1e437286d30e02 0x264019846908b6 0xfdc5e740798e06) (w 0x1bfc3fc89c9084e 0x170437286d30e02 0x26403c85870f86 0x29e203cc00f08b6)) (q (w 0x22440cb40bf9122 0x12443338283016a 0x13dc0b784a90d92 0x1c1438086ff0dfa) (w 0x1e6007803300f2 0x2d62b98829142d 0x19041e84123822a 0x8bc05d89a71596)))))) (q (q (q (q (q (w 0x1b944e483270d52 0x170438187c30b12 0x3c36987010246 0x26403c803308b6) (w 0x48e229815a80f3 0xbba0abc1150ee1 0x56e142828702d2 0x64423283a906b1)) (q (w 0x5c6215843102c6 0x5de20881570439 0x1a440b1817108c1 0x1c143e1870302ee) (w 0xaf447d4171801e 0x1e436981710dca 0x87438141718066 0x4544c482ed02ae))) (q (q (w 0x5a40b7816d0d22 0xfdc05d87d112de 0x1b4c2bb81710d52 0x1e428f803308b6) (w 0x48e091835e80f3 0x40c0b8c771142d 0xd7c2138b5682ef 0x2a1401b8b42831f)) (q (w 0xcc20c8c48705f6 0x16244e8836714ba 0xa1c1e8818b0646 0xf140c88487050a) (w 0x218c06d418b9596 0x134c19840db8a0e 0x5dc38189ab0b12 0x62c05d86a901b6)))) (q (q (q (w 0x1c1438083d505fe 0x6fc56840db801e 0x2edc2ec828707a2 0xdc14e800710b2) (w 0xf141ea870101b6 0x36e565800f0e0a 0x1e8c1af813f0735 0x9120bbc4110846)) (q (w 0x97c4ff82810e7e 0x5dc381858d1356 0x62c05d86a90206 0x1b9424383d505fe) (w 0xf1406d851f0322 0x62e565800f0e0a 0x59c3818b870df9 0x1bfc143883b0cce))) (q (q (w 0x147c0c58a2f000e 0xcc03c83d501b6 0x36e51a84be80f3 0x11fa0c5c0790ded) (w 0x13845e241bf88a2 0x320e4c46d097a 0x10a0e8c2db1266 0x94457e4043889a)) (q (w 0x258c0c2800c83ab 0x16fc0dc41d78ae6 0x9bc32341b987da 0x15dc0d3847c83c7) (w 0xbac30c41a78576 0x20c5f141e985c6 0x15241cc40838fca 0x7ae05d83d10b12))))) (q (q (q (q (w 0x27120f7c44317ad 0x366081813701b2 0x4dc09980c509d9 0x4de1f689728267) (w 0x7d60ea8bf303e5 0x7d412e817d00ed 0x564006407780ea 0x7d6221879a82fb)) (q (w 0x7fe006810712a5 0x10ac472885b04c5 0x14b41d384f88413 0x5a424084cb0a62) (w 0x20d20b4c4b102ce 0x10e226804304ca 0x2c62055c0ab1395 0x87e219859b087e))) (q (q (w 0x6fa114c0ef1661 0x24220dfc46d0ace 0x57c57f422d8792 0x8e619d8b04846b) (w 0x11e22c8397008d 0x2f8a11fc4ed025d 0xafc3614245899e 0x4043f6823e849b)) (q (w 0xaa2128c0d5057e 0x96c2784253835a 0x1e9a12bc1e708fe 0x976420832104b6) (w 0x1fb400681ad11d1 0x99c05e83f284bf 0x144c1e3879c84c7 0x9961e480ef0f66)))) (q (q (q (w 0x97e3f6826304bd 0x2df209cc0d50271 0x99c1934263891a 0x82c0a6841f00f6) (w 0x15cc21085c10156 0x159c236818508a2 0x1864539826080f7 0x4ec0e285f48157)) (q (w 0xbfc16b842b053e 0x2c41418019117a 0x7e45a8413b850a 0x82610487f8829b) (w 0x82e27e84310b2d 0x1c4a130c13b1499 0x1e4387429180f2 0x8cc5318b14852f))) (q (q (w 0x97e15d825e8533 0x26ac30c887f1455 0x28d400a42ad871a 0x2fa441e8288802b) (w 0x173a144c4f7029a 0x1e4a108c60d0422 0xaec155832104ee 0x166c0f8859884ef)) (q (w 0x3c38c42ab9632 0x1e438f42af8e6e 0xac600887130e52 0xb1e36b800f0dc5) (w 0x84145855d0c2d 0x9a415d81db03be 0xca010c1af08ce 0x2a45f141af8842))))))))) (q (q (q (q (q (q (q (q (w 0x7262b081c883b7 0x1c42165c0790e19 0xd5c28242d180f2 0x2a5216bc6530caa) (w 0x16fc1b542ed85d6 0x29cc14e42ef8dca 0x3c37442f39102 0x3c39442f98dea)) (q (w 0x43456743078e2a 0x1ac207800d06be 0x4ea035c1e100ca 0x514370410d85c6) (w 0x51617d80068277 0x7861728ba912ed 0xb0e17f82c3158d 0xa0c01b81450549))) (q (q (w 0xb9c17d88f91792 0x2264577880e828b 0x148c292808e8617 0xc4e2ba8276811f) (w 0xc5617d8bbf0f19 0xc5e398800f0e2d 0x8637280210da5 0x1cea194c0990df1)) (q (w 0x1c0a195c71b001e 0x109c24f432f835e 0xbec3c689a50326 0x1be419787c48663) (w 0xcce1ea8850865f 0x7243d0432f865e 0x1e456241c98cda 0xcbc21086f70392)))) (q (q (q (w 0x11ea0e4c7030dfe 0x9b607782a104da 0xcd60b083c90981 0x1be20e4c1c910a1) (w 0x56a0d7cb6d035e 0x2ec3a1862905aa 0x52c2a487130b92 0x442598a2f13c6)) (q (w 0x24f41d3811e8297 0x13dc25980bf0466 0xa243e8816f050a 0x2e5c25987070176) (w 0x1084259818a817f 0xad208fc1c9035e 0x1ff409d881d017e 0x1084008814b023e))) (q (q (w 0x296a05fc1c9035e 0x52e33b82e505be 0xa0c0fb82f514b5 0x1a40a5831d0632) (w 0x2072034c67702c2 0xcd437c414b8022 0x2fe0d780bf023e 0x2fc04c84210295)) (q (w 0x4438240bf958a 0x2fe05f8702823f 0x1f8c066807b0df9 0xcc2c9845b0a3e) (w 0xe7c5f1407b9226 0x13c03d814b8e02 0xcc110815f0d22 0x1b4c2c8828503d2))))) (q (q (q (q (w 0x1be437f86e51226 0x540e28a6e809f 0xa140f48a350156 0x2164223858880f7) (w 0x13c05f415b8b32 0x147c2e08326809f 0x52c2c9845b0b0e 0x3ac11a869104ce)) (q (w 0x1bfc37280330156 0x164408689ab0df2 0x13e02780b7017e 0x1be437281a70da5) (w 0x2b1a027c04f0157 0x2c64328881512a2 0x1fbc10583c70606 0x166c06d80b70e3a))) (q (q (w 0x21ea0a5c613085e 0x69e2178227137e 0x1c7406d814b0f32 0x10bc30989bd0b36) (w 0x1f0c05f804f04c6 0x52e194804f817e 0x5ce4d480ef02e5 0x1f4c369856d04ed)) (q (w 0x6be37f86e50e0a 0x16602c82351749 0x13c0a58173035d 0x443894173817e) (w 0x2c406b80ec835f 0xb9c5be83e505ea 0x35e0b08a0d132e 0x35c076c38d0619)))) (q (q (q (w 0x265c4e18a0d0426 0x52c0b982e702c2 0x52027c0bf009e 0x1bf40ba80f700c2) (w 0x884380815f089e 0x186452d84a70412 0x174c2ee861d0c3e 0x35e4d5810d1436)) (q (w 0x1aa07bc4af0411 0x103c20f809b03b2 0x57c34882690642 0x35c07b87010442) (w 0x187c30e828702ce 0x1b940198a5b0c32 0x4344d58a1b0df2 0x2fc02780ab0652))) (q (q (w 0x39a035c0bf0f86 0x1c7413280db016e 0x10bc3e183c90b36 0xab206bc3450c26) (w 0x3bc15081a10a26 0x16207bc0d701cf 0x57c12e860b01ca 0xaec5f1869108ae)) (q (w 0x1c14369825f0ae2 0xf0406b81af0dca 0x2fc027806b01ee 0x1c0424c86e480b3) (w 0x2fc02c80d70e0a 0x3b202cc04f00d6 0x270c50680690426 0x1641738161132e)))))) (q (q (q (q (q (w 0x2fc027806b01ae 0xc8c2c8807a809f 0x2fc1f280ab00b3 0x23c2c440698652) (w 0x19541ab859700fa 0x6940b2829d0ca6 0x5c2f185fd0c1a 0x7b400180010026)) (q (w 0x164402c861d0c32 0xf4451a8323050e 0x2ac19480590036 0x4e034804f017e) (w 0x5e37c80210dfd 0xc341883b05ad 0x16430f861903da 0xca451a83230b22))) (q (q (w 0x2fc0098701002e 0x1be417786f68007 0x5e20a86fa8027 0x4c37d401b8dee) (w 0x13c00d40138e02 0xd1a001c0030176 0x192414d8495044e 0x21341a780010a26)) (q (w 0x2a0406d40019436 0x162426687490002 0x619484af09ee 0x1b9413485bf064d) (w 0x4010c7010df6 0x2ac50d8ac88003 0x2c405b84f70fde 0xc05f804f0002)))) (q (q (q (w 0x405d83290026 0x602780bf0006 0x1b943e983130da5 0x4e5be80038dfe) (w 0x1b9438283390da5 0x1b4a02cc6fb0dfe 0x1bec034c6e510ba 0xec2ca877880d7)) (q (w 0x4c05b80031352 0xab2001c0bf0002 0x26a407782a1042e 0x4c05b800300b2) (w 0x8405f804f0002 0x144c1164003809e 0x3bc50d89ab05fe 0x2a0430f40139352))) (q (q (w 0x29d459b83590c9a 0x1d245ce84f70fde 0x1aa010c343095e 0x1b4a009c0210026) (w 0x1bec372870508ee 0x4001801301ce 0x212a000c04f017e 0x10540d74003974a)) (q (w 0x1f0c00040138782 0x29940f44001817e 0x540e08a5c8043 0xfe427e8436802b) (w 0x18742cd85990cca 0x29d4497403b9632 0x8cc27f89a70b2e 0xc8c03584bb0076))))) (q (q (q (q (w 0x543e8403b946a 0x2ec1918acb090e 0x1bdc05d89610076 0x2fc000845b082a) (w 0x13e58c815a8077 0x86130810d0041 0x26ac2438015050d 0x216433f40158a92)) (q (w 0x2c6452f89d70fee 0xc2c1768ac70556 0xc8c0f5405982de 0x114c5f1406b8176) (w 0x16437e81db023a 0x13a02cc6d30e02 0xc9a03dc7ef071a 0x1ec14c87ff0106))) (q (q (w 0x16428f84bb0b82 0x164c2c386d3022a 0x1bec3e186e50df2 0x26ac010801480b3) (w 0x12ec0354015890e 0x1640c586f70972 0xec37c86fb002a 0x842010c001017e)) (q (w 0x1d241e485d500b6 0x12ec06d861d0c32 0x1fbc5458bc9146a 0x17453a83ac8077) (w 0x10fc14c893d086a 0x28d45e4821f0076 0x13ba01dc7ef0976 0xb345734059886a)))) (q (q (q (w 0x1c043e186e510ba 0xea02dc0bf0002 0x1a2201dc45b04da 0x173c2c58b450502) (w 0x174c30c86630bf6 0x2dc02c87ef0976 0xa02ec7c30162 0x87c02e829900ae)) (q (w 0x1643f784bb071a 0x2762001c45b0f86 0x26a442780ef0e8a 0xec05b80b10006) (w 0x2fc000802100b6 0x69c38e87988007 0x184c4de842f01ae 0x1a4412a83268077))) (q (q (w 0x13c4b485c105a6 0x36c01d851f0fde 0xcd400a859b0dca 0xc37d8613085e) (w 0x2fc2c385930042 0x12ec23a40038002 0x860018328802b 0x2702009c0030026)) (q (w 0x174201dcaf70b02 0xb9c00e404f8022 0xc9401d82cc803b 0x1c0400e86e50b6a) (w 0x405f87050df6 0x7600180210026 0x173c0cb823b039d 0x2a2c25d812501d2))))))) (q (q (q (q (q (q (w 0x5ac59c81ca8077 0x8e4006405b8976 0x115c05685ab019a 0x15c42368be30a2a) (w 0x444580405d8fda 0xf1c0b4800d1702 0x1440e38167005e 0x1fb4207803b050e)) (q (w 0x67402d403b8a92 0xec0588281032e 0x17437f84690a92 0x163417182290da6) (w 0x14c37e815f0d22 0x1bec1fa80150362 0x147c25d8af90e0a 0xf54009804f003a))) (q (q (w 0x2fc00080030042 0xf0435f40018d52 0x278c46b8ad88007 0x88c4a340138ff2) (w 0x7652a8000802b 0x4cc07e81070195 0x1be201dcaf10043 0x7637d86ff003a)) (q (w 0xafc099809f01f5 0x40c000404f8002 0xec4222801480a7 0xee01d8000802b) (w 0x6e00e83c10035 0x16e00087470e09 0x19d202ec0d50001 0x200ac5b3002a)))) (q (q (q (w 0x1a743a8806b8fd2 0x1b4c128800080f7 0x408c800480fb 0xf3424484210e06) (w 0xa12002c32900fa 0x408c8283054a 0x23e1f5899c8107 0x86c2ce8427111a)) (q (w 0xdc04182df062a 0xa7c07281e10f1a 0xbec1e684890002 0x259c3e1800500fa) (w 0x1f4244801b000a 0x1be41f5803a800b 0x27e00282f90002 0x2ae2f3860d11b1))) (q (q (w 0x1812056c0f30105 0xa0c00c80010232 0xe3418440b1850a 0x2b414f82a1042e) (w 0xa1400c80ab0c6a 0x6600081190506 0xf2055c0050dc9 0x4bc24984ed027a)) (q (w 0x1ac179820f01aa 0xbac31180e501e6 0x1404f801905c6 0x2bc40a78489079a) (w 0x1b4200cc0010156 0x6435d86bd171a 0x27e0008119000a 0x402d846b0dc5))))) (q (q (q (q (w 0x170408286d280b7 0x116c0c48325049e 0x16c00084890036 0x46400280190d76) (w 0x6604f84210002 0xc8419282690b81 0x2bc42c9845b00b7 0x6a055c001013f)) (q (w 0x1b940008421013e 0x1624480050032 0x262a00cc3eb01b1 0x6c0028033000a) (w 0x135c32740058912 0x2c4574842d0852 0x17a451282e7009a 0xf3437280010232))) (q (q (w 0x245200dc4210e06 0x5a026c5b3101a 0x1437f401b8036 0x7cc09f803c813f) (w 0x394127825b025e 0xc3c31183210926 0xf244fe403d95e2 0x46409c803d0163)) (q (w 0x284406a8af1079a 0x4382846b16c2 0x1c0c4d5809f000a 0x1ea00dc01b0842) (w 0xca201ec6fb07de 0x1b9200dc07d0036 0x1084106407b8f86 0x6c055803c80fb)))) (q (q (q (w 0x403e8af10842 0x1f0c377401b9316 0x1f604c801a807b 0x40c06a827f0d19) (w 0x51401e8a5f0126 0x1b94000811907d6 0x6c1ea807d000a 0x13b42ab8886813f)) (q (w 0xfac02e81310a4e 0x6c47c80e50002 0x176372807d000a 0x27c02e84210dc1) (w 0x27e20a86ea80bb 0xdc0418421169d 0x1b4c1e682fb11f2 0x17603e805d013e))) (q (q (w 0x1f602e80330035 0x3d436485f916f5 0xdc3818b6b000e 0x408c82fb0432) (w 0xf5403e801d00ba 0x40c0fa40078036 0x1c36c801d87da 0x6c03e80050002)) (q (w 0x1c00e86ea800f 0x6c03e80050002 0x1ec00d83d50652 0xbec2458598800f) (w 0x1c002878d007a 0x1c1437286d3065e 0xca002c01b001e 0x14578801b0032)))))) (q (q (q (q (q (w 0xec00d40078002 0x641f686fa8033 0x14003801b0002 0xcc1f5806a800b) (w 0x40028109057e 0x1d7402740078036 0xf540038001000a 0x28dc34940058036)) (q (w 0x2003c6d50dce 0x290c3734019976a 0x1416580790daa 0x6f456f80008037) (w 0x7600d800500a6 0x40c00080870191 0x7400281bd0002 0x1c0818b1e803b))) (q (q (w 0x6f4000801d00f2 0x40c13f401d800a 0xa143fa80af0d42 0x7417c82b1179a) (w 0x1400783d50002 0x2b2c1e28190803b 0xbec542815d0e12 0xf5436c83070dd6)) (q (w 0xd4455b4033800a 0x175c504809d001a 0x24cc0c98a8515ea 0x1e3424382fb0206) (w 0x6c36a86e7000e 0x741f580790522 0x408c81bd0066 0x1e00783d5000a)))) (q (q (q (w 0x42400dc95317c5 0x62c00385770002 0xfac0c540078df6 0x1d740038001003b) (w 0x1e1ea8001000e 0xfb400281bd1389 0x1d8a019c001000e 0x400380330aee)) (q (w 0x3409b8a988067 0x1c01980c501a2 0xd4419840078002 0xf5441383290da6) (w 0x2019c005094e 0xde00281bd138a 0x400c801f0f1d 0x6f400380370066))) (q (q (w 0x70c3c64019800a 0xca436986f7126a 0x408c801907d6 0x66002800707aa) (w 0x2e1c1fe810b1189 0x43e187030ac2 0x19b4236828b0f42 0x7e0028827094e)) (q (w 0x1f0c00f8a150e05 0x1e84413866d0152 0x1b9400280070032 0x13dc0098004800f) (w 0xb440fa87268027 0x5da00cc0010206 0x53c00c80010206 0xb443934019800e))))) (q (q (q (q (w 0x5dc00083eb07da 0x1c00081030032 0x16241b089188033 0x1e6c229844d06be) (w 0x2be451789df05fe 0x40818005090e 0x1622019c6ff003f 0x147c01940379232)) (q (w 0xee0c5875c8067 0xf54000803307d6 0x2f941e940198032 0x11341588b810ace) (w 0x4643cd844308a6 0xce000800f07aa 0xcc1f683eb0561 0x278c4ef80e5062e))) (q (q (w 0x400c80338e6e 0x66002800f07aa 0x1c941af841d052d 0x1e6c20d8453089a) (w 0x408180130e72 0x1c8c21082ca807b 0x6401e87350836 0x1bfc009801e8033)) (q (w 0xf5401d40138032 0xcc009800107d6 0x1400783d50002 0x40c00d40138da6) (w 0xfac00980198ae6 0x295437d818b0002 0x482009c0010026 0xaf42bd8279003a)))) (q (q (q (w 0x4c00380010212 0x4c2bb87630df6 0x103405240138002 0x2a423684e1138e) (w 0xd840c7871c8037 0x162408185911232 0x6e437d838d1356 0x1c0c05484b90976)) (q (w 0x1e84413866d0036 0xca40008007094e 0x6e002801307aa 0x209c00d863b0da5) (w 0x400380130f42 0xbc0064007800a 0xb6c060809d124e 0xa0c34a871702ce))) (q (q (w 0xb9c5e487f50cd2 0x408c86e901aa 0x1457c83cd000e 0x25ec0b680a08027) (w 0x213c00081191792 0x6f400986e5000a 0x1b4c1e6814f000a 0xb0c51a4013802e)) (q (w 0x1be200dc0010232 0x107c040401d800e 0x89c13d401f8c46 0x231c14d83c707ae) (w 0xf2430c83810b9e 0x121c4d9842f0036 0xbe002884f15f2 0x7401782450e09)))))))) (q (q (q (q (q (q (w 0x2112019c701079a 0xe0455a8705003e 0x7a43118a7d01e2 0x14019851f15f2) (w 0xf34187801d005e 0x213c00081190162 0x7e1e6801d000a 0x73c1d589eb0405)) (q (w 0x8cc5a381951046 0x1442780010232 0x5c00e8033003e 0x4e369814f0026) (w 0x4c00fcb670039 0xe5c26d87ea8027 0x2b041da81b30726 0xbe285890d145a))) (q (q (w 0x1b92019c7c3029d 0xcc00080130a72 0xf608082068077 0x4045c68ad5025d) (w 0x4c3728845057a 0x147c00080d5000a 0xf42e0404f8066 0x4c37282bd064a)) (q (w 0x13c28f80010842 0x7c20a80330076 0x7e1e68b788027 0x1b4c57c801b006d) (w 0x1c7430983cd0976 0x7c381801d085e 0x6e00280130972 0x15d408080470935)))) (q (q (q (w 0x164c4de84f50036 0x7422d84a7000e 0x14000882708da 0x2b415040018026) (w 0x1fd4348802f0da6 0x28b4372819305ce 0x209c00087051196 0x741e680070f42)) (q (w 0x14009801f0e06 0x5c00280130cda 0x7fa000c0071316 0x60c1628009163a) (w 0x43d583eb0ede 0xd2c5f6800c800b 0x43a003c573010e 0x10c1dd40098002))) (q (q (w 0x408a800b02ae 0xbec3a482468027 0x7616086968037 0x13a433c401f8306) (w 0x614164837104ae 0x15cc2368451037e 0x416081830ad2 0xce2b98828805f)) (q (w 0x1a2c2a383b517c5 0x38458880930c72 0x1acc2cc84f50a02 0xfec4ad40378002) (w 0x2c74063835f001a 0x141f5803b8f56 0xdc01ec76f058a 0x15a40ed844f066e))))) (q (q (q (q (w 0xde0008183029e 0x1acc213888903ad 0xbec35a87490b36 0x54401d40438002) (w 0x1dbc162800507d6 0x60c2b480370086 0x116c2e2800105f6 0x162c9814f0b0e)) (q (w 0x40c185690079 0x288201bc00102a2 0x1be401b86a7000a 0x160008183003a) (w 0x1201bc0010ead 0x60c00e8017173e 0x33c00640058002 0x1dbc2cd84271416))) (q (q (w 0x2fba00ec00107d6 0x282c081853f011e 0x109c27a84cb005a 0x166c2cc8589003a) (w 0xfac3d5876f0ad2 0x7617d8001029e 0x46c52184470e65 0x1634213842b05c2)) (q (w 0xbec2cd85990b12 0x74000814f0f56 0x116c2e280050df2 0x1b940a785870b26) (w 0x290c20a8722803b 0x29c0038b808077 0x16a41f58087001a 0x1e01d80010f56)))) (q (q (q (w 0x1400384150e29 0x1df2003c6e5003a 0x6543c6401d8002 0x1014170865b0077) (w 0xbec2cc8a430b1a 0xd7c1bc851f007b 0x10e0a78413080e 0x25c17086630a61)) (q (w 0x13fc121831b12ee 0x166c2cc803d0866 0xd7c1bc80430f42 0x2e7c37d8413080e) (w 0x1c37282fb029e 0x6d2002c6a9000a 0x1e000814f0602 0x6d201ec00102a5))) (q (q (w 0x418789b30c26 0x1601e80048087 0x1c14153851917c5 0xb140c188f3163a) (w 0x11e00280010ede 0x18c12c897d14d1 0xe43a8801d001a 0x4207876f1336)) (q (w 0xe402586908073 0x40a780250dca 0x2f8c22b8090809f 0x13c380805f0dfe) (w 0x116c01287050dca 0x400280470652 0x1322002c6a9002e 0x584202809315f6)))))) (q (q (q (q (w 0x7a023c2fb148e 0x11c372401f8002 0x76c37f8a5f003e 0x53c37c83290df6) (w 0x82c47b40478e02 0xbfc18086fb0b12 0x13e0a787490ff2 0x1bfc123802f0dc9)) (q (w 0x1be40a785870df6 0xca4023851f009e 0x22bc0d18a46805f 0x11e17d8161080a) (w 0x12027c2c10649 0xf24061402f805e 0x25140938bb914e2 0x14e00080ef02c2))) (q (q (w 0xbc00f83cd0dca 0x7e20a86fb000a 0xca4017ca430dfd 0x2014112876680bb) (w 0x12241ca832916d2 0x5a02ec14f00ba 0x17602e805f82c2 0x174121877b0651)) (q (w 0x176002801f00be 0xe5430c83c90b9d 0x12b44668bb9168a 0x17c0a780ef00c7) (w 0x17600f800500ba 0x18fa02fc007145d 0x17c37f406b86ca 0x2f44019405f8652)))) (q (w 0x1be402f8be3000e 0x1e194801f00ba 0x2e3c0a78383002d 0x27cc38e81988067) (w 0x16400b87b3085e 0x53c5c783c70066 0xce0028007003e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,83571205922840),(2,125908376018968),(3,125908376272951),(4,1108019663920128187),(5,127008962437172),(7,2089175),(8,2089172),(9,8892362086054467395729),(10,9408924972660920459489),(11,1744992),(12,1040450275608535193),(13,38387564173810036329742361),(14,10067542163),(15,125908376018984),(16,972895729361297448),(18,12953264180),(19,14228693133),(20,8412152194057900466201),(21,73753035317191154599231637),(22,9003060565444989853844),(23,1035897737646104617),(25,125908376608823),(26,463926289104052231),(27,15369183272),(28,1148550410426065041),(29,571992890495328297),(30,1581080),(33,869264555460272215),(34,100609676443681),(35,314474553042857104398700838937),(36,125354057506916),(37,37782510923156366763040785),(38,1148550411231887573),(39,140750440792104),(41,3579060209651085139993),(42,1002760751408522934170427637764),(45,9372081019708805414952),(49,309511306356246137013214060566),(50,79723788034088),(51,84121834545192),(52,123702574841910),(53,33853944789827131770781740),(54,84121834528808),(55,84122371432488),(56,574473698252265853157117050920),(57,12953510000),(59,72543813984835240933236776),(66,4612190474916329824297),(68,2089185),(69,332153643850349370427421821879523689635865),(70,1967616586453945731687391428812817),(71,8523395679382884524182),(73,4686035998007196393489),(74,4888650043762668073103213689020468),(75,4686036006803490742305),(76,1761406),(77,1085487366695616552),(81,101166076706868),(84,1085494519158989007),(89,1824004580007124998),(90,139103724822678),(92,3136297815087564136454),(94,80274080735272),(102,14295408774),(105,10268876852),(110,10000310324),(111,932341889620811816),(112,14295408692),(113,117107988668468),(139,968374534258720808),(143,1736830),(145,981902929958191246),(154,7969880750134456926341),(156,972894629849669672),(157,117659959001142),(161,609138438975003871652071530521),(163,314466089897942439748155310112),(164,10268180532),(166,508967238012215341),(167,1745020),(168,968391031631585332),(172,118761685901447),(173,4686036006804564459578),(184,139102650548369),(189,8523427202929665671208),(190,972895730904744068),(191,9335097462319832473640),(192,90718635196456),(193,125905154768936),(195,95118829854772),(198,125905155432500),(206,3837386660635610390535),(207,158475065629483205501621837831),(212,96218475716648),(213,127005338427432),(214,100616522227752),(215,14228111444),(218,562985142021685294),(219,819750800901324841),(221,72846340749789057327202344),(232,6789090952341408071825),(233,1040432681274720296),(234,788209658779205672),(238,6789194543930004275240),(239,8560118009300832780328),(241,2292184663457153268178512712753196),(242,8892371076208741384232),(243,8560118009300698333224),(247,1013428125940678801),(248,33854018585813373099032620),(253,8707908163809546248244),(256,1024045),(258,309519165554809381203818651673),(261,69826572460111),(266,13503521126143398363185),(270,16980328654),(277,4381379328774874665698753148952614),(286,8560320664683168833588),(287,6789090952341408071720),(290,140203907522753),(292,2292184663456304618860934349520912),(294,69822218280196380820168744),(295,106114751782952),(297,828762946817548328),(298,106115355779217),(307,106114751537192),(308,132504104607784),(309,132503030603816),(311,508963939410173999),(312,12282388532),(313,12550823988),(314,12013690932),(318,1062946280693858449),(326,101166076821556),(327,1098979476094877748),(329,9002839868169239298100),(330,1098976176620339252),(339,1148513572759175208),(340,101167352037526),(343,126452293746774),(345,9335083949869669654580),(347,101717106917416),(348,101717107744820),(352,106115287646248),(354,101715093651496),(355,100064014549046),(356,8560320698773867495464),(359,864792845495762985),(364,140200014716980),(366,15235244186),(376,4575067281746565644332),(382,69825901109295),(386,819690320177823768),(399,382828510462550021),(404,1032278),(405,131949851967574),(409,1015895),(425,1031422182813761588),(433,3136311326983541956628),(438,1040457416392998952),(443,1108003718115303476),(451,1098997070629511301),(453,9445746394417134690503),(455,4649007395824112115788),(458,562985690569449504),(463,1085494518219399313),(485,468430992605569056),(493,9076834030941080043657),(494,609139345632466079587206856744),(504,4949361075591410827854677457403945),(511,1135030265628368981),(512,574460400068223070638363279400),(547,38388006967750691788636218),(551,132506789388328),(552,128108608659496),(563,132506789404712),(596,572019281996062765),(620,68726456885293),(628,117110337593396),(659,74357424381469327919071380),(661,959364588171853876),(667,9408965512754819309745),(670,14905261975772955222054),(687,123709488275639),(690,508963937866719277),(692,16443547700),(693,16443416628),(702,16980074548),(719,16107995261),(721,792713258406567976),(724,968391031027605556),(734,77077876478042664596930735),(743,218254266122244),(751,3252489),(760,140754468831411),(763,140204713058519),(764,222656808927236),(769,3252517),(772,72846340952475784269037701),(777,69825498636335),(780,217707194990636),(782,222105241501740),(790,132503634845841),(791,69825498669088),(792,1108003718182658226),(799,33853944789827131569438764),(808,217709342736460),(815,118209782366374),(816,3318097),(821,4685905389770248912958),(822,15301681193),(823,127005875388551),(824,1108007568621101079),(834,140200684978216),(866,8412548518521824772136),(867,53331683188761),(869,55616233081580814924283944),(910,68725987065933),(932,69826572509246),(936,10268893316),(937,833201118925619224),(940,119307280056404),(947,69825297129527),(948,135802035273780),(951,117108257234996),(955,139100570148916),(957,571992890495336480),(960,1098979476430290996),(961,1098995419348934708),(962,123709488152729),(964,1139511873076510772),(966,69823350890534),(969,106115355779112),(975,127008090284167),(980,1139511873076502580),(986,68727060570157),(988,1941629),(989,140750441799847),(992,436871705521209361),(996,1098979476094623796),(997,604181842524216008695037984820),(1004,247720521641435143),(1008,534848132125929757002572013609),(1009,8389533797),(1011,1108004270018576479),(1016,8449437548705657290792),(1020,69826572509278),(1022,117661972824128),(1026,572025876515348512),(1028,38387490413869084560539692),(1037,101166076862516),(1038,139652339761278),(1043,15435898921),(1047,77380661366797578926342295),(1048,124806919127092),(1049,38387564205356127261212704),(1052,1013428127484280985),(1060,62128917159968),(1066,4685981958661636284457),(1067,1819489987478298665),(1068,69825498669118),(1069,1837530776884428881),(1072,10000318516),(1074,9445872508951534665768),(1075,2361457992901419450412),(1084,34155733455299781486444569),(1085,69825498570784),(1089,626470506440724837014913581108),(1090,16913301617),(1092,14429610036),(1093,279253415681531925),(1095,6789194542828612812839),(1097,7933036797184355401780),(1098,8389140539),(1100,8523227183),(1102,8389435469),(1105,139104395731120),(1107,34088551653395),(1111,69825498570814),(1117,126458065109079),(1119,118210453495860),(1121,3099287204209620992004),(1126,562985691509088288),(1127,4685756755037546512428),(1129,140753663172753),(1136,9003038047446852862084),(1137,1139543212245393585),(1138,1824027674583752780),(1139,1783495277937418316),(1141,14967038156),(1142,463926291654434857),(1144,53331481591825),(1145,1130504672546816052),(1150,117110337847348),(1153,468430990457823264),(1157,57181517520975),(1159,55531041660933),(1160,1040449723772100648),(1164,33853944789819433645621292),(1170,139104395731128),(1172,62128916733969),(1175,432397796801888332),(1179,12282159236),(1183,68723839180832),(1185,9076870068535266394247),(1194,572010484829003801),(1202,9335137996365948010660),(1203,572010484829003831),(1205,1108007568553926791),(1207,436871705521192977),(1219,508960088569397265),(1220,1108005919353659542),(1221,1753300),(1226,4685981937217938071569),(1228,140199410892852),(1244,572019281995767863),(1251,1139543212379906260),(1254,60480052568102),(1255,4612091385279905538094),(1261,83572547723273),(1270,1918569482702643314692),(1271,722988418703555085364703068164),(1275,16107995241),(1282,2515298598550983041090666382344268),(1283,8389140525),(1291,2072782),(1292,14905261978522136944672),(1295,117110941868084),(1299,125906362728488),(1307,4685909879623900274705),(1308,572004985794387993),(1313,572013781887410217),(1315,436884902143983641),(1317,135802035404852),(1327,69825901371471),(1331,508942496182009897),(1334,139100503089204),(1338,8389533773),(1339,1819524072808636460),(1341,240189082819664412155060797484),(1350,4169428067157797052452),(1351,468412297619251205),(1355,15101280462),(1356,1843406),(1359,69826370871351),(1361,68726255263789),(1362,127005875183668),(1366,68726725025851),(1370,468400752277233669),(1374,1085494519158644788),(1390,9003096605238333579460),(1393,4169450606598088564777),(1396,1819489987813892140),(1401,1842018978516606982),(1412,17114587340),(1414,508942495712141344),(1416,1098981124422664244),(1422,1112490274037334068),(1424,2576135916587367776259297260011540),(1426,3837138962656105013255),(1428,101553901355202207751438401),(1439,436900846203306001),(1442,391835709717291015),(1446,21103766337807413642610294070893183017),(1454,15436906601),(1459,1736791),(1460,571992889958408224),(1466,7895855035226115022873),(1468,2072660),(1476,9408924958911252963380),(1479,463918594066292761),(1487,864760953953771575),(1489,117110270533684),(1497,1753173),(1500,17593863946245),(1501,463918594066161671),(1502,1783494176277905440),(1504,116560447070262),(1505,117661972742198),(1507,7932928698149116117127),(1513,69826370822199),(1521,1745102),(1525,68725986926624),(1528,1040453574210543748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x16ac2ad802d0a55 0x2f8c58485150286 0x1c141fa856d083e 0xf5408c856901c2) (w 0x7c5c786ff08da 0xcc22d8005000e 0x1aa2002c0170002 0x42b486d30f06)) (q (w 0x7e0008ba2800f 0x14003402d8d52 0x1600286d2800f 0x415b80e10fe1) (w 0x297c04986908067 0xca400b86e50026 0x2c0a786f90dfe 0x2392009c001143e))) (q (q (w 0x1fe43da8a7714ea 0x1bfc00b86e50e92 0x450f800b029e 0x1400987010652) (w 0x16241b289188027 0x2664107889508ca 0x11bc28f89550e0a 0xe54070827106a6)) (q (w 0xcc009814f008a 0x1660008007000a 0x53c02c82050e01 0x1c00280330026) (w 0x287c37280170002 0x2f8a002c001000a 0x1e000888902fa 0x4e270800103f5)))) (q (q (q (w 0x2592019c23d0b11 0x422781831062 0x34036807080b3 0x416286a880bb) (w 0x17c0c1881a80bf 0x4019405f8002 0x1c6000881a8067 0x2d3202fc05f0d51)) (q (w 0x2a7c17e8a0714be 0x147c3818329112a 0x13d404a40798dfe 0x1ee0008005153e) (w 0x1f61ff87b915b9 0x15a403c807b0e26 0x4002870308b6 0x2a7a040c05f0da6))) (q (q (w 0x1bda041c88309ea 0x4b44494087800a 0x155c2f885270a76 0x2c440fd82950c5a) (w 0x40c270856901a6 0x108c09140918002 0x2440c6800d00fe 0x1a6c08184111112)) (q (w 0x20c0008a371486 0x21c1948001000a 0x4402f80810da6 0x1ec1944081800a) (w 0x3203cc70300f2 0x40698777178e 0x209c0cd81cd00a2 0x222406981d08107))))) (q (q (q (q (w 0xabc51b87510d36 0x6344e380010106 0x1403c807102ce 0x17c04086d30002) (w 0x15a403e870280f3 0x1f6000845b000a 0x1f203cc0790df1 0x290c35980a9142e)) (q (w 0x1aac35680110d72 0x17c00280790d4a 0x166444a844680f3 0x56c380407d8b12) (w 0x1c0c17d858d05c2 0x5c434840818652 0x1e40408a370206 0x262c19486a900be))) (q (q (w 0x1ba202fc6d3000a 0x1e600086ad004a 0x17c040c0010291 0x12ec42a405f8d52) (w 0x246002898a8107 0x17e02f809587aa 0x13d42a383a108c9 0x11c2e282f117a6)) (q (w 0x4c117889903f2 0x116c17d877b0632 0x147c0b0830f0022 0x14043844f0306) (w 0x60c009409d8002 0xe3a009c001089e 0x1cf4363846117d6 0x44043809d0026)))) (q (q (q (w 0x1b8204ec161000a 0x27436a80330026 0x113c0c1805f000a 0x28e438940138002) (w 0x2765e083c10022 0x2f4c0cd887b0429 0x5843bd88570a7a 0x1408f409f8d02)) (q (w 0xc7c02a809f0143 0x147c0b080870fb2 0x17c002809d0026 0x1b845f589ce814b) (w 0x1184218862f16d2 0x25ac50b40a782c2 0xa343b4818d001a 0xd8c0578889014e))) (q (q (w 0x118423284270862 0x29436a82c70dae 0x5841878013059e 0x1402f809d0232) (w 0x189412540138002 0x23457980b310b6 0x1184232843106c6 0xc6444c81f901d6)) (q (w 0xbec3bd862f053e 0x44382808d82c2 0x27a04ec005010e 0x27e0b0877b0486) (w 0x7f41bf8a8d0a11 0x291c574814d0aca 0x1cec58684bb0486 0x1543408a19013e)))))) (q (q (q (q (q (w 0x21c04e87d9063e 0x1b4c0b080050022 0x28a009c05f0026 0x77c0f380410002) (w 0x60c22782c104d2 0x10ac03540418002 0x15643d846108ca 0x18fc1b3888b07a1)) (q (w 0x233c02a8859115e 0x1c0c2c682010b12 0x17c043851f08de 0x4c37240558002) (w 0x1ac47188a280d7 0x15636980a100aa 0xdb2035c0010af9 0x149405c85cf151e))) (q (q (w 0x67c32886ef0a42 0x229c42c87490b32 0x1354269820b119e 0x1bcc378858d0b12) (w 0x400280110dea 0x1704000804e813b 0x154043809d08b6 0x17c00280110026)) (q (w 0x2e454785ce809f 0x12ec26985250ca2 0x1664457819f0e02 0x80446788a710b2) (w 0x21c381858d0b12 0x13c02f801300aa 0x654433409f8002 0xb74045858d0402)))) (q (q (q (w 0x8bc12a82d3027e 0x12ec43c86a1064e 0x27c39d873d1252 0x15a42e0809d009e) (w 0x21c02a801308b6 0x4002805f0022 0xf6c5ba8128809f 0xfdc02880bd007e)) (q (w 0x10040d4845103ba 0x60c002811908b6 0x7cc12788610002 0x218403b800c807f) (w 0x222405e83f702b2 0x1bc4494868f142e 0x1408c845b0ffa 0xacc01f40518002))) (q (q (w 0x9d413983d1065a 0xa3c5258831015e 0x15a402882c1051a 0xfe00081830782) (w 0xd2c0c680dd0f95 0x114c1fb86ff17e2 0x116c2b48083142e 0x15401f87010232)) (q (w 0x17c00280870026 0x21c5d98001009e 0x1b4c04383c10652 0x416280588027) (w 0x1abc2dc8864807f 0xfe0008013007e 0xa4a027c001030d 0x414a40518002))))) (q (q (q (q (w 0x166000828c80ab 0x38a02fc00101c1 0x42b540778002 0x27600085688117) (w 0x9ca04fc00104e1 0x40bc40a18002 0x296000818c8147 0x1e02053c0010ea5)) (q (w 0x43d440ab8002 0x2be00082d8815b 0x2222058c0010b51 0x446140b38002) (w 0xa60008028816f 0x1b1205cc00111f9 0x43e440bb8002 0x2fe00089ec817b))) (q (q (w 0x27ba060c00114d9 0x443040c38002 0x31e0008788818b 0x233a064c0011549) (w 0x427440cb8002 0x2e000800a819f 0x6d2068c00111e5 0x455e40d58002)) (q (w 0x36600088be81af 0x34a06dc0010571 0x43b740d38002 0x3860008b8881bb) (w 0x67a071c0011639 0x416440e78002 0x3ae000818281d3 0xb12012c0010049)))) (q (q (q (w 0x416040ed8002 0x3ce000818081e3 0xada022c0010089 0x41bb40f58002) (w 0x3ee0008a2681ef 0xa9a07ec0010d09 0x41f841058002 0x42600081ba820f)) (q (w 0x5ea085c001022d 0x4182410d8002 0x44600083dc821f 0x54208bc0010409) (w 0x3b403840018002 0x1c0c075803f0d6a 0x106c375403f9486 0x1c0c0098025007e))) (q (q (w 0x106c394403f8d52 0x4c1e086f90bee 0xcac01f80870e06 0xfe04383c1007e) (w 0xfc22780eb0065 0x4c37d403f810e 0xf5452183288027 0x1ff208dc0250dca)) (q (w 0x66c008881d0f1a 0x46c0028025023b 0x8bc0e7403f807e 0x16fc469832713b6) (w 0x1c0401f86a88237 0x48620d8702807f 0x166417082e903e1 0x8aa091c58d0b36))))))) (q (q (q (q (q (q (w 0x48c118819501a6 0x6da092c2fb104e 0x12744a18123041e 0x1822094c59909ea) (w 0x110c4c48bf1014a 0x2a425e83ed0206 0x15cc09440a58ae6 0xbec092846d097a)) (q (w 0x4c090803707da 0x2941574037807e 0x21c1e0803f006e 0x29437740378026) (w 0x4c012803f006e 0xde04383c10df2 0x29600280a70221 0x12744a187bb036d))) (q (q (w 0x7cc0048a96814f 0x16fc2b980a70a1e 0x15cc03d86a7014a 0xf0435c86ad0152) (w 0x11b406b84bd002a 0x27409080370d66 0x56009803f010e 0x1d9c2138671053d)) (q (w 0xbec38d83ed0ae6 0x9437883c10656 0x4c00a87330d6a 0x4a00ac087007e) (w 0xcc37b40378242 0x113c0758033800a 0x1ec017403f806e 0x264009803f0242)))) (q (q (q (w 0x104372402f8122 0x46c372403f805e 0xbc009819b0966 0x5600a803f0232) (w 0x15cc25e846d014d 0xd7c1b78adc8083 0x7cc19380090a6a 0x2a42b980410a1e)) (q (w 0x16fc37f846d01ae 0x4c04e80150dca 0x1c04048803f005e 0x1f9c2cd40098da6) (w 0x1e141c58838802b 0x941f680ed0b86 0x147c2c380130b26 0xbe01b86a90012))) (q (q (w 0x35201fc9b90011 0xdc00487490602 0x15201fc6ff007e 0x1a440ea81f30142) (w 0x1b94381817f132a 0x8c013802b0012 0x3ac23f8371067a 0xbc00280e9013a)) (q (w 0x11b42288005021a 0x2840f94023807e 0x11440198022804f 0x111a011c0eb007e) (w 0xb8404b8ae307f2 0x16642cd8a670636 0x8c12182fb0976 0x1bfa015c009006e))))) (q (q (q (q (w 0x2600480230106 0x64c252834b1531 0x11b42cc84f5053a 0x2600980090ae6) (w 0xc0401580d5006d 0xca4004c0910012 0x1400481af0782 0x4e07d80098da6)) (q (w 0x24011c57701ed 0x15c061402b8d52 0x215c30c85f90c06 0x21c009846f046e) (w 0x7f42fc8a76805f 0xc740e781cb00ae 0xbdc32f8193005e 0x21c18f8b69013e))) (q (q (w 0x4c2598009008a 0x242bb8014805f 0x46400283f7005e 0x1bfc004802b022a) (w 0xf5419480090016 0xc4409140058242 0x18742fc819d164a 0xc7c30c86030146)) (q (w 0x20141ca846f0b1a 0x114043802b16d2 0x2c41380130012 0x17e2005c0090026) (w 0x2c12184bb164a 0x186430e86030146 0xe544028b69063e 0x21c022846f0056)))) (q (q (q (w 0x1404c80130012 0x1637280950df2 0x2400280d90df1 0x50404d4005812a) (w 0x44c03f806502aa 0x3406f8be28013 0x24c345826b0012 0x2cc3b388af084e)) (q (w 0x1c0c17d80ed0d6a 0xfac00c86fe8013 0xcfc1c387e08017 0x2c400083eb0206) (w 0x140458009059e 0x4d447040098842 0x37405883eb0206 0x1aa4009c0050116))) (q (q (w 0xe1c09840098012 0x3741f58103000e 0x1e04580090d4a 0x2cc06980f30d95) (w 0x26076810300e2 0x1e37c80070ded 0x23c1a088ed0ddd 0x4c47583e101da)) (q (w 0x1a9c00083eb0206 0x1bb408786e70dd2 0x1c0a000c005000e 0x1e0028029008e) (w 0x1a009c0050df9 0x1bdc00086d30842 0x32000c6fb0dca 0x1e04580cf017a)))))) (q (q (q (q (q (w 0x3d408580cd0155 0x14045802d0052 0x14200cc6f7002b 0xae045807701e6) (w 0x1a000c0190001 0x3d404f82a9035a 0x1bec00086f8800f 0x1334556815a8003)) (q (w 0xbec016c14f0033 0xbe00286a50d62 0xbc36989b90015 0xa400d400b8002) (w 0x2c36980050037 0x5c4388400b8002 0x261c34981030032 0x1438586d505f6))) (q (q (w 0x6400d86aa8033 0x14000800b0daa 0xbec01687168017 0x2c36b8707000a) (w 0x1f8c393400b8002 0x2c39087090842 0x637280050002 0x2e00080150df5)) (q (w 0x1aac01480f50c61 0x15dc00587090046 0x2e0028001013e 0x1a00ac01f0d59) (w 0xa407a802b126e 0x2c3838715002a 0x60028001013e 0x2fa003c0090d51)))) (q (q (q (w 0x2ad415181cf0062 0x48c4578b21032a 0xbec5038589010a 0xe7c10e40099486) (w 0x1c0c20886910dfe 0x290c0048701146e 0x2636980070002 0x14004866d000d)) (q (w 0x2d437f40078df6 0x26e403e87030206 0x1aa417d8859000e 0x2cfa003c6fb0da6) (w 0x23436940098862 0x1c37d80050052 0x173a000c6e50002 0x80406588e701ce))) (q (q (w 0x1e487858d113a 0x80400380cb114d 0x3dc35440078b1a 0x27c318400b8aee) (w 0xa400ac0f50aee 0x600280010016 0x73c02b83c50b9d 0x1be400086fa8017)) (q (w 0x31c49b82528003 0x16200cc0f5015a 0x16a00dc00d01e6 0x42c9842101e2) (w 0xae13385a2803f 0x1bda00dc0c50035 0xa401e401f803e 0x7c0028001005b))))) (q (q (q (q (w 0x242c124401f8df6 0xf4000402f83c6 0x804065859a8063 0xba003c58d000e) (w 0x9bc2548bd302be 0x2812017c4f71066 0x13dc31788490012 0x1a64395815f0756)) (q (w 0x164c02d4009800a 0x124015403381e2 0x26002872d0012 0x24380802f0dfd) (w 0x24944fb8587061e 0x6c3cf800501e2 0xfdc01980f10166 0x7c1e680250062))) (q (q (w 0x36436940098002 0x2637d80010012 0x19aa00dc0050059 0x804065859b07f2) (w 0x1bea00fc89d0b1a 0x2600480010036 0x1e438a80290065 0x14000830f0012)) (q (w 0xc82012c4210037 0x1c381806b0f26 0x3c438b80250e0e 0x2403c87150052) (w 0x1e0028001061e 0x1c36b80190035 0x2403c87150052 0x60028001061e)))) (q (q (q (w 0x10bc1ea87670ff9 0x1c0c2108001000f 0x42401380b88013 0x7200cc46703ca) (w 0x19c470800d0256 0x66045801900da 0x4ea00dcb9f0001 0x1c0c00183d50182)) (q (w 0x2ca2001c01b0002 0x136438e8a770cc2 0x12ac2cd85970a02 0x2e2012c013085e) (w 0x3b43698027813e 0x10bc12688ba8057 0x94354802b0da6 0x6c00080030dca))) (q (q (w 0x9607a80268007 0xc37289550001 0xae19980008007 0x1c743098395028d) (w 0x114369402d885e 0x1b940008967005a 0x4021802b0006 0x2d9c0004003829e)) (q (w 0x1182001c0030057 0x53c373802d808a 0xf541e080090276 0x9a004c001085e) (w 0x1f8c00286db0176 0x9e00480030036 0x1bb435881070db5 0x22c1e687e3000a)))))))) (q (q (q (q (q (w 0x1408b86ec805f 0x9c00d802f0fc6 0x6e00480030002 0x10bc376802d0db5) (w 0x6c3f18005000e 0xe00180010012 0x40018043029d 0x82000c6fb0056)) (q (w 0xe00083ed01da 0x48a003c4150001 0x6e52180098076 0x1be2010c1210001) (w 0xbec00d40038006 0x8c369401b8042 0x2200dc0030036 0x8418782fb023a))) (q (q (w 0xe003801b0006 0x64c4e683c31011 0x227406482a90e32 0x11406d88050202) (w 0x6c38380031786 0x8400380131546 0xe35480810d52 0x422d889d125d)) (q (w 0x4c2cc859b070a 0x1b52004c02105f6 0x1b4a00dc001082a 0x17e2011c009002a) (w 0x157c37b4027806a 0x9f200dc0010036 0x19bc0f7800d009e 0x132c37f86910166)))) (q (q (q (w 0x8bc12083110b16 0x48c32f81930016 0xc7c30e8619004e 0x27c022880516d2) (w 0x2a8c011801b0da6 0x2400980030002 0x3d448840038042 0xc25c86d316ba)) (q (w 0xe00280130012 0x4c000845b003d 0x1a400040098042 0x637c80090006) (w 0x1bda001c3ef0271 0x600083c1000e 0x84000851f0b3d 0x1e1948001800a))) (q (q (w 0x26000814f023d 0x23c4230893f14f5 0x12ac46689030796 0x1d43a8400b82c6) (w 0x1a4403781d5025e 0x105437d81050016 0x24354870501da 0x4c1e081af00be)) (q (w 0x363698001000e 0x2ef2001c0030df5 0x2ee400580610bbe 0x3bc0b08903024e) (w 0x1b4c00b84ab1776 0x241e081af001a 0x2600080070026 0x2e069801d047d))))) (q (q (q (q (w 0x1c7a006c0250011 0x6bc00883c1002a 0x260008009001a 0xa82006c0010e09) (w 0x38c2628537111e 0x1b4079805d01a2 0x1d4407f80f901ca 0x1406e80ed0016)) (q (w 0x37407680188027 0x16f200ac0050022 0x2c28b81ab105e 0x4c00a85c7020a) (w 0x108422d80ed061e 0x3b4001800d0022 0x1b4c354800d0022 0x14c04486fa8007))) (q (q (w 0x1c0068011079a 0x42001c6d30006 0x74c0008737004a 0xc07a809f0012) (w 0x3f400640038dca 0x40d740038006 0x2600786f8800f 0x1b92005c0390d21)) (q (w 0x2400580030096 0x53c38086a9000e 0x2637d800d000e 0x1c00482450e01) (w 0x32004c6d3001a 0x263548009015e 0x116c3ac804d0e01 0x1c354800d0012)))) (q (q (q (w 0x3bc0b08062800f 0x2600280030052 0x1f041208ab5016d 0x1b92005c00312de) (w 0x2382004c009048a 0x2c3488be301c2 0x1b94022805f168a 0x1c0c00486d300e6)) (q (w 0x2de4194866d07ea 0x22c0038119001e 0x1437d8701001a 0x6bc20a80010006) (w 0x108444240038002 0x40d78003000a 0x440064001879a 0x2))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h94 h95 h100 h110 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1085 21),(R u101 Z2316 101),Z3489⟩,⟨(R u79 Z334 79),Z1305,Z2590,Z3824⟩,⟨(R u79 Z544 79),Z1571,Z2823,(R (R Z4110 u36 36) u100 100)⟩,⟨Z923,(R u37 Z1969 37),(R u121 Z3144 121),Z923⟩⟩,⟨⟨(R u65 Z64 65),(R Z1154 u151 151),(R u110 (R u78 Z2374 78) 110),Z3545⟩,⟨(R u41 (R u1 Z415 1) 41),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2644,Z3917⟩,⟨Z576,(R (R (R Z1653 u80 80) u94 94) u95 95),Z2860,Z4133⟩,⟨Z954,Z2011,Z3258,Z954⟩⟩,⟨⟨(R u65 Z117 65),Z1199,Z2414,Z3635⟩,⟨(R Z481 u14 14),Z1431,Z2680,Z4024⟩,⟨(R u79 (R u78 Z648 78) 79),Z1765,Z2907,(R u79 (R u78 Z648 78) 79)⟩,⟨Z992,(R u57 (R u41 Z2067 41) 57),(R Z3311 u124 124),Z992⟩⟩,⟨⟨(R Z164 u36 36),Z1222,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3694⟩,⟨(R u78 Z504 78),Z1504,Z2790,Z4063⟩,⟨Z796,Z1905,(R u121 Z2977 121),Z796⟩,⟨Z1038,(R Z2218 u105 105),Z3359,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1109 85),(R u110 Z2358 110),Z3498⟩,⟨(R Z349 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2594,Z3868⟩,⟨Z548,(R Z1577 u15 15),(R Z2832 u53 53),Z4115⟩,⟨Z927,(R Z1983 u167 167),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),Z927⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),Z2383,Z3598⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2648,(R (R Z3928 u36 36) u100 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1657 u80 80) u95 95),Z2875,Z4140⟩,⟨Z968,Z2026,(R Z3262 u95 95),Z968⟩⟩,⟨⟨(R u65 Z128 65),Z1203,(R u79 Z2418 79),Z3649⟩,⟨Z489,(R Z1442 u124 124),(R (R Z2698 u100 100) u124 124),(R (R Z4038 u36 36) u100 100)⟩,⟨(R u110 (R u78 Z706 78) 110),(R (R Z1788 u33 33) u36 36),Z2911,(R u110 (R u78 Z706 78) 110)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u57 (R u41 Z2080 41) 57),Z3317,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨Z178,Z1226,(R u110 Z2473 110),Z3703⟩,⟨Z516,Z1515,Z2796,Z4069⟩,⟨Z894,(R u101 Z1932 101),(R u121 Z2981 121),Z894⟩,⟨(R u21 Z1044 21),Z2250,Z3418,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),(R u110 (R u78 Z2365 78) 110),Z3505⟩,⟨Z391,(R Z1337 u94 94),(R (R (R Z2616 u49 49) u59 59) u179 179),(R (R Z3906 u36 36) u100 100)⟩,⟨(R u79 Z555 79),Z1608,Z2840,Z4122⟩,⟨(R Z932 u81 81),(R u101 Z1988 101),(R Z3206 u94 94),(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),Z1187,Z2390,Z3604⟩,⟨Z462,(R Z1392 u95 95),Z2654,Z3932⟩,⟨(R Z613 u80 80),Z1732,(R (R Z2885 u64 64) u184 184),Z4147⟩,⟨Z972,Z2045,Z3294,Z972⟩⟩,⟨⟨Z141,Z1214,Z2425,Z3665⟩,⟨(R u78 Z496 78),(R Z1446 u124 124),Z2766,Z4050⟩,⟨(R u79 Z763 79),Z1811,(R u121 Z2934 121),(R u79 Z763 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3322,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1265 121),Z2560,Z3757⟩,⟨Z528,(R Z1525 u14 14),(R Z2803 u117 117),Z4075⟩,⟨Z899,(R u101 Z1937 101),(R u121 Z3038 121),Z899⟩,⟨(R u85 Z1062 85),(R (R Z2270 u100 100) u124 124),Z3428,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1141 21),(R u110 (R u78 Z2370 78) 110),Z3521⟩,⟨(R Z404 u80 80),Z1341,Z2639,Z3910⟩,⟨Z565,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2852,Z4126⟩,⟨Z944,(R u101 Z1998 101),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z944⟩⟩,⟨⟨(R u1 Z103 1),Z1194,(R Z2408 u15 15),Z3611⟩,⟨Z474,Z1423,(R u60 Z2662 60),Z3939⟩,⟨(R Z617 u80 80),Z1757,Z2900,Z4163⟩,⟨(R Z985 u81 81),Z2052,Z3304,(R Z985 u81 81)⟩⟩,⟨⟨Z152,Z1218,Z2429,Z3689⟩,⟨Z500,(R u85 Z1490 85),Z2771,Z4056⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2939 121),(R (R (R u79 Z774 79) u80 80) u95 95)⟩,⟨Z1023,Z2201,Z3327,Z1023⟩⟩,⟨⟨(R u78 Z288 78),(R u121 Z1277 121),(R (R Z2567 u58 58) u178 178),Z3817⟩,⟨(R u79 Z539 79),Z1558,Z2812,(R (R Z4104 u36 36) u100 100)⟩,⟨(R Z908 u17 17),Z1958,(R u121 Z3132 121),(R Z908 u17 17)⟩,⟨(R u21 Z1078 21),(R u41 (R u37 Z2287 37) 41),Z3449,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1103 85),(R u101 Z2317 101),Z3491⟩,⟨(R u79 Z335 79),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2591,Z3825⟩,⟨(R u79 Z545 79),(R Z1574 u15 15),Z2824,(R (R Z4112 u36 36) u100 100)⟩,⟨Z924,(R u37 Z1970 37),(R u121 Z3150 121),Z924⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1156 85),(R u110 (R u78 Z2375 78) 110),Z3546⟩,⟨(R u41 (R u1 Z421 1) 41),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2645,Z3922⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1654 u94 94) u95 95),Z2862,Z4134⟩,⟨Z956,Z2019,(R Z3259 u95 95),Z956⟩⟩,⟨⟨(R u65 Z118 65),Z1200,(R u79 Z2415 79),Z3639⟩,⟨(R Z484 u14 14),Z1432,Z2686,Z4025⟩,⟨(R u79 Z656 79),Z1782,Z2908,(R u79 Z656 79)⟩,⟨Z993,(R u57 (R u41 Z2070 41) 57),(R Z3312 u124 124),Z993⟩⟩,⟨⟨Z172,Z1223,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨Z505,Z1507,Z2791,Z4064⟩,⟨Z797,(R u37 Z1906 37),(R u121 Z2978 121),Z797⟩,⟨Z1039,(R Z2219 u105 105),Z3388,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1112 85),(R u110 (R u78 Z2359 78) 110),Z3500⟩,⟨Z353,Z1328,Z2601,Z3895⟩,⟨(R u79 Z550 79),(R Z1578 u15 15),Z2837,Z4116⟩,⟨Z928,(R u101 Z1985 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z928⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1171 85),Z2385,Z3601⟩,⟨(R u65 Z449 65),(R Z1389 u95 95),(R u60 Z2649 60),Z3929⟩,⟨Z600,(R (R Z1658 u80 80) u94 94),(R (R Z2880 u64 64) u184 184),Z4141⟩,⟨Z969,Z2031,(R Z3263 u95 95),Z969⟩⟩,⟨⟨(R u65 Z129 65),Z1205,Z2420,Z3651⟩,⟨(R u78 Z491 78),(R Z1443 u124 124),Z2753,Z4041⟩,⟨(R u110 (R u78 Z715 78) 110),Z1808,(R u121 Z2930 121),(R u110 (R u78 Z715 78) 110)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u41 (R Z2086 u33 33) 41),Z3318,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z179,Z1227,(R Z2486 u80 80),Z3752⟩,⟨Z520,Z1518,Z2797,Z4070⟩,⟨Z896,(R u110 (R u101 Z1933 101) 110),(R u121 Z2982 121),Z896⟩,⟨(R u21 Z1050 21),Z2253,Z3424,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1131 21),(R u110 Z2366 110),Z3506⟩,⟨(R Z400 u80 80),Z1338,(R (R (R Z2618 u49 49) u59 59) u179 179),Z3907⟩,⟨(R u79 Z556 79),Z1609,Z2841,Z4123⟩,⟨Z936,(R u101 Z1995 101),Z3211,Z936⟩⟩,⟨⟨(R u1 Z91 1),Z1189,Z2394,Z3608⟩,⟨Z463,(R Z1393 u95 95),(R u60 Z2656 60),Z3933⟩,⟨(R Z614 u80 80),(R (R Z1734 u33 33) u36 36),Z2887,Z4150⟩,⟨Z980,Z2046,Z3298,Z980⟩⟩,⟨⟨Z146,Z1215,(R u79 Z2426 79),Z3666⟩,⟨(R u78 Z497 78),Z1447,Z2767,(R (R Z4053 u36 36) u100 100)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z1813 u97 97) u100 100),(R u121 Z2935 121),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1019,(R Z2167 u105 105),Z3323,Z1019⟩⟩,⟨⟨(R Z191 u100 100),(R u121 Z1268 121),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3810⟩,⟨Z532,(R Z1526 u14 14),(R Z2804 u117 117),Z4077⟩,⟨Z901,(R u101 Z1938 101),(R u121 Z3039 121),Z901⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2273 u100 100) u124 124),Z3430,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1142 21),(R u110 (R u78 Z2371 78) 110),Z3522⟩,⟨(R Z405 u80 80),Z1358,Z2641,Z3911⟩,⟨Z566,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2855 u117 117),Z4129⟩,⟨Z945,(R u101 Z1999 101),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z945⟩⟩,⟨⟨(R u1 Z104 1),Z1195,Z2411,Z3613⟩,⟨Z475,Z1425,(R u60 Z2665 60),Z4018⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1758,Z2902,Z4164⟩,⟨(R Z988 u81 81),Z2053,Z3305,(R Z988 u81 81)⟩⟩,⟨⟨Z155,Z1219,Z2435,Z3690⟩,⟨Z501,(R u85 Z1493 85),(R Z2776 u53 53),Z4057⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u101 Z1889 101),(R u121 Z2941 121),(R (R (R u79 Z775 79) u80 80) u95 95)⟩,⟨Z1029,Z2204,Z3328,Z1029⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1280 121),Z2583,Z3820⟩,⟨Z541,Z1560,Z2813,(R (R Z4105 u36 36) u100 100)⟩,⟨Z920,(R u37 Z1959 37),(R u121 Z3137 121),Z920⟩,⟨(R u21 Z1080 21),(R u110 (R u101 Z2304 101) 110),Z3469,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1106 85),(R u101 Z2322 101),Z3495⟩,⟨(R u79 Z343 79),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2592,Z3854⟩,⟨Z546,Z1575,(R Z2829 u53 53),(R (R Z4113 u36 36) u100 100)⟩,⟨Z925,(R u37 Z1972 37),(R Z3155 u117 117),Z925⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1159 85),(R u110 Z2376 110),Z3550⟩,⟨(R u65 Z434 65),Z1375,Z2646,Z3924⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1655 u80 80) u94 94) u95 95),Z2863,Z4137⟩,⟨(R Z959 u17 17),Z2020,(R Z3260 u95 95),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),Z1201,Z2416,Z3641⟩,⟨(R u78 Z486 78),Z1434,(R (R Z2694 u100 100) u124 124),Z4026⟩,⟨(R u78 Z702 78),Z1785,Z2909,(R u78 Z702 78)⟩,⟨Z995,(R u57 (R u41 Z2074 41) 57),(R Z3313 u124 124),Z995⟩⟩,⟨⟨Z173,Z1224,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3697⟩,⟨Z512,Z1511,Z2792,(R (R Z4067 u36 36) u100 100)⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1908 37),(R u121 Z2979 121),(R (R Z801 u14 14) u15 15)⟩,⟨Z1040,(R Z2220 u105 105),Z3412,Z1040⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1128 u94 94),(R u110 Z2361 110),Z3501⟩,⟨Z372,(R Z1335 u94 94),Z2613,Z3902⟩,⟨(R u79 Z551 79),(R Z1579 u15 15),Z2838,Z4117⟩,⟨Z929,(R u101 Z1986 101),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),Z929⟩⟩,⟨⟨(R u65 Z71 65),(R Z1180 u95 95),Z2387,Z3602⟩,⟨(R Z455 u105 105),(R Z1390 u95 95),Z2651,Z3930⟩,⟨Z611,Z1712,(R (R Z2881 u64 64) u184 184),Z4144⟩,⟨Z970,(R Z2033 u36 36),Z3292,Z970⟩⟩,⟨⟨(R u65 Z130 65),Z1206,(R u79 Z2421 79),Z3661⟩,⟨(R u78 Z492 78),(R Z1444 u124 124),Z2764,Z4043⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z1809,(R u121 Z2931 121),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2117,Z3319,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z181,Z1228,(R u121 Z2516 121),Z3755⟩,⟨Z521,(R Z1521 u14 14),Z2798,Z4071⟩,⟨Z897,(R u101 Z1934 101),(R u121 Z3036 121),Z897⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2256,Z3425,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1133 21),(R u110 (R u78 Z2368 78) 110),Z3517⟩,⟨(R Z401 u80 80),(R Z1339 u94 94),(R (R Z2619 u59 59) u179 179),Z3908⟩,⟨(R u79 Z557 79),Z1620,Z2849,Z4124⟩,⟨Z941,(R u101 Z1996 101),Z3231,Z941⟩⟩,⟨⟨(R u1 Z92 1),Z1191,Z2399,Z3609⟩,⟨Z469,Z1421,(R u60 Z2658 60),Z3936⟩,⟨Z615,(R (R Z1735 u33 33) u36 36),Z2889,Z4152⟩,⟨Z982,Z2047,Z3299,Z982⟩⟩,⟨⟨Z147,Z1216,(R u79 Z2427 79),Z3668⟩,⟨(R u78 Z498 78),(R u21 Z1449 21),Z2768,Z4054⟩,⟨(R (R u79 Z772 79) u80 80),(R (R Z1814 u97 97) u100 100),(R u121 Z2936 121),(R (R u79 Z772 79) u80 80)⟩,⟨Z1020,Z2170,Z3325,Z1020⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1271 121),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3811⟩,⟨(R Z534 u15 15),Z1554,Z2806,Z4078⟩,⟨Z903,(R u110 (R u101 Z1939 101) 110),(R u121 Z3040 121),Z903⟩,⟨Z1076,(R (R Z2274 u100 100) u124 124),Z3445,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1143 21),(R u110 Z2372 110),Z3524⟩,⟨Z406,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2642,Z3914⟩,⟨Z567,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2856 u117 117),Z4131⟩,⟨Z946,(R u101 Z2000 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z946⟩⟩,⟨⟨(R u65 Z115 65),Z1196,(R u79 Z2412 79),Z3632⟩,⟨Z479,Z1426,Z2674,Z4019⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1760 u97 97) u100 100),Z2903,Z4167⟩,⟨Z989,Z2057,Z3306,Z989⟩⟩,⟨⟨Z158,Z1220,Z2444,Z3691⟩,⟨(R u78 Z502 78),(R (R Z1496 u94 94) u95 95),(R Z2777 u53 53),Z4058⟩,⟨Z794,(R u101 Z1895 101),(R u121 Z2943 121),Z794⟩,⟨Z1036,Z2214,Z3351,Z1036⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1282 u81 81),Z2588,Z3821⟩,⟨Z542,Z1562,Z2814,(R (R Z4106 u36 36) u100 100)⟩,⟨Z921,(R u37 Z1960 37),(R u121 Z3138 121),Z921⟩,⟨(R u21 Z1081 21),(R u110 (R u101 Z2310 101) 110),Z3473,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1108 85),(R u110 Z2356 110),Z3496⟩,⟨(R u79 Z346 79),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2593,Z3866⟩,⟨Z547,(R Z1576 u15 15),(R Z2830 u53 53),Z4114⟩,⟨Z926,(R u37 Z1974 37),Z3158,Z926⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1167 85),Z2382,Z3551⟩,⟨(R u65 Z440 65),Z1381,Z2647,Z3925⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1656 u80 80) u94 94) u95 95),Z2869,Z4139⟩,⟨(R Z962 u17 17),Z2025,(R Z3261 u95 95),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),Z1202,(R u79 Z2417 79),Z3645⟩,⟨Z488,Z1437,(R (R Z2697 u100 100) u124 124),Z4027⟩,⟨(R u110 (R u78 Z704 78) 110),(R (R Z1787 u33 33) u36 36),Z2910,(R u110 (R u78 Z704 78) 110)⟩,⟨Z1001,(R u57 (R u41 Z2076 41) 57),(R Z3316 u124 124),Z1001⟩⟩,⟨⟨Z175,Z1225,Z2467,Z3701⟩,⟨Z515,Z1513,Z2795,Z4068⟩,⟨Z883,(R u37 Z1911 37),(R u121 Z2980 121),Z883⟩,⟨Z1041,(R Z2222 u105 105),Z3415,Z1041⟩⟩⟩,⟨⟨⟨Z35,Z1129,(R u110 (R u78 Z2362 78) 110),Z3503⟩,⟨(R Z376 u136 136),(R Z1336 u94 94),(R (R (R Z2615 u49 49) u59 59) u179 179),Z3903⟩,⟨Z554,Z1606,Z2839,Z4120⟩,⟨(R Z930 u81 81),(R u101 Z1987 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R Z930 u81 81)⟩⟩,⟨⟨Z87,Z1182,Z2388,Z3603⟩,⟨Z459,Z1391,(R u60 Z2652 60),Z3931⟩,⟨(R Z612 u80 80),Z1729,(R (R Z2884 u64 64) u184 184),Z4146⟩,⟨Z971,(R Z2034 u36 36),Z3293,Z971⟩⟩,⟨⟨Z139,Z1213,(R u79 Z2424 79),Z3663⟩,⟨Z495,(R Z1445 u124 124),Z2765,Z4048⟩,⟨(R u79 Z761 79),Z1810,(R u121 Z2932 121),(R u79 Z761 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u41 Z2126 41),Z3321,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z184,Z1231,Z2541,Z3756⟩,⟨Z522,(R Z1524 u14 14),(R Z2802 u117 117),Z4072⟩,⟨Z898,(R u110 (R u101 Z1936 101) 110),(R u121 Z3037 121),Z898⟩,⟨(R u85 Z1060 85),Z2262,Z3427,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1140 21),(R u110 Z2369 110),Z3519⟩,⟨(R Z403 u80 80),(R Z1340 u94 94),Z2630,Z3909⟩,⟨Z558,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2850,Z4125⟩,⟨Z943,(R u101 Z1997 101),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z943⟩⟩,⟨⟨(R u1 Z102 1),Z1193,(R Z2404 u15 15),Z3610⟩,⟨Z473,Z1422,Z2660,Z3938⟩,⟨(R Z616 u80 80),Z1755,Z2892,Z4153⟩,⟨(R Z983 u81 81),Z2051,Z3300,(R Z983 u81 81)⟩⟩,⟨⟨Z149,Z1217,(R u79 Z2428 79),Z3670⟩,⟨Z499,(R (R (R Z1470 u25 25) u61 61) u157 157),Z2770,Z4055⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u37 Z1879 37),(R u121 Z2938 121),(R (R (R u79 Z773 79) u80 80) u95 95)⟩,⟨Z1021,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3326,Z1021⟩⟩,⟨⟨(R u78 Z287 78),(R u121 Z1274 121),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3816⟩,⟨(R Z538 u15 15),Z1557,Z2811,(R (R Z4103 u36 36) u100 100)⟩,⟨(R Z906 u17 17),(R u110 (R u101 Z1940 101) 110),(R u121 Z3041 121),(R Z906 u17 17)⟩,⟨(R u21 Z1077 21),(R (R Z2275 u100 100) u124 124),Z3446,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1144 21),(R u110 (R u78 Z2373 78) 110),Z3525⟩,⟨(R u1 Z408 1),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2643,Z3916⟩,⟨Z570,Z1650,Z2859,Z4132⟩,⟨Z953,Z2009,Z3245,Z953⟩⟩,⟨⟨(R u65 Z116 65),Z1197,Z2413,Z3633⟩,⟨(R Z480 u14 14),Z1428,Z2677,(R (R Z4022 u36 36) u100 100)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1761 u97 97) u100 100),Z2906,(R u79 (R u78 Z647 78) 79)⟩,⟨Z990,(R Z2058 u100 100),Z3310,Z990⟩⟩,⟨⟨(R Z163 u36 36),Z1221,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3692⟩,⟨(R u78 Z503 78),Z1501,(R Z2778 u53 53),Z4061⟩,⟨Z795,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 (R Z2945 u105 105) 121),Z795⟩,⟨Z1037,(R Z2217 u105 105),Z3353,Z1037⟩⟩,⟨⟨(R u79 Z331 79),Z1288,Z2589,Z3823⟩,⟨(R u79 Z543 79),Z1566,Z2815,(R (R Z4107 u36 36) u100 100)⟩,⟨Z922,(R u37 Z1961 37),(R u121 Z3143 121),Z922⟩,⟨(R u21 Z1083 21),(R u110 (R u101 Z2311 101) 110),Z3488,(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
