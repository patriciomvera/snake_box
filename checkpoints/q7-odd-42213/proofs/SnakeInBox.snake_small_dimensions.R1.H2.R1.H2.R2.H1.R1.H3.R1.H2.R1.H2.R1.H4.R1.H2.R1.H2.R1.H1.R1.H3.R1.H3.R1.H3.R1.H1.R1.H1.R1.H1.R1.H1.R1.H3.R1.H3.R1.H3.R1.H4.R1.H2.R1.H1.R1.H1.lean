import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2715289 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906218125) (lf 6241869853) (lf 3211559)) (node (lf 95117487743109) (lf 105015642742935) (lf 131407277777095) (lf 131951059927056)) (node (lf 118209782145171) (lf 56630151012359) (lf 110620845065368920025317422) (lf 12215189558)) (node (lf 10773132750418740527108) (lf 7583965263) (lf 140754200461528) (lf 126459138850916))) (node (node (lf 1089541) (lf 3288719377) (lf 12913288357932669026382) (lf 3277119)) (node (lf 7674638256168252833928) (lf 12685099180) (lf 66528037642341) (lf 15771828248)) (node (lf 972865490711134356) (lf 57179973926920) (lf 62129856946225) (lf 12080382004)) (node (lf 10846928735012479320070) (lf 6107586579) (lf 999516) (lf 136355548954736))) (node (node (lf 1105927) (lf 3959857203) (lf 436900847076114464) (lf 3277139)) (node (lf 10182728842672787832836) (lf 17114325175) (lf 1925227) (lf 1925148)) (node (lf 14966595735) (lf 5436448837) (lf 9445818464107209818288) (lf 14362894422)) (node (lf 128104447385737) (lf 1761367) (lf 1153061708313116862) (lf 128104447385737))) (node (node (lf 13745036271623) (lf 103915996995749) (lf 130307497435301) (lf 3309935)) (node (lf 47832446984211) (lf 1613893) (lf 7315497005) (lf 786467)) (node (lf 53328528744465) (lf 6376005711) (lf 2056371) (lf 17047249022)) (node (lf 1532079) (lf 14564384921) (lf 3211529) (lf 1532079)))) (node (node (node (lf 548883) (lf 7449485359) (lf 6241755165) (lf 3162411)) (node (lf 112161729912964) (lf 104465886920854) (lf 1071984270166999238) (lf 10200834072)) (node (lf 118209782145159) (lf 118211393151111) (lf 132507192058063) (lf 1376352)) (node (lf 125905692598437) (lf 62128917192781) (lf 1040507) (lf 139653278580836))) (node (node (lf 2483200005) (lf 7583703057) (lf 17114587355) (lf 3293509)) (node (lf 10134659219) (lf 8523341883) (lf 132506789404901) (lf 286748)) (node (lf 1269787) (lf 745539) (lf 508967238281003088) (lf 12214362166)) (node (lf 127005338443943) (lf 1728659) (lf 69827176546398) (lf 127005338443943))) (node (node (lf 2617434119) (lf 12282405043) (lf 6913040483) (lf 3211615)) (node (lf 12147925139) (lf 507936) (lf 1007723) (lf 1376291)) (node (lf 999887088542466190) (lf 7315497029) (lf 1007699) (lf 15302418532)) (node (lf 1044928033423917192) (lf 51682885648406) (lf 17249059056) (lf 1044928033423917192))) (node (node (lf 1677860873) (lf 1098981675319574676) (lf 9003056068993060733092) (lf 3219847)) (node (lf 10256777044238822162438) (lf 11953940561512599404548) (lf 132507057627309) (lf 15435874339)) (node (lf 1335331) (lf 5302181903) (lf 1126034062429536434) (lf 14362173526)) (node (lf 1053944579064430754) (lf 1794139) (lf 3227925) (lf 1053944579064430754)))) (node (node (node (lf 1335429) (lf 11879702695) (lf 53332690034775) (lf 3309867)) (node (lf 927837190414786694) (lf 12819341499) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 18143619751945) (lf 1035941177349128326) (lf 140203773452495) (lf 1925288)) (node (lf 125906229502117) (lf 7583965201) (lf 8523833403) (lf 136354877866086))) (node (node (lf 10000343173) (lf 132503030849681) (lf 17114587343) (lf 3195211)) (node (lf 1220629) (lf 69823216705591) (lf 132506789404841) (lf 12214255644)) (node (lf 14698373275) (lf 1794253) (lf 141303419363565) (lf 125356540198966)) (node (lf 127005875364007) (lf 14832836805) (lf 141304358985967) (lf 127005875364007))) (node (node (lf 11208302727) (lf 12282388627) (lf 1876069) (lf 3178861)) (node (lf 12147925125) (lf 565315) (lf 2056427) (lf 12214255651)) (node (lf 999903581216882830) (lf 15906513101) (lf 679987) (lf 1925187)) (node (lf 876589) (lf 119311441649815) (lf 3195139) (lf 876589))) (node (node (lf 92919001325703) (lf 1499191) (lf 61029808365607) (lf 10939924496)) (node (lf 10268893319) (lf 15369543813) (lf 1957999) (lf 1925283)) (node (lf 811043) (lf 14966972615) (lf 2007269) (lf 139652339056726)) (node (lf 7315267629) (lf 6376087635) (lf 3211543) (lf 7315267629)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 69825498701903) (lf 3244337)) (node (lf 6493974569610265067656) (lf 16845889723) (lf 7047274597) (lf 10201333784)) (node (lf 17593863929864) (lf 5436383241) (lf 9372026984762365821102) (lf 100067638165556)) (node (lf 8412526040113556504708) (lf 131955422773452) (lf 1144052309766652090) (lf 16643981419))) (node (node (lf 11074183301) (lf 1080961229026328744) (lf 53332689952801) (lf 3342667)) (node (lf 15944596496389) (lf 140200551866551) (lf 136904835899561) (lf 786460)) (node (lf 414348759850500108) (lf 1794243) (lf 141303419363505) (lf 131953610063926)) (node (lf 8486322024707295297670) (lf 1098999269854691476) (lf 140204578824383) (lf 8486322024707295297670))) (node (node (lf 13355901063) (lf 3557179428) (lf 486445941139456036) (lf 3211631)) (node (lf 47830433718291) (lf 1614019) (lf 7584194637) (lf 1335363)) (node (lf 2214830097) (lf 15906611405) (lf 2007251) (lf 16107724912)) (node (lf 1417379) (lf 972895731106496662) (lf 3293443) (lf 1417379))) (node (node (lf 92919001391241) (lf 34088551858214) (lf 495453140528414758) (lf 13087408144)) (node (lf 118207768879239) (lf 6912860231) (lf 69826572574799) (lf 16644333688)) (node (lf 1859747) (lf 16040714383) (lf 141303956283609) (lf 1925216)) (node (lf 15906250925) (lf 9224371956933029675162) (lf 3195173) (lf 15906250925))))) (node (node (node (node (lf 548869) (lf 8707709976289488437388) (lf 6510321741) (lf 3227943)) (node (lf 112709673787525) (lf 104465887019174) (lf 128108608413863) (lf 136349106503696)) (node (lf 12282159239) (lf 56630687883271) (lf 110621361578709332567638062) (lf 1376323)) (node (lf 10773348923200854310916) (lf 62128917192783) (lf 136905574121688) (lf 15301697636))) (node (node (lf 1409359877) (lf 7583703087) (lf 12913288357382577635406) (lf 3350935)) (node (lf 1204243) (lf 12685050028) (lf 7584161893) (lf 131951596797976)) (node (lf 972861642219094152) (lf 57179973910536) (lf 62129856716849) (lf 12080472116)) (node (lf 10847144907794593103878) (lf 12470404365078690807826) (lf 884828) (lf 139654083887216))) (node (node (lf 1543577607) (lf 3557187603) (lf 53332622835744) (lf 3293523)) (node (lf 10182836931262867980292) (lf 17114325167) (lf 893035) (lf 16107044892)) (node (lf 14966595727) (lf 6241787981) (lf 9445818464106941382832) (lf 786499)) (node (lf 792726454291169416) (lf 52232641470535) (lf 1148555359906676926) (lf 792726454291169416))) (node (node (lf 1677795335) (lf 99517816152213) (lf 9003074085041039229124) (lf 3342703)) (node (lf 47832446984199) (lf 6778626117) (lf 110016382146554406048989228) (lf 1335392)) (node (lf 6509830169) (lf 7449747535) (lf 1859795) (lf 14362083414)) (node (lf 1925295) (lf 136903762043033) (lf 3293449) (lf 1925295)))) (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 12839366271999406604316) (lf 3195179)) (node (lf 9731956871) (lf 855784546461073558) (lf 1071984270166999206) (lf 10939990040)) (node (lf 1253401) (lf 127007486173319) (lf 132507192058031) (lf 15302197348)) (node (lf 99517145063557) (lf 53331750395921) (lf 1007707) (lf 15435915366))) (node (node (lf 4630683653) (lf 11216124826914795126800) (lf 140202699579599) (lf 3342661)) (node (lf 14161191059) (lf 4228309039) (lf 136904835916005) (lf 1335324)) (node (lf 1270064576834265106) (lf 12175328519692063703106) (lf 508967238281003056) (lf 13087719478)) (node (lf 100616656707719) (lf 14698602707) (lf 69827176546366) (lf 100616656707719))) (node (node (lf 4764917767) (lf 12550840499) (lf 106993846205060452603936802) (lf 3277151)) (node (lf 99516071190661) (lf 4161142816) (lf 1941739) (lf 1376419)) (node (lf 999903581619568790) (lf 7315628109) (lf 1007667) (lf 15435874371)) (node (lf 1044931881915957384) (lf 47834259308566) (lf 17249009904) (lf 1044931881915957384))) (node (node (lf 9739988966106397196292) (lf 1098977826827436180) (lf 9003074083391570215076) (lf 83572547584016)) (node (lf 10268893331) (lf 15369609413) (lf 130307497500845) (lf 15436374118)) (node (lf 303139) (lf 7449862223) (lf 16712114405) (lf 15772336214)) (node (lf 1417261) (lf 6376104027) (lf 3277077) (lf 1417261)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 69825498701915) (lf 3326251)) (node (lf 1187857) (lf 12685107355) (lf 1908841) (lf 10201096216)) (node (lf 17593863946260) (lf 4765294601) (lf 140203773452463) (lf 16107503728)) (node (lf 125906229436549) (lf 101553901350691461298487312) (lf 17114816731) (lf 139653412798566))) (node (node (lf 11074084997) (lf 97318390276241) (lf 1144036915530088654) (lf 3244363)) (node (lf 15944596496403) (lf 69823216672815) (lf 136904835915945) (lf 548892)) (node (lf 119859250946194) (lf 1695939) (lf 132507192107185) (lf 126456051843126)) (node (lf 127005875298439) (lf 14564237461) (lf 141304358985919) (lf 127005875298439))) (node (node (lf 13355786375) (lf 12550824083) (lf 59930162520101) (lf 3244397)) (node (lf 810731505810817156) (lf 581699) (lf 1941613) (lf 12215148598)) (node (lf 1318945) (lf 14832738501) (lf 67076786634802) (lf 1597547)) (node (lf 483375) (lf 122609976533143) (lf 3227907) (lf 483375))) (node (node (lf 84122371432581) (lf 34638307680295) (lf 56631493189671) (lf 11275468816)) (node (lf 12282175639) (lf 1026932878448541828) (lf 69826572574823) (lf 16107044899)) (node (lf 1351843) (lf 16040714439) (lf 16443547829) (lf 15301640288)) (node (lf 7315234853) (lf 14967087323) (lf 3277079) (lf 7315234853)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 69825364451415) (lf 3309873)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 66528037642343) (lf 125354526933016)) (node (lf 119307280507017) (lf 57179973926980) (lf 9372022478413690945710) (lf 12080144436)) (node (lf 1368103) (lf 1728595) (lf 8255283293) (lf 16644923512))) (node (node (lf 13221666949) (lf 1080961229026328720) (lf 53332555735073) (lf 3178833)) (node (lf 29139004497941) (lf 17114325179) (lf 136905372803241) (lf 15301640220)) (node (lf 14966595739) (lf 1925339) (lf 9445818464107210014928) (lf 136351656640566)) (node (lf 92919941079177) (lf 1098997070428668052) (lf 1153061709118554334) (lf 92919941079177))) (node (node (lf 13356032135) (lf 3557179412) (lf 468429893160960036) (lf 3244399)) (node (lf 30238247673863) (lf 1630403) (lf 7584194605) (lf 1597603)) (node (lf 53328528777233) (lf 15906480269) (lf 2007219) (lf 16643981379)) (node (lf 1532077) (lf 999917878962077846) (lf 3318163) (lf 1532077))) (node (node (lf 1155085) (lf 34088551858198) (lf 468430992672604198) (lf 117657408552976)) (node (lf 118209782161559) (lf 6912925767) (lf 69826572574767) (lf 17046683683)) (node (lf 1351717) (lf 8781650092566125265038) (lf 141303956185305) (lf 16107044960)) (node (lf 12684992677) (lf 1810525) (lf 3227941) (lf 12684992677))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 53332555702301) (lf 3309863)) (node (lf 112711552868493) (lf 104465887019158) (lf 127008828350631) (lf 139647641436176)) (node (lf 14429642887) (lf 98531217821735768159698950) (lf 110621361574202983892762670) (lf 1597608)) (node (lf 99517413531813) (lf 6510223437) (lf 140754200363224) (lf 15772450916))) (node (node (lf 2483101701) (lf 3288702993) (lf 140202699612375) (lf 3178821)) (node (lf 1543675923) (lf 1564735) (lf 8121032805) (lf 136349643374616)) (node (lf 972865490711134344) (lf 630851) (lf 62129722695729) (lf 15772057652)) (node (lf 100617059377319) (lf 1761491) (lf 2089087) (lf 139654620758136))) (node (node (lf 2617319431) (lf 3959873587) (lf 53332488618016) (lf 3178845)) (node (lf 99516071190675) (lf 1144019321196298414) (lf 909419) (lf 16643981340)) (node (lf 14966841505) (lf 7315529805) (lf 9445818463007429755056) (lf 1597536)) (node (lf 1044931881915957412) (lf 52232641470487) (lf 141304358969585) (lf 1044931881915957412))) (node (node (lf 1140924421) (lf 846776247694688404) (lf 9003074085041039229092) (lf 3252619)) (node (lf 10256632912558071889926) (lf 5167947781) (lf 132507057823949) (lf 15301640227)) (node (lf 6509830161) (lf 6375989319) (lf 1859763) (lf 125358687682646)) (node (lf 1532067) (lf 16711884953) (lf 3178765) (lf 1532067)))) (node (node (node (lf 1106053) (lf 7449468967) (lf 14832845004) (lf 3244331)) (node (lf 11745239183) (lf 1531963) (lf 1044962122311188646) (lf 11275534360)) (node (lf 18143619768341) (lf 127008023044231) (lf 140203907735759) (lf 15436415078)) (node (lf 125906229469349) (lf 7584096337) (lf 1007675) (lf 15772467302))) (node (node (lf 4630814725) (lf 97318524493969) (lf 14967038159) (lf 3293511)) (node (lf 14161207443) (lf 8523341879) (lf 128108608659625) (lf 1376284)) (node (lf 12550627475) (lf 1695949) (lf 508967238012370992) (lf 117659958689846)) (node (lf 127005875314855) (lf 14430134419) (lf 69827176415294) (lf 127005875314855))) (node (node (lf 4765048839) (lf 12148170899) (lf 15504023779) (lf 3318163)) (node (lf 10268876933) (lf 393248) (lf 1958123) (lf 12080021539)) (node (lf 999903581619568782) (lf 14027432133) (lf 811091) (lf 15436636262)) (node (lf 1044931881915941000) (lf 51682885550102) (lf 3162371) (lf 1044931881915941000))) (node (node (lf 84122371432583) (lf 9002857884217955877012) (lf 9003074085041038983332) (lf 9663905808)) (node (lf 100615582834835) (lf 13758931077) (lf 1080994218402152652) (lf 1925155)) (node (lf 319523) (lf 7449731087) (lf 2040053) (lf 131955757547606)) (node (lf 3288703013) (lf 6241869907) (lf 3293461) (lf 3288703013)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 53332690001999) (lf 3178801)) (node (lf 44533509398541) (lf 16845873339) (lf 62129454243941) (lf 13087473688)) (node (lf 13745371906056) (lf 5436399625) (lf 131407143362735) (lf 16644374648)) (node (lf 6641602578041397330052) (lf 132505178595473) (lf 17114816699) (lf 16107044971))) (node (node (lf 13221568645) (lf 132503030833321) (lf 53332690051153) (lf 3260747)) (node (lf 29138736029715) (lf 11732696719070832541742) (lf 136905372803301) (lf 1597468)) (node (lf 51129237069845) (lf 1794255) (lf 141303419363561) (lf 12214689846)) (node (lf 6715398561535624495238) (lf 1098999269854691524) (lf 141304358887615) (lf 6715398561535624495238))) (node (node (lf 13355835527) (lf 6863008549520194945170) (lf 59930162274341) (lf 3309933)) (node (lf 1237015) (lf 680003) (lf 7584194661) (lf 548899)) (node (lf 2214830105) (lf 15906480325) (lf 2056437) (lf 1925315)) (node (lf 10994736881380318609442) (lf 999917878962176198) (lf 3252619) (lf 10994736881380318609442))) (node (node (lf 92918464454789) (lf 34638307680279) (lf 61029808136231) (lf 100065222246416)) (node (lf 14429659287) (lf 1630279) (lf 62129856897103) (lf 16107462768)) (node (lf 1368227) (lf 13893165199) (lf 2007221) (lf 15435874400)) (node (lf 11879686309) (lf 16846135515) (lf 3244315) (lf 11879686309)))) (node (node (node (lf 1597587) (lf 16040452239) (lf 69825364418639) (lf 3326257)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 7584161895) (lf 126454038577176)) (node (lf 720660063086346376) (lf 43985163288584) (lf 1974385) (lf 13087703092)) (node (lf 56628540203047) (lf 6107619411) (lf 8188166236) (lf 17046683755))) (node (node (lf 13221798021) (lf 1466419) (lf 53332622934096) (lf 3162451)) (node (lf 29138736029701) (lf 12819292335) (lf 1117024664621465828) (lf 15435874332)) (node (lf 10805764239) (lf 1053962173398220994) (lf 9445818464107210014896) (lf 139650191573046)) (node (lf 128104447402149) (lf 1098999269451923604) (lf 1153061709118554302) (lf 128104447402149))) (node (node (lf 7305658333200028598407) (lf 29140413874196) (lf 125909316706469) (lf 3260783)) (node (lf 47830433718279) (lf 1728707) (lf 7315693645) (lf 14362001443)) (node (lf 6509830173) (lf 1695823) (lf 2056419) (lf 16644595832)) (node (lf 1925293) (lf 999917328870719638) (lf 3326211) (lf 1925293))) (node (node (lf 42334217805837) (lf 30239925518358) (lf 495453140528185382) (lf 9664462864)) (node (lf 12282159251) (lf 5839052807) (lf 69826438291535) (lf 17046986878)) (node (lf 55528894341157) (lf 1712209) (lf 1153058410180968664) (lf 16643981408)) (node (lf 15906218149) (lf 6510321755) (lf 3309861) (lf 15906218149))))) (node (node (node (node (lf 548871) (lf 4228259887) (lf 6510321693) (lf 3326247)) (node (lf 112711552835717) (lf 100617260679318) (lf 131407143297191) (lf 10200776728)) (node (lf 14429905047) (lf 127008023109831) (lf 140203907735783) (lf 14362673238)) (node (lf 95119098552453) (lf 7583965261) (lf 2056315) (lf 131956697071716))) (node (node (lf 4630585349) (lf 7583703085) (lf 14967070935) (lf 3227973)) (node (lf 5570207763) (lf 4228341815) (lf 8121098345) (lf 139648178307096)) (node (lf 972865490711117960) (lf 647235) (lf 62129722499121) (lf 139650057355316)) (node (lf 96218610196615) (lf 1794259) (lf 69826438225983) (lf 96218610196615))) (node (node (lf 4764803079) (lf 3691405331) (lf 1859683) (lf 3293533)) (node (lf 10268876947) (lf 507952) (lf 876643) (lf 17046683676)) (node (lf 10403111055) (lf 6241755205) (lf 1007715) (lf 15301640259)) (node (lf 8560081976655523119240) (lf 51682885648454) (lf 17249059064) (lf 8560081976655523119240))) (node (node (lf 1677795333) (lf 1098981675319574692) (lf 8707908163813707907236) (lf 3187075)) (node (lf 10256777027746147745798) (lf 6778560517) (lf 132507057823917) (lf 15302156388)) (node (lf 10805780625) (lf 7449731143) (lf 1728691) (lf 126458199326806)) (node (lf 1925307) (lf 136354006220952) (lf 3178773) (lf 1925307)))) (node (node (node (lf 1204357) (lf 7449600047) (lf 1826911) (lf 3260715)) (node (lf 13892722831) (lf 549473243359494170) (lf 1071984270166769830) (lf 98966247473176)) (node (lf 13745439023113) (lf 963883583311200390) (lf 140203907735727) (lf 1376363)) (node (lf 125905424130181) (lf 6510223377) (lf 8523833435) (lf 131956831289446))) (node (node (lf 9463472261) (lf 132503030849705) (lf 17114587351) (lf 3162443)) (node (lf 7748434236364146507923) (lf 8523341871) (lf 136905372803303) (lf 12080021532)) (node (lf 14698111123) (lf 1679555) (lf 508966138500743216) (lf 12214599734)) (node (lf 127004935774343) (lf 14161584277) (lf 69826371108926) (lf 127004935774343))) (node (node (lf 10134560903) (lf 12550856883) (lf 8634112179769926238370) (lf 3162467)) (node (lf 12147957909) (lf 1597507) (lf 1925347) (lf 12080930868)) (node (lf 999903581619536014) (lf 14832771277) (lf 811059) (lf 876611)) (node (lf 483373) (lf 122610110881991) (lf 3187075) (lf 483373))) (node (node (lf 92918464454791) (lf 1098981675319459988) (lf 1892455) (lf 9663963152)) (node (lf 118207768879251) (lf 125907840311429) (lf 1080994218401956012) (lf 1335403)) (node (lf 417827) (lf 4058707078566841466894) (lf 16712114357) (lf 136353804124246)) (node (lf 3288702989) (lf 8255152219) (lf 3326229) (lf 3288702989)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 69825498701911) (lf 3211569)) (node (lf 44533509398537) (lf 12819325083) (lf 66527500755045) (lf 117657945423896)) (node (lf 17593863946248) (lf 7047012361) (lf 8855513644349823500462) (lf 17047027838)) (node (lf 8412490009117514285188) (lf 132505178579089) (lf 16846119099) (lf 16108052592))) (node (node (lf 11074117765) (lf 132503030800529) (lf 53332690051105) (lf 3293515)) (node (lf 29139004465171) (lf 12819325111) (lf 132506789388457) (lf 14362001436)) (node (lf 51129505521685) (lf 1925327) (lf 141303419363537) (lf 15772074038)) (node (lf 8486285992611741450374) (lf 990910679371776148) (lf 141304358756543) (lf 8486285992611741450374))) (node (node (lf 11208417415) (lf 1482805) (lf 486445941139456068) (lf 3342701)) (node (lf 30238247673875) (lf 811075) (lf 62129722662989) (lf 1597475)) (node (lf 53328528777241) (lf 13758931085) (lf 2007267) (lf 16107044931)) (node (lf 1433773) (lf 999917878962176150) (lf 3260675) (lf 1433773))) (node (node (lf 92919001325701) (lf 34638307581975) (lf 495453140528414790) (lf 9664225296)) (node (lf 100615582834823) (lf 5839118407) (lf 62129856897071) (lf 16643981347)) (node (lf 1466531) (lf 16040845519) (lf 2039929) (lf 876640)) (node (lf 12685025453) (lf 16846119067) (lf 3178789) (lf 12685025453)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 12913153249393756520526) (lf 3211583)) (node (lf 7674638256168252850312) (lf 12685099188) (lf 8121032807) (lf 10201423896)) (node (lf 7969714099905612644488) (lf 57179302821896) (lf 62129856946257) (lf 117659824472116)) (node (lf 56628540137479) (lf 5839151123) (lf 999532) (lf 17047576702))) (node (node (lf 7231862348606289805445) (lf 3691421747) (lf 53332622934048) (lf 3227987)) (node (lf 29139004465157) (lf 140200551833775) (lf 1117024664621449384) (lf 876572)) (node (lf 12819112087) (lf 1679437) (lf 8892402629997261095088) (lf 14362001475)) (node (lf 128104984289445) (lf 1098999269854576788) (lf 1153061709118423230) (lf 128104984289445))) (node (node (lf 1122313) (lf 3557064724) (lf 128108474179749) (lf 3285391)) (node (lf 47832447000599) (lf 1859779) (lf 7315693613) (lf 14362632278)) (node (lf 2214797329) (lf 5436465223) (lf 2056403) (lf 17046683715)) (node (lf 1433763) (lf 16711885015) (lf 3350935) (lf 1433763))) (node (node (lf 9887797121270329483268) (lf 34088551759894) (lf 495452590436827174) (lf 15771762704)) (node (lf 14429642899) (lf 56630687948871) (lf 69826438291503) (lf 12080971828)) (node (lf 55528894275589) (lf 6510223439) (lf 140754200461544) (lf 17046683744)) (node (lf 15906349229) (lf 53332555816989) (lf 3326245) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a3d3c2fb078d 0x9ba3d4c0e101c6 0xa12132c2650ab6 0x16242d647ab8492) (w 0x1ebe2a485ac8f5b 0x11b23d8c403087d 0x60a233c4670aae 0x2c2e685cf0bee)) (q (w 0x1ece2b2848a88db 0x16aa3dac0df0225 0x1a408b47b789e6 0x1eee2a5827a8f73) (w 0xeda3dec5510791 0x9ea1dbc3bf0ab2 0x3d41eb43bf847e 0x3ac078801e8f7f))) (q (q (w 0x1f0e05d825a8f83 0xee23e2c44908ed 0x19a431847c7819e 0x1f2e334860a8f93) (w 0x1c9c1d2842f07ad 0x15341e347cd8e3e 0x1f4616082888f9f 0x1a9c3e9c2c10509)) (q (w 0x16242d447d58d22 0x1f662a485a88faf 0x16242d547db878e 0x1f1e2ba87c68fbb) (w 0x16243efc2ad0b59 0x69e0d381e88fc3 0x39202ec1af00b9 0x6140f445f18be2)))) (q (q (q (w 0x1f9606786ae8fc7 0xb2a3f3c23f04b9 0x33c37f47e9854a 0x1fb606787268fd7) (w 0xcac308864d0c6d 0x6ac14347ef83aa 0x32412682688fe3 0x1fd6064801e8fe7)) (q (w 0xda61b4836d0fb5 0xdb60ea85df0c25 0xa22309c3a50771 0x10bc3df47db8356) (w 0x1fde27985ae8f7f 0x9a23fcc55b050d 0x7d40f447fb8492 0x1be43ae801e8ffb))) (q (q (w 0x1a8c250869a8ebb 0x20060d6848e8fff 0x16b2401c2b903d1 0x159c143458f8b1e) (w 0x184630881d4900b 0x72a2edc1eb0bb6 0xdcc28d4807835e 0x1b7c3a087c08a37)) (q (w 0xa1c36947c181ea 0x1682404c17502ee 0x3443fa480b880e 0x203626a85a28feb) (w 0x9e2407c5890b41 0x199c3044811855a 0x3040ea85e71027 0x75440985e4902b))))) (q (q (q (q (w 0x165c2b4407f80fe 0x105c2e186a68bcb 0x204e13c83c7054a 0x205e19587c90cb1) (w 0x152c3ef48198a02 0x207620b88111037 0x207e2b684830b05 0x1834410c6650ba5)) (q (w 0x54c22148238016 0x7f42774825829e 0x732413c46308d2 0x20a627781f903fa) (w 0x20760d6881d0d21 0x1a32410c8210c65 0xf7c34b819b103a 0x100c21e481d903e))) (q (q (w 0x20b62b085c29057 0x1ea434887d50582 0x35435386930d12 0x15a42d982848f53) (w 0xa9413c47d584a2 0x7c3ea8691104a 0x17542e987a90042 0xf14415832b0c66)) (q (w 0x1a9c349869f01aa 0x1f561ce85510736 0x9aa412c4070889 0x66c13e47e38fc6) (w 0x20be17888269057 0x1a44418c1ad0d19 0xb6c2a887d51056 0x121c02d819b02ea)))) (q (q (q (w 0x1a8c1c68697090a 0x20ce11f82588fab 0x7a411f85951025 0x1a840c681890d1e) (w 0x20a402f831c9027 0x5d40d4881308ca 0x1a8441382e10336 0x1a4434686a3071a)) (q (w 0x121c24182f51062 0x2084195431d890a 0xf1c1e584110f52 0xb8c17386930d3e) (w 0x1ea6251838d0636 0x9aa409c54708b1 0x1ea434d48218492 0x171435187d5063a))) (q (q (w 0xdc42bf881d0d4e 0xc3c196835d06ea 0x15b440f83df0d2e 0x120c02d82f505b6) (w 0x105c1e3431d890e 0x1f5612581e88f53 0x9e240ec54f04f1 0x634232481f847e)) (q (w 0x52414b82c49053 0x177c2ee4831829e 0x177e12680ae8bbb 0x9a415b81fb03d1) (w 0x20d612487ab04d6 0x165c41bc24f0ad1 0x20ee12781e89073 0x207a41ec5890b39)))))) (q (q (q (q (q (w 0x15bc2bf483f855a 0x210e1c684429083 0x1112422c2db061d 0x21260b18847871a) (w 0x15f2425c2c10b79 0xc3a2bec56d07be 0x15b42bf484d86e2 0x21462ca81e8909f)) (q (w 0x105c429c0df0799 0x215e26d859e90ab 0x167a42cc21f0599 0x35408b485b8a42) (w 0x217e1be844490bb 0x174e2ea85d30015 0x17922eac56b08c5 0xdb433145e58756))) (q (q (w 0x218e269853e90c3 0xa12432c1ad0d59 0x219e0ba81b11076 0x7a434c24904cd) (w 0x6a40f4486b849a 0x21be26a859c90db 0x752438c4190b59 0xe3c22248239046)) (q (w 0x21d62e2871690e7 0xc6a43bc54b04b5 0x18340ea4879871a 0x21ee2a384568c1b) (w 0x21aa319c6330655 0x9be13782690316 0x13442b082950fc5 0x21ae1c786848fc7)))) (q (q (q (w 0x119243ec5490b41 0x8a4165487f89d6 0x220e0fd82689103 0x462442c54b0b59) (w 0x1734005488780ce 0x37c1e545cd8b9e 0x222605685688b9f 0x21ba445c0d50799)) (q (w 0x1344428488d8b12 0x223e21485c290a3 0x2c408948918b26 0x218244ac0d51127) (w 0x16b410785010552 0x8fc13e48978b52 0x226e0b188429133 0x9f244ec5230885))) (q (q (w 0xd400f489f81be 0x7342b3824d077a 0x9bc0c281f704d6 0xea400f48a18fea) (w 0x1fd413585690316 0xcdc20688a10faa 0xf7c187832d066a 0x6a413785830fc6)) (q (w 0x1fd42b784850906 0x9be16d817500b6 0x170c1cd87a90e2d 0x7a414a82910ad2) (w 0x924410826903f6 0x16c0ba82f5036a 0x1c442b78485090e 0x1f562a8827c890b))))) (q (q (q (q (w 0x37c17a88a18796 0x12140d887070e02 0xf7c383830f06e2 0xc74241819b0b06) (w 0x5d402d87f50ade 0x11a2242c26f05b6 0x15441e547f585e2 0x228606f88a09147)) (q (w 0x462452c2c10b85 0x1f2c32448a7817a 0xf7c2c147cb83aa 0x22ae2b684831153) (w 0x1ada456c05b1089 0x22ac2c488551016 0x1ac2455c2f5063a 0x22ae2c488ab1016))) (q (q (w 0xb22457c2290599 0x152c2d048b1854a 0x1ac245ac25b1167 0x1f0a45bc38d104a) (w 0x1ac4459c4071166 0xc3a45dc31d1173 0x16c187c2db1152 0x214245ec4830ada)) (q (w 0xcac0d486370bb6 0x1cfc36e87690e0e 0x168420183fd1142 0xaac15385c30b0e) (w 0x5d417a881f054a 0xd7418e84870336 0x1dc22edc371060e 0x22f418385db1142)))) (q (q (q (w 0x22ec455819b05ea 0x8fc3e145db863a 0x162440586ac8f87 0x22ee2b685829157) (w 0x1722432c8650bb5 0x105c38b48bd914a 0x21d445e48bf8e0e 0x121c2d085870b12)) (q (w 0x15a243ac5db06e2 0x219245ec3a904a2 0x10fa432c875080e 0x219437f4875882e) (w 0xaec2e14865890a 0x230e42881e91183 0x176c38f88a10e31 0xbd40cd8865035a))) (q (q (w 0x15fc1838485063a 0xc3a18ec56d0906 0x16c241831d0ada 0xc761f28582861f) (w 0x160a242c3e51175 0x120c24245db87c6 0xf5a187c30f0e33 0xa6c2b44865874a)) (q (w 0xf4c426429b853a 0x1f24324429d85b6 0x1f2621183d38656 0xf1a426c5951181) (w 0x20b43e948c18a92 0x160a416c0f30582 0x15bc2c148c58ad6 0x7ee0fd82a0918f))))))) (q (q (q (q (q (q (w 0x574464c407108d 0x233626985a29197 0xa8a467c1670d09 0x10fa14fc29f03b6) (w 0x1ed2151c40702b6 0x2ec35c48d182aa 0x55416648d3861e 0x1d8c450869891ab)) (q (w 0xbd40cd87190e5e 0x1c661878709035a 0x9be187826f0e11 0x1c8411f88d304b5) (w 0x1c240d6872f04de 0x176c34c426f861e 0xc3c241871904de 0x3cc142426f8ada))) (q (q (w 0x9742a784588e33 0x150c1a8853c91a7 0x22a62b688a88a7b 0xf2c46bc54d08ed) (w 0x236e1c8832091b3 0x123246ec4f30b51 0x238625588df889a 0x11e2471c51303d1)) (q (w 0x16c14348e58892 0xdcc28c48e780b2 0x13f427f87ee91d3 0x23b62a6847a91d7) (w 0x11e2477c44d0915 0x151c23b48f189e6 0x23d607d880891e7 0x124247bc4d50b3d)))) (q (q (q (w 0xa943d648f985ea 0x23f625588c491f7 0x9ac134829103f5 0x23fe47683ca83f7) (w 0x6d2480c2fb0799 0x240e10b828100ae 0x1ff2482c2fb0795 0x14c24647fd8426)) (q (w 0x242606783ba920f 0x242e2ab856504cd 0x24362ab856504d5 0x243e2ba83a51211) (w 0x2a488c35b0111 0x12a424645dd8bba 0x6cc1434913889a 0xde01b80a0922b))) (q (q (w 0x200a48bc2fb08f9 0x7841504803857e 0x15cc0c9826a9233 0x247610c82829237) (w 0x9243d58217050d 0x220e441826a842f 0x247e0cd82a50511 0x11ea490c3910a5d)) (q (w 0x249617d89238892 0x20d211cc1f50471 0x15c1414835842e 0x24a613888f4924f) (w 0x2142495c44d0911 0x143e2e085bf0a1e 0x924496c0f30fa5 0x7a415d85be925f))))) (q (q (q (q (w 0x5d4481493190a2 0x9560bb82549207 0x145a2ccc4d10b31 0xb6c1884517899a) (w 0x113e16f844e8623 0x6d2179c2d905e5 0x5d40dc41b582ea 0x6de0ba81b68373)) (q (w 0x13b228cc4cd0a31 0x132c27744ed8996 0x65e0b9819689df 0x6620cac1730329) (w 0x133428d419982e6 0x24ce2b788688a37 0x243a410c56f1041 0x5cc3fe490f87c2))) (q (q (w 0x23a626688e88ffb 0x682271c4c309c5 0x5b40d141a182da 0xe8e16a83a28347) (w 0xc12174c2d105d1 0x5ac0c0430585a6 0x140e26285028303 0x1402282c4c50a09)) (q (w 0x131c2254501898a 0x60e0b581828897 0x24223fac5710fe9 0x126449249098aea) (w 0x1f8e2aa87e2926b 0x20ba1b4c41d06d1 0x1314475482f8ae2 0x11b60b5846c91d7)))) (q (q (q (w 0x2a2ecc5d90015 0x175c00545d18ba2 0x175e30481d48017 0x752304c60b03a9) (w 0x18bc19541d58c1e 0x183e318832a8c17 0xcaa317c6350655 0x18e419546318c6e)) (q (w 0x18d632183a28657 0xe8a31bc63f0745 0x18f41d146398c82 0x112e327844a8747) (w 0x182a2ebc6670bad 0x199c1d1460b8cce 0x112e333844a8747 0x17422fcc6690bf1))) (q (q (w 0x19a430445d18cd2 0x183e334860e8c13 0x17ea2f4c6650bd1 0x199430145fb8cca) (w 0x189e33286268c07 0x197231bc6650c6d 0x197c005463d8cbe 0x75632f81d48017)) (q (w 0x178a317c65f0c5d 0x19342f645e38c9a 0x18a632686288bdb 0x191a316c64d0c59) (w 0x19342ec463f8c9a 0x18c632686308bb3 0x17fa31ac64d0c69 0x188c30345ff8c46)))))) (q (q (q (q (q (w 0x17be31185ee8c0f 0x7a30ec6230c39 0xccc00f46238eaa 0xb7616e801e8667) (w 0x7a16cc2d9003d 0x1d4c00f46418dae 0xb3e167801e8c87 0x7a16dc2db003d)) (q (w 0xcbc00f42df85be 0xce619c801e865f 0x7a323c705003d 0x1d8400f464d8e92) (w 0x19763ac801e8c9f 0x7a32fc741003d 0x1d3400f46658e56 0x19a634a801e8ccf))) (q (q (w 0x7a34ac745003d 0x19e400f46d78e3a 0x7e35a801e8cf3 0xcf200ec01d0679) (w 0x4c19e46b58db6 0x6600c833c8027 0x188a19ec6f10d69 0x5e422746238de2)) (q (w 0x19060b48640889f 0xb3a321c6ef0c85 0x5e416f42cf8db2 0x112e0b8844a85bf) (w 0x1932323c6cb0c8d 0x1bf4327464d8dce 0x197637a865c8c9f 0x199232fc6df0cbd)))) (q (q (q (w 0x1bac33346658da6 0x19a634586688ccf 0x1b5a34ac6e30d29 0x19c433c46b58d9e) (w 0x7e355801e8cf3 0x208a36bc8670511 0x1d7236dc2430482 0x1e6c0098019003a)) (q (w 0x1c760d6848c8e0b 0x165444182a104d1 0x8fc12d472b8ac2 0x634126826a8e83) (w 0x1d2640182848e8b 0x1d3611484d51241 0xf341cf82fd0ba5 0x62c13547538792))) (q (q (w 0x1e223acc2490eab 0x12943984761894a 0x1cae2aa872a9047 0x141c433c1ad0915) (w 0x11642a3859c9243 0x24e61c68322926f 0x24ee2b683df0b01 0x163a49ec0d70ba5)) (q (w 0xe24195458f8826 0x3fc05743898706 0x3a400585f2927f 0x2506123827a81d3) (w 0x104c21f494381ae 0x251e2128704928b 0x17aa4a4c55104f5 0xffc4a245eb8016))))) (q (q (q (q (w 0x32406882ce928b 0x253606883b89297 0x11da4a7c0b30bb1 0x254e224895189e6) (w 0x1e7c00980190c9d 0x255e22c878892ab 0x5ac0b884590dc9 0x24f606d893c92b3)) (q (w 0x115a4adc1090c9d 0xb4416b874709aa 0x130c264859e92bb 0x25862c488f692bf) (w 0x1f224b1c4c90b39 0x203c4b2c5a10b16 0x25a6122855292cf 0x1d724b5c58d0b41))) (q (q (w 0x16aa4b6c0ff020a 0x18524b7c2070412 0x182c31d49718bae 0x81c102827e8c77) (w 0x258e261896292e7 0x13741a0887b0b39 0x17ae2f580c292eb 0x23924bbc04b08f5)) (q (w 0x11624bcc209040a 0xdac23b497b8892 0x1244bb497d86ca 0x25fe2e9861892ef) (w 0x16a24c0c44908ad 0x16b24c1c4c9098a 0x115a4c2c2a90b22 0x11244bb49878696)))) (q (q (q (w 0x262e1d283bc9313 0x106422183630b51 0x263e26f859e931b 0x154a4c8c2a90591) (w 0x26562cd899388a6 0x17aa43dc87b0b3d 0xf416c4997814a 0x266e1c783229333)) (q (w 0x267626f8813131d 0x4c00e80190c99 0x26860f885a2933f 0x16fc2e185070b95) (w 0x269628385c29347 0xa2a4ccc1731331 0x103c1ed49a7820e 0xcac26f836c9353))) (q (q (w 0x26a617a89a89357 0x10324d6c5910b55 0xc1c1bd49af86a6 0x10b404783950a12) (w 0x18c432a84e286f7 0x26ce33185009363 0x240e2e1890307b9 0x122a4dac3450fdd)) (q (w 0x6c424549b78a0e 0x6432f49b98a16 0x26ee3b5801d0026 0xad2061c0a50185) (w 0x15742e146218c42 0x26fe1d283dc937b 0x9ea4e0c9850fdd 0x7b449b481b9036)))))))) (q (q (q (q (q (q (q (w 0xb9c18f49c383e2 0x271e17a83da938b 0xee41dd835305e5 0x3e00780c91393) (w 0x10fa4e5c3350819 0x644cc49cd86c2 0x2746203843e939f 0xeec1a9801305e5)) (q (w 0xb0c28749d38772 0x1064209863093ab 0x27661f5842293af 0x25563cf801d12a9) (w 0x276e1d283df0771 0x1f4a4eec42f0ebd 0x135429749df820e 0x278e1b985c293c3))) (q (q (w 0x110a1c5c38b0889 0x5cc13349e5871e 0x158413549e782ee 0x27ae17a83dc93d3) (w 0x34400f49ed81aa 0xb6a4f8c10513df 0x3244f749f38192 0x206e156881a93df)) (q (w 0x123424482190369 0x113e267844e836b 0xb724fac5890f6d 0x22c04c49f7875a) (w 0x27ee034899a93f3 0xdfc18d83650885 0xb24103822a93fb 0x45a4ffc4df059a)))) (q (q (q (w 0xb9c18c81190186 0x280603181168187 0xb32501c3610f91 0x4cc0a849c39386) (w 0x281e4bc82ca940b 0x137422b4a098556 0x26ac2d14a0b85c6 0x19c446149ab92c6)) (q (w 0x8d411b822f0cfe 0x8dc43146718a7e 0x230e21785c290c7 0x17a44ff80c308ad) (w 0x101c30786330c2e 0x28361c783fd0806 0x17a44ff80c310f5 0x101c30786330c2e))) (q (q (w 0x30e1c783fd0806 0xb5c33b886308ad 0x147428380c305a2 0xbca061c38f06fa) (w 0xb4418d45e986aa 0x5ec0e3486385a6 0x283e224897c93ff 0xc6a508c97d0885)) (q (w 0x18a432a4a1385f2 0x27364e684448cab 0x71a4b8c9710455 0x67413c4a1580be) (w 0x67c13e4a178556 0x18342ec893d1433 0xd7c23b4a1b8c22 0x28465088a1d86c6))))) (q (q (q (q (w 0x162c26e837f1355 0x16842d18445040e 0x101c16682c912d6 0x162c26e8a029357) (w 0x10fc2d085a3088a 0x1c0c38586ad080e 0x280e2e385a50e1e 0xdf41c788cd0ce1)) (q (w 0x19c620784b10a0e 0x1d2c2118a090f95 0x140a194c6d50652 0x12c406144238cb2) (w 0x27c017809c8187 0x12c4283853e8f97 0x287e11282cc9413 0xc06180819f08f5))) (q (q (w 0x16cc39588950f55 0x28861d285688b67 0x10fc338844f0b66 0x26ac35845b38492) (w 0x11142d987290da2 0x25d419489668b67 0xd842d289c30ce2 0x25ac4b18445087e)) (q (w 0x26d2194c5b3094a 0x11144d082070b16 0xb244b585a10b46 0x1b943a389cd059a) (w 0x1af2194c3290f06 0xdfc50680c30892 0x101c35986bf0a3a 0x283c35e40c3894a)))) (q (q (q (w 0x27c44f783dd061a 0x27f417083bd0192 0x30c221840f0f92 0x1acc35d84a5074a) (w 0x101c20183fd0d7e 0x169412b832907f6 0x1e642d289648187 0x10fc36284070eb6)) (q (w 0x1b14203838506fe 0x172c2e38a030186 0x30c3628407088a 0x30e2e585c71406) (w 0x602194c42507a9 0x58c06145b383e6 0x19c625889208187 0x122a490c4f108f1))) (q (q (w 0xa72137c48904de 0x55c4e8429d80b2 0x259e0b089e492cb 0x27404f802f0111) (w 0x27606a8288805f 0x16f204fc4f30fad 0x135443d49758a2e 0x241e02889069357)) (q (w 0x26d614380510245 0x16c10c8487036d 0x273603981269387 0xc424f8c5c50b09) (w 0x280e1ec83d706e2 0x3c40924a0d875a 0x11da511c06d02ce 0x49a17cc4f505f2)))))) (q (q (q (q (q (w 0x11a2512c121009e 0x220c0cb4a27921a 0x15d4134419784d6 0x28ae47687a69453) (w 0xa9406a82890336 0xbec24f87ad1202 0x139c0c88464945b 0x28c6257857e945f)) (q (w 0xc3e244830f0915 0x1752519c44d08c9 0x247251ac4ab089a 0xe941ec491d8436) (w 0x28e60cd8934946f 0x28ee06880c90c8d 0x1eaa51ec1b311c1 0x1502493c249124e))) (q (q (w 0x15c0db4a3f86fa 0x29061c6852e836f 0x87c2954a4389aa 0x12ac226830e948b) (w 0x2926255857e948f 0x1d4c06c80dd0bb9 0xdba525c6330656 0x13e417b836986d2)) (q (w 0x293603488da86df 0x293e1fe8411087d 0xb32528c403108d 0x5bc13c4a539342) (w 0xb4c2e74a5582da 0x12844ae4a5785aa 0x11342b44a598e8e 0x29762c4855294b7)))) (q (q (q (w 0x15b41da803b0771 0x29860ab811294bf 0x1cfa531c1630225 0x12ec3814a6594ae) (w 0x216c2d54a678eae 0xb5411f855290b7 0x29ae2c48a6985ae 0xb4416984a710f1)) (q (w 0x29be0ae86b294db 0x294c166809500fd 0x101c0ae84450272 0xc94001874f0daa) (w 0x11fc4d2874a80ff 0xc9c16987570a06 0x1aca04ac75f05ae 0xa9c155812900fe))) (q (q (w 0xc96536875680ff 0x8a411288610129 0x99204ac74f0daa 0xb4c3d44861831a) (w 0x81440a49a585aa 0x16340ae84371342 0x154c16482c704b6 0x1b5416a823f103e)) (q (w 0xb5c00480030e9e 0x1fc53782c8902b 0xf843df407f8e52 0xb4c1e547bf874a) (w 0x4c16749a185aa 0x248c3a54a6f803a 0x29ce536874294e3 0xb1a53ac5fb0305))))) (q (q (q (q (w 0x1a408c4a77855a 0xf5c1b883d894f3 0x29f61ef83d694f7 0x29fe0b380790239) (w 0x1ed2540c2ad0591 0xd4c1dd4a8382ae 0x8d429e43538772 0x2a1627884768a7b)) (q (w 0x268439f4a878e96 0x2a2e15687b69513 0xf5a546c4b90e05 0xf7c547c3d500b2) (w 0x1f844ee4a91874a 0x8dc0e34a93881e 0x4141ee4a9580be 0x2a662758194952f))) (q (q (w 0xf1a4d2c9a50e85 0x2a2a54dc2d505a6 0x8dc2a14a8b8b12 0xe3427886770eae) (w 0xc6c23b837d071e 0x150e16b82d105a6 0x96a3f0c4170fc1 0xc241ee4a9d8162)) (q (w 0x2a7e03887028613 0xb224eec9dd0e7d 0x6bc4894aa182aa 0x127c3ab874b061a) (w 0x3e45444aa3894e 0x1d0438d4a8981aa 0x2a7c08f80b1019e 0x1fc3a14a899512)))) (q (q (q (w 0x2a7e25b870280ff 0x31412683ad015d 0x6453743ad81de 0x2a960ac82cc94df) (w 0xc7a537c75114dd 0x17c553c2d105a6 0xb5c16a8a5c9553 0x29ae535875e94bb)) (q (w 0x2aae11f82ad04f5 0xe442964aad81be 0x7fc27743918452 0x2a3e1d58a8e955f) (w 0x218a558c4b30b05 0xc743494ab38926 0xe34559856d14ae 0x22a218ec7290e86))) (q (q (w 0xe3418e873f1566 0x1714535431d8e86 0x299e18e8a6694d7 0x1ca44638a6b0e35) (w 0x161418e875714ce 0x1ca2533c3e514ce 0x299e533869314ae 0x12ec53388a90e7d)) (q (w 0xc7618e87570e06 0x1a42cf81f112e1 0xb341558275022e 0x1b542a582450592) (w 0x1d0c0b1851d0e9e 0xbc423342758e52 0x170c06185310a6a 0x1d7c16482a50b7e))))))) (q (q (q (q (q (q (w 0x2a4c2a985870b12 0x15d40b182d705aa 0x1d0c381818b0782 0x25c2533c31d0e52) (w 0x299a4b8c74f0daa 0x93449f427584ea 0x1fc4a58275059e 0x129422d4275874a)) (q (w 0xb440c68747127f 0x5ec18e875b05ae 0x12c4543494b8e06 0x8dc06185450a82) (w 0x27ec269837d0cee 0x1d1c252845710c6 0x1d0c16b82d105a6 0xf042ba831d0eb6))) (q (q (w 0x6bc23d874a94cf 0x19dc11b81c70336 0x2a8c55389fb00be 0xb441698a67153e) (w 0x1d0c18e875b05ae 0x2994381894b04ea 0x66c04a42758e52 0x5ec0f681c512e2)) (q (w 0x96415282ab043e 0x163454982c9059a 0x58c28e8a9f0b12 0x295c39f8a690b0e) (w 0x9d438d823f0e86 0x66c0e2494b8e52 0x16fc2e180950a6a 0x87c0bd817d12e2)))) (q (q (q (w 0x9643af82a50556 0x163454982c9059a 0x1ca411f851d0b12 0x58c4a587470b0e) (w 0x1d0c52b873f14d2 0x1c0c39482750e36 0xc743ad8743064a 0x9d60ae82c8812b)) (q (w 0x1cfa192c2a51029 0xc943a1494b8f7e 0x11fa192c0950e52 0x141c3a5881504ee) (w 0xb5c16985c309e2 0x103c04a87290e86 0xbc454482ce902b 0x1fc1d683e10e52))) (q (q (w 0xeb604a8693121e 0x25434980f5023d 0x299401a82f294cb 0xe944878353075a) (w 0x10fc39f815307c2 0x1d0c16a82d3078e 0x15d404a8693019e 0x2540b38692875b)) (q (w 0x1c403b82ce94cb 0x29ae18883d494cf 0x299a519c18d1465 0x6342b981cd0e8a) (w 0xc74252875a950f 0x7240d382ce9513 0x7dc53387f50496 0x2a1c3a2890d04d6))))) (q (q (q (q (w 0x2a243a3818d10c2 0x1d4436c80cf0aea 0x1c0c24980950d26 0x1c0c11b8a86834f) (w 0x2a7c18d838f0cee 0xb4c0678a6d0eae 0x1d0c04a869305a2 0xb223a2c31d0eb6)) (q (w 0x175c43182ab0872 0x6042fb85a10b1a 0x95c001874f0daa 0xb5c22b84df08b6) (w 0xeb43a2874705a2 0x9aa0c0c7430e52 0x5ec0c08995047a 0xb4416a845b08ae))) (q (q (w 0x25434980cf05ae 0x69c3a287470aea 0x69e05887408303 0xeb639481810e36) (w 0x47c06a89a11295 0x17c1c7867714ca 0xb441698aa70636 0x29743af80950d26)) (q (w 0x60438d8743047e 0x52a1d6c3ad0e52 0x3542078a65064a 0xe3c4d083c70cee) (w 0xeb41f088630e7e 0x1a4c03f82d505a6 0x1d0c0c0871b012a 0x170c1e389dc80ff)))) (q (q (q (w 0x207c13e82a5102a 0x1d7c283848b0336 0x1d1c2c38589089a 0x129453487570e96) (w 0xb541698a6d093e 0x1ca40c0871b047e 0x124c18e875b0e86 0x125c22b407f80fe)) (q (w 0x184a04ac2d705a2 0x1ff20c0c0cf07c2 0x72c1438289049e 0x1d2c38181ad0392) (w 0xc7603f8751093e 0x299c192c251050d 0x127c3a58703035a 0x3dc4da43ad80fe))) (q (q (w 0x3ec1e5873e8873 0x184e16a82d301aa 0xb3236ac2a5058d 0xeb418e472982ca) (w 0x1ac2f18604863b 0x1c00180970342 0x140a001c07f04e2 0x11ec23b8097841a)) (q (w 0x3942f98a6d0c7a 0xb5419382d30796 0x9c416b8009000e 0x1ea424f810b00fe) (w 0xb4c1f087430e7e 0x6b4538400985aa 0x141c41640e58336 0x1fc20784170ebe)))))) (q (q (q (q (q (w 0x16021d6c74b078e 0x12122f1c56d07ca 0x15d41354745895e 0x20560d682868e9f) (w 0x48a3a7c0cf0e9d 0x121201dc0350076 0x29cc3ad482d951a 0x2aa4092482d905a)) (q (w 0x1214249895c9297 0x20b64168a590eb6 0xa224aec4bb0909 0x66c10680030daa) (w 0x2a9c23b847b10c6 0xb4c24984b10e96 0xe085807f05ae 0x39603f82d301c9))) (q (q (w 0x714152821f058d 0x116c0bd80e50512 0x129403f82d705a2 0x1c0c4ae875b0006) (w 0x1212001c82d0eae 0x2a7c3a340e5896a 0x26d641687570006 0xa144eec23d04b5)) (q (w 0x33c152871b14b3 0x17c09182c90162 0xeb2532c07f154e 0xf843a1873f0012) (w 0x3943ad82d505a6 0x20b43ab80030e8e 0x252c0a98a648013 0x3943ad831d0012)))) (q (q (q (w 0x20b43ab80030e8e 0xe03f8613136a 0x26124857304d5 0x39616b82d312a1) (w 0x11ea18ec00307cd 0x127c23b43ad893e 0xc762bb831c8c27 0x22f2416c249050d)) (q (w 0x26640f48a6f0b2e 0x1194231818905d6 0x15c403f87510db2 0x7a441c8a6e8b2f) (w 0x142c2cb84e709ca 0x244c2458307061a 0x1d4436c844d0ae2 0x1fc0d684b1074a))) (q (q (w 0x116c11b89fe8b2f 0x2a9c02f80690cee 0x6b42cb8747094a 0x1fc16b82d10962) (w 0xb4600186930e06 0x25426985c70a81 0x150a04ac7570aee 0x2543a38a9f0b8e)) (q (w 0x181c33185030b4a 0x13c4106837d0342 0x11dc23d8863046e 0x127c55380690cee) (w 0x1d5c38182d10e96 0xc9c169874314da 0x1fc13882d7000e 0xc7400186930aee))))) (q (q (q (q (w 0xb460c68008812b 0x9f218ec3b308d1 0xc344fb45438f7a 0x1721edc3db07ae) (w 0xcaa02ec30d0116 0x123a2cbc34b07d6 0xacc3f746778a0e 0x8340d047478562)) (q (w 0x1c7241cc47708f6 0x127417c4863889a 0x6400e866885f3 0x177a489c6a10026) (w 0x1e3a4a5c3a90192 0x7a24a8c49f094e 0x17742cb49b58522 0x168412d859f0052))) (q (q (w 0x3cc14449f784b2 0x1b6e36d825a93ff 0x202a194c3ab0651 0x32c44143ab8b12) (w 0x299e275846a94cb 0x1832431c4ad10c5 0x7cc2d14a6f94ea 0x8741bc851694e3)) (q (w 0x29c6538825886f3 0x38c13e804d0795 0x29d640886fa94e7 0x2a1e0b7816d04f9) (w 0x246a544c2f50799 0x40c3204a8d8196 0x22540aa86a89527 0x2a7e25986c8912b)))) (q (q (q (w 0xa0a551c2fb08f5 0x2222554c2491162 0x6b432087e3089e 0x62c5548057034a) (w 0x58c0b486c905a2 0x20842b782690dc2 0x7ea444c249112a 0x22242b787ab0192)) (q (w 0x34432048958492 0x7ec14381ab112a 0x22243d5856f0492 0x5b455148898d92) (w 0x24bc344489582e2 0x5b44784aa39112 0xf944844aa982e2 0x116c1cd82e11213))) (q (q (w 0x5c40b5816f0aa6 0x2aa437984b50dca 0x162444486890926 0x121455186fb0dd2) (w 0x1a22551c8890d12 0x2562444c889090a 0x2222554c6e509aa 0x1ba2444caa3153e)) (q (w 0x12b425b86f311e2 0x124c0b8816d0d92 0x15d4068875491e3 0x85c3f182688eab) (w 0x15d412481010192 0x1fc608487f08fc7 0x15a43aa87e30c82 0x1ba422788950dba))))))))) (q (q (q (q (q (q (q (q (w 0x135436486f30962 0x154c37289590736 0x5bc2c4857511e2 0x124c124817102d2) (w 0x6f440182828fc7 0x1bb40b4826b1106 0x40c14348f18492 0x23c406486410356)) (q (w 0x15d43f186fb0492 0x23c436449598d92 0x1bec2ba895901a2 0x41c14347e38fc6) (w 0x7340fb89b491e3 0x5a40c5807704ca 0x9243a749598dda 0x20d42ac80ae936b))) (q (q (w 0x26d40c281e9052e 0x1bb40b489590c82 0x6ac3d582170fc6 0x85e12480f3050e) (w 0x85c06280cb0c81 0x92407982870356 0xa5e1528aa0842f 0x1eac10b86890d52)) (q (w 0x62c01881c8842f 0x2a43f182811526 0x1bb60aa81128063 0x19023f1c4d5126d) (w 0xa0c02b86418eaa 0x92410b80a90062 0xef4170893e8063 0x203c2a983fb0736)))) (q (q (q (w 0x5c40b5816f0b12 0xc416886e50aea 0x1902018c8890dee 0x1bec3e980fd0206) (w 0x23ba018c2490062 0xc436442178362 0x19063ec83c88063 0x1f660b7816d1021)) (q (w 0x172408c56704d5 0x37c543405d80de 0x23be1a4831a9113 0x22a249fc4d508b1) (w 0x15fa4accaa90972 0x2a4e25d8a878b8a 0x15bc36489590de6 0x256424988a892b3))) (q (q (w 0x5bc01886d114ea 0x2254374495982da 0x1b7424986c90966 0x105c46e489592b2) (w 0x105c2d44a758b12 0x1212551c589153f 0x22243444895912a 0x1b444ac86dd112a)) (q (w 0xe3c41248958062 0x29fc33786a912b3 0x1aa620386a89553 0x29fc33781651551) (w 0xc4368827d01aa 0x33c364816f02da 0xc436888890d12 0x27ac23f466f8dc2))))) (q (q (q (q (w 0x2142444c4f10abe 0x6340d4846509ce 0x1b24254855d0aaa 0x157406184a90916) (w 0x141c2e185c10aaa 0x19bc36e842f02d2 0x1bec52a82a50dc2 0xc436888950fb2)) (q (w 0x1bcc35488488187 0x30e34486e10186 0x172c24d89210b81 0x1bdc0b8816d0de6) (w 0x22242df4169912a 0x126e0b8816d0b82 0x1b942ac85631051 0xbd424b83dd0d92))) (q (q (w 0x14c429a847f08f2 0x1bdc0b8816d09e2 0xbd41d6447f912a 0x11fc2e1855f07ba) (w 0x10bc0b881690936 0x2954152866f0dba 0x5bc0b6827d01aa 0x225437b87d90df6)) (q (w 0x1ba20b4c0310da2 0x1bea061c1690186 0xc436887d90f7e 0xc633786dd0186) (w 0x2112061c3f30819 0x5b6245816986e6 0xc4366816b04b1 0x157c1de403182de)))) (q (q (q (w 0x2be09680ae82d7 0x9ba0b7c37d0885 0x12bc283857f0aae 0x58c16641718b8a) (w 0x11fe25d88a8875b 0x1a4a24dc40f1085 0xb5c22540038006 0x19be2b689da8897)) (q (w 0x29f2344ca570005 0x15d40c04693874a 0x1aa624b89228303 0x2622364c49711c9) (w 0x15d44a646cd892e 0x176082805c8da3 0x254a2cbc4c30b2d 0x128c3a646dd892a))) (q (q (w 0x1b9624b897a8dc3 0x2832007c575001d 0x7b44ce46e9802a 0x1bde19689ca8de7) (w 0xdba37dc2270599 0xea4007436f883a 0xdbe1c0836e801f 0x1d3601880b9129d)) (q (w 0x9723ecc01d139d 0x3641e5482982fe 0x25fa444c2fb073e 0x2256018822b12e2) (w 0x824103881d08f1 0xf422f82f2903b 0xbec23b48e586a6 0x267a491c4491243)))))) (q (q (q (q (q (w 0x1140d0494d8f0a 0x3e4077864e929f 0x183c324842092a7 0x25ee3af879d12e3) (w 0x115a4bfc3fb0889 0x27ca26bc2e309ae 0x91c13e499d81a2 0x32c4e6499f81c2)) (q (w 0x273620b89009397 0x101c1c7815b0889 0x129c252878682b7 0x16c62d88568939f) (w 0x1a524edc5130b85 0x204c47b49eb81da 0x3ac34a481389aa 0x133447149f381e2))) (q (q (w 0xfc421e48e38922 0x83429643f187da 0x57c50f4a0d840a 0x9e402480e694ab) (w 0x1eec2d540e784f6 0x106c20e87ee8f77 0x129418d4a578062 0x155c2b183bc94fb)) (q (w 0x225e01888969553 0x1732475c03111d5 0xc400545cd8062 0x174601885d08017) (w 0x174a2eec0310bb9 0xc42ec45d38062 0x184601886108bb3 0x18321b6c03106d9)))) (q (q (q (w 0xc42eb460d8062 0x182601886088baf 0x1d4a0eac03103a9 0xc407447538062) (w 0x270601889c081d3 0x17aa3f7c0310fdd 0xc44cb45eb8062 0x24f6018893c932f)) (q (w 0x292a50dc0311435 0xc43a34a4b8062 0x1b6e01886da8e8f 0x29ba4fbc03113ed) (w 0xdfc3f740318062 0x1a941f0876e94df 0xf7c1f286969567 0x68a559cab3156b))) (q (q (w 0x184255bc5d90c0a 0x18140d04ab98bb2 0x2aee05289770bb2 0x1fba55ec5f70305) (w 0x1ecc1434abf844a 0x6b4256848a9583 0x1e40e14ac3889a 0x183430181a0958b)) (q (w 0x2b1e1c6852c8343 0x1a52564c4b91189 0x1de400e80130032 0x2b362ee832a9597) (w 0x1fba567c15d13a1 0x168c2c6858b09ba 0xcc0e24ad18b42 0x5d44364ad38396))))) (q (q (q (q (w 0x219256ac48f10db 0x1914205486581f6 0xa423646458c16 0xf1a236c25904b6) (w 0x17442f84ad785ee 0x2b660be82588be3 0x6bc56dc30d0919 0x1054208863295bb)) (q (w 0x2b86104850095bf 0xa2414281a51075 0x2b8e40185c29077 0x2b962ba80d10779) (w 0x2b9e11f80df04f5 0x2112574c1ad0921 0x12a4245405380a6 0x122c02d848895d7))) (q (q (w 0x2bbe26784cd15db 0xa1a54bc30d152d 0xe945354af181f6 0x271c23e4a6b9522) (w 0x2bce26d87ee938f 0x6de14181b70509 0x288257ac2fb0635 0x15d412484cf09a2)) (q (w 0x2bde17a848e9443 0x165a57cc0df0a85 0xbd44454afb8bba 0x2bf6248888b8516) (w 0x2bfe13e85510b9d 0x2112580c0e10791 0x3140994b0381ee 0x3bc06381228267)))) (q (q (q (w 0x2c1e07d8124960b 0x1334268840f1149 0x105c06f881a9613 0x2c3657788449617) (w 0x219a587c15d0d81 0x9e2433c4cf099a 0x25242e74b11910a 0x20141eb4b1381be)) (q (w 0x2c5610f8a76900b 0x2ba626784cd15d1 0x1e7a58bc57108c9 0xb32461c2ad1186) (w 0x2c663bc821f161e 0x133426882a51185 0x2c6e16089fe9187 0x27fa58ec1630595))) (q (q (w 0x1ebc3d34b1f854a 0x27de20e89f69643 0xa0a591c0f3050d 0x3541454b258ab6) (w 0xbec5154b27854a 0xc0c07188fe9457 0x12e426a87849653 0x2cb611e82589657)) (q (w 0x14ea04ec2a50139 0x16c188453b8b8e 0x2cc60bd8258965f 0x167a599c4f70fdd) (w 0x22c42e14b358b12 0xbec1e6840f166f 0x1344454876b01be 0x133c266826f0f1a))))))) (q (q (q (q (q (q (w 0x1214350877902c6 0x1cdc58484429673 0x1de40b1838d1672 0x1a8442785c50f2e) (w 0x17643024b39890a 0x105c0b74b3b9072 0x17243b581630a7e 0x132c26688a90ef2)) (q (w 0x1214350884f1632 0x1b720b7cb390f3e 0x15344904b3985f6 0x101c3604b3d8f4e) (w 0x168a59fc8490d83 0x10341da4b418d82 0x2cac5a087789687 0x5bc38884bb0f2e))) (q (q (w 0x1b7617a86dc82df 0x111202ac0550621 0x35c08946c18d82 0x28b620b8a2c9657) (w 0x16ce22d85b308ad 0x16a25a0c24104b1 0x2cda5a2c41909fa 0x1b0259bc4cd09a2)) (q (w 0x14fc1be86a102c6 0x1e5c58c84cb099a 0x185c4b3822a968f 0xff459b860f081e) (w 0x1bcc5058a1115a2 0x130425b87850892 0x81c24f87970ea2 0x5bc3cd82cd0592)))) (q (q (q (w 0x2d1c38886a102c6 0xb224b3c16f0b8e 0x2bbc39b88451186 0x133425888670912) (w 0x1c440b184cf066e 0x1a843cb89670f1a 0xe7420d83c690cf 0x175c328496785f6)) (q (w 0x2bbe12180e88ca3 0x1de21c9c63b0725 0x58c3bc463b90ce 0x219c360877890cf) (w 0x133431d854106fa 0x1a843cb8b190996 0xb8c4c384448a83 0x174430b463b870a))) (q (q (w 0x8ac03380630d83 0x261e15489ac90cf 0x16724d6c20d06d9 0xe2259bc58b07d6) (w 0x2d1e21f844307fa 0x2d2606c80dd0bb9 0x2ba25a5c58d0b3d 0x21125a6c78d05ea)) (q (w 0x6b4574828900b2 0x24043c64ae9866e 0x2d4611382c6969f 0x2d4e29681f10a51) (w 0x1e7c26684d11095 0x2d560b182c89097 0x28025abc2fd0ba5 0xbf41904a0181ba))))) (q (q (q (q (w 0x105c584879e96b3 0x2d6e11187ee9613 0x37c023804515fd 0x2d7e304860096bb) (w 0x13642ce83430a51 0xd841b2831a96c3 0x2d963f782e116c7 0x1de25afcb5f0345)) (q (w 0x15062a086a1167e 0x1a8615782a90c21 0x1eaa3dbc8f30f6d 0x242479c54101e6) (w 0x78c53f811d00e2 0x52c0998541066e 0xb142a0833b1062 0x1502048c1e303ce))) (q (q (w 0x3cc2a04133819e 0x20c60cd827e858b 0x1eb402480e113ed 0xab42c4883f04f6) (w 0x20fe11f87510982 0x1e3447982a51641 0x1c441628249102a 0xb163bc879f082e)) (q (w 0x1ec41658abf0cfd 0x1ea40a9816706ce 0x16bc2c78091041a 0xab406a8b110f5e) (w 0x261416287371036 0x10cc2a087510982 0x105c1e0833b066e 0x24638887790f3e)))) (q (q (q (w 0x2374162c54708f1 0x28ac3c6433b89e6 0xf044ff8ae90336 0x1e9c5a644338a82) (w 0x10cc15287af0f52 0x20fc39b8779082e 0x244392879f0e22 0x10ce58684888123)) (q (w 0x2c6a3cfc3fd0fdd 0x1e34515881b8336 0x133c38885cb0ce2 0x212c584816f0a82) (w 0x20fe3bc80910b4a 0x66c13b8a8911c5 0x133c0f386f103ba 0x79e587877883bb))) (q (q (w 0x16f2378c4110fdd 0x133426882c9054a 0x5bc2e581e70122 0x70c25881b889a3) (w 0x3c4311818b039a 0x78c03c8a7f01d6 0x1de20f1c5411632 0x100c1c5484b93ca)) (q (w 0x89415387ee8717 0x237616682c9040e 0x20fc39b87510982 0x212c20a84110716) (w 0x4cc0f381e30cfe 0x20fc3bc84d10e22 0x38c2e941338e4a 0x19fe4cf854303c7)))))) (q (q (q (q (q (w 0x2d3a425c2a70c19 0x1cdc048827703ba 0x7cc5204091907e 0x24433f860d044e) (w 0x1d4426082a70556 0x1de412d82590052 0x4cc41f8737047e 0x17342f380c08123)) (q (w 0x57407180e103bb 0x1d4404882c904f6 0x96401485410216 0x1cdc11f877904b6) (w 0x10ca048c133107e 0x133c19b84cd0962 0x7b40b2822a866f 0x174416382c90c2e))) (q (q (w 0x67c48080e104ee 0xcdc3c68a171456 0x96401480910f2e 0x8fc1e0875104b6) (w 0x1c44099883f0e6e 0x67c59440918ef2 0x19fe2e585c08867 0x100c2fd8ad10305)) (q (w 0x1d4426087ef0c1a 0x10dc16644c18ef2 0xaac26081ed14e2 0x13063bc823f054e) (w 0x38c07086c10455 0x9ec10281ed02ca 0x130416382c9103e 0x96401484d10a3a)))) (q (q (q (w 0x1cdc11f875104b6 0x104420a8133107e 0x11e2048c7790122 0xb22099c20b041e) (w 0x28843b541e783ce 0x33409144c18122 0x1dc1f0812289a3 0x6ac12d86230162)) (q (w 0xa14144823d04a2 0x1dac2a080fb0e22 0xa9426087250122 0x2c2f944c183ce) (w 0x230c0f340e781ce 0x130439b80910ed6 0x129c19b87968123 0x24424f878d0e22))) (q (q (w 0x2c120f3c16f0f36 0x118c23289990376 0x122c25287850ae2 0x1c440f38add07c2) (w 0x244249849f0f1a 0x133c0b7879b0a82 0xf2a048c4cd0996 0x5be5a485dd0606)) (q (w 0x16aa0f3c5290f29 0x5543564337855a 0x11d623a827e8983 0x132e19582fd0bb9) (w 0x1112266c1930c8d 0x5f412f44cf82c6 0x17ce497872e8a83 0xcee19d891f0fed))))) (q (q (q (q (w 0x154a311c1b30919 0x24aa360c4c9098e 0x168a388c4a90a0e 0x10c19047258692) (w 0x5dc0ba82828e6f 0x1dae07083ca8ea3 0x1de6226850715d5 0x118a2f9c5f30d31)) (q (w 0x3844a047858952 0x1e5e09b82c88f1b 0x7a23c2c44d0f09 0x24441741e98122) (w 0x1b5e04886d68f37 0x209a417c0911069 0x2443fe48278122 0x200e04888028ffb))) (q (q (w 0x1d2241ac0911261 0x24400947498122 0x6604880188027 0x274a00ec0910039) (w 0x2443ec483f8122 0x20ee048883a8fb3 0x2b52461c09115c5 0x24443648e38122)) (q (w 0xc05285f08123 0x1bd43bc86ea8be3 0x21b60ba86e70dfa 0x1dfa479c58d12d1) (w 0xa222f9c7210be6 0xaac308491f8206 0x24c62838488925f 0x4c00e80190ccd)))) (q (q (q (w 0x25a625886769283 0x289a4e9c23f14e5 0x27de0c684b70ae6 0x12dc0c484e708c9) (w 0x1f4c2b085be9443 0x191a513c0f30582 0x7a2515c013003a 0x25dc41c4a898586)) (q (w 0x2b462a58258957f 0x96423681ed058d 0x2b8e56885a095ab 0xbf607182fd0795) (w 0x2ba60bb817304d5 0x276a575c44908b5 0x38c48249db8586 0x2c2627885c0960b))) (q (q (w 0x45a586c1670cd9 0x3dc3ed406180c2 0x8bc11a81e88fb7 0x145c19a8a04961f) (w 0x634434437986f2 0xadc0f44b118ae6 0x112441c42b7857a 0x7a58cc601057b)) (q (w 0x2ca6009801d0032 0x2b2a4bac43112e9 0x28aa59fc4290862 0x92440a4a2b8032) (w 0xaac11182ca969b 0x2d9e10581a2969f 0x247a5b4c99f0f1a 0x40c34a491f8356)))))))) (q (q (q (q (q (q (q (w 0xbec3ba4b6b81fa 0x2dbe0f682cc96db 0xb1a1a1c3430635 0xb1a570c5ab15c2) (w 0x20543754b7192de 0x3541434b7382ee 0x40c07e875c96eb 0x5b60b6848c96ef)) (q (w 0x23a42454b798966 0x8d402981ca96f7 0x86c474837303d2 0xa2425987b30e3a) (w 0x2df6143824f0aca 0x1a0a5bfc4b30afd 0x3c43ae4b8180d2 0x142c2454b8381d6))) (q (q (w 0x2e161fd85a28a17 0x1c12439c16510e5 0xd1418d4b878852 0x2e2e07586649713) (w 0xf325c6c0710c9d 0x11e25c7c41505fe 0x13645794479833a 0x2e460af87b895e7)) (q (w 0x2e1a4eac9d51069 0xabc5b84b878862 0x21de43b859e96e3 0x123a5c9c0eb0cb9) (w 0x6b45be4b9589e2 0x2e662888844972f 0x20ea5cdc1ad16f1 0x3c45c5483b856e)))) (q (q (q (w 0x3c4075864e9717 0xa242da87b2973b 0xb6a5cfc1ad102a 0x12cc5cf4ba191ce) (w 0x72410881b89747 0x19442714211839a 0x2e6e0818b9a8ca3 0x2e9625c856b0afd)) (q (w 0xa1a5d3c58711ed 0x5c439e4ba981da 0x180c56f4bab8e66 0x5cc0ba81c4975b) (w 0x2ec60cf8ab8975f 0x9ea5cac2f51729 0x2ece156823f01aa 0x24ba5dac16513c9))) (q (q (w 0x142c0f4492f854e 0xadc1458565049e 0x2ee6012825e976f 0x6d25ddc0df14c5) (w 0x2a4143416982d2 0x2ef610c8288836b 0x2efe3bd84a10ee5 0x12325e0c5130915)) (q (w 0x2445e04b7b96f6 0x14244aa4bc183d2 0x55435c4bc38a0e 0x2e560cd8b94978b) (w 0x96a15dc2bb1511 0x9043f74a898486 0x226e20b889a978f 0x2192599c4f51665))))) (q (q (q (q (w 0x924546486587c2 0x2e2e0798b8a951b 0x20ba535c3df14d5 0x130c5794ae995d2) (w 0x2cce2628b3295e7 0x2da20cec19d1039 0x260c44b481d800a 0x248e24c8922912f)) (q (w 0x29e24c1c8e71479 0x1584145415f82be 0x5740b1868696d3 0x12ac288826e9793) (w 0x88c1b6426f889a 0x15941424bcb844e 0x2f3e1568700979b 0x2f463c484970f25))) (q (q (w 0x13c414582a50b5d 0x354246848f0aca 0x105c3d483c905ea 0x2f4e24f87748f53) (w 0x1cca5eac1030c9d 0x12943b94bd7893e 0x1b9c24b86ea97b3 0x5e44db86fc97b7)) (q (w 0x129434d4bdd82ea 0x2f8625286e697bf 0x11b25f1c4a70e71 0x90c12e41cf839e) (w 0x2f9e06c811297cb 0x150412f817f0db5 0x2fa606e83c88a83 0xa1a5f5c039076d)))) (q (q (q (w 0x7a25f6c17702ea 0x23c0a74bef8362 0x2e8c5b98b7c97e3 0x18825b9c1ad08de) (w 0x84c0f441d583aa 0x188603388948427 0xb2244ac067114d 0x2c9e0aa86ed164e)) (q (w 0x2c9a5bec2270d41 0x1ecc44549dd93ba 0x16a415284f1091e 0x105c3d485490f5e) (w 0xb7c16d871c8f53 0xb245be82cc9117 0x2fce1108b1c96fb 0xa0a5fac24104b5))) (q (q (w 0x13c415284910aca 0xf3432087af05ea 0x23e41e34bf78792 0x1ebe2d787af09e2) (w 0x1eec2788af71625 0x20c606f883101be 0x21542a18b950c81 0x19065b7825e8a87)) (q (w 0x150e20b80df0a85 0x9f447cc04d0799 0x129c2944af781c6 0x6400e82d896df) (w 0xcf617882eb067a 0x12c45cac1ad0f51 0xc8417184ca97f3 0x43c4d044cb8646)))))) (q (q (q (q (q (w 0x18941744bfb954e 0x2ffe1a0831e97fb 0x2dce2598b730afd 0x1c5a600c0bb0d8d) (w 0xe741e44c0396fe 0x77600181dc980b 0xf22580c39f1601 0x17c60ee85f1073e)) (q (w 0x19ca603c2750d0d 0x33434a46738452 0xdb44d94c09818e 0x20a605f88289367) (w 0x2982605c0c70cb9 0xcaa530c0df0176 0xe9c2b44c0d873a 0x30462a887a6981f))) (q (q (w 0xa0a044c0890135 0xe743d34c139472 0xbe41ce8acc982b 0x2c2217cc9051112) (w 0x34a584c8d9054a 0x37c08b4c178152 0x306e20783cc9833 0x184260ec2370395)) (q (w 0x55c34e4c1f8562 0x10142224c218d7a 0x23c0174c23870a 0x30962248a10805f) (w 0x2da2613c15d0d59 0x2e2c1454c298336 0x30b658081dc9857 0x1b3a617c1b30505)))) (q (q (q (w 0x33c1de49e793ce 0xb24113892e9863 0x1b408e4c33859a 0x13d417f87c480db) (w 0x16a41078500986b 0x153455f83cc986f 0x10fa61cc7a705f6 0x1d021ffc41107fe)) (q (w 0x3346054c3b826e 0x30f63188c329817 0x1ac433680f314fd 0x5d45628678987f) (w 0x6c008801702e6 0x38607081e2958b 0x78e26289230f15 0x9f415582a716bd))) (q (q (w 0x13140f34c41877e 0x83421141e78986 0x248c49a8c438c1e 0x9c17441e383c6) (w 0x253a622c3210636 0x13dc190863b175a 0xbec49189350892 0x189c56f44f7871a)) (q (w 0xc6c1a3863b988a 0x1143ea4bad888a 0xe7c3b547d585fa 0xbec21981dd0ed7) (w 0x17843b585d0988f 0xc6c190802700d6 0x1ae00182fb0866 0x17722f0c55d0921))))) (q (q (q (q (w 0x2eb23b5c0bd016a 0x13de1c682fb09ee 0x96a5d6c08b0c9d 0x3f45ea4bc7978e) (w 0x312615b891e97ab 0x118a625c4a70f45 0xd461cc8351069a 0x1aea1ccc49f0d79)) (q (w 0x2ec4ee4c4d894a 0x313e24f879293bb 0x1a72628c15d1651 0x2ec12f4c53893e) (w 0x46262ac6a70e4e 0x2d243154bb99772 0x1fb63f686a698af 0x241262cc0f11811))) (q (q (w 0x148c03549499292 0x316e20789008a47 0x18342ec80e11431 0x19a262ec2a7125e) (w 0x31c5c64c5f81a2 0x271603389c4971b 0xf32630c02b063d 0x30ca631c0dd0606)) (q (w 0x5543768c658e9a 0xbec4448b3a98cf 0x3126624864e9677 0x11f2072c0e50ead) (w 0x1ae2634c8d904ee 0x169c46c4c6b98ce 0x31b606f8b131202 0xc7a0e7c241039d)))) (q (q (q (w 0x19242e882e500ce 0x13141b5842112e2 0x1fc46c83cd073a 0x9c406f84330b9e) (w 0x221a210c88905f6 0x180430285d10e9a 0x1224456848a98df 0x20c61568830915b)) (q (w 0x221e3a688870bb1 0x11aa638c0a503b9 0x2c82639c19305e2 0x175c30a4b21855a) (w 0x19b263bc22b18eb 0x1c5a63cc15d02ca 0x1cc5c94bcf979e 0x288c60581270242))) (q (q (w 0x59c0904b9382ce 0x2adc0bf82589817 0x207c3c6827b01c6 0x105c5904c7b847e) (w 0x121c1b985169643 0x157c5b483dd0432 0x79a2afc5bf0b82 0x15fa0f3c795071a)) (q (w 0x6b42598ba30ff2 0x2da659782888ff3 0x16ba5d1c0d11235 0xa2440282a5081e) (w 0x24ae284892a900b 0x184a2c0c56f0b01 0x174a263c4c7098a 0x3ec1454613817a))))))) (q (q (q (q (q (q (w 0xd261a484e298fb 0x1f3e50e83610f9d 0x31fe1ec842d0621 0x20324f8c4bb13e1) (w 0x239c4224c81880e 0x1234143850907a2 0x27b419048e78916 0x8fc57749ed822e)) (q (w 0x46412d804300ce 0x5e42b44aef8226 0x16c1454c8382ee 0x12440ba8bee990b) (w 0x127457a4bef889a 0x1444183848895eb 0x45c0118112990f 0x67c18188a09913))) (q (q (w 0xc0e4b5860c833f 0x322e388805b0ef1 0x32362ad856706a5 0xa822f8cc2d0be1) (w 0x323e4a58c2d825a 0xff41954c9181d6 0x114023847a9927 0xb2a366c6cd022e)) (q (w 0x11455c4c9592e6 0x9fc6448117048a 0x250e4a18c9504f6 0x13c428385ab0c9d) (w 0x3266203801e992f 0x12c450485c70a89 0x327625584689937 0x2b0264fc4071079)))) (q (q (q (w 0x75c0d886d70436 0x328611a82b68daf 0x2ec3764ca395a6 0x329e3fc8b96994b) (w 0x32a60ba81790919 0x8ea655c4bb175d 0x7640e2821100f2 0x77c0ba8173002e)) (q (w 0x8ee25183908423 0x135411d8a451589 0x2b24373423b8946 0x4432383e30476) (w 0x191a11dc01b002e 0x8ec32e839193e2 0xf8c00d80170022 0x4400d83908477))) (q (q (w 0x29043714391802e 0x2b124f8c4d5093a 0x1b9a520c21f0452 0x11bc4f882110972) (w 0xe4437a86cb1482 0x122a1c8c3e31252 0x1b2c1c886eb0966 0x5e40ba823b09e2)) (q (w 0x6c1568c968477 0x1bac2c480170022 0x1bac246848b11d2 0x1bf40ef817902ea) (w 0x1b2c58a8caa8723 0x20241c88a8b0cba 0x5c008801b01ea 0x19921c8c23b0dfa))))) (q (q (q (q (w 0x5c008801b11ea 0x197425d86469013 0x5c008801b1516 0x24a6259864691eb) (w 0x4400d88f50dd6 0x8ec37e8391002e 0x2c84371423b9012 0x19945c58bec8723)) (q (w 0x202600b80110036 0x8ec36f86fd0722 0xe442e285e28723 0x122c28488448723) (w 0xe4437584af091a 0x1be411d817902ea 0x2a2c4044391802e 0x1b8a404c3910dea))) (q (q (w 0x12e432686f51486 0x1b2c52082110926 0x11bc1c886f504e2 0x4400b801b0d16) (w 0x24b433242118df2 0x5dc404864f0422 0x1a2c00d8011002e 0x5d400b8b788423)) (q (w 0x844375864702f2 0x6c34586f90476 0x193a108c0170022 0x1994156823b8f7e) (w 0x6c1c8c2a518fa 0x5d400b801102ee 0x129c3ee886c9013 0x1b2a47ac4f1094a)))) (q (q (q (w 0xc8410f89f1942a 0x5d40b9838d158e 0x1f745ee86f50dc6 0xbd4278880911ea) (w 0x5e40ba848d0916 0x5c0b648098dd6 0x20240b6c17902ea 0x12b432348098dd6)) (q (w 0x5c008801b11eb 0x1eb420b86e2942b 0x2bcc505886c9483 0x199413c82050fde) (w 0xa9416381f1114a 0x161c2a3858b0b86 0x25ac2d085a30a96 0x6c32786ef0db2))) (q (q (w 0xf1a436c011002e 0xd0a521c39d07d6 0x1bcc5ad4343868e 0x12b4258864d0dea) (w 0x5c008801b0d96 0x291637786d90926 0x149e26a85271889 0x149c32e84b10c8d)) (q (w 0x189c1638a451696 0x290c36c83430c66 0x5e4375849105ea 0x6c00b849302ea) (w 0x1992545c6ef0022 0x5dc00d82a71646 0x2b160ba80170022 0x3541e6843712e1)))))) (q (q (q (q (q (w 0x1b640f2801b140a 0xb341ae83350dde 0x2a2c1528ac5148a 0xdd44368a430686) (w 0x5d424882f506e2 0xd7424986eb02f2 0xab4615866490db 0x21b45208a05854a)) (q (w 0x6c404817502ee 0x1242436c0170022 0x5d436f886d108a 0x21b600b86eb02f2) (w 0xf5a520c34b0c89 0xf043d6840f0f82 0x8ec00883e1074a 0xe4400b801b0022))) (q (q (w 0x4400d817502ee 0x107a11dc86d002e 0x12b4373439187a6 0xf4e29486cb09aa) (w 0xf4a20fc2ad0f75 0x162c52243d38926 0x135447b852b1696 0xe1c1c08a150c9a)) (q (w 0x6c28386f507a6 0x13c424980170022 0x1bf450287dc87a7 0x202411d84f107a6) (w 0x4400d817502ee 0xeda11dc6eb002e 0x5dc3a743d3970a 0x5cc58b47bb82e6)))) (q (q (q (w 0x564115480982f2 0x186c32282c710db 0x18c420b85a70592 0x137c27f84fd1382) (w 0x202432689231672 0x167c521834b09a6 0x1bbc36c8589101e 0x4400d801705f6)) (q (w 0xdf44f883208c37 0x5d40b9821f0a7e 0x25f413b890093e3 0x198c30f8503056a) (w 0xb1c562836d0c12 0x135426f865d13e2 0x186c17d86ef09a6 0x24d410684f10892))) (q (q (w 0x6c00b849f1246 0x38455f42b58022 0xdac31886330c0a 0x15242c58905078e) (w 0xad44c0859f05ce 0x1b6422489231416 0xad624f82fb0dde 0x14744908c4308f5)) (q (w 0x151c2c58343143a 0x167c2d1831b09de 0x11a426982e105d6 0xad437385711012) (w 0x5e40b981d90c36 0x127c17d86ef0db2 0x31141c68970856b 0x182c33086250a06))))) (q (q (q (q (w 0xf1c106836b0c62 0x162c1a1892108f6 0x168c2a385490b12 0xbec37786d90b3e) (w 0x12dc3234605893e 0x1b8a28fc51f0cba 0x16841e3861b886a 0xc6c23b85470a9a)) (q (w 0x1814269846b05c2 0x1b9c2b8817902e6 0xc6c28f82fb093e 0x1814269846b05c2) (w 0x5e40b986e70ae2 0x8ec15a849f05f6 0x5c008801b0422 0x186c2d0451f8d16))) (q (q (w 0x16242c581e28c0b 0x27040f1461b88de 0x167c3028a4309be 0x1b643e7861b0b42) (w 0x282c17d846f0dde 0x248c49a820d0892 0x2d2c3084605893e 0x2dc22a817d0bb2)) (q (w 0xc6c0138c471066 0x1143dd86b50a82 0x12f428e86050642 0xad4237857708a2) (w 0x83436c86ef05f6 0x127c28f8923126a 0x4400d868b0476 0x174230dc211002e)))) (q (q (q (w 0x2aec30083cb073e 0x1ad42a0861b129e 0xc6c01380450f76 0x83428e86050642) (w 0x11244918935097a 0x127c15a851f08a2 0x6c37786d905f6 0x11bc2bb80170022)) (q (w 0xad6108868b0476 0xe9407d8c7f10c9 0x11541e944bd87c2 0xc0431743d385c2) (w 0xfb405386390016 0x112437786d9132a 0xc0650e8a128017 0x25ac2d0858b0fde))) (q (q (w 0xf4c0bf89810016 0x20cc3a0817d0162 0xf8437786d91416 0x8fc24b8a170892) (w 0x11bc32f84bd0cca 0x8ec00d80170022 0x16842c38c828017 0x1d0405883b907f6)) (q (w 0x2a021f6c3e1074a 0xfb4332451f82ba 0x5c00d8011097a 0x11bc00586e70ae2) (w 0x4400d865f0476 0x1eec367400b802e 0xa844f3400b8016 0x2a0ecc1e503b2)))))))))) (q (q (q (q (q (w 0x2e3458211056a 0x1fba0f2c4fd0721 0x27446c421186ca 0x276204ec4f313ea) (w 0xd74307864909ee 0xd2c25686670a2e 0x210c1f585290d96 0x5c008801b1092)) (q (w 0x13c437786d903be 0xe3400581630926 0x19fc37e423b8dea 0xa9420784f10b4e) (w 0x1b644eb86a0856b 0xa9c5b243918dde 0x15c4404823b08d6 0x172c26a85c10dce))) (q (q (w 0x134c1a583910dfa 0x2b1c29482270446 0x5cc28e82a5056a 0xe3437786d902f2) (w 0x58c42183eb081e 0x1d74253800b1092 0x8ee00b801b0022 0x9aa15acb550015)) (q (w 0x5cc00b817713de 0xc3c2d8857c8723 0xe942b6817902ee 0x5e41878ca911d2) (w 0x6c28e892903be 0x8ec37580170022 0x2de432341df856a 0x4400d86eb03be)))) (q (q (q (w 0x8ec0bc8175002e 0x2e3c61e4179856a 0x1bbc36c80df149e 0x5e4005816314a2) (w 0x5e43a8866482f3 0xa9400b80110036 0x202c3554179856a 0x15b41d28c830b0e)) (q (w 0x6c00881790cbe 0x5e615a823b002e 0x2a0efc2f70799 0xa945aa423b8216) (w 0x5e60bc86e2856b 0x1624156885b14ed 0xe462ba839087db 0x17641ce841b17d1))) (q (q (w 0x2f405d80b50816 0x3144565440b8c7e 0x5e419783330672 0xb6c24d83dc89ef) (w 0x212224dc17905ba 0xcbc1998acb1932 0xf7407a86690672 0x5e416e82db085e)) (q (w 0x16c6259888a8afb 0x2b2a302c8431595 0xf7420785af113a 0xb2c113894301aa) (w 0xce41678643055a 0xb74197833305b6 0x15f432784f702f2 0x41c24d8aca8afb))))) (q (q (q (q (w 0x5e419783330672 0x126e2be866509ee 0xccc19784f70c09 0xf7420781790672) (w 0xce424d89130f82 0xb74197833305b6 0x146224dc3c102f2 0x13de24684890432)) (q (w 0xed22bec4b9104d 0x55c59445af8aea 0x186e31e864a8c0b 0x100c1fe84150fdd) (w 0x14bc22284430412 0x5f4568461f8a52 0x27bc1de462590ae 0x18be2ba83fb080e))) (q (q (w 0x19a43178605108d 0xccc16c82dd1212 0x2b2c0bc8339065e 0x5e419c832f0666) (w 0x121444f86688c73 0x19940cd823f0c7b 0x26ec2d88b790966 0x1ad419c83330936)) (q (w 0xb7c0bc832f0c72 0x199451c87d08c73 0x18fe06a866701be 0x244c324c3e51685) (w 0x18e433389050c7e 0xccc24d89bb05ba 0x15b42be864d0672 0xb7c0bc82d9065e)))) (w 0x63f8a3a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(4,1031424932129833108),(5,1335320),(7,125358822563987),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(23,62871780490838325389951121),(24,32040223829836485148057604),(27,62870636617056572025143429),(29,972885831676248197),(41,117661570228361),(42,126457663250575),(46,1040449722765156487),(48,144128933447737351),(53,31435871731116694447521808),(54,5903647236803349586055),(63,1491011),(68,515044718053547153251739172996),(72,1040433780048076967),(74,14563614787),(75,13503584177088541343783),(78,453136229485945146385466318918),(79,69826572509278),(87,7748474781954932375699),(97,14967087308),(112,14647106643980540108804),(114,1080933736537448515),(115,1744450652739608897723787269685252),(116,25994340335139282386731012),(153,468430992672546863),(173,6509797393),(175,1677885457),(180,591805464999363113123472277638),(181,1130537661654139028),(182,127558852722851),(183,1012666085185398941849200246788),(184,140204444623079),(188,1335409),(192,120960708944025),(193,1315106069726666756),(202,810742502202318980),(203,73752887527039391577047172),(204,1026919682631049348),(206,468430989786751023),(207,463918594066161671),(208,32038674285319895036256262),(209,1324114368627269638),(211,9999671349),(218,824256599484965011),(219,8486358058452854882472),(220,1035927981531652230),(231,3689646084756466712582),(234,38085074311363111413989420),(236,16375898164),(238,1033125766064871882756),(239,51682885623830),(241,38217860739756093822885803305158148162),(242,21103746043025966528323443807335579714),(243,131948576833633),(244,102266259734690),(253,1098983324587016340),(264,2150170653798176453410861072367660),(265,860289795288826018),(267,8781695141208258961583),(284,1080961229026295973),(285,1335449),(298,837769598330101906),(306,103366241058964),(311,1148554809681158351),(314,6510067741),(331,12818030617),(333,1099002567986733211),(334,14966907031),(335,1548468),(337,53332622417937),(346,12818587673),(347,105015642783906),(349,140200551743650),(350,88859885128368867582066694),(354,554003234286264358),(359,80273342496835),(360,1031424932129874068),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(372,1459221259950268420),(377,125358017388676),(380,153825244208539187341524065171864236900356),(382,47834259185671),(384,468430992672677956),(385,1783483732729380908),(386,12027736550504854511622),(388,8191322758109539254407),(391,9187550532977523703905),(392,126457663250566),(398,73753035317191154934775957),(402,100616455241875),(404,1148538315999994054),(405,15053020595190753755202),(407,923326993851793540),(409,932334193106534532),(411,69827176546359),(412,986377388634980484),(413,55313890842610679671480414),(414,125908712800453),(417,57180846399558),(420,13429734148748914237484),(424,73753330478608783041503438),(425,1098997070428741780),(436,38387453479846891496267846),(438,1842030525603495980),(439,69826572378191),(444,4868370109736605151514842136494226),(445,1085494518219399313),(452,123314603042287727034376258),(453,53331481591825),(456,12148039708),(457,2271892347914856037619194541916176),(460,126451958226972),(465,1751949738842415122),(469,8523620381),(470,6509953049),(475,120960776175764),(479,34088551882774),(489,972858890151043109),(493,69823657410009289765077124),(502,8523751479),(504,53332421533776),(511,436899197472735261),(517,67294743390343628106073905321132367893),(527,69826370789398),(528,38085000704551694606196761),(529,14462814868921438027822),(537,468430991934283783),(540,7969817696441138839687),(549,213861857525859),(551,15436906723),(563,1062977070777794724),(566,30225580699301730022735878),(570,4095641094161963606038),(572,4058752127208773836847),(575,136905372655785),(578,16712007833),(589,968354193227153521),(606,1035946124077375622),(608,11274559513),(611,66527634972742),(613,144297005587169337887797071298041693143044),(614,8449424029661579591814),(615,53332488618009),(616,972861642218995845),(619,508963939276308557),(625,13429734148748914294828),(630,131957302001868),(631,131957301805228),(635,76775645027646455489872070),(640,13503521126143398363182),(641,13503584177088541343790),(642,13503584176538181550126),(645,8892375605650314879142),(647,77380661380303427791585442),(651,1080995317645164718),(652,1144046262788145326),(653,1144045712428294318),(655,69825498374173),(657,2292187139337231843430017150418960),(659,97927160843895160598741041),(669,76775940216087880451031248),(670,77380144857964063606808745),(672,32040260759357278010900486),(673,70126220505421030774726681),(687,633902377990552206066352316566),(702,616567892894584473233179312297),(704,140754200232117),(711,69825498669118),(715,15053034108739421585474),(716,139654822838458),(727,990910679371776181),(728,616563961782471650119565492356),(729,88255422209552704338296836),(742,1751936540138848260),(743,391858252256043033),(744,1769950938648330244),(745,1787965337157812228),(746,9187541525778134745284),(747,1751958533056086060),(748,1823994134176776196),(749,1121530463204860057),(750,1842008532686258180),(751,7748447747163028619411),(752,1130534363857469606),(753,17181909145),(754,9003029041897000100018),(756,130307430326404),(757,19949194611137382822494212),(758,3318037),(759,3350805),(760,28412966620526596182818820),(761,567506333231120408),(764,3219749),(765,3252517),(767,3350821),(769,3252519),(770,8043708269817298690073),(771,3350823),(772,1769972931565568044),(773,14352044320389790793794),(774,1783483730447679532),(775,14499618272979467206722),(776,1819512527466643500),(777,119988322805674200805818374),(781,3006815),(782,3350833),(783,153825576576400220684639167437901585023008),(784,18610368442077862137856801333925978118),(785,8560329705973257527431),(786,62129185398829),(787,3252549),(788,3318085),(790,3318087),(791,7748515315999771992157),(792,14942340130748496445506),(793,14610298737421724516418),(794,1824007332880343058),(795,1787978535861379090),(796,75264155427961330306416753),(797,17614380562366242903174474958121779266),(798,5050894439618231089879121060577318),(799,631424681903472047000241709138),(800,29140078297108),(801,80273342496875),(802,262472305979671133941301526556),(803,92368775725188),(804,75264635264018817566146713),(806,1026900988382969956),(807,1143994578694602878),(808,277331515939669825596911108140),(810,2990405),(814,1080944183911415920),(815,963850593599782998),(818,819735405523927094),(819,1035908187637710950),(820,684627416702812184),(823,136903963369620),(824,9408924972110828724393),(825,92368641335345),(827,9408924972660920205478),(828,657604719426961424),(831,9408956502256828268734),(836,5839020087),(841,136904097587350),(842,80273342496864),(848,1819524075560099884),(852,544992186539229222),(858,810728206269186100),(864,7181320242),(868,544996034964398118),(870,299612925378856203508879925255),(872,990910679371653253),(874,1564720),(875,1044962119425319062),(877,262463237560086321246666539012),(878,896286152419237989),(880,7584129041),(882,544994935452770340),(884,1035946675980648595),(886,15944596504596),(888,17614238573116594006839822205619388460),(889,57181383041069),(891,1810639),(893,7583670304),(898,1117012568181407864),(904,1148550411634647238),(908,104465887019161),(910,8560329705973257527465),(914,6174646341),(916,6509953041),(917,140204578349204),(923,468418346409451527),(928,3691421716),(930,136905372786841),(931,2576128490155799620174094440783916),(932,9408663734191759048854),(934,14942159953224739758086),(935,99517749035161),(937,14647138180723541983236),(938,99517749076101),(940,9002835366219214913669),(942,1116972980930379896),(944,1144039658134380649),(949,15089733919008555704326),(956,1148550411634647206),(962,9003096605238333579460),(966,47832917008403),(971,51131451678741),(973,8855482116403384385669),(975,2150175606465101769137225524953132),(979,56631157776466),(980,70126220757660545743331415),(981,104465887043734),(982,8523595838),(983,69823804758733514997424190),(984,53332622811168),(985,1071984270166614182),(986,391843406298685460),(987,38387564232378275183771710),(988,17593863946257),(990,51682885394454),(991,17114521753),(992,84122774044758),(993,30240126771225),(994,495453140528439366),(995,990910679371653273),(996,311992929939422362203222278210),(997,7674638256168252850309),(998,7969804170247281492020),(999,3837386685927398170694),(1000,140200014823574),(1001,140200014921878),(1002,391843405627465735),(1003,8523726942),(1004,981897982156251301),(1005,855784545856987271),(1006,8523726910),(1007,69827176415287),(1008,69825498636343),(1009,508963939276259364),(1010,84122639171612),(1011,30240126828564),(1012,12818186272),(1013,92369245610036),(1014,1143996227424518168),(1015,262470492037476332793191841836),(1016,968374537145360519),(1017,134153036538003),(1018,1044961022799282309),(1019,572019281996005438),(1020,9408961000904961892502),(1021,1098981675453816980),(1022,105015844151461),(1023,8855464059666629992472),(1024,8781695141206178586793),(1025,1148522920622260386),(1026,65289927183391671882604654),(1027,8560329678483520290951),(1028,129757943210147),(1029,8188076061),(1030,7584129116),(1031,1040476),(1032,1098994319703179412),(1033,62129387118628),(1034,1040432131183288470),(1035,13540387581146570522690),(1036,2271904730338006202848682145497134),(1037,140200014716967),(1038,1324114371378864147),(1039,34088551882790),(1040,1121496924677243028),(1041,1026920778719633462),(1042,53331682918429),(1043,73753330478608783041462468),(1044,454892702778236933),(1045,91812912316438),(1046,100617462005910),(1047,9002835366218745168020),(1048,8560329651539981819929),(1049,3691421732),(1050,9445881505701738938530),(1051,9224471039422762541239),(1052,88859885128367218314625030),(1053,824253301151514774),(1054,8523710556),(1055,73752887693693471329730708),(1056,140754200363189),(1057,62128917299232),(1058,117661570228358),(1059,62128917282848),(1060,62128917282841),(1061,14610298722576773791788),(1062,140203706269883),(1063,17181909224),(1064,1148555905367113890),(1065,423386198426705945),(1066,4685909891719534927897),(1067,8188207149),(1068,1450016),(1070,83015275585544),(1071,114905475416096),(1072,1031427680908943508),(1073,1040457421293019305),(1074,122060220588185),(1075,2271793298505211346584496205070345),(1076,1098981675453816996),(1077,1143993478645817425),(1078,91882494582086001678884893),(1079,67077793423452),(1080,572024229395554366),(1081,6510313489),(1082,572010485164728352),(1083,7248191508),(1084,508963939007643716),(1085,59380608049220),(1086,753747),(1087,73753035317191154129543332),(1088,62126567981073),(1089,1098977826827509908),(1090,69825297104947),(1091,122406174350330066272141318),(1092,56630687506451),(1093,574474000446768720772995268740),(1094,69826572492892),(1095,1148555359906652350),(1096,140203706245310),(1097,81915763957782),(1098,29139205824517),(1099,38387896282777701094899756),(1100,30240126844950),(1101,572019281593294873),(1104,391851654179504153),(1105,47833453846550),(1106,1148555359906676919),(1107,238708374114467845),(1108,16712007895),(1109,11275329633),(1110,8781695141208057888974),(1111,7583563793),(1112,1564704),(1113,53329870954521),(1114,6174449684),(1115,819717261098401824),(1116,819708462119690265),(1117,16712007896),(1118,1126034062429315219),(1119,1144031964371361887),(1120,67626274054214),(1121,77078245444448234050519202),(1122,136904768790744),(1123,136904768684213),(1124,62128916791325),(1125,7584096285),(1126,1941596),(1127,1144002826306830352),(1128,391843406097358868),(1129,3984965149811403948052),(1130,3221463065),(1131,495453140528291910),(1132,4058752127208035762198),(1133,508963937195270152),(1134,262470492037476332792990400529),(1135,1044962122512515238),(1136,1121523316177813670),(1137,71939646596761015184359593),(1138,73753072152123709762871444),(1139,596757225156504635872403407014),(1140,1144046262788087982),(1141,314470321470415540720478142508),(1142,468430991665971238),(1143,490949539357368390),(1144,118209782366374),(1145,53881573171255),(1146,8597223195766454009988),(1147,8188207205),(1148,423386196346060807),(1149,12818833502),(1150,136904701681880),(1151,3837386685926659637270),(1152,56631157776406),(1153,5172633490890096238072543470485671),(1154,56630687973398),(1155,1044962122310688903),(1157,124807187701924),(1158,124806717800596),(1159,118210654806169),(1160,130303671771268),(1162,1040432131183132807),(1163,495453140528324646),(1164,12685009068),(1165,1031423832416747653),(1166,131403921899695),(1167,104465886945415),(1168,495453140528414807),(1169,60480052568151),(1170,468430992874070054),(1171,104465887043719),(1173,8892375605650516467910),(1174,140200014921881),(1175,1819512527802261548),(1176,9408924972660920434886),(1177,1121499673590669476),(1178,56631627538470),(1179,486445941139406884),(1180,508963939007627272),(1181,17181909207),(1182,14647012062339038109700),(1183,508963939276308516),(1184,1035947774888738918),(1186,572010485097168925),(1187,77078171589914098054824056),(1188,463918594536169494),(1189,99516138307731),(1190,1026940575633997924),(1192,131956831363177),(1193,9371914347487110922366),(1194,1144034165945630846),(1195,76775201828339497806086180),(1196,53328461668369),(1197,76774722469722402436710526),(1198,136905372278937),(1199,107),(1200,8523751525),(1201,876636),(1202,53332622417945),(1203,69825901322327),(1204,9408924972108949561510),(1205,753723),(1206,1117010915222388856),(1207,69827176046639),(1209,30239858483222),(1210,633902378359568160582387876014),(1211,468430992672219143),(1212,468430992873758767),(1213,76771438557433324471173196),(1214,468430992672809039),(1215,121502545084448),(1216,486445941273698372),(1217,9187519006127643050119),(1218,8523595835),(1219,8523726907),(1220,468430992873545735),(1221,1098999269787467924),(1222,572024229395554336),(1223,8188108845),(1224,8523309088),(1225,4501496501875354517541),(1226,4021845122763840700453),(1227,19949194611138482535448580),(1228,108312969494662),(1229,468427692124020744),(1230,896315842521899142),(1231,47832447107091),(1232,5839020054),(1233,9408965513853659758782),(1234,8523538499),(1235,968378385771675814),(1236,972895727079120967),(1237,62129387118660),(1238,15089936610131060293671),(1239,14832844997),(1240,2271899778577775274351287710793772),(1241,277332120402588641210264829996),(1242,100617461989529),(1243,9408924972660920434854),(1244,8892375605650314944687),(1245,981902380337037398),(1246,1148548762098712766),(1247,122060220711062),(1248,2576128491365168170659189658861612),(1249,131404995559591),(1250,468429891281559557),(1251,549710667369743584149977751590),(1252,9003038047446651535492),(1253,7969808679346279424133),(1254,572013784035155990),(1255,131956697145449),(1256,53332622442525),(1257,391858251249393671),(1258,9445881516150320627874),(1259,122408425186410819356295234),(1260,12913288357382778961998),(1261,1148555359436914863),(1262,824249994830913561),(1263,140202162446514),(1264,508963939276161072),(1265,9408965499558397796542),(1266,53332622442513),(1268,1130537659036631188),(1269,6752197464742805143648),(1270,549710364953614057675222622216),(1271,99515802632220),(1273,84122774044768),(1274,69826572509246),(1275,8892362075606959333524),(1276,6493974569610130817159),(1277,468427692124086289),(1278,468427692862636064),(1279,104465886920857),(1280,47830903496711),(1281,8486475169637499846790),(1283,3837386693622704234528),(1284,77077913394052657503928489),(1285,57181383442509),(1286,508963937866604583),(1287,468430992874135631),(1288,3837386691975785865248),(1291,56628540227631),(1292,463901001544548359),(1293,144296838723706290810476723457673614475268),(1295,3020161041),(1296,9003096601389706879145),(1297,118757524643975),(1298,972865490711117959),(1299,1153061707239055513),(1300,103366241173652),(1301,119860593524904),(1302,6752080354657738432599),(1303,73753367372096930460377261),(1304,1153058410181042407),(1305,73753182904657293077815465),(1306,1121526065091354820),(1307,118761685827734),(1309,99517077823622),(1310,9187519006128649724039),(1311,9445818464107209556049),(1312,269902968640626434001976442908),(1315,1121527164602982497),(1316,1153058410180960485),(1317,2150168177918503742550628370685956),(1318,508963937195335697),(1319,53332421566496),(1320,62128917159968),(1321,6174384160),(1322,3020103697),(1323,2576128491667288936085707345477676),(1324,855784544581099540),(1325,9224471042172816867506),(1326,8523374642),(1327,1121517267991543941),(1328,3579060193707361017881),(1329,53327991848980),(1330,9002826357370961207429),(1331,73752924623204367514050724),(1332,67074706038837),(1333,1121522765952377038),(1334,66528037576771),(1335,2150175605558518084890695901233196),(1336,50581092057133),(1337,391858251249369095),(1338,572019281996030039),(1340,17593863929873),(1341,972895731106570390),(1342,544991085618315332),(1343,761192459732680849),(1344,8523276320),(1345,3579060193705750372372),(1346,1076417492459208774),(1347,1148554810553671912),(1348,3556933651),(1350,1031424932129742981),(1351,999919528296767623),(1352,136904097587335),(1353,1148554810553671849),(1354,72846340682231216505757705),(1355,1040453574143393927),(1356,71637304344289428509073540),(1357,6308945987),(1358,9999654962),(1359,572024230268117079),(1360,4160987161),(1361,69826371133527),(1362,3221463057),(1363,6979870728),(1364,124809335308436),(1365,69822679785494),(1366,572004985123282969),(1367,131957301805245),(1368,1121530463137759401),(1369,119305065381912),(1370,136903760986136),(1371,30830043577577798159613956),(1372,262463237744553761983627837444),(1374,1747451633954234372),(1375,88859885128367218314625047),(1376,8781695141205171814550),(1377,1071983720276615337),(1380,136904567357609),(1381,119860593524832),(1382,262470492037476332790507159556),(1383,6510329885),(1384,8254824484),(1385,1044931881915957381),(1386,30225580739835776339165190),(1387,51682885648463),(1388,55528894382125),(1389,8560329705974398238855),(1390,8560329705974398263431),(1391,119687567288493311217205314),(1392,110621398517234025747824702),(1393,6174449700),(1394,990907379897245829),(1395,391847256133115929),(1396,1098978926540275860),(1397,468430992873914404),(1398,1071984270166999175),(1399,3173137247392655155220),(1400,968374537145335961),(1401,34156176199688194714189870),(1402,508963388580823108),(1403,423386197420032007),(1404,423386197419933721),(1405,269899643983874462136911577092),(1406,4827785482278566801817606686490711),(1407,3210048751038498021398),(1408,51682885427219),(1409,7896134314484615553175),(1410,463918595878346759),(1411,7969961814378463568008),(1412,5192928275054083547768540738609174),(1413,572010484828921881),(1414,88520953921552),(1415,1085469776657326242),(1416,1031427681043259561),(1417,391851654649405465),(1420,118478567708927282362368006),(1421,140200014823577),(1422,53330475089945),(1423,100616455266367),(1426,134702926586022),(1427,6752310062972779307028),(1428,119860593524764),(1429,247715573369307155),(1430,12012920868),(1431,126457663250599),(1432,11073396786),(1433,279808000370424893023302664236),(1434,1040492),(1435,7248535643),(1436,572019281996062807),(1437,2109625644049759123721647493791748),(1438,495453140528382039),(1439,140202699489376),(1440,3959857188),(1441,9002993011450378289348),(1442,572024229798355023),(1443,123314603042287727302688800),(1444,15089828501747556081668),(1445,884795),(1446,1040432131384615062),(1447,62126098341920),(1448,7583809581),(1449,508967238012370989),(1450,6510067737),(1451,14647106646730057334788),(1452,468422195371114503),(1454,391843405828792327),(1455,32040297616812779986280454),(1456,549501284328996941),(1457,57180980633668),(1459,1324114369768120326),(1460,8486430124843791212694),(1461,100615448461408),(1462,126450280357959),(1463,544997684701659216),(1464,8523825199),(1465,75264635322567810335711382),(1466,100617260679191),(1467,1116993323036344440),(1468,75264155684703894810968198),(1469,76775645027646455489609894),(1470,1819524076030214176),(1471,1153058410180960425),(1472,1116971880478351369),(1473,1116976830361927800),(1475,1148554259388268664),(1476,490949539155984452),(1478,76773025234158532221239422),(1480,1677901841),(1481,1080982668093562992),(1482,70126220757662195010773079),(1483,628948804112603823305607364758),(1484,9408915964910768808070),(1485,75264155684703895750516887),(1486,1143998428126150782),(1487,77682892794679635771465878),(1488,7342628397935618048132),(1489,125906229543045),(1490,140754200338601),(1491,16845250661),(1492,824256599484997779),(1493,9187564016281567674422),(1494,9371603594714238976126),(1495,127555161366691),(1496,17614360195764928077432756408097587204),(1497,83021651173429),(1498,6510329873),(1499,596757225156310956348273868950),(1500,238708374114566149),(1501,436896996301938708),(1502,1076464776828543126),(1503,1080989263015518304),(1504,631419546256495266526410383522),(1505,8892407130847169839230),(1506,6442721305),(1507,2150158270771006118239078789251092),(1508,10201341985),(1509,1842034377115516977),(1510,124807321936022),(1511,139650191917119),(1512,9371981942711529709673),(1513,126451958227040),(1514,1144014920800567422),(1515,1035927977974374454),(1516,125352446599264),(1517,1035953269560516713),(1518,1085495069048594558),(1519,1026904286045216792),(1520,125355265302633),(1521,1080963974248079414),(1522,29139474219027),(1523,391830761445163027),(1525,990910678431998085),(1527,71939609694265668510605484),(1528,8191286718314249896081),(1529,436883251869720593),(1530,3959857172),(1531,69822218338743175975985174),(1532,72846303851795110653861975),(1533,468422194498838549),(1534,1747451636101980164),(1535,468418896635412488),(1536,1143983578141630485),(1537,9445877016950216646782),(1538,51683154124822),(1539,83569393778712),(1540,84122639843424),(1541,972861642219094161),(1542,123314344702294604793872450),(1543,1126034062429610162),(1544,56631157776435),(1545,7010587004604886327383),(1546,56631157809239),(1547,810731505945059460),(1548,391843406298685448),(1549,122601385541654),(1550,8892375571561427640456),(1551,122106193731488467680346156),(1552,1035911484024823841),(1553,53331481591837),(1554,3837386693625053306912),(1555,11275083809),(1556,1130507972356784167),(1558,103915392819347),(1559,1040435979809603719),(1560,9003002015350158434457),(1561,1819516378978639904),(1562,4169432591651232735311),(1563,906210496653181138927253831743),(1564,10847153946333620658230),(1565,418865005472260125),(1566,279806488733480985624857468960),(1567,6235688629024300695568),(1568,262474117966281357701614321670),(1570,11953958589105986699334),(1572,628928854659661707696850108542),(1573,1144046255204147305),(1574,125352446599196),(1575,1144040757646008425),(1577,1035911485299957784),(1578,9371756720948718632989),(1579,11990775497364351410180),(1580,84122774184032),(1581,122602459422742),(1582,144296839149656701945826493130459018575876),(1583,6678405983749633261592),(1584,468412845562855429),(1585,463922444504342535),(1586,2292174748450272568144940115337222),(1587,279806487847933661454094483462),(1588,33249297426088228964261943),(1589,279806488954787859766219816966),(1590,38387232159450402956697625),(1591,89160714310927763967721478),(1592,1033125767164584837124),(1593,9003074083391570092165),(1594,1373656164356964396),(1595,33853833920188962826453008),(1596,9664471073),(1597,252570296601193585955502989358),(1600,62129185759261),(1602,7342659925882862485639),(1603,9408884439714182652111),(1604,17593863946245),(1605,1148550411634647175),(1606,118761014583444),(1607,851279846919291027),(1608,851279846919315603),(1609,123314344747336098625716290),(1610,279253416621113366),(1612,657599221734318173),(1613,74962293209727056448192681),(1614,75264635322576059558822052),(1615,69826236915741),(1616,8892190931674025238690),(1617,596757223680571428802242297989),(1618,29139004497942),(1619,75264155630643656852258966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715289,get4 s2715289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193c59c86390ccd 0x14742be864d0c7e 0x126c4dd82d905be 0x5e419c832f0666) (w 0xfec2ce46398ada 0x15b416e82d9076a 0x18fe26a81790a92 0x2b7c2e980630995)) (q (w 0xb8c1ce839f082a 0x24042a6845705ce 0x115e1c684d50946 0x181422b83c50885) (w 0x190c31f83e50cd2 0xe3424d89bb059e 0x15b42be864d1596 0xb6431c851d05be))) (q (q (w 0x5e419c832f0666 0x19940cd863c88af 0x199c2d88b790966 0x126c4dd82df08ae) (w 0x5e419c832f0666 0x192222bc6390aa2 0x115c32344cb8ada 0xb641f38b4288af)) (q (w 0xce4197849b05ba 0x274a2bec45702f2 0x68c1c38381181a 0x199c24884f10a52) (w 0xb6c167864305be 0x193426a85750d6a 0x115c3ae84a70ae2 0xcbc199849b1376)))) (q (q (q (w 0x68e0cd81790672 0xbec44489c51435 0x18341b686030346 0x8fc573827d0416) (w 0x1894167864301be 0x193426a8b4b0cd2 0x15f42ba86b50ae2 0xccc24d89bb094e)) (q (w 0x1d740bc8339065e 0x2cdc63141a388ae 0x27141718b3b1666 0xbec4c089230892) (w 0x12fa2d8c4d51696 0x12fe2488489035a 0x18161ce8b37078d 0x88c3f7858b0b3d))) (q (q (w 0x14a429583870702 0x16c433384bf09e2 0x18945a581a30cca 0x15c435a864d09aa) (w 0x1474334857d0aea 0xb6c167864305be 0xccc24d89bb094e 0x1d740bc8339065e)) (q (w 0x100459441a388ae 0xe34208843c8703 0x162c1c085a0870f 0x5e419c832f0666) (w 0xbec47a86668703 0x15c44138627188a 0x10f44a684d915be 0xb7c28e886f0b3a))))) (q (q (q (q (w 0x129c16c82cf0c86 0xcbc199849b1376 0x115c3ae81790672 0x101c59444bf871a) (w 0xce41978333097e 0xcbc1998acb02f2 0x11aa25fc1790672 0x13544a685711662)) (q (w 0xb6416f85a309a6 0x5e419c832f0666 0xef22bec4bf0a96 0x1ad42ba80cf081a) (w 0x68c16e82d90afa 0x15f60bc8339065e 0x2b5a2d8c5751861 0x82430f87ef086e))) (q (q (w 0x1164294852f02fa 0x2b2c326838d0806 0xb3c32183bd0ae2 0x16342a485470702) (w 0x16c435a84bf0b36 0x129c0d1857d07f6 0x126c4dd84570eba 0xb7419c832f0666)) (q (w 0x1ad454e817905b2 0x152c2be83fb0b62 0xb6416e81a3097e 0x15241e541a382f2) (w 0x15a41fb801c8703 0x246a1fbc44d060e 0xea414d44578492 0x164c607429b9296)))) (q (q (q (w 0x12fe0678a288937 0x281a2bec0b50ba1 0x1e8a2cdc4490266 0x121424984bb127e) (w 0x2ac43c487930892 0x5ec1f28717031a 0x24fa2e8c7270ada 0x124c25d87a30892)) (q (w 0x15b455887930f12 0x30ca30fc56d0b06 0x187a31cc0d7110e 0x1e8a30fc18d02f6) (w 0x298c3bf463d9192 0xf7c3b886a701be 0x192625d8c1c8c7f 0x126422484d705f1))) (q (q (w 0x1a1432487a301be 0x45c02f802300d2 0x58c450819f0336 0x1d7c3ce80df0c7e) (w 0xbec3c4877f0d4e 0x2cea0cfc3df0ee2 0x20ea17cc06700c6 0x135e39e86fd17aa)) (q (w 0x55c363419f833e 0x192660c87708c7f 0x10fa325c06f100d 0x9fc497807d15be) (w 0x101c0958139080e 0x2442fa828d0d8e 0x72c2e985d90336 0x192402f806300ce)))))) (q (q (q (q (q (w 0x293c325864f0146 0x1d7c3ce87a3046e 0x1a143b880df0966 0x1f6353877f0f4a) (w 0x62c03e851d0b91 0x2dfc30f83df030a 0x18fc3dc87a50ada 0x67c3c984d701be)) (q (w 0x187c1ef877f0ee2 0x1c9c0c6818b030a 0x1f63d285d10d4e 0x1112048c5871015) (w 0x67e1c2812b8806 0xeea26bc3071255 0x1f438b45d191ca 0x17d601e8bea80fb))) (q (q (w 0x2eb230fc4e508c5 0x59c08f8099018e 0x4945c681208133 0x25fc1dc4649973a) (w 0xea40638153071e 0x1e432786490d0a 0x15b41f280710066 0x1986058825e8c97)) (q (w 0x1cf2345c7e913fd 0x1a14114868b0fce 0x193c3248a2302a6 0x192605880c7019a) (w 0xe9406a89050ee1 0x19242e881230736 0x121425d81bd0f46 0xf94558879302f6)))) (q (q (q (w 0x1e943bf864b0ada 0x10541e641bd8e2e 0x192642387a28ba3 0x193a325c1550d8d) (w 0x97a345c0ff020a 0x6f4353817b1802 0x63c38b407d80fa 0x113456e8716837b)) (q (w 0x193a355c493189e 0x1aae3558717031e 0x6b40f482990515 0x4044dc8251117a) (w 0x1b3e0c687168d6b 0x5ec367825f0e4d 0xe3c46746cf8162 0xfec08f8153088a))) (q (q (w 0xeec01e89530772 0x1b3c2b883a507c2 0x266c342411f8efe 0xeec170871700f2) (w 0x1b3c2b883a507c2 0x47e08f805f0efe 0xf641f983710679 0x254c08f8c4f07b6)) (q (w 0xf841dd83b9007a 0x15c41d2807d0dfa 0x210c3d1411f8d9e 0x1b9e11b87168db3) (w 0x1bae34283950a75 0x8c410e805f0111 0xbd428d831f03ae 0x28c2e9408987ba))))) (q (q (q (q (w 0xc7c327806300ce 0xfa417a830d0c66 0x14ec0448bc307ba 0x27f4611837d0f46) (w 0x55c2038445108e 0x15dc3af879d0d8e 0xb843bf89fb0d0a 0x1f41758461007a)) (q (w 0x2261d2811f0d4e 0x1baa051cc010fcd 0x109c3ec421d86ee 0x18fc36c421d843a) (w 0x27ec2308577043a 0x2243bf840f05c2 0xbac03e811f0d4e 0x1ad4051873c8113))) (q (q (w 0x6340c480a38e4e 0x313c62586ab0e2e 0x5ec37e845d0112 0x1f408f86a70ae2) (w 0x7f40c680a28113 0x1aac22687850e2e 0x5ec37e8c4f1896 0xfec46640a38ae2)) (q (w 0x22436785711316 0x18c024811683fb 0x1f9c05a8612843b 0x196c303821d1072) (w 0x11dc10685030cc6 0x25f41ee82f508f6 0x1c9c31f843f081e 0xe940bd875f031a)))) (q (q (q (w 0x1e4c38b851d07f6 0x7f42318785088e 0x1b3c2b8898b0146 0x47c353877f0112) (w 0x18fc22240a380fa 0xfec05187a3071a 0x1b3c2b880891316 0x2263bf811f0d4e)) (q (w 0x1dfc08f863f0d4d 0x1c5c25b86488147 0x117c4c583fb0efe 0x28c36785710112) (w 0x28e0de868a8113 0x22208fc10112b5 0x1e404c40898146 0xa8c0ab86850d4e))) (q (q (w 0x103c0fa86c713a2 0x15d41ab83d70332 0xe943bf89c905e6 0x2f445754099807a) (w 0x1a2c04c40a38f26 0x121c0e54099807a 0x1e8c25886e70a7e 0xc7c18d805f071a)) (q (w 0x1a9c4fd868505ea 0x26c0a180a08333 0x6fc11b84f68287 0x7040dd848c837b) (w 0x6641ee81bd0286 0x111c22486850f26 0xe940bd845b13f6 0x50e3bf86a705c2))))))) (q (q (q (q (q (q (w 0xcb41ab834d0d16 0xf843b082f30bd2 0x26601e87890132 0x2640bd86610fd9) (w 0x66603e87170112 0x50a051c0a30f11 0x17a42168357069a 0x28c1ed876105e6)) (q (w 0x5ec37e81990216 0xecc01e82e10f12 0x1f404487170132 0x1f8a04cc03d0d16) (w 0x50e3d183b707f6 0xed41fd87e30f45 0x234a0ccc3a502f6 0x1c9c26a81430162))) (q (q (w 0x5ec3d181990aea 0x35c15586208287 0xb240af8119059a 0x137c39e81550dda) (w 0x24dc02087f112d6 0x98c1fd864f0d8e 0x1c9c3f685af0192 0x5ec05880390cc2)) (q (w 0x1d840a1851d074a 0x2243c487170132 0x2b8c393403980fa 0xedc1dd83fb0aea) (w 0x2641d2817b0072 0x50e4ee86c68073 0x66641c86070b2d 0xc6418984450886)))) (q (q (q (w 0x29407441bd9422 0xb9c0de8119022e 0x28c22486e50d9a 0x58c3c4875f0f26) (w 0x50e0a18726837b 0x50c0c5811f1699 0x5ec13881bd035a 0x1dfc1f086a70782)) (q (w 0x22438b87610072 0x3154363411f80fa 0x25541ac8c9a8287 0x1a1437383e906f6) (w 0xe3c1c287a30f92 0x212421f837d06fe 0x1d7c3ce83fb088a 0x1dfc0b183c10aee))) (q (q (w 0x193c02e8684837b 0x262c05880c902be 0xb3202ec575037a 0xfbc22241bd83e2) (w 0xe8408b85530632 0x18c42ec824701ae 0x6fc49782c8837f 0x1b3417182e7037a)) (q (w 0x28c22486e51422 0x50c0c5805d0f26 0x5ec3af879d02c6 0xe43bf83e10d4e) (w 0x1c5c04c87610f12 0x47c39e807d0112 0x1761fe843e8073 0x22603180db022d))))) (q (q (q (q (w 0xf2c1f582f712f5 0x8ac1538c748133 0xb2403489730147 0x137c3258117059a) (w 0x1c9c0c6878909aa 0x37c0bd879d1066 0x6344ab411f8e2e 0x20cc2cf87270a8e)) (q (w 0x1dc438b811f02f6 0x1c9c0c687610072 0x1c5c0bd807d1066 0x1bf40648c4880fb) (w 0x1bf45ea882e823f 0x62c3938575023e 0x8aa0a1c727030a 0x176430b80dd00c2))) (q (q (w 0xb2410386110c12 0x2643de4061859a 0x18404cc163021a 0x90412f8ae3017a) (w 0x1e7438b81430486 0x15443b8817b0ebe 0xe426a84df09ba 0x2620a1c07d0e7a)) (q (w 0x81c0ea40998aa2 0x2640de82cd0592 0x90412f8ae30696 0x1e2438b818d0e4e) (w 0x1dc40bd879d0286 0x152c2cf807d0072 0x193c64787fa8073 0x62c48f811f17aa)))) (q (q (q (w 0xb241528717030a 0x1c9c2ba86c702aa 0x1f439e803904b2 0x3244327403982f6) (w 0x1fb40c2818b0ff6 0x1f601c86a70e4e 0x152c0ea81bd0b3d 0x1e7403e82590482)) (q (w 0x1f6c166820702f6 0x1a9c16482a50e7a 0x25643bf407d8072 0x62c5ce8a7f0d0a) (w 0x5ec41987270fda 0x1c6204cc0390d4e 0x26439e807d0ab6 0xe435382c9054a))) (q (q (w 0x1dfa01cc6c70e2e 0xe601c86c702ba 0x327203ec34105d1 0x231a04cc56b089a) (w 0x1f941dc411f87c6 0x2a920a1c3fb080e 0x23a456041bf8452 0x34a0fac3d10dae)) (q (w 0x66c04e40d3801a 0x101c357409d88fa 0x8762b58a4883fb 0x8c61948a8f0621) (w 0x174a131c10707b9 0x2112151c06700c6 0x2d9a171c7111916 0xba613e827b0c02)))))) (q (q (q (q (q (w 0xbce1ef83a507a9 0x1eda188c6271889 0x25dc50c431989e6 0xd0625484d68653) (w 0xc6a1bbcc370b59 0x10641bf85a906ce 0xc8c023830486cf 0xc341ec43058636)) (q (w 0xdee0b18a808647 0xe3e1288101050d 0xf841e085a50f99 0xeac35743a181ea) (w 0x1c841d087270767 0xed62e4893a8743 0x29aa1ddcacf0d5d 0x2a416d43d58dee))) (q (q (w 0xbce1798a910d26 0x34a1ecc1330b55 0x55c41240d3802a 0xfa60b087b887b7) (w 0xfbe16681f11669 0x262a0fec1fd0e41 0x19ba22dc57105e2 0xe941ef8a5f05e6)) (q (w 0xc26082830885e7 0x14621e7c3cf0b85 0x1b3455c445d8436 0x15f2230c44912f2) (w 0x158414144d7817a 0xd7c3e7451b8b86 0xa440fb82128a77 0x2f401287e68427)))) (q (q (q (w 0xa74145457d914e 0x12c40d687b3091e 0x1a5c05d86b6853b 0xd2432a807c8b5f) (w 0xd2601681f308aa 0x2afa0f1c46f03c5 0x17a61e683c70a9a 0xdc6422837113c5)) (q (w 0x85c10dc21b0515 0xa4413442178362 0x2b43d542918492 0x2ae2b980ab0522) (w 0xa643fd80a90f55 0x11340558569052a 0x9b2054c5730492 0x11940ff80ab8192))) (q (q (w 0x11340d881e90322 0x2a400d85730492 0x2b412481b4815b 0x11940ff826c815b) (w 0x85a0dac5730322 0x2b40da81e901fa 0x924226801b0152 0x2b62b98a2e8153)) (q (w 0xe9c19e861f0031 0x16414582990ad2 0x15cc1248487108a 0x11344dc80ad03d2) (w 0xb62136c50902da 0x191a148c4690fea 0x6cc148819310c6 0x15cc054826d091a))))) (q (q (q (q (w 0xa42136c16d089a 0x12240d982db0326 0x2a42b9844d0916 0x68c32e448782da) (w 0x15cc14881930a13 0x6d41d784688c27 0x16e440185690322 0x16410b828b11d2)) (q (w 0x113430981b3091a 0x5b405485730492 0x6d6243826d090e 0x2a4148818d0999) (w 0x191a10bc573089a 0x20242458533038a 0x5cc0ba81790dea 0x113405482170022))) (q (q (w 0x85e18686228153 0x2a622681b50152 0x16620bcc1790de9 0xcc414c84eb1006) (w 0x2a345d48ba0836b 0x3f416d426d8492 0xadc14580590523 0xa6612481930322)) (q (w 0xade13684c10d19 0xd7457d43af8592 0x16842cf8063073e 0x45c1e58c89108a) (w 0x2bf406a80590702 0xadc1d782a50516 0x92422687030d1a 0x9b424082f5095a)))) (q (q (q (w 0x2a425481790906 0x9b605484ad0e0e 0x31cc1fa83590025 0x11aa15bc57308b6) (w 0xfdc17581b50532 0xb6c080894b0516 0xe944ce8569056e 0x120c136830d060e)) (q (w 0x5e42b98249089a 0x86a0dac0a90952 0x9240f48bef0362 0x6d405484a902f2) (w 0x92414d88830437 0x9b622685730192 0xa660f4891d17dd 0x3f4136429b852a))) (q (q (w 0x166419a851884db 0x220c14d8268856f 0x15cc124844d0ad2 0x6d405484a902f2) (w 0x5e412482988537 0xa660da80a90952 0xb24111822703a9 0x1c4c356815511aa)) (q (w 0x11ac2698b3512be 0xbac1468573089a 0x64453343af8d1a 0x200c61743f58ae6) (w 0x6cc24883f78a32 0x2a425481790492 0xa640f0832d036a 0x120622682eb07ea)))))))) (q (q (q (q (q (q (q (w 0xb745468193075d 0x9c414d82990902 0x2a42548179095a 0x113417583f504da) (w 0x9240f083f68327 0x40c10d41e182f2 0xcbc0d9849103c2 0x12a40bc819301a2)) (q (w 0xcb413681b50152 0x64e22682eb07ea 0x78600c849b08b9 0x78428887dd0e2d) (w 0x12b42b98249054a 0x124427881930952 0x2a40da844d0366 0x620c9c249185e))) (q (q (w 0x115a0dac5110936 0x12a40c9850901a2 0x1bfa054c26d0152 0x5ec48a823d04b2) (w 0x2a42b8833d08d6 0x1424081844d10c6 0x200c1278c2e8327 0x144c0c984eb03d2)) (q (w 0x640d9844d0922 0x118a0c9c1790a12 0x1643e841e1867a 0x64e28481930366) (w 0x2620d9c57103c1 0x113419e81b31532 0xd5c51a41b38956 0xfac40c41e186b6)))) (q (q (q (w 0x16ac104852106d6 0xd2c4af82c70b5a 0x86e40785890b3e 0x317a136c24f0ff9) (w 0xd143f742998192 0xb3416485a3040e 0x205a14dca5312d6 0x203c2cf8ae10696)) (q (w 0x16242d083eb0b12 0xd5e3ee87ad06d6 0xd6e2ae85951781 0x1f12036c0f100d9) (w 0x7a04bc6a9012e 0x5c00582c902aa 0xebe152801b0022 0x29ba1fac57114b5))) (q (q (w 0x1ec421f844307fa 0x151c54285c287ef 0xb945c444578b0e 0x18441a185d9107a) (w 0x167a172c4ff11d6 0x9e2240c2c703e2 0xf1412288f308e2 0x1e344a4841b05ca)) (q (w 0x9c403f84c50f5a 0xb921e2c43305f6 0x169c58087a7073a 0xbec21983c50562) (w 0xb96138807f098a 0xd8c27182e70635 0xdbe262863106de 0xd0c41e834511dd))))) (q (q (q (q (w 0xd8c39b85d2878b 0xe741cf87ef06de 0x195c3eb83cd078e 0x18441b6860d14ae) (w 0x1eb410787d686df 0x120e5ee817888e3 0xa62243c5750fe5 0x15cc6394299819e)) (q (w 0x126e26289b28923 0x1d4a260c2f70ba1 0x2d45f244cd9536 0x14ce1558c948a33) (w 0xa6a293c5250a4d 0x125c230429b92c6 0x169e2698b3488c3 0x14221d7c3af1005))) (q (q (w 0x7cc41945ad8026 0x75c48c45d1966a 0x162c1f585a08c27 0x18860f684588c3f) (w 0x188e07780f90d29 0x1f5a31fc137101d 0x7a21b1c36306c2 0x19262b2824f1442)) (q (w 0x192e105820f08f9 0x1f6190807d063d 0x13c423d8c291149 0x195e0d688e68cab) (w 0x16fa32eca1718b9 0x30f2330c5930852 0x111420a8411080a 0x1a2e0ae838d1086)))) (q (q (q (w 0x9d2355c0430fa9 0x59c03646b5854a 0x1b362aa89e880db 0x2caa2acc5591021) (w 0x270c1e746cf8e9a 0xcac1c4812a879f 0x4ae5a384150822 0x11c21c4c4df1669)) (q (w 0x26b43314471882e 0x19262b886488db3 0x183c1518bff0641 0x1b9e28186590cb6) (w 0x9ea375c2231639 0x57441246ef9146 0x1fe41e888628deb 0x1eb41528c128dfb))) (q (q (w 0x1c6615181168dff 0xf6a393ca010bb9 0x214441b43db871a 0xdfc221473783d2) (w 0x1d4e53d8b688ea3 0x101c14dc29b0889 0x814104847c8f0b 0x11da3d5c64b0596)) (q (w 0xd142ce46558caa 0xf3a1a2c403087a 0xaac2eb43cf8ac2 0xece1d987208b3b) (w 0x1ede39084150775 0x57456784110f09 0x1edc390871b0d5e 0x1ede0ae87848d5f)))))) (q (q (q (q (q (w 0x187c1ddc3bb0e41 0x1c6c39183850f92 0xeec26783610766 0x1c8435781fd0d1e) (w 0x806100891083fb 0x1abc38f83a103f9 0xe8602881b883fb 0x2b202ac37500a9)) (q (w 0x16fa1bac44d0952 0xac414743b38b26 0x992147c591048a 0xc762ba890b063a) (w 0x3043c682ab1095 0x60c2fe85fb0bda 0x2bdc2f843bb8052 0x1fbc11189b08953))) (q (q (w 0x16460b18118899f 0x251a04ac0950eb5 0x3e419145ed8856 0x17c639581fc8647) (w 0x24f2347c0eb0a11 0x17842e146af8afa 0x9f41058bb08bc3 0x1422105c23f077e)) (q (w 0xa22084c1090202 0x1fba028c051009e 0x7cc12f471b9696 0x2a7a390cb350e3f) (w 0x1cbc2c4830f09e2 0x1c8e226846f1756 0x1cbc3adc163116d 0x1c8c39c83e50d22)))) (q (q (q (w 0x1c8e47e872d0966 0x26423282eb09dd 0x654255844d0ad6 0x23f41ef8722832b) (w 0x192432b47238e02 0x26e45d28539175e 0x7f229cc44d0956 0x19260bd80a9165a)) (q (w 0xb6407e82b50509 0x119401e86491306 0xc3c2b585310baa 0xf610e84ab089a) (w 0x12ac01e83df02d9 0x5b61f2868c807b 0x12ac1878539007a 0xf625588c5089a))) (q (q (w 0x1c0c12d80b508d9 0x5b447e421d88a2 0x17565cd8b7282db 0x5b62b5844d02da) (w 0x164c13781b30039 0x11342b588bd056e 0x2a40ca81db03ae 0x6d411e821c84df)) (q (w 0xc2c47481930662 0x9bc2848041147a 0x5b40ca81d703d6 0x2a40fe856b0baa) (w 0xf4255844d061e 0x23f20b6c8fd07be 0x1ca4335419387be 0x2640c78673075a))))) (q (q (q (q (w 0x23f40b682ef07ca 0xbbc04c818f0e26 0xa1210ec16d007a 0x874050809b027a) (w 0x1cdc40182390ace 0x211424684f70362 0x13ac0c780330326 0xbbc1a88a350132)) (q (w 0x11342b5832d03c2 0x3401e81790956 0x12ac226879b02da 0x7d2019c16d007a) (w 0x2b2443185d50dfa 0x12ac226856b035a 0xce0198722807b 0x1c2209ec5391591))) (q (q (w 0x4f401e40338066 0xce39180331586 0x11741e885b50b09 0x122c40a83731736) (w 0x155c2ad8b250e3a 0x175201ec1ad0966 0x4f62b2871d07a2 0x6b45cf85b50506)) (q (w 0x5b6259857f0b06 0x6b4141813d0511 0x1b5409ec4b30b06 0x15fa0c9c03d043e) (w 0x12cc01e816d0b92 0x64c5698290807b 0x16425981ad02f2 0x6b401e88011582)))) (q (q (q (w 0x3204358403d8966 0x1cbc019873102db 0x2d439341938e72 0x13041958113017a) (w 0xf601e81928363 0x1c4a0c9c9d716f9 0x320435641e1807a 0x3b403981a283eb)) (q (w 0x1ce0908127144a 0x87622284070d0d 0x1ab211cc4d5193d 0x7d4385426f880e) (w 0x1c240f0803d0066 0x12bc454403d807a 0x4f46518b6a83c3 0x7846538b9b0aae))) (q (q (w 0x1c240d686e3095e 0x1502148c03d0e5e 0x2d5215bc2c9055e 0x2f405a85d90d42) (w 0x263c0b18a01056e 0x7860f0803c856f 0x105c177cacf0d61 0x2eac0f0872d0617)) (q (w 0xc3e148803d08de 0xbde44b82f706dd 0xd4601e856d1461 0x222a0f0c1e10e0d) (w 0x3f4081813d1946 0x12bc36f8b970ada 0x6b401e83510b8a 0xf425788a9061e))))))) (q (q (q (q (q (q (w 0xc3c5fc80fd83c2 0x1c2a0f0c291007a 0x1c0c2c4870f056e 0xa4407e803303c2) (w 0xdbe3a2868c856f 0x78615b81e1007a 0x27ba15bcacf0d75 0xf461248ae9122a)) (q (w 0xf4406a84c1112d 0x105c23786bb131e 0x7f42b78acf0b12 0xcc07e841703c2) (w 0xf418782910a3a 0xf425788ba8067 0x714650813c81fb 0x15e425784830072))) (q (q (w 0xcc38b81ad01fa 0xc3c01e83510b8a 0xf60d4850a8067 0x1e1207ec56f1561) (w 0x934055413d8c3e 0x73402f81168157 0x37c3bf816310b2 0x15641dc41e18d4e)) (q (w 0x3012148c56d07ca 0x15b4601430f8822 0xf46558871686a3 0xf42051c2ab0145) (w 0x11761ef83d18ada 0xd442bd803903c1 0x11743b883d107ca 0xc720f0c7170066)))) (q (q (q (w 0x119404c82eb155e 0x2660c6856f089a 0x4ac1b682ab0dd5 0xd460b1827100fe) (w 0x168a1e8cbbb0065 0xa8c319845d89c2 0x58c20380b3022e 0x1fc26086c303a2)) (q (w 0x37c527817104e2 0x58c37d81630066 0x138615382c883a3 0x1afa1a8c16306a2) (w 0x744019835107b6 0x9c403f806086a3 0x1e54019816309c2 0xd4436180b90166))) (q (q (w 0x2e60b883d103a2 0x1a3c09041d183c2 0x5c424286a286a3 0x207406043d18966) (w 0x168a275c6070bde 0x13aa27bc40309b2 0x18c41958c3302ba 0x1fc20a841109ee)) (q (w 0x96c12c802904e2 0x2f2442144eb847e 0xf4434f846f09d6 0xf4601981e103a2) (w 0x13ae34d8c810d0d 0x28ca1e8c5a507a1 0x32042d1869b09a6 0x15b42598687080e))))) (q (q (q (q (w 0xca1e8c3d103fa 0x1a5c1e881e10fc2 0xf4634c84b31152 0x13de20b8acf0d0d) (w 0xf4435185c503c2 0x12cc454869716fe 0x31ea1e8c56d0d32 0x156e1638539840a)) (q (w 0x24bc07180290bb1 0x267c12c825b15b2 0x9c403f881f04fa 0x12141e84579847e) (w 0x13e442b871a87a3 0xff42018aa309f6 0x9c403f838d087a 0x135420b85890066))) (q (q (w 0xf4625983d08af7 0x1a1a2bfc3ab0d6d 0x1c222c2c5891016 0xf4434645b587a2) (w 0x6d419881b28bab 0x21ec1e988128367 0x4a409c41b589aa 0x175425584848253)) (q (w 0xd4209cc3d10e16 0xd460b38a231396 0xf440fac1f50e25 0xf441b781390b6a) (w 0x234161814c8273 0x197c42a8482829b 0xdbe17a82db0d2a 0x12bc07e81f50e15)))) (q (q (q (w 0x160c07e87090956 0x17d440840fd8ade 0x7f20fac6d101a2 0x642d640fd81fa) (w 0xbf42f543d1803a 0x9c403f8551048e 0x12be55086b885fb 0xcc09c85ad855a)) (q (w 0x16d63bd817103c2 0x1fc08b806318cd 0x1d8c06f877704e2 0x5542da803307be) (w 0x175635c80fd0272 0x1fba04cc09901f9 0x207438c45f58802 0x58c138807f08de))) (q (q (w 0xcc09c80df0baa 0x9c403f86330c06 0xffc611870f0066 0xcc06f86ad0982) (w 0x1c1c2ea813902c6 0x15fa324c0fd07be 0x5c40f083df0a86 0x175409c80fd0066)) (q (w 0x21020b8c6490966 0x192425981fd0b92 0x2640fe465782e2 0x32043b240998966) (w 0xf7c335c6b70eda 0x195c2d281d10132 0x3f409c864902e2 0x13e457940998baa)))))) (q (q (q (q (q (w 0x5c63e186b881fb 0x1ada2eacab10d59 0x1f0c0194649880e 0x175232bc1390132) (w 0x175632b856d07be 0x1ada347c19b0ced 0x7422eac5d50cae 0x175409c84c51546)) (q (w 0x18c26b82e88caf 0x9c403f81170226 0x175423780df047e 0xba604c80330272) (w 0x23845bd83730365 0x76c12a81d70ad6 0x26412b800d032a 0xf042558169002a))) (q (q (w 0xcc138844d0baa 0x12cc2a181d0802b 0x5a62ea81390066 0x1c2c523882b0029) (w 0x37c04c823f02d2 0x2ff200ac51d0066 0x542ea41698c16 0x2ab404c40158272)) (q (w 0x2f12019c1390066 0x5609c82e9002a 0x26609c8bc505d1 0x4e432b857b03a1) (w 0x5600a80990baa 0x2e42ea803303c1 0x542da85d50272 0x203c09b825a802b)))) (q (q (q (w 0x1672019c23f1502 0xbcc45f4099854e 0x2e6365843f081e 0x14b209cc2950b31) (w 0x1374319419592de 0x2fc53985d308da 0x168c2a4858b016e 0x8fc53885a10e82)) (q (w 0x1fac541868c8367 0xd7c46041d18162 0x7f20edc1b30b42 0x2f408a41e18c5e) (w 0x15540b5425580ce 0xa561f786a082d7 0x2752174cad10b3d 0x10bc535435f885e))) (q (q (w 0x2cbc1454373802a 0xb24152825b047a 0x1d043808107146e 0xd4c058832d002a) (w 0x309c1ef856d074a 0xe94067883e87df 0x47c25a8331065a 0x1ab208fc56f07c6)) (q (w 0xcb4535840f13a2 0x47c3468163002a 0x1ab208fc3ef03fa 0x47c389838d0dea) (w 0x249c0e88700823f 0x1ab45e482c9054a 0x7f438387eb1476 0xcc64b286ac83a3))))) (q (q (q (q (w 0x35406f8ae90e01 0x184c3fd870087df 0x171438985171866 0xb2415285c30b7e) (w 0xcb400a870f0e56 0x1c3c38184150c62 0x22fc0b1856d149e 0xcfc0e88331081e)) (q (w 0xcc608f870703fa 0x171438983510ce5 0x9d40db82cd179e 0x1ab40fd861302ba) (w 0xf942f18c8d097e 0x15b400a83310d1a 0x6de08f81d103fa 0x1ab2198c4150ea1))) (q (q (w 0x101c45a43519166 0x2c1438044ab8d5a 0x10fc56f85d3125a 0x54386870f0e06) (w 0x2dc05f88750e2e 0xe6c35684b3880e 0xcfc0588c8d06a6 0xd4434683e50ada)) (q (w 0x6dc61387070956 0x12ac3f5411f823e 0x109c51541b78162 0xcfe1d2869314f6) (w 0xcfc0838a810e01 0x22d40fe433f82c6 0xbcc54883fb1476 0x1c5c05886cb085e)))) (q (q (q (w 0x6dc08f868d067e 0x1ab445981d0867f 0x7441ef833e83a3 0x8c20dbc1b70d1a) (w 0x28aa0e8c335084a 0x541ea83f3085a 0x8c60db866f023e 0x7f219ac8750e2d)) (q (w 0x47c061424d849a 0x160c22f81968187 0x7d43e383b70ace 0x7f42b683e50522) (w 0x1a341f78900832f 0x5438681fd032e 0xcaa0cbc56d081e 0x2f42ee82918662))) (q (q (w 0x6c406c8a010b22 0x58c527843f0806 0xa8c1988632867f 0x100c0d880d9067e) (w 0x1a340b18a4f087e 0x103c387870307ca 0x2d2405e8640867f 0xff420187ef0656)) (q (w 0x2e45aa82a9055e 0x1c3c38184310e2e 0x6c205cc16306ba 0x2e4527843f0806) (w 0x103c387870302c6 0x81c3208bc68173 0x1c3c38182c9059a 0x103c3d8840f00ba))))))))) (q (q (q (q (q (q (q (q (w 0xb242188bce86a3 0x30401086470872 0x1ec419584b30bde 0xf2402e8351014a) (w 0x159c207870f0e06 0xea405c868d06ba 0x1c1c2b683b90736 0xee41d38a2b184e)) (q (w 0x15b40618197067e 0x8c438381b7023e 0x30e44482a28173 0x16ea0cbc4dd0b45) (w 0x22fc28685c50122 0x1ad42df4091887e 0x28ac19a85930b8a 0x1ab438987070122))) (q (q (w 0x6de20a8c3c8123 0x9bc61388470121 0x24608f82310172 0x31b205cc4fb0329) (w 0x190208fc2fb093e 0x2b420cac1550176 0x6f4166859f03da 0x6160c281fc8463)) (q (w 0x7f2133c26703f9 0x9a40fe426b84d6 0x33e06781fc84d3 0x7f2132c26503f9) (w 0x3240fe40c5818a 0x32e06581fc8193 0x7f2068c0d103f9 0x15d40fe426f8ade)))) (q (q (q (w 0xcfe2b981fc866b 0x7f20c5c18b03f9 0x9840fe42498492 0x92e12581fc84c3) (w 0x7f20c6c18d03f9 0x95c14f41918322 0xd4643481fc853f 0x7f21cdc93303f9)) (q (w 0x20840fe43a795d2 0xee648781fc876f 0x7f21eac88303f9 0x24340fe41fb83f6) (w 0x3e00781fc87df 0x7f2213c9ef03f9 0x1d540fe442d90c2 0x117e3a781fc8873))) (q (q (w 0x7f2255ca6503f9 0x252c0fe44b38bbe 0xb4616881fc896b 0x7f2004c00903f9) (w 0x26740fe41818302 0x15be57281fc8a5b 0x7f22b9c9f703f9 0x12440fe45759622)) (q (w 0x15ee2c081fc8923 0x305a1c8c39103f9 0x12fc0fe458184ae 0x160e2d881fc897f) (w 0x7f2243c48703f9 0xa640fe40ad815a 0x34e12b80d28533 0x7f212bcba303f9))))) (q (q (q (q (w 0x20b40fe40a98152 0x167636681fc8b33 0x7f22acc55903f9 0x26d40fe45b18eb2) (w 0xc7618e81fc8b6b 0x7f2055c0ab03f9 0x7d40fe437586ea 0x2861cb80a083eb)) (q (w 0x15742b18903091d 0x10ac64385111002 0x101c0d941fd860e 0x10540ed843c8367) (w 0x101c2d084c90366 0x15a20d9c27100fe 0x11a20edc5950496 0xd64235442b87de))) (q (q (w 0xbac2b38261077a 0xd660598be684c3 0x1f743d6840103c9 0x102440741e5901e) (w 0x7c431041e583ca 0x11ae3a387dc887b 0x4342e987b10c65 0xd2c271448f817a)) (q (w 0xfda264c5a10b3e 0x26343f744e393ae 0x175604c8abc8b77 0x1db22eec95d0edd) (w 0x2b243b285dd101a 0x2ad43b186490ede 0x1776383876f0216 0x83e106820f103d)))) (q (q (q (w 0xc22efc15b0d6d 0x29c42d1858d09aa 0x15cc55745e38b42 0x9ac13082f10922) (w 0x98619f818d07de 0x29fc33d85df0ec5 0x1c1c21682610f82 0x105409e4261819e)) (q (w 0x1c1c38486ad087e 0x1984298888e827b 0x124602c8c84885b 0x646273819108cd) (w 0xf1a04dc2010135 0x105427a82ff11ae 0x574381813c8403 0x4f620387090d5a))) (q (q (w 0x1ab214ac2950591 0x4f638483c1027a 0xf1e09e87bf0e0d 0x15f4115893d1721) (w 0x165c1b281d50a4e 0xfdc2cf85a10806 0x1834313836d02c6 0x139e10385d70c2a)) (q (w 0x2d438684610305 0x96412d89a3017a 0x17ec273854b0b0e 0x1c3c1fb860d081e) (w 0xa9438b85770e06 0x8c45aa82cd040e 0xa22230c70902c6 0x277c13183d7079e)))))) (q (q (q (q (q (w 0xa9c380842f020e 0x1a345aa8461054a 0xe943848717078e 0x16ea1e3c13d0e0e) (w 0x100c1fe81f11322 0x167c0b18b71059a 0x1721e7c589101e 0x83c2d544618826)) (q (w 0x1c2445583c689cf 0x203c3df8716878f 0xf1c19a83e10286 0x4f438383a50e12) (w 0x1edc1b08ace827b 0x101c2d0858b088a 0x1a340b186ad0287 0x4f63848703027a))) (q (q (w 0x19c0318a8901d1 0x1c54048870881d3 0x1e3456a4091827a 0x9640f9852a827b) (w 0xe345b74227844e 0x2e450682c4878f 0x13fc3ee42c589e6 0x207c02483be89eb)) (q (w 0x15ce2a58a708a57 0x25021b3c3670c65 0x9922ddc705002a 0x14ac55b45df8316) (w 0x140528c408c43 0xe7c4824627847e 0x9c403f865d04ee 0x564291822a8c5f)))) (q (q (q (w 0x1e3407081dd0c32 0x18bc37782c9058e 0x285c21982fb1246 0x242070c27100fe) (w 0x15641de443394fe 0x139e15984e68a47 0x186635183ad0ef5 0x2d844c382af14ad)) (q (w 0x215c27989f5013e 0xb44048409f8b12 0x18cc1c9831085a3 0x13f420e83688623) (w 0x624048436986c6 0x15c451080908313 0x12dc0484393889a 0x187443686448c83))) (q (q (w 0xb1c1a58597086e 0x203c1f582c9166a 0x1f7427f848109fa 0xa9434f80030f5a) (w 0xc10d45978b12 0x165e15285970c3b 0x165c3ee84f30435 0x2422cbc2a50006)) (q (w 0xb0435345758aea 0x6b404845978b2e 0x4d414780308c8f 0x139c3a08833017e) (w 0xc62c4880f0ba2 0x4d615985d1183d 0xa3e2458b990919 0x24203cc0790121))))) (q (q (q (q (w 0x12c404842b39586 0x195e0b38bf08c93 0xe2c23086310529 0x62c048429582ca) (w 0x7360e680908317 0x2422efc5df0121 0x1c4048465d830a 0x12e625c809080e3)) (q (w 0x242330c1af0121 0x1594134418d831a 0x93413542698aae 0x70c0484673818a) (w 0x6a60d480908387 0x242065c0cb0bbd 0x2b2404845df9526 0x13cc17d809c8cf7))) (q (q (w 0x5407786e8813b 0x72404840ef87c6 0x2d7c13b88f88393 0xaac11f8ad90af2) (w 0x1ab655286b88d1b 0x87c11b86cb8cfa 0x15e4346855a8d9b 0x66c17a89688ab7)) (q (w 0x1a3606f8af9079a 0x14c422805b0395 0xa4c07584b480a7 0x302421c8269065e) (w 0x19dc14681af0ab6 0x1b8c3bb805311c6 0x22b42b2846f0e86 0x12c4366868d0d32)))) (q (q (q (w 0x1d8c17187730a0e 0x160c0d38aa880a7 0x13a4504834f069a 0x1a64456856300a6) (w 0x10c43b186cd0d1a 0x12c4283842f167e 0x2e4433e4053881e 0x28244e28397127a)) (q (w 0x1dcc269860d094a 0x167c0f582f51596 0xd6c2448c871442 0x26f42aa85870b26) (w 0xa9415582a71346 0x543be87430eee 0x14c258884d161e 0x1efc34c86e30a0e))) (q (q (w 0x1cbc3df8699095e 0xbd40cd8afe834f 0x6be06f84890916 0x9fc134c2f50d1d) (w 0x6bc4de82a51626 0x207a171c50701be 0x33c0fd435b8a72 0xa943b982c706b6)) (q (w 0x155c2b289bd089a 0x1a64283846f0e86 0xe5e258805305c6 0x9e40c2823d08bd) (w 0x31416d4279903e 0x15540c2859d0956 0x28843b985790ac2 0x9e415289a30aaa))))))) (q (q (q (q (q (q (w 0x2bb40cd884d03d2 0xe5c244803d0916 0x69c3b182e30d32 0x141c371877700a6) (w 0xf600a872f0962 0x2b2c2db853d075d 0x7f42838425053a 0x141c452803d0962)) (q (w 0x14e01e86710aba 0x19c42ae85071149 0x2dd41e640c5807a 0x14c3b180c5081e) (w 0x6b440087b305ea 0x24428384b1007a 0xcdc1b5849a807b 0x1b6a029c54b110a))) (q (q (w 0x10c1648195040e 0x2ec08c8113059a 0x6160148c70818b 0x69e1df81958a56) (w 0x6b624e84a70f21 0x7f65e48bc50d31 0x1ae40ac84330cf9 0x1fc4048427981e6)) (q (w 0x9e60678278853b 0x5741388c3f0121 0x9e613c80cf02ca 0xa721cbc0790239) (w 0x16c4048429d8492 0x6ae0d58090884b 0xa82219c91f0121 0x9e40fe40af815e)))) (q (q (q (w 0x10e62d3880884f3 0x1422255c1c70121 0x10e616c84390c82 0x19e40488a95063d) (w 0x142424689fb05ea 0x5d44cc82e105be 0x1424324869505b2 0x7a257c2d917c2)) (q (w 0x187c02e45399166 0x8ac30b860f0a7b 0x68c0b1859b059a 0x2bac0f982cf0c86) (w 0x1124180898109ba 0x193433382e113f6 0xb645f084af0d2a 0x24423f850883e7))) (q (q (w 0x197c0f986f908ff 0x12ec04841f385b2 0xb640f9800a895f 0x12ee00582d883e7) (w 0x105c4c684611381 0xa2c36944618b12 0x5d40bb80d501be 0x112418081e282ef)) (q (w 0x17c0e384b10cce 0x11840bb830f022e 0x87c0f8820709ba 0x2d541d6887b054a) (w 0x190c0d1850902c6 0x5d44cc82e1059e 0x1a5425d864d05b2 0x199a0bac09103e6))))) (q (q (q (q (w 0x193424181778932 0x540bb41a38926 0x1b4a0bbc1750c9a 0x2f6c0488543172a) (w 0x124c0d181770eba 0xb640f984bb02ea 0x14e434a41758d2a 0x68e203839082ef)) (q (w 0x15c425b88cd08c9 0x14240bb81a30122 0x5d416c899905be 0x5d616c800b0d2a) (w 0x29aa055c3350155 0x125461a4177802a 0x71e19a81d88347 0x19420ecc33503e9))) (q (q (w 0xcfc21541f38986 0xa2e2c9842c83eb 0x206216cc0151345 0x130c4d84391898a) (w 0x10b600a867e8857 0x25a07ec4fb01f9 0x16245b84097892e 0xbfe17f836888c3)) (q (w 0xb921b4c4d90a4d 0x7c426742e5893e 0x8ce119809083e3 0x24211ac2350121) (w 0x12b40484187830e 0x8de11b8090895b 0x242117c22f0121 0x1dc048422d845a)))) (q (q (q (w 0x1d603a809080ef 0x242037c06f0121 0x63c04841a5834a 0x7060e08090831f) (w 0x2420ddc1bb0121 0x72c04841c5838a 0x72e26286e68123 0x11a2258c42f137d)) (q (w 0x176a25bc33f031a 0x191c24644bb8ad6 0xf6627f83d8891b 0x133e320857108d1) (w 0x20cc26cc40d0b05 0xcbc16e817b02ea 0x213a27dc1730672 0x149e28484ff895e))) (q (q (w 0x78443a45438eba 0x7860b982dd02ea 0x18cc05882a30b21 0xfec20184fd077a) (w 0x78428c88751546 0x1a543278163149e 0x22a432f85430b8a 0x5ec0ba8643059e)) (q (w 0xccc19c85bb05ba 0x12bc2b68173065e 0x24d20b9c5090eba 0x11bc25e865f1036) (w 0x101c2e9830283c3 0x5fc0be8185014a 0xc02181c8330e82 0x162c1f087ef07a6)))))) (q (q (q (q (q (w 0x24142a988f30cbe 0x11245058643059e 0x101c0ee4301893e 0xc02053c0a710fa) (w 0x5f432182cf0606 0x20cc0bf80a70162 0x112411f83290e82 0x11e2053c10b093e)) (q (w 0x78433280a7041e 0x13642248695093e 0xce419782dd02ea 0x5ec26982e882ff) (w 0x15c432084cf08c6 0x77616f81750a12 0x14240bf89310ccd 0x197a0f0c2db05be))) (q (q (w 0x29c3328a2d097a 0x5fc327858907b2 0x193425286670892 0xeac00f40a783ba) (w 0x29c32481e10c9e 0x1a540ee864d0a12 0x92425f401f8476 0xcbc19c84d8814f)) (q (w 0x5d400f800b05ba 0x190425b401f8216 0xb740ba84ca82ff 0x1d740058339065e) (w 0x26da005c10b003e 0x122200fc6470c92 0x1424283848305b6 0x22a20bac64f05be)))) (q (q (q (w 0x191c14441dd895e 0x2c29c866883c3 0x14243248174841f 0x83e107869482eb) (w 0x193a11dc40308b9 0x14242578a871616 0x2c334820f04de 0x5cc1cd42db8d2a)) (q (w 0xb7419c85690272 0x92429385c5038e 0xb7c28482db0cca 0x1d74137800b0cd2) (w 0x11fc32f4139841e 0x31da09cc75d0272 0x834029417392de 0x14e13d827f048a))) (q (q (w 0x11141b0861f0535 0x58c64c82cf087e 0x71e00586690d2a 0x25c1ce816f0cc5) (w 0x91644482fb03c6 0xab419b898f00a5 0x192425540538b12 0x71a13dc2370c8e)) (q (w 0x31213fc077071e 0x71a062c0bb1772 0xa2445e82cf8356 0x31216dc56d179a) (w 0x8dc05042dd82aa 0xb0c289842c8143 0xb7e320853e8587 0x106421a80b90fdd))))) (q (q (q (q (w 0x7a205cc5890806 0x119a180c235045e 0x236a181c4e505d6 0xa22194c6831702) (w 0x2262197c1ab16ee 0x153406f85cf08e6 0x113425684648673 0xbec47f43618ae2)) (q (w 0xa942b287ae8737 0x2fdc06a8289050e 0xa40c143d98c8e 0x9045a0825b085b) (w 0x28da22ec5f90c12 0x452231c3a50ea6 0x26aa023c0470096 0x12e3b9877b177e))) (q (q (w 0x45607b80ed038d 0x3ae07880eb038d 0x22a2078c4b90975 0x3ec23144738972) (w 0x11e60768ba088c7 0x134223fc18b0b69 0x8dc0e6448380ee 0x11340c787f48913)) (q (w 0x66c4e344bb895a 0x13cc19d8805081e 0x12f660481268677 0x2bc4048824f0601) (w 0x1fdc4d483188997 0x133e17883b88633 0x12f2268c18d04d5 0x28da25eca2302ce)))) (q (q (q (w 0xe9450144d98dba 0x9fe323827e89cb 0xcd4007824d09a1 0xa1c0cd8924801f) (w 0x1dc34a80ed04a2 0x543ba849900e2 0x12f4440867c89a3 0x54c0d58289054a)) (q (w 0x134409181251812 0x12bc3bd867b0ee6 0x6d225ec0f3090a 0x316400a87750932) (w 0x13462578484836b 0x4e20dac1b50ef6 0x48c4e480710752 0x1d0439745098906))) (q (q (w 0x6d428444bd897a 0x6d62b685770ee6 0x6d4284c4b90909 0x12f625e80b1036b) (w 0x6d625e80cf0369 0xa24143826d0121 0x12f60d281e884db 0x1d24401824f0512)) (q (w 0x149e11a81cc8a33 0x1f4412881ab0271 0xf940da45398fa6 0x3dc0768138836b) (w 0x4e60c685b481ef 0x10ae3a181bd0855 0xa341908301147d 0xaf427888eb008a)))))))) (q (q (q (q (q (q (q (w 0x162449a8923131e 0x564215404585f6 0x2cd426980450622 0x9c42d285c70dc6) (w 0xbfc4b3832b0c0e 0x27c3bd82fb078a 0x1160da87770e86 0xf1402286450b41)) (q (w 0xbfc2c482fb12ce 0xb92022c7770e86 0x1cbc15683370902 0x6d43be8589008a) (w 0x1160da877d093e 0x191c3a18b1f0435 0xc9204fc0450eea 0x1c403b81c701da))) (q (q (w 0x1ddc01886b8851b 0xc6228809f0e5e 0x12dc3398aed0871 0x113425684bb031a) (w 0xc419b84f10ae2 0x1cbc02287750b12 0x13741c84031813e 0xcdc0e98b4b07da)) (q (w 0x118424d41d38b12 0x1624240833707da 0x106c20e81d3055a 0x1cbc01887730fbe) (w 0x1d0c2c48045013e 0x19f406a83968063 0xb1c0a9815912e6 0x9c42f940458592)))) (q (q (q (w 0x11204fc0310216 0x1ae404f872f0556 0xd6c56a4045819e 0x14ac163878d142e) (w 0x24204fc2ab047e 0x14620acc6470c92 0x6240c781ab13d6 0x1dcc32081cd0122)) (q (w 0x1e40ac87750d92 0x88c110877b0cfa 0x1b8c10f8209040a 0x71c03b811c831f) (w 0x6ac11e8251153a 0xa9407982890fa6 0x63c16682c702a6 0x1d0c022809f0e5e))) (q (q (w 0xc43bf81b50efa 0xb401587e6808b 0xf2c1b283c88057 0x63e62d851a813f) (w 0x1e9c22e836b0845 0xc43bb8917126a 0x7c3ba41d3808a 0x14742b2824903a6)) (q (w 0x1dca00fc0310efe 0x302449a81d305a2 0xa1c32381ab0eea 0x14640f5851d003e) (w 0x7e37180310efe 0x192428386471581 0xc43e8877e83a7 0x23b400f420581aa))))) (q (q (q (q (w 0x1dd417d82050336 0xc43bf80d503a6 0x191c1cd8774803f 0xd0c4b542098336) (w 0x19640f5860f0c12 0xdac0c78503075e 0x241448084f1073a 0x11e20c7c2fb11b2)) (q (w 0x74c33b87b300ee 0x1dd4324850702b2 0x1d0c00f8209031e 0x147402287770dc6) (w 0x2f4a00fc0310efe 0xa34048418f8c8e 0x1df400f8493031e 0x1de43b9401f836a))) (q (q (w 0x1df424f84a50eea 0x63e018877f036a 0x14ec1a4860503c5 0x70c02f8321063e) (w 0x71a0e9c2fb02f6 0x1c403b81c10ce6 0xb24139862e8383 0x62c4f9811d02a6)) (q (w 0xb9c26f81c10386 0x2bac37280cf066a 0x24d450581d31066 0x19243b987750892) (w 0xc43bb87430c82 0x63c00f872f0a3a 0x2ba0c7c1b50efa 0x934243865d0236)))) (q (q (q (w 0x71c41983a9001e 0x1c403b817b1812 0x1cbc0c78091038a 0xcd433940af803e) (w 0x1c403b81bb038e 0x1dcc49a87748237 0x12ca0c7c6410c92 0xb6427d813b0752)) (q (w 0x27cc49a87750cc2 0xaec0c687730316 0x66c2f886e30cba 0x1dfc0bd8833019e) (w 0x62c4f9811d0062 0x7340bd8833019e 0x11b411286ac8277 0x8fc44c857901c6))) (q (q (w 0x4ec03c811b0cfa 0x66c4cf87770e86 0x1cbc057819b031e 0x87c365401f803e) (w 0xb1a00fc01f046e 0x136c5a0883303aa 0x12b446f40af85d2 0xbd43ba80e38c8e)) (q (w 0x1dec29083691242 0x18ac0578525003e 0x1cbc2a784db06da 0x20cc12c82e91682) (w 0x1dec02280310eee 0x151c2cf40af803e 0xbec48b8abf0a42 0x12b40cd87750412)))))) (q (q (q (q (q (w 0x1cbc0e681c30926 0x8a433e8079043e 0x4f208dc01f0ef6 0x60c2fb80990a56) (w 0x46c11f87410052 0x1d0c0f6845d0c02 0x2bc0bd80450eee 0x4dc35c411b8ee6)) (q (w 0x8fc3a080290bc6 0x1dcc05780450eee 0x46c166801f0ef6 0x191c4ba85be815f) (w 0xa1414481d70ac2 0x2bc39780f30a32 0x1b8c08d82c7054a 0x7c2e580310efe))) (q (q (w 0x1b40dc40af836a 0x12b40e0867d0386 0x7fc35c8465037e 0x2419f81d703ee) (w 0x260c6826507de 0x8640e181c10389 0xaec0f485bd042a 0x16741f781db0012)) (q (w 0x1dfc371818d0ab2 0x7c2e5877b0062 0x2bc19f80cf036a 0xfec29140098ee6) (w 0x12c2d1817b05c2 0x135425084511026 0x2406783350ef6 0xc60da877d003e)))) (q (q (q (w 0x15e431280e116bd 0xb453980310a82 0x204c025854b0a92 0x42c3bb874311ee) (w 0x12845a58451008a 0x7c3bd800909aa 0x812025c1b50efa 0x68c04f87750c8e)) (q (w 0xd1c2a4858b0fde 0x26ac2d1859f0c4a 0x1143bb87430062 0x2426a84a11696) (w 0x6d43be801f0ef6 0x27e2004c04b0e5e 0x9b40e4401f80de 0x11603a84888063))) (q (q (w 0x1b6a025c2af09e9 0x842002c005016a 0x16ac3e287d70266 0x1b62c4844911d6) (w 0x2be26f817d08b1 0x2962070c41718c5 0x6a4285411b81aa 0x63423341338c92)) (q (w 0x14ec12241378c82 0xbe450589c50642 0x4ee224849f05f6 0x1aa43e286d9012d) (w 0x7a40c4887e812f 0x15542ca83d10a26 0x5e42df83b30b82 0x4c0e3413d889a))))) (q (q (q (q (w 0x83a009c01d0032 0x94400cc07100ee 0x5e60c5826a803b 0x63e0d5806f0385) (w 0x1d8a0dac5770b95 0x41c2af41bb8012 0x6fe0da842f0582 0x194a0e9cbcb0655)) (q (w 0x1a420ffc1830bf6 0x170a102c16304f2 0x15741af82bb0a62 0x10bc25b81370322) (w 0x283c3f741378c82 0x14f415385d507ee 0x285c1648231033e 0x1d044198029047e))) (q (q (w 0x10f44974191893e 0x18c416682c90413 0x183c612845c841f 0x14f4103822b0c2e) (w 0x58c5aa82cd0462 0x7fe0ff84c88423 0x18543a6815f0455 0x86610681a0842b)) (q (w 0x24e401280230fcd 0x1abc08940238056 0x21da012c27100fe 0x2d02015cbf503e6) (w 0x7542c6822183fe 0x8ac1c5802b017a 0xb24103845d0c2e 0xae0b18231075a)))) (q (q (q (w 0x896118843714e1 0x12a2114c6150455 0xa411f83bb044a 0x149a112c7411066) (w 0x84c0e1422b8cba 0x6ec34c42458502 0x3ec13f803084db 0x12b422682170c8e)) (q (w 0x241c02c8030842f 0x113425688df051e 0x1ecc47840598c8e 0xc040ac42738c8e) (w 0xa0c07682b90032 0x192432387b31582 0x129c35141598a0e 0x4cc2ae89da8503))) (q (q (w 0x8bc0d48090851b 0x2642f340918c92 0x26601480c1034e 0x2d045fa84d50859) (w 0x88c2ff836d1696 0x58c1d6812b0462 0x8be31380988257 0x174a0bec22502fa)) (q (w 0x9ca147c603103a 0x1d02139c6490a0e 0x5f60d9883302fa 0xdac282861b13b1) (w 0xb1e1aa8aae8573 0x75c15f8bbd1185 0x76e0ed81e8857f 0x20ca172c24b0bc9))))))) (q (w 0x21744df41a7834e 0x219a173c2f5062a 0x9dc63342e980d2 0x87213bc47d0d72) (w 0x69c3a0421d871a 0x1a8c0fe821c834f 0x1d6c188c7bf05f3 0x62b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,548888),(2,262463237560086321247002189828),(4,10268442711),(5,84122438516868),(7,118757189115956),(9,14631420108),(10,2040039),(12,84122438541365),(14,824257148368265269),(15,792721505079361671),(17,4169432588349610565637),(18,14646962521644095184916),(21,311994743734025195810571329561),(23,62871780490838325389951121),(24,1044935730005196936),(25,69822679785501),(27,62870636617056572025143429),(28,17047003262),(29,972885831676248197),(30,140203907670112),(34,1085495064552153221),(35,39034340671495),(37,8523669551),(40,104465886683271),(41,4685977453962363068438),(42,15436669071),(44,1148544913942167735),(46,53332622925856),(48,18611342091828325549418534994167611396),(53,31435871731116694447521808),(54,21103644626026188297274718012517597228),(55,9731907719),(56,10268778631),(57,65288746488181016082129009),(58,9731907717),(59,10268778629),(60,10268844169),(62,11953958589105315053572),(63,1491011),(68,30238717452295),(72,132506654728328),(74,16644776003),(75,171522419773481582771305854493759403147308),(76,2150071607411289046789551531663378),(77,71636529450414700315607172),(78,6752080350259759079511),(79,47834259382294),(80,8892253969422276984968),(81,33853833942710259699515408),(83,103366375186484),(84,127008962437172),(85,103365100068916),(86,8892375604550803234868),(87,468429893160837165),(92,172882219891470140211303916798662465241132),(97,14647178713120188342281),(98,3911007010341037252633),(100,10000425012),(101,103364361756724),(103,10268876852),(104,10000310324),(105,83572884037685),(112,4685936918815997894663),(113,127008962560183),(114,1080933736537448515),(115,1744450652739608897723787269685252),(116,212945636025596113150353244169),(117,10268893316),(119,136903627317395),(120,136904567349401),(123,824242854582845560),(126,38387564236884622717763642),(132,1080982120351064196),(138,100615582834820),(141,855784538071293972),(143,4686017986907825692697),(148,698108521925025804),(149,34156065550753897650757657),(153,132506655146159),(154,14905541226988338339893),(155,77077913362518663213891636),(156,125906363555892),(157,2555883225403340968844075859361817),(158,5192928280498972679056069500715198),(161,53330743394333),(166,9408839372927153684625),(172,77077913371508268000813109),(173,6509797393),(175,1677885457),(180,262473514794756239832709087236),(181,138003474841748),(182,819717261367189558),(183,1012666085185398941849200246788),(184,52780249554969),(185,314473646348532921974772826128),(186,1040411787265081470),(187,136904097587406),(188,1098976175546474548),(190,32040297792475706180411416),(191,1085493419445878836),(192,120960708714548),(193,1315106069726666756),(194,1365185175439756402694),(195,11611185285),(196,15369347237),(197,11074052148),(198,15369281588),(199,824255499839086727),(200,299613529841747978834315485216),(201,314470926044037348120746016800),(202,153521189556928375632842383381),(203,6778749005),(204,148380394030805228115620728096892842852358),(206,468430989786751023),(207,6510190624),(208,32038674285319895036256262),(209,508963389520404559),(210,12282355879),(211,279253417023733784),(212,15503581351),(213,12282290311),(214,136354877808745),(215,71939646596776401702412313),(216,17614238560737193540154000016945651734),(217,436896996302168093),(218,17248944249),(219,18777495616069006712216622129597571104),(220,1035927981531652230),(221,14362550368),(222,7315234848),(223,1148549860804714617),(224,1099006412451815476),(225,96768164659336),(226,127555161342116),(227,9798992004),(228,127554490237064),(229,171520924371698959144977180292695021789202),(230,127555161325704),(231,3689646084756466712582),(232,1148544363515281623),(233,279806488733480985624857493553),(234,38085074311363111413989420),(236,120960775659572),(237,631423172849414605485731233844),(238,16712081623),(239,51682885623830),(240,127006345191574),(241,2555860939762476901350322098241602),(242,314468810313168049529332154397),(243,131948576833633),(244,102266259734690),(248,2211045120312826832450082897870897),(249,33853944789819433645621292),(250,8560320682279046381620),(253,1098983324385443892),(254,1245217),(255,4501510012121930571780),(256,4169432591650964299855),(258,684600473298567201),(260,1000287592114184734565871312945),(261,17614360195764928077464281604348329988),(263,17614380564842425028692163831777386528),(264,18611342133929470887943071291601526800),(265,105016045478050),(266,67300037138856100797816655916575170566),(267,1040457422433869977),(268,33551602465288054177587206),(269,69825834008638),(270,684609272277106712),(272,36876370019311102655299588),(274,262473515053051177715342999576),(275,4169459613795531243565),(276,14315177831297999798288),(277,1085495065156059188),(278,11879702673),(279,2150187974379776855266178871001109),(280,3557138464),(281,11879686289),(282,16174686381),(283,16174686353),(284,572019281861812253),(285,6510190637),(290,57733181580107307937882248),(292,12282388532),(293,12550823988),(294,12013690932),(298,29138736037893),(299,125906027847732),(304,1031441972680376372),(305,999917328870719671),(306,103365100077108),(307,1098981675118133300),(308,9408924972660919164967),(309,1098976176620339252),(310,14362083352),(311,16712114228),(313,1148550411634532535),(314,6510067741),(315,1260141845572805990214271952231966728412930054),(316,12281348129),(317,8892371075658247446664),(319,8523364136589280223366),(320,1080947481573662744),(325,1148550412037218494),(326,1148550411634589871),(327,119989651124392437494104068),(328,1010191112170163814090788061216),(330,4685950429614276362257),(331,12818030617),(332,81922609283096),(333,3579082730948629381152),(334,118209782014004),(335,1548341),(337,1787965337627672585),(345,130857387729079),(346,12818587673),(347,125351037247582),(348,38085258954464577559642158),(349,140200551743650),(350,88859885128368867582066694),(351,77078245372369198998896790),(353,1148549861878775983),(354,4685981958661636489263),(355,131957301747901),(359,100616522317956),(360,125906363514932),(364,1148555359436914878),(365,9224493537627877851268),(366,477417847941996569),(367,8892402629997059768496),(369,631422266376505425373113540633),(370,9003029041897000099892),(371,8191322687181911490585),(372,277318517883936931956115259401),(375,100062068457526),(377,1121518367771648162),(379,95043827664779391332100698072559374079113342229004332),(380,131951596675096),(382,26296165952681512649531396),(383,69825901289551),(384,132503634845858),(385,1085495068914720932),(386,98531291680774055686422596),(388,999917328870793351),(389,819724957680066614),(391,53332421566486),(392,1148549860804010008),(394,77077876405961973499174966),(396,534855082268683806469490794558),(398,8560320693825529217076),(401,8523368657784918974599),(404,74958714018894321853972505),(405,15053020595190753755202),(407,9150440845103512715384),(408,53332153065504),(409,932334193106534532),(410,2007092),(412,3800475183379724541977),(413,534855083486272505822936105063),(414,125908712800453),(415,16443547700),(416,1085494519158989007),(417,57180846399558),(418,67076719624269),(424,1098981675453677620),(425,1098997070428741780),(427,4685977456161453523006),(428,391830761713639443),(432,129757876101284),(433,8523489359),(435,65799361959462409428094531511872159810),(438,1842030525603495980),(439,4706091021030211195165984676044825),(440,9408965495159814340742),(441,140204444410062),(442,1085494519158644788),(443,110621398517234025747955790),(444,4868370109736605151514842136494226),(445,69825498374169),(448,67625804152854),(451,508960090381574231),(452,8523653165),(453,53331481591825),(455,118209782268051),(456,277332120254960645426268094510),(457,132506655170733),(460,126451958226972),(464,1035927981531652233),(465,1751949738842415122),(467,1098978924459884596),(469,8523620381),(470,6509953049),(471,140200551833772),(474,139654688800983),(475,1121496923536261172),(476,118210654576692),(479,34088551882774),(482,69825968316486),(483,544997684701659233),(487,572015433302425625),(489,972858890151043109),(490,1098976177224319028),(492,1040432127760121943),(493,62128916766745),(500,53327991848977),(502,8523751479),(503,124805576818740),(504,53332421533776),(506,1126026915805282482),(511,436899197472735261),(517,67294743390343628106073905321132367893),(527,69826370789398),(528,38085000704551694606196761),(530,1098978924325543988),(531,81922609283100),(537,12752183431),(542,468429893160804397),(549,213861857525859),(551,15436906723),(555,77077212210552893074104390),(557,1031445275376517253),(558,14499618278475347378220),(559,97867541979188),(560,1040431),(561,8486475169636157939865),(565,2576138398512259912545276376047660),(566,30225580699301730022735878),(568,69825498636335),(569,16711983319),(570,4095641094161963606038),(575,100615582687284),(576,8187789357),(577,118757524684933),(578,16712007833),(579,12617670708),(580,1085495064552153224),(582,1044962122311188663),(583,1182071540700742911100902374766373612128714758),(584,896320791733747847),(596,232759023551595153349777989636),(597,1044931881714614408),(598,15638257893),(599,16712081641),(600,140202162569366),(602,84672462872628),(603,1044961022799544372),(604,16712016101),(605,15504023685),(606,837770147548946594),(607,103366039642164),(608,53332153065494),(611,66527634972742),(613,596757224566015142690764824712),(614,1787980734951243780),(615,1031442522436575284),(616,16712081561),(619,14499438108649850052614),(620,65289927034751441219412069),(624,3959873568),(625,67294743415103637411727715431889600544),(626,1035946675980648582),(627,572024226576769071),(629,1026904285508280344),(630,131957302001868),(631,131957301805228),(635,684616968858951704),(639,17181909233),(640,13503521126143398363182),(641,13503584177088541343790),(644,16711983257),(647,77380661380303427791585442),(651,1080995317645164718),(652,1148518521837469846),(655,69825498374173),(661,34088551882759),(662,896305396288897076),(665,30239724142614),(668,1148518520360829048),(670,6510305312),(672,32040260759357278010900486),(695,990907379896852532),(697,67626139557933),(698,125906699345972),(701,140754200231988),(702,247727118711201797),(703,117656267792470),(704,684630166488514613),(706,83571407331352),(711,69825498669118),(712,53327991832584),(715,105015642619928),(716,100616455241780),(717,468430992873742368),(726,69825431265305),(727,963853888912793621),(729,88255422209552704338296836),(730,100616321048628),(742,1751936540138848260),(743,391858252256043033),(744,69822679785517),(745,1787965337157812228),(746,32040223852359431087235076),(747,1751958533056086060),(748,1823994134176776196),(750,117658012811350),(751,140204444647665),(752,77077802691065268636467366),(756,88859885128365020432351286),(757,19949194611137382822494212),(758,9408956492909435781240),(759,3350805),(760,140204578078772),(762,2150165698411241830523476963065885),(769,3252519),(771,3350823),(773,14352044320389790793794),(774,1783483730447679532),(776,1819512527466643500),(777,1548463),(780,131951596798000),(782,69825833975832),(784,2068969206398035638029838209662980),(785,968358042658701408),(787,32040297603305829394718739),(788,3318085),(790,3318087),(792,14942340130748496445506),(793,14610298737421724516418),(794,1824007332880343058),(795,1787978535861379090),(796,2292174748450272568144940115353606),(797,17614380562366242903174474958121779266),(798,9372026922630763511837),(799,69821203193877),(800,16175145189),(802,262472305979671133941301526556),(803,15503646887),(804,16175145191),(805,468430990793498671),(810,5172564151739347282571593406758982),(811,8191286718313780134033),(814,11611185204),(816,15503515783),(821,1080989269256577110),(823,136903963369620),(825,1098968479300739124),(827,9408924972660920205478),(829,16711983320),(836,5839020087),(837,34156065550753897650774045),(841,136904097587350),(848,1819524075560099884),(853,47832446869511),(858,12818587677),(864,7181320242),(871,1002751381126467643290396286982),(875,1044962119425319062),(880,7584129041),(886,15944596504596),(887,391851654649405462),(888,17614238573116594006839822205619388460),(889,57181383041069),(890,6510215197),(891,1810639),(895,55314923860273309646831703),(898,1117012568181407864),(904,1148550411634647238),(908,14647012049694654382098),(911,59926940852244),(912,69822545502228),(914,6174646341),(928,3691421716),(934,14942159953224739758086),(936,53332622827552),(941,819717261098401817),(942,1116972980930379896),(944,1144039658134380649),(949,15089733919008555704326),(956,1148550411634647206),(971,51131451678741),(975,2150175606465101769137225524953132),(980,70126220757660545743331415),(981,468430990793367584),(982,8523595838),(985,1071984270166614182),(986,391843406298685460),(991,17114521753),(993,30240126771225),(994,495453140528439366),(996,311992929939422362203222278210),(997,7674638256168252850309),(1000,140200014823574),(1001,140200014921878),(1006,8523726910),(1008,69825498636343),(1015,262470492037476332793191841836),(1023,8855464059666629992472),(1029,8188076061),(1030,7584129116),(1031,1040476),(1033,62129387118628),(1039,34088551882790),(1041,1026920778719633462),(1044,454892702778236933),(1048,8560329651539981819929),(1049,3691421732),(1050,9445881505701738938530),(1054,8523710556),(1055,73752887693693471329730708),(1057,62128917299232),(1059,62128917282848),(1060,62128917282841),(1062,140203706269883),(1064,1148555905367113890),(1065,423386198426705945),(1067,8188207149),(1071,114905475416096),(1074,122060220588185),(1077,1143993478645817425),(1080,572024229395554366),(1081,6510313489),(1082,572010485164728352),(1083,7248191508),(1084,508963939007643716),(1086,753747),(1091,122406174350330066272141318),(1092,56630687506451),(1094,69826572492892),(1096,140203706245310),(1097,81915763957782),(1098,29139205824517),(1100,30240126844950),(1101,572019281593294873),(1104,391851654179504153),(1106,1148555359906676919),(1108,16712007895),(1111,7583563793),(1112,1564704),(1113,53329870954521),(1114,6174449684),(1116,819708462119690265),(1118,1126034062429315219),(1124,62128916791325),(1125,7584096285),(1126,1941596),(1128,391843406097358868),(1130,3221463065),(1132,4058752127208035762198),(1134,262470492037476332792990400529),(1141,314470321470415540720478142508),(1147,8188207205),(1149,12818833502),(1152,56631157776406),(1154,56630687973398),(1155,1044962122310688903),(1168,495453140528414807),(1169,60480052568151),(1174,140200014921881),(1175,1819512527802261548),(1178,56631627538470),(1181,17181909207),(1182,14647012062339038109700),(1186,572010485097168925),(1192,131956831363177),(1199,107),(1200,8523751525),(1203,69825901322327),(1205,753723),(1206,1117010915222388856),(1211,468430992672219143),(1214,468430992672809039),(1218,8523595835),(1219,8523726907),(1220,468430992873545735),(1221,1098999269787467924),(1222,572024229395554336),(1223,8188108845),(1224,8523309088),(1225,4501496501875354517541),(1226,4021845122763840700453),(1227,19949194611138482535448580),(1232,5839020054),(1234,8523538499),(1235,968378385771675814),(1239,14832844997),(1246,1148548762098712766),(1248,2576128491365168170659189658861612),(1252,9003038047446651535492),(1254,572013784035155990),(1255,131956697145449),(1256,53332622442525),(1259,122408425186410819356295234),(1264,508963939276161072),(1266,53332622442513),(1270,549710364953614057675222622216),(1277,468427692124086289),(1278,468427692862636064),(1280,47830903496711),(1285,57181383442509),(1288,3837386691975785865248),(1291,56628540227631),(1295,3020161041),(1297,118757524643975),(1299,1153061707239055513),(1302,6752080354657738432599),(1312,269902968640626434001976442908),(1317,2150168177918503742550628370685956),(1318,508963937195335697),(1319,53332421566496),(1320,62128917159968),(1321,6174384160),(1322,3020103697),(1323,2576128491667288936085707345477676),(1326,8523374642),(1327,1121517267991543941),(1328,3579060193707361017881),(1329,53327991848980),(1332,67074706038837),(1334,66528037576771),(1336,50581092057133),(1338,572019281996030039),(1340,17593863929873),(1341,972895731106570390),(1342,544991085618315332),(1344,8523276320),(1351,999919528296767623),(1355,1040453574143393927),(1360,4160987161),(1361,69826371133527),(1363,6979870728),(1365,69822679785494),(1366,572004985123282969),(1367,131957301805245),(1369,119305065381912),(1371,30830043577577798159613956),(1375,88859885128367218314625047),(1382,262470492037476332790507159556),(1383,6510329885),(1388,55528894382125),(1389,8560329705974398238855),(1391,119687567288493311217205314),(1393,6174449700),(1395,391847256133115929),(1399,3173137247392655155220),(1402,508963388580823108),(1404,423386197419933721),(1409,7896134314484615553175),(1411,7969961814378463568008),(1412,5192928275054083547768540738609174),(1414,88520953921552),(1417,391851654649405465),(1420,118478567708927282362368006),(1421,140200014823577),(1422,53330475089945),(1427,6752310062972779307028),(1431,126457663250599),(1434,1040492),(1438,495453140528382039),(1440,3959857188),(1442,572024229798355023),(1444,15089828501747556081668),(1445,884795),(1447,62126098341920),(1448,7583809581),(1449,508967238012370989),(1450,6510067737),(1451,14647106646730057334788),(1452,468422195371114503),(1454,391843405828792327),(1455,32040297616812779986280454),(1457,57180980633668),(1461,100615448461408),(1462,126450280357959),(1469,76775645027646455489609894),(1470,1819524076030214176),(1472,1116971880478351369),(1473,1116976830361927800),(1475,1148554259388268664),(1480,1677901841),(1481,1080982668093562992),(1491,16845250661),(1497,83021651173429),(1498,6510329873),(1499,596757225156310956348273868950),(1508,10201341985),(1513,126451958227040),(1514,1144014920800567422),(1515,1035927977974374454),(1516,125352446599264),(1519,1026904286045216792),(1521,1080963974248079414),(1529,436883251869720593),(1530,3959857172),(1533,468422194498838549),(1539,83569393778712),(1541,972861642219094161),(1544,56631157776435),(1546,56631157809239),(1549,122601385541654),(1552,1035911484024823841),(1553,53331481591837),(1558,103915392819347),(1561,1819516378978639904),(1564,10847153946333620658230),(1565,418865005472260125),(1566,279806488733480985624857468960),(1570,11953958589105986699334),(1574,125352446599196),(1575,1144040757646008425),(1577,1035911485299957784),(1579,11990775497364351410180),(1584,468412845562855429),(1586,2292174748450272568144940115337222),(1587,279806487847933661454094483462),(1588,33249297426088228964261943),(1589,279806488954787859766219816966),(1591,89160714310927763967721478),(1595,33853833920188962826453008),(1596,9664471073),(1600,62129185759261),(1603,9408884439714182652111),(1604,17593863946245),(1605,1148550411634647175),(1609,123314344747336098625716290),(1618,29139004497942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715289 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c49780050bb1 0x2d3c15285c109e2 0x210c207823f0592 0x18a4622422782c6) (w 0x1f2449784d506ca 0x13c40cf88570a52 0xa942df85c10b0e 0xfac207831516aa)) (q (w 0x1694424838d1086 0x79c0da807f0782 0xc56188816312a2 0xc9622284070d85) (w 0xeb429e81f10b3d 0x17042c384f10f8a 0x58c15282a70b7e 0xc941bf82e70592))) (q (q (w 0x1e3c39c842f033e 0x1fc1888163062a 0x7c64a881e7036a 0x27b4033893d18d5) (w 0xc464a8877b0eee 0x183418882e704ed 0x17042c384f110ae 0xe9415282a70b7e)) (q (w 0x1dec5a78777085e 0x1cbc03f87750112 0x1a640da82c912a2 0x1efc0fe81f10f7e) (w 0x7c61f08462836b 0x21e20dac1bf0369 0x1b0a13bc98b05c2 0xc563ab8311818a)))) (q (q (q (w 0x642192c0c50d71 0x1efc348869d03fa 0x26ba0c8c07f12be 0xf841dc818103a2) (w 0x7f40a18686866f 0x1fc0c883370693 0x6443df86988323 0x9c00282e88323)) (q (w 0xcde1bf89fd13da 0x2d2c22a89fb0421 0x754015819f1682 0x8c403f873317ae) (w 0x58c1668b55040e 0x2d404485d88423 0x8443a0857d125e 0x16940b18b550462))) (q (q (w 0x8464af807f0a3a 0x6d410881710e5d 0xbc409b41718322 0x2cbc02b83dc8423) (w 0x63432084aa80af 0x294c173809685e3 0x83c1fe896b088a 0x67c2d284491422)) (q (w 0x318204bc49f02c6 0x4644f6899705ce 0x71a107c3a5022e 0x2cbc02b84b101fe) (w 0x1aec11b821105e2 0x25a02bc3a50cda 0x25e0b181430d7e 0xe54047809b05bd))))) (q (q (q (q (w 0x1bdc33686bb08b6 0xc2442684270602 0x1a404b80570a1a 0x127c044820f00be) (w 0x50c358851d074a 0x50c35e816300fe 0x64403f81b502c6 0x414258405782e2)) (q (w 0x11dc09782f5038e 0x119427883f9088e 0x74414588910762 0x4dc108833d0b26) (w 0xcd41d2818d0c82 0x175c10a8610811f 0xa9c04787730de6 0x2354164819d054a))) (q (q (w 0x1dd428e80890d72 0x2f4c397807f0eee 0x17d2047c10b03fa 0x167c2d081bd0696) (w 0xa9415385c30b0e 0x1ae446a82c9033a 0x7f4286835d0eee 0x2f4c3ba872f011e)) (q (w 0x5c4085807f00ae 0x71a02bc1b50322 0x4600d8011002e 0x1cba00bc4250211) (w 0x22cc361401b9172 0x6344098772811f 0x324126826b02f6 0x14b413b4097866a)))) (q (q (q (w 0x26e008833505ea 0x50a082c16114f1 0x189c04c810982ba 0x1d04161883503d6) (w 0x1a6434f86911066 0x15dc2e5807f08de 0x23dc0e740998022 0x19c2c381d5000a)) (q (w 0x27b416c822300c6 0x58c15283ad0462 0x169439c838d16aa 0x6d404c807f074a) (w 0x89a002c7bf12be 0x172c01181630112 0x1fba011c95f0aee 0x14f40cf82a7066e))) (q (q (w 0x20cc5aa820703da 0xe94011861902c6 0x2e9c2ea402392be 0x8c002413785b2) (w 0x1efc0da809900fe 0xb2408683be800b 0x8c15281368047 0x2f4161883503d6)) (q (w 0x1dec39788330e82 0x1efc04c895f000a 0x442bb85cb036a 0x11940fc81c4800b) (w 0xfd412981e90312 0xc3428985b9038e 0x3540cd83dd0916 0x12ec1d283bf103e)))))) (q (q (q (q (q (w 0x44152844d0ae2 0x113464385cb027a 0x142498be3139e 0x1a42002c1b50aee) (w 0x66c2f0401b8036 0x3541df8899054a 0xe94288830707ba 0x160df80048133)) (q (w 0x43610f805f0385 0x1fc3df83490d31 0x14a411182b8826f 0x2124421838d0a5e) (w 0x15bc0ba413d82c6 0xf745b180ff05c2 0xfac1a5809b0f92 0x2124421813d07f6))) (q (q (w 0x1423785a50782 0x6d40f383a5152e 0x18e4633409b82c6 0x1cbc35c808901ff) (w 0x7f403f809b0eee 0x1dea04dc1370216 0x1fc04d86c30212 0x71c06880168137)) (q (w 0x191c14e838f0b32 0x198456d4017866a 0x164c1fa824d02ea 0x11346438469067a) (w 0x124c4e784bb031a 0x1419a80170136 0x161d285a5036a 0x8a200bc01100ad)))) (q (q (q (w 0xcdc3e4860b176a 0xeb429e819f040e 0xf04348816316aa 0x1fc28e83a50b4a) (w 0x1d0202bc00512be 0x26e4198109045e 0x2d44f682ab05d1 0x1d040b18b55075a)) (q (w 0xdf4002851d074a 0xc0400984e90a7e 0x4400281eb109a 0x4f615a8890826f) (w 0x2c4152816b05b1 0x26c09e81368287 0x1fc4af80570132 0x7ac3df864908de))) (q (q (w 0xa34283884d03d2 0x15e0088017000a 0x183409bc93d1131 0x71415582a70336) (w 0x1d040bd80290046 0x1ddc39786991066 0xc040f481eb00ae 0x19243df828d109a)) (q (w 0x1fc00280170a0e 0x4cc42840238022 0x4428382d9137a 0x586367888680af) (w 0x1fc0b5c1090d61 0x5d63df834882e3 0x1a45aa80a30759 0x42435f8089041e))))) (q (q (q (q (w 0x5d40f5851d02c6 0xa34283884d03d2 0x1fc0b88011000a 0x582011c023002e) (w 0x55449780698112 0x1ddc39786991542 0x7a40f580230d72 0x141c3df828d109a)) (q (w 0x4403f8005002e 0x1d040a18b548047 0x13a429f834f069a 0x257c04d813d0026) (w 0x11bc249807f0132 0xe4c41181eb0602 0xa34283884d03d2 0x4400b8023000a))) (q (q (w 0x21340f4839317b2 0x142838023051a 0x76a04cc011002e 0x1de422683750352) (w 0x4245ec409b8022 0x26419a809b189a 0xe9403f8023002e 0x195435e4017800a)) (q (w 0x2d2c01481ff08a6 0x7545a08bf50b1a 0xb3416482070462 0xb0413885a50212) (w 0x257c002851d02a6 0x15dc1eb809505ea 0xe941318055029e 0x882011c1070582)))) (q (q (q (w 0x115c32a81d50892 0xb2457780bd0462 0x8c3ba86990f56 0x15404a814f02a6) (w 0x41c13183d705ea 0xe942d285770582 0x257c43280050a3a 0x9cc1e0801704e2)) (q (w 0x314a011c017000a 0x16945e984a50056 0x257c43280050a3a 0x256011801704e2) (w 0x26f41528b550079 0x191c3bc848b17be 0x8c24980950a0e 0x1600b8865000a))) (q (q (w 0xe941d3852d07b9 0x5e2011c011066a 0x8c08081c701a2 0x1419a8249053a) (w 0xc1a44005802e 0x8e2f7862a802f 0x12005c0cd0015 0x33c1a94005885e)) (q (w 0xf619a83a507c2 0x6204ac9d71085 0x192432384cb071e 0x264414a81728133) (w 0x4061d586b08147 0xa240f5824f0979 0x4404c413d850a 0x50e4f286828133))))))) (q (q (q (q (q (q (w 0x13920b0c145160d 0x1a12069c58101a6 0x269a0bac7a3115e 0x101c3624179856a) (w 0xbcc21783b48313 0x7740c483fb0022 0x4f435041898312 0xb2409ec011054a)) (q (w 0x19bc52f80d28323 0x34e00a83a507be 0x6761568bb30631 0x1dd20d4c3fb01a5) (w 0x1dcc1f1801509b2 0x1214257877b01e2 0x3c43df877e81e3 0xf8c1d28a5f0c46))) (q (q (w 0x3c60c483fb0352 0x1df2037c06f038d 0x1e92078c0f10312 0x22cc36241898f7e) (w 0x3a408c41a98d4a 0x3a605d81630dda 0x7a20d4c1a90ef9 0x4441a41b58022)) (q (w 0x73e008850e837f 0x2eda0edc0110665 0x4415d41e98022 0x83e008821283ff) (w 0x562109c01105e5 0x4412241598022 0x87e0088300842b 0xafa110c0110a31)))) (q (q (q (w 0x4410842278022 0x84606380188023 0x39a114c3ab0d89 0x2fe11f80b7017e) (w 0x1df40d482290311 0x6261d587a481cf 0x1e02114c3df01cd 0x5da117c49d0946)) (q (w 0x5de21782130dee 0x19ec407880d0f11 0x84c40787a28427 0x34c37b83728427) (w 0x3c4114821301ce 0x54c22040d381ce 0xf8c349840f024a 0x288c0ba421381ea))) (q (q (w 0xf8c00a80f509ca 0x21920bac0e701a6 0x5d20b0c1f102c2 0x84a0bac6c702ba) (w 0x147c3614213871a 0x5840ba82130e72 0x3bc00c801501e2 0x3be07380d307c6)) (q (w 0xcea078c49d0339 0x1274078872f01f6 0x3bc3ba877b0efe 0x39c06983e3002a) (w 0x29ea069c0d30f7e 0x34a077c1db01f2 0x732069c0e703ba 0x2d62073c1c50742))))) (q (q (q (q (w 0xcac05a876b0546 0x10dc2608adf0f6a 0x2b7a078c0df071a 0x3c207cc4370e32) (w 0x1b12078c4110806 0x7ac0df416187b6 0x103c20a82c30fde 0x18c3b5811282eb)) (q (w 0x293c26083210656 0x16420cec2fb02c6 0x2b7c19582a30ed6 0x6fe0b18a4f082a) (w 0xcac0d888951691 0x21d45a2840303b7 0x6fa109c1630b12 0x191c3d44229833e))) (q (q (w 0x12442ae8370848b 0xb0433b848b0f66 0x167a131c64704a7 0x9ce2c4880f1482) (w 0x1b1213bc64703d1 0x7401841898312 0x763248647050e 0x282005c0c70015)) (q (w 0x233410140318106 0x6d2041c081030e 0x52c382808d0262 0x31e0b38657029e) (w 0x1f2a017c395005d 0x12aa098c14710be 0x170c29a8537006e 0x4c40a681b9039e)))) (q (q (q (w 0xbc382859305b2 0xc404181ff018e 0x101c03c8167001a 0x1ec094400d846e) (w 0x7e045801f0292 0x6d438280850141 0x52c046812d025e 0x1e40b38657029e)) (q (w 0x2e0c00f81c71162 0x232c3d08237001a 0x1a0c0b3829f080e 0x6240d4840f02b6) (w 0x732006cacf02ba 0x22941bc82350a6a 0x93c2b08221144e 0x191c160828504a2))) (q (q (w 0x7e07987d1034a 0x21c06682ed007d 0x1dc0c3801f170e 0x3407985390442) (w 0x3636281890352 0x7e20a841111b9 0x1044203819711b9 0x2c093402f882a)) (q (w 0x343be40319446 0xde1968516801b 0x1b0c35e8a750d8d 0x1ee2bf8770807f) (w 0xfa041c0df1949 0x54069807b13a2 0x34c03d8417001a 0x5401f863d010b)))))) (q (q (q (q (q (w 0xf6c3d14087801a 0x1ec01f80850d4e 0x216006801501a6 0x30843518a750d4d) (w 0x1ec01f808502ae 0x1ee006801501a6 0x12743e1809d0e5d 0x1dfc3ba87630d72)) (q (w 0x34c03d826d0ef6 0x21a03dc00d002a 0x1774004803f02ba 0x3400a80d300f6) (w 0x17741ed8696807f 0xc203dc0d30eda 0x1a02018c07907ca 0x19ec5c98787005e))) (q (q (w 0x1a8c1f2815d0f2a 0x1fc4658acf14c2 0x1ce2017c00d00f6 0x1a8a017c02f1196) (w 0x14e203cc8cb1166 0x341f280f30906 0xbe0178079007e 0x1acc48080f10889)) (q (w 0x127406f838d0d7e 0x1e60b180150d7a 0x14e401082011599 0x67406a80d901ba) (w 0x1afc3598a4f14a2 0x5435e849d071a 0x34c35b80790d62 0x1e63618163001a)))) (q (q (q (w 0x7c58680310cd9 0x1a1c35f86b30806 0x7e1c688470886 0x7c0a9803118f1) (w 0xde4452401f8d0e 0x15841278251044e 0x103c49682c101e6 0x288c0054031802a)) (q (w 0x210c0a98c7900e6 0x7c358803107ca 0x1adc36180790d0e 0xfc00680d3005e) (w 0x12e401b84ec803f 0x15840e68203114a 0x8cc0c380750102 0x88429c87d303ae))) (q (q (w 0x57c06a867d002a 0x2ec207829f194a 0x1d8c35c80830e5e 0x3401f80d304da) (w 0x31bc2f4402f803e 0xbec3a18a0106b2 0x1dec00a8775093a 0x1d8c35c802f0106)) (q (w 0x7c00680d304da 0x7c13686b902aa 0x177434b401f81a6 0x6fc11d860c805f) (w 0x138405e80b50ba6 0x8fc3da8089142e 0x100c3cf403182c6 0x1adc3a080e8806f))))) (q (q (q (q (w 0x34c085873f0b5e 0x1ba01fc0d30ec6 0xc4429406f80ea 0x1e4c3ce877f05f6) (w 0x174109403180fe 0x1dac1484073882e 0x3427f801e80eb 0x54556873280f3)) (q (w 0x1cba03dc00d007e 0x1fc540873500e6 0x1cba039c07b007e 0xfc0398163155a) (w 0x1cc018873c80e7 0x3403c85c5002a 0xb6a018c03f003e 0xa142ec85610042))) (q (q (w 0x6c406a80d9027a 0x1745008403054a 0x1dd420b887516aa 0x8600a874b0f16) (w 0x73202ec11b0225 0x87c0da8187006a 0x93c0d282db077a 0xa1414485610ace)) (q (w 0x17405889cd01aa 0x21d45aa83fb054a 0xc4010856d095e 0x8601f800d003e) (w 0x64201acca50d71 0x464033805d8bb2 0x1cc05e805c80e7 0xd406a80d901ba)))) (q (q (q (w 0xfc01087430eee 0x42c0fe40218062 0xfa434240218042 0x158416d8035808a) (w 0xa9401c84af050a 0x843bf803116aa 0x3400f80790b8a 0xd601c8034808b)) (q (w 0x1dfc01a8bd50089 0x1e42e280310042 0xc600f800d095e 0x1a1201ac1630451) (w 0x1644082805f0912 0x10fc20180750072 0xc406c80dd006a 0x1dfc3ce8163149e))) (q (q (w 0x1e42e280210ebe 0xfc00f800d095e 0xc6106847a8043 0x12bc24284f70d4d) (w 0x84017800d003e 0x10d431d403581a6 0x1162b685de807f 0xd202ecb090ddd)) (q (w 0x36006801f008a 0x7e208841503c5 0x34069802104d9 0x115431b8366801b) (w 0x162420183fd132a 0x1fc11f880f166a 0x4da010c83304e2 0x9c403f860d16be)))))))) (q (q (q (q (q (q (q (w 0x1166118094806b 0xe8a039c0890069 0x17dc225855307e2 0x10642d440758306) (w 0xd1c182407989f2 0x1ee0c984190c5a 0x212444d884316fa 0x58c0068a6d071a)) (q (w 0x2060b181e7062a 0x129c3ab87950621 0x20600681630102 0x204041c8b30d8d) (w 0xf1c1a581928103 0x3427988491086 0x58c06286c302c6 0x3424f81e701ca))) (q (q (w 0xc92040c0810106 0x20e0fe87770e86 0x105c03d40818102 0xe344218b7d088a) (w 0x1a7c35180031792 0x20435382810d32 0x114343407b801a 0x2d4c4c386111792)) (q (w 0xe3403d84f3058a 0x1a8c34f86990d4e 0x3404080030502 0x3400286b6808b) (w 0x79c53680450256 0x23c00688b3094e 0x87435140458106 0x1160fe80450d32)))) (q (q (q (w 0xc7a03dc3fd070d 0x2060b4863316ae 0x20e0878c5700f9 0x23ac3f7864b0fb9) (w 0xbfc4b383c50e42 0x345fa82fb093e 0x25ac538806c810b 0x5bc32280810aa2)) (q (w 0xcac05e80bb0186 0x259c1e280850c66 0x222417d849f05fe 0x8dc0e2406d801a) (w 0x1e4c00287668103 0x1cb4002873c810f 0x1a1402f827a8117 0x11aa046c1050232))) (q (q (w 0x26341bb85010826 0x1d2047c589033e 0x203c05e80b50876 0x8fc2c487411066) (w 0x117432c808f0ba2 0x1d62c484e70ba2 0x196432d84d70049 0x139c2e8808f0112)) (q (w 0x35c01040258b12 0xdda010c00d094a 0xf1419089d706c6 0xd43318111009a) (w 0xac409a836d0e82 0x8412a83bf1132 0x1afc03a4021804a 0x1f0c35f40258f86))))) (q (q (q (q (w 0x174401284a50042 0x1fc2c4800d09ce 0x962be80728043 0x14743e180210d71) (w 0xf3a00dc01b008a 0x8f40bc402192be 0x1d2c39f85530c8e 0x162401082d505ae)) (q (w 0xbd41be8a7c8043 0x12340f9854508aa 0x15940f5823504b2 0x41c4d38277047a) (w 0x203c15284d30696 0x86c15782a90b3e 0x1d8c32486470b8e 0x6c01087430eea))) (q (q (w 0x1694022851d0aee 0xc7a00dc00d0b12 0xa8c2528541008e 0x18340f9824308aa) (w 0x1184390825b04be 0x203c2c4859f0696 0x2a8c3bb4021801a 0xf3c3974035898a)) (q (w 0x1d0a023c95f00fe 0x2fd40b98021075a 0x16244af815f0e42 0x1dcc25d8b6a809b) (w 0x191c0f5898f03d2 0x102c3ba86a10c92 0xd2c4af821b079e 0x11c2c4859f101e)))) (q (q (q (w 0x147402689a5155a 0x9200dc0450036 0x2d544af82a70556 0x58c41983ad03da) (w 0x11e00286c6804b 0x11c3b8850704a5 0x22cc012808b0c8e 0x13600680870c92)) (q (w 0x1ce3b180050efd 0x6c022800d009a 0x158c226883e809b 0x2c421884290aae) (w 0x19243a082e3035e 0x3e426640758a0e 0x18cc05e80b51692 0x76a043c32b0536))) (q (q (w 0x58c5278331033e 0x23e4af874b0eea 0x67c39e80870119 0x9452780390662) (w 0x257c3af877f02c6 0xf0c18f4087811e 0xf4c4ca8a4b05d2 0x225405880b517f6)) (q (w 0x2fd45a08b4b12d6 0x81c25281d50482 0xcc4118819f0056 0x945aa83ad149e) (w 0x96006895f02c6 0x9403a82630e5d 0x23c32480870a0e 0x11428e857707ce)))))) (q (q (q (q (q (w 0x1341e0801b001a 0x66c04086848037 0x180c15e40259722 0x18340f982d3000e) (w 0x1d045fa87210042 0x2cd41a5804b093e 0x1ae2010c00d101e 0x257c01080bb079e)) (q (w 0xae022851d0036 0x44412082310341 0x2a9c52e8a6908f6 0xac169800705ae) (w 0x257c02585890042 0x6c24f80450a3a 0x143ce4021801a 0x11c35b402b8ed2))) (q (q (w 0x8401582dd008f 0x143af404d801a 0x34010804d0e7e 0xbec26380848043) (w 0x13f4247404d801a 0x105c0708b3d1202 0xbec2638889093e 0x134036800d12ce)) (q (w 0x13600682fb098e 0x1734314806300f9 0x862036c5f70bfa 0x248423d89050092) (w 0x60c12e854f0aa2 0x3417d84c7093e 0xc7c016825e8093 0x3417d849f00ce)))) (q (q (q (w 0x12438f8876805b 0x1d0409d802d00da 0x222424f82fb17ea 0xb6026851d001a) (w 0x192c1ce897d0395 0xce42e7890111b2 0xbec24f80df15ce 0x72a024c00d1112)) (q (w 0x15341ce836b0062 0x127c480890511b2 0xc6006888905f6 0x37404184d71631) (w 0xb405e80490062 0x127c17d851d009a 0x1c84281402d801a 0x83430381a10cc6))) (q (q (w 0x248423d8abf17ea 0xb5c34489a117f6 0x131c0168327000e 0x11428e802105f6) (w 0x1e006801b093e 0x25144eb87510c61 0xbda00dc15d1846 0x16240f98a57094a)) (q (w 0x1d040ca88328043 0xb61568aab0066 0x27043f784371321 0xc62c48b4507fa) (w 0xc4350879704e5 0x203c02580850c62 0xbec17f83c512ce 0xfa018c00d093e))))) (q (q (q (q (w 0x2404482887d0686 0xce006849f05f6 0x96c01fc03f1821 0x3424f82fb116a) (w 0x11b401f8ae2808b 0x3424f82fb030a 0xc0198045014a 0x100c392831a8093)) (q (w 0x1c00b404b870a 0x9ca003c0070d32 0xbfc4b380850c7e 0xaa41a58020802f) (w 0xd5c59a880f08c2 0x136310881e8043 0x20f2033c99304b1 0x1eb42c780fd0172))) (q (q (w 0x100c649406d8fba 0x2062b985a080eb 0x96a041c1bb000d 0x1c0858003017e) (w 0x1ae4156852b047e 0x4d2042c72f00e6 0x19c02684010c6a 0x20a459a80b7101e)) (q (w 0x1c08580030e82 0x1624273823f0eee 0x1cbc35c800d00e6 0x1c3bd87750132) (w 0x1dca026c0830ee6 0x34026807312c2 0x145458186d6809b 0x191c15980e316f6)))) (q (q (q (w 0x1dd410b808480cf 0x3402680070376 0x3b400c81c8809b 0x191c0ac801d0072) (w 0x19a00cc649000e 0x7602c844d095a 0x1c09082110249 0x1c004804c80b3)) (q (w 0x1adc35a828880cf 0x1c396864701e6 0x3ec13f81228107 0x2ed46058674810b) (w 0x21407a83d7081e 0xf841d283230016 0x11bc03380070106 0x1c00c801c8017))) (q (q (w 0x42c001816a8033 0x6400ec46f00ce 0x66003800b0782 0x12b400c82450201) (w 0x66005846f00ce 0x1b1a00ec01d000d 0x3cc58d82890d6a 0x19c00e8647000e)) (q (w 0x2584010401d88de 0x105c1ec87310712 0x42c0018019003a 0x11bc033895f000e) (w 0x5f2005c00d0016 0x6603380070216 0x76005846f12be 0xc010c109008d))))))) (q (q (q (q (q (q (w 0x74041c0070216 0x76006846f00ce 0x42c12c818504b5 0x42c30e4085800e) (w 0x74156846f000e 0x42c254400b8016 0x96c12c8029000e 0x1d40cb401d847e)) (q (w 0x1054208836d0c62 0x69c00e82a7125e 0xc50b822515b2 0x6cc11f80070216) (w 0x1c0dd895f0032 0x1d8c00680830033 0x42435e40198032 0x42c0018067003b))) (q (q (w 0x7a043c00b000e 0xc480838111ee 0x23617d80070216 0x25dc04282410341) (w 0x24d4505820d011a 0x42422480af1246 0x236003810b0006 0x10c03e80230181)) (q (w 0x202000c0a50002 0x40248085007e 0xbec019804b008a 0x6003810b0006) (w 0x42c0018109011a 0x4244af8399000e 0x2c003810b0006 0x6ec00c8087001a)))) (q (q (q (w 0x340418019800e 0x1fba00cc0190ec6 0x417f84df12ce 0x21c2cf898517ae) (w 0x257c23883450fc2 0x42c00184171016 0x1624006800b000e 0x30ec32240018032)) (q (w 0x130c1a5841d0836 0x2cd440787ad0592 0xab4003810b0006 0xc400b81bc8047) (w 0x19c0118735166a 0x1c08580030002 0x28b400640018032 0x400c80870376))) (q (q (w 0x42435b4001800e 0x4003810b0006 0x1762000c0010ec6 0x184410585d51312) (w 0x2dc16682a703da 0xc023815d04ea 0x8fc50b879d0216 0x20cc3a080290f26)) (q (w 0x22c0058005000e 0x1cc00680010782 0x5e00680010782 0x42c001802d02d5) (w 0x1cba00cc017000e 0x64003810b005a 0x127c0064017802e 0x5c005851f0d7a))))) (q (q (q (q (w 0x6424f804c8033 0x5c00083c1001a 0x5c005800d17ae 0x140058017189e) (w 0x2192002c00d0002 0xf8402c81f1028a 0x1c00280fb0016 0x259c47540018002)) (q (w 0x3c07740059246 0x133c1d283e1019e 0x417240078002 0x4cc0bf833d036a) (w 0xcfc22683750682 0xc3c0e5400b8002 0x2c4c1558c691112 0x37c260849f05f6))) (q (q (w 0x26c1d4836e801b 0x1c4419f86410976 0x12aa007c0011916 0x71a00bc661120e) (w 0xa7416882570192 0x2df200cc0010492 0x1fc10286b10036 0x2a3a011c0010e72)) (q (w 0x19cc00981c707e6 0xf840c08013899e 0xf40094029800e 0x161400383e10302) (w 0x1e000818d067e 0x4e00082610d2d 0x40c6833f0051 0x1a740f286868053)))) (q (q (q (w 0x190418180290d3e 0x4009818d0016 0x401e8028805b 0xb41f686a28053) (w 0x9c403f82ad000e 0xa82003c0130052 0xb60008641015a 0xf0413687e1000d)) (q (w 0xd841638468800f 0x40c6833f095a 0x1fc08486c28063 0x99422f824b005a) (w 0x6ec067818d07de 0x5a2019c0010052 0x1ac025832100ca 0x1fc17d820115ea))) (q (q (w 0x1ec00e838d04e2 0x11444a8895f0066 0x6ec130827100fe 0x92c01680310052) (w 0x6341f7826508be 0x1b1200ec001019e 0x743d0838d0dea 0x9940dd824b005a)) (q (w 0x634014845f07de 0xd2200ec001019e 0x7434c827100fe 0xbec60d805c803b) (w 0xfe1bd801c8067 0x10e12680c904d5 0xfe01f85ad0039 0x120443880a31639)))))) (q (q (q (q (q (w 0x9c403f82ad02c6 0x1fc01040458b12 0xfc03982710093 0x47c4188774809b) (w 0x1663f0877b0c82 0xa3c1cf86c10c65 0x322403182fd0bd6 0x298c0cf8331022e)) (q (w 0x1fc00681630212 0x406f830f04e2 0x74026805900bb 0x2f4c210877480c7) (w 0x18c3bf877b001e 0x1341e0801d00b2 0x1b0404f8c3c80b3 0x2d742f58247073e))) (q (q (w 0x298c52881171912 0x9c403f81630212 0x18e00080df061e 0x19602c801d009a) (w 0x7f4468808918c9 0x1ddc138807f0d72 0x19400e804d0216 0x127c210404d80b2)) (q (w 0x19602686c480b3 0x24bc0a881ef0251 0x58c13a88d5054a 0xf744438055080e) (w 0x1fc06a80d701b6 0x2c1d2879904e2 0x63432083030bda 0x1e84032801d02c6)))) (q (q (q (w 0x2aa02ac001009a 0x16c3ae81b90c26 0x9c4008896d07ba 0xc0c2f6800b074a) (w 0x4026818d0c82 0x2e0411b82f08017 0x45a008c00100be 0x2c008816300aa)) (q (w 0x1e9400e804d0f42 0x584026877d007e 0x1dbc026801d0efa 0x4408b400b809a) (w 0x37c0b188a10336 0x1e84007879105f6 0x2c3f087a50782 0x3e026877d003a))) (q (q (w 0x460d680330f21 0x2ac0fc80170eb9 0xc425b835509de 0x113425683610976) (w 0x3c28e85cb0022 0x37c0c687e10f4a 0x1343be801d0016 0x4021400b8002)) (q (w 0x640148690801f 0xe4424f8c388023 0xd403a83fd0c0e 0xd1421f833108e2) (w 0x5e2c484171546 0x165c14481ab0531 0x76000869105a2 0x2bd4025802702d1))))) (q (q (q (q (w 0x80403d82fb0642 0x1ce45f18733071a 0x92c01687350062 0x117c13283ef0376) (w 0x63422880cf0b6a 0x6642cf40278002 0xe042a6887d06d6 0xbec482804111b2)) (q (w 0x1a7462982991202 0x7405482d101aa 0x4c00180270d22 0x4600580010022) (w 0x4e20b8843002d 0x5e00581710e5d 0x7140e4820f00a1 0x2c9c35b401d8356))) (q (q (w 0x63400781c70356 0x2c41248257067e 0x9e000801905a2 0xa608182970511) (w 0x83c141402d8d86 0xbec526866d031e 0x40d582490d7a 0x235408681188063)) (q (w 0xc2019c00104f2 0x6ac013802d0052 0x71c00e86410152 0x92412b833f001e) (w 0x124c000818d0aea 0x3c12b81c7003a 0x92419f818d0aea 0x4600880170002)))) (q (q (q (w 0x2c39d81390d49 0x63a00bc0010022 0x1e84194832f041e 0xbec00e84930c82) (w 0x3c12b876f0eba 0xcfc0c680190aea 0x1cec05487910492 0x400b80110016)) (q (w 0x15dc239802e8017 0x11cc00540118016 0x6633d800a802f 0x58c2ef8a810ee1) (w 0x9e000833f0016 0xfbc1758aaf08c9 0xa6000833f03ea 0x1db41c686f50d6d))) (q (q (w 0x5c3b1872d004e 0xab460340118022 0x1a9c2ef82f8802f 0xcfc348826d000e) (w 0x2c28480110782 0x14240fe40078002 0x2db437740278016 0xb606f82ad06f6)) (q (w 0x39c11b886b0de9 0x177c3bf86c70c26 0x63400c831d002a 0x400584b9067e) (w 0xc444980288063 0x4400a80df005a 0x63418e8027000e 0x400584b90032))))))))) (q (q (q (q (q (q (q (w 0xc43ad87388033 0x1c00c872f0616 0x740e340078022 0xcfc0c68575001e) (w 0x12e4000824904ae 0x112003c0070016 0x103c567400b92be 0x6600082668023)) (q (w 0x99200ec00104d5 0x406440278002 0xb600080d08053 0x9ba018c0010499) (w 0x419a40358002 0x1060008248807f 0xd42021c0010495 0x41d340458002))) (q (q (w 0x13600083b68097 0xf52028c0010771 0x40fd40558002 0x17e00085f080b7) (w 0x602032c0010969 0x425f40678002 0x206000848680fb 0xa62041c0010b65)) (q (w 0x42bd40858002 0x23600080ce810f 0x62a047c00103b1 0x413c40958002) (w 0x26e000865c8133 0x29a04ec0010381 0x4065409f8002 0x28e000822a8143)))) (q (q (q (w 0x11fa052c0010539 0x404b40a78002 0x6000803c812f 0x2401ec0730ef9) (w 0xec4e440098d32 0x23402883e101ea 0xee00383a5007e 0xec3484017802e)) (q (w 0xec3524017802e 0x1cb428f86b680a3 0x1a8200bc0170153 0x5cc16582af09c6) (w 0x26444c7898d052a 0x1cd4055c589033e 0x58c03f800b0e62 0x2a02005c017000e))) (q (q (w 0x1cbc3b1803b03fa 0x71a005c00b002f 0x12c014c029005a 0x296083803f014a) (w 0xfc01680950039 0x2be052800a815b 0x2bc39f80ab0ec9 0x1c005809912be)) (q (w 0x2ac05287628157 0x2d2c036400b8016 0xab4036c4d516a2 0x1a4434f87ff0d36) (w 0xec003807f0a3a 0xdec011403b8016 0x147401d810b12be 0x6c61940238016))))) (q (q (q (q (w 0x1e6402886c502c6 0x2c03f80230e76 0x29400bc0170152 0x1e415780368037) (w 0x1b444688571322 0x1d8c04c84a10b12 0x6c39f876f0eca 0x1c005801712be)) (q (w 0xb404a80268017 0x2a00bc081038e 0x6ac014401b83ba 0x15fa011c04b050e) (w 0x8e43b6401b8036 0x172449d87650d6e 0x1c00585a50036 0x2c0ee87628037))) (q (q (w 0x169400d8763076a 0x6e3f0800b8016 0xb60038a2d0e61 0xaa41c483450009) (w 0xb42c484170f5a 0x16c14140038006 0x1ac435e80410c8e 0x105c567803f011a)) (q (w 0x1042cb8282800b 0x1434e86910c8e 0x23ec14440038006 0xb3a002c417034a) (w 0x16c149828900ca 0x15407b8005036a 0xfc04680a7013e 0xc39d86a50082)))) (q (q (q (w 0x4a001c01b0016 0x6c0058163134a 0x2b3c36240038006 0xe00584170006) (w 0x1af2002c007056d 0x1040028acf0dfe 0x2c00a841705de 0x2722001c01b0006)) (q (w 0x10cc01440058ace 0x1bbc23a80528027 0x1dcc06f82ad083e 0x2c00183c104da) (w 0xbfc3ba401b800e 0x100415287ef03c2 0x203c16484610812 0x1d0c0568b6b0d72))) (q (q (w 0x1dcc2c4898f0eee 0xc04c89910082 0x6c39780070016 0xfc011400b8006) (w 0x2584005401b8082 0xe00380030ee6 0x2e138807f00d1 0x71c02a8c2d00c9)) (q (w 0x2b401f80170052 0x1dcc08486ba802f 0xba011c07f000e 0x284002402d80a2) (w 0x122002c00700fa 0xbe00180730006 0x403381d10819 0x1a943d2846f1566)))))) (q (q (q (q (q (w 0x6001802f0ede 0x235400582091541 0x22c015804702aa 0x40118449092e) (w 0xaac5f9400b8006 0x1d44be81428057 0xac1b688730f32 0x13843cc809314aa)) (q (w 0x10f463b402b82c6 0x2354270802b0556 0x1e64224807f04ea 0xf6c0b184990e76) (w 0x2c36280010046 0x1fba000c003007a 0x1bc2005c3fd143e 0xe2c005843f14a6))) (q (q (w 0x1124270859b1422 0x3052005c165092e 0xdfc1c681e3003e 0x1124505800b00d6) (w 0xc24b82fb098e 0x8c000807f0012 0x424004400b8006 0x1fc00586b1003f)) (q (w 0x18c006400b8006 0xc03f80590006 0x163447b813a801b 0x2a842cd843d03aa) (w 0x1cd4358815511aa 0x1fc24b800b001a 0xc00080230892 0x3620a8ace8017)))) (q (q (q (w 0x32042088a0b03c5 0x12642248acf001a 0x4362877d0006 0x6005807f0046) (w 0x2e0e3805f1179 0x1a9c14181ab010a 0x104056803f0b2e 0x454025400d8006)) (q (w 0xfc056800d011a 0x4237844f0082 0xa4005400d800e 0x1b1c0d580328017) (w 0xe400e80b10052 0x8e001803f0082 0x16a005c03f0015 0xa1c14180d51126))) (q (q (w 0x2b4011800b0356 0x104237844f007e 0x1c00680010132 0x26c10a80448003) (w 0xa1c141804f075e 0xfc056800b0356 0x8401e400b8082 0x1b1a006c07f0006)) (q (w 0x8e00180090212 0xa6001806300b9 0x2cc3798c6700c1 0x235404484e11912) (w 0x1b1c06f815511a2 0x1e2400680230ec2 0xc03f873d0f3a 0x840044023800e))))) (q (q (q (q (w 0x472010c00300fe 0x103c0758bb5161a 0x6d4021884d015a 0x192404680910146) (w 0xc400b402b8a0e 0x1dc03880eb038e 0x3540ba81de802f 0x100c08e822303a6)) (q (w 0x20345a58b0d13c2 0x1354370838d00f6 0x5c01586c30b96 0x1af462686bb0d7e) (w 0x234010807f0002 0xc00480070046 0x1fc00f40098d0e 0x14fa004c0030012))) (q (q (w 0x134c3248507046e 0x168c33a873906fa 0x5740ad8c81088a 0x7e0038731080e) (w 0x103c57c82690799 0x8606f864905c6 0x2400680290d71 0x3fc01087868053)) (q (w 0xc4c04187830f02 0x153c2a885cf062e 0x1d3455b85fd04fa 0x14cc64480b30d56) (w 0xa40aa86ed022e 0x3403f800101be 0x2600380090046 0x7c397400d8d62)))) (q (q (q (w 0x8c0048733001a 0x3601680098002 0x138416682ab18ed 0x6d40f5815b04ea) (w 0x1b14217828d109a 0x58c28e873b0f32 0x1dbc01e8507001a 0x400487910f4a)) (q (w 0x58401e401f8006 0x24006801f0f42 0x44426400d8006 0x5c04880a3036a) (w 0x1e9428386490d4a 0x2436280010f22 0x1e6434540118006 0x34362807f0e76))) (q (q (w 0x4600480110f42 0x1fba00bc0090d89 0x103c02b81eb033e 0xb2421f82a50556) (w 0x293c2608017080e 0x1e443cc807f09c2 0x1cec06f87a50002 0x3400881630012)) (q (w 0xe0c61e40178006 0x10140b183ff0886 0x58c1ff8405036e 0x5c3d086c5108e) (w 0x2439d879900fe 0x1df4006801102c6 0x2c3c940098012 0x360038003089e))))))) (q (q (q (q (q (w 0xa0c15280990591 0x400680410c8e 0x13c10a40018012 0xfc0078019038e) (w 0x134400040098082 0x48a006c0030d4e 0x1724043400f87ca 0xc353800107ca)) (q (w 0x234007400d801a 0x170c37b8516801f 0x50402f8613011e 0x49c04680eb027e) (w 0x5404683e5000a 0x401a800d0bbe 0x1212002c001001e 0x401a8005013a))) (q (q (w 0x1a8c2758698800b 0xd400685df000a 0x2282002c0070002 0x1dc406f82fb004a) (w 0x543c984af1152 0xe4002873d0002 0x293c61e400d8006 0x282c49d87710346)) (q (w 0x1e7403f81630b92 0x125422480050e7a 0x1e8c00080150f26 0x1dfc00380030f12) (w 0x6d2006c003001a 0x70c02181f7045a 0x3e01a801d004e 0x37c52784c103c5)))) (q (q (q (w 0x126450581770eda 0x543c3878f0892 0x1c001816300fe 0x40bb800c8023) (w 0xd42ef866a802f 0x1c00b8001001a 0x79c0b18c3c802f 0x177c03f84491416)) (q (w 0x541178035001a 0x37c52784c10002 0x66003800502c6 0x7600388c90d75) (w 0x7464080190d79 0x140b18001002a 0x177c0028011002e 0x460008035001a))) (q (q (w 0x44398816d0e71 0x401a800d0bbe 0x2c40074011800e 0x204c468806f02f6) (w 0x19f40cd86b9012e 0x1d8c17d86e11142 0x1dd43b9822f02ee 0x54008877b0e5e)) (q (w 0xd400685df000a 0x4a002c0070002 0x6c056804d0012 0x400280410072) (w 0x54227800b0006 0x380050002 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h30 h32 h36 h44 h58 h59 h62 h64 h78 h79 h92 h96 h100 h106 h112 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715289 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1112 85),(R u62 Z2339 62),Z3500⟩,⟨Z285,Z1384,Z2626,Z3914⟩,⟨Z554,Z1784,Z2829,(R Z4018 u20 20)⟩,⟨(R Z904 u20 20),(R u36 Z2017 36),(R (R Z3101 u92 92) u123 123),Z4141⟩⟩,⟨⟨Z35,(R u32 Z1190 32),(R Z2406 u15 15),Z3610⟩,⟨Z405,(R (R (R Z1550 u78 78) u96 96) u126 126),Z2658,Z3935⟩,⟨(R Z614 u92 92),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2863,(R Z4041 u112 112)⟩,⟨(R Z957 u20 20),(R u57 Z2083 57),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z4162⟩⟩,⟨⟨Z88,(R u57 Z1242 57),(R (R Z2459 u64 64) u176 176),Z3703⟩,⟨(R Z481 u42 42),(R u79 Z1598 79),Z2700,(R Z3956 u78 78)⟩,⟨(R u79 Z757 79),(R u37 Z1906 37),Z2909,Z4084⟩,⟨Z1031,Z2170,(R Z3262 u123 123),Z1031⟩⟩,⟨⟨Z146,Z1319,Z2586,Z3824⟩,⟨Z528,Z1712,(R u62 Z2773 62),(R Z3999 u112 112)⟩,⟨Z795,(R u37 Z1960 37),(R u121 Z2941 121),Z4102⟩,⟨(R u85 Z1066 85),(R u106 Z2253 106),Z3352,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1133 21),(R u62 Z2349 62),Z3517⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1392 u92 92) u123 123),(R Z2641 u123 123),Z3920⟩,⟨Z558,Z1809,Z2838,(R (R Z4025 u20 20) u112 112)⟩,⟨Z922,Z2025,(R u62 (R u57 Z3106 57) 62),Z4147⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1202 32),(R u79 Z2424 79),Z3639⟩,⟨(R u65 Z434 65),(R u32 Z1557 32),Z2674,(R Z3941 u78 78)⟩,⟨Z618,(R u37 Z1882 37),(R (R Z2880 u64 64) u184 184),Z4051⟩,⟨Z969,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z969⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1265 121),(R u57 Z2490 57),Z3752⟩,⟨(R u106 Z495 106),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),(R Z3981 u20 20)⟩,⟨(R u79 Z772 79),(R u37 Z1911 37),(R u57 Z2924 57),Z4088⟩,⟨(R Z1039 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z1039 u92 92)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1337 u92 92),Z2591,Z3868⟩,⟨(R Z538 u15 15),(R Z1737 u42 42),Z2795,Z4003⟩,⟨Z830,(R u37 Z1971 37),(R (R u121 Z2945 121) u123 123),Z4127⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2276,Z3415,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1156 85),Z2383,Z3524⟩,⟨(R Z349 u69 69),(R u85 Z1475 85),(R Z2646 u123 123),Z3924⟩,⟨Z576,(R Z1814 u100 100),Z2849,(R Z4029 u20 20)⟩,⟨Z927,(R u36 Z2030 36),(R u57 Z3118 57),Z4151⟩⟩,⟨⟨(R u65 Z63 65),Z1218,(R u79 Z2428 79),Z3663⟩,⟨Z459,Z1566,Z2680,(R Z3945 u78 78)⟩,⟨(R u79 Z660 79),(R u101 Z1891 101),Z2887,Z4057⟩,⟨Z980,(R u106 Z2154 106),Z3239,Z980⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1277 121),Z2541,Z3810⟩,⟨(R u106 Z505 106),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3985⟩,⟨(R u79 Z776 79),(R u101 Z1934 101),(R u57 Z2928 57),Z4092⟩,⟨(R u21 Z1048 21),Z2205,Z3319,(R u21 Z1048 21)⟩⟩,⟨⟨Z175,Z1341,Z2607,Z3899⟩,⟨(R u79 Z543 79),(R u106 Z1758 106),Z2806,Z4008⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),(R u121 (R u106 Z2980 106) 121),Z4132⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),Z3424,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),Z2390,Z3547⟩,⟨Z400,(R u85 Z1488 85),(R u36 Z2650 36),(R Z3931 u112 112)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1831 36),Z2856,Z4034⟩,⟨Z934,(R (R Z2058 u100 100) u112 112),(R Z3155 u126 126),Z4156⟩⟩,⟨⟨(R u65 Z69 65),(R Z1230 u96 96),Z2444,Z3670⟩,⟨Z470,Z1592,Z2688,(R (R Z3952 u78 78) u112 112)⟩,⟨(R (R Z695 u30 30) u142 142),(R u101 Z1898 101),Z2894,Z4061⟩,⟨Z988,(R u106 Z2166 106),Z3252,Z988⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨Z516,(R u101 (R u65 Z1692 65) 101),(R u62 Z2767 62),Z3991⟩,⟨(R u32 Z791 32),(R u101 Z1939 101),(R u121 Z2933 121),Z4096⟩,⟨(R u85 Z1061 85),(R Z2220 u123 123),Z3325,(R u85 Z1061 85)⟩⟩,⟨⟨Z184,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2616 u59 59) u179 179),Z3905⟩,⟨Z547,(R u36 Z1771 36),Z2814,Z4012⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2000 101),Z3090,(R Z4136 u112 112)⟩,⟨(R u85 Z1106 85),Z2325,Z3489,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1128,(R u62 Z2343 62),Z3501⟩,⟨Z286,(R (R Z1389 u92 92) u123 123),Z2630,Z3915⟩,⟨(R u79 Z555 79),Z1785,Z2830,(R Z4020 u20 20)⟩,⟨(R Z906 u20 20),Z2019,(R (R Z3102 u92 92) u123 123),Z4142⟩⟩,⟨⟨(R u1 Z37 1),(R u32 Z1191 32),(R Z2408 u15 15),Z3613⟩,⟨Z406,(R (R (R Z1552 u78 78) u96 96) u126 126),(R u36 Z2659 36),Z3936⟩,⟨(R Z615 u92 92),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2869,Z4044⟩,⟨(R Z959 u20 20),(R Z2086 u42 42),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z4164⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1245 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3704⟩,⟨(R Z484 u42 42),(R u79 Z1599 79),(R u37 (R u21 Z2710 21) 37),(R Z3957 u78 78)⟩,⟨(R u79 Z759 79),(R u37 Z1907 37),Z2910,(R Z4085 u112 112)⟩,⟨(R Z1036 u92 92),Z2181,(R Z3263 u123 123),(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z150 36),Z1322,Z2588,Z3825⟩,⟨Z532,(R u36 Z1724 36),Z2776,(R Z4000 u112 112)⟩,⟨(R u32 Z796 32),(R u37 Z1961 37),(R u121 Z2942 121),(R Z4124 u112 112)⟩,⟨(R u85 Z1068 85),Z2259,Z3357,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1140 21),(R Z2351 u42 42),Z3519⟩,⟨(R u79 Z331 79),(R Z1393 u123 123),(R Z2642 u123 123),Z3921⟩,⟨Z565,Z1810,Z2839,(R Z4026 u20 20)⟩,⟨Z923,Z2026,(R u62 (R u57 Z3111 57) 62),Z4148⟩⟩,⟨⟨(R u1 Z44 1),(R Z1205 u20 20),Z2425,Z3641⟩,⟨(R u65 Z441 65),(R u32 Z1558 32),Z2675,(R Z3942 u78 78)⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u64 64) u184 184),Z4052⟩,⟨Z970,(R u121 Z2102 121),(R (R (R Z3233 u59 59) u64 64) u191 191),Z970⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),Z2511,Z3754⟩,⟨Z499,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),(R Z3982 u20 20)⟩,⟨(R u79 Z773 79),(R u37 Z1913 37),(R u57 Z2925 57),Z4089⟩,⟨(R Z1040 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z1040 u92 92)⟩⟩,⟨⟨(R Z162 u20 20),(R Z1338 u92 92),Z2592,Z3895⟩,⟨(R u79 Z539 79),(R u106 Z1755 106),Z2798,Z4004⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1972 37),(R u121 Z2974 121),Z4128⟩,⟨Z1076,(R u37 Z2278 37),Z3417,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1157 85),Z2385,Z3525⟩,⟨Z353,(R u85 Z1481 85),Z2647,Z3926⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z1822 36),Z2850,(R Z4030 u20 20)⟩,⟨Z929,Z2035,(R u121 Z3143 121),Z4153⟩⟩,⟨⟨(R u65 Z64 65),Z1220,(R Z2429 u112 112),Z3665⟩,⟨Z460,Z1571,Z2682,(R Z3947 u78 78)⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1894 101),Z2889,Z4058⟩,⟨Z982,(R u106 Z2158 106),Z3241,Z982⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1280 121),Z2548,Z3813⟩,⟨(R Z506 u78 78),(R u37 (R u1 Z1672 1) 37),Z2753,Z3986⟩,⟨Z777,(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4093⟩,⟨(R u21 Z1050 21),Z2214,Z3321,(R u21 Z1050 21)⟩⟩,⟨⟨Z178,Z1352,Z2610,(R Z3900 u20 20)⟩,⟨(R u79 Z544 79),(R Z1761 u100 100),Z2811,Z4009⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),(R u121 Z2981 121),(R Z4133 u112 112)⟩,⟨(R u21 Z1083 21),(R u101 Z2304 101),Z3427,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),Z2394,Z3550⟩,⟨Z402,(R u85 Z1490 85),Z2652,Z3932⟩,⟨Z600,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2858,Z4036⟩,⟨Z936,Z2064,(R u62 Z3166 62),Z4157⟩⟩,⟨⟨(R u65 Z70 65),(R Z1232 u96 96),Z2450,Z3689⟩,⟨Z471,(R u79 Z1595 79),Z2691,(R Z3953 u78 78)⟩,⟨(R u79 Z754 79),(R u101 Z1901 101),Z2906,Z4062⟩,⟨Z1018,(R u106 Z2167 106),(R Z3258 u123 123),Z1018⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z3821⟩,⟨Z520,(R u101 (R u65 Z1698 65) 101),(R u62 Z2768 62),Z3992⟩,⟨Z792,(R u101 Z1941 101),(R u121 Z2934 121),Z4097⟩,⟨(R u85 Z1062 85),(R Z2221 u123 123),Z3326,(R u85 Z1062 85)⟩⟩,⟨⟨Z247,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2618 u59 59) u179 179),Z3908⟩,⟨Z548,(R u36 Z1773 36),Z2815,Z4015⟩,⟨Z883,Z2009,Z3095,(R Z4137 u112 112)⟩,⟨(R u85 Z1107 85),Z2329,Z3491,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),Z2344,Z3505⟩,⟨Z289,(R (R Z1390 u92 92) u123 123),Z2636,Z3917⟩,⟨(R u79 Z556 79),Z1791,Z2832,(R Z4021 u20 20)⟩,⟨Z920,(R u36 Z2022 36),(R (R Z3103 u92 92) u123 123),Z4143⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1196 32),Z2420,Z3632⟩,⟨(R u1 Z408 1),Z1553,(R u36 Z2661 36),Z3937⟩,⟨(R Z616 u92 92),(R u37 Z1874 37),Z2872,Z4045⟩,⟨Z967,(R u121 (R u106 Z2093 106) 121),Z3211,Z4166⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1248 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩,⟨Z488,(R Z1601 u96 96),(R u37 (R u21 Z2716 21) 37),(R Z3958 u78 78)⟩,⟨(R u79 Z760 79),(R u37 Z1908 37),Z2911,(R Z4086 u112 112)⟩,⟨(R Z1037 u92 92),Z2183,Z3295,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z154 36),(R Z1335 u92 92),Z2589,Z3854⟩,⟨(R Z533 u15 15),(R u36 Z1725 36),Z2791,Z4001⟩,⟨(R u32 Z797 32),(R u37 Z1969 37),(R u121 Z2943 121),Z4125⟩,⟨(R u85 Z1069 85),(R u106 Z2265 106),Z3372,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R (R (R Z2379 u78 78) u112 112) u126 126),Z3521⟩,⟨(R u79 Z334 79),Z1447,(R Z2644 u123 123),(R Z3922 u20 20)⟩,⟨Z566,Z1811,Z2840,(R Z4027 u20 20)⟩,⟨Z924,(R u36 Z2028 36),(R u62 (R u57 Z3112 57) 62),Z4149⟩⟩,⟨⟨(R u1 Z45 1),Z1214,(R u79 Z2426 79),Z3649⟩,⟨(R u65 Z447 65),(R u32 Z1560 32),Z2677,(R (R Z3943 u20 20) u78 78)⟩,⟨(R u79 Z656 79),(R u101 Z1889 101),(R (R Z2884 u64 64) u184 184),Z4055⟩,⟨Z971,(R u121 Z2106 121),(R (R (R Z3234 u59 59) u64 64) u191 191),Z971⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),(R u121 Z2516 121),Z3756⟩,⟨(R u106 Z500 106),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),Z3983⟩,⟨(R u79 Z774 79),(R u101 Z1932 101),(R u57 Z2926 57),Z4090⟩,⟨(R Z1041 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317,(R Z1041 u92 92)⟩⟩,⟨⟨Z172,Z1339,Z2593,(R Z3896 u78 78)⟩,⟨Z541,(R u106 Z1756 106),(R Z2800 u126 126),Z4006⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1974 37),(R u121 (R u106 Z2975 106) 121),Z4129⟩,⟨(R u21 Z1077 21),(R u37 Z2281 37),Z3418,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),Z2387,Z3545⟩,⟨Z369,(R u85 Z1482 85),Z2648,Z3927⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1825 36),Z2851,(R Z4031 u20 20)⟩,⟨Z930,Z2047,(R u121 Z3144 121),Z4154⟩⟩,⟨⟨(R u65 Z65 65),Z1221,Z2437,Z3666⟩,⟨Z462,(R Z1579 u15 15),Z2684,(R Z3948 u78 78)⟩,⟨Z678,(R u101 Z1895 101),Z2890,Z4059⟩,⟨Z983,(R u106 Z2164 106),Z3246,Z983⟩⟩,⟨⟨(R u65 Z127 65),Z1282,Z2560,Z3816⟩,⟨Z512,(R u37 (R u1 Z1677 1) 37),(R u62 Z2764 62),Z3989⟩,⟨(R u32 Z789 32),(R u101 Z1937 101),(R u121 Z2931 121),Z4094⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2217 u123 123),Z3322,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z179,Z1353,Z2613,Z3902⟩,⟨(R u79 Z545 79),Z1765,Z2812,Z4010⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1997 101),(R u121 (R u106 Z2982 106) 121),(R Z4134 u112 112)⟩,⟨(R u85 Z1103 85),(R u101 Z2310 101),Z3445,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1171 85),Z2399,Z3551⟩,⟨Z403,(R u85 Z1493 85),(R u36 Z2653 36),Z3933⟩,⟨(R Z612 u92 92),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2859,Z4037⟩,⟨Z954,(R u57 Z2076 57),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4160⟩⟩,⟨⟨(R u65 Z71 65),Z1235,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3697⟩,⟨Z473,(R u79 Z1596 79),(R Z2694 u100 100),(R Z3954 u78 78)⟩,⟨(R u79 Z755 79),(R u101 (R Z1904 u69 69) 101),Z2907,Z4064⟩,⟨Z1019,(R u106 Z2168 106),(R Z3259 u123 123),Z1019⟩⟩,⟨⟨Z139,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2577,Z3822⟩,⟨Z521,(R u101 (R u65 Z1703 65) 101),(R u62 Z2770 62),Z3997⟩,⟨(R u32 Z793 32),Z1958,(R u121 Z2939 121),Z4098⟩,⟨(R u85 Z1064 85),(R Z2222 u123 123),Z3327,(R u85 Z1064 85)⟩⟩,⟨⟨Z267,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2619 u59 59) u179 179),(R Z3909 u112 112)⟩,⟨(R u79 Z550 79),(R u36 Z1774 36),Z2823,Z4016⟩,⟨Z901,Z2011,(R Z3099 u123 123),(R Z4138 u112 112)⟩,⟨(R u85 Z1109 85),(R u62 Z2332 62),Z3495,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1131 21),(R u62 Z2345 62),Z3506⟩,⟨Z292,(R (R Z1391 u92 92) u123 123),Z2639,(R Z3918 u78 78)⟩,⟨(R u79 Z557 79),Z1808,Z2837,(R Z4024 u20 20)⟩,⟨Z921,(R u36 Z2023 36),Z3105,Z4144⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1197 32),(R u79 Z2421 79),Z3635⟩,⟨(R u1 Z415 1),(R u32 Z1554 32),(R u36 Z2664 36),Z3939⟩,⟨(R Z617 u92 92),(R u37 Z1878 37),Z2875,Z4049⟩,⟨Z968,(R u121 (R u106 Z2096 106) 121),Z3231,Z968⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1251 57),Z2488,Z3747⟩,⟨(R u106 Z489 106),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),(R Z3960 u78 78)⟩,⟨(R u79 Z761 79),(R u37 Z1910 37),(R u57 Z2923 57),Z4087⟩,⟨Z1038,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3313 u96 96) u112 112) u126 126),Z1038⟩⟩,⟨⟨(R u36 Z156 36),(R Z1336 u92 92),Z2590,Z3866⟩,⟨(R Z534 u15 15),(R u36 Z1728 36),Z2792,Z4002⟩,⟨(R u79 Z808 79),(R u37 Z1970 37),(R u121 Z2944 121),Z4126⟩,⟨(R u85 Z1073 85),(R (R Z2274 u100 100) u112 112),Z3412,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1144 21),Z2382,Z3522⟩,⟨(R u79 Z335 79),(R (R Z1470 u30 30) u157 157),(R Z2645 u123 123),Z3923⟩,⟨Z567,(R Z1813 u100 100),Z2841,(R Z4028 u20 20)⟩,⟨Z925,(R u36 Z2029 36),(R u57 Z3117 57),Z4150⟩⟩,⟨⟨(R u65 Z62 65),Z1215,(R u79 Z2427 79),Z3661⟩,⟨Z455,(R u32 Z1562 32),Z2678,(R Z3944 u78 78)⟩,⟨(R u79 Z657 79),(R u101 Z1890 101),(R (R Z2885 u64 64) u184 184),(R Z4056 u112 112)⟩,⟨Z972,(R u106 Z2152 106),(R (R (R Z3236 u59 59) u64 64) u191 191),Z972⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1274 121),Z2537,Z3765⟩,⟨(R u106 Z501 106),Z1659,(R u101 (R u85 Z2745 85) 101),Z3984⟩,⟨(R u79 Z775 79),(R u101 Z1933 101),(R u57 Z2927 57),Z4091⟩,⟨(R u21 Z1046 21),Z2201,Z3318,(R u21 Z1046 21)⟩⟩,⟨⟨Z173,(R Z1340 u92 92),Z2594,Z3898⟩,⟨Z542,Z1757,(R Z2803 u126 126),Z4007⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1983 u167 167),(R u121 Z2976 121),Z4130⟩,⟨(R u21 Z1079 21),(R u37 Z2284 37),Z3420,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1166 85),Z2388,Z3546⟩,⟨Z372,(R u85 Z1487 85),Z2649,Z3930⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1828 36),Z2855,(R Z4033 u20 20)⟩,⟨Z932,Z2053,(R u121 Z3150 121),Z4155⟩⟩,⟨⟨(R u65 Z67 65),Z1227,Z2439,Z3668⟩,⟨Z465,(R u79 Z1591 79),Z2686,(R Z3951 u78 78)⟩,⟨Z684,(R u101 Z1896 101),Z2893,Z4060⟩,⟨Z985,(R u106 Z2165 106),Z3247,Z985⟩⟩,⟨⟨(R u65 Z128 65),Z1288,(R (R Z2562 u58 58) u178 178),Z3817⟩,⟨Z515,(R u37 (R u1 Z1678 1) 37),Z2765,Z3990⟩,⟨Z790,(R u101 Z1938 101),(R u121 Z2932 121),Z4095⟩,⟨(R u85 Z1060 85),(R Z2219 u123 123),Z3323,(R u85 Z1060 85)⟩⟩,⟨⟨Z181,Z1358,(R (R Z2615 u59 59) u179 179),Z3904⟩,⟨Z546,(R u36 Z1770 36),Z2813,Z4011⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1998 101),Z3052,(R Z4135 u112 112)⟩,⟨(R u85 Z1104 85),(R u101 Z2322 101),Z3488,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,(R Z2404 u15 15),Z3608⟩,⟨Z404,(R (R (R Z1549 u78 78) u96 96) u126 126),(R u36 Z2655 36),Z3934⟩,⟨Z613,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2862,Z4040⟩,⟨Z956,(R u57 Z2080 57),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z4161⟩⟩,⟨⟨Z87,(R u57 Z1239 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3701⟩,⟨Z476,Z1597,(R Z2699 u100 100),(R Z3955 u78 78)⟩,⟨(R u79 Z756 79),Z1905,Z2908,Z4083⟩,⟨Z1028,(R u106 Z2169 106),(R Z3260 u123 123),Z1028⟩⟩,⟨⟨Z141,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2583,Z3823⟩,⟨Z522,(R u101 (R u65 Z1704 65) 101),(R u62 Z2771 62),Z3998⟩,⟨(R u32 Z794 32),(R u37 Z1959 37),(R u121 Z2940 121),Z4101⟩,⟨(R u85 Z1065 85),(R u106 Z2252 106),Z3328,(R u85 Z1065 85)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2620 u59 59) u179 179),Z3913⟩,⟨(R u79 Z551 79),Z1782,Z2824,(R Z4017 u20 20)⟩,⟨Z903,(R u36 Z2016 36),(R (R Z3100 u92 92) u123 123),(R Z4140 u112 112)⟩,⟨(R u85 Z1111 85),Z2333,Z3496,(R u85 Z1111 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
