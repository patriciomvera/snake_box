import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2750367 : Store4 := (node (node (node (node (node (lf 57349) (lf 8389107765) (lf 68727732019261) (lf 57349)) (node (lf 3556941843) (lf 14631420108) (lf 3522857) (lf 3556941843)) (node (lf 99517145063557) (lf 1810525) (lf 3457381) (lf 99517145063557)) (node (lf 12819226791) (lf 1941613) (lf 12819226791) (lf 12819226791))) (node (node (lf 11074183301) (lf 1135011022429847708) (lf 1720444884832075870) (lf 11074183301)) (node (lf 117110136348821) (lf 6107619411) (lf 3424567) (lf 117110136348821)) (node (lf 127004935774343) (lf 69825364451415) (lf 3252619) (lf 127004935774343)) (node (lf 3959857203) (lf 140203773452495) (lf 3959857203) (lf 3959857203))) (node (node (lf 2751537159) (lf 21475344432) (lf 3187075) (lf 2751537159)) (node (lf 121508719763613) (lf 121510330671253) (lf 3457353) (lf 121508719763613)) (node (lf 8560118009301034107016) (lf 59930162274341) (lf 3359103) (lf 8560118009301034107016)) (node (lf 101716973625493) (lf 2056403) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 13892968591) (lf 6912794631) (lf 3408153) (lf 13892968591)) (node (lf 999903581619536014) (lf 999917878962176198) (lf 3408215) (lf 999903581619536014)) (node (lf 11611185293) (lf 1612349146651181094) (lf 136353669906516) (lf 11611185293)) (node (lf 4094124083) (lf 140754200363192) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 1204357) (lf 68723570810925) (lf 1711436585126035516) (lf 1204357)) (node (lf 5704491029) (lf 15906611405) (lf 3260715) (lf 5704491029)) (node (lf 125906229502117) (lf 1567320846287716380) (lf 3424615) (lf 125906229502117)) (node (lf 16040452239) (lf 1639378441399468076) (lf 16040452239) (lf 16040452239))) (node (node (lf 2617319431) (lf 516143) (lf 141304358985967) (lf 2617319431)) (node (lf 14429642899) (lf 14295916691) (lf 3375425) (lf 14429642899)) (node (lf 1384489) (lf 14967070935) (lf 3449251) (lf 1384489)) (node (lf 12550840499) (lf 131407076245678) (lf 12550840499) (lf 12550840499))) (node (node (lf 335881) (lf 5704818693) (lf 3293443) (lf 335881)) (node (lf 8117414157133615939724) (lf 990909030104334484) (lf 3195211) (lf 8117414157133615939724)) (node (lf 1532079) (lf 1603340847750348836) (lf 3473791) (lf 1532079)) (node (lf 846776247694688404) (lf 1728691) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 96767761825932) (lf 118211393151111) (lf 3522841) (lf 96767761825932)) (node (lf 29140078370853) (lf 999917328870719638) (lf 3539287) (lf 29140078370853)) (node (lf 8707709976289488437388) (lf 127008828350631) (lf 1867876) (lf 8707709976289488437388)) (node (lf 12819325107) (lf 8523849851) (lf 12819325107) (lf 12819325107)))) (node (node (node (lf 2483101701) (lf 139100906021045) (lf 141304224653501) (lf 2483101701)) (node (lf 46732801187861) (lf 13893165199) (lf 3375413) (lf 46732801187861)) (node (lf 1368103) (lf 139103053766813) (lf 3309933) (lf 1368103)) (node (lf 401455) (lf 139104127393965) (lf 401455) (lf 401455))) (node (node (lf 13355786375) (lf 8523341871) (lf 1153061709118423230) (lf 13355786375)) (node (lf 2293768) (lf 1531274456545771588) (lf 3506497) (lf 2293768)) (node (lf 101716168335525) (lf 17114587351) (lf 3219847) (lf 101716168335525)) (node (lf 1482805) (lf 1007715) (lf 1482805) (lf 1482805))) (node (node (lf 10537246853) (lf 117111747289221) (lf 3449251) (lf 10537246853)) (node (lf 14966595739) (lf 1540282755446358086) (lf 3342667) (lf 14966595739)) (node (lf 4094042157) (lf 1062977070778040516) (lf 117658213859356) (lf 4094042157)) (node (lf 20804255794) (lf 3080313) (lf 20804255794) (lf 20804255794))) (node (node (lf 10134659219) (lf 4765294601) (lf 3309861) (lf 10134659219)) (node (lf 55528088969221) (lf 16644776148) (lf 3293533) (lf 55528088969221)) (node (lf 7449485359) (lf 1044962122311188646) (lf 2080894) (lf 7449485359)) (node (lf 9224227824150620029082) (lf 8523833403) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 11074084997) (lf 139100905971869) (lf 1153060609606779068) (lf 11074084997)) (node (lf 117108525670547) (lf 1728595) (lf 3506485) (lf 117108525670547)) (node (lf 6912598055) (lf 139103053652125) (lf 3441009) (lf 6912598055)) (node (lf 11879702697) (lf 8523735143) (lf 11879702697) (lf 11879702697))) (node (node (lf 13355901063) (lf 175926021685296) (lf 17249059068) (lf 13355901063)) (node (lf 12550643867) (lf 121510330785989) (lf 3342663) (lf 12550643867)) (node (lf 6789194545579406164104) (lf 6913040483) (lf 3441021) (lf 6789194545579406164104)) (node (lf 1387137825643986964) (lf 811059) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 112711552966797) (lf 125358017388676) (lf 3383707) (lf 112711552966797)) (node (lf 12819030159) (lf 122610110881991) (lf 3473749) (lf 12819030159)) (node (lf 7315365933) (lf 1062977070777794724) (lf 125355600674856) (lf 7315365933)) (node (lf 12416614568) (lf 141303956185273) (lf 12416614568) (lf 12416614568))) (node (node (lf 12013723795) (lf 2703450) (lf 3408169) (lf 12013723795)) (node (lf 10773348923201055662084) (lf 14967087323) (lf 3309923) (lf 10773348923201055662084)) (node (lf 4228243471) (lf 128108608659625) (lf 4228243471) (lf 4228243471)) (node (lf 8389107771) (lf 17114816731) (lf 8389107771) (lf 8389107771))))) (node (node (node (node (lf 155655) (lf 4094009373) (lf 1711436586065690716) (lf 155655)) (node (lf 5704425491) (lf 14832738501) (lf 3162411) (lf 5704425491)) (node (lf 125906229469349) (lf 68725718605909) (lf 3506533) (lf 125906229469349)) (node (lf 11745419407) (lf 8389501029) (lf 11745419407) (lf 11745419407))) (node (node (lf 13221666949) (lf 1564735) (lf 1720444884832075838) (lf 13221666949)) (node (lf 117110136283269) (lf 5839151123) (lf 3473719) (lf 117110136283269)) (node (lf 127005338427527) (lf 192420910940246) (lf 3375481) (lf 127005338427527)) (node (lf 3557187603) (lf 140203773452463) (lf 3557187603) (lf 3557187603))) (node (node (lf 73735) (lf 21475328048) (lf 3195139) (lf 73735)) (node (lf 6936696433977169445004) (lf 990910679573217476) (lf 3490121) (lf 6936696433977169445004)) (node (lf 163831125229612) (lf 1603340847750594628) (lf 3383707) (lf 163831125229612)) (node (lf 846777897163571364) (lf 2056371) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 792721504878035080) (lf 56630687883271) (lf 3424537) (lf 792721504878035080)) (node (lf 999903581216882830) (lf 999917878962176150) (lf 3424599) (lf 999903581216882830)) (node (lf 15906218149) (lf 1612345298024710182) (lf 139652204838996) (lf 15906218149)) (node (lf 12819341499) (lf 140754200232120) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 1204359) (lf 68723570810909) (lf 141304224768237) (lf 1204359)) (node (lf 3556941829) (lf 15906480269) (lf 3309867) (lf 3556941829)) (node (lf 125906229436549) (lf 1567320846287667228) (lf 3457383) (lf 125906229436549)) (node (lf 8781505959783715618958) (lf 139104127590605) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 4764803079) (lf 1040447) (lf 141304358887647) (lf 4764803079)) (node (lf 14429642887) (lf 14698602707) (lf 3408193) (lf 14429642887)) (node (lf 1333091880732508196) (lf 17114587355) (lf 3473785) (lf 1333091880732508196)) (node (lf 12148170899) (lf 139654017433774) (lf 12148170899) (lf 12148170899))) (node (node (lf 11342520455) (lf 6778560517) (lf 3326211) (lf 11342520455)) (node (lf 8117414155484147122316) (lf 990910679573102740) (lf 3244363) (lf 8117414155484147122316)) (node (lf 12483674284) (lf 130307766132933) (lf 3539327) (lf 12483674284)) (node (lf 846777897163456660) (lf 137454121795762) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 96767761825928) (lf 127008023044231) (lf 3293467) (lf 96767761825928)) (node (lf 55528357437477) (lf 136903762043093) (lf 3178845) (lf 55528357437477)) (node (lf 1433647) (lf 131407143297191) (lf 1884262) (lf 1433647)) (node (lf 16845889723) (lf 8389615707) (lf 16845889723) (lf 16845889723)))) (node (node (node (lf 2483200005) (lf 139100906021021) (lf 141304224522429) (lf 2483200005)) (node (lf 46732801122309) (lf 16040845519) (lf 3391797) (lf 46732801122309)) (node (lf 3154452519) (lf 139103053717709) (lf 3285391) (lf 3154452519)) (node (lf 3288703017) (lf 130307430383788) (lf 3288703017) (lf 3288703017))) (node (node (lf 11208351879) (lf 17114325179) (lf 1153061708313116862) (lf 11208351879)) (node (lf 18790645768) (lf 1531274456545771540) (lf 3522881) (lf 18790645768)) (node (lf 101716705222823) (lf 17114587343) (lf 3375485) (lf 101716705222823)) (node (lf 33538661720085) (lf 1007699) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 11611119757) (lf 125907840311429) (lf 3482023) (lf 11611119757)) (node (lf 10805764239) (lf 188022797295698) (lf 3375445) (lf 10805764239)) (node (lf 7315267629) (lf 1062977070778040484) (lf 1277980) (lf 7315267629)) (node (lf 20804157478) (lf 3080313) (lf 20804157478) (lf 20804157478))) (node (node (lf 10403094675) (lf 581641) (lf 3211559) (lf 10403094675)) (node (lf 55528894341157) (lf 6376104027) (lf 3211615) (lf 55528894341157)) (node (lf 4228243495) (lf 1071984270166769830) (lf 139653278580836) (lf 4228243495)) (node (lf 1548349) (lf 17114833147) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13221568645) (lf 139100905906333) (lf 1139548160517701820) (lf 13221568645)) (node (lf 117110136283283) (lf 5839167571) (lf 3522869) (lf 117110136283283)) (node (lf 6912532487) (lf 995415378645057692) (lf 3457393) (lf 6912532487)) (node (lf 11879686313) (lf 7449927727) (lf 11879686313) (lf 11879686313))) (node (node (lf 13356032135) (lf 175926021685296) (lf 17249059064) (lf 13356032135)) (node (lf 14698127515) (lf 117112149942421) (lf 3375433) (lf 14698127515)) (node (lf 8560118009301034123428) (lf 194620404039779) (lf 3473789) (lf 8560118009301034123428)) (node (lf 1387141674136010772) (lf 679987) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 1171591) (lf 1630279) (lf 3358995) (lf 1171591)) (node (lf 855771900466610318) (lf 122610110881943) (lf 3490133) (lf 855771900466610318)) (node (lf 12685025453) (lf 1892455) (lf 139649252048936) (lf 12685025453)) (node (lf 16644513960) (lf 141303956054201) (lf 16644513960) (lf 16644513960))) (node (node (lf 7748434236364146507923) (lf 1695949) (lf 3424553) (lf 7748434236364146507923)) (node (lf 10773348927599370608644) (lf 16846135515) (lf 3375461) (lf 10773348927599370608644)) (node (lf 91277957943850287122137102) (lf 136904835915945) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68723570860085) (lf 17114816699) (lf 68723570860085) (lf 68723570860085))))) (node (node (node (node (lf 141838207991812) (lf 8389107757) (lf 1711436586065690684) (lf 141838207991812)) (node (lf 1946329093) (lf 15906480325) (lf 3195179) (lf 1946329093)) (node (lf 125905424130181) (lf 68725718556701) (lf 3359079) (lf 125905424130181)) (node (lf 16040452263) (lf 7315693613) (lf 16040452263) (lf 16040452263))) (node (node (lf 13221798021) (lf 516155) (lf 1720444884831944766) (lf 13221798021)) (node (lf 810733704834072708) (lf 14430150867) (lf 3506487) (lf 810733704834072708)) (node (lf 95668787273862) (lf 192422991355994) (lf 3408249) (lf 95668787273862)) (node (lf 483379) (lf 131407143362735) (lf 483379) (lf 483379))) (node (node (lf 2751537157) (lf 1613893) (lf 3227907) (lf 2751537157)) (node (lf 8117288054694580748428) (lf 990910679573217428) (lf 3539273) (lf 8117288054694580748428)) (node (lf 1433773) (lf 1603340847750594596) (lf 3408255) (lf 1433773)) (node (lf 846777897163571348) (lf 1859795) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 87970460827784) (lf 1468229559387742214) (lf 3473689) (lf 87970460827784)) (node (lf 1319069) (lf 972895731106496662) (lf 3473751) (lf 1319069)) (node (lf 15906349229) (lf 1612349146650951718) (lf 1753174) (lf 15906349229)) (node (lf 12685107355) (lf 136904768684216) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 9798992004) (lf 68723570745373) (lf 141304224768189) (lf 9798992004)) (node (lf 5704425477) (lf 14966972615) (lf 3326251) (lf 5704425477)) (node (lf 810742502202318980) (lf 139103053766869) (lf 3539303) (lf 810742502202318980)) (node (lf 1450033) (lf 139104127590573) (lf 1450033) (lf 1450033))) (node (node (lf 4765048839) (lf 8523341871) (lf 1153061709118554334) (lf 4765048839)) (node (lf 2293780) (lf 14430134419) (lf 3440961) (lf 2293780)) (node (lf 1333091880732508168) (lf 140202699579599) (lf 3539321) (lf 1333091880732508168)) (node (lf 12550824083) (lf 909421) (lf 12550824083) (lf 12550824083))) (node (node (lf 11342520453) (lf 55531042021381) (lf 3350935) (lf 11342520453)) (node (lf 8117414157133615890572) (lf 1761367) (lf 3260747) (lf 8117414157133615890572)) (node (lf 1417261) (lf 128108474179749) (lf 98966515908636) (lf 1417261)) (node (lf 4228276263) (lf 2039929) (lf 4228276263) (lf 4228276263))) (node (node (lf 96767761809544) (lf 117661570228358) (lf 3178789) (lf 96767761809544)) (node (lf 29139809902597) (lf 14564376788) (lf 3244381) (lf 29139809902597)) (node (lf 3288719399) (lf 1071984270166999238) (lf 2031736) (lf 3288719399)) (node (lf 12550824091) (lf 8389615675) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 4630683653) (lf 103915996946589) (lf 1153060609606910172) (lf 4630683653)) (node (lf 83418980840616371454885892) (lf 16040714383) (lf 3424565) (lf 83418980840616371454885892)) (node (lf 2751782919) (lf 121510330736797) (lf 3375473) (lf 2751782919)) (node (lf 401453) (lf 138554371571884) (lf 401453) (lf 401453))) (node (node (lf 13355835527) (lf 17114325167) (lf 1148555359906676926) (lf 13355835527)) (node (lf 1270064576834273307) (lf 1531270608053633044) (lf 3547567) (lf 1270064576834273307)) (node (lf 101716168335497) (lf 1144036915530088654) (lf 3391869) (lf 101716168335497)) (node (lf 1387141674136125476) (lf 1007667) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 13758603405) (lf 125908377182341) (lf 3514795) (lf 13758603405)) (node (lf 12819112087) (lf 188022327492678) (lf 3391829) (lf 12819112087)) (node (lf 4094009381) (lf 1044961022799544484) (lf 139648446742556) (lf 4094009381)) (node (lf 20804255782) (lf 3080313) (lf 20804255782) (lf 20804255782))) (node (node (lf 12013707411) (lf 565257) (lf 3309863) (lf 12013707411)) (node (lf 55528894275589) (lf 6376087635) (lf 3318163) (lf 55528894275589)) (node (lf 3154436111) (lf 1071983720075411622) (lf 139653412798566) (lf 3154436111)) (node (lf 4094124085) (lf 16980599003) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 11074117765) (lf 851282596235411612) (lf 1153060608667254972) (lf 11074117765)) (node (lf 99516339626117) (lf 6107603027) (lf 3359031) (lf 99516339626117)) (node (lf 10847144907794660253702) (lf 1135028616763637916) (lf 3482023) (lf 10847144907794660253702)) (node (lf 1466419) (lf 8523735087) (lf 1466419) (lf 1466419))) (node (node (lf 7305658333200028598407) (lf 21475344444) (lf 17249042680) (lf 7305658333200028598407)) (node (lf 1286173) (lf 121510599237781) (lf 3408201) (lf 1286173)) (node (lf 8560081976655523119240) (lf 15504023779) (lf 3506557) (lf 8560081976655523119240)) (node (lf 101716973740181) (lf 1666398938913718322) (lf 101716973740181) (lf 101716973740181))) (node (node (lf 1433743) (lf 6912925767) (lf 3277077) (lf 1433743)) (node (lf 999887088542466190) (lf 119311441649815) (lf 3539285) (lf 999887088542466190)) (node (lf 15906250925) (lf 61029808136231) (lf 1474612) (lf 15906250925)) (node (lf 1531963) (lf 136904835801273) (lf 1531963) (lf 1531963))) (node (node (lf 1220629) (lf 1794253) (lf 3457321) (lf 1220629)) (node (lf 99517413531813) (lf 16846151899) (lf 3391845) (lf 99517413531813)) (node (lf 11879702695) (lf 136904835899561) (lf 11879702695) (lf 11879702695)) (node (lf 4094074925) (lf 1144052860663316666) (lf 4094074925) (lf 4094074925))))) (node (node (node (node (lf 1106053) (lf 8389107741) (lf 1711436586065559612) (lf 1106053)) (node (lf 3557007381) (lf 13758931085) (lf 3244331) (lf 3557007381)) (node (lf 99517413499013) (lf 1567303803656110108) (lf 3408231) (lf 99517413499013)) (node (lf 16040583343) (lf 8389500973) (lf 16040583343) (lf 16040583343))) (node (node (lf 1105927) (lf 8523341883) (lf 1720444884026638398) (lf 1105927)) (node (lf 954862087049461892) (lf 14698586323) (lf 3522871) (lf 954862087049461892)) (node (lf 126455515504774) (lf 140202699612375) (lf 3424633) (lf 126455515504774)) (node (lf 417811) (lf 140203773255855) (lf 417811) (lf 417811))) (node (node (lf 73733) (lf 6778691653) (lf 3252619) (lf 73733)) (node (lf 8117414157133615939732) (lf 972894631594852500) (lf 3162443) (lf 8117414157133615939732)) (node (lf 1532077) (lf 1603336999258325028) (lf 3441023) (lf 1532077)) (node (lf 828761849185206420) (lf 1859763) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 96766553849992) (lf 127008023109831) (lf 3490073) (lf 96766553849992)) (node (lf 1351717) (lf 999917878962077846) (lf 3490135) (lf 1351717)) (node (lf 15906218125) (lf 128108608413863) (lf 126458199326806) (lf 15906218125)) (node (lf 16845873339) (lf 2056315) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 1409359877) (lf 103916399665309) (lf 141304224653533) (lf 1409359877)) (node (lf 5704687637) (lf 16040714439) (lf 3457327) (lf 5704687637)) (node (lf 1026915284316102788) (lf 121510733455517) (lf 3178861) (lf 1026915284316102788)) (node (lf 3288719401) (lf 130307497500845) (lf 3288719401) (lf 3288719401))) (node (node (lf 11208302727) (lf 8523341883) (lf 1153061709118554302) (lf 11208302727)) (node (lf 18790645768) (lf 1744981) (lf 3473729) (lf 18790645768)) (node (lf 1333091880732491784) (lf 14967038159) (lf 3187075) (lf 1333091880732491784)) (node (lf 102266662445202) (lf 202317522370608) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 92368171745412) (lf 125908377247941) (lf 3416479) (lf 92368171745412)) (node (lf 12819112091) (lf 52232641470535) (lf 3293515) (lf 12819112091)) (node (lf 3288703013) (lf 130307497435301) (lf 116558702215196) (lf 3288703013)) (node (lf 170428463464486) (lf 3080313) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 10109185075051814354963) (lf 126457663250566) (lf 3227941) (lf 10109185075051814354963)) (node (lf 55528894308389) (lf 16644776150) (lf 3277149) (lf 55528894308389)) (node (lf 4228259887) (lf 1071984270166999206) (lf 2064508) (lf 4228259887)) (node (lf 16845856923) (lf 8523833435) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 4630814725) (lf 139100905971885) (lf 1153060609606910140) (lf 4630814725)) (node (lf 99516339626131) (lf 1071978770998018190) (lf 3473717) (lf 99516339626131)) (node (lf 6912548903) (lf 139103053717661) (lf 3408241) (lf 6912548903)) (node (lf 401449) (lf 1957999) (lf 401449) (lf 401449))) (node (node (lf 11208417415) (lf 4228358193) (lf 141304359002361) (lf 11208417415)) (node (lf 10537361555) (lf 1531274456545656852) (lf 3211591) (lf 10537361555)) (node (lf 128105521160329) (lf 1859683) (lf 3416479) (lf 128105521160329)) (node (lf 1387141674136125460) (lf 811091) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 95118293049477) (lf 116561924366468) (lf 3547567) (lf 95118293049477)) (node (lf 12819062935) (lf 188022797295686) (lf 3424597) (lf 12819062935)) (node (lf 7315234853) (lf 1062975421309026468) (lf 1376296) (lf 7315234853)) (node (lf 136901614280873) (lf 3080313) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 14161191059) (lf 180324605132808) (lf 3375401) (lf 14161191059)) (node (lf 10773132750418941878276) (lf 6376087579) (lf 3514795) (lf 10773132750418941878276)) (node (lf 7449468967) (lf 136904835916005) (lf 7449468967) (lf 7449468967)) (node (lf 4094124061) (lf 16980598971) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 13221601413) (lf 1135011022429913260) (lf 2089087) (lf 13221601413)) (node (lf 117108525670533) (lf 5704933395) (lf 3408183) (lf 117108525670533)) (node (lf 127005338443943) (lf 1826911) (lf 3359091) (lf 127005338443943)) (node (lf 434227) (lf 69826438291503) (lf 434227) (lf 434227))) (node (node (lf 1122313) (lf 175926021685296) (lf 3162371) (lf 1122313)) (node (lf 121508719730843) (lf 119311307415701) (lf 3424585) (lf 121508719730843)) (node (lf 8560118009301034123400) (lf 1876069) (lf 3539325) (lf 8560118009301034123400)) (node (lf 103916265447573) (lf 2056419) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 1695887) (lf 5839052807) (lf 3375385) (lf 1695887)) (node (lf 999903581619568782) (lf 118211661586583) (lf 3359063) (lf 999903581619568782)) (node (lf 12684992677) (lf 1612349146651181126) (lf 1736788) (lf 12684992677)) (node (lf 4228358203) (lf 140754200363224) (lf 4228358203) (lf 4228358203))) (node (node (lf 1946329107) (lf 1794255) (lf 3506473) (lf 1946329107)) (node (lf 125905692598437) (lf 9224371956933029675162) (lf 3424613) (lf 125905692598437)) (node (lf 16040468655) (lf 128108541542568) (lf 16040468655) (lf 16040468655)) (node (lf 4094074909) (lf 2072701) (lf 4094074909) (lf 4094074909))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15de04e81010395 0xb4a2bcc3e90849 0x14dc27e457b8536 0xb5a2bfc5170afb) (w 0x2c422f845909be 0x160e04781b68b03 0xcb41704585833e 0x16262a184de8b0f)) (q (w 0xee40e9458b8976 0x115428584a506c6 0xb5c27284e708a6 0x1272229c25d022e) (w 0x163e22f858d8a86 0x16460cf80ad03a2 0x14dc29a4593811e 0x165e1cc84228b2b))) (q (q (w 0x72408180fd0725 0x16661e482bb050a 0x117a2cdc3c10859 0xed40e8459d8b12) (w 0x151c252859f884a 0x138c273845108aa 0x168e1dd82d28b43 0x8c2d2c0990019)) (q (w 0xb122d3c2c3058a 0x7422d4c4150782 0xfcc20a45ab833e 0x16be2a185408b5b) (w 0x21c0db45b18a66 0xeec2dac1ff0b67 0x16e621b85ac8b6f 0x148a2ddc33906bd)))) (q (q (q (w 0x16f61e985410a86 0x13222dfc5370955 0xfcc20c45c18a62 0x116428f83bc8b87) (w 0x147e21b83de877b 0x13922e2c5290929 0xd1a2e3c50b0a3a 0x14dc26a45c9876e)) (q (w 0x17362df84928b97 0x14a426b42398472 0x17461f984168b9f 0xf22e9c22b0849) (w 0x150c25445d58242 0x17662c684a88baf 0x52a2edc241039e 0x5d40e745dd81fa))) (q (q (w 0x67c0dc417582f2 0x122c27a84ce82f3 0x7122efc14304f2 0x178e04d85e18356) (w 0x12322f2c09b0019 0x1492246c143089a 0x179e1e984930a6e 0x86420c45e982f2)) (q (w 0x17b618b82c48bd7 0xc3c2f7c3150501 0x17ce29b84928be3 0x136c2fac4f70931) (w 0x13622fbc2b50372 0xad42fcc5010a3a 0x8640e245fb868e 0x15062eb85408bfb))))) (q (q (q (q (w 0x136a2ebc5cd0485 0x10dc1f045ff89ee 0x180e0eb83e08c03 0x149e25685290a4d) (w 0x181e120860587a2 0xad2282c5430a09 0x122c0a146098776 0x182e090813e8917)) (q (w 0x74a2ecc5d90479 0x14e2306c459093a 0x183e0db85c58b8a 0x14e22d3c5f10b4d) (w 0x171420346118a52 0x179605185e48b8b 0x18a309c1970485 0x634121461580a2))) (q (q (w 0x73c2c685328c2f 0x18661f4822b080e 0x73a30dc22b039d 0x14d230ec22b0bb2) (w 0x187e11e85bf8b7e 0x188623d85290959 0x4aa311c2850729 0xa942d3412b81ce)) (q (w 0x138a2d3c03b04da 0xb442a384e38a52 0x12fe29484be85a3 0x1282312c3f30859) (w 0x73c250c5470a52 0x14842224627884a 0x18ae00284870c53 0xd441aa81630729)))) (q (q (q (w 0x104415f81ca8c5b 0x18be081835306aa 0x11ea10bc2170295 0x84410b447b8a52) (w 0x1431484ca842f 0x17740e3462984f2 0x18ce0cf81b48c63 0x12f231ac3b10689)) (q (w 0x176a31bc4d50a6e 0xc4417f45db8456 0x6a40a546398176 0x18f611582408c77) (w 0x73a31fc38b06a5 0x67c0e746418772 0x84c10d814a8c87 0x112e226844a8427))) (q (q (w 0x5041aa815d0c45 0x11360eb810306a6 0xac4311c3b70685 0x135622784d509fa) (w 0x139a27ec5890a65 0x1782273c4a509ee 0x15dc00685e1812e 0x191e1f484028c8b)) (q (w 0xf2a324c22b0c85 0x8042c2464b87ea 0x193e10081b68c9b 0x8f230fc61f080d) (w 0x8042e6c1b70b9a 0x10b2328c08f033e 0xb641ef465385b2 0xbac1ef46558866)))))) (q (q (q (q (q (w 0x116424e86428caf 0x190e100823d0952 0x81c2a6805300cd 0x127422c84a9047a) (w 0x9b2321c64303aa 0x4cc0924659851a 0x1964219413382fa 0x196e1fd814a8cb3)) (q (w 0x80412185bf0809 0x197e27381d28cbb 0x1012330c19f05ae 0x19961008663870e) (w 0x11fc333c4f70985 0x11a622b84688cd3 0xe0c32e466b8166 0x91c15b465d832e))) (q (q (w 0x19be12382b08cdb 0x14e22a6c0890a99 0xecc15945cf8b9e 0x14e426d8671880e) (w 0x125424c845108aa 0x1224ac58508ab 0xaca222c447088a 0x14e41dd845109ae)) (q (w 0x111e22a8407036e 0x111a26dc4610165 0xe0c20144478402 0x19d602480b28ce7) (w 0x9da33bc3830685 0x23c22346798092 0x120622b8480888f 0x32253c457094d)))) (q (q (q (w 0x7142bb867b8356 0x19fe08f814a8cfb 0x126a340c08f02f1 0x18ac0a1445788ae) (w 0x18ae14282568937 0x11341a983550036 0x11540db46838206 0x111c100808f076a)) (q (w 0x11561dd81d2888f 0x10d2243c4870285 0xed41f381cf0446 0x114424e85390806) (w 0x114626984d708b2 0x9e222cc3b10685 0x83c0a544cb8996 0x75c33e820f842a))) (q (q (w 0x714080867a89af 0x79c318467b8396 0x147428d41e78786 0xfcc32983de8a37) (w 0xcac05d82fe8c63 0xe3c1a9465387f2 0xfec09882810296 0x604216812507f2)) (q (w 0xf7c1f0865505b2 0x14dc23041318076 0x18240dc45378926 0x6600c804e8c13) (w 0x6e2027c15f0389 0x1474260467d811e 0x1532342c4650983 0x8ac2c9454d811e))))) (q (q (q (q (w 0x18de31b82b48b27 0x7c2343c4ad0481 0xe341a941f18172 0x7542c780b08d13) (w 0x1a2e2e584608b1f 0x10fe220843f0009 0xf92220c1d70c89 0x147423e464585da)) (q (w 0xb52346c46508fb 0x1a46056868f8b3a 0x67c349c65f05a9 0x1a5e34580ac8d2b) (w 0x75c32246998566 0x135e26b81248d37 0x12b4231c52908c5 0x90434fc0ad0d3b))) (q (q (w 0x1a8e1f9842e8d43 0x6e2352c22303a9 0x11c05946a78a6e 0x1aae0cf81d28d53) (w 0x6ac164801b0019 0x56c0e381410792 0x1ab62f2867b01fa 0xf2c08082a90019)) (q (w 0x1ab431d85e5038e 0x9ec13f84d7063a 0xf940f382eb04da 0xd9c08f81d70cf6) (w 0x79e01d85e506d2 0xb5226bc03b0249 0x9541aa445588aa 0x127426f84548cf7)))) (q (q (q (w 0x90c34e80b0893b 0xfa4115861e89bf 0x47c10784408c3f 0x113c29a84028883) (w 0x1ab610084048d3b 0x31a357c08b0165 0xec13646b1816e 0x1ad602980688d67)) (q (w 0x14d40db83b5080d 0x169a227c44f0926 0x6da249c6b305d6 0x14d605684670bea) (w 0x2c22d3c1ff010e 0x2ec06345f58d0a 0x1ce03980dc8177 0x7b60f781ed0795))) (q (q (w 0x7be13c85c109e5 0xb5210fc1e5043d 0xfa42e944e789ce 0x60432a86588b83) (w 0x15a232ac03b024a 0x10141c0838306a6 0x80424e85430a66 0x190a32cc5650aba)) (q (w 0xa3414884330446 0xfcc32d856f04da 0x1572321c03b0222 0x10b418f85650cc2) (w 0x4cc12d81110c86 0x4d408f86030076 0x4d61b3836b0caa 0x804307c60f0809))))))) (q (q (q (q (q (q (w 0x15a41c1819f011e 0x4c42ae855f0ade 0x195c198842d07ce 0x180c09a82670c62) (w 0xdac1b483670caa 0x4c62b8836707c2 0x9da09ac28506a5 0x124123812d0cd2)) (q (w 0x11dc2a1849c8c63 0x99c2b28049025a 0x190e0cb825b0222 0x124c2af46558d66) (w 0x124e043808f0aa6 0x6da330c69f0485 0x8040cf84930bae 0x10dc2b78643032e))) (q (q (w 0x19a2ebc1310ae2 0xd541a880190516 0x130c13b82450033 0xa042b4847f09ee) (w 0x1241fc8631025a 0xb6417584350abe 0xd9c136812904b6 0x190c0cb836b06d2)) (q (w 0x4940c0818302fa 0x15c401d81290222 0x6600c862c8c63 0x1794321c2a5058d) (w 0x642b482470abe 0x13dc2618277048a 0x1954024812d08fe 0xda41b3825b0c62)))) (q (q (q (w 0x4940c1817d032e 0xec0948111086e 0x4c42b885d70aba 0x5f610382428033) (w 0x6d41d980e70cb1 0x1574100819f0d2a 0x159424e85430922 0x60c0f3869a8307)) (q (w 0xda41b3825b0222 0x642ab84370ade 0xada0c1c1310ae2 0xb641c1824708a2) (w 0xf942b48089060a 0x75c341855f0aa6 0xec08881e70882 0x15bc1b5836906ce))) (q (q (w 0x60c00c8557086e 0x14d200cc1310ae2 0x1574100819f0926 0x99c21b856f0032) (w 0x6609885710306 0xbb2098c2eb07c9 0x124096418384ce 0xb541db835e83cf)) (q (w 0x18603080de86cf 0x151a1b4c3990841 0xcf41b8436b8a52 0x14c066442186ee) (w 0x11461d1814a8883 0xad2249c61109fd 0xd5a24ec2470b92 0x171c16a44c3848a))))) (q (q (q (q (w 0x39c0e5436586ca 0x172614783aa8a6b 0xeba2ebc58b04ed 0xec41af457f8afe) (w 0x13fe29484fe8bcb 0x14222fcc5f90685 0x1474285436b86d6 0x18461c184048a17)) (q (w 0x1402318c2750691 0x162429145018a3a 0x195614d83cf05a6 0xdb232cc245068d) (w 0x1f429a4669872e 0x1a0e05c80c68a6b 0x70a018c03106e1 0xf1c0e34695878e))) (q (q (w 0x112e22580048d37 0x109a34fc1490441 0xce41b045418a82 0x13e02781c68d67) (w 0x10d231bc63704ed 0x12d425946b7872e 0xd8a11fc23f0967 0x101a25ac25d0672)) (q (w 0x9741b246b987d2 0xdac21343658732 0x142629485088d77 0xd4a294c17f0cb5) (w 0x8cc21846bd82ba 0x43a35fc65b0296 0x1200ec01d02c2 0x110c00241618892)))) (q (q (q (w 0x1be22d806e800b 0x50a221c4830285 0x12240a14449890a 0x5ee247817a8287) (w 0x9e222dc4c704f1 0x133413c44838992 0x12262678278890b 0xcea13cc4d104f1)) (q (w 0x150c037433b89f2 0x5ee28e817a80df 0x110a233c4f708cd 0x14bc22d44438a5e) (w 0x16298800488b7 0x120a224c5310891 0x148423744838a62 0x50e289814288df))) (q (q (w 0x11aa242c5130909 0x13d4278446b89ea 0x58627a8160891f 0x1132244c4f50911) (w 0x1814121444d86fa 0x68c0d0849a898f 0x12ac2be83448347 0xe0c32e82430762)) (q (w 0x129c0e844c981de 0x59420c44cd8a96 0x8f2268c393099f 0x1112278c3d30a4e) (w 0xb4c16b82a304be 0x13de123857289eb 0x15ea268c4d10829 0x56c29444f98b42)))))) (q (q (q (q (q (w 0x65c10084c88a27 0x14761f885d28993 0x148614f829d0c51 0xd1a293c089056d) (w 0xedc0e5852981ce 0x14be15b82b100fa 0xc640b1c1630725 0x172c2be852e8a63)) (q (w 0x150e17583e28a5f 0x106a2e9c3f30861 0x45c35946058786 0x7c60d481f08cbb) (w 0x1b061cb831f0859 0xfd419482ab0c71 0xab4054807a8c73 0x1ee04b80b70356))) (q (q (w 0xe22361c4690161 0x742288c4890a22 0x11f429546c5834e 0xcc42e946c787ae) (w 0x1b2e1dd81d08d93 0x1062361c0490d85 0x9412c46cd87ee 0x45c1b146cf850a)) (q (w 0x1b4e05082c48da3 0xa2420c46d5862e 0x1b6605182c48daf 0xd7a03fc07f02c1) (w 0x73a36dc3390732 0x4540e946dd876a 0x1b8602980628dbf 0x18422cfc5af0b3d)))) (q (q (q (w 0x7c12c46e387d2 0x28406682c9050e 0x5bc0b884228dcb 0x5bc0b686dd02e3) (w 0x1b9e22c840282db 0x1ba6022808d0165 0x2c4375c4690a59 0xd0a377c3d50ddb)) (q (w 0xf0c20c46f18672 0x1bac1eb46f38392 0xf5c361852c8dd7 0x116622c84048d87) (w 0x2c237ac0250019 0x10f421840418082 0x3c4022812e8def 0x2cc346812e808b))) (q (q (w 0x1b1e363812e8df3 0x1bee15280a10591 0x122a1f8c3f10845 0x4b237ec18f0326) (w 0x8f2310c2410c42 0xa7415846ff8966 0x15062a082408e03 0x167a381c3f70835)) (q (w 0x92c13b459f8b1a 0x124e24983428e0b 0x34e03680d300cd 0xb14163828304b1) (w 0x1c26004809b0e0f 0x1432385c24504ed 0x172c15a470d894e 0xa9417582c48e1f))))) (q (q (q (q (w 0x1c4e2a584268e23 0x2c238ac4370ba1 0x1c5e096868d8d1a 0x135238cc4370ba5) (w 0x1c5420c83810602 0xf0c0e344d587e6 0x12a42c681d08e37 0x167e115859e8e3b)) (q (w 0xdc41b681850249 0x1c8623186868e3f 0xea2391c1170c41 0x174c3128725830e) (w 0x1b5e36b87148e4f 0x332394c2ad0019 0x83c0e2405580aa 0xf240e4472b8142))) (q (q (w 0x12e4132401d803a 0x9ce13980b08e5b 0x73a397c28504b1 0x74a0e7c2290232) (w 0x122c0b087318236 0x1cd619382e08e67 0xdba07bc15701ed 0x107c1b687378032)) (q (w 0x1cee147826e8e73 0x11621a5c34b09a1 0xbc01844d18706 0xe0c24984088063) (w 0xa3413744938402 0xe64213473d85c6 0x71c027810e8e7f 0xddc19e8350809f)))) (q (q (q (w 0x1d0615282e4821f 0xeba293c2470a4d 0xddc1f04743831a 0xb5c2e3835e8e8b) (w 0x19de19c86768e8f 0xc6a3a4c5c706c5 0x14141b3431b84f6 0xdac21143678b12)) (q (w 0xd9614d83648e97 0xd12311c6230569 0xbd4159474d8672 0x163429142f585e6) (w 0xf2a3a7c1d107a6 0x67c0db4751867a 0xb0c01182c48ea7 0x1d5e2e582b08eab))) (q (q (w 0x72c0e281ab0de9 0x1d5c29246f58592 0x2440db475787a6 0x1d661a782c88123) (w 0x2b23adc3170835 0xbac171475d8b3a 0xb1414182c68ebf 0x125c28083468ec3)) (q (w 0x1c7638e823c8ec7 0xf7a3b2c22b0845 0x11ec0f3476786ee 0xb8a3b4c241095a) (w 0xbac3b5c2e10072 0x10041a1476d854a 0x1dbe05582e88803 0xb523b8c03705c9)))))))) (q (q (q (q (q (q (q (w 0x1242c5c2770b16 0x67c11581d08ee7 0x10b439284308eeb 0x1434253861a8e4b) (w 0x1d3e1da874e8c37 0x1daa3bbc26905d1 0xaa416247798782 0x1df60b383948ef7)) (q (w 0x16d23bfc33d06a9 0x82c2d945b5833e 0x16ce10286628417 0x1daa331c1650729) (w 0xdec1f247818556 0x1e1610084088f07 0x72a389c4a70e25 0x18fc12b84110046))) (q (q (w 0x40c098835506a6 0x1a2c057478783ae 0x1e2613782e08d17 0xf8a3c5c2ab05c5) (w 0xafc1aa478d886e 0x1e3e100823c857f 0x74a3c8c08f0159 0x8cc0f847938b46)) (q (w 0xb8c135872883e3 0x16c2ea472985ce 0x5fc1d545d584d6 0x1e56179827882ff) (w 0x8be11782310bbd 0x1c0a3cbc0250219 0x1ca381c14b0426 0x168c0e8407380e2)))) (q (q (q (w 0x52a3ccc5890b1a 0x106420a816503c6 0x68e0d181b68f37 0xd5a39ac2ab0e69) (w 0x1b7c07c4357871e 0x122c243816108de 0x62414a83a8871f 0x1bae37580ac8f3b)) (q (w 0x97425a85c705ad 0x171e21c83e0896b 0x17523cfc3c9038d 0x1aec1b045d58096) (w 0x1e8600382588d77 0x9b23d1c19703cd 0x1e9e1b787a5851e 0xb1a3d4c5e70369))) (q (q (w 0x95a3d5c24500fa 0xa2c3be47ad804a 0x1d7e152875e8efb 0x1b5a2eac0ab0ba9) (w 0xdf43c346d787e6 0x135621b84d48f0f 0x1b5a384c2a90e11 0x21403f46d7886e)) (q (w 0x1bcc1e0875880ff 0x86418b8419083a 0x1b3c16440858142 0x17ac379841d0782) (w 0x1b3e18b80a10432 0x17aa379c0f50371 0x10721fac3f50622 0x16243c9441d850a))))) (q (q (q (q (w 0x1a3c05747598b1a 0x6e23c9c04904ba 0x16742bd47638ec6 0x19041b0459d815a) (w 0x941a682588c83 0x1ebe12e835e869b 0x1ec62b5865d0aad 0xc923d9c3390f5d)) (q (w 0xb52192c48309e6 0xe8c1b944f384ba 0x10a621483ca8f6b 0x15a23dbc3a30869) (w 0x18d430847b98206 0x1eee1cb818a8c6b 0x1892228c45106e9 0x81420347bd886e))) (q (q (w 0x18611a80608f7f 0x177a3a7c74f0845 0x8fc29f47c18642 0x160e0d08582847f) (w 0x4723e1c3c50591 0x152a23ac16108ea 0xe6435d46ff8dfe 0x58423846bb8672)) (q (w 0x89437e47c581f2 0xd8237ec23d0486 0x129c28281d30772 0x3323e3c52d0a46) (w 0x1072068c0cb01a2 0x21c2a7441d8506 0x59c0b280cc8f93 0x116c275830682cf)))) (q (q (q (w 0x6dc00987c48f97 0x52410e4013836a 0x9ac1b847cd828a 0x7fc04847cf8242) (w 0x1eb63d683528123 0x165a3b7c26b0edd 0x23c05747d187d2 0x1db415287888fa7)) (q (w 0xe1e1c385de8f13 0xeba3eac3b90f5d 0x1e5c1a847d78706 0x1b2c16a479786a6) (w 0x162429684a70fb3 0x5641a247db8a46 0x11bc24347dd82aa 0xfac181840288df))) (q (q (w 0x1f86024812e8fbf 0x177a01dc03b0ee1 0x17642d547718736 0x152c25385aa8bb3) (w 0xd923e8c22b0fa2 0x8dc2cb4365822e 0x14542a48611075e 0x141c282850b0b2a)) (q (w 0x8de1f483990706 0x17042d085a30999 0x173c33745498456 0xb441b445a18806) (w 0xedc28487ae85a3 0xe641b482d10a8e 0x8ac39142d184ba 0x8fe11f86108b47)))))) (q (q (q (q (q (w 0xad201ac03504dd 0x7cc0db45c1848e 0xd1c07b83428e47 0x6860d081b481ef) (w 0x91c380c3030e01 0x3ac0c9812e8f5f 0x1f8e04180ae8327 0x1f96078824d068d)) (q (w 0x11123f3c22707e1 0x8ea3f4c487022a 0xbcc20147eb832e 0x7ec20247ed87d6) (w 0xfa41b447ef87da 0x8140ca823a86d3 0x13c611584f08fe3 0x1156015802908a9))) (q (q (w 0x4743f9c44908e5 0x8b4113848a8feb 0xe642f28596845b 0x1fde1d883608bcb) (w 0xc223fcc2710561 0x1012184c48509de 0x9c4057448587da 0x9c614d82b505aa)) (q (w 0x13be3a7835d03a9 0x6ea3fdc08f0ab9 0x17023fec1fd01e6 0x8d435147ff811e) (w 0x7e424248018746 0x18a612486289007 0x132a01ec05b0079 0x7ec0d048058606)))) (q (q (q (w 0x201e12f86288343 0x432404c2f30611 0x6941de410d871a 0x3ee0ab80fa877b) (w 0x122a1dec3ed0779 0x8bc192480b8452 0xa2c0b38392845f 0xfcc10c80cd0836)) (q (w 0x203611a814a8517 0x1fe2407c3b50369 0x2c414d82d50b96 0x148c2c4852d08d2) (w 0x1dfa3fcc3cf0a4a 0x7f4245477f86f2 0x97c16a481183ea 0x1ede11a87b69027))) (q (q (w 0xc9240ac3110501 0xd223fcc7f905e6 0x40c3bf43498706 0x18e02e80628eff) (w 0x31c02980b90295 0x3e2063c213019a 0xe5c2dd481788da 0xcac19982809033)) (q (w 0x1fe63fc86549037 0x1f1600b81fd0f89 0x8a440ec1910c0d 0x84c341814a903f) (w 0x20860b9811c8d07 0xb408e848308e5 0x1d3c0ea835d02ee 0x112a08ec29b05aa))))) (q (q (q (q (w 0x4723a7c083011a 0x148c2d785890d86 0x14b4253822b0642 0x47632a87f9079e) (w 0x3e232ac39d075d 0x3e60dc81b702aa 0x5561bd87a706e1 0x6e61b885c906dd)) (q (w 0xf923d3c0890aa5 0x15c06147f986fa 0x170e21b85c280af 0xad2344c0ff0d11) (w 0x196c0f8468b8d16 0x1a5c15a41f18296 0x4742b6465b8536 0x1d263a482d48d2f))) (q (q (w 0x1ce232dc2470cb5 0x7c2411c37b0746 0x14f437341f1841e 0xe0c26c85ff0a02) (w 0x18ac1a946e78cde 0x1ecc1d68342904b 0x1b5c1c98714904f 0x47c0cc813a8727)) (q (w 0x20ae23480ac9053 0x13942be850b104d 0x209e19c84f309c2 0x14f426c850109a1) (w 0x134612382b50bfe 0x9e20b8c1710ca9 0xe7423a46558e9e 0x13a2416c423008e)))) (q (q (q (w 0x209c2b5466b8cd6 0xabc12382ed0f06 0x209e34b829b059a 0x97416883b10e8d) (w 0x209c2b442d18732 0xd4c011862a904f 0xdf4322402386aa 0x1a5c16682af104e)) (q (w 0x7441da84228c57 0x180a322c4a70b5e 0x6a42ee4827886e 0x83c2eec1c50396) (w 0x340138160905f 0x20ce22a80b09063 0xd861cd811906c1 0x1b9a1cdc5f90561))) (q (q (w 0x75c34b45f9848e 0x1c84058462b8c56 0x1c861d384348dcf 0x1954409825f0bad) (w 0x18b232ac29b0baf 0x18ac2ae483584ae 0xe6e123839a8c57 0x129c28587d503a1)) (q (w 0x1f5627984e909ca 0x1c643de8223072e 0x20e602180ae906f 0x10d241dc08f0c55) (w 0x4f2070c0e10f3a 0x9c235ec0ff0d7a 0x12642c484670bfe 0x80404785850922))))))) (q (q (q (q (q (q (w 0x1d2c35942718c56 0x20f618185de8d67 0x1cfa138c2710add 0xc24159436b86d6) (w 0x127c2f985cb0122 0x20fe0cf829b03a2 0x23c0db87c50cf9 0x1f16047859c8cfb)) (q (w 0x20fa405c2251015 0x174241fc3210456 0x14dc3c84841871a 0x20fa3c8c19f0122) (w 0x15c41ff862b011e 0x1f1434b8271086e 0x1d7427948438c56 0x20fc3e2475d8536))) (q (q (w 0x20ec13883ff0c56 0x20fe10984189077 0x172c15982f50611 0x174c11185ab093e) (w 0x1f143c8831f0ae2 0x18ac14d883b011e 0x9c6421827107fe 0x17da17ac65f05a5)) (q (w 0x174a2fbc0ef048e 0x197e1f9842f0526 0x17ea3c8c7a50e3d 0x15ea2fbc5f70772) (w 0x444210457b8cd6 0x91c2fb45fb84b6 0x210435f45f781de 0x19ae2e98235042e)))) (q (q (q (w 0x4361a8810d06a9 0xdba3d2c03706e1 0x1f160a5867f0746 0x1d3241dc3110831) (w 0x8cc40648418a02 0xea61d486a28467 0x10522bfc57f0e99 0x1e423a6c38b0632)) (q (w 0xbb43b34791800e 0xea632f83a8901b 0x4320f1c1e30439 0x210e003810d84ae) (w 0x1204210811103cd 0xad431b84dd04b6 0xbdc05a46378092 0xd5407386f8816b))) (q (q (w 0x65c0248637048a 0x17dc2b4833d06ee 0x1d742b542f78536 0x204217bc08f05ee) (w 0xbdc2ab45f78322 0x12434542f78aba 0x1a2e123829b0c6f 0x15b237cc0e90369)) (q (w 0x8e40db42f785ee 0x1820dbc19f0456 0xbac3c440618666 0x178610c85e08473) (w 0xd3c37a80070e5d 0xf0c20d83c90592 0x2840e58317038a 0x21436746f58432))))) (q (q (q (q (w 0x1a661808698810b 0x10dc1f9829b0832 0x1d760f986608d9f 0x18da34cc6990f35) (w 0x1e8a27bc29b09ee 0xb5412d84210222 0x117c232858908fa 0x119614d84f70cea)) (q (w 0x11940cb875d0d9d 0x196c406855888cb 0xabc232855b086e 0x1e4c2ad4465859a) (w 0x1a6223ec29b0aea 0xc7c3de85d3030e 0x10dc1f9829b0b3a 0x156618f866a89ef))) (q (q (w 0x119623284f708f9 0x1b1416a88070569 0xc842e5858d0b12 0x19d42bd846108be) (w 0x11f614d80490456 0x162436288130c51 0x9d409784770b1a 0xa6c122835501ce)) (q (w 0x1c3c25544f7832e 0x119423e85568ab7 0x210424b427184e2 0x11f61df841a88cb) (w 0x117a1b1c70d06c5 0x9c42b644978c1a 0x15ee207835284e3 0x1a4a2cec3ef0bbd)))) (q (q (q (w 0x19522e9c7490772 0x155c0248569048e 0xcf427b86548c1b 0xc842b5860d06ee) (w 0x12411584f906ca 0x15b413885570ae2 0x13de21b855886cb 0xfcc2f585310ba1)) (q (w 0x8d439044f98432 0x4ac0e445318666 0xbd43ac819d08ee 0xe5c1d087b08257) (w 0xccc25187bd0a16 0x197c0ce822303a2 0x13e436b82810392 0x1f43d3821907ea))) (q (q (w 0x15b41388569086e 0x1ce217ac36505ee 0x13e619e83770742 0x15ac08b84f70255) (w 0xfd43a6828109f2 0x1f414d87a70432 0xbd40cb843707e6 0x15b42ab827105ee)) (q (w 0xc7c3de412b86ca 0xbde3fb859685eb 0x16342c484631065 0x73a1b2c4a9095a) (w 0xfd6115839f0e26 0x9c4047862b0255 0x6540c8848c8257 0x13de10b85dc84e3)))))) (q (q (q (q (q (w 0x52a095c11d0255 0x68a2acc2170d9a 0x17463fe81bb01ea 0xa02306c25b0e15) (w 0x17b2315c30d0626 0xb2a32ac0990552 0x133c2d6465b8042 0x17dc12044cf87e6)) (q (w 0x27c06645ad847a 0x41433d45f780a2 0x20442e8466b867a 0x7dc101848a8ba3) (w 0x13d415084ca83ef 0x264358420385a6 0x19ee2c687748997 0x15b234cc0ad08be))) (q (q (w 0x1c8c36b46b18dd6 0x1c6432f832b0502 0x67c366c571086e 0x163435885ab0446) (w 0x2b4230845f0be6 0x1b3234cc55d0d32 0x16342d587750446 0x67c230845f0be6)) (q (w 0x7f40ca81b68d63 0x1b361bd81d8836f 0xa02367c317107d 0x97c2c0470b849e) (w 0x3a41c745818086 0x1a3409740e981de 0x17dc2658830871f 0x176407281f31022)))) (q (q (q (w 0x1f407280c702d6 0x154c18b80810116 0x31e34c822b010e 0x31e063812b0abd) (w 0x15720b5c83b0501 0x67c07440c7818e 0x8a4024847481d3 0x204c2d581d30162)) (q (w 0xa6425384690b12 0xf3c2f6852d0a46 0xb342a9856d05de 0x22c043807d06b6) (w 0x157c0cf86990102 0x200436745d98256 0x31c2b845ed87e6 0x17b62f685528d9f))) (q (q (w 0x1c3e1d083330f79 0x1b3c04384370bd9 0x5aa2f6c5d90d32 0x200438782130dae) (w 0x158c2a7843707e6 0x21c063812b0bda 0x1574063c5d90d32 0xc8415082d282d7)) (q (w 0x176602d80648a9f 0x1d4a261c3810985 0xf522f6c0ad0a6e 0xa9c1e546998f8e) (w 0x1d5439782c28d9f 0x1184058470f882a 0x169e0cf85a68e27 0x1a4c0e983b706c5))))) (q (q (q (q (w 0xc7c1dd883686c7 0x97408b845306c6 0x174c1dd836288a7 0x3c4125834686c7) (w 0x92e08b836281e3 0xd1e08b825d06c5 0x15622e9c0710149 0x1ac405645599002)) (q (w 0x1a9c33a4693810e 0xe8417a87988d4f 0x114c058856b08be 0x13da17ac5570092) (w 0x75c3c682bd0a62 0xbd41f986930aba 0xc5c2a9865f0446 0x7dc37e42bd8c56))) (q (q (w 0x114e0c881f685eb 0x1a4e1cc81170d31 0x90c11e81951015 0x1b9400e80cc8d33) (w 0x8a40c78606803b 0xf4c29684b305ea 0xbd60fb8698831f 0x112a352c1110d49)) (q (w 0xb2a358c08b0102 0x28418b86d50b32 0xb3c1af459985de 0x1fc0fb42cf876e) (w 0x194e153865286bf 0x129c11584ef0fb5 0x13be29185af0a5a 0xbd2372c0470e09)))) (q (q (q (w 0xc9237ec0ad00fe 0x97416a82d70542 0xf5c29187058b12 0x15ac277c3d709de) (w 0x63c020807e8e43 0x76c37a8553015a 0x1c840b58557079a 0x63e1e8852d08d2)) (q (w 0x1bf20edc16b0e41 0x12cc058881f08aa 0x16242968469094e 0x106a390c3d10a46) (w 0xb342b883f30b32 0x154c10c8317079a 0x63e0c781db0e42 0x2140c7841f0875))) (q (q (w 0xf340ed87210aa6 0x106c0b181c8831f 0x1fc354816082c7 0xd3e1a781c883b7) (w 0x74221dc18d0cc1 0xb3e1dd82cf0e1a 0x15ac12e824b0aad 0x12a422f86fc8497)) (q (w 0x19860c7856c8b33 0x15620fbc1f70479 0x5ac2b882bd099e 0x1b9a125c24b0cc2) (w 0x155c0cb80490456 0x15c2125c24b057b 0x19841258437057a 0x1d6c14281628497))))))))) (q (q (q (q (q (q (q (q (w 0x1b5416583c10792 0x28437a821907b6 0x65c26f4163862e 0x137e08987e8857b) (w 0x67c040808b03a6 0x8c408c86b28ab3 0xdbc26b836c8cc3 0x2c402186fc89af)) (q (w 0x1ace2be86f08d53 0x194a36ac2470de1 0x99c1b64653861e 0x3c05646e78742) (w 0x98c1b1400f8162 0x7e43e042638236 0x3c22546f1840a 0x12b42c684630d8a))) (q (q (w 0x6c09e444b8952 0xdb2231c10506aa 0x1be2386c33d06ee 0x79411046f98412) (w 0xa424d41e5817e 0x75400780b1034a 0x1b14234881d03a2 0x3e1e9852d094e)) (q (w 0x8fa110c5bd02d9 0xd5211fc22b07d2 0xfac1c3449b86ee 0x1b0416b45bd87da) (w 0x13ca1b3c58906ce 0x117c2f985890b6e 0x16de04380ad08c2 0x1b06095818f0abd)))) (q (q (q (w 0xea2390c2010f51 0x7bc1914723886e 0xc8e0cb823e83df 0xd0416583010811) (w 0xfcc21a4341848a 0x1b52397c433087a 0x195a3a4c53909fe 0x23c3754759886e)) (q (w 0x9040ca800e8ebb 0x20c04681608f13 0xdb40c283aa8f27 0xbac16347a386e2) (w 0x1ec602487d28f53 0x199410480f3101d 0x1f061d982d48f7b 0x1012367c3f90d9d))) (q (q (w 0x8362468387041a 0xe6a1dec2a10779 0xe6e20183b30762 0x184a002c0810009) (w 0x100e10384090b7e 0xd363b0834d058d 0xd2c1ef44098396 0xb2c2d483c1050a)) (q (w 0x10340e2434b858a 0x12c305440d8786 0x1240cb838e8b53 0x182e08b86aa8b7f) (w 0x196a353c19f0d4d 0x125c058465b804a 0x323b0c0430236 0x1ea23e3c0a90156))))) (q (q (q (q (w 0x8615280250042 0x1c2a3d4c32f0501 0x1ca417282f9051a 0xa4c170428d854a) (w 0xa4c17347d386da 0x5cc39947db851e 0x1c7a3f4c5ab03a6 0x54c26347a58f4a)) (q (w 0x10c37747fd82b2 0x8a43f988209003 0x1c860cf87208fe7 0x87e062821f0199) (w 0x1c2a24dc33d0935 0xc3c16248078652 0x10061d88400901b 0x2046154809b0589))) (q (q (w 0x1cde19e87370e19 0x21e0cf80870b99 0xc7240ec78d0add 0x197218ec27b04fe) (w 0xedc2d0474b8e96 0x19cc29c84ff0686 0x8ac35d44ff87d2 0x45c36e874a8a73)) (q (w 0x168632e850d094e 0x1ca235dc0a90019 0x1c05246dd8f8e 0x129c2848640814b) (w 0x19060d284de8a13 0xeec0208115092d 0x152c28485468083 0x2e406144238846)))) (q (q (q (w 0xb8c17e83ca8187 0xf2a17ec07100ea 0xb1c17d828d00f2 0xcf415282fd058a) (w 0x1cd43c0826e80f3 0xbac15282e084df 0xcf41bc87ce851b 0x23429082b085f7)) (q (w 0xb9613582e485fb 0x3224bc6b30a2d 0x1c63b6875f00e2 0xa94284c0ab05c9) (w 0x19ce1f486728d67 0x902005c00b0149 0x8ac00784f102a2 0x3e1eb852d0966))) (q (q (w 0x1892052c3f90e49 0xfcc218879b030e 0x1d54038871082a3 0x1dda278c2a505d6) (w 0x165422c47358156 0x61c1d544598afa 0xe6424b83ae830f 0xcf41bc8688892f)) (q (w 0x7c14382568d13 0x91c1c18622803f 0x177a311c57d0b96 0x65c0f383af02ee) (w 0x1604580048e97 0x1abc04580110bd1 0xd4c0b281c88023 0xaac32541658212)))))) (q (q (q (q (q (w 0x192e02482bc8bd3 0xa021abc10906ad 0x32367c3a10d9e 0xd4204bc097013a) (w 0x129c22a47778e16 0x115629185890a5a 0xcd613d827d0669 0x204a39bc3770e6d)) (q (w 0x74a3c0c1d10776 0x17023cdc1d11042 0x11c421f8793053e 0x10fe021804708da) (w 0x120c3a7829d0569 0xada236c4b70972 0x54c20242fd85fa 0x7520a9c2050476))) (q (q (w 0x19aa241c29b09ce 0x99c3e944b786f2 0x76050801c8973 0x59e3be8167043d) (w 0x139e21986a506dd 0xcf43bf81031049 0x83418386468cd7 0x13ac13c83e9070e)) (q (w 0x51434f420d88b6 0xfac179840688b7 0x7840ef81d089d7 0x7861a3856a83bf) (w 0x1d92323c22b0845 0x1dea34fc22b0dfe 0x8bc16940998132 0x8be2c685890b56)))) (q (q (q (w 0x1e0a169c3a303e1 0x54c26f46a583ae 0x69c0d283b5039a 0x54e11581d103aa) (w 0xb4411582cf0fa9 0x13343b241cd8732 0xb3e11583bb0766 0xb461b783970ec9)) (q (w 0x992266c3990b41 0x15f424e426588da 0xddc38f446d8b96 0x7f4237449d878a) (w 0x1c41a40f981f2 0xcf43d1871f04f6 0xfe4195843088df 0x7c07f821e8657))) (q (q (w 0xcf40b3810f06a6 0xa7414f862882cf 0x1bea10fc2b70566 0x188c26d43f9862e) (w 0x1f9429044db8092 0x15f42e083b70082 0x12405984610b96 0xe0c242874a89bf)) (q (w 0x140429d857d0a2e 0x168628185ff0f5e 0xac2314c74f0e59 0x16842ff81f9107a) (w 0x148419b83430a06 0xb41cb817706ea 0x19e43eb811104b6 0x145c02281e70326))))) (q (q (q (q (w 0x65c1c18479097a 0x69438e41778092 0x120c04a41a583f2 0x2c405680290056) (w 0x1e02000c0010006 0x422f858d0b12 0x644103814308ba 0xd943f88241047a)) (q (w 0x16243ec4001834a 0x183424d40298b1a 0x1f8408880e70842 0x12425f847b025a) (w 0x25612d87a28057 0x3da0a1c7490735 0x1704023843f076e 0x8a422143658166))) (q (q (w 0x49e0178126876f 0xd2052c27f0149 0xafc0e540358522 0x179c2c242918d2a) (w 0x2ee18780ba857f 0x2920d3c1a70c81 0x27c2d240a5864e 0x4640b6817a88bb)) (q (w 0x5b61188175073e 0x1e2a0bac19f0fd1 0x129c365417b864e 0x15742a687c88463) (w 0x120e3f785de88f7 0xb9613587a505c9 0x1e5a0d7c1af0bd1 0xe5412b83530216)))) (q (q (q (w 0x48c136827b0c5a 0x135c1b7836d028a 0x7d42c1426d867a 0x94e1298280897f) (w 0x15920b5c16b0ac9 0x57c09d45038256 0x47c3da415f82b6 0x17dc265800c8b43)) (q (w 0xe6e2e7839a8997 0x178410c85770019 0x814246457783ae 0xeec1d9860e891b) (w 0x80404784d10402 0xe6c29343bb8706 0x1c421cdc383060a 0x165431a44d1862e))) (q (q (w 0x157a293c3830afa 0x19622d2c12b0496 0x17c43aa45cf8afa 0xc0c02485d68bcf) (w 0x4ac2b7829b0bf2 0x17de0cf864e8baf 0x210a004c009035d 0x17241d5871f04f6)) (q (w 0x202c3b441af867a 0x1e1c00d844c8b93 0xcf4301866b0efe 0x8042f6444d86ee) (w 0x99c197828c8bf3 0xa9417582c2851b 0x183e103864a8c1b 0x284417869b1045))))))) (q (q (q (q (q (q (w 0x19062f387068c6b 0x32a327c795080d 0xc5402c80cd019e 0x33602f86e08197) (w 0x20bc0e283c71045 0x692067c1d70142 0xf1c0e241a5844a 0xdec413882308b6)) (q (w 0x27c006465983ae 0x134628484d10caa 0xb4232ac3310db9 0x186429981110b5e) (w 0x120a168c3e90d72 0x12843ba44838cca 0x8ac170831f084e 0x17a40f487188943))) (q (q (w 0x6b43a845e9864e 0x140c2af41ad87ee 0x7440d381d48a07 0x18661d584d6834f) (w 0x19961c1824708b1 0xfbc1ce87dd0bbd 0x147421284270762 0x13e41d281ae873b)) (q (w 0xa9c40641af86ee 0x1096298820e874b 0xe0c22c83410a4d 0xe8432043418b2a) (w 0x109e1e383c90e72 0x14761d1863b0851 0x54209ac1350935 0xcc40a845df886e)))) (q (q (q (w 0x17411a80de82a3 0x190605b80e28c77 0x1bc2335c0290951 0xe0c20146b98226) (w 0x155c3b985648807 0xa9416586cb848a 0x3436c80a30532 0x1b7640886a504b6)) (q (w 0x10bc1ba81810249 0xc8c2b741258742 0x4942b885570ad2 0x7cc1ec82810696) (w 0x7243cf871f04a2 0xf14153849d0596 0x28c32d83c10792 0x3436e86a50db2))) (q (q (w 0x183c2a941259022 0x8fa0c0c5570ade 0x15bc3b485490d72 0x15a411585a5032e) (w 0x8fe1bb85570aca 0xa9e2b886a5054a 0xdc019833501c5 0x7ac1d583750076)) (q (w 0x10741fe814903da 0x9641e5827b04fa 0x1c1c16181bd037e 0xddc0928007054e) (w 0x1b5c0c0403387c6 0xb0c0df80a104b2 0x49400386a50e0e 0xde01983e306ee))))) (q (q (q (q (w 0xbc05c815b08a1 0x17640628069003a 0x964143805b01ca 0x183c2a980a10596) (w 0x155c2b285a50ade 0xddc09280070d4a 0x7601b82a50066 0xbe06580d10861)) (q (w 0xce38383c9009d 0x154c2d2860f0add 0xde35285570aca 0xf6435980330142) (w 0x49400386a5003a 0x142401b401d86ee 0x741e287070142 0x761bb8125000e))) (q (q (w 0xf141b881110e2d 0x183c2a980a10e0e 0x15bc0248007032e 0x1a942ab85650b4a) (w 0x494359801d024a 0xd4c2058438800f 0x6f40e084290ea2 0xcf41f283df058a)) (q (w 0xf2415d834e806f 0xb2c0e0849a8077 0x84401d841a809f 0x594367814b0872) (w 0xf2402782bb049e 0x108409180370782 0xf7c003833d0e1a 0x1e092801d07ca)))) (q (q (q (w 0x9ac12d86a50d95 0x7609280070532 0x155c2b2868f0ce9 0xa6400e82cb00fa) (w 0x1c135825b0d4a 0x1a1433c401d824a 0x96c35285570cea 0x1f41618245000e)) (q (w 0x1e2ae801d058a 0x7615c82c10811 0x15a42a984030add 0xa3414040378aae) (w 0x92c18683130aca 0xde3528301006e 0xe3c2b780e70af5 0x154c02481970c1e))) (q (q (w 0xdc3b38377067a 0x157400386a50aae 0x10e427c870a806f 0xcf41bb87670c5a) (w 0x9421281c88077 0xefc1e28707058e 0x10e421383a10e72 0x1092027c0a107be)) (q (w 0xcc012801d0e36 0xec140804f07b2 0xc3c18a84390d4a 0x1caa00ec3170142) (w 0xb1c1e083c90a62 0x13c1ec8439003a 0xc3c18a803b0502 0x18200ec3170142)))))) (q (q (q (q (q (w 0xd340e480bf0182 0x13c29883c10786 0xc54050803b0502 0x722012c317061e) (w 0x10b42cd83c3069a 0x13c012820f0666 0xec140801d0742 0xc5c18783150142)) (q (w 0x15c4146823e803b 0xec140804f003a 0xdc18b830f062a 0x1e2ae86a5000e) (w 0x760cb84ab0c79 0x16bc3f588090739 0x8ac26284bb0966 0x4541dc8626804b))) (q (q (w 0x18a41a183ef05e6 0x9433c83ad0612 0x15f411582470112 0xa74184401d803a) (w 0x7600e84de804b 0xce11582f30a81 0xc2401bc08909bd 0x15a40cb801d0066)) (q (w 0x69a00ec55f0aae 0x129c2408193008a 0x8ac0cb804909ba 0x19bc02082fc8067) (w 0x155c2af82470066 0x19e408a86288067 0x120426080af03ce 0x91c26e84d908d2)))) (q (q (q (w 0x17d201dc1970092 0x45413240418092 0xd6c02086790e2e 0x15a40cb8049048e) (w 0x157c01d8377059a 0xddc166856906b6 0x157435280070aae 0x1a2c12385d68083)) (q (w 0x155c2af8569008b 0x157435280410aca 0x1f7a020c377000e 0x14f413c87e101f6) (w 0xac426e85ff0902 0x1e4c2228471100a 0x18dc04680830e9e 0xa6c024858b04be))) (q (q (w 0x16e1c184fe809f 0xcf413687911069 0x1841ab82d280c3 0x15a42a9833d04da) (w 0x65c2ae804f048a 0x10e42b780450c1e 0x1c020855707be 0x1c2af855d0d4a)) (q (w 0x11600385030aca 0x126a027c7a505cd 0x5ec394810b04a6 0x6c069406189f2) (w 0x126c006877d02ba 0x10a408481ab06a6 0x18413582df0a3a 0x1a9439c842b009e))))) (q (q (q (q (w 0xf7c21c833d07be 0x10042d985c8809f 0x15f42ca8665022a 0x9e424481770e9e) (w 0xec26d81970f5e 0x15a42af8557048e 0x13c2b7806186b6 0x10402286a5059a)) (q (w 0xca027c55d000e 0xb342b4835b003a 0xffc02286a5000e 0x13c28f85710aba) (w 0xac34340078082 0x15c41158007032e 0x155c020804f0a3e 0xb52003c55d0d4a))) (q (q (w 0x129c27181d50bf6 0x8ac3b2854b0a8e 0x74118854a803b 0x4d200ec22b0eca) (w 0x1882019c377067a 0xbb40034041832e 0x761f4801c808b 0xdbc11581110081)) (q (w 0x1241bb833d0e6e 0x1062ae844d0aae 0x9dc12d82d308dd 0x4243f0847f0cce) (w 0x43c1a9824501ce 0x5f41d785530702 0x65c01584ad0a32 0x1241bb833d0aba)))) (q (q (q (w 0x1041cb856f0aae 0x9da020c55d089a 0xa0c33385b9012a 0x4bc12b847f04f6) (w 0xd4c12280e70216 0xddc19e855d021e 0x18f439b404f8092 0x13c1c083af072e)) (q (w 0x65c01584ad0a32 0x11422685570082 0x18f42b8402b8aba 0x131425e84b309aa) (w 0x154c10c8197048e 0x15a42af8557006e 0x15c2020c55d0056 0x1da423c822b09aa))) (q (q (w 0xec1328115025a 0x154c10c80410cf2 0x155c0248037032e 0x91c166855d06b6) (w 0xde01585690abe 0x8ac021802d0b1d 0x15741bd88270ae2 0xee31480ae805b)) (q (w 0xec419b86690ec9 0xec023843f01ee 0x129c2be84670a96 0xd6c0ea849f094a) (w 0xb3412d822b048e 0x1f42fe87a68083 0xf1c1cb82cf056a 0x104088837106e6)))))))) (q (q (q (q (q (q (q (w 0x15c40eb8129048e 0x96c2ae837b104e 0xed44164041805a 0x1b140ea81d10076) (w 0x134c25384690b5e 0xb341ad804109ba 0x209c2b8822b0252 0xb6016855d06f6)) (q (w 0x11a412387a706c9 0x12f42be85cb098a 0xcdc29486948077 0xec10c85770f9e) (w 0x4a412384bd0afa 0xee2ae81d706f6 0x8f436281db08a5 0x12cc25384690482))) (q (q (w 0x1e9c2a985c109ba 0x1042ea85768083 0x9dc37280430a42 0x15c4115803b005a) (w 0x157401b837b104e 0xac2b4855f048e 0x20bc0808828805b 0x1ec2ea8097001a)) (q (w 0x1842ae837b03ae 0xb42b7839b0aa6 0xac166855f0ad2 0x7cc29a402b808a) (w 0x15f433286230692 0xcb4312402d848e 0xee407840378742 0x15f42ca81d102a6)))) (q (q (q (w 0x152c2a284b3094e 0xfa400e87650ad2 0x75c125401d8456 0xac17585650aba) (w 0x92c2b2403b800e 0x106003802b05d6 0x6e2022c33d0c5d 0x26c34a800d0242)) (q (w 0x20a427b82170146 0x1a8403e84f6809f 0x12aa030c18d0332 0x8f43e183370b9e) (w 0x10340f984130796 0x6ac154809b0bc6 0x40403085a9001a 0x1142b4804f01ce))) (q (q (w 0x180c41385710456 0x157401d804106f6 0x193a01dc0070056 0x112c1da87990b2a) (w 0x8f438e84a90956 0x1c4a000c2070002 0x15a4073803f0a4e 0xdec210813b027e)) (q (w 0x71c30887b88083 0x16340e9819d076a 0x116230845f0b2a 0x12ac027c5270ad1) (w 0x50437e80e70206 0x114058803f0086 0xdec2ae80410222 0x10601d856f040e))))) (q (q (q (q (w 0x7cc10380cf0aa5 0x1f0429d8610808b 0x149c1a284e10a02 0x15a419b825b0706) (w 0x39c08188230b42 0xbac2b28635105e 0xdec3018439008a 0xac003803b0ade)) (q (w 0x118435440618aba 0x40c02740698956 0x64020408381ce 0x1ce428e815f02b6) (w 0x1a4041869b0f3e 0x196400085dd0452 0xbac2b280610aa6 0x180c21c8045083e))) (q (q (w 0x1c01d856f06f6 0x16a2000c55d0056 0x28c04d800d0876 0x10e4022800100fa) (w 0xac2ae837b0c06 0x155a000c03b0ade 0xe3a00cc0010c96 0x640f981cb01ce)) (q (w 0x65c30785530142 0x157400085570092 0x601d856f0056 0x7c418a8059005d) (w 0x15c432983a30502 0xdbc1478397003a 0x1a340f3811106e2 0x39c0e483c3078e)))) (q (q (q (w 0xf741ed81f30b7e 0x154c05081970092 0x40eb85570c1e 0xec2b782eb0aca) (w 0xaf42ae802b000e 0x40eb85570092 0x91c02d40018aba 0x1bd41ed8084800f)) (q (w 0x52c1d185708033 0x761cb81dd0fce 0x1b5c20c82f90501 0x432015c3f3086e) (w 0x7fc04340098012 0x6c40638564805f 0x1eb4087403b8002 0xa02020c377067a))) (q (q (w 0x154a022c3110632 0xb64017800d0c82 0x624115846305ba 0x15c40bf81870f46) (w 0x1f1433f814b06de 0xddc19e868905f6 0xa0202cc0010076 0x16e430c40098012)) (q (w 0x43c3cb8283028a 0x6c402c80090716 0xcf401d82eb0002 0x17a4140400986ee) (w 0x1e5c26b838b0756 0xddc19e80010362 0x154a02cc149028e 0xbfc022822b005e)))))) (q (q (q (q (q (w 0x7b42b887a305b2 0xcf400082ab0bd2 0xec00483f706ee 0x3415681ac80b7) (w 0x16c1408033020a 0xec004805905f6 0x10641ed81408013 0x18742ed81f3031a)) (q (w 0x6140a583f7033e 0x6c13d8041071a 0xab400681050936 0x15c4210811105f6) (w 0xcf40c1836d035e 0x6c401d82eb06ee 0x16600484f90002 0x103c3a2813300cd))) (q (q (w 0x126c00f801b00b2 0x104156800d020a 0xbec14a842104f6 0xcf40c1836d035e) (w 0x40d882eb06ee 0x11ea00dc03b0012 0x129423380ad01ca 0x1d440f481d301be)) (q (w 0x52c1fb801b03da 0x4440c28293052a 0x104210836d071a 0xddc004827b0306) (w 0x40cf81b1067a 0x157a004c03b05d6 0x1bca00dc03b05d6 0x7e02386af0a6e)))) (q (q (q (w 0x6e00d85930001 0x1b5c20c88150aa5 0xfcc21b81f303fe 0xadc18081508083) (w 0x1042c284990bfe 0xdc0048569048e 0xec00d8571086e 0xbac2af8001011e)) (q (w 0x22c00f40098076 0xf7c36683e28037 0x7e00480010362 0x8ac01784d10aa5) (w 0x10dc0b58571054a 0x40d8855f003e 0x164c2b840098012 0x24000801f086e))) (q (q (w 0x7e2d380008013 0xa94175828d0bcd 0x1e42f78098805f 0xa243064037801a) (w 0x1e438582810eee 0xa9425b84b9001a 0xbec1bb833d05d6 0x10601786548077)) (q (w 0x195a02cc22b0ca1 0x13242af855706f6 0x15bc00084390776 0x15a202dc5690012) (w 0x242b780010776 0x157c175804080c3 0x1062a9805b00c2 0xbc01d82e5006d))))) (q (q (q (q (w 0xddc19e82eb054a 0x59c0828022806f 0xcf400480010362 0x119c3d8403b86ee) (w 0x16e10085850932 0x1d407f84290d7d 0xec006802300ee 0x16c2ab82fb02ce)) (q (w 0x125418080e50662 0xe8c01b855f011e 0xcf40d884f90e72 0x8042a9804106ee) (w 0xde004856f0002 0x2640ec82fb0019 0x157c175802f0262 0x15c4168830100b2))) (q (q (w 0x6c42a98201006e 0x4004856f033e 0x7c0208377067a 0x804000401f8aca) (w 0x127c13a8458805f 0x10c00284730f36 0x67c1c180b1015a 0xecc1f5822e806f)) (q (w 0x17cc2ca87bd0c22 0x132401b846108be 0x16343f981d2806f 0x2042c880ad08be) (w 0x120a01dc19f0006 0x1fb423a825f0f82 0x16ac0e9820302e6 0x117c2ca858d0b12)))) (q (q (q (w 0x67c00d838308c2 0x15f4318401b8992 0x14239879b093e 0x2c405680430366) (w 0x8240fd803b0036 0x67c1ad84c9006e 0x6e1c18001003e 0x1d4c00e82090891)) (q (w 0x118422f85f30b5e 0x1af42398005015a 0xdbc01380310f36 0x74c088817302aa) (w 0x40cf835b0b56 0xcf41bd801f059a 0xcc1ca8352800b 0x4c319814d01ce))) (q (q (w 0x2b40218081005e 0x12942f984670162 0x240cf8005093e 0x400d855706f6) (w 0x1600d8569067a 0x13d415180b500dd 0x11ac35380ed01d2 0x1624243848b0ab2)) (q (w 0x67c2c681d30226 0xcec1de83068027 0x204222816109da 0x160c2f680ed080e) (w 0x4c0fd81a107da 0x163410586f90dbe 0x118422f85f30b2a 0x6c00280490162))))))) (q (q (q (q (q (q (w 0x400f819f06b6 0x1572000c0090ade 0x16c4371400583ae 0x1dc41d7400986d2) (w 0x6e19c84928027 0x7615680a905c5 0x7e0cf822b0b99 0x6541c280f30afd)) (q (w 0xbe11283b6804f 0xc62a5850d0bc9 0xce12680f50ec5 0xde315870b0c19) (w 0xcb42c3828f0c49 0xd601a86b48077 0x8ac29686450a45 0x166050855c8083))) (q (q (w 0x16e13f832704dd 0x8f2030c1ab0ab9 0x53c40740678cd6 0x7f43fe82430d5a) (w 0x137429f867080df 0x1de10a855c80eb 0x157203cc1070ab9 0x70c2ae408381fa)) (q (w 0x2360e3855c810f 0x157204ac1c50ab9 0x72c2ae40998392 0x29e0d880a68143) (w 0x157204ec09d0ab9 0x28c2ae409b8136 0x2be080855c8147 0x157205ac1b10439)))) (q (q (q (w 0x40c2ae40bf8352 0x31e10c855c818b 0x1572065c5eb0ab9 0x1a542ae40cf841e) (w 0x34e34d855c81a3 0x157203dc07b0ab9 0x1bec2ae40df8a5e 0x3a6384855c81c7)) (q (w 0x1f32042c0850ab9 0x6c43fd40ed8362 0x3ce0d8854c81e3 0x157207bc1f10ab9) (w 0x17842ae40fb8516 0x4060d881e281fb 0x1572081c1b10ba5 0x178c2ae410782c6))) (q (q (w 0x25e04b855c8213 0x1572005c1b10015 0xa442ae410b87f2 0xb6016855c821b) (w 0x157200cc0190ab9 0x8840fb410f8da6 0x15e2089c22b0c7a 0x2fc1e5411583de)) (q (w 0x110407b412387f6 0x34c1aa4125819e 0x4c60fc848c825f 0x1a7a095c12b0add) (w 0x4ce115871d076a 0x167209ac22b0999 0x6542d7859707e2 0x1b5424b84fb0322))))) (q (q (q (q (w 0x1fda09fc399048e 0x51e21183b50c36 0x128c211850b0fed 0x54611586490732) (w 0x50a0a9c1170c8d 0xbc40b41438706 0x1142988212805f 0x5561f98415082e)) (q (w 0x2620aec5210ffd 0x1ea203cc07700f2 0xc5402a415f8652 0xde01d803680ab) (w 0x6540da8157075d 0x56411d415783fa 0x18220acc195075e 0xd441a9824501ce))) (q (q (w 0x76c0894163811e 0x1d641580748227 0x294393831b0bbd 0xd92052c001086e) (w 0x3d40ae40898112 0x44a07ac5250b96 0x12cc25384690d8a 0xf3c115852d1002)) (q (w 0x200440f86fc8227 0x1dd4253803082bb 0x115c07a86808063 0x67c29684a70e62) (w 0x596112817481eb 0xfcc1d480ed0831 0x14142d782f681db 0x1a7429241678732)))) (q (q (q (w 0x5ae3ab83d30766 0x2d20b9c11d0ac9 0x52401582810e9a 0x197c38c832b028a) (w 0x10dc1f980010e46 0x2d60a085568057 0x252062c0c50aad 0x1fe42ab41418786)) (q (w 0xc9c19682808293 0x5de000823882eb 0x1bda042c1070109 0xe7c33041078002) (w 0x5f607284ca82f7 0x1cba019c0930065 0x394092417f8002 0x6060cd8556824b))) (q (q (w 0x155a041c0830aad 0xde42ab418386fa 0x61e0cc8556830b 0x155a026c04d0aad) (w 0x2bc2ab404b8096 0x4de09b8556815f 0x155a08fc11f0aad 0x3fc2ab41218242)) (q (w 0x416082855681ff 0x155a002c0050aad 0x4e42ab413b8276 0x4f609e85568273) (w 0xd52094c12906fd 0x80430f4189818a 0xf0c04e80788327 0x8d41d1817e80f3)))))) (q (q (q (q (q (w 0x35c03b8056832b 0x15e04e80d50466 0x1c203bc3310ebd 0x6c2b44071813e) (w 0x914054800d04aa 0x13c418080710c86 0x42b583310ed6 0x18ea038c077054a)) (q (w 0x26407b81e50182 0x8421a83c300f2 0x1dc19f870700ae 0xa3c196805907fe) (w 0x43c18a82810b0e 0x402d82a500e2 0x15a412a86ba8043 0x16432180770042))) (q (q (w 0xc54140858704d2 0x402d8071021e 0xb2a010c2a50ada 0xda02bc315049e) (w 0x1cf43a04037854a 0xfac075801280e3 0xe0c3088527090a 0x146c2558595032e)) (q (w 0x4e1038613095e 0x96c18f836b0db5 0x1c203bc7410ebe 0xe42504071854a) (w 0x5c00a81788073 0xc04081a2802b 0x5e08b81508007 0x3fc029818102d1)))) (q (q (q (w 0xe3407f8352813b 0x3060b085ac813f 0xad206ac27104f1 0x24c00a82b7004a) (w 0x14942e5852d08ae 0x1b14060401587a2 0x3d400a80f8804b 0x73c15f864d097e)) (q (w 0x157c2b580f10122 0x67c29684a708ae 0xd4119401587a2 0xd619882e701c2) (w 0x340ce80af0131 0x1ec05581d1012e 0xfc02880648123 0x1e7405586ef001a))) (q (q (w 0x1ec1f9843501c2 0x242032c0e50662 0x1c941d387db019e 0x1e9c0564093885a) (w 0x63407280348183 0x19411182410122 0xb8201ac3f3018e 0x10cc1e087790e76)) (q (w 0x1de400640658862 0x88c119809300f2 0x1ec01a843d00ca 0x15941e683310182) (w 0x11a425384b3023a 0x542af83d50a5a 0x8f200ac3cd05e2 0xd6100806f02ca))))) (q (q (q (q (w 0x200440587930dd5 0x1ccc04086ea80cb 0x2461c6809c80f3 0x604036c05300d9) (w 0xe04122816a8127 0xcf4062835306aa 0x13404980f6813b 0xcc40728655032a)) (q (w 0x15a412380890aa6 0x15f42e5852d08d2 0x614044c3cf0a4a 0x48c0ca814a8183) (w 0x18fc14083270556 0xcf4062809f0dce 0xf3417880c10112 0x2262b780150eba))) (q (q (w 0x27204fc0e50125 0x514092409d830a 0xc0418283950aa6 0x8c04e8189050a) (w 0xcf40c280c506a6 0x2241ff875d002a 0xee403281d0802b 0x19941238343040a)) (q (w 0x22400a85690706 0x14942be852d094e 0xf200ac17307a6 0x9ac090804b0156) (w 0x1960c080cc807b 0x62a00ac0150abd 0x47c11a805d030e 0x130c3ef40898746)))) (q (q (q (w 0x2762ca85cb0e02 0x52060c0d10045 0x55c03c40158d86 0x88c1128435072e) (w 0x12cc0088801004a 0x14ac28d845708d2 0xf4c29684a7039e 0x1cd40be4025833e)) (q (w 0xfcc15285310426 0x942b54079862e 0xa02012c33107e6 0x194c3ad8285074e) (w 0x42c02c80c7024a 0x154a066c31707e6 0x8a421a80cd0dfa 0x33619883f30446))) (q (q (w 0x39403c870b01f5 0x42c02c83170ca6 0x5840c882f50aa6 0x11c06686c50482) (w 0x129c25986ed0086 0x54198852d08d2 0xf3421e802507ae 0x12c026800c8087)) (q (w 0xd40378002808f 0x4440f856f0402 0x11a425384b3004a 0x14942ca852d08ae) (w 0x1aa001c56b07ae 0x154c04c80e50a26 0x2b437e803f00fa 0x16ec2b480c50dde)))))))))) (q (q (q (w 0xf0c1cb879d04e6 0x11a411184310866 0x12cc19885230a0a 0x200440f83d70a5a) (w 0x10c00187890ad6 0xe1eb852d0966 0x13a008c0930465 0x2340f980e7018a)) (q (w 0x9604d80610212 0x1edc109803d02f9 0x115c2da8553062e 0xc1f983d70a5a) (w 0xf9c3084035802a 0x1e3c1118107005e 0x22c0ca86bf029a 0x15bc39082010bee))) (w 0x149425984570b2a 0x10f400183d70a5a 0x17c3cd006a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(1,1148544363246067752),(2,136901613223976),(3,572025878931538005),(4,4686036001307275018300),(5,85771907293237),(7,1040505),(8,9408699753092166516776),(9,563006585048473629),(10,17114497145),(11,69825901010985),(12,9335174016915555459124),(13,4612149944720518840373),(14,122060287959187),(15,69823015329812),(16,77076990962263480823947384),(17,8560320698774942154901),(18,126038375836543645661954088),(19,495452590638014509),(20,227054990180414),(21,9408979025202163204149),(22,15385413288531457646644),(23,9408839394914768166952),(24,572013782223011893),(25,3726683702385613094917),(27,5192928284428608773088873471992021),(28,534855084482401193801865347125),(29,77380661434343326463181007),(30,127008022519848),(32,25301082222),(34,139103053660317),(35,9799016488),(42,7859236316688711655572),(43,8449581680390233628820),(44,117108525670452),(45,1148544363515281623),(49,792729752423202952),(50,7637731257222756892712),(51,47833453936700),(52,27917664285),(54,792728652911714440),(56,8486475169637701173382),(57,999887088206897294),(58,563000536660934676),(59,5050854846393859012713110408306750),(61,118208037281844),(63,222653050953734),(65,95118829191208),(66,9335174022962869411892),(67,846777896962129972),(68,140203236122664),(70,828760198978109492),(72,9335083928977405091880),(73,779210707002523688),(74,846777896961998900),(75,86321663098932),(78,126038966321514534566322261),(79,95118293008424),(80,846777896022474804),(81,117107988668468),(82,77078356174452274356715676),(83,954845044417790005),(87,90718635196456),(90,8560118009300698333224),(93,8080633274370245238932),(95,12550823988),(96,574473397053855650222317936692),(97,6936818032816577216652),(98,125905154768936),(99,139100905775156),(101,9445872513898733871156),(103,103915527053364),(105,1022418281489924148),(106,6040272945),(111,1032498819066385770107799896116),(113,8117535783463230349364),(116,1026939476591665204),(118,633902378470203583528598470709),(120,5704687637),(121,85767611654165),(123,1148513574035103796),(126,1139511871331786804),(128,860291444220592181),(129,702644564997996597),(130,125905155432488),(132,959370087072161844),(134,574473397238435683150463270964),(137,8523816989),(138,14093884498192290725950),(142,8120885333),(147,126455515504777),(148,128108541542441),(149,8322211925),(151,70126147029240944149037108),(152,224858516987950),(153,8523726908),(154,69825901404201),(155,128105520898088),(156,6789194543930004275240),(157,8560118009300832780328),(158,8560081975006121230376),(159,4685959440113609646142),(160,1130506872912248884),(161,563006585048891477),(163,572017632728301606),(164,1121522215793655848),(168,69825901010982),(169,572024230268166185),(170,1153061709319864477),(172,1657500592115269677),(174,175940651917341),(175,14967038156),(176,222652312633348),(177,841892322710077077191563845685),(179,1860056472005099558),(182,128462463042712374295805999),(184,14094969866804146307119),(186,140202699579596),(187,1121518367436087502),(189,572024229798387759),(191,1148548762367148222),(192,11879686184),(193,136904835899432),(194,128108608659496),(195,11879702568),(199,139102516093015),(201,69827377725493),(210,1024059),(219,69822545502228),(230,8523669591),(231,170431214927919),(239,20804247611),(240,15435751465),(243,162730942472230),(262,114852638899383930905378862),(265,139100905914525),(271,1531274456545263622),(278,222109872152620),(281,17114325164),(283,1616862093603823717),(305,6912925703),(316,3342426),(398,138553297854620),(402,8456495194),(416,126038486647613026869223484),(419,6912925737),(431,274744867983368198),(432,196819494387759),(433,56630687875110),(435,124831036756731552424714310),(451,563009882845298734),(457,9408979025202096079020),(461,68726255427613),(466,986407079945412756),(506,572013783833526319),(545,213858904293420),(546,218254266122244),(547,68725651447861),(551,15385147558008749203476),(554,207263780380679),(555,3547445),(557,138551150108828),(558,117108525670534),(562,1391671665398423588),(563,3514649),(564,3547417),(566,1878056575655247892),(574,1139540463332327612),(581,222105241501740),(583,3318109),(587,4685959440113609506864),(592,65289927305006452464009269),(595,3547447),(601,3547457),(602,463926293265309734),(607,169330495414325),(611,8120664112),(615,1153061709319733421),(627,767600205018302568566676537566),(629,1711436584253612092),(631,8121016407),(632,1121518367771648213),(633,188023401275474),(638,3121495),(640,3481957),(641,16980295892),(642,3383655),(645,3481959),(648,558506283889279020),(653,3481969),(655,1148557009912398040),(659,1878069770868719652),(664,140204511453359),(668,572013784303648806),(673,1153058408234655928),(676,69827377741911),(679,188025011920983),(685,1445702215133593620),(702,3416421),(704,6308945927),(706,169330495422517),(708,3383639),(710,3383607),(714,3416445),(715,1720444884832018494),(716,226502482567174),(718,572024776533852204),(719,27717001310),(721,572013780746444808),(727,3383679),(731,56630687735837),(732,1148557009912430812),(734,68727732019246),(737,1148557009912299708),(738,1391681012522254396),(739,1144052860529213624),(741,3416405),(744,122112871430319654238846982),(751,1148557009912316124),(758,4026966036),(760,121510330744989),(763,169333179719700),(764,8389042196),(768,1148557009912398008),(770,1139540462862303411),(771,8120680496),(773,170431214952489),(774,1121517267924459716),(778,6493974576207334801541),(779,21476286524),(789,139103053717710),(793,169328817643556),(796,139102919516317),(809,140202431127709),(814,1612349146651205673),(817,138554371571901),(822,1531279404817883156),(825,1711437685778587740),(827,1603350193733673028),(829,27717001269),(830,6247229771624791122842045827399686),(832,169330495365156),(833,76472675441738631404036244),(840,47834259308564),(841,69827109380137),(843,16643711061),(844,27114602556),(847,69827176546364),(849,1153061709319880894),(853,20804182054),(856,224853684822022),(859,1148555358832672879),(864,16979533911),(865,991273),(866,20804255763),(867,544961945942654984),(868,1153061709319692478),(872,1612345298024710185),(874,1603340847884836949),(875,1148557009912176828),(881,1711437685778587708),(884,153937332477957),(894,1441305815473692678),(897,9335115471767049961629),(898,227057607696471),(903,633901773896604304574244364498),(904,1121517267924459668),(906,1148557009912430780),(907,26391030841352),(908,1148557009912316094),(921,767553956336838364962102591492),(922,999917328870793351),(927,1720444883556876350),(929,202322018680940),(931,4058747620860099223622),(934,9445872513899338244253),(937,169328817643540),(938,990910679573217413),(940,9408979025202364735701),(944,6912622599),(946,210015244730478),(948,34088082022438),(950,1121518367436087431),(951,1040453574143393927),(962,1711436585126035509),(966,1148557009912266936),(976,125358017388679),(979,10469679125),(981,972894631593811989),(985,1612349146651205719),(989,7010555477762455486575),(991,1711436586065559597),(997,51133331177500),(1000,69827377815605),(1009,153937332297736),(1011,210015244632123),(1018,30829748429675369062522886),(1024,991239),(1025,208915598770235),(1026,217711691669589),(1027,8449613206687674122437),(1036,1612420065151197254),(1037,17114587340),(1038,1148554808674156668),(1039,991279),(1052,18790645767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2750367,get4 s2750367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2750367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x38c00682510501 0xd603d86530be2 0x11a4259815d0aa5 0x1dbc01a83d70a5a) (w 0x540178003054a 0xe8406c8296805f 0xe840bf826705d2 0x541528003005e)) (q (w 0x177a001c3310d86 0xe44080402f8662 0x170c21b817501da 0xd600085b90bbe) (w 0x1d54081800b00e1 0x2e15282eb0e22 0x201a01fc18307c1 0x1d340ba4043865e))) (q (q (w 0x12e1f985df086e 0xa941f984370e1e 0x4005404d85d6 0x3bc23281ba8017) (w 0x1860218568809f 0x9c116803900ed 0x10c2b485710732 0xbac388845d009a)) (q (w 0x15ac15284f10c1a 0xc2c247855f0002 0x9e05e830107fe 0x18201cc0210ae1) (w 0x15ac01085710012 0xbac2b782010002 0x157c278860d063e 0x15aa004c301004e)))) (q (q (q (w 0x15a2013c001002e 0x12c1c081f3009e 0x9c2b885b90b86 0x3c418080010ad6) (w 0x58c0f9847c804f 0x151422b85cb0b0a 0x57c39f838b0a96 0xe243a14043863e)) (q (w 0x110c073850f027a 0x124428a84bf0d02 0x44408c80470cf6 0x10c00e839902a2) (w 0x3c41ff822b036e 0x60c000856b0602 0x24200ec0270ad2 0x88c021404b8436))) (q (q (w 0x1ac02380b701b6 0xe2c381818700ba 0x12c16d80e502be 0x2dc023806a8087) (w 0x1740c380e501ba 0x34082813c809b 0x13405480ab008e 0x29a027c183030e)) (q (w 0x32402f805100e6 0x52c1c580b90502 0x13c10986830e06 0x544088863901ca) (w 0x60c00e804b0086 0xc0401382af0ad2 0x58200ec0010ad6 0x152c2e884a70d8a))))) (q (q (q (q (w 0xfd439f811b0922 0x8ac0a8867b0066 0xce4078831f033e 0x1b2019c0010ad6) (w 0x39406480b7008e 0x10e02981810436 0x2ac02386150019 0x61c02e804d0152)) (q (w 0x8ac09f83810e06 0x7401980e50086 0x9c18080010ad6 0x740178570803b) (w 0x17e200ec0090602 0x2400e856f01e2 0x76005855e8013 0x15bc01a801f0ae1))) (q (q (w 0xc042a9830503fe 0x24180801d01e6 0x761d985968013 0x18a004c0090ad9) (w 0x17143a9401f830e 0x16bc00e82b2804f 0x76230845f0b96 0xbe387803b0c55)) (q (w 0x7c10980c30295 0x1cca00fc0510126 0x129c22b86c5097e 0x137410f4033833e) (w 0x6dc08d81190066 0x157c047822b02a2 0xce000856b05d6 0x67c0db816d0b39)))) (q (q (q (w 0x115c2d784bf0eca 0x137426984d9094e 0x23c0198249056e 0x157c000856b0732) (w 0x15c42b6800905d6 0xd6223856e8067 0x8cc052838d02a9 0xee21b86c90662)) (q (w 0xe0438a81f30b09 0x136422b85010daa 0x15a412382b709ba 0x3c4000856b0076) (w 0x157c01a82eb0abe 0xcc2b682eb0012 0x117c2c6860a8067 0xd604780490166))) (q (q (w 0xba01dc18307bd 0xda017c3f3054a 0x10e02d8037886e 0xe64250825b0061) (w 0x42b585710456 0xdc0174031854a 0x4018805b086e 0xacc14f867c805f)) (q (w 0x20e424884d3056e 0x8ac078801d0cf6 0x15ac2b8855f033e 0x19b2018c001067e) (w 0x134c2b4855f01e2 0xbc01885710cf6 0xc62b680330012 0x1b24119809f0149)))))) (q (q (q (q (q (w 0x1e3409b84370662 0x15b401780310a3e 0x16f43c2402f8066 0x115c24f853f039e) (w 0x67c2fb8027089e 0x10e401d40278402 0x9c3d5801a8063 0x40c985750ae6)) (q (w 0x6e2b78031054a 0x2c18e833102ed 0x2e2b6856f0042 0x24019802f0036) (w 0x111c2af401b8ada 0xbc2b7801b004f 0x5c2b8401b8012 0x6c2b680010ad6))) (q (q (w 0xdc01a855e802f 0x15ac02d851f0252 0x5c005802f8002 0x9c2b680330036) (w 0x15b4004802f0ade 0x2600b801b0066 0x2e09d81270169 0x58427484b30d31)) (q (w 0x13ac27e84f2802f 0x80400dc3250542 0x42db856a804f 0x15b400485650aa6) (w 0xc6000856a805f 0x20642b44033839a 0x8cc015850b0d46 0x133c18f82d709ca)))) (q (q (q (w 0x15c412e84370bbe 0xbc01883170066 0x15bc004856d0aca 0x159400081e08057) (w 0x4ac015855e805f 0x9a015c0090aca 0xac000856b0fa2 0x9e2b680090aca)) (q (w 0xb5c0458081002d 0x97410085810bda 0x15b4000856b004e 0x2600485650056) (w 0x12d43a381110f75 0x1aaa00bc33904ba 0x89440080278fea 0x18cc11e814f02de))) (q (q (w 0x115c25384b3098e 0xae00483d30a5a 0x7d4400881f004d 0x14b4253802b03fa) (w 0x15c2013c00907a6 0x241e985230cf6 0x9c36180088057 0x1ac41508278804f)) (q (w 0x67c3b080ad05aa 0x148c2c4852d08d2 0x159412e8009079e 0xac01380090006) (w 0x9e06a83ae8013 0xae2ba80030acd 0xc62b280030ae1 0x154201ac6c10add))))) (q (q (q (q (w 0x158a01bc5550006 0xd743b2403b802a 0x2ec02a82808097 0x1061cc8040809b) (w 0x13e001800f0ae1 0x13c2b7818f0ac9 0x240028148809f 0x15b4029c2eb00a3)) (q (w 0x4021405b809e 0x12408b87168087 0x13c2b6405f832e 0x1240cb85a2809f) (w 0xbac02185710ad6 0x16c2b7804f0002 0x10c01985648087 0x1401f4033809e))) (q (q (w 0xcc2b88437068e 0x13c02185650ade 0x13c000856b0012 0xfe1cc81528067) (w 0x139a021c00f0061 0x15ac19e81850742 0x3c2b887051036 0x1641d280570502)) (q (w 0xf4c29684a70a46 0x1fc34c404f8012 0x154c05682071002 0xbbc1ff843d009e) (w 0x12cc2348043059a 0x15b401983d30a5a 0xa841c384048087 0x9740d286910766)))) (q (q (q (w 0x1b0c021404f840e 0x17c2b540438ada 0x14e02180530002 0x15e1a9824f0cc5) (w 0x15a028c0510085 0xcc1ff812f01a6 0x14c2b240578012 0x2c258861680a7)) (q (w 0x164056845b08ce 0xcc1ff805700fa 0x31408681f30002 0x10c002818300a2) (w 0x15ac02983470012 0x32005c0430002 0x304050401f803e 0x59a019c0090016))) (q (q (w 0xca021c22b022e 0x2406280050306 0x1ec02380b48067 0xf9406782ed030e) (w 0x31400281830066 0x1592028c0090016 0xcc405240538256 0x16e004808680af)) (q (w 0x25202fc0090119 0x2405040618012 0x166004805880c7 0x2fa035c0090145) (w 0x24063406d8012 0x1c600480ca80df 0x1ea039c009019d 0x2406f40778012))))))) (q (q (q (q (q (q (w 0x1ee00480e880f3 0x3f203fc00901ed 0x2404240818012 0x21e0048108810b) (w 0x25a00cc0090031 0x24016408b8012 0x160048004805b 0x502046c0090189)) (q (w 0x24057408f8012 0x20e00480828123 0x1442004c0090049 0x14541d783ef02b2) (w 0x10c1cc803f0952 0x7a012c1970456 0x61401e80470046 0x15ac03b80e5067a))) (q (q (w 0xf4c08980410aa6 0x156a00fc08d0016 0x1a7c11e82450766 0x10441cc87a706b2) (w 0xf842b581f300de 0x40198183000a 0x157c115801f0ada 0x15b200fc08d0016)) (q (w 0x942b580010c0e 0x7c19f822b032e 0x142e3401f8ade 0x107c007856d0306) (w 0x9600f83ff0047 0x45436380e70139 0xcf42d7822b032e 0xb3429186930ad6)))) (q (q (q (w 0x941e985250092 0xf600f800b0abe 0x15b4000803f0ad5 0xfa4012803d007f) (w 0x140c011401f803e 0xfa011c00b003e 0x15bc1f48023023a 0x157c00f85030aca)) (q (w 0x20143df401f8016 0x8e0b084450916 0x15b2012c03b0ac1 0xee00f80318062) (w 0x2c00f86970049 0xc1403a40258076 0x7cc02885530f4e 0x15c4300856f0066))) (q (q (w 0x940028183003e 0x8a019c00b0abe 0x1c64368856f04c2 0x8a411283b50772) (w 0x1da40e986e90446 0x163428284670fc6 0x11e423b847f0b2a 0x2c2af804903ce)) (q (w 0x94000856b022e 0x65c00f85710662 0xbc012400b8066 0x15b2005c0330016) (w 0x244031400f801e 0x7a011c00d003f 0x8a006c00d00d6 0x21c006401f8116))))) (q (q (q (q (w 0xc0c06a8496801b 0x4fc0038247044e 0x10e41c185430abe 0x15a42b2856b0ade) (w 0x3c0028001083e 0x104c00640078016 0x142a1876d09e2 0x39c23685448047)) (q (w 0x23c02d859700fa 0x9620d860507ce 0x15143f3859d0ec9 0x464012830100f2) (w 0x4fc0a38381070a 0x1bc2af82470456 0x15ac1cc8569010a 0xbe00580050002))) (q (q (w 0x167c08d81190b31 0x15ac011831f0a72 0xbc2a985690002 0x12ac37e40238016) (w 0x941808079003a 0x46c08c813303e6 0x8ac09f81470702 0x157c3d382470732)) (q (w 0x15ac01785530046 0x400385650ad2 0x1e005800f000a 0x76278831d02ed) (w 0x15ac2b48135000d 0x1e005800f0002 0x117c08c835f0159 0xa41b1806704c6)))) (q (q (q (w 0x15ac115800f84ba 0x15bc04285530002 0x2c00380350ada 0xa402581d48047) (w 0x8ac003858d0b5e 0x153c0ef820c804b 0x162429684a7055e 0x5c429285950dc6)) (q (w 0x146c1c185230b5e 0x15a400383cf0a56 0xa6005802307d2 0xc8437e87cb0ce5) (w 0x98c254853308be 0x1c15780250a92 0x15ac2b483e902f6 0x8c014856d0002))) (q (q (w 0x8dc3d940238016 0x42b583990256 0x8c2af811d0ada 0x1e0058569000e) (w 0x8e2b684ef0062 0x1fa012c0070ae1 0x39402380890126 0x5401b82ef00f6)) (q (w 0x2c00180230056 0x12cc234815d000e 0xa601283d10a5a 0x224026806500fd) (w 0xd040f980e5008e 0x154c2b4807b00b2 0xf4c29282ef006a 0x9400a80290006)))))) (q (q (q (q (q (w 0xe011856b0016 0x2c440f84550df9 0x14b423484b30006 0xe2b6802907a6) (w 0x52c16485310be1 0x18404183c900da 0x56002808f00c6 0x1b40ad81870295)) (q (w 0x1402f80630272 0xd9c11485988047 0x154c12e8263001e 0xfcc21b85650ad6) (w 0x20742b782eb0032 0xc00280250002 0x1e8400a400f8abe 0x164002800d00aa))) (q (q (w 0x72006c00b01ca 0xf3417580210662 0x6c00b401587fe 0x1cc11a805d030e) (w 0x42b5800d03e6 0x3600580070ad2 0x11c073807d0045 0x16540048527009e)) (q (w 0x342a9820700d2 0x9741b181110232 0x15ac2b480150aca 0xc00280250002) (w 0x262af800b001e 0x5d402d83c90e69 0x1b5c00f80450106 0x1bc04080710726)))) (q (q (q (w 0xc21b83f3000a 0x15bc2b880570016 0x24157800300a6 0x2c2b4400d800e) (w 0x441f386b6801f 0x200c0238405004e 0xcc407280770262 0xc0c28082790a76)) (q (w 0xce40a1867706c2 0x141c1cd856b0aa6 0xe0c123802d0a2e 0x140008025001e) (w 0x16004800d0006 0x19dc27d87050ac9 0x142b58007048e 0x4004800d001e))) (q (q (w 0x15b436180038006 0x15943ac856e800b 0x240f080028013 0x140008129004a) (w 0xe2004c00b0006 0x4c2b2855305d6 0x42b4856b068e 0x2c0018007079a)) (q (w 0x1e2af8009000a 0x141436a83ad0cb9 0x4b423c84770afa 0x15ac0cb8049022e) (w 0x2c00380030ad2 0x50002 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h11 h12 h16 h27 h28 h32 h33 h36 h40 h44 h52 h56 h58 h59 h64 h79 h100 h112 h122 h123
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u40 Z2011 40)
  have u39 := (R u56 (R u40 (R u36 Z2017 36) 40) 56)
  have u38 := (R u56 (R u40 (R u36 Z2023 36) 40) 56)
  have u48 := (R u56 (R u40 (R u36 Z2028 36) 40) 56)
  have u8 := (R u56 (R u40 (R u36 Z2030 36) 40) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u72 := (R (R (R Z3909 u8 8) u48 48) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2750367 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1513 32),Z3167,(R u1 Z3 1)⟩,⟨(R u12 Z462 12),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3515,(R u12 Z462 12)⟩,⟨Z923,Z2329,Z3780,Z923⟩,⟨(R u85 Z1166 85),Z2753,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1550 u96 96),(R (R Z3232 u59 59) u64 64),(R u65 Z69 65)⟩,⟨Z504,(R u57 Z2076 57),Z3575,Z504⟩,⟨Z972,Z2394,Z3854,Z972⟩,⟨(R u57 Z1242 57),Z2849,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u12 Z149 12),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3318,(R u12 Z149 12)⟩,⟨Z713,Z2161,Z3656,Z713⟩,⟨Z1041,Z2560,Z3880,Z1041⟩,⟨Z1328,(R u121 Z2940 121),Z1328,Z1328⟩⟩,⟨⟨(R u79 Z346 79),(R u36 Z1775 36),Z3433,(R u79 Z346 79)⟩,⟨(R u79 Z775 79),(R Z2217 u123 123),Z3718,(R u79 Z775 79)⟩,⟨(R u85 Z1108 85),(R (R Z2616 u52 52) u59 59),Z4121,(R u85 Z1108 85)⟩,⟨(R u21 Z1452 21),(R (R Z3100 u122 122) u123 123),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1518,(R (R Z3184 u58 58) u64 64),(R u65 Z21 65)⟩,⟨(R u12 Z472 12),(R u101 Z1939 101),Z3522,(R u12 Z472 12)⟩,⟨Z927,(R (R Z2353 u38 38) u48 48),Z3787,Z927⟩,⟨(R u85 Z1171 85),(R (R Z2778 u38 38) u53 53),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 (R u27 Z1558 27) 32),Z3239,(R u1 Z91 1)⟩,⟨(R u79 Z551 79),(R u121 Z2100 121),Z3614,(R u79 Z551 79)⟩,⟨Z989,(R u79 Z2421 79),Z3861,Z989⟩,⟨(R u121 Z1268 121),(R (R Z2855 u117 117) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u36 Z1727 36),Z3325,(R u36 (R u12 Z161 12) 36)⟩,⟨Z721,(R Z2168 u122 122),Z3663,Z721⟩,⟨(R u85 Z1066 85),(R (R Z2567 u52 52) u58 58),Z3884,(R u85 Z1066 85)⟩,⟨(R Z1339 u122 122),(R u121 Z2944 121),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z1809,Z3439,(R (R u72 Z403 72) u104 104)⟩,⟨Z894,(R Z2222 u123 123),Z3724,Z894⟩,⟨Z1128,Z2636,(R (R Z4133 u48 48) u112 112),Z1128⟩,⟨(R u85 Z1484 85),(R u57 Z3106 57),(R u85 Z1484 85),(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1533,Z3199,(R u1 Z38 1)⟩,⟨Z478,(R u101 Z1997 101),Z3563,Z478⟩,⟨Z936,Z2365,Z3816,Z936⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2799,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1571 27),(R Z3260 u123 123),(R u65 Z118 65)⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R Z2138 u44 44) u58 58),Z3618,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨Z1017,(R u79 Z2427 79),Z3868,Z1017⟩,⟨Z1288,(R u57 Z2923 57),Z1288,Z1288⟩⟩,⟨⟨(R u72 Z284 72),Z1756,Z3333,(R u72 Z284 72)⟩,⟨(R u79 Z754 79),(R (R Z2191 u44 44) u59 59),Z3670,(R u79 Z754 79)⟩,⟨(R u21 Z1078 21),(R Z2588 u122 122),Z3951,(R u21 Z1078 21)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R u36 Z1822 36),Z3495,(R u65 Z434 65)⟩,⟨Z899,(R (R (R Z2275 u76 76) u100 100) u112 112),Z3747,Z899⟩,⟨(R u21 Z1133 21),(R Z2644 u123 123),(R (R Z4140 u48 48) u112 112),(R u21 Z1133 21)⟩,⟨Z1496,(R u57 Z3118 57),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1545,(R Z3207 u122 122),(R u65 Z64 65)⟩,⟨Z492,Z2064,Z3569,Z492⟩,⟨(R u27 Z954 27),Z2375,Z3828,(R u27 Z954 27)⟩,⟨(R u72 Z1214 72),(R u56 Z2811 56),(R u72 Z1214 72),(R u72 Z1214 72)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R (R Z3314 u96 96) u112 112) u120 120),(R u65 Z129 65)⟩,⟨(R u79 Z647 79),Z2148,Z3651,(R u79 Z647 79)⟩,⟨Z1036,(R u57 Z2490 57),Z3876,Z1036⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2927 57),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z293,(R (R Z1761 u97 97) u100 100),Z3341,Z293⟩,⟨(R u79 Z767 79),Z2201,Z3712,(R u79 Z767 79)⟩,⟨(R u21 Z1085 21),(R Z2593 u122 122),Z4026,(R u21 Z1085 21)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),Z3096,(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R (R Z1441 u76 76) u91 91) u96 96)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),Z3509,(R u65 Z446 65)⟩,⟨(R Z906 u17 17),(R u101 Z2304 101),Z3773,(R Z906 u17 17)⟩,⟨(R u21 Z1143 21),Z2677,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u32 Z1504 32),(R u121 Z3143 121),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1514 32),(R (R Z3179 u58 58) u64 64),(R u1 Z9 1)⟩,⟨(R u12 Z463 12),(R u101 Z1936 101),Z3517,(R u12 Z463 12)⟩,⟨Z924,Z2335,Z3782,Z924⟩,⟨(R u85 Z1167 85),(R u56 Z2764 56),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1553,(R (R Z3233 u59 59) u64 64),(R u65 Z70 65)⟩,⟨Z505,(R u57 Z2080 57),Z3577,Z505⟩,⟨Z981,(R (R (R Z2404 u15 15) u39 39) u48 48),Z3858,Z981⟩,⟨(R u57 Z1245 57),Z2850,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3319,(R u36 (R u12 Z150 12) 36)⟩,⟨Z718,(R Z2164 u122 122),Z3658,Z718⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2562 u52 52) u58 58),Z3881,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1336 u122 122),(R u121 Z2941 121),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u72 Z400 72),Z1785,Z3434,(R u72 Z400 72)⟩,⟨(R u79 Z776 79),(R Z2219 u123 123),Z3719,(R u79 Z776 79)⟩,⟨(R u85 Z1109 85),(R (R Z2618 u52 52) u59 59),Z4123,(R u85 Z1109 85)⟩,⟨(R u85 Z1475 85),(R (R Z3101 u122 122) u123 123),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1519,Z3186,(R u65 Z25 65)⟩,⟨(R u12 Z473 12),(R u101 Z1941 101),Z3524,(R u12 Z473 12)⟩,⟨Z929,(R (R Z2355 u38 38) u48 48),Z3789,Z929⟩,⟨Z1180,Z2796,Z1180,Z1180⟩⟩,⟨⟨(R u1 Z92 1),(R u32 (R u27 Z1560 27) 32),Z3245,(R u1 Z92 1)⟩,⟨(R u79 Z556 79),(R u121 Z2102 121),Z3615,(R u79 Z556 79)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u79 Z2424 79),Z3862,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u121 Z1271 121),(R (R Z2856 u117 117) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u72 Z173 72),(R u36 Z1728 36),Z3327,(R u72 Z173 72)⟩,⟨Z722,(R Z2169 u122 122),Z3665,Z722⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2579,Z3886,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1340 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z1811,Z3447,(R (R u72 Z404 72) u104 104)⟩,⟨Z896,Z2252,Z3742,Z896⟩,⟨Z1129,Z2639,(R (R Z4134 u48 48) u112 112),Z1129⟩,⟨(R u85 Z1488 85),(R u57 Z3111 57),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1536,Z3200,(R u1 Z43 1)⟩,⟨Z479,(R u101 Z1998 101),Z3564,Z479⟩,⟨(R u27 Z941 27),Z2372,Z3823,(R u27 Z941 27)⟩,⟨(R u32 Z1193 32),(R (R Z2802 u117 117) u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u79 Z1595 79),(R Z3262 u123 123),(R u65 Z126 65)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z2140 u44 44) u58 58),Z3619,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1020,(R u79 Z2428 79),Z3873,Z1020⟩,⟨Z1305,(R u57 Z2924 57),Z1305,Z1305⟩⟩,⟨⟨(R u72 Z287 72),Z1757,Z3335,(R u72 Z287 72)⟩,⟨(R u79 Z755 79),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3707,(R u79 Z755 79)⟩,⟨(R u21 Z1080 21),(R Z2589 u122 122),(R (R Z3952 u48 48) u112 112),(R u21 Z1080 21)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z437 65),(R u40 (R u36 Z1825 36) 40),Z3500,(R u65 Z437 65)⟩,⟨Z901,(R u37 Z2278 37),Z3752,Z901⟩,⟨(R u21 Z1140 21),(R Z2645 u123 123),Z4147,(R u21 Z1140 21)⟩,⟨Z1500,(R u121 Z3132 121),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1546,(R Z3209 u122 122),(R u65 Z65 65)⟩,⟨Z495,(R u57 Z2067 57),Z3570,Z495⟩,⟨(R u27 Z956 27),(R Z2377 u112 112),Z3829,(R u27 Z956 27)⟩,⟨(R u72 Z1220 72),(R u56 Z2813 56),(R u72 Z1220 72),(R u72 Z1220 72)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u65 Z130 65)⟩,⟨(R u79 Z648 79),Z2152,Z3652,(R u79 Z648 79)⟩,⟨Z1037,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3877,Z1037⟩,⟨(R (R Z1314 u28 28) u58 58),(R u57 Z2928 57),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z1765,Z3401,(R u79 (R u72 Z331 72) 79)⟩,⟨(R u79 Z771 79),Z2203,Z3713,(R u79 Z771 79)⟩,⟨(R u85 Z1104 85),Z2594,Z4033,(R u85 Z1104 85)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z3097,(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩⟩,⟨⟨Z455,(R u101 Z1889 101),Z3510,Z455⟩,⟨(R Z908 u17 17),(R u101 Z2310 101),Z3775,(R Z908 u17 17)⟩,⟨Z1154,Z2682,Z1154,Z1154⟩,⟨Z1507,(R u121 Z3144 121),Z1507,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u32 Z1515 32),(R (R Z3180 u58 58) u64 64),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z470 12),(R u101 Z1937 101),Z3519,(R u12 Z470 12)⟩,⟨Z925,Z2348,Z3784,Z925⟩,⟨(R u85 Z1168 85),(R u56 Z2766 56),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 (R u27 Z1554 27) 32),(R (R Z3234 u59 59) u64 64),(R u65 Z71 65)⟩,⟨(R Z506 u76 76),(R u121 Z2093 121),Z3578,(R Z506 u76 76)⟩,⟨(R (R Z983 u81 81) u91 91),(R (R (R Z2406 u15 15) u39 39) u48 48),Z3859,(R (R Z983 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2851,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u12 Z155 12),Z1712,Z3321,(R u12 Z155 12)⟩,⟨Z719,(R Z2166 u122 122),Z3660,Z719⟩,⟨(R u85 Z1060 85),(R (R Z2563 u52 52) u58 58),Z3882,(R u85 Z1060 85)⟩,⟨(R Z1337 u122 122),(R u121 Z2942 121),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R (R Z1791 u33 33) u39 39),Z3436,(R (R u72 Z401 72) u104 104)⟩,⟨(R u79 (R u72 Z805 72) 79),(R Z2220 u123 123),Z3721,(R u79 (R u72 Z805 72) 79)⟩,⟨(R u85 Z1111 85),(R (R Z2619 u52 52) u59 59),(R (R Z4124 u48 48) u112 112),(R u85 Z1111 85)⟩,⟨(R u85 Z1481 85),(R (R Z3102 u122 122) u123 123),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1520,Z3188,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z474 12),(R u101 Z1995 101),Z3525,(R u12 Z474 12)⟩,⟨(R Z930 u81 81),Z2361,Z3792,(R Z930 u81 81)⟩,⟨Z1182,Z2797,Z1182,Z1182⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1562 32),(R Z3258 u123 123),(R u1 Z104 1)⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u121 Z2106 121),Z3616,(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2425,Z3864,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u121 Z1280 121),(R u56 (R u40 Z2862 40) 56),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u72 Z179 72),Z1732,Z3328,(R u72 Z179 72)⟩,⟨Z723,Z2170,Z3666,Z723⟩,⟨Z1076,Z2583,Z3944,Z1076⟩,⟨(R u27 Z1352 27),Z3052,(R u27 Z1352 27),(R u27 Z1352 27)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),(R (R Z1813 u97 97) u100 100),Z3488,(R (R u72 Z405 72) u104 104)⟩,⟨Z897,(R (R (R Z2271 u76 76) u100 100) u112 112),Z3745,Z897⟩,⟨(R u21 Z1130 21),(R Z2641 u123 123),(R (R Z4138 u48 48) u112 112),(R u21 Z1130 21)⟩,⟨(R u85 Z1490 85),(R u57 Z3112 57),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1543,(R Z3205 u122 122),(R u1 Z44 1)⟩,⟨Z484,(R u101 Z2000 101),Z3566,Z484⟩,⟨(R u27 Z944 27),Z2373,Z3826,(R u27 Z944 27)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2803 u117 117) u120 120),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1599 79),(R Z3263 u123 123),(R u65 Z127 65)⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z2141 u44 44) u58 58),Z3620,(R (R Z642 u5 5) u15 15)⟩,⟨Z1023,(R Z2429 u112 112),Z3874,Z1023⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z2925 57),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u72 Z288 72),Z1758,Z3337,(R u72 Z288 72)⟩,⟨(R u79 Z756 79),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3708,(R u79 Z756 79)⟩,⟨(R u21 Z1081 21),(R Z2591 u122 122),Z3960,(R u21 Z1081 21)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z440 65),(R u40 (R u36 Z1831 36) 40),Z3505,(R u65 Z440 65)⟩,⟨Z903,(R u37 Z2287 37),Z3756,Z903⟩,⟨(R u21 Z1141 21),(R Z2646 u123 123),Z4153,(R u21 Z1141 21)⟩,⟨(R u32 Z1501 32),(R u121 Z3137 121),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1547 u96 96),(R Z3210 u122 122),(R u65 Z67 65)⟩,⟨Z502,(R u57 Z2070 57),Z3572,Z502⟩,⟨(R Z959 u17 17),(R Z2379 u112 112),Z3830,(R Z959 u17 17)⟩,⟨Z1235,(R u56 Z2815 56),Z1235,Z1235⟩⟩,⟨⟨Z139,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),Z139⟩,⟨Z671,Z2156,Z3653,Z671⟩,⟨Z1038,(R u121 Z2516 121),Z3878,Z1038⟩,⟨Z1317,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1317,Z1317⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R u36 Z1773 36),Z3417,(R u79 (R u72 Z334 72) 79)⟩,⟨(R u79 Z772 79),Z2205,Z3715,(R u79 Z772 79)⟩,⟨(R u85 Z1106 85),Z2613,(R (R Z4041 u48 48) u112 112),(R u85 Z1106 85)⟩,⟨Z1447,Z3098,Z1447,Z1447⟩⟩,⟨⟨Z459,(R u101 Z1891 101),Z3512,Z459⟩,⟨Z920,(R u101 Z2316 101),Z3776,Z920⟩,⟨(R u85 Z1156 85),Z2688,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u32 Z1511 32),(R Z3155 u117 117),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1516 32),(R (R Z3181 u58 58) u64 64),(R u65 Z19 65)⟩,⟨(R u12 Z471 12),(R u101 Z1938 101),Z3521,(R u12 Z471 12)⟩,⟨Z926,(R (R Z2351 u38 38) u48 48),Z3786,Z926⟩,⟨(R u85 Z1170 85),(R u56 Z2768 56),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z88,(R u32 Z1557 32),(R (R Z3236 u59 59) u64 64),Z88⟩,⟨(R Z509 u76 76),(R u121 Z2096 121),Z3579,(R Z509 u76 76)⟩,⟨(R (R Z988 u81 81) u91 91),Z2420,Z3860,(R (R Z988 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2852,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u36 Z1726 36),Z3322,(R u36 (R u12 Z156 12) 36)⟩,⟨Z720,(R Z2167 u122 122),Z3661,Z720⟩,⟨(R u85 Z1062 85),(R (R Z2565 u52 52) u58 58),Z3883,(R u85 Z1062 85)⟩,⟨(R Z1338 u122 122),(R u121 Z2943 121),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z1808,Z3437,(R (R u72 Z402 72) u104 104)⟩,⟨Z883,(R Z2221 u123 123),Z3722,Z883⟩,⟨(R u85 Z1112 85),Z2630,Z4126,(R u85 Z1112 85)⟩,⟨(R u85 Z1482 85),Z3105,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1532,Z3198,(R u1 Z37 1)⟩,⟨(R u12 Z475 12),(R u101 Z1996 101),Z3540,(R u12 Z475 12)⟩,⟨(R Z932 u81 81),Z2362,Z3810,(R Z932 u81 81)⟩,⟨(R u32 Z1187 32),Z2798,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1566 27),(R Z3259 u123 123),(R u65 Z117 65)⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z2117,Z3617,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u79 Z2426 79),Z3866,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1282 u81 81) u91 91),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1755,Z3331,(R (R Z191 u76 76) u100 100)⟩,⟨(R u79 Z753 79),Z2181,Z3668,(R u79 Z753 79)⟩,⟨(R u21 Z1077 21),Z2586,Z3950,(R u21 Z1077 21)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R Z429 u11 11),(R (R Z1814 u97 97) u100 100),Z3491,(R Z429 u11 11)⟩,⟨Z898,(R (R (R Z2274 u76 76) u100 100) u112 112),Z3746,Z898⟩,⟨(R u21 Z1131 21),(R Z2642 u123 123),(R (R Z4139 u48 48) u112 112),(R u21 Z1131 21)⟩,⟨(R u85 Z1493 85),(R u57 Z3117 57),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1544,(R Z3206 u122 122),(R u1 Z45 1)⟩,⟨Z491,(R Z2009 u104 104),Z3568,Z491⟩,⟨(R u27 Z945 27),Z2374,Z3827,(R u27 Z945 27)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2806,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1608 32),Z3291,(R u65 Z128 65)⟩,⟨(R u79 Z645 79),(R (R Z2143 u44 44) u58 58),Z3644,(R u79 Z645 79)⟩,⟨Z1035,Z2488,Z3875,Z1035⟩,⟨(R (R Z1311 u28 28) u58 58),(R u57 Z2926 57),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z290,(R (R Z1760 u97 97) u100 100),Z3339,Z290⟩,⟨(R u79 Z762 79),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3710,(R u79 Z762 79)⟩,⟨(R u21 Z1083 21),(R Z2592 u122 122),(R (R Z4025 u48 48) u112 112),(R u21 Z1083 21)⟩,⟨Z1435,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z1435,Z1435⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3508,(R u65 Z441 65)⟩,⟨(R Z904 u17 17),(R u37 Z2291 37),Z3763,(R Z904 u17 17)⟩,⟨(R u21 Z1142 21),Z2675,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u32 Z1503 32),(R u121 Z3138 121),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1548 u96 96),Z3211,(R u65 Z68 65)⟩,⟨Z503,(R u57 Z2074 57),Z3574,Z503⟩,⟨Z969,Z2382,Z3833,Z969⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2824,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z141,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z3317,Z141⟩,⟨Z707,Z2158,Z3654,Z707⟩,⟨Z1040,Z2541,Z3879,Z1040⟩,⟨Z1326,(R u121 Z2939 121),Z1326,Z1326⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R u36 Z1774 36),Z3432,(R u79 (R u72 Z335 72) 79)⟩,⟨(R u79 Z774 79),Z2211,Z3716,(R u79 Z774 79)⟩,⟨(R u85 Z1107 85),(R (R Z2615 u52 52) u59 59),(R (R Z4115 u48 48) u112 112),(R u85 Z1107 85)⟩,⟨(R u21 Z1449 21),(R (R Z3099 u122 122) u123 123),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u12 Z460 12),(R u101 Z1895 101),Z3514,(R u12 Z460 12)⟩,⟨Z922,Z2325,Z3778,Z922⟩,⟨(R u85 Z1159 85),(R (R Z2696 u100 100) u120 120),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u32 Z1512 32),Z3158,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
