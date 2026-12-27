import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2516497 : Store4 := (node (node (node (node (node (lf 57349) (lf 1564847) (lf 140754200363192) (lf 57349)) (node (lf 14429905047) (lf 15906480325) (lf 3260711) (lf 14429905047)) (node (lf 26391030841380) (lf 1126020867820241050) (lf 12215148598) (lf 26391030841380)) (node (lf 97318390276241) (lf 131407143297191) (lf 16644595832) (lf 97318390276241))) (node (node (lf 10134560903) (lf 6778691653) (lf 68727664902204) (lf 10134560903)) (node (lf 10335993998) (lf 1071971074416623758) (lf 3227973) (lf 10335993998)) (node (lf 385069) (lf 16980386013) (lf 13087604776) (lf 385069)) (node (lf 4026966052) (lf 1941739) (lf 14362214486) (lf 4026966052))) (node (node (lf 11342520455) (lf 127008023044231) (lf 16779165886) (lf 11342520455)) (node (lf 55528357437477) (lf 5839167571) (lf 3228003) (lf 55528357437477)) (node (lf 15906250925) (lf 141302345474257) (lf 15033172020) (lf 15906250925)) (node (lf 16711622825) (lf 1067481769849749676) (lf 15772467302) (lf 16711622825))) (node (node (lf 936845489248239752) (lf 1794255) (lf 3211529) (lf 936845489248239752)) (node (lf 56628540203047) (lf 118211661586583) (lf 3342715) (lf 56628540203047)) (node (lf 16040583343) (lf 55531914428452) (lf 12214730806) (lf 16040583343)) (node (lf 68723570860085) (lf 1007667) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 1335431) (lf 4161241120) (lf 2056315) (lf 1335431)) (node (lf 1777801) (lf 5436465223) (lf 3195179) (lf 1777801)) (node (lf 101716168335525) (lf 68725718605909) (lf 14362632278) (lf 101716168335525)) (node (lf 3691421747) (lf 1071984270166769830) (lf 15301640276) (lf 3691421747))) (node (node (lf 13355835527) (lf 55531042021381) (lf 141304224522429) (lf 13355835527)) (node (lf 6509830161) (lf 62128917192783) (lf 3260747) (lf 6509830161)) (node (lf 1925293) (lf 53332690001999) (lf 125355600674856) (lf 1925293)) (node (lf 34638307581975) (lf 1941613) (lf 126458870415456) (lf 34638307581975))) (node (node (lf 9731956871) (lf 4765294601) (lf 141304224751841) (lf 9731956871)) (node (lf 55528894275589) (lf 14698602707) (lf 3195245) (lf 55528894275589)) (node (lf 8707709976289488437388) (lf 140752589652176) (lf 1925172) (lf 8707709976289488437388)) (node (lf 4094124083) (lf 62129856897071) (lf 917611) (lf 4094124083))) (node (node (lf 47832446984211) (lf 1679437) (lf 3293463) (lf 47832446984211)) (node (lf 96218610196615) (lf 118761685827734) (lf 100065222246416) (lf 96218610196615)) (node (lf 3288719401) (lf 1044961022799544484) (lf 1597524) (lf 3288719401)) (node (lf 68723570810925) (lf 67076786634802) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 4630585349) (lf 680003) (lf 2072827) (lf 4630585349)) (node (lf 1532059) (lf 7449731143) (lf 3326251) (lf 1532059)) (node (lf 128104984289445) (lf 68725718556749) (lf 1335403) (lf 128104984289445)) (node (lf 3691405331) (lf 136904835915945) (lf 917588) (lf 3691405331))) (node (node (lf 7305658333200028598407) (lf 5839118407) (lf 1139548160517701820) (lf 7305658333200028598407)) (node (lf 417827) (lf 7584096337) (lf 3244381) (lf 417827)) (node (lf 1417261) (lf 1843297) (lf 11275206696) (lf 1417261)) (node (lf 855785096552530086) (lf 68726792429645) (lf 136354475212896) (lf 855785096552530086))) (node (node (lf 13892706439) (lf 5369266184) (lf 3195139) (lf 13892706439)) (node (lf 94569275629730) (lf 5704925252) (lf 3342701) (lf 94569275629730)) (node (lf 7449485359) (lf 6913040483) (lf 13087719478) (lf 7449485359)) (node (lf 12819341499) (lf 16040714415) (lf 16913358972) (lf 12819341499))) (node (node (lf 1237127) (lf 6241755205) (lf 3326241) (lf 1237127)) (node (lf 127005875364007) (lf 16711885015) (lf 123154966773776) (lf 127005875364007)) (node (lf 3288703017) (lf 61029808136231) (lf 15033983072) (lf 3288703017)) (node (lf 1564735) (lf 1859795) (lf 1564735) (lf 1564735)))) (node (node (node (lf 4764803079) (lf 1728707) (lf 2056379) (lf 4764803079)) (node (lf 1810587) (lf 14027448463) (lf 3309887) (lf 1810587)) (node (lf 6789194545579406164104) (lf 15101305051) (lf 16912769148) (lf 6789194545579406164104)) (node (lf 33538661834789) (lf 893035) (lf 125358687682646) (lf 33538661834789))) (node (node (lf 2751602697) (lf 56630687948871) (lf 17181917422) (lf 2751602697)) (node (lf 1466531) (lf 123709085573265) (lf 3211615) (lf 1466531)) (node (lf 4094009381) (lf 53332622934048) (lf 548916) (lf 4094009381)) (node (lf 855784546461073558) (lf 139104127590605) (lf 15301738596) (lf 855784546461073558))) (node (node (lf 792713258540826760) (lf 1695949) (lf 3293443) (lf 792713258540826760)) (node (lf 56628003282983) (lf 51682885648454) (lf 3252619) (lf 56628003282983)) (node (lf 12819243183) (lf 55531981545509) (lf 125356540198966) (lf 12819243183)) (node (lf 9224227824150620029082) (lf 62129789599792) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 14429642887) (lf 14832771277) (lf 3309861) (lf 14429642887)) (node (lf 8486285992611741450374) (lf 8255152219) (lf 136349106503696) (lf 8486285992611741450374)) (node (lf 7583703081) (lf 60480052314150) (lf 1597547) (lf 7583703081)) (node (lf 12819325111) (lf 2039929) (lf 12819325111) (lf 12819325111))))) (node (node (node (node (lf 155653) (lf 4228358177) (lf 140754200232120) (lf 155653)) (node (lf 118209782145159) (lf 15906611405) (lf 3309863) (lf 118209782145159)) (node (lf 22542538801160) (lf 1810525) (lf 1335363) (lf 22542538801160)) (node (lf 97318457409704) (lf 1071984270166999238) (lf 16913031292) (lf 97318457409704))) (node (node (lf 11208302727) (lf 5704818693) (lf 68727664771132) (lf 11208302727)) (node (lf 12751945878) (lf 1712209) (lf 3162443) (lf 12751945878)) (node (lf 483373) (lf 16980353229) (lf 11274977320) (lf 483373)) (node (lf 1499191) (lf 1958123) (lf 136353804124246) (lf 1499191))) (node (node (lf 11342585993) (lf 963883583311200390) (lf 17249050873) (lf 11342585993)) (node (lf 29139809902597) (lf 6107603027) (lf 3309923) (lf 29139809902597)) (node (lf 15906218149) (lf 1153045214430691536) (lf 15301640244) (lf 15906218149)) (node (lf 136351858475176) (lf 1135037413930401964) (lf 15435956326) (lf 136351858475176))) (node (node (lf 3422740499) (lf 1925327) (lf 3326217) (lf 3422740499)) (node (lf 56628540137479) (lf 118761685926086) (lf 10939924496) (lf 56628540137479)) (node (lf 16040452239) (lf 59380406452260) (lf 136351656640566) (lf 16040452239)) (node (lf 4094074925) (lf 811091) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 1597575) (lf 4161142816) (lf 8389615707) (lf 1597575)) (node (lf 1777849) (lf 6376005711) (lf 3244331) (lf 1777849)) (node (lf 128104984289447) (lf 53332555767885) (lf 15033720928) (lf 128104984289447)) (node (lf 3959857203) (lf 1071983720075411622) (lf 15435874388) (lf 3959857203))) (node (node (lf 11208417415) (lf 97926681115943859833552900) (lf 1153060609606910172) (lf 11208417415)) (node (lf 158336117121040) (lf 6510223437) (lf 3293515) (lf 158336117121040)) (node (lf 1925295) (lf 12913153249393756520526) (lf 126455112319016) (lf 1925295)) (node (lf 34088551858214) (lf 68727060930661) (lf 15033262176) (lf 34088551858214))) (node (node (lf 11745239183) (lf 5369282628) (lf 141304157634784) (lf 11745239183)) (node (lf 88255274378863047984037892) (lf 119861130453186) (lf 3244397) (lf 88255274378863047984037892)) (node (lf 1433647) (lf 140752589619408) (lf 917556) (lf 1433647)) (node (lf 8254890043) (lf 13503516619794991923246) (lf 1925232) (lf 8254890043))) (node (node (lf 47832446984199) (lf 5436448837) (lf 3326235) (lf 47832446984199)) (node (lf 100616656707719) (lf 118211594469526) (lf 13087408144) (lf 100616656707719)) (node (lf 62125695688745) (lf 1062975421309026468) (lf 14362001475) (lf 62125695688745)) (node (lf 11658900734477227950124) (lf 2056419) (lf 11658900734477227950124) (lf 11658900734477227950124)))) (node (node (node (lf 4630814725) (lf 811075) (lf 16980599003) (lf 4630814725)) (node (lf 1794203) (lf 7449862223) (lf 3309875) (lf 1794203)) (node (lf 128105521160357) (lf 12839492374438441861196) (lf 1925283) (lf 128105521160357)) (node (lf 92484965266054652776169490) (lf 136904835899561) (lf 16643981396) (lf 92484965266054652776169490))) (node (node (lf 1122313) (lf 6912860231) (lf 1153060608667254972) (lf 1122313)) (node (lf 811043) (lf 6510223377) (lf 3277149) (lf 811043)) (node (lf 3288703013) (lf 53332690051153) (lf 136350717116456) (lf 3288703013)) (node (lf 855785096552530070) (lf 110016382146554406048989228) (lf 138553498501216) (lf 855785096552530070))) (node (node (lf 13892968591) (lf 647245) (lf 3219847) (lf 13892968591)) (node (lf 1368103) (lf 6174711876) (lf 3285391) (lf 1368103)) (node (lf 4228243495) (lf 106993846205060452603936802) (lf 12214501430) (lf 4228243495)) (node (lf 12819325083) (lf 1076488969238724782) (lf 16643981424) (lf 12819325083))) (node (node (lf 1499287) (lf 7315497029) (lf 3178789) (lf 1499287)) (node (lf 127005338427527) (lf 16711950553) (lf 125353990062096) (lf 127005338427527)) (node (lf 7583703085) (lf 60480052543558) (lf 15302418532) (lf 7583703085)) (node (lf 4228341815) (lf 1859763) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 2617434119) (lf 1613893) (lf 2072701) (lf 2617434119)) (node (lf 14832328845) (lf 16040714439) (lf 3326271) (lf 14832328845)) (node (lf 8560081976655523119240) (lf 16980353243) (lf 11274715176) (lf 8560081976655523119240)) (node (lf 32988906012708) (lf 909419) (lf 126458199326806) (lf 32988906012708))) (node (node (lf 9740061023700435124228) (lf 56630687883271) (lf 140754267521214) (lf 9740061023700435124228)) (node (lf 1859747) (lf 123709085556881) (lf 3318163) (lf 1859747)) (node (lf 7315234853) (lf 53332622835744) (lf 1597492) (lf 7315234853)) (node (lf 12416639145) (lf 139104127590573) (lf 136354743648356) (lf 12416639145))) (node (node (lf 936828446616682632) (lf 1679555) (lf 3318163) (lf 936828446616682632)) (node (lf 30239321546759) (lf 51682885648406) (lf 3187075) (lf 30239321546759)) (node (lf 11745419407) (lf 59930162274341) (lf 126456051843126) (lf 11745419407)) (node (lf 1548349) (lf 62129655382064) (lf 1548349) (lf 1548349))) (node (node (lf 14429905047) (lf 15906513101) (lf 3326245) (lf 14429905047)) (node (lf 1384489) (lf 6376087635) (lf 11275624488) (lf 1384489)) (node (lf 62125695639569) (lf 495452590436827174) (lf 1925315) (lf 62125695639569)) (node (lf 1564859) (lf 141303956185305) (lf 1564859) (lf 1564859))))) (node (node (node (node (lf 155655) (lf 4094042145) (lf 136904768684216) (lf 155655)) (node (lf 1515671) (lf 15906480269) (lf 3326247) (lf 1515671)) (node (lf 26391030841352) (lf 53332555817045) (lf 1597603) (lf 26391030841352)) (node (lf 97318457409680) (lf 1071984270166999206) (lf 14362001492) (lf 97318457409680))) (node (node (lf 13355786375) (lf 6778560517) (lf 68726725247036) (lf 13355786375)) (node (lf 12751945870) (lf 6510223439) (lf 3195211) (lf 12751945870)) (node (lf 10994736881380318609442) (lf 1135030266232520908) (lf 117659019165736) (lf 10994736881380318609442)) (node (lf 34638307680295) (lf 1925347) (lf 138552827412566) (lf 34638307680295))) (node (node (lf 11611021453) (lf 1035941177349128326) (lf 17249050849) (lf 11611021453)) (node (lf 55528894308389) (lf 5704933395) (lf 3342691) (lf 55528894308389)) (node (lf 15906349229) (lf 123709823844560) (lf 15435874356) (lf 15906349229)) (node (lf 1531963) (lf 1957999) (lf 136354877866086) (lf 1531963))) (node (node (lf 369322658980085779) (lf 1794243) (lf 3211543) (lf 369322658980085779)) (node (lf 88859811084653856798556166) (lf 118761685926038) (lf 92368640737296) (lf 88859811084653856798556166)) (node (lf 8781505959783715618958) (lf 1062977070778040516) (lf 138550679928886) (lf 8781505959783715618958)) (node (lf 8389107765) (lf 811059) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 13020446854) (lf 4026925088) (lf 8389615675) (lf 13020446854)) (node (lf 118759605059720) (lf 7449747535) (lf 3260715) (lf 118759605059720)) (node (lf 128105521160359) (lf 68725987057749) (lf 15302156388) (lf 128105521160359)) (node (lf 3557187603) (lf 136904835916005) (lf 876628) (lf 3557187603))) (node (node (lf 13355901063) (lf 13691822274) (lf 1153060609606910140) (lf 13355901063)) (node (lf 303139) (lf 7583965261) (lf 3342667) (lf 303139)) (node (lf 1925307) (lf 1576312652513886286) (lf 11275165736) (lf 1925307)) (node (lf 34088551858198) (lf 62129722662989) (lf 15772418144) (lf 34088551858198))) (node (node (lf 13892722831) (lf 4698177544) (lf 3162371) (lf 13892722831)) (node (lf 88255274414894044026257412) (lf 50583239802948) (lf 3260781) (lf 88255274414894044026257412)) (node (lf 3288719399) (lf 1153045214430691536) (lf 16643981364) (lf 3288719399)) (node (lf 4228341811) (lf 16040911055) (lf 16644923512) (lf 4228341811))) (node (node (lf 1252030384766599174) (lf 6241787981) (lf 3211553) (lf 1252030384766599174)) (node (lf 127005875314855) (lf 136904298930391) (lf 9664364560) (lf 127005875314855)) (node (lf 7583703087) (lf 1062977070777794724) (lf 14362894422) (lf 7583703087)) (node (lf 16980091067) (lf 2056403) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 1105927) (lf 1614019) (lf 16980598971) (lf 1105927)) (node (lf 1269901) (lf 14027448519) (lf 3326269) (lf 1269901)) (node (lf 128105521225897) (lf 12839492372788973043788) (lf 1335408) (lf 128105521225897)) (node (lf 12550856883) (lf 136355080093864) (lf 16912449620) (lf 12550856883))) (node (node (lf 2751537159) (lf 6912925767) (lf 17249034479) (lf 2751537159)) (node (lf 1351843) (lf 7583965201) (lf 3293533) (lf 1351843)) (node (lf 4094042157) (lf 53332690051105) (lf 138549740404776) (lf 4094042157)) (node (lf 828762948696850582) (lf 110016824881924623630434348) (lf 15301697636) (lf 828762948696850582))) (node (node (lf 927837190414786694) (lf 745551) (lf 3227907) (lf 927837190414786694)) (node (lf 30239724216359) (lf 1761367) (lf 3309935) (lf 30239724216359)) (node (lf 7449468967) (lf 15504023779) (lf 117659958689846) (lf 7449468967)) (node (lf 12550824091) (lf 62129789829200) (lf 16912449648) (lf 12550824091))) (node (node (lf 1761431) (lf 7315628109) (lf 3195173) (lf 1761431)) (node (lf 127005875298439) (lf 136354476007638) (lf 15771762704) (lf 127005875298439)) (node (lf 62125695672337) (lf 60480052543526) (lf 15436636262) (lf 62125695672337)) (node (lf 4228309039) (lf 1728691) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 4764917767) (lf 5704884293) (lf 68727731888189) (lf 4764917767)) (node (lf 120958896783500) (lf 13893165199) (lf 3350935) (lf 120958896783500)) (node (lf 8560118005452542083208) (lf 139103322218701) (lf 100066832859176) (lf 8560118005452542083208)) (node (lf 4026966066) (lf 876643) (lf 14362173526) (lf 4026966066))) (node (node (lf 9731907719) (lf 127008023109831) (lf 17181917374) (lf 9731907719)) (node (lf 1351717) (lf 123159329751244) (lf 3342687) (lf 1351717)) (node (lf 7315365933) (lf 53332488618016) (lf 688180) (lf 7315365933)) (node (lf 136901614297257) (lf 130307497500845) (lf 138553766936676) (lf 136901614297257))) (node (node (lf 936845489248256140) (lf 1925325) (lf 3326211) (lf 936845489248256140)) (node (lf 56628540153895) (lf 47834259308566) (lf 3219847) (lf 56628540153895)) (node (lf 16040452263) (lf 59380406698052) (lf 12214689846) (lf 16040452263)) (node (lf 4094124085) (lf 1007715) (lf 4094124085) (lf 4094124085))) (node (node (lf 12282159239) (lf 14027432077) (lf 3211559) (lf 12282159239)) (node (lf 26940786663461) (lf 14832853203) (lf 426019) (lf 26940786663461)) (node (lf 7583703057) (lf 131407277777095) (lf 917571) (lf 7583703057)) (node (lf 12819292335) (lf 141303956185273) (lf 12819292335) (lf 12819292335))))) (node (node (node (node (lf 9518817198302440767492) (lf 4161241136) (lf 1153058409375531192) (lf 9518817198302440767492)) (node (lf 1777815) (lf 1695823) (lf 3162411) (lf 1777815)) (node (lf 26391030824968) (lf 68725987057755) (lf 1335380) (lf 26391030824968)) (node (lf 1466419) (lf 1044962122311188646) (lf 15033172052) (lf 1466419))) (node (node (lf 11208351879) (lf 55531042086981) (lf 141304224653533) (lf 11208351879)) (node (lf 12751913102) (lf 7583965263) (lf 3244363) (lf 12751913102)) (node (lf 1417379) (lf 53332690034775) (lf 123156577386536) (lf 1417379)) (node (lf 30239992635415) (lf 2056427) (lf 125359358771296) (lf 30239992635415))) (node (node (lf 13758505101) (lf 5436399685) (lf 17249018081) (lf 13758505101)) (node (lf 55528894341157) (lf 5839151123) (lf 3178861) (lf 55528894341157)) (node (lf 15906218125) (lf 140752589652184) (lf 876596) (lf 15906218125)) (node (lf 4228358203) (lf 62129856897103) (lf 138553901154406) (lf 4228358203))) (node (node (lf 1237015) (lf 1053962173398220994) (lf 3277079) (lf 1237015)) (node (lf 88859811120685952352403462) (lf 972895731106496662) (lf 9664102416) (lf 88859811120685952352403462)) (node (lf 1450033) (lf 1062977070778040484) (lf 688195) (lf 1450033)) (node (lf 8389107757) (lf 679987) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 2483101701) (lf 565315) (lf 13946297033705294348346) (lf 2483101701)) (node (lf 155037179789339) (lf 6375989319) (lf 3309867) (lf 155037179789339)) (node (lf 128104447402121) (lf 68725987057741) (lf 15436374118) (lf 128104447402121)) (node (lf 3959873587) (lf 128108608659625) (lf 1925204) (lf 3959873587))) (node (node (lf 13356032135) (lf 1630279) (lf 1153060609606779068) (lf 13356032135)) (node (lf 319523) (lf 62128917192781) (lf 3178845) (lf 319523)) (node (lf 1053944579064430754) (lf 1576312102422495310) (lf 15771959336) (lf 1053944579064430754)) (node (lf 30239925518358) (lf 68727060930637) (lf 15033303136) (lf 30239925518358))) (node (node (lf 11745222791) (lf 5369282568) (lf 3187075) (lf 11745222791)) (node (lf 125905692598437) (lf 6174711890) (lf 3309933) (lf 125905692598437)) (node (lf 4228259887) (lf 1859683) (lf 16912449588) (lf 4228259887)) (node (lf 4228341787) (lf 16040911023) (lf 16912449643) (lf 4228341787))) (node (node (lf 1252047976952643590) (lf 7315529805) (lf 3293473) (lf 1252047976952643590)) (node (lf 127004935774343) (lf 15101272279) (lf 117657408552976) (lf 127004935774343)) (node (lf 62125695688721) (lf 1892455) (lf 15033172035) (lf 62125695688721)) (node (lf 16980091053) (lf 2056371) (lf 16980091053) (lf 16980091053)))) (node (node (node (lf 1543577607) (lf 1630403) (lf 2056411) (lf 1543577607)) (node (lf 1548443) (lf 16040730831) (lf 3277119) (lf 1548443)) (node (lf 128104984289417) (lf 139103322218715) (lf 16644333688) (lf 128104984289417)) (node (lf 102266796662946) (lf 1925227) (lf 123159664394326) (lf 102266796662946))) (node (node (lf 2751537157) (lf 5839052807) (lf 17248936127) (lf 2751537157)) (node (lf 1368227) (lf 62128917192721) (lf 3342685) (lf 1368227)) (node (lf 7315267629) (lf 53332622934096) (lf 12214255668) (lf 7315267629)) (node (lf 855785096552431766) (lf 110016824868412175078228012) (lf 15772450916) (lf 855785096552431766))) (node (node (lf 114910844559501) (lf 12175328519692063703106) (lf 3252619) (lf 114910844559501)) (node (lf 25841275035655) (lf 52232641372183) (lf 3342703) (lf 25841275035655)) (node (lf 7449600047) (lf 1876069) (lf 123157516910646) (lf 7449600047)) (node (lf 16845856923) (lf 62129789829168) (lf 138555109113976) (lf 16845856923))) (node (node (lf 12282159239) (lf 14027432133) (lf 3227941) (lf 12282159239)) (node (lf 6715398561535624495238) (lf 6376104027) (lf 9664593936) (lf 6715398561535624495238)) (node (lf 3288670225) (lf 56631426072614) (lf 1925187) (lf 3288670225)) (node (lf 1432179320012849198) (lf 137454121795762) (lf 1432179320012849198) (lf 1432179320012849198)))) (node (node (node (lf 4765048839) (lf 6778626117) (lf 68727664902236) (lf 4765048839)) (node (lf 12819030159) (lf 16040714383) (lf 3178821) (lf 12819030159)) (node (lf 8560118009301034123400) (lf 15101305037) (lf 11274838056) (lf 8560118009301034123400)) (node (lf 3557179428) (lf 1007723) (lf 15772336214) (lf 3557179428))) (node (node (lf 92918464454791) (lf 118211393151111) (lf 17181819070) (lf 92918464454791)) (node (lf 29140078370853) (lf 1728595) (lf 3162467) (lf 29140078370853)) (node (lf 11879686309) (lf 123709890961617) (lf 14362001460) (lf 11879686309)) (node (lf 16711622839) (lf 139104127393965) (lf 15435915366) (lf 16711622839))) (node (node (lf 936845489248256136) (lf 1695939) (lf 3350935) (lf 936845489248256136)) (node (lf 56627600613383) (lf 119311441649815) (lf 3309947) (lf 56627600613383)) (node (lf 12819226767) (lf 59380406698020) (lf 15772074038) (lf 12819226767)) (node (lf 8389107771) (lf 1007699) (lf 8389107771) (lf 8389107771))) (node (node (lf 14429642887) (lf 14832738501) (lf 3227943) (lf 14429642887)) (node (lf 26940786663433) (lf 14698569883) (lf 1335348) (lf 26940786663433)) (node (lf 97318524493969) (lf 131407277777063) (lf 1597552) (lf 97318524493969)) (node (lf 1564855) (lf 140754200363224) (lf 1564855) (lf 1564855))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb62207c39f081d 0xb6a2ecc2390652 0xf7c16642db8582 0xf940d745db883e) (w 0xfcc1c245dd86ee 0x17861f684388bbf 0x10aa2f1c1890359 0xb0416745e58822)) (q (w 0x17a603a82e48bcf 0x12022f5c0710019 0x110c2f2448189a6 0xdca2f6c54d0a9e) (w 0xb0416c45ef86a2 0x17ce26e84a48be3 0x10ba266c4d30999 0x110c1ff45f58822))) (q (q (w 0x17e60ff81b68bef 0x6ca2fdc3e306c1 0x7042a645fd83fe 0x104421645ff8a36) (w 0x180e07780308c03 0x1b2302c4450be9 0x6240cf460788ca 0x116e22d84688c13)) (q (w 0x95c24784bb0955 0x3ac0da4469824a 0x49422f84908c17 0x183607581b68923) (w 0x4ba307c3e506c1 0x7c41054611882a 0x18560dd85368c27 0x4fc09746178a36)))) (q (q (q (w 0x145c2c0800c8c33 0x14b40dd855c8b03 0x187616082d08c37 0x10020fcc1f9025d) (w 0xfd40da461f8886 0xf9e1f382d08c43 0xd32247c48f0249 0x15b42f5434d8642)) (q (w 0x17aa311c0750a12 0x14022f5c5690a0e 0x189605b80b9036a 0x14da313c1890339) (w 0x3140cd4629837e 0x18b620884388c57 0x122c317c4d908a9 0xea41ed4631800e))) (q (q (w 0x1c31784a68c67 0x114c303462f84ae 0xc02229c00708a2 0xd9a180c0930636) (w 0x6240d546358772 0x7b40f7812e8c6f 0x117622f845c8c73 0xb3422fc3e306b9)) (q (w 0x18f60ca83f68c77 0x158231fc0bd033d 0xcf2320c5590756 0x106409746438562) (w 0x191e158824e8c8b 0xb32324c22105a5 0x1154003464b8442 0x244051445588ae))))) (q (q (q (q (w 0x1936110854288af 0x492327c2210ab1 0xacc19e46318c62 0x122e24581248ca3) (w 0x95a329c3dd06b9 0xf7c21144a7894e 0x88412543df859a 0x195e22185bc8cab)) (q (w 0x195232cc4430ba9 0x2440ec465b8562 0x19761dd836683b3 0x1a32fc30b0599) (w 0x1102226c44f089a 0xe9c322444f83fe 0x1986208843a8c8b 0x6ba121c2170485))) (q (q (w 0x79421046638312 0x176022805c8ccb 0x199e0ce83e10845 0xaf2334c1fb0881) (w 0x19ae02c805f008e 0x18b2336c2f10809 0x5e4106466f8886 0x19ce1d5841e8ce3)) (q (w 0x75e0eb81d507ed 0xb7233ac1770419 0x17cc25c467780ce 0x19a22f9c32f04ae) (w 0xbc00644198832 0x152334c0b7042e 0x85c006405582b6 0x19ee03981b28cf3)))) (q (q (q (w 0xd1233ec2f107fd 0xad41ed467f852a 0x19ee0df867a8d03 0x1a0e0cf83e506bd) (w 0xb74342c3e306e5 0x1a26025805e8d0f 0xe34345c355070d 0x1a3e1e7812e8d1b)) (q (w 0xdd2348c2c905c5 0xbc0da469386a2 0xf8c1bb4695805a 0x1a661aa83848d2f) (w 0x10b234dc0dd06f1 0x1ec312469d8752 0x1a7e18c83468c4b 0x1012350c3ab0841))) (q (q (w 0xad412846a3871a 0xb72353c0390d4b 0x8d416e46978d2e 0x18660ac86188d53) (w 0x1a355c025070d 0x5041b5445d88ba 0x1abe01c82508d5b 0x29a358c23506f1)) (q (w 0x7f40fc46b38096 0x1ad61e2844083f3 0x5dc27b46b783e2 0x68c31246b982f2) (w 0x1aee1aa83828c4b 0x10f235ec3eb06d5 0x1afe322812f03f6 0x152360c2210b79)))))) (q (q (q (q (q (w 0xe8c1e94055804e 0x85e10b824487a7 0x8b2122c2190595 0x2dc07b4215842a) (w 0x3e605b80f881ef 0xf0a116c3a10781 0x2d406842cb8742 0x65e0ea819681a3)) (q (w 0xeda0eac0b50c31 0xe641da43b78732 0xece1cc83b2876b 0x392073c0af01cd) (w 0x2c40c940af815e 0x64e107822a81cb 0xd4a115c39b0795 0x2b40654353873a))) (q (q (w 0x33605680cc8197 0x1a1e0c459000d 0x121c092400788a2 0xf2e24481248787) (w 0x392092c48d0249 0x128c12b40e58926 0x1166252825688a3 0x95a243c4a904ad)) (q (w 0x12b412b44898956 0x1236260835284af 0xd4a249c4c506a5 0x12fc1a944a38986) (w 0x1296270840e86a7 0xf0a207c4df081d 0x136c22843c389b6 0xd4e26d835288a3)))) (q (q (q (w 0x132223ac4dd08e9 0x137400344a989ba 0xf2e26e83ca800f 0x11da22cc4dd08b1) (w 0x136423f447789b2 0x128626c84a088ff 0x492246c4d90919 0x134c243412589a6)) (q (w 0x11be25d846e890f 0xf02255c4bb0969 0x12ec24443c18976 0x126e24e849a8913) (w 0x11aa23dc49d08f5 0x1274242446b893a 0x118e24e8462890b 0x11c224ac49d0929))) (q (q (w 0x15ec0064471893a 0x97e12f800c893b 0x3210cc2190019 0x96c00644ad8af2) (w 0x996132800c84b7 0x3225ac5210019 0x15a400644bb8ae6 0x13062c1800c897f)) (q (w 0x32261c57f0019 0x154400644c58ada 0x134e2ba800c8993 0x3226cc5710019) (w 0x13ac00644db8a76 0x13762828266801b 0x1372005c00b04cd 0x144c24e42678a26))))) (q (q (q (q (w 0x65e05c8196893b 0x124a256c5110959 0x2cc25144938166 0xd4e05983528947) (w 0x12d2059c0b30919 0x143425d448d89f6 0x12ee28384be896b 0x130a25fc5190981)) (q (w 0x142426244c18a2a 0x131628084c88987 0x1362264c50f09a5 0x13fc26d44d38a16) (w 0x36271800c89b3 0xd8a26dc0c50d05 0x183c0cd44dd818a 0x62c31844df818a))) (q (q (w 0x67406184e1831a 0x2c2c044e38342 0x3b41c344eb8b9a 0x14860a2842e8a0b) (w 0x8d42a2453b845a 0x15a60be820a8aa3 0x123229dc53b0855 0x1dc26c456d80ee)) (q (w 0x1a841f0862a8ae3 0x5640af80588ae7 0xb14161862e82bf 0x15e615882508aeb) (w 0x18422bdc3e70339 0x15fe219842f0282 0x95a2c1c4110879 0x1a4a154c2a9055e)))) (q (q (q (w 0xf1421c45cd81ba 0xe641cd83d68c1f 0x104c16483008c23 0x122426783b68603) (w 0x18660c881ac8827 0xdda317c3050599 0xa0c217463181ba 0x41c1ad83da8d07)) (q (w 0x1b161d483d48d87 0x1b1e024804500b1 0xf52157c2af0679 0x173a364c3990736) (w 0x1b2e1cc839f0842 0xfa2366c39f083d 0x1034211418f831e 0x84410782cc8d9f))) (q (q (w 0x114426383b48da3 0x7fc2c146d38732 0x1b361cc86cc8dab 0x1b3a09ac1350849) (w 0x194c20f46cf83be 0xdda135c3b104d6 0xd441af46d7803a 0xb4c11385748db3)) (q (w 0xdca113c6d1059e 0x1b5a368c28f0526 0x7c40d546d78036 0x1b761a8835c8db7) (w 0xd8e138827506c5 0x12d236fc1db0411 0x4dc09a46e18016 0x1b8e225843c826b))))))) (q (q (q (q (q (q (w 0xd72372c0810371 0x108a373c399073a 0x5c424746e98816 0x2c26146eb82d2) (w 0x7dc10446ed8b3e 0x1bc624b81f68ddf 0x41220ac4150861 0xb0c31740d781ae)) (q (w 0x1bce22186008c5f 0x10bc1d483030c75 0xf6a37ac4110de6 0xacc19d46f78756) (w 0xe8c1d384388df3 0x1bf618685648df7 0x1bfe18683ab0c75 0x13062e5800b0981))) (q (q (w 0xe1c1c1815d01ed 0x1c0e0b083d28e03 0x1bca382c5830c5a 0x76c34e47078d06) (w 0x1c2602480588d3b 0xa94125828f0675 0x87c1d8835c8e17 0x1b46368833a8763)) (q (w 0x3860fa80e10355 0xdca386c0e3035d 0x1b44387c28d0512 0x1c46117824a8da3) (w 0x1c4e1c186690709 0x1c561be829b042d 0x100a38bc4490805 0xeac1eb4719888e)))) (q (q (q (w 0x1a060be86808e37 0x10e238ec2f30e2d 0x884126471f8e2a 0x1c8617785e8849b) (w 0x1aaa391c3a906d9 0xbcc38c40238046 0x1c6603d82e48d57 0x232392c2b10675)) (q (w 0xdca393c03d00e2 0x10c2394c3c70466 0x3d4346472b8776 0xe341aa87128d1b) (w 0x1cbe11083608e5b 0x190a22fc45f05a1 0x4d41064643861e 0xbec167413583ce))) (q (q (w 0x7942b942fb85ee 0x112417983468e63 0x10fc0b180a68e67 0x1cde0e5818e8e6b) (w 0x1ce61a58299014d 0x10c239dc14301a1 0x80421e473d8772 0x1cce19087328e7f)) (q (w 0xffa3a0c4430b05 0xb417243ff871a 0x8fc174474385c6 0x1c0c21e474580fe) (w 0x84416847038872 0xfb43a14747841e 0x1d1e3a385668e93 0xd123a5c297087d))))) (q (q (q (q (w 0xad41ec474d863e 0xb243a1474f82fa 0x1d4e1c884048ea3 0x10923aac17907b1) (w 0x704202475783ca 0x6b23acc39105e2 0x85c171475b80ce 0x1d7e16482e48ebb)) (q (w 0xd923b0c1bf0809 0x1cee1f883690e76 0x10c23b1c0330119 0x7fc0dc46338c66) (w 0x1d9e15183488ecb 0x6d23b4c4430805 0x11fc073476b81da 0x163c00584ba8edb))) (q (q (w 0xb9412082188edf 0x124301477185d2 0xb0416e46038482 0x9d417b82568ee7) (w 0x1dde1aa85048eeb 0x105609786390829 0x19823bcc30d07bd 0x744097477b83f2)) (q (w 0x516217842b028a 0xcda0e8c4e10339 0x4c22944e1848e 0x6740d08189031a) (w 0x1ec17782e888a7 0x1dde1c787768efb 0xf4a3bfc13b0849 0x66a3c0c163053e)))) (q (q (q (w 0xb723bfc1e90efe 0x1e0e03581af003e 0xbc42f487270431 0x1e1e16086a88f0b) (w 0x1a62041c0830c15 0x7c42c140f181e2 0xea40ed84308c17 0xcf41ed820d0606)) (q (w 0x5f415b80a90d33 0x180e01f8602856f 0xf623c4c3c5087d 0xa0410a478b8562) (w 0x1e3e1f682ea8f1b 0x111c20047918882 0x1e5618685e68f27 0x90a3cbc3b30841))) (q (q (w 0x19da3ccc3850536 0xbcc2034677845e 0x1e6e0de8404880f 0x51e14281470459) (w 0x67a142c30b055d 0x2b627e80ad0162 0x1a22058c1bf0e39 0x9b41ed42af82fe)) (q (w 0x6540ec44fd84ea 0x128e10984a28d13 0x124a059c2130165 0x84c1a944938426) (w 0xd4e03f86028427 0x1c1a301c3990ee9 0xe6420947078822 0x1bd622186f48827)))))) (q (q (q (q (q (w 0x9aa383c4430e0d 0x314304426b84da 0xc14185825684db 0x1dd624983e88e3b) (w 0x18b2064c0c9033d 0x6f4200479d888a 0x1e8611a83728f3f 0xcb2370c5b70dc1)) (q (w 0xbaa3d1c4590972 0x6440d742c98592 0x554115419180d2 0x17c4145824e835f) (w 0x4cc06647a58462 0xac415984f68267 0x1e9e1e784408567 0x1a3e1c583a30d1d))) (q (q (w 0xd841ae813b0769 0xc3419b436187c6 0x1eae19084308f53 0x1eb60a6815507b1) (w 0xf541ec81370825 0x6ac00d806e8f5f 0xbc17447b1835a 0x9417447b38056)) (q (w 0x111436a40218042 0x138e05684e28f6b 0x1a226c0ad0899 0x2b42ba4007815a) (w 0x1176056845c8aeb 0xf0222ac0ad08a9 0x2b424743c1815a 0x12460568490891f)))) (q (q (q (w 0xf0a245c0ad0915 0x2b41e543c3815a 0x49605681248797 0x11a2113c0ad044d) (w 0x2b43754469815a 0x114e05684528dd7 0x1612056c0ad03a1 0x6ec2b241d185e2)) (q (w 0x1ee624384b28f6f 0x11e23ddc5df0369 0x134a3dec0cb0782 0x95a3dfc5ad0016) (w 0x7cc37547c188ba 0xba23e1c209041a 0x1f1e3b887c5842e 0x1bc2303c0070c0d))) (q (q (w 0x31c0cd46f1824a 0xca419384a68f93 0xa0c13d83448f97 0x1f3610e87c08507) (w 0x1f3e1d083a70859 0xe8412e821506c9 0x34c1c547d1874a 0x1f5606281068fa7)) (q (w 0x18da3e7c7cf0ba1 0x37408247d781ba 0x4a406883668fb3 0x29a3edc3a50742) (w 0x29a3eec02d0052 0x232013c02b004e 0xe9c22747df80f6 0x7943e747e18746))))) (q (q (q (q (w 0x181c16e47cf83b6 0x4ac09481828fc7 0x1f9e0b3820a8fcb 0x1522309c6130881) (w 0x7fc069855f0c6e 0xe9c220838503e2 0x1a3a3f4c3a50746 0x172c11082b10e22)) (q (w 0x1fa41c7810b0b6e 0x4b428981290b1e 0x42e2d687e5074a 0x76c0f287ab0ba1) (w 0x59c1d083a7040e 0xe9c0f884408e23 0x1c442a447e58746 0xb92085c7e50216))) (q (q (w 0x1ca422846218c42 0xcc418985cb095e 0x1e2a388c577072e 0xe5c23486d30792) (w 0x42c2e081670aee 0x8cc387824a8e53 0x1c442d687290467 0x9d408585c106a2)) (q (w 0xd7416882d30586 0x78c08585c106a2 0x8842c781e503ba 0x42e3e885b70b1e) (w 0x42c387c7e5040d 0x59c387410b82ce 0x42e08585488e1f 0x10e2388c1e5040d)))) (q (q (q (w 0x1ca61d183a7088e 0x1fa60ee81e30921 0x8ee11d806b0d2d 0x110c2db83ab0ba1) (w 0x25405046978726 0x1274024807100b6 0xcc4131825d057a 0x42c0c28183022e)) (q (w 0x107a085c1290256 0x1c3a095c40b0612 0x11142e8854903ca 0x42e37d810b0b5a) (w 0x135a0c1c07505d1 0xf2423441858922 0x135e1d1866e883f 0xeac387c0c50db1))) (q (q (w 0x14bc2a487db0b6e 0x8d432a85b68fb7 0x19b42cf87d10562 0xe941d187130b82) (w 0x172a336c58f0b96 0x170433681c10fb6 0x17441d283a30e26 0x111c2d6466d89ae)) (q (w 0xcda336c6fb0cda 0x98c38147d18562 0x1f6e1d3866d0722 0x163a3f5c22106b9) (w 0x16dc1a8835d0442 0x1bfe11086fe8fdb 0xe442e086970fd9 0x14bc3ed85cb0726)))))))) (q (q (q (q (q (q (q (w 0x1bdc2e846978cda 0xac434b817909ae 0xe9c30944d78b96 0x172c34b81790746) (w 0xfec04f808c8c27 0xcc37d844100be 0x42c1d183a70c8e 0xcc42e5825d057a)) (q (w 0x1e142cf823504c6 0x184c28980a909ea 0x135c2db838d0b82 0x1ca42d6409f8cda) (w 0x1d43b8409f813e 0x135e0ed820684c7 0x81a27ac0dd0d61 0x14bc2a481790f9e))) (q (q (w 0x10ec0f885cb0382 0x27c1fe83a3074e 0xa410b409f8cda 0x10ee0bc8206874f) (w 0xcda309c22105a1 0xf0c2634307860e 0x122c06d84548cdb 0x1ac60bc83da8d2f)) (q (w 0x81a37bc4450df5 0x4dc1ea46fb82e6 0x196e32d85b6826f 0xdaa394c30b0679) (w 0x23a1d0c3a50742 0xf2c23e408f839e 0x15405340af815e 0x135e0bc84d6839f)))) (q (q (q (w 0x157a3c2c0970f55 0x7943e7c7e10c4e 0x16b42a486f70ba2 0x174601c824e8b5b) (w 0xe842c7821b0c39 0x16da30ec12901a2 0x157c297861d04da 0x115230ec5490fc2)) (q (w 0x1f3c2a446f780d6 0x124438e82ce8f9f 0x15dc1cb80e10bb2 0x176616081890b5a) (w 0x43408782f50119 0x17642e0868f0706 0x17c416d822f00ce 0x1f3c0f181dd0b1e))) (q (q (w 0x4b428983a30252 0x157c16a8331074a 0x27c2d685490fc2 0x38c11d409f8c3a) (w 0x80c1428468821b 0x16b42bb839703ea 0xe141c7865a821f 0x34c16b85d90b82)) (q (w 0xe8c0878637035a 0xc9c1948189074a 0x163c0ee81e30b5a 0x1f842af87cf0b96) (w 0x27e04f861d0a92 0x43e0a9815706e9 0x81c31b80fd0335 0x189c2a441298312))))) (q (q (q (q (w 0x4640c3863e825b 0x42c0dd80eb0106 0x1eb41da40838082 0x115415284cb0916) (w 0xf8c162857506ba 0x192406482d10616 0x2f41d085b70442 0x1f940c486370c12)) (q (w 0x5410a80830abe 0x15dc1cb825d093a 0x7740f1809f0b3e 0x42e2d6858f03ca) (w 0x97632582210bf5 0x1f740dc83f505d5 0x7fc04f859f004e 0x9041c542a5893a))) (q (q (w 0x1f5c06985c1093a 0xa942af87e50c6e 0x167c1d283a30a92 0x1272152c52f013e) (w 0xa9404f859f0106 0x157c085812c8107 0x1d42a482a50106 0x123a041c09f0b3e)) (q (w 0xf6204fc4890182 0x160a060c2930516 0xbe41f4410b888a 0x121c2598312825b) (w 0x95612a8312854b 0x1ba216bc2c10c25 0x73407243978612 0x41c0a680e6839b)))) (q (q (q (w 0x7c08143a18206 0xe8e2578312803f 0xe96066812301c9 0x131c243c40d0f2d) (w 0x1276184845108d2 0x39a289c40d0841 0x4cc06681050242 0x12741d140e78742)) (q (w 0xf542e443a388a2 0x121e0ef8486893b 0x39a297c40f07d1 0x1c1e0847d08f2) (w 0x40c09981048a93 0xe641cf86648267 0xf3c10086608abf 0x3f607e86928aef))) (q (q (w 0x129c239847f01cd 0x69c099447f88a2 0x1214073458f87d2 0x84e109849308e6) (w 0x84c1f482f908fd 0x163a23fc54900c6 0x95c249847905f2 0x11fc034845d0782)) (q (w 0xb041188249046a 0x11fe00e82710e8e 0x11fa242c45b00d9 0xb0416c82db0446) (w 0x11a40ef83a288ff 0x121c1e543a38612 0xe8423e83cb8952 0x5c40bc83a30472)))))) (q (q (q (q (q (w 0x4c0838103029a 0x1f020a6c2710022 0xb421d1c2230462 0xb5c16082cf08fe) (w 0x11fe0bc861088fb 0x11f623e84878b92 0xfa2254c76d0915 0x121437545498396)) (q (w 0x163e30285ae890b 0x167e1cf839d07d1 0xa26144829107a9 0x16b605f81e30341) (w 0x16de00e87470c0d 0x163a2e0c0490061 0x163e04185150c72 0x172e2ac87b50b4d))) (q (q (w 0x743a380c30c0d 0x4424281068bb3 0x17640cf818b0b6e 0xb0416c82d1003a) (w 0x11142d7448585b6 0x91c1ed858e8b6f 0xc0c2e5836b0752 0xbe41f4834f0436)) (q (w 0x1eb42ea458f8582 0x163c1248247020a 0x52c0f280c5017a 0x8c4228414b82d2) (w 0x163e1388313095e 0xfa424582350165 0x7942c782f90296 0x3143a382c103ba)))) (q (q (q (w 0x1224251414b817e 0x14ba2ecc231046a 0x8c611885d90912 0x6340cf814b0339) (w 0xb6416782d1090a 0x52e23e84870582 0x952242c275076d 0x128c096425584a6)) (q (w 0xb4406282710746 0x6242cf8609059e 0x1292096c2350582 0x18220e5c2f90396) (w 0xf0409644a58186 0x1d1c034806b094a 0x52c16d82d908fa 0x167c118412d8582))) (q (q (w 0xc14229819903ba 0x91c10e8107066e 0xb6400e87470492 0xb0416d82d10582) (w 0xcec10284528297 0xb4400e8747048e 0x138416641998582 0x8c42a4819c848f)) (q (w 0xb042ec83a3031a 0xc1418582d10463 0x6640a544e18582 0x52e16082db05b2) (w 0xb640a5830d048d 0xb5c23e812d0582 0xeec0fc8582825b 0x104421585150ac2))))) (q (q (q (q (w 0x8c20a5c5b70106 0x18e439e4199846e 0xa7c3c083cf0982 0x28c05384410126) (w 0x16e428a856103fe 0x1582118c0830822 0x93a118c23100e6 0x8dc1d142d7802e)) (q (w 0xa7c220447d843a 0x7fc260852f814e 0x158418d832300e6 0x13062ea84110462) (w 0x133c19484ab04a9 0x16b41b183b50da6 0xb0416784db05f6 0x1b542ab4363818a))) (q (q (w 0x7e00c801e876b 0x4b2255c0170205 0x12aa1b1c74706c6 0x7e00f82dd0036) (w 0xcb21b1c3630981 0x11641ed84b90666 0xbec2d682710826 0x30423f82cf05a2)) (q (w 0x9cc1ed432d82f2 0xbdc27e82a484e7 0x9cc12b44138182 0xb0419642738552) (w 0xaa61b1812d0e8e 0x1172196c035049d 0x67c1148603031a 0x31416782d109b6)))) (q (q (q (w 0x63414787e286c7 0xb440cf83630452 0x7c06287470582 0xb041548363818a) (w 0x1a422642a9825a 0xc4c2c784af05ba 0x1a4032447f84e2 0x12ae03482dc80cb)) (q (w 0x11fc3e584550332 0xb3c16882fb04e2 0x6243c1859f094a 0xaa409687470582) (w 0xeca0ccc2a904da 0x5a426382570182 0x16b4271844d08ba 0x6740c681a10186))) (q (q (w 0xd437580d68187 0xf0a06bc48908d2 0xecc08284c702d2 0xb743aa80170036) (w 0x35c147828b0526 0xf840c584210186 0x7942d6819d0d96 0xb3c17d83110836)) (q (w 0x1bba061c2c10e8e 0x49423784970156 0x2cc26540d7891e 0xaa61f484210766) (w 0x30e0cc80c30259 0x66609682c106c6 0x30e0cc826d0185 0xb74354824901cd))))))) (q (q (q (q (q (q (w 0x1e8a073c45d00c6 0xcd410441998e8e 0x3940e681c90332 0x11e424180e70006) (w 0xbec3a3848904ae 0xb0416782d104e2 0x4424083a081cb 0x1b430384670026)) (q (w 0xa4c16e837300c6 0xf943a380e5051e 0xe92072c2c105a2 0xa2c19640e788f2) (w 0x7c0738489051e 0x9c407280050002 0xb0416782d105f6 0x16061812d0e8e))) (q (q (w 0x1600280c30a8d 0x52a00fc2710f45 0xa4c2a785cb0eaa 0xc0c3a3801f0516) (w 0xbec002859f0186 0xb0416782d1025a 0xa2c16b82dc800b 0x6c16e401f851e)) (q (w 0x11e411b80350266 0x6000801f0912 0x8c420881790d31 0xb3c1818333066a) (w 0x4b4002854f0582 0x1d9c1ed40058186 0x11140bc842b0752 0x7e2a0854b0822)))) (q (q (q (w 0x39616082cf0606 0x1862073c3cf0f39 0x44081414b80d2 0x6460c8845d0026) (w 0xa2c14987550ba9 0x9c407285cf0f46 0xb0416782d105f6 0x6409940e58e8e)) (q (w 0x1c03580db05ba 0xc8400f40db88ea 0xeec068401f8a82 0x7e061801e8267) (w 0xf141f286db087d 0x66606e869b06ee 0x3920e4c28b0495 0x4ba072c12d0186))) (q (q (w 0x20c31c412f8106 0x75604181d4839b 0x1afa0fcc08303f1 0x20c2bf42318106) (w 0x2e041800a8493 0x1dea0a2c0830289 0x20c20a432d8106 0xd8e1cd84f48107)) (q (w 0x103c10581a507d1 0x1f0c0c887370dd6 0x1c7424480010946 0xb3c16883350616) (w 0x1d1c06182c1090e 0xc9c194841b000a 0x95a0d2c01f025a 0xb44185819106c6))))) (q (q (q (q (w 0x69406e823b059e 0x1400f8329064e 0x1d1c09682c10836 0x69636685ce803f) (w 0x11920c7c40d031d 0xfa2036c06d0796 0x77c20e848b0166 0x2ac23786ea8167)) (q (w 0x2cc1548209081a 0x82a0d3c1a70352 0xe40a981a98156 0x11ec23880cd0202) (w 0x84c059849302d2 0x2ce20e83e903ce 0x93c01c80ff0351 0x494237849703ee))) (q (q (w 0x2cc1bc80d9091e 0xa4c16e860700c6 0x43d1828f0516 0x2ce0f381df0e8e) (w 0x35e0b4817701ad 0x11e423780390155 0x3360808105019a 0x83406681530951)) (q (w 0xaa420680d7040e 0x3fc055820c819b 0x1344238824f0072 0xde41ee84210766) (w 0x2aa066c0cd06e6 0x7dc24c846f0ba2 0x4840b88207041a 0x181c03180cd0246)))) (q (q (q (w 0xa2c14982dd0eaa 0x1d1c00087a3051e 0x4b417d80c30166 0xb0416783110f2a) (w 0x5c40bc806c80c7 0x53408382dd02d2 0x1e5400180130022 0xb3c18882d10002)) (q (w 0x1d1c09680c305f6 0x30c2a380630582 0x1b60fa848e80c7 0x1bac3e1820b03ce) (w 0x128c01c818f0156 0x36c1e087a508da 0xa4c34d80c30002 0x1e8c14782dd00d2))) (q (q (w 0xb3c188879505f6 0x18c160812d0e8e 0x5c40bb81a68157 0x44083810302d2) (w 0x1a6c3aa80ab0026 0xa3c145829305ba 0x1e5417d82d10f46 0x18c16082cf0622)) (q (w 0x30c2a38747025a 0x6bc3d785d480c7 0x173c24484d501ba 0xb4400081908157) (w 0xccc185871d0156 0x39419483270bce 0x7c03180050b9e 0x1d1c061812d0582)))))) (q (q (q (q (q (w 0x616082d10442 0x1322002c13d03d5 0x9ec29d401f8016 0x2ae0c4878280c7) (w 0x1362059c28f0391 0xfbc21e40c38016 0x33603981ff0bfa 0x66a06bc201025d)) (q (w 0x2c25f40d987c2 0x7740f1848e81b7 0x36606c842281cb 0x1ae035823705b9) (w 0x1cd207fc781014d 0x8043d341038402 0x17d439f81cc8243 0x1e940be803a8247))) (q (q (w 0x8c2092c0010182 0x7342fa412d8206 0x1e8c1478772827b 0x179c188830d05ee) (w 0x1184092854a829b 0x1e940598011000e 0x53403580690f46 0xc4429c82f70582)) (q (w 0x12035c5e7061a 0x15a410683db03e6 0x1f9c02c400582fa 0x284053809503e2) (w 0x152c00284e70092 0xccc26c804100e2 0xca438e8495066a 0x1ac000851b0a72)))) (q (q (q (w 0x40a002c5410bce 0x39c2a286a900ce 0x4f2092c4450582 0xbdc3d1413d888a) (w 0x14092813c829b 0x179c181806b0a9e 0x3b43c0400589fe 0x33c356811880d7)) (q (w 0x6d40fc83f30c9a 0x86c0758041036e 0x13fc168857109b2 0x146c16081258376) (w 0x1600285370002 0x5320a9c0770c19 0x179c186856f0622 0x2ac22980b2829b))) (q (q (w 0xb7418681e50ade 0x134a0b4c2c1051e 0x155c0dd81ff02a6 0xc34293814d02d2) (w 0x53600285e70002 0x11540a5808f00c9 0x6240cf82d10026 0x19623582c10156)) (q (w 0xf640e3815703ed 0x23e0be8569041a 0x162055c091025d 0x254100812f0302) (w 0x12405080a70122 0x13a402184c500e2 0xcd41998561011e 0x428e85010936))))) (q (q (q (q (w 0x1c7418584a700ca 0x179c17b87470652 0x54c25f414b800a 0x54e29a87b703fe) (w 0x14c4024808f09c9 0x12342b681ff014e 0x29c0358440811f 0x104403981ff0bf2)) (q (w 0x54c047806b8376 0x52c24d83350666 0xc2c25380650002 0xbdc3a383290e3a) (w 0x23e002814d0bce 0x149c035c06b0aad 0x53404785b30002 0x1e8c13882d08297))) (q (q (w 0x194258416985ee 0xbdc0b48255096e 0x52c3a380658582 0x142f3814d011e) (w 0xb4416b8452811f 0x1e8c147828b05ba 0x1d1c19882f70582 0x7942f38311011e)) (q (w 0x12141ea414b800a 0x12cc1498173099a 0x88418982a50826 0x53617b82710ac2) (w 0x8d409e80e70ab5 0xd24151814d0496 0x14040a58565088a 0x23c3a383310606)))) (q (q (q (w 0x1ed40a940e78bce 0x23c00080e70296 0x14d43da851c81cf 0x52c032414d8002) (w 0x1d1c04783310bce 0x1382002c00501ce 0x72c1f440658442 0xb42047c45d06b2)) (q (w 0x19618682c100ca 0x67c0ce80c9011d 0x91c16c408f85a2 0x3ac2fc40e78582) (w 0x146c033853709b2 0x11f4168414b8c2e 0x3a4027803082a7 0xb643a3815281d3))) (q (q (w 0x52c03483050582 0x400282db01ce 0xb6400e80e700ca 0x14160874705b6) (w 0x39e1d182d080cb 0x146c16081250a6d 0x49403480e6824b 0x742f383110612)) (q (w 0x416082db05b2 0x154416c40e78e8e 0x33c1dd836b06aa 0xb04166821b0c9a) (w 0x8c42a780010a36 0x111416d80670206 0x39c27f85410a9e 0x4f2092c00500ca))))))))) (q (q (q (q (q (q (q (q (w 0x111416d80670206 0xc0c27f85410a9e 0x19400280e7024a 0xb440c6847c81cf) (w 0x7941cb82c1033a 0x10c2092c56f0207 0x1ac2d9414b877e 0x149c16082d9024a)) (q (w 0x1407380650002 0x54e0f187c880d7 0x8d417c845d0ee9 0x1824047847d0026) (w 0x62403482cf05a2 0xb6400e812500d6 0x14160856f05b6 0x1812032c0e700ca))) (q (q (w 0x1ddc2e3406b83b6 0x1d1c08141258d82 0x5a6005848c8207 0xb0416c81030299) (w 0x5360738065000a 0x15920b8c00b0989 0x1ac2294125824a 0x8d409283030e8e)) (q (w 0xb44167801d045e 0xb64081814d0582 0xb04032800505b6 0x78c3de406581ce) (w 0x18240ce808f0026 0xb44032818900d2 0xb6400e8103059e 0xb04073874705b6)))) (q (q (q (w 0xf62002c0050002 0x5b4105401d8792 0x88c3e6406583ea 0x115c097406b841e) (w 0x4e4065408f83f2 0x16fa073c19f033a 0xe6c06980ed06ea 0x1fac2da4103873a)) (q (w 0x1e842df8777024b 0x14b41ce839b0732 0x1209cc001000a 0x19dc0da414d8a8e) (w 0x157408181870272 0xb041cf83e90312 0x4296814d073a 0x624000861b000a))) (q (q (w 0xe74160839f07d2 0xe1a000c005029a 0x40e1c880058f32 0x100209cc3930f25) (w 0x33c32e414d8722 0x63618c84ea82ef 0x63e15c82bb09d5 0x1b1a0c8c0a90ca1)) (q (w 0xa0416541a7807e 0x1bca0d4c36906ce 0xd9a0d7c707045a 0x69a0e3c3690f1a) (w 0xf4422041a78302 0x72e0b081cc8393 0x6320f5c3cd0f39 0x194c350418d863e))))) (q (q (q (q (w 0x7de0f283ab0442 0x1102105c21b0e45 0x189a109c0a70f02 0x3b4081422d83ca) (w 0x79411087788207 0x8ee1868666846f 0x10dc2ef424783ca 0x956076876b036e)) (q (w 0x95212bc1e50ccd 0x19b41d942718722 0xaa61c786ba8503 0x40a160c1fb08ad) (w 0x7fc33d407d80fa 0x5360e0814c8207 0x1be216bc1890eb5 0x2a42b442db8152))) (q (q (w 0x6040bf812e85bb 0xc26121838a85f3 0x4f2036c1f300d9 0xab4152413d8642) (w 0xab6179834a854b 0xda2189c04f025d 0x4ba099c3650266 0x7ec06b43338d12)) (q (w 0x7ee190860481af 0xd2611081db09bd 0x7321acc1bf0805 0xf3c19643638aee) (w 0xdd6039808c865b 0x10c41dd81f90665 0xee4191842a8667 0x1cb41e2875486ef)))) (q (q (q (w 0xe5e0f887d686f3 0x37e01a80df0209 0x1ac2031c0630855 0x85409943a18752) (w 0xe960bc878a8747 0x1cc330837f0bf1 0xf3c07843b383fe 0xf06160812e81e3)) (q (w 0x113a1e4c3c7083d 0x3fe0ff807301fe 0x9121e5c0bf0335 0x58c184424585fe) (w 0x15d2027c053009e 0x6f413840538422 0x8461cd83c882c7 0x9ca027c15b009d))) (q (q (w 0xbbc131420f841e 0x9ce0e6833284e3 0x101a107c611041d 0x9fc21542ff8382) (w 0xc261f781b884ff 0xcce0fc86b3011d 0x8aa1e4c6830c01 0x24c0514185830a)) (q (w 0x72610081c88457 0xd541c683cd0e25 0x3740bc810087d3 0xe641ce81248203) (w 0x100e13b8214824b 0x13ca203c3eb085d 0xae41a2440f8152 0x104429085e48827)))))) (q (q (q (q (q (w 0x107602680a6882b 0xcb20acc159025d 0x18ca09ec13d082a 0x1e7a196c1db040a) (w 0x1b7a0b1c39102c6 0xefc097441583e2 0x4120ecc1d9083f 0x12402d41058072)) (q (w 0x10860e0875280b7 0x17e2226c1890c55 0x1a74315445380e6 0x136222ac1890e1e) (w 0x3f436c4457807a 0x8240b9806c81fb 0x1ee418a445d841a 0xdc112857888cb))) (q (q (w 0xf1c11c85ee88cf 0xdb41aa839488d7 0x86c1d480bd06d6 0xe435783db020e) (w 0x1a437b446d82f6 0xe641cd849c80d3 0x92c008819288df 0x12843e54193849e)) (q (w 0xb1c25544718326 0x4401d8461000e 0x8d4086824b049e 0x39422e40078e8e) (w 0x9d423240118912 0xb1e3628364821b 0x117613d827706c9 0x9ca230c41101fd)))) (q (q (q (w 0x1b0c2bc42738242 0xf4a232c2b102f2 0xbac0ae83810536 0x10f421f83ed0612) (w 0x5dc0fc858287a7 0x151c33285cf088a 0x14441cc8355071e 0xac42374177873e)) (q (w 0x10dc200446f8b92 0x1d8223ac5df036e 0x314397447985e2 0xac40bb85aa88f7) (w 0x121c29685c90d92 0x5de2ae85bf0b6a 0x5dc37382210b19 0x1884069837a82ef))) (q (q (w 0xe741cd822f05c2 0xe76186842286f7 0x51418e800b0959 0x160c20885110ebe) (w 0x11142c1829b03fa 0x186a23ec2e90f3a 0xbc43b4447f890e 0x16ac177847c8903)) (q (w 0x11f62ae807b08de 0xbbc3be837b05c9 0xc340d2437b80f6 0x173c1bd85ab0b1a) (w 0x15740bb847f08fa 0x2a433a41778b3a 0xdee15f82ea834b 0x199206ac0d50d2d))))) (q (q (q (q (w 0x1114382447d8752 0x120e18b834688ff 0x150a242c7b50aa5 0x6e2243c64d08be) (w 0x429f402f805e 0x12ea249c53d091f 0x88436e44958002 0x1bb4000876e892f)) (q (w 0xa5400582168933 0xf3411e83828937 0x127620884308707 0x42a0f4c1e90795) (w 0x42a943cb83e2 0xad423644a18aaa 0x124426883b688db 0x536221814c8947))) (q (q (w 0x14f43b487310b29 0x16440df86a30b12 0x6fc20283910a46 0x58c03b84ba8953) (w 0x1cc41bc858880ef 0x1dc29182b10a7a 0xbcc2c3861f0b2a 0xde60df85910952)) (q (w 0x148c39883b30b29 0xde41c683fb0b12 0x6fc2c884a900ee 0x1d8c32340778a7a) (w 0x161c2f48585046a 0x6fc08186ab07ea 0x1de2c880770b16 0x5e41bcc6b50f15)))) (q (q (q (w 0x148c07584ba8767 0x40c0ff83ef0766 0x1dc17985870b22 0x1de03981bf0bf2) (w 0x11a2075c60f0d0d 0x11f41b641038762 0x6840ce80bd07c2 0x42c343b183ca)) (q (w 0x11ec1f1861287f7 0x11ee18c826687c7 0x11f605d80b70715 0x1894262822d0a31) (w 0x24178876909b2 0x14341c681a88953 0x2d4093841b0e62 0x141a0d4c5150176))) (q (q (w 0xe3425a81af0692 0x143c0d485190bee 0x70424682f1024e 0x6a600484a909b2) (w 0x19bc1a4c71505d1 0x2417885f700ea 0xfb41a484388957 0xb541fe86230bd2)) (q (w 0x14321a4c00905e2 0x964398821506d2 0x1d417482170a2a 0xbc405d80b50012) (w 0xdbc25585190692 0x70424684d90352 0x14220d4c0090952 0x240d48349892a))))))) (q (q (q (q (q (q (w 0x6ec31241a98a2e 0x1114177834c8953 0xd363c582a30a16 0x10c08d816707b2) (w 0x125426180b7016a 0x46e004874f001a 0x12340bc834d0ea9 0x2424a84c30236)) (q (w 0x14641c283c50a2a 0x1d3208dc0bb016e 0xc7c23d434d8576 0xb2c1b6850c88f7) (w 0xa8c15d84030caa 0x49c177847b068a 0x8f4117841b016a 0x141c3a7800d070e))) (q (q (w 0x2ec1c283c50a2a 0x1432006c009016e 0x1bfc1ea824b0416 0x3428580b50562) (w 0x141c28a8387045e 0x2dc05d8385078a 0x12006c50f0236 0x3405d80b70012)) (q (w 0x79427f400d8a1e 0x49e00484948237 0x2425d420b8a12 0x102408d84228597) (w 0x46c22584388237 0xb2c1fc8331061a 0xdac286411b8836 0xd1415184030caa)))) (q (q (q (w 0x1d7c133828308f6 0x2d408d850b05de 0xb54311822f0176 0x143c23e823d0596) (w 0xe84246411b8416 0x86c286838f06d6 0x1454158824b0caa 0x46c28c879d0a16)) (q (w 0xb2c11780bb016a 0x24006850f08fa 0x46e17781828177 0x13ec1d5838f0a19) (w 0x142c158875507aa 0x82e1e2811b0a2a 0x12a4262862709b1 0x1c943aa820509f6))) (q (q (w 0xdb600482b10f16 0xd2c1a3827904cd 0xe1622282ef0906 0x140c1b680b30be5) (w 0x12d41d682d50a22 0x13ec1ea850f071e 0x18bc00482b10eaa 0x13ec1c784b50442)) (q (w 0xe1428582b10eaa 0x14641e685150a0e 0x2438a83c50416 0xd24287800d0176) (w 0x1ec3b2400d8012 0x2426180b9016e 0x241cb84c48173 0x188c20882128177))))) (q (q (q (q (w 0x79428c80bb06de 0x1234313800d0172 0x2ee00480b9098a 0x9641b780090f89) (w 0x1454108878a8417 0x7740f1830502ce 0x22431382cf0232 0x140c05b80b50116)) (q (w 0x85c28582eb057e 0x341b7820b05de 0x9a412c84c50596 0x13fc05c80750176) (w 0x240d481270986 0xa7414f87908117 0x99c10b82c8816b 0x2d405340b78012))) (q (q (w 0x2de0f880b7016b 0x13fc05c86270989 0x99a05dc009024e 0xb5c174420b8602) (w 0xf2c190820b0cfe 0x99e00484c505de 0x2ec0f2820b0a31 0x49c261808b09fe)) (q (w 0x89c073420b8012 0x18dc07187b10006 0x11dc072845b0fae 0x1244281871d0916) (w 0x38410582870a22 0x142c00684c50312 0x2e40f2851904ce 0x13fc05d81dd03c6)))) (q (q (q (w 0x49c16584c30116 0x2da05cc0090352 0x130c04580b90c46 0x6a4006836f024e) (w 0xb1416740098012 0x22e14a8216801b 0x2de10e83af0bb5 0xcca05cc4170e05)) (q (w 0x19e417540bb8102 0xb5431180090432 0x49e1e2866e81cf 0x2da0d4c1c10901) (w 0x111c1a340b78622 0x39c00086ec8417 0x2412d825f04ca 0x96e1798358844f))) (q (q (w 0x12ea09fc13f0d59 0x12543764227844e 0x1114241425f81ce 0x7740c5819c84cb) (w 0x99e01e84c28317 0x16214fc0dd0cc5 0x1c42165c0610532 0xf8435042d782f2)) (q (w 0xd261d586d88623 0xa9214dc29b05d1 0x192c2a142a5854e 0x193435384e686db) (w 0xc6406182ad0572 0x1aac2ff854b063e 0xbcc1a3853d07f2 0xaec15c80c2870b)))))) (q (q (q (q (q (w 0x4160bc81048743 0x414273869f0741 0xab41ff854501ba 0x41617983590a6e) (w 0x2e2156c39305fd 0x41428d40b984c2 0x416223854b055a 0x46a156c2430e01)) (q (w 0x111c1c24359852a 0x1e426c4105820a 0x49e09385cc870b 0xc6c06183d10cdd) (w 0x17b43798377039a 0x110c20884ff07f2 0x58411843778a9e 0x13fc1dd87410cde))) (q (q (w 0x5861bb854f0886 0x6a62a781a90925 0x49c2a2837d0305 0x124c33e851b0a6e) (w 0x19bc0b085430886 0x124c0ff82f10a9e 0xc6c06141278352 0x110c093858282c3)) (q (w 0x4142a041278a9e 0x1a443a882168353 0xeb604082ea86ef 0x124a1e5c0010a79) (w 0x115c02c43e185de 0xb3410d864d027e 0x4bc04d82bf07e2 0x72405082eb0a7a)))) (q (q (q (w 0xb7427380750832 0x1044220854b03e2 0xa5414b830309fe 0x150204dc4930532) (w 0x124c14a809b0236 0x26c13c81608137 0x4390853e8137 0x9e406182fd0a7a)) (q (w 0xd6c2368542827f 0xe408386a507b6 0x152c1fc851b02f6 0x5bc0ba8102820f) (w 0xf6c1ee840b081a 0x150a081c3ab0ce6 0x151c29c81030552 0xa5414b82870546))) (q (q (w 0x139c08382b909ce 0xc0c151813f0572 0x40e04d854f0a96 0x41e15e82610649) (w 0x40e04d82790206 0xb8a09fc0750ebd 0x126c14b81618bc2 0x9e41a083190186)) (q (w 0x26c13c81070206 0x40c19f81068207 0x26e249809b04f2 0x40e04d81a90a99) (w 0x41e14b829502c1 0x40c19882790579 0xbc409f416f84c2 0x40c1988324827f))))) (q (q (q (q (w 0x26c2a681270836 0x1c3204dc27902de 0x105421841038dae 0x104419e83030882) (w 0x5d610e865e82df 0xd1a02dc03d00b5 0xb9a0bdc34b0136 0x2ac05041a98482)) (q (w 0x1fc02481a701d2 0x2ae208812280ff 0x14d2074c1d302b1 0x429241238382) (w 0x11d434a41598a46 0xb407a81bf071a 0x164c00085a281eb 0xa66110863a83a7))) (q (q (w 0x11a20cac19503a9 0x824212814f04de 0x4d609a86cf041a 0xc840a7c4450155) (w 0x9be04880a483ab 0xd1a154c3990945 0x2409642e785de 0x4d63668134825b)) (q (w 0x7e217ec0fb08d9 0xbdc21141f98012 0x42c443258816 0xaac394433f8b32) (w 0x23401287c68557 0xd0603a811b05de 0xf521adc0010b15 0xd6c2cd44038552)))) (q (q (q (w 0x9643a4875c86b7 0xd6400f425987da 0xd6c1908301068a 0x2843a48784803f) (w 0x46c03a808b0052 0x7c1ad874d0506 0x7c177835a803f 0x105c13c80da803f)) (q (w 0x1ce41a5843d068e 0x171a1acc2f303e2 0xa5c14a87d70716 0x105c35580db0246) (w 0x1a7c06d43eb87d6 0x9e41f58439052e 0x34c179834b068e 0xd2a13cc3590c6e))) (q (q (w 0x1d40464359820e 0x10560f8874a87d7 0x1a7c18f81ad01b6 0xd2c13c834700ce) (w 0x111c17981270312 0x36e35581bf0aca 0x4ba13cc3ef0bf9 0xb1403543ef808a)) (q (w 0x1ae16982cf0586 0xb4c309827500a5 0x9d624b80538442 0xb163a887450185) (w 0x85e06182170d21 0x14f432a829100a5 0x119c3588755006a 0xb3e2a382b108ca)))))))) (q (q (q (q (q (q (q (w 0xd601b803500a5 0x121a01bc77d0925 0x92c12682a7006a 0x151c1108037045e) (w 0x14f4167854106ae 0xde27f8270806b 0xf143ce424d8926 0x150412685450b9a)) (q (w 0xd429b854f059e 0x55c04f835e806b 0x1a8410383dd0816 0x5e438d828d0a26) (w 0x27e1d586b104d6 0x15041f083850ee1 0xeac27f8299061a 0x151429e80350926))) (q (q (w 0xeac07e871a849b 0x844095853c81fb 0x79c35880fd04d6 0x14e42a3809f03be) (w 0xd601a824d0756 0x85a04fc30d0a79 0xe8415d82b90ea2 0x1bfc1c9854281fb)) (q (w 0x70429e854b080a 0x4ae0828541024e 0x49a0efc3fd0e3d 0x27e0828541013e) (w 0x8427f821905c9 0x8fc381402180ea 0xfb404683fd0cf2 0x13fc03a82e505d2)))) (q (q (q (w 0xd42a1838d0042 0x862a5812b0a36 0xb3201ac09f06d9 0x14f417282bf013e) (w 0x27c10d873a813f 0x4ac17282bf006a 0x123c03a853d0042 0x65c1fb40218a7a)) (q (w 0xbc42494035848a 0x3b42fc40218042 0x27e0d186150ae2 0x41609786450c79) (w 0x1104093c4110895 0xac43aa83c507a6 0x124c03d854b0662 0x27e010809f0a36))) (q (q (w 0xfd422083810dc9 0xf843be82e507da 0x124c03d809f0a82 0xeec24e409f83fe) (w 0xfb407f412b83de 0x112a0cbc09f0e42 0x7fc1e981e788c2 0x27c0108493032e)) (q (w 0x4d419e409f80e6 0x26c02d80e6826b 0x81c06b832d008a 0xea40b7844103e2) (w 0x1e2c27386b1078a 0x13fc20882b70562 0xbec2f9405b82f2 0x2dc3c583370526))))) (q (q (q (q (w 0x429c85470562 0x16c2a7830d02f2 0x14f424985410a96 0xd4c26c405b8a36) (w 0x150402d82db09ce 0x136204dc3cb0a7e 0x84c06b816f834e 0x26c02d84ff0822)) (q (w 0x1d42a082db09ce 0xfba04dc3cb0a7e 0xcdc1518061055e 0xbe404d854f061a) (w 0x10c27f80750582 0x14f416d84e700b6 0x26e2a083cb0a7e 0x65e2b486b70e9d))) (q (q (w 0x1954309822f06f5 0x118c060820e834f 0x19ac111803b02ce 0x8fc014824b049e) (w 0x1fc00a82b1045e 0x26c07d84ff09b2 0x10c2a585410a7a 0xf2c29f805b09ce)) (q (w 0x65c29e8541060a 0xcf4186854f0822 0x152c2a0853d0562 0x112c0b7812c802b) (w 0xf2c29f80750042 0x542a080a909ce 0xefc24e402180b6 0xc8c09781cd0053)))) (q (q (q (w 0x10c33580c30096 0x2a427382c105f2 0xc0403a805b09fe 0x541e5853f0042) (w 0x11406b40218a82 0x8402680b500b2 0x10c03a82c105f2 0x150427f80a909ce)) (q (w 0x541e5853f00b6 0x5ec010c3e1002b 0x124c01b80148077 0x124c07e8014806f) (w 0x146c067836a80b7 0x84c06e827701ae 0xfb41f885dd0186 0x150c11782950ebe))) (q (q (w 0xeac08d80750e42 0x139c0be83db0752 0x5427f802100b6 0xdc2a282a30926) (w 0xde2a5809f0a6e 0x16e18f82c509b1 0x124c00a8021068a 0x8402d4037806e)) (q (w 0xea02dc493002a 0x5401b854f088a 0x234089851a806f 0xcc01c836506d6) (w 0x139c14182770a86 0xe840618655049e 0x16c1a2867f0546 0xba43af83f1045e)))))) (q (q (q (q (q (w 0x19c29e802105ca 0x5600a8493006e 0x35a010c29d074d 0x15c15040378a1a) (w 0x12d201dc3d102ca 0xac01d40578092 0x4bc37084b5005a 0x29413780a70126)) (q (w 0x11c022850d00ae 0x1ea2015c045006e 0x42ca40378562 0xfec2cb403b8b4a) (w 0x79411d8552808f 0x111c2ab8565002a 0x15e1c685f707fe 0x15c02dc2f10941))) (q (q (w 0x89c07a868c80af 0x1f603e816280ff 0x15a049c2970579 0x36c2d9405780fe) (w 0x26e000859680ff 0xfcc28282df00f9 0x6f412a84370362 0xe443cf879b01da)) (q (w 0x1f403987ba80fb 0x16c1c881bd01da 0x9f4049405b8842 0xf3411e816080fb) (w 0x27e19084328127 0x14742ac83e30aa5 0x29602d80570c52 0x1554061c00904e1)))) (q (q (q (w 0xcc1f540f58002 0x193c07a85570af2 0x1584000855505e2 0x2962a980a500ae) (w 0x19a417440f5837e 0x1ec17880fd8c42 0x169207ac0a501ea 0x1dc052412d8e62)) (q (w 0xf8c0008598814b 0x56402b80f5014a 0x15e00a80f500b6 0x16e18d83230edd) (w 0x15a052c0350145 0x165207ac015045a 0x40b0c0f5029a 0x111c17f41638b2e))) (q (q (w 0x520b1c1630722 0x5840b2c30d04ae 0x53401d416182c6 0x6120a6c75902c2) (w 0x160c03f416183ea 0x16bc2d380150e62 0x11a0b1c52707fe 0x1c4052416f85e2)) (q (w 0x1cb421a8263055a 0x169c1aa838d07d2 0x149c0d181e50ae6 0x16bc221807f00ae) (w 0x19bc1e687be80e3 0x18ac0ed87070636 0x110c0b18577028a 0x169c398807f0822))))) (q (q (q (q (w 0x540c485270b5e 0x10dc03840a580ae 0x5405283ff0e5a 0x1c60a6800902de) (w 0x97a052c26d0029 0x58e18e81458016 0x9940f584490156 0x8b400a416f85e6)) (q (w 0x5bc07a807e82f7 0x6b2038c0710012 0x24131406d80da 0x65e26b870682df) (w 0x6c6348875103bd 0x24c370860b032d 0x12042fb84110362 0x16f42dc85290cae))) (q (q (w 0x65e17880f5029a 0xf1409183a50cb1 0x1cb435183ff0bee 0x1c41788197071a) (w 0xee413f407181ea 0x104422183a30266 0x5341aa838d0076 0x1c6038833f01ea)) (q (w 0x14d400a83e30b29 0x4ce03880f5029a 0x7bc0f680f30d1d 0x2c1f88707039a) (w 0x3ce3af82410352 0x2aa0cbc2210a45 0x5e43ea41a98886 0x3cc07341b180e2)))) (q (q (q (w 0x24c3b480850012 0x562042c1330886 0x5340428057014a 0xd8c37a405780e2) (w 0x504165805a810b 0x1bcc0d7842f028e 0xe42768577039a 0xd5c00481b10066)) (q (w 0x10440a6815900e2 0xbc401d80010886 0x164400a805701ea 0x2404240338002) (w 0x88407a803b0886 0xbc4019807103a2 0xc640a2403380ae 0xaec1a24057863e))) (q (q (w 0x2161e6862c80e3 0x512049c327060d 0x2ba052c31b0646 0xc440ce40e783ba) (w 0x156432086dc81e7 0xcc05c40f58ab6 0x164012808a8267 0x176010804500ba)) (q (w 0x148a0a6c0010a45 0xdda0d7c53502ca 0x12411341b184c2 0xf9c06441bd814e) (w 0xcc2c540c98452 0xbbc0d841df8b26 0x7b61fc82fc8363 0x10fa0fac7e90c05))))))) (q (q (q (q (q (q (w 0xd22093c441024e 0x12e419540c7818e 0x99c046420f88b2 0x85e03a82ea8423) (w 0x8661fc82fd0b41 0x1124111c12d0b41 0x79404f85a48453 0xea4226809f83b6)) (q (w 0x2c4111423b8e1e 0x1494114823b0aaa 0x2c62cc80330b36 0x1684079c1e501e5) (w 0x88c38b85a48447 0x166417980b10382 0xd1a058c0150b46 0x7c4311873900ae))) (q (q (w 0x54019859b0fae 0xbcc12d85550a4a 0x4e2111c5a3088e 0x168c05882230382) (w 0x4e618687568163 0x2c42cb81650b09 0x2940e481cc82cb 0x726208842b085a)) (q (w 0x168c01984970b35 0x88c1d481c88447 0x187c22183930b32 0x16942d181c10a12) (w 0x5f43c5422382ca 0x16940e087688453 0x59411181d10b46 0x7fc3a041658b46)))) (q (q (q (w 0x1e2c2cb42238b46 0x14942d081790162 0xe5c330423b82ca 0xcc2cd823b078a) (w 0x88c2aa81650a4a 0x16120b2c5a30886 0x16940588597061a 0x540b285a504ae)) (q (w 0x5540ab86368163 0x13ba0aac16b07b2 0x5ac00e41578432 0xbe016802e803b) (w 0xf1c11c868505b1 0x4ec1eb41658652 0x4ee0f181730336 0x35a0b5c2b10f59))) (q (q (w 0x1044095c2130256 0xac419b830d0a6a 0x149429884fb00ea 0x66e291836f0002) (w 0x5a20a7c4fb029d 0xd0c083870304b2 0xb8a05cc2ed0172 0x11741f887430116)) (q (w 0x111c1778345072a 0xdbc0cd852705ce 0x6c424d8182820f 0xdbc08382ef068a) (w 0x41e0ac819b0a4e 0xbbc0c1c4fb04c5 0xdc29381590337 0x148c083852b0a62))))) (q (q (q (q (w 0x1d7c0388168806f 0x1c6177841300f6 0x1c94158832d0c4d 0x14c4208814f0a4e) (w 0x41e00a80370a6a 0x86601b814f0a69 0x88e24e81ef0665 0x139411183bb0665)) (q (w 0x13ec10c852705b6 0x147403d80370a6a 0xf5201bc159020e 0x1e42e04107854e) (w 0xb740f8812680f3 0x4210cc0330662 0xea403283d50526 0xafc218832d02ea))) (q (q (w 0x794175853507da 0xbec313824103b6 0x147c2968087091a 0x14c40c182b10a46) (w 0xdc00a819b0a4e 0x104413940878a3a 0x1c404341838a6a 0x60e27d818280e3)) (q (w 0x106c22581ff07a5 0x21c03d80710306 0xfb422740718066 0xf1410c85270e42) (w 0x21c03884e50e9e 0x4dc06040718a62 0x1d409540878516 0x1c40d7812b8822)))) (q (q (q (w 0xe54163413789f6 0xd3c1fc828b0a62 0x86c147829306e6 0x1c429580370166) (w 0x1c422380b88167 0x83a038c1370a4e 0x2cc29880b705f6 0x53c29a80710a66)) (q (w 0x14b416a81370a4e 0x56401b85230a3e 0x5a43a2848c806f 0xbbc01b831f0632) (w 0x178a038c14d0a4a 0x95a00dc6370036 0x2ce00a80370606 0x1d404cc0990141))) (q (q (w 0xc0c0c884e5009a 0xdc18d832302d2 0x149429a80710a4e 0xde29180b30002) (w 0xf62038c2b10549 0x15ec148870b040a 0x14e158824b00a6 0x1e7408581cb0865)) (q (w 0x14a059c321088a 0x66158824b0032 0x2cc29385790192 0xea41d58535002a) (w 0x148c0cb84fb0a5a 0x148c22f80370a52 0x14c401b8529032e 0x14e18b8162806f)))))) (q (q (q (q (q (w 0x5431381db03f5 0x2de17081b88167 0x13ba05cc6fd0aa5 0x2c2085c4ed0002) (w 0x1dc2c9413787f2 0x1060208036829b 0x53e2ab844d0b4d 0xf2208ec11d006d)) (q (w 0x62c23441598822 0xc2c125828902c7 0x5cc1ea8151060a 0x58a0a8c2b107b6) (w 0x12720b1c3050616 0x57c02c812f0282 0x29c04a80970122 0x131401e80490142))) (q (q (w 0xf625080750a02 0xf4191831b02e1 0x50600d806a812b 0x1224267836105a1) (w 0x88431782ab0e16 0x4ce223813282bf 0x6120b4c0330e05 0xe6414041718736)) (q (w 0x60e01986e282e7 0x49a0b0c39b02c1 0x240e441278066 0x62e0e08036830b) (w 0xda0c0c181006d 0xe3c01b41978726 0x45e08b80368337 0xda0bfc17f006d)))) (q (q (q (w 0x44401b4115822a 0x10e02180368223 0xda01fc03f006d 0x44c01b41af8376) (w 0x3be07780368227 0xda076c0ed006d 0x42401b40cf819e 0x46608c80368213)) (q (w 0x3da01bc11f006d 0x3ec07c40f781f6 0x34607d80d081f3 0x34207dc0fb0385) (w 0x3461b283690286 0x344178818b0809 0xa2c192813481a3 0x73a08fc339067a))) (q (q (w 0x2043b281ff016a 0xfd43908182826b 0x50e0ff81b90612 0x60c22083810ef9) (w 0xeb41c081268307 0x50c0c183ed0e42 0xf3c093414383fe 0xea424e41bb8402)) (q (w 0xc0c0ed85d70383 0x97426f823709ba 0x164c06282210b62 0x32a062c0b105de) (w 0xf0c03784730006 0x3940ee81e308b6 0x6b4071819d033e 0x85a001c1890356))))) (q (q (q (q (w 0x84c05383ed0042 0x12407c406f80ea 0x38e1e381068197 0xdd4072c041044d) (w 0x67e0f186fa820f 0x20a07ec07b01f9 0x20e1dc8635019e 0x65c0fe87b301f1)) (q (w 0x6fc23c81b50366 0x1ba0d5c03300f6 0x155c00a81ad872e 0x16a42f483f50356) (w 0x10e20d9c5b10066 0x5a603a81690536 0xf141f286db0881 0x37606e869b0c62))) (q (q (w 0x106046804109a5 0x6dc0da8195006d 0x2441898226806f 0x18220cac0a3014e) (w 0xfc38440138026 0xde01b811c836b 0x214055c0530155 0x12c065411d8012)) (q (w 0x17c03e80588097 0xf143c083d902ce 0x1140c0814880b3 0x35c2148427019e) (w 0xadc274806f007a 0x104400485570ac2 0x94202fc3f90896 0x156436e80c90032)))) (q (q (w 0x158402f864f0562 0xb540bb85570aa6 0xeec067836680bf 0x17e02f855a80fb) (w 0x17e02f83f903cd 0x41a046c0e50119 0x17c17a84a1035e 0x84a02fc01507f2)) (q (w 0x10c02c40cb83fe 0x18b40f882dd09d2 0x17c2b082b10b06 0x17c1da805f0daa) (w 0x159405c825680b3 0x20f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,2150190463861488462874862290321448),(2,8560329705974331129990),(3,3800421136335905292304),(4,163),(5,119860593524871),(6,6174711827),(8,18777495598732707710884514905230524448),(9,37936842579973),(10,52),(12,18777556485582552021339566297057402884),(13,34088551882759),(14,508963388110790697),(15,139103657795686),(16,15436669071),(17,1044962122310688903),(19,12752052359),(20,1139531665762648237),(21,125354057506916),(23,896320791733747847),(25,2040039),(26,1126024166019350683),(27,70124486763717618589302824),(29,16913186940),(30,1139531664218791990),(31,79723788034088),(32,8265114223706528022568),(33,9731907624),(35,15034138720),(37,1035919733248090153),(39,1040455773099253903),(41,139103322218702),(42,113260906021007),(43,15101305038),(44,9335088452364751257640),(45,139103053660244),(46,1035937327514755217),(47,9482662404954427670568),(49,9445872513899271258321),(50,62126098341920),(52,14647106643980540108804),(53,477432143741042694),(54,14905446623357744545814),(55,15436800190),(56,37480869849646856606982210),(59,16711606356),(60,7932991755690523558023),(62,9335097462319832473640),(63,138555176222816),(65,5132024103121443125869674379886632),(66,140754468790479),(67,508967237408383021),(69,126457864577158),(70,118759605059624),(71,824254400864469142),(73,563003285842878544),(74,1139523967637397558),(76,14832287886),(77,123159664394325),(79,77379960331966627763953717),(82,16980353230),(85,1153060607928942754),(86,262463237818372264577114095620),(87,262474118076930293647676858374),(88,14362280022),(89,16980385847),(90,118211393077398),(91,64987548226606215304986790),(92,1135007168165814326),(93,968374536742650001),(96,62128782958640),(97,15503990999),(98,74961407243522485170642985),(99,4612194981816908029997),(100,55531041890309),(101,137454390010006),(102,17181376695),(103,125905692565544),(104,9187523509730156404932),(106,2150098843603716459575852614696964),(107,12819202210),(108,563000534983155748),(109,138555177050236),(110,1125956536389525545),(111,56628070391815),(112,56628540227631),(113,62129655570511),(114,1122344),(115,2150187976193165593699170983927814),(116,860284847150874779),(117,9445858922276820926486),(118,127005875298344),(119,127004801294376),(120,1044962122512392367),(121,68727060865077),(122,8486529194685381509174),(123,819750800901324841),(124,1035923583015108649),(125,136351858475049),(126,118761685713079),(127,16779100343),(128,508963386433019940),(129,463924641380319239),(130,8338874177855457427618),(131,1135007168165494837),(132,101716034101288),(133,14362476560),(134,307042076882487434695424983106),(135,56631426015279),(136,128104984256552),(137,128105521127464),(138,128105521225768),(139,128104984027176),(140,6789194543930004275240),(141,15101255878),(142,140754468790497),(143,4612122918173207396384),(144,16779108527),(145,1135044007711178792),(146,15301697621),(147,130857387688126),(148,279256165937225769),(149,9335088455120175423650),(150,76170222351147474696445993),(151,102266259734690),(153,16711950555),(154,118209782366352),(155,16711860310),(156,563009333559468085),(157,508967234589573165),(158,77380587548292787960471714),(159,16711901399),(160,32039928803546089128386613),(161,1135034114120278166),(162,14631420108),(163,15906668685),(165,9335178522163913654445),(166,12281905236),(167,68917036679086797603905577),(168,2292179712301237707064889542459445),(169,55528894382125),(170,4169324478868675223593),(171,8449572635252190003241),(172,140754468577468),(175,307042983576888178312682684448),(176,33551454981412405790564396),(177,2150175606465360032561456377872428),(178,508963389251969103),(180,1153058960272195799),(181,62128916914215),(183,15503917271),(184,4095636594410358423596),(185,33853944789819433645621292),(186,53332018872397),(187,7181353014),(189,1024055),(191,97318524297256),(192,97318390079528),(193,76171551048208216957051047),(194,17181941996),(197,16711622696),(198,1117016417478754424),(199,9150598490336890331256),(200,6510313489),(201,11953940565911384195142),(202,104465148690582),(203,136904835899432),(204,1152978134153748521),(205,128108608659496),(207,62126568153133),(210,53330340814865),(211,968356390035431504),(212,139104932823202),(213,9187509991783710253234),(214,8486470604454818652201),(215,12416639016),(216,126458938482903),(217,69219268287178267196915753),(218,792713258406567976),(221,15503982767),(222,12751913105),(224,139102986403949),(227,127558718603428),(230,139100905914530),(232,136903760986196),(233,16644751480),(234,16980385954),(235,124258908332187),(236,5132068671379934140420398895186082),(239,8053899348),(244,562979093835259945),(245,139103724904655),(246,1031390842704961553),(250,2211045118801780238390740793073710),(251,563012082606972981),(252,12819292332),(253,16980385980),(261,136904298954968),(264,7969957311327920857174),(265,137454390067350),(266,1671365),(267,14430126278),(273,76473265944720620416843921),(275,134),(276,62129789739025),(277,14698397846),(278,8389058613),(280,140749166706850),(281,56631426146372),(289,117661570228358),(291,68725986992181),(292,77380587498732848208527522),(299,8389361717),(301,140754200305847),(310,55529028624425),(312,127008694263970),(313,76473782503119572845387938),(314,32040334703977154140487684),(316,138001058816150),(321,130307229155533),(322,508960089911697440),(332,59380406648917),(333,1076479072627450006),(335,463901001746030614),(340,37480722248663321169739820),(341,53332018831392),(345,9664471121),(347,1139548152262303761),(352,1532054),(356,120410953269398),(357,932341889620869256),(363,563012079989465129),(365,6510329873),(366,62128917037073),(384,16980336855),(387,563003286044237904),(388,1130507972356915350),(415,15302574180),(416,1013428127484280994),(422,123709555318929),(428,1153045214162247887),(429,15436791910),(444,1126004368031359024),(449,1044962122311327951),(462,563017030140862524),(472,1044961020785696821),(473,1126004368031359017),(475,13429788191944442740780),(480,95669055668374),(489,1153039714859016342),(495,563000536661000252),(497,55531041890345),(501,118761685713032),(509,15033172055),(513,2515298598550835377058386100469804),(515,1153060608063275196),(519,1026899886589354017),(522,140751515803711),(526,113812205387921),(527,9335119967121145446562),(541,62126568210473),(551,16779165879),(552,14352044320389790793794),(553,12349530278),(554,633901773896041289189075361833),(560,16980426935),(565,508963389520404559),(567,876641),(568,17614299425299583302709274226899599426),(575,139103657795790),(578,139103321096246),(580,14942340130748496445506),(588,119861130412236),(589,1035947775090065607),(590,139104060407996),(592,14362787894),(594,30240126869509),(595,14610298737421724516418),(605,1097812),(617,15033483360),(663,137452846563478),(687,8389484597),(700,62128917086216),(701,46733808074805),(704,16644096120),(705,17181941950),(736,7305658333200229924999),(753,34088551882774),(757,1237076),(761,32040039506532928642973762),(764,101167352037526),(772,3691421732),(777,6778691666),(784,7969961814929762992278),(785,1237078),(787,4026982453),(790,17181941998),(795,34088551882790),(801,563012082338471968),(807,1026920776303419446),(810,55531042111558),(824,62126433837088),(831,1013430876934627527),(832,7584186385),(837,1044962122512515238),(853,16711950520),(856,62129655382057),(860,9664077865),(862,1130533264211607716),(866,130299712094288),(872,463924644199129120),(882,968378385771675814),(888,3910993502292410744876),(895,563012082607071317),(904,68723637919792),(908,118761685926071),(910,123314344747336099095494722),(912,15101255890),(914,62128917299232),(915,118759605018759),(917,9335178527112722612397),(920,563012082606710825),(921,16980582625),(928,16980582590),(930,118761685901447),(931,67),(932,138003206561927),(935,7584202769),(939,68726725247029),(943,120411020517526),(958,123709488152759),(959,563000534513369133),(963,56630687997974),(964,17181425775),(965,62129789739056),(967,138003139313814),(974,16980492513),(981,1139548160517742780),(986,16980385975),(997,119687567288493311217205314),(1000,62128917299292),(1001,1071983720075411495),(1003,463904850171043881),(1004,463901001410486280),(1007,972895729361543304),(1012,1842030525804879918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2516497,get4 s2516497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2516497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x41c066c1af0199 0x155a02cc05900be 0x5402f8059019a 0x7fc04083d280b3) (w 0xaa40ee862680bf 0xf1c071808706a2 0xcf417b80110da2 0xaac3a382b10e4a)) (q (w 0x1952008c18901c2 0x1e2c31b800306e2 0x38415882050406 0x7c400140878312) (w 0x440af80cd80de 0xb540c4874701c2 0x39c10440e388de 0x7c40cf86370036))) (q (q (w 0x38c2e1806500de 0x8cc13a40e388de 0xc1a882210192 0x2ba001c18901c2) (w 0x77400185c302d6 0x18dc00d81310c4e 0x1d410981f101ae 0x104423782d50012)) (q (w 0x8240f88212815f 0xc54129832e81cf 0x39c3f484b7097a 0xb54392833d05ee) (w 0x164415884110836 0x170425d40e780ea 0x60431b805d01a6 0x13b40f880d70086)))) (q (q (q (w 0x1d407380a90426 0x24057858b01c2 0x164208846f0312 0x2be11680e280bb) (w 0x17542e380870c4d 0x91c057846f05aa 0x38e0f8806e815f 0x2bc073c22d0b29)) (q (w 0xa02ec05900ba 0xb5403781f10036 0x1742c385a90b56 0x21c0ce401b80b2) (w 0x91c2cd85a10022 0x4623781890002 0x1a040c881f50419 0x1c054817d05b6))) (q (q (w 0x16140b280e10562 0x11bc008858b0b22 0x6c02381890e8e 0x84a003c01500b2) (w 0x461fd859700ea 0x80c21e84090739 0xc3408f401b83e2 0x254274405983ca)) (q (w 0x2d4115814480bb 0x25610e8172810f 0x1594057c1af0fbd 0x11fa083c0e505de) (w 0x41c08fc44506b2 0x1ed401d410785de 0x41e00381070942 0x3320b5c00903a9))))) (q (q (q (q (w 0x41ab816b0b9e 0x47a066c18901c2 0x7c4001411f85de 0x16f41a8810300de) (w 0x40668125023e 0x2cc01d40038312 0xe00381070006 0xc066c01f0b8d)) (q (w 0x1d141134003800e 0x40e177834d028a 0x13a40be80e30e21 0xbbc08180af0ac2) (w 0x2be11680e50362 0x6bc07f807304f1 0x40c11684a08207 0x540018007015e))) (q (q (w 0xaec15c81448007 0x41e3138552815f 0x41a059c0b30909 0x2cc2ca41038206) (w 0x1c00a810303ca 0x3c30440038006 0x462003c0130af2 0x35c31b818101a6)) (q (w 0x17a009c00903e2 0x42d040d38896 0x8ac20e81448207 0xa4c362849c8233) (w 0x47e18183050be6 0x6600c81510531 0x156432780c90af2 0x1d1c2ae85610aae)))) (q (q (q (w 0x5460da82268193 0x47c19e416b808a 0x13ca08fc2850676 0xb5408f80a9034e) (w 0x57a08fc2b3024a 0x57e2dc84f70152 0x5ac0af81cd023d 0x1d409082c1025e)) (q (w 0x112c208841b024a 0xad40d3411f87f2 0xb04097816b09e2 0x169c2d780750242) (w 0xfe42258411023e 0x7741498402823f 0xcf4032862702c6 0xaf2032c2850676))) (q (q (w 0x184165814904f6 0x103c0324149808a 0x3040f9816080cb 0x4940d3806482c3) (w 0x58e1f8821680cb 0x56208fc19b023d 0xb24313814503b6 0x1d4042862d06fa)) (q (w 0x56615881a6810b 0x91c2ea82470b7a 0x5ae0cd8075010a 0x16bc0fb80850b65) (w 0x66c08f816b0b4e 0x88400c8250810b 0x192003c0070562 0x49c0f88013033e)))))) (q (q (q (q (q (w 0x1d4158878b078a 0xfe4225841b02ce 0x57c0c083c08027 0x112c0dd841b0026) (w 0x4941fc816b00ea 0x21408b8111022a 0xb0c03840138336 0x1d40d3861305a6)) (q (w 0x169c2d7822103ee 0x66c06481250026 0xadc02e40138e8e 0xe0c12385650822) (w 0x15842ab80c906aa 0x5d40b682a88033 0xafc09d878b07aa 0x49c0e281d7078a))) (q (q (w 0x1f406b812f0146 0x6ec1aa83570312 0x71a038c2b1048e 0x1c42258231019e) (w 0x6ec1aa800907f2 0x20c0a240858006 0x6403a80848107 0x21600180090026)) (q (w 0x104418081210105 0xe0c12385d5014a 0x24009808506aa 0xac0a840838006) (w 0x4bc09881a700ca 0x91c0dd80750582 0x4c403281810562 0x2415882c1025e)))) (q (q (q (w 0x91c00181bb00ea 0x29401481448057 0xb0409781cd0602 0xb2c032c1bb00ea) (w 0x10c0978181008a 0x91c2ea815f0582 0x49403a81bb0056 0x4c00c87470106)) (q (w 0x16ca015c0030012 0x4bc03e8083845a 0xd5403a82c10376 0xe0c11e8162810b) (w 0x169c0fb85b300ca 0x6401585af010a 0x4e00180090026 0xec0cd862300e1))) (q (q (w 0x128400482470002 0x6600980030206 0x42d080070b31 0x12843a38019024a) (w 0x17e2003c013008e 0xc076807b035e 0x4141fa80b68027 0x3c41aa807d03f2)) (q (w 0x66076819b0d16 0xae07681af08a5 0x472003c003000e 0x30c0014065888a) (w 0x8b401d4071800e 0x1c250800903aa 0x6bc310408580e2 0xda05bc2ef00f6))))) (q (q (q (q (w 0x14011802d035e 0x3b41aa819b0d16 0x14c09e40238006 0x7dc01d844503d6) (w 0x1c42d080230b32 0x240038001010a 0x10dc0ec40078006 0xe241f984070862)) (q (w 0x8e0e68411070e 0x182003c0070029 0x2aa029c0450302 0xfc03c4071888a) (w 0x85201fc24101de 0xea4154836504d2 0x4ec3c583d502da 0x4bc09381c5078a))) (q (q (w 0x62415881bb01ae 0x66c00c807d0aa6 0xc004835706aa 0x1c2ca85910b0e) (w 0xb6c0b082288033 0x12ea03cc17d05ba 0x13b4001803f000e 0x154c0c4815300f2)) (q (w 0x161c001836f0026 0x1c00c85890b22 0x17c11685528027 0x4c1fc841b0896) (w 0xac0014013800e 0xae2f580a28033 0x66c1aa807d01ae 0x10441aa80350012)))) (q (q (q (w 0x1c00980030032 0x1f639384ba806b 0x35c09780910055 0x8a015c1bb0012) (w 0x44c084805b0486 0x5240da82cb057a 0xac0c0804500a6 0x10c00481bb039a)) (q (w 0x54c03c84ed00fa 0xfe417a80350b12 0xdbc00c85530312 0x4c2c385910006) (w 0x640834023800e 0x4c011803b03ca 0x663da8013800e 0x14012802d006d))) (q (q (w 0x3b41aa819b0d16 0x140798588800b 0x6bc05b80190b2a 0x3b400385910026) (w 0x19400140058006 0x39c2a940038026 0x540038003000a 0x1fa438e806a8007)) (q (w 0xac406f801d078e 0x156a002c1790f16 0x7c421d8005089e 0x40bb84110882) (w 0x5e43c583c50e8e 0x1e07f8560800b 0x42002c411000a 0x1044002855703fe))))))) (q (q (q (q (q (q (w 0x91c2b240058006 0x461fc844b00be 0xb5c2cd810f0de1 0xf7420681030002) (w 0x36421180bf073e 0x4401d830d03ca 0x26a008c0050006 0x112c008855700be)) (q (w 0xeca002c3f9000a 0x4620887d703e2 0x4e154825302e1 0x10ec0cf826d03ba) (w 0x5541e2844103e2 0x44158878b07b6 0x140bc84110836 0x19c10940118006))) (q (q (w 0x663eb829f03e2 0x1400180110b86 0x642d440118822 0xc00284110022) (w 0x8bc3c7843c8023 0xa7c0cc81f100ce 0x6c33840198fae 0x642e381e505ae)) (q (w 0xfe4008844b000a 0x91c01d40198006 0xf7a00cc0110032 0x7a409c81f3012a) (w 0x3843eb830d03ca 0x642e185d504da 0x4400180050312 0x1600280110106)))) (q (q (q (w 0x29c184804b00a9 0x4604080cb016a 0xba41f6822f01b9 0x7fc008401985ca) (w 0xc0ea80118aca 0x3e200ec009000a 0xbc22081b902ba 0x7407182d68047)) (q (w 0x7600181ad0006 0x1e39083ed000d 0x9614f80670031 0xc00e82ef000e) (w 0xb5c0664007800a 0xfb41fa802303e2 0x763be872100f6 0x156c00f822d0b8d))) (q (q (w 0xc00385c3003a 0xea404f4007800a 0xf140f883d70876 0x11140bc879d0b06) (w 0x9c0ad80f8803b 0x3fc0398309014e 0xec16b800303e2 0x1400085a10f6a)) (q (w 0x1c2508003000e 0x76c0fd803a803f 0x3c05f80ad045a 0x3843ec8101002e) (w 0x5e400f8189053e 0xd6c2d0856b0b3a 0xc0028001000e 0xf40268098800b))))) (q (q (q (q (w 0x7c416e84e900ba 0x1d43c583c5024e 0x155c001800502f2 0x16400d82d6800f) (w 0x155c3a383f90896 0x1e00180070aca 0x49c1e281c107ad 0x29c02484d2801f)) (q (w 0xf143c5874f09e2 0x5e421d81f1024e 0x2d4052800e802f 0x1400b81db03fe) (w 0xc0bc800700f6 0x3c1e680a4803f 0x9e0ff800f824e 0x1400f807b0285))) (q (q (w 0x4c3584007800e 0x1e2c0f181dd02aa 0xdbc0ac80170562 0xc0bc8007000a) (w 0xfc43e986368027 0x8f405a821703e2 0x1d4009401f879a 0x2940a581448027)) (q (w 0xb040ed812f003e 0x2400b81bb0602 0xc2d98411000a 0x8b403a80070026) (w 0x10341ce4007800e 0x107c218401383c2 0x164225801a802f 0x18dc20d874707f2)))) (q (q (q (w 0x7e1f185b88037 0x113c1e680a504e6 0x104400280030012 0x502015c0070baa) (w 0x294043828703e2 0x7a016c3030646 0x734097802d0e56 0x158403a81210582)) (q (w 0x1400180090056 0x1c2ea84110b92 0x1dfc06a801a803f 0x15840c484a50026) (w 0xc1fc800d01a6 0xc3420d85c90afa 0x1e00385af003e 0x12006c1830dc9))) (q (q (w 0x52a003c0070186 0x2940dd808f039a 0x51420881ff0a5e 0x1cc0ff822b0a5e) (w 0x4e20880050012 0x19c09381f10bc5 0xbd43c58211078a 0xc0bc859707f2)) (q (w 0x10442cb82b70216 0xfe400984a101f6 0xc0008007000a 0x7c420483788027) (w 0x5e40f282d70846 0x165c009803b061a 0x4e0018001000e 0x6e00180010039)))))) (q (q (q (q (q (w 0xec435e837f089d 0x61c05e821b0372 0x7940ce81a10af6 0x8ac24c83bd03fe) (w 0x16641aa804f011e 0xec0ff80a7025a 0x2403980050036 0x1c00180010026)) (q (w 0x1420e8156800b 0x4c00d812d0b32 0x1c00081ff00e6 0x189c25040058006) (w 0x6c01d81e5000a 0x1c08180070026 0xfb40114005802a 0x62003c2e505d2))) (q (q (w 0x7bc007401380ea 0x13b40f880bb0426 0x161c00481a50876 0x142c8841102f2) (w 0xbdc086400f8006 0xac4392833d0182 0x1423085948033 0x1ec00781db004e)) (q (w 0x142c8859502f2 0x3e00285530006 0xfe4007841b01a5 0x1c2007c0050aa6) (w 0x1a00dc79d0536 0x165416b81f1001a 0x1c841f683f50036 0x24177801500f6)))) (q (q (q (w 0xc2a9800f0b22 0x9b41db4007800a 0x1fa40b884d104a6 0x1f5c094819f03ba) (w 0x1ac41e2844103e2 0x1634158878b02aa 0x16440bc85950822 0x14f400280070006)) (q (w 0x1a006c0050b0e 0x162a006c00d02f6 0x24177802504e2 0x1c0018005001a) (w 0xde42c34007802a 0x5e42ca841103fe 0x154c00180050b22 0x1e243c5400d800a))) (q (q (w 0x16441fc844b02f2 0x154c0ff80030b0e 0x36006841b000a 0x64054807d09d9) (w 0xfe417a82b10d62 0x5e42c385670b1a 0xc2c883f901f6 0x1400681a3000e)) (q (w 0x2cc00a800d045a 0x1e0028595000a 0x1cc0f681bd09d9 0xb5c0f887310b12) (w 0xc00380050b22 0x1c11680050aa6 0x1cc08c4003802a 0x241dd80ba800b))))) (q (q (q (q (w 0x360e68016800f 0x232007c0090351 0x5e03a82f10316 0x59c00cc1b50b01) (w 0x1bc0c080e88037 0x274113803f036a 0x65200ec00903b6 0x7e004804501ae)) (q (w 0x7c00d801d040d 0xc0c16e84f900ea 0x34043401b802e 0x1d403781210582) (w 0xc0c208801b03e2 0x3941f5400d8012 0x174a00ec18b0037 0x3a006c00d002e))) (q (q (w 0xc342c940238606 0x1002012c00d0bae 0xbc400d4027832e 0x74400e401b8246) (w 0x6c186802505aa 0x2e2006c00d004a 0x77c0a6801b8026 0x106c186859303a2)) (q (w 0x4ba00ec00d05aa 0x6ec16081cd0e56 0x1d4012c0090822 0xcc418183e30b76) (w 0x164c00e85d7001a 0x24095402b8b8a 0x175c18183e30b76 0x341b78593003a)))) (q (q (q (w 0x6fc07e402b8056 0x8c2e3402d85e2 0xbe0158033003a 0x165201ac0770aa5) (w 0xac00e8303001e 0x6ac1fa8718806f 0x16f4178801b05e2 0xdc181800f07c6)) (q (w 0xbc015801d001a 0xbc41058586801b 0x53a007c00d0606 0xbc40f2802d0366) (w 0x62c03a80408037 0x8c03f82f10036 0x193c07a401b801a 0x9dc1fe80d10c4e))) (q (q (w 0xfc433f849b0682 0x46c09f8347068a 0xbb40f280330e42 0x3c1818009005a) (w 0x6c006802300fe 0x1c641fa8134801f 0x1eac11685d68037 0x843a480a1012e)) (q (w 0x6c13885630116 0x1d7c0c781450506 0x46c03a83450cfe 0xc0c00dc00905de) (w 0x36006800f0b62 0x3e2ea830d0b21 0x73200ec009025d 0x2412440218012)))))))) (q (q (q (q (q (w 0xae00480d68047 0x62004c0090445 0xb7427c801f0302 0x1bc03a81f10056) (w 0x158a00cc5b10ba6 0x1bc0f881ff0fae 0x160200cc0190b8a 0xbbc00d818d0e8a)) (q (w 0x2a00cc0190037 0x8400e80a50052 0xb240dd82c100a2 0x3bc018800b8482) (w 0x6404485810482 0x175c0068256803b 0x1d400c816f003a 0x3dc0058098803b))) (q (q (w 0x2941e6823d0716 0xd540d180250376 0x6416a80c50b76 0x7fc002400b80ea) (w 0x158c00380090646 0x16ec0c884f90016 0x342d882d5018a 0x95c2eb400580ea)) (q (w 0x62002c00d000a 0x6c00e800502de 0x1e1dd802a800b 0x5a2004c0170009) (w 0x2e17884110886 0x2c00982570b8d 0x42009c03305e2 0xcc009800b04ae)))) (q (q (q (w 0x160048005001a 0x62c355400983a6 0x3620a82d68017 0x460bf80210045) (w 0x8d4208844301d5 0x42ca803306b6 0x4e0048005026e 0x18c021801100c1)) (q (w 0x1f4416d830309da 0x87c11280690f96 0xea40a3835106ba 0x110c0138185067e) (w 0xd6c0c580130822 0xd42b3858d0066 0x1409b80010b2a 0x1c3a040118012))) (q (q (w 0x110c0c28455067e 0x161c01a80110822 0x4019859506b6 0x16440028009026e) (w 0x1400481370002 0x1c39980da800f 0x8d423840078012 0x4e1d787568023)) (q (w 0x4615886430021 0x4419a801308e1 0x463a382350562 0x2401982470b15) (w 0x4e0028047000e 0x64c24f816508a1 0x443e88307061e 0x415882350e8e))))) (q (q (q (w 0x2c402380070abe 0x1b2000c013000a 0x12240c48069018e 0x89410f8553094e) (w 0x11ac1ae809300ee 0xeac00482b10dfe 0x4003855f06a2 0x2c402387470026)) (q (w 0x3c12b4001800a 0x4003841b0b5e 0x400580088003 0xd2c00680568017) (w 0x3622382f30416 0x22007c0af0695 0x1c0058001001a 0xcc3c385c2800f))) (q (w 0xbcc0c5808d00ce 0x96c3ec85608017 0x3c27b86b90072 0xbcc00584470266) (w 0x1c2e185a10b22 0x2401980050002 0x150006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h58 h59 h64 h74 h76 h78 h79 h100 h111 h120 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u78 (R u76 (R u74 Z486 74) 76) 78)
  have u66 := (R u78 (R u76 (R u74 Z496 74) 76) 78)
  have u90 := (R u78 (R u76 (R u74 Z497 74) 76) 78)
  have u106 := (R u78 (R u76 (R u74 Z498 74) 76) 78)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2516497 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 (R u79 Z1599 79) 127),(R (R Z3100 u122 122) u123 123),(R u1 Z3 1)⟩,⟨(R u79 Z557 79),(R u101 Z1937 101),Z3503,(R u79 Z557 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2325 u111 111),Z3986,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1220,Z2639,Z4098,Z1220⟩⟩,⟨⟨(R u65 Z116 65),(R u36 Z1726 36),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z116 65)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z2009 u111 111),Z3635,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u21 Z1044 21),(R u78 Z2371 78),Z4021,(R u21 Z1044 21)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u101 (R u85 Z2736 85) 101),(R Z4129 u120 120),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z175 76),Z1811,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u76 Z175 76)⟩,⟨Z896,(R u57 Z2067 57),Z3769,Z896⟩,⟨(R u85 Z1106 85),Z2475,(R Z4041 u90 90),(R u85 Z1106 85)⟩,⟨(R u76 Z1440 76),(R Z2802 u120 120),Z4149,(R u76 Z1440 76)⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1895 101),Z3352,(R Z405 u80 80)⟩,⟨Z954,Z2211,Z3872,Z954⟩,⟨(R u85 Z1170 85),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4061 u120 120),(R u85 Z1170 85)⟩,⟨Z1507,(R u57 Z2925 57),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3105,(R u65 Z26 65)⟩,⟨(R u76 (R u74 Z606 74) 76),(R u37 Z1959 37),Z3519,(R u76 (R u74 Z606 74) 76)⟩,⟨Z1017,Z2335,Z3998,Z1017⟩,⟨(R u57 Z1239 57),(R Z2645 u123 123),(R Z4116 u106 106),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z127 65),Z1732,Z3200,(R u65 Z127 65)⟩,⟨(R u32 Z797 32),Z2019,Z3666,(R u32 Z797 32)⟩,⟨(R u85 Z1064 85),Z2387,Z4026,(R u85 Z1064 85)⟩,⟨Z1358,Z2753,Z4134,Z1358⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1822 36),Z3302,(R u79 Z331 79)⟩,⟨Z903,(R u121 Z2102 121),Z3811,Z903⟩,⟨Z1128,(R (R Z2485 u80 80) u111 111),(R Z4045 u90 90),Z1128⟩,⟨(R u21 Z1452 21),Z2813,(R Z4154 u120 120),(R u21 Z1452 21)⟩⟩,⟨⟨Z528,Z1905,Z3428,Z528⟩,⟨Z968,(R (R Z2221 u111 111) u123 123),Z3902,Z968⟩,⟨(R u32 Z1187 32),(R Z2591 u122 122),(R Z4082 u106 106),(R u32 Z1187 32)⟩,⟨Z1518,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 (R u1 Z1677 1) 37),(R u127 (R u121 Z3132 121) 127),(R u1 Z39 1)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1970 37),Z3525,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1028,Z2346,Z4007,Z1028⟩,⟨(R u57 Z1251 57),Z2682,(R (R Z4120 u106 106) u120 120),(R u57 Z1251 57)⟩⟩,⟨⟨Z139,(R u36 Z1770 36),(R Z3209 u122 122),Z139⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2028 36),Z3745,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1076,Z2435,(R Z4030 u120 120),Z1076⟩,⟨(R Z1389 u123 123),Z2770,Z4138,(R Z1389 u123 123)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3319,(R u79 Z344 79)⟩,⟨(R (R Z930 u66 66) u90 90),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3817,(R (R Z930 u66 66) u90 90)⟩,⟨(R u21 Z1133 21),(R u57 Z2490 57),Z4052,(R u21 Z1133 21)⟩,⟨(R u85 Z1475 85),(R u127 Z2852 127),Z4159,(R u85 Z1475 85)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1910 37),Z3475,(R u79 (R u76 Z543 76) 79)⟩,⟨Z980,(R u76 Z2259 76),Z3909,Z980⟩,⟨(R u32 Z1193 32),Z2613,Z4086,(R u32 Z1193 32)⟩,⟨Z1553,(R u121 Z2942 121),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u101 (R u65 Z1703 65) 101),(R u127 (R u121 Z3144 121) 127),(R u1 Z92 1)⟩,⟨(R u78 (R u74 Z704 74) 78),(R u101 Z1988 101),Z3611,(R u78 (R u74 Z704 74) 78)⟩,⟨Z1036,(R u78 Z2359 78),Z4014,Z1036⟩,⟨Z1293,(R u37 (R u21 Z2710 21) 37),Z4125,Z1293⟩⟩,⟨⟨(R u36 Z160 36),Z1782,(R u127 (R (R Z3258 u111 111) u123 123) 127),(R u36 Z160 36)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2046,Z3752,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1081 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4036 u90 90),(R u21 Z1081 21)⟩,⟨(R Z1393 u123 123),Z2796,(R Z4144 u120 120),(R Z1393 u123 123)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1889 101),Z3325,(R Z400 u80 80)⟩,⟨Z943,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3854,Z943⟩,⟨(R u85 Z1157 85),Z2551,Z4057,(R u85 Z1157 85)⟩,⟨Z1496,(R (R (R Z2884 u52 52) u64 64) u184 184),Z1496,Z1496⟩⟩,⟨⟨(R u76 Z547 76),(R u101 Z1933 101),Z3495,(R u76 Z547 76)⟩,⟨Z985,(R u37 Z2284 37),Z3915,Z985⟩,⟨(R u32 Z1200 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4093,(R u32 Z1200 32)⟩,⟨(R u127 Z1592 127),Z3052,(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1609 32),(R (R Z3101 u122 122) u123 123),(R u1 Z5 1)⟩,⟨Z558,(R u101 Z1939 101),Z3505,Z558⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2329,Z3991,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2641 u123 123),Z4100,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z117 65),(R u36 Z1727 36),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z117 65)⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z2011,Z3661,(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨(R u21 Z1046 21),(R u78 Z2375 78),(R Z4023 u106 106),(R u21 Z1046 21)⟩,⟨Z1341,(R u101 (R u85 Z2742 85) 101),Z4130,Z1341⟩⟩,⟨⟨(R u76 Z184 76),(R Z1813 u100 100),(R u127 Z3291 127),(R u76 Z184 76)⟩,⟨Z897,(R u57 Z2070 57),Z3773,Z897⟩,⟨(R u85 Z1109 85),(R Z2482 u111 111),(R Z4042 u90 90),(R u85 Z1109 85)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z2803 u120 120),(R Z4150 u120 120),(R (R Z1442 u90 90) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 Z1896 101),Z3359,(R u1 Z420 1)⟩,⟨Z956,(R (R Z2217 u111 111) u123 123),Z3899,Z956⟩,⟨(R u85 Z1171 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4062,(R u85 Z1171 85)⟩,⟨(R u32 Z1511 32),(R u57 Z2926 57),(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u57 Z3111 57),(R u65 Z27 65)⟩,⟨(R u76 (R u74 Z607 74) 76),(R u37 Z1960 37),Z3521,(R u76 (R u74 Z607 74) 76)⟩,⟨Z1022,Z2340,Z4000,Z1022⟩,⟨(R u57 Z1242 57),(R Z2646 u123 123),(R Z4117 u106 106),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z128 65),Z1737,(R Z3205 u122 122),(R u65 Z128 65)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u36 Z2022 36),Z3668,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨(R u85 Z1068 85),(R Z2403 u63 63),Z4027,(R u85 Z1068 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2764,Z4135,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R Z3316 u96 96) u120 120),(R u79 Z334 79)⟩,⟨Z906,(R (R Z2112 u73 73) u106 106),Z3813,Z906⟩,⟨Z1129,(R (R Z2486 u80 80) u111 111),(R (R Z4046 u90 90) u120 120),Z1129⟩,⟨(R u21 Z1456 21),(R Z2832 u63 63),(R Z4155 u120 120),(R u21 Z1456 21)⟩⟩,⟨⟨Z532,(R u37 Z1906 37),Z3449,Z532⟩,⟨Z970,(R (R Z2222 u111 111) u123 123),Z3905,Z970⟩,⟨Z1189,(R Z2592 u122 122),Z4083,Z1189⟩,⟨(R Z1525 u14 14),(R u121 Z2939 121),(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1678 1) 37),(R u121 Z3137 121),(R u1 Z45 1)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1972 37),Z3560,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1030,(R Z2353 u14 14),Z4008,Z1030⟩,⟨Z1256,Z2688,(R Z4121 u106 106),Z1256⟩⟩,⟨⟨Z141,(R u36 Z1771 36),(R Z3210 u122 122),Z141⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z2029 36),Z3746,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1077 21),Z2437,Z4031,(R u21 Z1077 21)⟩,⟨(R Z1390 u123 123),Z2776,Z4139,(R Z1390 u123 123)⟩⟩,⟨⟨(R u79 Z346 79),(R u37 Z1873 37),Z3320,(R u79 Z346 79)⟩,⟨Z936,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3823,Z936⟩,⟨(R u21 Z1140 21),Z2511,(R Z4054 u106 106),(R u21 Z1140 21)⟩,⟨(R u85 Z1487 85),(R Z2855 u120 120),(R Z4162 u120 120),(R u85 Z1487 85)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R u37 Z1911 37),Z3488,(R u79 (R u76 Z544 76) 79)⟩,⟨Z981,(R u76 Z2268 76),Z3910,Z981⟩,⟨(R u32 Z1197 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4088,(R u32 Z1197 32)⟩,⟨(R u32 Z1554 32),(R u121 Z2943 121),(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1712,Z3158,(R u1 Z102 1)⟩,⟨(R u78 Z706 78),(R u101 Z1996 101),Z3612,(R u78 Z706 78)⟩,⟨Z1038,(R u78 Z2365 78),(R Z4017 u90 90),Z1038⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 (R u21 Z2716 21) 37),Z4126,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z162 u12 12),Z1785,(R u127 (R Z3259 u123 123) 127),(R Z162 u12 12)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2052,Z3756,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1083 21),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4037 u90 90),(R u21 Z1083 21)⟩,⟨(R u76 Z1428 76),Z2797,Z4145,(R u76 Z1428 76)⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1890 101),Z3326,(R Z401 u80 80)⟩,⟨Z944,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3866,Z944⟩,⟨(R u85 Z1167 85),Z2560,Z4058,(R u85 Z1167 85)⟩,⟨Z1500,(R (R (R Z2885 u52 52) u64 64) u184 184),Z1500,Z1500⟩⟩,⟨⟨(R u76 Z548 76),(R u101 Z1934 101),Z3496,(R u76 Z548 76)⟩,⟨Z989,(R u37 Z2287 37),Z3982,Z989⟩,⟨Z1201,(R (R Z2620 u59 59) u179 179),Z4094,Z1201⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3095,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1620 32),(R (R Z3102 u122 122) u123 123),(R u1 Z9 1)⟩,⟨(R u76 (R u74 Z594 74) 76),(R u101 Z1941 101),Z3506,(R u76 (R u74 Z594 74) 76)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2330,Z3992,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z2642 u123 123),(R Z4114 u106 106),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z1728 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z118 65)⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u36 Z2016 36),Z3663,(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2376 u106 106),Z4024,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1352,(R u101 (R u85 Z2745 85) 101),Z4131,Z1352⟩⟩,⟨⟨(R u78 Z287 78),(R Z1814 u100 100),(R u127 Z3293 127),(R u78 Z287 78)⟩,⟨Z898,(R u57 Z2074 57),Z3774,Z898⟩,⟨(R u85 Z1111 85),(R (R Z2483 u80 80) u111 111),(R Z4043 u90 90),(R u85 Z1111 85)⟩,⟨Z1447,Z2806,Z4151,Z1447⟩⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R u101 Z1898 101),Z3424,(R (R Z429 u10 10) u137 137)⟩,⟨Z959,(R (R Z2219 u111 111) u123 123),Z3900,Z959⟩,⟨Z1180,(R Z2588 u122 122),Z4063,Z1180⟩,⟨(R u32 Z1513 32),(R u57 Z2927 57),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u57 Z3112 57),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R (R u76 Z616 76) u80 80),(R u37 Z1961 37),Z3522,(R (R u76 Z616 76) u80 80)⟩,⟨Z1024,Z2341,Z4002,Z1024⟩,⟨(R u57 Z1245 57),Z2675,(R Z4118 u106 106),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1760 u66 66) u100 100) u106 106),(R Z3206 u122 122),(R u65 Z129 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2023 36),Z3670,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1073 85),(R (R Z2406 u15 15) u63 63),Z4028,(R u85 Z1073 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2765,Z4136,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3317,(R u79 Z335 79)⟩,⟨Z908,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3814,Z908⟩,⟨(R u21 Z1130 21),(R Z2487 u80 80),(R Z4047 u90 90),(R u21 Z1130 21)⟩,⟨(R u21 Z1458 21),(R u127 Z2849 127),Z4157,(R u21 Z1458 21)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u37 Z1907 37),Z3470,(R (R Z533 u12 12) u15 15)⟩,⟨Z971,Z2255,(R Z3907 u106 106),Z971⟩,⟨(R u32 Z1191 32),(R Z2593 u122 122),Z4084,(R u32 Z1191 32)⟩,⟨(R u78 Z1536 78),(R u121 Z2940 121),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨Z88,(R u101 (R u65 Z1692 65) 101),(R u121 Z3138 121),Z88⟩,⟨(R u78 (R u74 Z702 74) 78),(R u101 Z1985 101),Z3604,(R u78 (R u74 Z702 74) 78)⟩,⟨Z1033,(R Z2354 u14 14),(R Z4010 u120 120),Z1033⟩,⟨(R u121 Z1274 121),(R (R Z2698 u100 100) u120 120),(R Z4122 u106 106),(R u121 Z1274 121)⟩⟩,⟨⟨(R u36 Z151 36),(R u36 Z1773 36),(R u127 Z3239 127),(R u36 Z151 36)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2030 36),Z3747,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1078 21),Z2439,Z4032,(R u21 Z1078 21)⟩,⟨(R Z1391 u123 123),Z2777,Z4142,(R Z1391 u123 123)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1879 37),Z3321,(R Z349 u69 69)⟩,⟨Z941,Z2170,Z3824,Z941⟩,⟨(R u21 Z1142 21),(R u121 Z2516 121),Z4055,(R u21 Z1142 21)⟩,⟨(R u85 Z1490 85),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4163 u120 120),(R u85 Z1490 85)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u37 Z1913 37),Z3489,(R u79 (R u76 Z545 76) 79)⟩,⟨Z982,(R (R Z2270 u100 100) u106 106),Z3913,Z982⟩,⟨Z1198,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4090,Z1198⟩,⟨(R u32 Z1558 32),(R u121 Z2944 121),(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u36 Z1723 36),Z3168,(R u1 Z103 1)⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1997 101),Z3613,(R (R u78 Z721 78) u80 80)⟩,⟨Z1039,Z2369,Z4018,Z1039⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u37 (R u21 Z2719 21) 37),Z4127,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z172 76),Z1808,(R u127 (R (R Z3260 u111 111) u123 123) 127),(R u76 Z172 76)⟩,⟨Z883,(R (R Z2058 u100 100) u120 120),Z3757,Z883⟩,⟨(R u21 Z1085 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4039 u90 90) u106 106),(R u21 Z1085 21)⟩,⟨Z1429,Z2798,Z4146,Z1429⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1892 101),Z3327,(R Z403 u80 80)⟩,⟨Z945,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3868,Z945⟩,⟨(R u85 Z1168 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4059,(R u85 Z1168 85)⟩,⟨(R u32 Z1501 32),(R u57 Z2923 57),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u79 Z555 79),(R u101 Z1935 101),Z3500,(R u79 Z555 79)⟩,⟨Z990,(R u101 Z2307 101),(R Z3983 u90 90),Z990⟩,⟨(R u32 Z1202 32),Z2626,(R Z4095 u120 120),(R u32 Z1202 32)⟩,⟨(R u127 Z1597 127),Z3096,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z3104 u122 122),(R (R u1 Z18 1) u5 5)⟩,⟨(R u76 (R u74 Z595 74) 76),Z1958,Z3517,(R u76 (R u74 Z595 74) 76)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2332,(R Z3996 u106 106),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1235,(R Z2644 u123 123),(R Z4115 u106 106),Z1235⟩⟩,⟨⟨(R u65 Z126 65),Z1729,Z3198,(R u65 Z126 65)⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R u36 Z2017 36),Z3665,(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨(R u85 Z1061 85),Z2383,Z4025,(R u85 Z1061 85)⟩,⟨Z1355,(R u101 (R u85 Z2746 85) 101),Z4133,Z1355⟩⟩,⟨⟨(R u78 Z288 78),(R u36 Z1819 36),(R u127 Z3296 127),(R u78 Z288 78)⟩,⟨Z901,(R u57 Z2080 57),Z3810,Z901⟩,⟨(R u85 Z1112 85),(R (R Z2484 u80 80) u111 111),(R Z4044 u90 90),(R u85 Z1112 85)⟩,⟨(R u21 Z1449 21),Z2812,Z4152,(R u21 Z1449 21)⟩⟩,⟨⟨Z512,(R u101 (R Z1904 u69 69) 101),Z3427,Z512⟩,⟨Z962,(R Z2220 u123 123),(R Z3901 u90 90),Z962⟩,⟨Z1182,(R Z2589 u122 122),(R Z4081 u106 106),Z1182⟩,⟨(R u32 Z1515 32),(R u57 Z2928 57),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 (R u1 Z1666 1) 37),(R Z3129 u63 63),(R u1 Z38 1)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1969 37),Z3524,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z1025,Z2343,Z4004,Z1025⟩,⟨(R u57 Z1248 57),Z2677,(R Z4119 u106 106),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z130 65),Z1765,(R Z3207 u122 122),(R u65 Z130 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2025,Z3742,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2408 u15 15) u63 63),Z4029,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2767,(R Z4137 u120 120),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3318,(R u79 Z343 79)⟩,⟨Z922,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3816,Z922⟩,⟨(R u21 Z1131 21),Z2488,(R Z4048 u90 90),(R u21 Z1131 21)⟩,⟨(R u21 Z1461 21),(R u127 Z2850 127),Z4158,(R u21 Z1461 21)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u37 Z1908 37),Z3473,(R (R Z534 u12 12) u15 15)⟩,⟨Z972,(R u76 Z2256 76),Z3908,Z972⟩,⟨Z1192,Z2594,Z4085,Z1192⟩,⟨(R u78 Z1546 78),(R u121 Z2941 121),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u101 (R u65 Z1698 65) 101),(R u127 (R u121 Z3143 121) 127),(R u1 Z90 1)⟩,⟨(R u78 (R u74 Z703 74) 78),(R u101 Z1987 101),Z3610,(R u78 (R u74 Z703 74) 78)⟩,⟨Z1034,Z2358,Z4012,Z1034⟩,⟨(R (R Z1282 u73 73) u90 90),Z2700,Z4124,(R (R Z1282 u73 73) u90 90)⟩⟩,⟨⟨(R u36 Z157 36),(R u36 Z1774 36),(R u127 Z3246 127),(R u36 Z157 36)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2031,Z3749,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1080 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4034 u90 90),(R u21 Z1080 21)⟩,⟨(R Z1392 u123 123),Z2778,Z4143,(R Z1392 u123 123)⟩⟩,⟨⟨Z395,(R u37 (R Z1888 u5 5) 37),Z3322,Z395⟩,⟨Z942,Z2188,Z3825,Z942⟩,⟨(R u21 Z1144 21),Z2541,Z4056,(R u21 Z1144 21)⟩,⟨(R u85 Z1493 85),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4165,(R u85 Z1493 85)⟩⟩,⟨⟨(R u76 Z546 76),(R u101 Z1932 101),Z3491,(R u76 Z546 76)⟩,⟨Z983,(R u37 Z2278 37),(R Z3914 u120 120),Z983⟩,⟨(R u32 Z1199 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4092,(R u32 Z1199 32)⟩,⟨(R (R Z1579 u15 15) u63 63),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u36 Z1724 36),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z104 1)⟩,⟨(R u79 Z767 79),(R u101 Z2000 101),Z3632,(R u79 Z767 79)⟩,⟨Z1040,(R u78 Z2370 78),Z4020,Z1040⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 (R u21 Z2720 21) 37),Z4128,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z173,Z1809,(R u127 (R (R Z3262 u111 111) u123 123) 127),Z173⟩,⟨Z894,Z2064,Z3765,Z894⟩,⟨(R u85 Z1103 85),Z2472,(R Z4040 u90 90),(R u85 Z1103 85)⟩,⟨(R u76 Z1430 76),Z2799,Z4148,(R u76 Z1430 76)⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1894 101),Z3328,(R Z404 u80 80)⟩,⟨Z946,Z2205,Z3871,Z946⟩,⟨(R u85 Z1169 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4060,(R u85 Z1169 85)⟩,⟨(R u32 Z1504 32),(R u57 Z2924 57),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R u79 Z556 79),(R u101 Z1936 101),Z3501,(R u79 Z556 79)⟩,⟨Z995,(R u101 Z2320 101),(R Z3984 u90 90),Z995⟩,⟨Z1214,Z2627,(R Z4096 u120 120),Z1214⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z3099 u122 122) u123 123),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
