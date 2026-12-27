import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139652339056726) (lf 57349) (lf 57349)) (lf 101716705222821) (lf 7449747535) (lf 17114783975)) (node (lf 9731907717) (lf 3288719401) (lf 1108004270019068102) (lf 3260675)) (node (lf 12147957909) (lf 4228341811) (lf 17248805085) (lf 3162439)) (node (lf 417827) (lf 8412670172895966150788) (lf 893035) (lf 10201423896))) (node (node (lf 4630585349) (lf 876603) (lf 5436465169) (lf 16980598971)) (node (lf 9731956871) (lf 97318457409680) (lf 6376087635) (lf 3293461)) (node (lf 13745439023113) (lf 8389107757) (lf 59930162520133) (lf 3342673)) (node (lf 88255274378863047984037892) (lf 15637995717) (lf 68726792429613) (lf 15435874339))) (node (node (lf 1543577607) (lf 7315234853) (lf 14430150867) (lf 141304224653533)) (node (lf 7674638247921714299016) (lf 33538661720085) (lf 139103053766869) (lf 3309861)) (node (lf 155037179789339) (lf 17114325179) (lf 56631493189671) (lf 3342691)) (node (lf 25841275035655) (lf 745551) (lf 140203773452495) (lf 15771959336))) (node (node (lf 22541129293831) (lf 4228243495) (lf 990910679573217428) (lf 69826371108926)) (node (lf 29138736029715) (lf 104465954128038) (lf 1576312102422495310) (lf 3277107)) (node (lf 120958896783500) (lf 1728707) (lf 7047274597) (lf 117657408552976)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 1007667) (lf 1597547)))) (node (node (node (node (lf 1106053) (lf 138553766936676) (lf 1106053) (lf 1106053)) (lf 101716705222793) (lf 7449862223) (lf 2023655)) (node (lf 92919001391241) (lf 3288703017) (lf 14564384981) (lf 3350935)) (node (lf 117110136316053) (lf 12819341499) (lf 17248755921) (lf 3293511)) (node (lf 1466531) (lf 1468220762757849094) (lf 1941739) (lf 11274616867))) (node (node (lf 4630814725) (lf 1532077) (lf 14027448465) (lf 9372081034554964132026)) (node (lf 11745222791) (lf 3959840787) (lf 14698569883) (lf 3277079)) (node (lf 13745371906056) (lf 139100906021045) (lf 59930162274341) (lf 3293533)) (node (lf 125905692598437) (lf 14027366537) (lf 130307497500845) (lf 1925283))) (node (node (lf 2617434119) (lf 11879686285) (lf 14430134419) (lf 1153060609606910140)) (node (lf 1204243) (lf 32988905898004) (lf 16980353237) (lf 3227943)) (node (lf 14698111123) (lf 2089151) (lf 468430992672604198) (lf 3285391)) (node (lf 10847144904496058220550) (lf 1695949) (lf 1144045712696983726) (lf 116560312827956))) (node (node (lf 22541666164741) (lf 4058562945784431820814) (lf 1761367) (lf 9445881521099734106302)) (node (lf 46730922074117) (lf 135252682408102) (lf 1827035) (lf 3195197)) (node (lf 14966841487) (lf 55531042021381) (lf 7047274537) (lf 15771762704)) (node (lf 26940786647049) (lf 7315628109) (lf 67076786634802) (lf 117661971955796)))) (node (node (node (node (lf 1335431) (lf 138553901154406) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 16040730831) (lf 8389615707)) (node (lf 1207006484530044932) (lf 401453) (lf 1777877) (lf 3326217)) (node (lf 117110136283269) (lf 16845856923) (lf 140752388325584) (lf 3244363)) (node (lf 55528357437477) (lf 13893165191) (lf 1941613) (lf 1597475))) (node (node (lf 13221568645) (lf 1925295) (lf 14027432081) (lf 68727731888189)) (node (lf 1187857) (lf 12148170899) (lf 68725718556749) (lf 3244315)) (node (lf 101165338624136) (lf 16980091061) (lf 486445941139210276) (lf 3244383)) (node (lf 99517413499013) (lf 972891882010476680) (lf 1957999) (lf 17046986878))) (node (node (lf 11208302727) (lf 15906218149) (lf 51132995510293) (lf 2089087)) (node (lf 3422740499) (lf 103915996881045) (lf 2072797) (lf 3162411)) (node (lf 12684845205) (lf 4228259873) (lf 131407277777063) (lf 3342715)) (node (lf 127005338443943) (lf 1695939) (lf 7449976913) (lf 12080472116))) (node (node (lf 84122371432583) (lf 12819226791) (lf 51682885648406) (lf 9408965512754617893054)) (node (lf 10182981059645083369476) (lf 12416524441) (lf 17114587343) (lf 3326271)) (node (lf 122058542629006) (lf 15369609413) (lf 7047258153) (lf 10939990040)) (node (lf 468400752277372936) (lf 14832738501) (lf 2023603) (lf 15772319828)))) (node (node (node (node (lf 873787397950718084) (lf 17046683755) (lf 873787397950718084) (lf 873787397950718084)) (lf 483373) (lf 16040845519) (lf 8255135803)) (node (lf 11610988677) (lf 401425) (lf 1794139) (lf 3293455)) (node (lf 1252013892092182534) (lf 8389107771) (lf 6913040483) (lf 3178833)) (node (lf 29140078338053) (lf 118211393151111) (lf 8389501005) (lf 14362001443))) (node (node (lf 13221666949) (lf 3288703013) (lf 6107603027) (lf 68727664771132)) (node (lf 2951623176328392572936) (lf 1482805) (lf 1567320846287667276) (lf 3178789)) (node (lf 118759605084296) (lf 8523341883) (lf 1062975421309026468) (lf 3342687)) (node (lf 6641602578041397330052) (lf 1044953874766004360) (lf 8523735119) (lf 117659019165736))) (node (node (lf 13356032135) (lf 1433647) (lf 50583239688212) (lf 69826438225983)) (node (lf 14161191059) (lf 846776247694688404) (lf 16980353229) (lf 3309867)) (node (lf 14832607373) (lf 4161142816) (lf 9076843046387410583718) (lf 92368640737296)) (node (lf 11745419399) (lf 1925339) (lf 60480119504944) (lf 14228676692))) (node (node (lf 10268778631) (lf 16040583343) (lf 135804653068487) (lf 3187075)) (node (lf 12147925139) (lf 4228358203) (lf 17114587355) (lf 3227973)) (node (lf 158331889188880) (lf 15369543813) (lf 15638257833) (lf 116558433779736)) (node (lf 97318121824393) (lf 8707854109071898083468) (lf 1859795) (lf 126458199326806))))) (node (node (node (node (node (lf 155653) (lf 126459138850916) (lf 155653) (lf 155653)) (lf 97318121808009) (lf 6375989319) (lf 17114783959)) (node (lf 92919001325701) (lf 26941189333009) (lf 1108007568621101254) (lf 3293443)) (node (lf 14295441557) (lf 8254906427) (lf 14967054545) (lf 3211591)) (node (lf 811043) (lf 1630279) (lf 909419) (lf 15771828248))) (node (node (lf 4630618117) (lf 10994736881380318609442) (lf 5436448785) (lf 17114816731)) (node (lf 96216999387271) (lf 1466419) (lf 8255168603) (lf 3326229)) (node (lf 18143619768329) (lf 68723570810925) (lf 59930162520101) (lf 3178845)) (node (lf 88255274414894044026257412) (lf 14027382921) (lf 110016824868412175078228012) (lf 15436374118))) (node (node (lf 2617319431) (lf 7315365933) (lf 14698586323) (lf 141304224653501)) (node (lf 936845489248256140) (lf 32988906012708) (lf 14832853205) (lf 3326245)) (node (lf 1269907) (lf 17114325179) (lf 61029808136231) (lf 3178861)) (node (lf 56628003282983) (lf 876623) (lf 140203773452463) (lf 138549740404776))) (node (node (lf 22541666164743) (lf 7449468967) (lf 972894631594852500) (lf 140204578824383)) (node (lf 46730922074131) (lf 1107989974287270054) (lf 1576329145188302926) (lf 3309875)) (node (lf 120958896734348) (lf 1859779) (lf 7047274597) (lf 125353990062096)) (node (lf 1384489) (lf 7315529805) (lf 811091) (lf 1925315)))) (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 128105521225897) (lf 6375989263) (lf 2023639)) (node (lf 10268844169) (lf 26941055115281) (lf 1777879) (lf 3178761)) (node (lf 12147925125) (lf 12685107355) (lf 1153043565163249872) (lf 3342663)) (node (lf 1859747) (lf 1468229558850871302) (lf 1958123) (lf 11275624488))) (node (node (lf 9463472261) (lf 1925293) (lf 14027448465) (lf 2072701)) (node (lf 13892706439) (lf 11289668610479358230546) (lf 9224371956933029675162) (lf 3293463)) (node (lf 17593863946248) (lf 16980091067) (lf 486445941139456068) (lf 3342685)) (node (lf 99517145063557) (lf 14564237449) (lf 139104127393965) (lf 16912449571))) (node (node (lf 4764917767) (lf 15906250925) (lf 14698569875) (lf 1153060609606779068)) (node (lf 1543675923) (lf 103916265447589) (lf 1810645) (lf 3260711)) (node (lf 12550627475) (lf 17114325167) (lf 495453140528185382) (lf 3252619)) (node (lf 10847144907794593103878) (lf 1679555) (lf 1076488969238724782) (lf 117659824472116))) (node (node (lf 22541666230281) (lf 11879702695) (lf 52232641470535) (lf 9445881521099733975230)) (node (lf 46732801155093) (lf 135252682358950) (lf 14967038159) (lf 3309885)) (node (lf 12751945870) (lf 1459212463857246212) (lf 7047274537) (lf 138548129792016)) (node (lf 216195324652584968) (lf 14027432133) (lf 2056439) (lf 125358553464916)))) (node (node (node (node (lf 1597575) (lf 139653412798566) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 14027448463) (lf 8389615675)) (node (lf 9731940485) (lf 3288670225) (lf 14564368537) (lf 3178765)) (node (lf 7822230218758660702340) (lf 9224227824150620029082) (lf 140752388292816) (lf 3260747)) (node (lf 29139809902597) (lf 15503909063) (lf 8389501029) (lf 1597603))) (node (node (lf 11074117765) (lf 1925307) (lf 1712273) (lf 68726792364093)) (node (lf 44532435656713) (lf 1532083) (lf 1567303803656110156) (lf 3277089)) (node (lf 118757524668552) (lf 16980091053) (lf 1062977070778040516) (lf 3277151)) (node (lf 125906229502117) (lf 1044949476048404616) (lf 8523735143) (lf 98967321215016))) (node (node (lf 13355786375) (lf 12684992653) (lf 50583239802948) (lf 69827243663455)) (node (lf 5570224147) (lf 846777897163571364) (lf 139103053717709) (lf 3195179)) (node (lf 12684845197) (lf 4094042145) (lf 131407143297191) (lf 83572547584016)) (node (lf 11342766215) (lf 1794255) (lf 7449976881) (lf 15772057652))) (node (node (lf 92918464454791) (lf 11745419407) (lf 47834259308566) (lf 17249067261)) (node (lf 10268876947) (lf 101716973658265) (lf 1827023) (lf 3350935)) (node (lf 14899724430) (lf 13758931077) (lf 860201) (lf 92369177608216)) (node (lf 468400752277356552) (lf 15906480325) (lf 2056419) (lf 138552693194836)))) (node (node (node (node (lf 1089541) (lf 17047576702) (lf 1089541) (lf 1089541)) (lf 876589) (lf 16040714383) (lf 114248139091603012690067514)) (node (lf 13758734477) (lf 97318524493969) (lf 6376104027) (lf 3178773)) (node (lf 1252047976952643590) (lf 68723570860085) (lf 13060772241828668530722) (lf 3211601)) (node (lf 55528894341157) (lf 127007486173319) (lf 8389500973) (lf 14362632278))) (node (node (lf 13221798021) (lf 4094042157) (lf 5704933395) (lf 563017030879117372)) (node (lf 2951695242168969052168) (lf 33538661834789) (lf 14832853205) (lf 3195173)) (node (lf 972878684850651272) (lf 8523341871) (lf 1062977070777794724) (lf 3162467)) (node (lf 8412490009117514285188) (lf 647245) (lf 8523735087) (lf 125355600674856))) (node (node (lf 891803995215036551) (lf 3288719399) (lf 121510330785941) (lf 69827176546398)) (node (lf 14161240211) (lf 846777897163456660) (lf 1826911) (lf 3326251)) (node (lf 103364428988556) (lf 4026925088) (lf 9076870068535266164902) (lf 98965710602256)) (node (lf 15503581351) (lf 1053962173398220994) (lf 59380607877168) (lf 14362894422))) (node (node (lf 11342520455) (lf 16040452239) (lf 9076798002144061571270) (lf 3195139)) (node (lf 14295408787) (lf 4094124083) (lf 14967038159) (lf 3260741)) (node (lf 1335331) (lf 125908377247941) (lf 15638241449) (lf 117657945423896)) (node (lf 128104984289447) (lf 1695823) (lf 1859763) (lf 14362173526))))) (node (node (node (node (node (lf 155655) (lf 15301697636) (lf 155655) (lf 155655)) (lf 128104984289445) (lf 7449731143) (lf 2089207)) (node (lf 10268778629) (lf 3288719401) (lf 1108007568553951430) (lf 3318163)) (node (lf 99516071190661) (lf 3959840795) (lf 17248805081) (lf 3227975)) (node (lf 1351843) (lf 56630687948871) (lf 876643) (lf 138548666662936))) (node (node (lf 2483200005) (lf 1433773) (lf 1513254010252525584) (lf 17114816699)) (node (lf 11745239183) (lf 3959857203) (lf 4501428942933745877018) (lf 3211543)) (node (lf 18143619751945) (lf 11658900734477227950124) (lf 55531981545509) (lf 3244381)) (node (lf 99517413531813) (lf 15638143175) (lf 139104127590605) (lf 1925155))) (node (node (lf 4764803079) (lf 11879686309) (lf 14295916691) (lf 139104127525053)) (node (lf 936845489248256136) (lf 32988906012692) (lf 16980353243) (lf 3162407)) (node (lf 1532059) (lf 1564847) (lf 495453140528414790) (lf 3309933)) (node (lf 56627600613383) (lf 876635) (lf 131407143362735) (lf 139649252048936))) (node (node (lf 13745036271621) (lf 4228243471) (lf 990909030104334484) (lf 140203773386943)) (node (lf 46732801122323) (lf 135252682408114) (lf 14967070935) (lf 3326259)) (node (lf 14966546575) (lf 1613893) (lf 57731273498665) (lf 126453501706256)) (node (lf 26940786663461) (lf 6241755205) (lf 811059) (lf 16913031292)))) (node (node (node (node (lf 1597573) (lf 15435915366) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 14027448519) (lf 2056315)) (node (lf 11342585993) (lf 3288703017) (lf 14564384921) (lf 3211529)) (node (lf 14295408773) (lf 16845889723) (lf 122060556402896) (lf 3162443)) (node (lf 1351717) (lf 14430101703) (lf 1925347) (lf 12080021539))) (node (node (lf 10000343173) (lf 1433763) (lf 1712333) (lf 68727732019293)) (node (lf 13892968591) (lf 1482931) (lf 1810525) (lf 3162395)) (node (lf 17593863929864) (lf 12685058221) (lf 486445941139456036) (lf 3162463)) (node (lf 125906229469349) (lf 15638143113) (lf 1067481769849749676) (lf 16912769148))) (node (node (lf 4765048839) (lf 12684992677) (lf 8043744303020015894674) (lf 1139548160517701820)) (node (lf 3422724115) (lf 103916265447573) (lf 16980353229) (lf 3309863)) (node (lf 14698111123) (lf 4228358193) (lf 135805726957799) (lf 3187075)) (node (lf 11745435815) (lf 1794253) (lf 1144045712696787118) (lf 125356405981236))) (node (node (lf 9739988966106397196292) (lf 12819243183) (lf 52232641372183) (lf 9445881521099197104318)) (node (lf 46732801122309) (lf 12416622761) (lf 17114587351) (lf 3162431)) (node (lf 14899429518) (lf 1459221259950268420) (lf 860261) (lf 139647641436176)) (node (lf 468400752277372964) (lf 14832771277) (lf 2023651) (lf 126458065109076)))) (node (node (node (node (lf 1335443) (lf 16912449643) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 16040714439) (lf 8523833435)) (node (lf 11611021453) (lf 401449) (lf 14564368537) (lf 3244301)) (node (lf 47830433718291) (lf 1548349) (lf 140752254075088) (lf 3293515)) (node (lf 55528894308389) (lf 14430036103) (lf 7315693645) (lf 14227767331))) (node (node (lf 13221601413) (lf 1053944579064430754) (lf 1728595) (lf 68727664902236)) (node (lf 44533509398537) (lf 1466515) (lf 1567320846287716436) (lf 3293473)) (node (lf 118759605084308) (lf 1135011022429913260) (lf 1062977070778040484) (lf 3293535)) (node (lf 125905692565637) (lf 1044953874094915720) (lf 7449927759) (lf 13087604776))) (node (node (lf 11208351879) (lf 15906349229) (lf 50583239802900) (lf 69827243663423)) (node (lf 3025491222364862709779) (lf 846777897163571348) (lf 14832804045) (lf 3244331)) (node (lf 14832328845) (lf 4161241136) (lf 9076870068535266394310) (lf 9663963152)) (node (lf 15503532199) (lf 1925327) (lf 60480388137040) (lf 138550545711156))) (node (node (lf 9731907719) (lf 16040452263) (lf 51682885550102) (lf 17249059068)) (node (lf 99516071190675) (lf 101716906541208) (lf 2089183) (lf 3178821)) (node (lf 122058542629006) (lf 15369674949) (lf 15638257893) (lf 98966247473176)) (node (lf 97318121824421) (lf 13758931085) (lf 2056403) (lf 139652204838996)))) (node (node (node (node (lf 1409359877) (lf 139654889193596) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 8781650092566125265038) (lf 17114833147)) (node (lf 918828891648401540) (lf 97318390276241) (lf 6241869907) (lf 3227925)) (node (lf 1253401) (lf 4094074925) (lf 15504023779) (lf 3244369)) (node (lf 55528894275589) (lf 127008023044231) (lf 7315497005) (lf 15301640227))) (node (node (lf 7231862348606289805445) (lf 7315267629) (lf 6107619411) (lf 68726725247036)) (node (lf 792713258540826760) (lf 33538661834773) (lf 16980353243) (lf 3227941)) (node (lf 155035032051730) (lf 1432213954964701230) (lf 1892455) (lf 3228003)) (node (lf 8412526040113556504708) (lf 745549) (lf 69826438291535) (lf 126455112319016))) (node (node (lf 1122313) (lf 4228259887) (lf 117112149942421) (lf 69827176546366)) (node (lf 945853788618653843) (lf 12819308711) (lf 69825364451415) (lf 3195187)) (node (lf 120956615032972) (lf 1614019) (lf 9076870067985174806694) (lf 13087408144)) (node (lf 127005338427527) (lf 1679437) (lf 1007715) (lf 15302418532))) (node (node (lf 84122371432581) (lf 8781505959783715618958) (lf 999917878962176198) (lf 3227907)) (node (lf 117110136283283) (lf 4094124059) (lf 17114587351) (lf 3293509)) (node (lf 303139) (lf 125907840311429) (lf 128108541542568) (lf 125354526933016)) (node (lf 101716168335497) (lf 5436465223) (lf 1728691) (lf 15772336214))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15772450916) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 101716168319113) (lf 5302181903) (lf 16577781975)) (node (lf 11342520453) (lf 401455) (lf 14564384981) (lf 3326211)) (node (lf 117108257235077) (lf 4501284810151336230938) (lf 17248788697) (lf 3260743)) (node (lf 1368227) (lf 56630687883271) (lf 1007723) (lf 139648178307096))) (node (node (lf 4630683653) (lf 1417379) (lf 1712335) (lf 16846119099)) (node (lf 13892722831) (lf 3557187603) (lf 14832853147) (lf 3227927)) (node (lf 17593863946260) (lf 12685107381) (lf 57731139018789) (lf 3277149)) (node (lf 95119098552453) (lf 15638077637) (lf 139104127590573) (lf 1335403))) (node (node (lf 1543626759) (lf 12685025453) (lf 14698602707) (lf 1153060609606910172)) (node (lf 936845489248239752) (lf 29140413874196) (lf 14832804045) (lf 3211559)) (node (lf 1794203) (lf 17114325167) (lf 495453140528414758) (lf 3342701)) (node (lf 10846892702916925472774) (lf 1486246157188972620) (lf 1144045712696983758) (lf 13087703092))) (node (node (lf 22541129293829) (lf 7449600047) (lf 990910679573102740) (lf 9445881521099734106334)) (node (lf 29138736029701) (lf 135252279705766) (lf 17114587355) (lf 3178813)) (node (lf 14966841499) (lf 55531042086981) (lf 860263) (lf 9664552976)) (node (lf 22542605918217) (lf 7315497029) (lf 679987) (lf 17047249022)))) (node (node (node (node (lf 1204359) (lf 15772467302) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 14966989007) (lf 8523849851)) (node (lf 11342651529) (lf 3288702993) (lf 14564384921) (lf 3293449)) (node (lf 14295670933) (lf 12550824091) (lf 140752388325592) (lf 3195211)) (node (lf 29140078370853) (lf 15503843527) (lf 2056427) (lf 12080930868))) (node (node (lf 11074084997) (lf 1532079) (lf 14027432081) (lf 68727732019261)) (node (lf 927837190414786694) (lf 12550840499) (lf 68725718605909) (lf 3195163)) (node (lf 119309428007061) (lf 139100905971885) (lf 468429893160960036) (lf 3211615)) (node (lf 125905424130181) (lf 1044953874766020804) (lf 1135037413930401964) (lf 17046683683))) (node (node (lf 9597689991) (lf 11611185293) (lf 1744981) (lf 1153060608667254972)) (node (lf 1812127763) (lf 101716973625493) (lf 1810637) (lf 3326247)) (node (lf 10403094669) (lf 4228358177) (lf 131407277777095) (lf 3219847)) (node (lf 96218610196615) (lf 1925325) (lf 7449976937) (lf 126455917625396))) (node (node (lf 9740061023700435124228) (lf 16040468655) (lf 51682885648454) (lf 9445881518900173848766)) (node (lf 10182836929063844724740) (lf 12416622745) (lf 1827031) (lf 3277119)) (node (lf 14899724442) (lf 14295867589) (lf 7047258153) (lf 10200834072)) (node (lf 468396903785332744) (lf 15906513101) (lf 2023635) (lf 14227955796)))) (node (node (node (node (lf 1597587) (lf 16913358972) (lf 1597587) (lf 1597587)) (lf 385069) (lf 13893165199) (lf 8523833403)) (node (lf 13758505101) (lf 3288670225) (lf 1777817) (lf 3293453)) (node (lf 47830433718279) (lf 4094124085) (lf 1859683) (lf 3342667)) (node (lf 55528088969221) (lf 15503777927) (lf 7315693613) (lf 14228414548))) (node (node (lf 11074183301) (lf 1417261) (lf 5839167571) (lf 68727664902204)) (node (lf 1771031555610981269512) (lf 12550824083) (lf 1567320846287716428) (lf 3326241)) (node (lf 972878684850651272) (lf 1564735) (lf 1044961022799544484) (lf 3318163)) (node (lf 125906229436549) (lf 1044953874766020744) (lf 7449927727) (lf 116559507521576))) (node (node (lf 13355835527) (lf 15906218125) (lf 46734747664404) (lf 69827243532351)) (node (lf 10403094675) (lf 828761849185206420) (lf 16980353237) (lf 3260715)) (node (lf 12684796045) (lf 4161241120) (lf 9076870068535266394278) (lf 10939924496)) (node (lf 127004935774343) (lf 1794243) (lf 60480388137008) (lf 139650057355316))) (node (node (lf 92919001325703) (lf 12819226767) (lf 119311441748167) (lf 3162371)) (node (lf 117108257235091) (lf 1531963) (lf 14967070935) (lf 3195205)) (node (lf 2214797329) (lf 14295801989) (lf 128108608659625) (lf 13087473688)) (node (lf 101716168335525) (lf 15906480269) (lf 2056371) (lf 125358687682646)))) (node (node (node (lf 2483101701) (lf 876591) (lf 1712209) (lf 16980599003)) (node (lf 1216014783430647814) (lf 97318457409704) (lf 8255152219) (lf 3277077)) (node (lf 18143619768341) (lf 8389107765) (lf 1876069) (lf 3293521)) (node (lf 88253503491431971867082756) (lf 8486466157489704943750) (lf 68726792429645) (lf 15302156388))) (node (node (lf 1105927) (lf 4094009381) (lf 5839151123) (lf 141304224768237)) (node (lf 936828446616682632) (lf 29140480991253) (lf 1810651) (lf 3260709)) (node (lf 155037179535378) (lf 1564859) (lf 61029808365639) (lf 3309923)) (node (lf 1368103) (lf 876621) (lf 69826438291503) (lf 11275165736))) (node (node (lf 13745036271623) (lf 7449485359) (lf 990910679573217476) (lf 69827176415294)) (node (lf 1220629) (lf 16577454247) (lf 69825364418639) (lf 3227955)) (node (lf 120958896783508) (lf 1630403) (lf 1908841) (lf 116557896908816)) (node (lf 15503515783) (lf 5436448837) (lf 1007699) (lf 15436636262))) (node (node (lf 92918464454789) (lf 1450033) (lf 1108007568621101266) (lf 3252619)) (node (lf 10268876933) (lf 8254890043) (lf 17114587343) (lf 3342661)) (node (lf 319523) (lf 125908377182341) (lf 1925227) (lf 126454038577176)) (node (lf 128105521160359) (lf 6376005711) (lf 1126035161941164210) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba230dc5870c35 0xb6a170c2e10be2 0xba608581b1065a 0x197a40fc2ad05c9) (w 0x10dc23848218c1e 0x18d42ef84529047 0x209e2ef865e904b 0xb121fac3f50139)) (q (w 0x9ec057482981d6 0x17c42fd85569057 0x20be2d9865c905b 0x20c627984e907b5) (w 0x1182419c5e708e1 0x191a41ac6470bea 0x10dc22a48378c3a 0x20ee301847e9073))) (q (q (w 0x56a41ec60f0c71 0x120a41fc14301f2 0xe3423ec47d0bde 0x1d24365448389d6) (w 0x210628c85448d97 0x192a421c74f0e1d 0xcbc32548458c3a 0x1762423c6730c3a)) (q (w 0xd2417048498ace 0x18141a482e49097 0x213e1c98558909b 0x196a428c3930901) (w 0x13bc23f48538c1e 0x215e2ef865a90ab 0x197242cc36f08bd 0x1874324485b8c1e)))) (q (q (q (w 0x6b4403823490bb 0x11f242fc185034a 0x19cc4224861872a 0x1abe3a786ae908b) (w 0xb52431c6a50231 0xdbc23348658be2 0x21a62c8864c90cf 0x1aaa435c4fd08f9)) (q (w 0x94411a46858d0a 0x1f5c08487f48d57 0x1b6439b871490db 0xb9a437c223078e) (w 0xac416a487183a6 0xe5400c487381fa 0x88c34486da90eb 0x21de22084608db7))) (q (q (w 0xb8243cc60505c9 0x10dc22b487b83a6 0x21fe2f2852e90fb 0x1a9a440c3310c95) (w 0x40c3e446a78e96 0x135c23048838202 0xbbc17887b2910b 0x22261228234910f)) (q (w 0x1df2445c2f10f7d 0x50c06e488d8ada 0x156a447c0fb056a 0x22460ea855b8c12) (w 0xb82449c33105a9 0xab44494895839a 0x8d244bc10f1127 0x17f423243418682))))) (q (q (q (q (w 0x21d244dc2d91133 0x17f4240487586be 0x6140c38210913b 0x2286277847c913f) (w 0x228e2f785fd05cd 0xb9a452c61f0955 0x179c22b48a78546 0x1b6636c82229153)) (q (w 0x2202455c5b30cc1 0x52425548ad89a2 0x16cc2a241498896 0xd240b948af8a32) (w 0x22ce41384709163 0x62445ac60b05cd 0x65416448b7830e 0x22ee26a88669173))) (q (q (w 0xd6a45ec08b0265 0xdd429b48bf8532 0x230e2f382c49183 0x19f2462c61d0ccd) (w 0x1c36a88c78e96 0x14dc12885ae9193 0xcbc11a48cb8a66 0x231c38848cd8652)) (q (w 0x19c2463c3c7000e 0x1d2c38848cf8bee 0x234e2ee852c91a3 0x13160a384c50955) (w 0x17fa46ac5a50a65 0xb5246bc2b70c42 0x25c05f48d9862a 0xcac199823491b7)))) (q (q (q (w 0x237601c83f88657 0x1a1a46fc1950a5d 0xac406e46878d12 0x114c2f1852a8d13) (w 0xcfc126823491c3 0xab440f82d705aa 0x239615985fe91c7 0x15bc473c19503d9)) (q (w 0x23ae159823491d3 0x17fa476c60f0c69 0x189411a48ef8c3e 0x23c618f835a8c4b) (w 0x18d2479c59b0c6d 0x1a47ac5350b22 0x5ba33ec67f0cfa 0xc7c31c467f828a))) (q (q (w 0x23e61f3863491ef 0x61c0ed88eb05c9 0x23ee15682d291d7 0x23ac159830d0bfd) (w 0x23f60ed8187046a 0x88a0e8c1d10469 0x6cc47d48c99192 0x24062f082c491ff)) (q (w 0x240e47b831f01d6 0x241647b831f1201 0x14aa36ac6d50445 0x1c441e349078bba) (w 0xcb419382348e23 0x114c2ef8638864f 0x242e0a384aa9213 0x235a486c62309f2)))))) (q (q (q (q (q (w 0xa5447448d78892 0x244612682d4921f 0x14d2489c0eb058d 0xd9422b49158b4e) (w 0x24662f0865e922f 0x19de33c8677000d 0x244a312c58f0c49 0x114a33cc17d0302)) (q (w 0x51c1ed491b86ca 0x247e30e8668923b 0x18d2490c37f0a6d 0xd2433849238b26) (w 0x249e073812c924b 0x18e2494c14302bd 0x1d34356492b8bc2 0x24b61bf84668d5b))) (q (q (w 0x24be22282b50bfd 0x57a447c445111d 0x110423f4931828e 0xc4418785fe9267) (w 0x166c1918636861f 0xf1c421872e8623 0xc2e18583349087 0xd6a49ac273015d)) (q (w 0x16ec32d49378526 0x5bc20b891c9273 0x24761af883102e6 0x14d249dc4ef0a19) (w 0x119a49ec53707e6 0xbc1dc493f86ca 0xcfc0a581749283 0x5d62f2852c8297)))) (q (q (q (w 0x178c2a24943858e 0x294062494588e6 0x25262d9865a928f 0x11ea4a5c5c30469) (w 0x12024a6c44709ca 0x19aa4a7c60b0892 0xd9429c495189ea 0x255628c854692a7)) (q (w 0xb9a37bc74f0ded 0x63416d495780b2 0x256e20a85cc92b3 0x25762de85bf10dd) (w 0x7824afc51d0aad 0x17f445182e504e2 0x258e2d9854692c3 0x14524b2c5dd0a89))) (q (q (w 0x25a62668967885a 0x20c63e387d31061 0x18da4b5c2d10a71 0x164c298496d8b26) (w 0x4e4016813492df 0x25c62568466805b 0x9f24b9c10105b5 0x76c171427d814a)) (q (w 0x25de256883c92eb 0x24ca4bcc1450625 0xd94297497b890e 0x25fe0a2815e92fb) (w 0x22224c0c5b30fd9 0x14c2ac488984da 0x261626d88209307 0xb4a4c3c5b310a5))))) (q (q (q (q (w 0x181c2ae49898bf6 0x1a1e34380069317 0x5ca4c6c05105cd 0xd1c1a0498f814a) (w 0x26460db82d68683 0xd1c334827505c5 0xb9a334c6050c3a 0x9c6156881f04e2)) (q (w 0x11ba4c9c609103d 0xe5c1db49958706 0x244648882d6932f 0x6fc4ccc33705c1) (w 0x175a4cec6611337 0xc544ac499f8b66 0xb84139817292b3 0xd0440f49a1868a))) (q (q (w 0x269601981629347 0x19324d3c5190a91 0x238a4d4c5910c1a 0x18144d148e384e2) (w 0x26ae053841c9347 0x19a615686691199 0x1be24d6c0d90bfd 0x23461b683c711a2)) (q (w 0x21324d7c5930b32 0x17cc29c49b1855a 0x19b42f5866e9367 0xcc12781ba8cdb) (w 0x20ae20d882a8cdf 0x24d21fac03507e9 0x614337493580aa 0x18a62c786288cdf)))) (q (q (q (w 0xe7a2e3c58b0b8d 0x162c2e5439f86be 0x17262c585c88b97 0xe02226c3610899) (w 0x122c241438186ba 0x7860c381e0936b 0x16b22e6c58b0b99 0x16242d745ad8b12)) (q (w 0x6ee0c281ba8b5f 0x6f20dcc1850371 0xbbc4d841bd830a 0x22260c28888936f) (w 0x168a4adc58b12b5 0x5fc0e445a38b02 0x71e0bf81c68393 0xaaa0e5c17f0395))) (q (q (w 0x5f40cf42ab8302 0x146e2c2851a833f 0x68a0d0c17d0341 0x182447541a382fa) (w 0x25862f7896091d7 0x25724d7c581135d 0x182447e495d8b06 0x1a0e341800691fb)) (q (w 0x1a33dc67b000d 0x1b4411140078d02 0x1b4636982228d03 0xaaa111c6d70445) (w 0x1b8415546d38dbe 0x1b7636e82aa8daf 0xaaa36fc6e30555 0x1c341e342ab8dca))))))) (q (q (q (q (q (q (w 0x1b8e38783c68dc3 0xf1a372c713078d 0x1c5c1e3470d8e2a 0x1c3e39e851a878f) (w 0x146a389c7410a35 0x1cec28d47158e7e 0x186e3a8861a8a37 0x1b12376c74d0dd9)) (q (w 0x1d3438046c58e9a 0x1c5e3a6872c8e03 0x1b82340c74d0d01 0x1d3428d46e18e9a) (w 0x1aee3a786ba8a37 0x19ea374c74f0dd1 0x1d3c368467b8e9e 0x1b763a786dc8da3))) (q (q (w 0x1a72371c74f0dc5 0x1d2c35e469d8e96 0x1b263a586c88d7b 0x1c1237cc74b0df1) (w 0x1d2c36947058e96 0x1c3e3a5870e8da7 0x1bea35fc7490d7d 0x1d2438346fb8e92)) (q (w 0x1e3a480068e0f 0x1b92111c7490445 0x1cdc34746e58e92 0x1a5e39b86968d1f) (w 0x1a8234cc7370d31 0x1cdc35a46a18e6e 0x1bf639b86fc8d6b 0x1c7a384c7370e11)))) (q (q (q (w 0x1cdc394471f8e6e 0x1cb639b87348e53 0x1c32341c7370d05 0x1bcc378470d8e6e) (w 0x1b0e37986c28de3 0x1a42367c6f30d9d 0x1bcc35146918de6 0x1ade37986b68d47)) (q (w 0x62155c6f30555 0xf4400c46f38fc6 0xd861b0801887a3 0x621aec35d0031) (w 0x1f8400c47358f22 0xd7e1af80188e6f 0x621b1c3630031 0xf5c00c43cb8796))) (q (q (w 0x1cee3da801887af 0x6239ec7dd0031 0x1f9400c473f8fb2 0x1d263f380188e83) (w 0x623a5c7db0031 0x1ddc00c474d8fbe 0x1d463e380188e9f 0xf6a00cc75d0031)) (q (w 0x1e4c1ed4017802e 0x3600683da8ebb 0x1d72009c01307b5 0x1ea437943db8f52) (w 0x1cd60bd87348de7 0xd8a39bc7a70e6d 0x60c38943638316 0x1c560c187148e27))))) (q (q (q (q (w 0x1c3a28dc1830a35 0x1e2c39d470f8306 0x1cf63cf873c8e77 0x1d0239fc7970e7d) (w 0x1ec43a447418f5a 0x1d2e3cd874a8e93 0x1d3a3a6c7a30e99 0x1e3c3a8474f8ee2)) (q (w 0x663ab80188ea3 0xb1a3abc8eb05c1 0x6544a1475d8bca 0x18f42c885388eef) (w 0x119c23184ad0bf2 0x1e4e0ca85308f23 0x1ed60ca887f0585 0x119c222837706c1))) (q (q (w 0x23223e3c4c908c2 0x64c3ecc2a7054a 0x6ea3edc2c9058a 0x1f7616b8911005e) (w 0x7543efc6090ab1 0x139c27880128fc3 0x16cc4ce89548fc7 0x1f9e12a864a8fcb)) (q (w 0xfcc2fa887f8b5a 0x132441a846108ce 0x3dc083873a906b 0x250e2d987ce91d7) (w 0xb5a4cec29906b1 0x26e615681ab8356 0x202a4ddc56d0f99 0x15b440449bd8ada)))) (q (q (q (w 0x27062b687ea937f 0x155a43fc87f0c8d 0x1ac0f949c383aa 0x6541614297852e) (w 0x271e4b685e1138b 0x18342ae85b10cb9 0xdc16949c98be6 0x273637a836a9397)) (q (w 0x18d2337c66f02c5 0x14ba4e7c52d0bba 0x37c2f182db031a 0x16b24e8c45908a6) (w 0x22a416249d384a2 0x275648086389153 0x275e0e181c51191 0x175a4ecc61d0cd5))) (q (q (w 0x7b24edc5910b62 0xc924eec18d037e 0xf1a373c6810dce 0x3e439f49df8b2a) (w 0x1c354811a93c3 0x2796157897893c7 0x175a4f3c29506b5 0x7b24f4c5810b06)) (q (w 0x13124f5c17f02fa 0x131630f84f7088e 0x50c158844901b9 0x1d142d149ed81f2) (w 0x14842f449ef8e1a 0x4fe09f830693e3 0xc1e29281cb03d9 0x192a4f9c4fd0ce1)))))) (q (q (q (q (q (w 0x15441d949f58c42 0x43c244846093ef 0x27ee26b864c93f3 0x176a4fec4d310b1) (w 0x24c06349ff8a52 0x3400987489403 0x2040634a039036 0x12b422a4a058126)) (q (w 0x3421480c6940f 0x2f2504c0930102 0x1752505c0a1012a 0x1e72506c5810b06) (w 0x283e0be81830a5a 0x1752508c4090ba9 0x164c2954a138b66 0x161c31b8814942b))) (q (q (w 0x183c4b64a178b02 0x27e622089f89433 0x11f250dc5870c69 0x184c31c4a1d89f6) (w 0x16dc0e18546943f 0x97412f865c9443 0x288e15682d884bb 0x11ea38cc6e10e31)) (q (w 0x1bfa512c6070726 0x289e013836b0d0e 0x3c633b869b01e1 0x276213ec34504f9) (w 0x16142964a298692 0xc0436986d49457 0x28be17d85e8945b 0x17a250dc5811435)))) (q (q (q (w 0x8ec31e4a318da6 0x167c1b388e09467 0x28de18c8a1e946b 0x167c1ef89070c69) (w 0x28ee02585489473 0x28f612f825b12a9 0x28fe03480e90259 0x1512520c5190a59)) (q (w 0x1bfc1b54a438812 0x28ee0248a3a948b 0x14aa523c3df06d5 0xfa42984a498a32) (w 0x182c1754a4b87ca 0x293e1988a22949b 0x29462c385830cb5 0x294e19c86170cbd))) (q (q (w 0x155252ac3e90a55 0x146451d4a578726 0x296e2c8864694b3 0x18da515c5811455) (w 0xd5a52ec5a10476 0x148c2f44a5f8672 0x18da531c62d14c3 0xec1ae4907920e)) (q (w 0x16844698a5c94cb 0x299e0ed82ea94bb 0x7ba534c0fd0e79 0x4c39e4a6b804a) (w 0x28ca536c00d002e 0x1a40f94a33847a 0x12244284a6f832e 0x6fc0f848518882))))) (q (q (q (q (w 0x29ce087846494e3 0x197a53ac66f1445 0x6145324a77866e 0x29e62fe847e94cb) (w 0x29ee1ef83e311c1 0x14aa04fc09f016d 0x197253ec5810b0a 0x6fc1754a7f8c2e)) (q (w 0x2a0e00b835e9503 0x2a161ef83e31049 0x18e2464c3211191 0xc6452f4a878c22) (w 0xa0414486d894bf 0x293e0878a4e9513 0x1d2a545c33b06b1 0x1ff400b800d0026))) (q (q (w 0x2a3e377833c951b 0x1932548c43908a5 0x11045124a938c42 0xe4c1db4a258912) (w 0x2a5e0c88530952b 0x280e40d80171405 0xb4a54cc5930bb5 0x156254dc189030a)) (q (w 0x242254ec4850bf2 0x2a0a4e8c9d1062a 0xd6a541c38d072a 0xe4c23e4a9f8642) (w 0x62447783da9543 0xeba477c36306be 0xeba551c3b70062 0x272c16a4aa58702)))) (q (q (q (w 0xdcc21783b09397 0x11241b043738102 0x25d61a28974954f 0x2aa6087832705a9) (w 0x1eea555c4110b99 0x28f41ac4aad85da 0x2ac60268388955f 0x20962cf83671049)) (q (w 0x1512559c05d041d 0xd6a55ac40107fa 0x9040cf428f851e 0xda40748458956f) (w 0x2aee18f86369573 0x46255ec3750375 0xb5255fc0070d52 0x109c2894ac18202))) (q (q (w 0x5b413b80ae9587 0x2be1e984e902de 0x197a1e9c605123d 0x1324233491f89b6) (w 0x2b1e0a1873a958b 0x2152564c593120d 0x1444c14855891a 0x2b2e18f8ac89307)) (q (w 0xb82566c56d0f75 0x154c0f04acf83b2 0x1202568c05904ea 0x1e41b04ad39146) (w 0x2af61bb8abc95ab 0x2b5e33b86f506d9 0x6ea56cc82b0ce1 0x169c3264adb9222)))))))) (q (q (q (q (q (q (q (w 0x2b7e2b3899e95bb 0x17dc56c4ae18b22 0x3cc07f873a95b3 0x2b9607c873a95c7) (w 0x115255ecabd08cd 0x16e432d4ae781d6 0x12441ba845e95d3 0x2af62488abc95d7)) (q (w 0xb5a43bc48710ed 0x13243274aed957a 0x23fe19688fe95df 0x14b2578c10b1321) (w 0x2b92579c5190ac2 0x28cc1ad4ae58216 0x128422a4a338642 0xc7c4e344a18936))) (q (q (w 0x2bd613d8172938f 0x2bde086837708cd 0x155257cc1b705b1 0x2bee30085c1071e) (w 0x295a056c0ad02e5 0x2140994afd8c0e 0x2c06303848095ff 0x6e2581c37508c5)) (q (w 0xdd43c84b0584a2 0x2b627980ac8f23 0x2a92583c4f50cd9 0x18744564aa59546) (w 0x2c2e1ba853a9613 0x3fc0b1802b0265 0x22604481308057 0x2c3623083f108c5)))) (q (q (q (w 0x119a587c29306b1 0x18bc2954b11898e 0x107c26d850a9627 0x2c5e1ba8532962b) (w 0x143a58cc0790265 0x122c4304b1b892e 0x10b4286486189de 0x2c7e2d9885a963b)) (q (w 0x424590c37508cd 0x2c9622284609647 0x2c0a593c2570b5d 0x147429b4b29888a) (w 0x2cb6279850c9657 0xfbc22f85f50c8d 0x25c0b043eb87d6 0x23ce19088f2965f))) (q (q (w 0x1762598c4cf0a19 0xc7c1614b33852a 0x2cde0808134966b 0x14ea3eec08f0fb9) (w 0x12545914b39831a 0x2cee19b82ea9647 0x2cf622384f708fd 0x17e429b8b050a65)) (q (w 0x2cfe0ea8210960b 0x4e25a0c0f71651 0xa541aa4b4380f2 0x19342c885da968b) (w 0x2d261a482ea968f 0x24925a5c41f0a21 0x23c1dc49258c0a 0x2d3e264845e969b))))) (q (q (q (q (w 0xb5a5a8c1d505cd 0x14c5694b538212 0x24ca569c60b00a2 0x136c28649338c16) (w 0x2d5e15682d696ab 0x4d23eec7dd026d 0x13b43334b59892e 0x2d7636481ca96b7)) (q (w 0x2d225afc24f0371 0xbb416a4b498c0a 0xbb40d68b5696c3 0x16c44678b4896c7) (w 0x233e2a48545037e 0x1cfa5b2c5790fc1 0x1fc4009800d002e 0xd0e1a189e496cf))) (q (q (w 0x279607a81050e7d 0x11f423f839d154d 0x3fc39f4aa78c0e 0x25c0ae4b6981e6) (w 0x9bc2e64b6b899e 0x6b415782d296db 0x2dc630482e296df 0xf1a5b9c43708e5)) (q (w 0x21425bac3e90936 0x182447248518c0e 0x2dde01d81b891cb 0x15142a48263038d) (w 0x2dee28e87e096f3 0x2a4a4d5c4291355 0x1a1a549c2350656 0x1d3a5bec0e501da)))) (q (q (q (w 0x1e0c0068013002e 0x65418f85a296ff 0x233456e82349703 0x254256ec345067e) (w 0x25462fa85ef0ce6 0x2e0e213842d0025 0x17e42fa896b0c99 0xf4e1a083d292d7)) (q (w 0x9545c2c3090469 0xb125c3c64b0c8e 0xc8c31c47d98fb2 0x23c24a813a9713) (w 0xa9c0148abe8277 0x2afe22882c50592 0x1fc0d3829d041d 0x2e36246847c9717))) (q (q (w 0x21625bdc57716f5 0x90431e4859898e 0x9ec20d85ca971f 0xc8c5c782c28b97) (w 0x2e461fe838a971f 0x1e340be81811669 0x2e4e0858734966b 0x283e3ce8593141d)) (q (w 0x5fc2ba89630f41 0x6aa5cac55f0306 0xa544f541ab8222 0x283a5cbc55f13d7) (w 0x157c5cb87890af6 0x225e1768896941f 0xb4c3d786730cd1 0x1e940bd81ad172a)))))) (q (q (q (q (q (w 0xbb450787ab055a 0x19cc334885c972b 0x283c3d587a502f6 0x151c2d987ae8cd3) (w 0x16442bc87a10cd2 0x5fc5ca879d0a5a 0xbb42af818302fa 0x25d2334cb970f12)) (q (w 0x3e45c9479d8c12 0xbb415682e703a6 0x1e940bd832690bb 0xbb415682d312eb) (w 0x836136820c941f 0x19a450781cd05c2 0xd14170466985da 0x1cd25c9c1cd141f))) (q (q (w 0xb8418981d301ae 0x6945c98235067e 0x17ac334803705a2 0xab43d2817b10ba) (w 0x2e4c4ba42d185da 0xb4417682ad05aa 0x19a60ed895e85a3 0x21760c1817f12c5)) (q (w 0x1e244afc57313d5 0x11c2168c2d112c7 0x6cc48a485790ae 0x27ae28e8a5692eb) (w 0x295e33885f50909 0x4c25c9c4db1291 0x122c23f4b95811e 0x2e66245847c972f)))) (q (q (q (w 0x17525cdc0770261 0xb4459a4b9d8b62 0x2e7e20f85d4966b 0x19e616886790f19) (w 0x16b248dc4ad1235 0x2e525d0c3f704ae 0x15cc0f74ba385e2 0x4c40be817f00ba)) (q (w 0x258a0bfcb950f12 0x1dbc0bf8ba585e2 0x604163417f8cf2 0x19e6168878d02fa) (w 0x11920bfc17f01be 0x37c49f4ba78bea 0x2ea618a82c2927f 0x14524a3c29b128d))) (q (q (w 0x4ec3ca440f881e 0xbc433c80df02fe 0x18542f44bab8ede 0x258e5d58962975b) (w 0x2eae21a84911109 0x2cd43d5817f0f2a 0x1e842b3885c975f 0x16b44af878916f6)) (q (w 0xe0c4fd83f704ae 0x2ebc2f4846f0c1a 0x1e5426b81630306 0x37c59a87ab02fe) (w 0x6040be82c3062a 0x1e26168878d0cf2 0xa641a2898f0ea9 0x27ec1ac8257046a))))) (q (q (q (q (w 0x1e940bd860d0cae 0x135c0af814502c6 0xb0c18a867901be 0x6040be82d10f1a) (w 0x2eac2f447a189b6 0x5fc3ca81830f42 0x60406f8b350f56 0x5ca0c1c7890cf2)) (q (w 0x8d405187a1868a 0x1d5404980950e6a 0x1e2426d818302ee 0x58c0af8143028a) (w 0x37c26b82c3062a 0x1e940bd81810cf2 0x1e5459a87ab02fa 0x258c168878d02fe))) (q (q (w 0x5ee24885148147 0x21120c1c6090cd1 0x5f40c084c91752 0x2cd43d5817f0f2a) (w 0x28c3d782d10f1a 0x5fe15989788147 0xb1c06f8ba50269 0xb443c6817d0302)) (q (w 0x6062b189a682fb 0x28c3cc848f02f9 0x19a626b887682fb 0x5f43b780eb0f2a) (w 0x28c3cc867901be 0x2cd43d582d10f1a 0x5f61c98b7a8147 0x2c9a168c4331409)))) (q (q (q (w 0x4244f2467987ee 0x1d5624a8b408e6b 0x25523b7c2ed1371 0x158c52c47898ac6) (w 0xfae1f683ea8f1b 0x2e6a3cac58116e9 0x12443e3479985e2 0x1eae2b088ae8f4b)) (q (w 0x27ba3d7c4b11049 0x15b450a47c78b02 0x21760bb8b0e904b 0x272243bc23f1701) (w 0x8e452e48af8bd6 0x258e4888aec92bf 0x29ea4d3c4b11469 0xf8451c49c987c2))) (q (q (w 0x27be2588a8493cb 0x285657280750eb1 0x237e2b1851911bd 0x58a1fbc3f70b59) (w 0x28f40f64a399742 0x29760ce82c694b3 0x29ee0e2806303dd 0x2312542c0a315ad)) (q (w 0x10cc28a4ad78ce6 0x10fc08a847295db 0x28a63028a28961f 0x66c2f089390fb1) (w 0x24e605182c9058a 0x2072536c80714d9 0x2c9e3ea8785136e 0x11c259ac2f31581))))))) (q (q (q (q (q (q (w 0x74c1084b41822a 0xe144634b7580ee 0x28c411846f022a 0x1b8c39784e2918f) (w 0x14aa5cdc8191703 0x12bc2294ba18b2a 0x1a1c5428ba5878e 0x23e42294ba98146)) (q (w 0x9c46448f98962 0x28c22a84530c72 0x19dc34d80ee9193 0xbcc5ca4bab8146) (w 0x2ec611c81a2975f 0x2b6e0848adb16a5 0x2ece2c988d312d9 0x624a5c58b1295))) (q (q (w 0x1da4009800d002e 0x103e207850e976b 0x17625dbc4d10c99 0x2ba25dcc25b04c6) (w 0x13c42884ae98bbe 0x3ac3bb4bbb884e 0x1ddc2288792977b 0x6542b88593139e)) (q (w 0x19f403181a0977f 0x2d825e0c0a30d7a 0xc8431c4b61855a 0xa3e0bb828e9787) (w 0x57c13b82531709 0x94e0b7816d02ba 0x14b41f3859710dd 0x253213bc0a30a5e)))) (q (q (q (w 0x196a4a6c6070726 0xe2a5c2c61509ba 0x281c2864bc58e16 0x137426f886e940f) (w 0xa944144bc78146 0x10c4215800c9053 0x28a63398a289793 0x18042aa882b1161)) (q (w 0x22c6051895c9057 0x275a3edc0a30fb5 0x28c33b495d8146 0x1e05180068cef) (w 0x1a1a33dc0a30cf5 0x28c33e46878146 0x1a0e05186828cfb 0x1b6a36cc0a30db1))) (q (q (w 0x28c36a46db8146 0x1a0605186808dab 0x88a368c0a30da1 0x28c4f142238146) (w 0x21be051886e93af 0x2a224f1c0a31459 0x28c3734a2d8146 0x3c605180f08dcf)) (q (w 0x2afa513c0a3144d 0x28c3ec4a898146 0x28e0518b7c8fb3 0x1e1255fc0130e75) (w 0x1b943934b7d85e2 0x27ae2ba89ea9797 0x71a5e6c6830db1 0x155a5e7c6830d9a))))) (q (q (q (q (w 0x2f4628e81d50aee 0x17ac2fb81cd05cd 0x1a2a5e9c64d1526 0x2f56037868b8cee) (w 0x2f5e0d086830d81 0x2f6636a86c9038d 0x151a5edc4df0cc1 0x182c23f4bdd8bca)) (q (w 0x6541634bdf8892 0x2f8e2fb864697c3 0x17ec2f885790aad 0x95c12a816297cb) (w 0x7460c381d097cf 0x2fa637087230965 0xb0c162802517ad 0x196c1ff85d497af))) (q (q (w 0xb042984beb8b72 0x218e33d886297db 0x45c00f82390fb1 0x2fbe093812d0592) (w 0xb0a111c223151d 0xbb447d4a8f8336 0x75c1ce855897e3 0x32c5d54bf38c0e)) (q (w 0x414177899097eb 0x2fde1a086709323 0x119a5a8c60916a1 0xddc0838bf9892a) (w 0x6ae17681aa97f7 0x15725fec4d10c9d 0x18245e84bff83aa 0x2c5e2ba8b169803)))) (q (q (q (w 0xe2a601c58d0b12 0x4a2602c7110e0a 0x1c642124c0781d6 0x2e1426f83e30e33) (w 0x16cc4cf88570bb2 0x162c5834c098afe 0x303601388d09817 0x10dc41c8b8508a6)) (q (w 0x2a32607c5b30afe 0x14442568c0f0916 0x107c26d83ff0a26 0x267c2ec865b0b32) (w 0x302c40d85b30c1e 0x15a41ec83d5079e 0x14e21eac7f10f82 0xf662c6858906ea))) (q (q (w 0x107c605c4910a25 0x166c4374c0f89b6 0x304e075887c9823 0x30561b287f10ffa) (w 0x1fc260bc6050ce1 0x1a1c5e24c198922 0x307630482ea9837 0x155a60fc9fb102d)) (q (w 0x16344e14c218c12 0x1fc24e1c6090b16 0x2ddc2994c239806 0x16241158c258a6a) (w 0x10fc2f44c278b1a 0x3d408286f29853 0x30b602b81729857 0xa7a617c05502e5)))))) (q (q (q (q (q (w 0x30c6118822b0af2 0x30ce1db84330541 0x30d6118822b053d 0x2b6a61bc0d706bd) (w 0x11ca56dc2ad05de 0x217c29a4c3990c6 0x16241198231100e 0x2edc40b4c3b8b1a)) (q (w 0x30fe3e98c3d863e 0x30c661a8c311385 0x16342c5860917fd 0x11bc2ef894897ff) (w 0x11e43fe8c31101e 0x4e223cc4db0706 0x310e0478c41892e 0x205c32685010c91))) (q (q (w 0x163c1aa8821062a 0x140626d827f0b12 0xecc3f883651825 0x1e0c61985030922) (w 0xb8417682f10fa6 0xb82281c2310456 0x140419b85030412 0x140618e8a8e8413)) (q (w 0x182c23c82090ff9 0x205c18f87d28413 0x5dc3c18bb7166a 0xc542f885890b1e) (w 0x15142368c0888f3 0x16cc41786610bba 0x30c4407827f0ace 0x9fc23c83588a07)))) (q (q (q (w 0x1ff413f850306aa 0xbc417044798c16 0x159c13f8c08951f 0x1f6259acc31101e) (w 0x1bcc164801b0482 0xbb405081430fa6 0x47c170817302de 0x159c4cf8b35022e)) (q (w 0x9fc2bf81770ed2 0x1e0c19d8c31101e 0x9fc1ad8337151e 0x16242c78c3c9813) (w 0xbb41704c3d862a 0x302461e87d3188b 0x182c3fe8479066e 0x25f423242098412))) (q (q (w 0xc5418f8c1e88f3 0x206a4bec5890b1e 0x1932104c2090c0a 0x1fc421b85331236) (w 0xc5418f897d102e 0x246e2c685890b1e 0x80416182a305c5 0xd5419b8535031a)) (q (w 0x16342c4891b1813 0x302248dc20904fe 0x302613f858d0b12 0x3ac3c1848f026d) (w 0xd94256845901be 0x14cc32682010406 0x25f440b87f10a6a 0x1ff46048315063e))))) (q (q (q (q (w 0x16342c4858f1236 0x2cec1ac41378412 0x162c2c789f28403 0xbac2fe8b968407) (w 0x30f41aa833709de 0x2f6248dc20904fe 0x267c08b89550b2e 0xd6c0bb8b350b66)) (q (w 0xcec5478783187a 0x78c13f857f0672 0xcdc618880f0ac6 0x27ce27a867092fb) (w 0x163c19b897d1036 0x2c4281497d8b16 0x193c339881b0542 0xc5418f881709a2))) (q (q (w 0x8c4115897d06aa 0x246c3fe827f0b12 0x4de1048137100e 0xb9a48dc2ad05c5) (w 0x1f4c10482ed055a 0x90c2964137826e 0xc545f84209847e 0x163c3018b5a92fb)) (q (w 0xa9c4ae4b358b16 0x1a1c3854b3b854a 0x30262778bde96b7 0x307e18c832110dd) (w 0x201a61ec3310fa5 0x1a2c0364c47832a 0x312611f835a8d17 0x8c41158137053d)))) (q (q (q (w 0x312e07986f2826f 0x18d2626c6bd0da9 0x291c627c611095e 0x1c6c37b86e318a3) (w 0xa41ef8ab5084a 0x15fc296852b0bb6 0x30c4407851904fe 0x157c2bd88070b26)) (q (w 0xa8414f88170162 0x4dc118822b0ce6 0x162c19b8b068def 0xc7c47d87d2956b) (w 0x2ad413f8355062a 0x4dc61a820b040a 0xc5432442058dee 0x9fc2c4858f06aa))) (q (q (w 0x81440b86f7156a 0x19262f882d2840b 0x16242c782ad187d 0x26641aa82e7062a) (w 0x4dc13f8c350416 0xc5456046f78c16 0x2c1e07288629583 0x2c410589990a05)) (q (w 0x8c411582a1053e 0x1ff4102881b026e 0x7e40f041378dee 0x7d429a41f980a2) (w 0x4dc2c6858903f6 0x816302866683eb 0x12440c083831865 0x8c40fc81bf0456))))))))) (q (q (q (q (q (q (q (q (w 0x30c4407813703f6 0x82e61a81f5100e 0x125c3fe8c130f05 0x140e3f883650916) (w 0x8c411581e3053d 0x199c0fa87c08ccf 0xeda333c80703eb 0xa8414f843303f6)) (q (w 0xe0c11881f90456 0x6fc618880f0302 0x7ec14f46f7826e 0x7ee09b82310456) (w 0x140c01c876f0fa5 0xa7c21983b30702 0x6041c181fb0542 0xf3c11581f5100e))) (q (q (w 0x8c409b81f9037e 0x1bdc1058c31101e 0x16dc43741378cce 0x7e6307863683eb) (w 0x1b320fdc26110dd 0x634164420b8d06 0xa8619b8b1e853f 0x21ba1c0c0eb1151)) (q (w 0x25c2281c5970b2a 0x63429c466786ca 0x1dbe01b81b88def 0x304e06480a10de5) (w 0x7ba618c4af1521 0xa240f94c338a86 0x11b45bc4c358322 0x1a1a61fc5190f1a)))) (q (q (q (w 0x1a403180c51826 0x4a2609c13700ba 0x14ba629c11501c6 0x60262ac19706d2) (w 0xf1a62bc1c5070e 0xcc44fd4c5989be 0xe043f84c5b8fa6 0x6e429c83d906ca)) (q (w 0x2edc18a83310fa6 0x16342c4858f0456 0xce453f43d98f06 0x109438d86d118bb) (w 0x1e242cb83fd0386 0xf8c1ec88070f56 0x15fc2d9899f1092 0x28143e082950ae6))) (q (q (w 0x5dc3b48433026e 0x1345b943d98f06 0x19f4609811703e2 0x317e2bf8711078e) (w 0x31862ca89c90bb5 0x28437980c918be 0x1fc406284df09ba 0x122c24883ad0ffa)) (q (w 0x10cc09b84db0a1a 0xeb63c1857314de 0x65429180051461 0x1b240f881f30396) (w 0x115c29481ec9463 0x28c403181250396 0x30f221cc6c90872 0x1fc41b589fb0f6a))))) (q (q (q (q (w 0x185432f834f0872 0x1b6c36a886f0dfe 0x165c2ca85bb0b72 0x15fc2c785db0bb2) (w 0x294c14a8a6f0b12 0x1b6a21cc5730f06 0x30d40f8865b04c6 0x1c843718c130c2a)) (q (w 0x28142bf84250e36 0x5dc3b48433026e 0x122c49d4a3194a6 0xff4574846e9277) (w 0x1fc43c98c5a95d3 0x28c42ca89c907be 0xeb421cc43915d2 0x16242c78575100e))) (q (q (w 0x4dc50282950ae6 0x10cc49d87fd101e 0x1e0c26881770ed2 0x16242c78438875b) (w 0x24ec3fe82950ae6 0x13440bb87690866 0xcc45db44398f06 0x16242c78c271463)) (q (w 0x317c6098c52984f 0x1fc4630857f078e 0x137c26e850d0922 0x201c537843909b6) (w 0x24ec3fe83ad184e 0x4dc2198a0507b2 0x1da43e082950ae6 0xeb63c184d102ee)))) (q (q (q (w 0xf662c4858f1461 0xc542c4858f176d 0xa541d6843986b6 0x126c41043ad8f82) (w 0xd3c2dd89e510de 0x176c5f586350632 0x15fc2c9896d0bae 0x308a518c60f11e6)) (q (w 0x18dc1f483c7095e 0xd3c2dc86db0c72 0x294c410865b0676 0x201c30788f30afe) (w 0x304e2b982951462 0x1ff44f5c60713d5 0x19641aa8319178e 0x176c2ec85990b76))) (q (q (w 0x23cc14a857f0b16 0x216a611c5730c1e 0x18d41a785d18ba2 0x107c28884ad107a) (w 0x183c60984db1846 0x15cc14a8a31100e 0xcdc60583d49827 0x212458f84db083e)) (q (w 0x304c40785b31292 0x1f0414a85731462 0x306428a4a318c1e 0x279443784ad095e) (w 0x176c5f58635083e 0x1f042b9857f0b26 0x3340934c0b8c1e 0x278e2bf89e301a2)))))) (q (q (q (q (q (w 0x18242f484350bfd 0x16342c7880f0e26 0x212460783d48e27 0x278c38985b31292) (w 0x1f4c36d82ad1816 0x297c18f83370676 0x23cc518835b06b2 0xeb440b86750c1e)) (q (w 0x1e0c328857f052a 0x1ac21243ad8f82 0xffc2dc85d887ab 0x278e219850c8e27) (w 0xf643e94a318922 0x303e07488d09817 0x162c2c7834913e5 0x306640d8c138c0a))) (q (q (w 0x163c4f943ad875a 0x206c30283370b16 0x184424d863493e7 0x208c08f88389847) (w 0x45408b8686984f 0x184c18d8636986b 0x203c2bc89c2987b 0x176462fc5b318b7)) (q (w 0xe0c5ff4c63875a 0x2524632c46f101e 0x319e1d68615087a 0x316a634c57f0e31) (w 0x31a4635c3e3133e 0xeb40bb8c6315d2 0x201a634c78318ce 0x203c2ca860917a2)))) (q (q (q (w 0x90c2d985b910de 0x15fc2c585db0bb2 0xc746054c6d875a 0x31bc635886e98df) (w 0x31a41ad8c6d15d2 0xcec1d6857f18ce 0x270c4074c678672 0x31a62af85671387)) (q (w 0x2ad2633c3ad18ce 0x319c40d8ab58ce6 0x209c2d98c6498cf 0x319c60c83ad0cc2) (w 0x10cc0634c67902e 0x284379807f0126 0x5bc0b987690286 0x13bc1d6813702ee))) (q (q (w 0xf8c2d141378f06 0x205c09b843898d7 0x31a41d64137866e 0x31a618a8bb68873) (w 0x16242c78c6d86aa 0x205c63387fd026e 0x45c5ec854698cf 0x16cc4a488570bba)) (q (w 0x15fc19c8c5b18e3 0x10e43c183ad03c6 0x31d655a881b18e7 0x294c4138c7118c9) (w 0xeb421c81e30afe 0xa1c63a8c190f06 0x207a21cc8170522 0x24e45e04c6585da))))) (q (q (q (q (w 0xb240108041054e 0xe04093812d058a 0x1fc43c1857f01d6 0x13bc63287d312f6) (w 0x206c30583390daa 0xcdc1a8834d156a 0xa1c14883ad0afe 0xeb462f86609273)) (q (w 0x2ad63398b3492f7 0x2ad440d893912f5 0x25ee11d886e9273 0x319c21c89390ff9) (w 0x23cc6394439902e 0x10e44f9860f0676 0x27ce4108c189273 0x316a49cc4391272))) (q (q (w 0x206c30783ad1292 0x1ff430583370406 0x10e2101c4391272 0x14e2101c20313e6) (w 0xd5221cc80710be 0x203a49cc3210522 0x162c2af856715fa 0xd9443e49f38b1a)) (q (w 0x2cd60758c0a95fb 0x2f063728727096d 0x80c2bf8c5f89be 0x163c339820498cf) (w 0xf9463342058b16 0x1e0c59a887d1072 0x205c102881b09ba 0x1762633c20309b6)))) (q (q (q (w 0x15fc1a88be907c2 0xf841f485d498e3 0x31c41ad8291178e 0x15fc32c833b0672) (w 0x31c610184dd09be 0x107c639c4910a19 0x80c26d83510bb2 0xfc3d24c758992)) (q (w 0x39c070867d18ef 0x15fc3d48bef01be 0x13242c4864d062a 0xa4436a8c0b0b1e) (w 0xcec19c8c7506b6 0x206c3c1857f0cb2 0xc5410184db040a 0x163c26485890c9a))) (q (q (w 0x185c152813e9817 0x1ea63d48c76827f 0x19f4358813f0da9 0x37c07380e10f52) (w 0xc5410184dd0afe 0x163c26485890c9a 0x4fe3c183d90fa6 0xb142f0882f18b5)) (q (w 0xa1c1ec87d3027e 0xc5460583550522 0x319c3f884c90c9a 0x16242c782051036) (w 0x205c10184db075a 0x8161f28bc0827f 0xe023d4c351026d 0xfa41f285db06a6))))))) (q (q (q (q (q (q (w 0xa1c36c4c0b87c2 0x16e43898a7f0522 0x12dc39187290dc2 0x80c250857f1816) (w 0x1e0c1ec87d3166a 0xf7c4374713902e 0xc5c2dd85b918c6 0xb1432e8c6f06a6)) (q (w 0x115422c85e70bbe 0x15fc1ec87d30e26 0x1ea459a82030942 0x1e0c40b8ab51036) (w 0xb2401487d887b3 0xd3414887d31152 0xcdc09b833b18ca 0x2ad440d83ad0afe))) (q (q (w 0x182c3c18817166a 0x4dc6348356826f 0x4b402085890b1e 0x1e0c40b8b35024e) (w 0x4de09f87fd07b2 0x1fc41ecc4871265 0x136c09f87fd026e 0x162429c41378406)) (q (w 0x27cc60a413f8b1a 0x30ec60185330fa6 0x159c2b6880f100e 0x162409b84878abe) (w 0x4de1d687830b1a 0xe0c1c38bff101d 0x38c0748b730d0e 0x177e1d68783023e)))) (q (q (q (w 0x12b4389c4330a21 0x23e41e385df1072 0x19d430784df09ba 0x5dc3b48c131036) (w 0x18ac10184db0afe 0x1ff421b81370f06 0x164c1b284388bbf 0x8c424d8c231522)) (q (w 0xeb42c685890466 0x14c2118c1370406 0xf1c22886c3033e 0x183c26f88f30c6a) (w 0x80c1d681e30afe 0x4dc2c9878301d2 0x201c4d382311832 0x1f4c1d680df16c6))) (q (q (w 0x137c40d4439826e 0x8433e87111826 0x4b42588115022e 0x10e443e8839024e) (w 0x80c2bf82310bbe 0x1f4c09b87830ffa 0x201c0c68bb28463 0x2d845b182d7062a)) (q (w 0x4dc1d682ed055a 0x14c61f085da8873 0x1f4c3f8810f0871 0x16645f442318462) (w 0x137421cc83d0c6e 0x304c40d860f09be 0x1ff4101857f0bbe 0x177e1188137063e))))) (q (q (q (q (w 0x18dc014859b0341 0x17523d4c2c912da 0x201e2cc863507c2 0x24ce09b8c711079) (w 0x3ac4998c171035 0xd5c1438bef066e 0x162c2c7831f06b6 0x1ff410184db0afe)) (q (w 0x177c11881370f06 0x206c150880e8463 0x182c6098b5118ca 0x4dc1d682ed055a) (w 0x164c2ea42a18462 0x206e245850e8bbf 0xc7c33a883d095a 0x8c4315820309b6))) (q (q (w 0x4dc32882a10fa6 0xce436c41379832 0x121c09b42038676 0xeb43c1858d0b12) (w 0x2d0c6158134826f 0x8c609b82ef092e 0xa862d98965105d 0x23e21d6c78d16e5)) (q (w 0x125c09b4487886e 0x1744d681328f07 0x163c17581bf03e2 0xad414a81370b1a) (w 0x24ce079813691f3 0x7c40c9818f12b9 0x4ca4d6c57f03e6 0x203c4d6805d1266)))) (q (q (q (w 0x4dc06488f90c12 0x4da47cc2950fa6 0x4fc62349f381fe 0x174017803103e6) (w 0x23e437989f30266 0x1f043e982950f06 0x2eda09fc13705e2 0x14c0b5813302a2)) (q (w 0x18240ef855d00ae 0x16342c4858b0b1e 0x2ba45e54057826e 0x20e450384db096e) (w 0x107c2bf87f1086e 0x2c6409b810301be 0x267c5c285d907c6 0x1e0c02b880f0b66))) (q (q (w 0xa5419b8339027e 0xbc43e08231102e 0x1f0414a8c6d026e 0x4dc2c4858f05e2) (w 0x312c09a4057902e 0x4fe09b8783005a 0x4dc09f87831685 0x1234604405780ae)) (q (w 0x27cc57f413f826e 0x162e09b848d0de6 0xcdc2778c2d1719 0x4fc2c58c6d026e) (w 0x163c17887c1052a 0x215209fc1370b12 0x4d456986f301b2 0x123409f8139005a)))))) (q (q (q (q (q (w 0x15c3fe81370c16 0x2740b14057902e 0x6fc60e880e827f 0xcdc19c81f1135a) (w 0x22f43b4458986aa 0x4cc02e85890526 0x1bcc06482b51266 0x4dc11887d3063e)) (q (w 0x63c3ed45898f82 0x4fa2c5c57f0592 0x162c06f813300e2 0xf3c11583550676) (w 0x4fe01f84ad026e 0x1da406f80710265 0xa2412e82930fb6 0x15fc2c4803f027e))) (q (q (w 0x1f4c18f883d0c1e 0xbc43e087830462 0x12b43c1802b026e 0x8c43e9831f107a) (w 0x9742c54071826e 0x162406f803f027e 0x1f043c1802d026a 0x4dc038883d0c1e)) (q (w 0x18ac19a87d3063e 0x15c118822b0466 0x1dc49986f2827f 0x1e0c09c802d026a) (w 0xcd409b8071027e 0x8ac11980570c56 0x10141e340578462 0x4de086892c80e3)))) (q (q (q (w 0x119a09fc1bf0a95 0x184c4b6422b8996 0x15c60c42318daa 0x15a119c57300af) (w 0x8cc3e089c30ace 0x151a02bc0570abe 0x16cc4a482338bba 0x9841338546866b)) (q (w 0x15fe1518a80879f 0x176a2c4c48f0269 0x10145d4458b8486 0x163e20285d88b1b) (w 0x19ec3818b910716 0x208c2378115022e 0x2d2c2ed46f3886e 0x12dc31585930cea))) (q (q (w 0x128426f86e10e46 0x1d2414a86f309b6 0x3e457287370e9e 0x11541f284ad0216) (w 0x10dc06f845706d2 0x1c340c886d88ed3 0x18c08b81288f07 0x1f4e02681f08f83)) (q (w 0x1da23f8c38b008a 0x1fc423947698a7a 0x1b8c1e38703186a 0x164c2eb84090ffb) (w 0x211437987410942 0x2b9439b874f052a 0xf94256810b01f2 0x37c22b836908aa))))) (q (q (q (q (w 0xff42c7480f886e 0x10241ff85d8902f 0x24b625087fd11f3 0xb3429e880f0ed1) (w 0x42c07c873c859b 0x16ec37342cd859a 0x1e1c52988210cc2 0x1da61aa89e90de6)) (q (w 0x216c18c85bb178d 0x1ff43918787096e 0x1da425088f90dc2 0x10dc22a845707ca) (w 0x1da614a835513d2 0xa541aa82091692 0x10dc22b8369066e 0x203e0bb899c8ffb))) (q (q (w 0x1dcc40780a10eb1 0x2843b14933866e 0x1ff41ac877d02ee 0xcdc28b8933052a) (w 0x77c175805b0aba 0x14f415c82cd072e 0xb3606f82ad0c12 0x1a1c239870b0fe1)) (q (w 0xb623fec0630242 0xbac19b8355062a 0x7c40f981bf031a 0x23e43fe82ad0c12) (w 0x29bc3fec0e30de6 0x24ce14a853d086e 0x11bc4d6c04b17e9 0x2f1a4e1c4371046)))) (q (q (q (w 0x17642eb89c90b2e 0x27a419c833b0cb2 0x1fc40658b7293e7 0x1c44351870501de) (w 0x23e426e86a3878e 0x7ca503c9e91386 0x308a540c01d032e 0x2b5c35187850b26)) (q (w 0x281c26d88f90f0e 0x24cc6308a811386 0x14f415c829513d2 0x112c34446a38c12) (w 0x1cec04b80170286 0x281406280c7014e 0x1a1c3ac803f0866 0x13744f983c7101e))) (q (q (w 0x23e463087bf0f8a 0x2e02499c0570de6 0x2b5c3e185931846 0x136c47c89330ca2) (w 0x24ce3df8c610de6 0x50c313833f0625 0x1cec1938235002e 0xab405080a5014e)) (q (w 0x25c55ac0570f16 0x31c50280c5012a 0xa64569c7590866 0x3a4071893315ff) (w 0x182429e86a30ee6 0xa5407487fc8d47 0x10dc35187bb0efa 0x24b437946a38a7a)))))))) (q (q (q (q (q (q (q (w 0x10dc22a845707ca 0x16ec18347fd93d2 0x34430a8b850bd2 0x1c2c33d86e30d9e) (w 0xc1e02587f10e06 0x27a41838ae90b1d 0x13d4514430788de 0x1b8c25787850b1f)) (q (w 0x1e1c40b87f10e06 0xf94411846f060e 0xda43fe89e908aa 0x1da240bc43708ae) (w 0x1ff43c389f31272 0x1b8439184b706d2 0xf9414a89e911f2 0x10dc22a84a108ae))) (q (q (w 0x1da432884e28ed3 0x128447c86e50e66 0xf9414a89e9102e 0x1da621b845708aa) (w 0x23e440bcc0508e5 0x1bcc00281150942 0xda422a83e51266 0x2bfc3df843708ae)) (q (w 0x24b615c87690ee6 0x1ff4034802903e5 0x24b43dd877d052a 0x14f421b86a308ae) (w 0x100c23946a38c12 0x1a8a499c823125b 0x1ff43be42cd859a 0xa540f880210ed2)))) (q (q (q (w 0x77c572843708ae 0x182415682e7037e 0x1a8c06f853d0572 0x22bc40542cd859a) (w 0x1da4404864d108a 0xd542eb85910c66 0x1154256853d052a 0x2d6c5c846a3886e)) (q (w 0x47c0f88473009a 0x10dc09280e901c6 0x13444228786915f 0x164c5408785140e) (w 0xd6415c88af0efa 0xf8c14a8355062a 0x17642eb83150d46 0x14f415c829506aa))) (q (q (w 0x1dcc4078ad28d47 0xab417583370d46 0x15442a6854f0b62 0x27622a6c575059a) (w 0x8fc36c454f8ce6 0x7cc341826105f2 0x45c1ac835b03e2 0x68a351c11f0242)) (q (w 0x7c40f681251892 0x24e65428452915f 0x21242eb83e30f2a 0x1a1c36088af0a86) (w 0x11cc47c83870d06 0x3a421b86a31046 0x27ce14a89e901c6 0x30d4343838708e5))))) (q (q (q (q (w 0x27bc2cc85da940f 0xdb424d8a9093df 0x2dca540c6ff078e 0x7141c381f10082) (w 0x15413981e0838b 0x2d241a48a9182e6 0x2bfe1018bda95a7 0x1b7c18082fb06a9)) (q (w 0x114c3ca852a966b 0x100c251871106ce 0x10dc351882308e6 0x17a42c380e301d2) (w 0x281c341867d166a 0x71407180e9086e 0x18bc5794b4b8a32 0x2cd4192819f0bd2))) (q (q (w 0xbe410486c10dd6 0x1e341ac835b0d06 0x204a317c519023e 0x1292375c8111612) (w 0x29542294305860a 0x1b5c2f44a5586ce 0x25525adc5870442 0x1c4446381e50812)) (q (w 0x28dc22884af0a5e 0xa0414484370db2 0x3a433e86830a32 0x10dc0038b5b01c6) (w 0x2f2e28c80e301d2 0x1c441ab811f1265 0xc642f484af0602 0x19f436c8613146e)))) (q (q (q (w 0x38c07484370d06 0x1bfc1b68ba49267 0x12dc24f85e8974b 0x281c341872b166a) (w 0x28ac0f3895497df 0x1c8c3708bff8b06 0x11cc2508403096e 0x2fbc08a8c531046)) (q (w 0xda422a83e50572 0x315c28c843708ae 0x231c1c28a4297df 0x17a42c383c71487) (w 0x10dc5038683166a 0x21bc2d08af29807 0x22c2604c1c303ce 0x302e4aa81ed0322))) (q (q (w 0x302c0f38a2b1811 0x146430785e90552 0x1cbc5ff86e29813 0x11cc2018c0909c6) (w 0x300c08a8c531046 0x315c28c8437095e 0xf9415c8bef17ff 0x10dc22b836908aa)) (q (w 0x2b4e27a8ad297df 0xeb2601c40510a5 0x5dc03743ad870e 0x2d6c52187109813) (w 0x290e21b80070cfa 0x115c1b48bef0ff9 0x2841cf4bef886e 0x304e1d980c5082e)))))) (q (q (q (q (q (w 0x12da5f7c29517dd 0x11bc61a84a10e56 0x115422b83e508e6 0xf0425b4c15886e) (w 0x12dc1e0838a982f 0x307618085e89833 0x1c2c3958c191829 0xf940948117186a)) (q (w 0x306621b845508ae 0x9ec2a98b4912b5 0x153416683b3018a 0x79c60542cd855a) (w 0xe2c27182211456 0x100c38087170dc2 0x12dc5ff87fc8a9b 0x11541f2854d0e46))) (q (q (w 0x128421b845706d2 0x11cc094829500c6 0x2e142c98bc08a9b 0x1eac2d9899f070a) (w 0x154c56987c48aa7 0x1efc22a83e50a7a 0x2fbc156843708ae 0x4a4022838a8aa7)) (q (w 0x1c4461a870508e6 0x1bcc25088f9078e 0xda422a83e50aa6 0x2fbc3df843708ae) (w 0x2b4c45587c48aa7 0x4b452183510936 0x15f4609805d18a6 0x11a429e8519075a)))) (q (q (q (w 0x11541f283650a3e 0x115c219827f06d2 0x1bce14c8759086e 0x45c1a9867d0461) (w 0x314c094812d1832 0x1bcc3de82cd00ba 0xa4414387590866 0x4742a9827f0532)) (q (w 0xda41b2851f0572 0xab421b84570f7e 0xa545a5423197de 0x1f4a166c2310572) (w 0x30d4343847300c6 0x11cc20187f08aa7 0x1a8a379c4371046 0x19ec36381cb043e))) (q (q (w 0x1bcc090811703e2 0x3a421b85530e16 0x16145ad46f381c6 0x148c18c86368e2f) (w 0x24cc36a81ef0bba 0x1c36387170396 0x48408b867d0cf6 0xa2407180e9086e)) (q (w 0x12bc51b45238502 0x2a1a3e9c7110daa 0xa5435147fd895e 0x1bce14a86f2950f) (w 0x1a8a166c231059a 0x45c29180070e2e 0x269c07180e9086e 0x185436f85e88a47))))) (q (q (q (q (w 0x2b4c61f87c514a6 0x19ec3418a430d8e 0x146452a853d022e 0x1f4c3e14a43886e) (w 0x1b7c5148219043a 0x128c26e85e90f8a 0xe1c1e3867d0d06 0x208c23984db070a)) (q (w 0x14645038a551486 0x29d2514c7bf086e 0x58a521c33109a2 0x1cec049800d099e) (w 0x5bc0538143028e 0x2dc27a875902e6 0x80c0ef82650f8a 0xc8417586d90122))) (q (q (w 0xd6c19b831505f2 0x15c30487bf06b2 0x10cc5028ac684cb 0xd245a4816f03be) (w 0x1f143ac84f514eb 0x101420388530172 0x10dc2378bc507fa 0xa1c3e944078f7a)) (q (w 0x29d43ac47d38f7e 0x102c26f80b90f8a 0x101c26d87d307fe 0x99413f895f0122) (w 0x1a5452187c3134e 0x45c61a867d0d06 0x37c28f811f0242 0x38c1568a290f7a)))) (q (q (q (w 0xb3415c823101d2 0x176c61187188173 0x168431b44078b26 0x101e3df84068d2b) (w 0x374053844b002d 0x1cec0a18b6b02da 0x10cc203827f140a 0x11409581770eb2)) (q (w 0x1f0c4d38c1b007e 0x11cc26d84031486 0x10dc51480b91046 0x3a406f851f0572) (w 0xb34156823101c6 0xc1436f40b980ae 0xc0436f42318bc2 0x7cc12d81ca859b))) (q (q (w 0x100c370430183de 0x128425b8c150e46 0x10dc22a845707ca 0x1a1c0318128860b) (w 0x1340f74407986a 0x45c03184730897 0x68c10c86de8e33 0x257e08a8a848fa7)) (q (w 0x196a514c3e5022e 0x7ca53ac64d0c1a 0x2d2e0148ac7852a 0x184c31b4b6b8042) (w 0x115c5b58a28978b 0x208c21b845517df 0x7c410b81ca97ff 0x27cc1808bb10346))))))) (q (q (q (q (q (q (w 0x19ec34186c70d82 0x2ffc074812113e7 0x45c08a80b90572 0x2e45f74bff9046) (w 0x17525f7c43708aa 0x160c37c871d084a 0x1ac468836d0b02 0x11cc094840300d2)) (q (w 0x115c25083e517de 0x2ffc05c843708aa 0x3a407189f28e3b 0x1c7409082b9022e) (w 0x2ec438c49f38172 0x2fbe36185530d0e 0x1afc00381a30e31 0x1972605c21b0e2e))) (q (q (w 0x7bc609c6170a86 0x1b045d88a2d06a2 0x8fc32b83549833 0x2cd42a081a30bd2) (w 0x1b0460c81f103e6 0x306620186831836 0x30641c382950fe1 0x1c2c23984030256)) (q (w 0x28ba60ccc0b17de 0x185c53f83570a7e 0x28be1448a2d0406 0x2cd432b85410bd1) (w 0x1b045178359115e 0x18c09286831836 0xef454048af9832 0x100c4574a2f89c6)))) (q (q (q (w 0x3a40718c0b08e6 0x100c6058a2f086e 0x38c5f7873908e6 0x2ffc457c43701d2) (w 0xae405c871d13e6 0x7bc5d881f08e3b 0x28be1f28a8493e7 0x285405088db0025)) (q (w 0x236e02b875915ca 0x58c0a18097157d 0x13a427988db02be 0x236e02b87590866) (w 0x2840b6814f017d 0x28563ac8ae5142a 0x25c11a8ab50f41 0x57c0b181b3028a))) (q (q (w 0x236c50a87a185b2 0x4b40bb87590866 0xcc4514801b0042 0x12b43dd878b0f86) (w 0x21ba46dc057055a 0x2084202826711e6 0x236c30784af10a6 0xf943df80b914a6)) (q (w 0x10dc237845508ae 0x1cea46dc71d1046 0x50c572832715f2 0x2b4c0b781df03b6) (w 0x1f141a48b4909ea 0x2e43dd878b11b6 0x236e02b871d055a 0x2a1255fc0211509))))) (q (q (q (q (w 0x115422b83e50172 0x2be608b8115086e 0x15c156878b0f41 0xc9c1a2898e8f43) (w 0x1d642198a150f42 0x6c010812d02ee 0x2e43dd878b15f2 0x10dc22a84ad08ae)) (q (w 0x15c38e88db09b6 0x100c01088d0942b 0x4b257cc4730252 0x285457c4bef8042) (w 0x1efc05c88db0942 0x10dc22a845707ca 0x128457c48db8e3a 0x115422b83e51046))) (q (q (w 0x284c3e24a15886e 0x306c29e8ad317ff 0xdb41dd83df07ce 0x10dc23786ff055a) (w 0x127c4a48c1a9817 0x214a60cc4b70782 0x1efc21b8c190b1a 0x9fc168873a8b1b)) (q (w 0x9940a1882b05a3 0x5bc3e1851d0aea 0x13d42c78ad303be 0x16343e283491692) (w 0x1a4c15686830f76 0x10dc23783830cee 0x1f0c2c78bfe8b1b 0x12c41f083e91836)))) (q (q (q (w 0x10dc237858d0776 0x37c21b8c0b08a6 0x1e8404e458d8e56 0xb640b181b70366) (w 0x1f0c26887a18662 0xf741f384e311da 0x136c15683bb077a 0x1eec2288a851057)) (q (w 0x24d25ffc73901be 0x77c132814305a2 0x2d24569816f02e6 0xfec26f87c50692) (w 0x1cac3df8a81096e 0x1f0a132c49b09b6 0x9941ee84b10f42 0x136c5ff8453095a))) (q (q (w 0x37c3dd84370b1a 0x19dc34982ad0d06 0x45c08f8121186a 0x236c07180e90172) (w 0x76c35541218e3a 0x1564299853705ee 0x182428e85750556 0x128c28d87bd0bd2)) (q (w 0x2a0446886f5070e 0x1efc21b836d150a 0x100c1c187bb0f16 0x99615c805706ca) (w 0x8d455a814b0e75 0x1d640ed8251036e 0x5dc2ac85330a6e 0x4ac304851d0aea)))))) (q (q (q (q (q (w 0x281c01f80450f7a 0x20ac39787390cf6 0x11cc1c184db0f16 0x99402b83dd06ca) (w 0x10dc23988230f76 0x99614c85da8297 0x37c05c84510295 0x48446d80e301d2)) (q (w 0x19d4288414b8e3a 0x19443ac82d18866 0x18ac09584e302ee 0x1ccc34384b7008a) (w 0x1b8437283c70e46 0x11cc20184db0f7e 0x107217bc49b095a 0x16c405480130856))) (q (q (w 0x2742ea873b046a 0x58c0a38143028a 0x288c0db81b302be 0xf841f487c30662) (w 0x12b417b83dd0962 0x1eec3c5814b08a6 0x38c07480df0172 0xe0c41184db11b6)) (q (w 0x1c7421b812108e6 0x150c473409d80ae 0x294c51686df170a 0x21343eb40b9878a) (w 0xc744ae890e8243 0x4840ca82c9054a 0x14642f482a30172 0xf041e2849f1836)))) (q (q (q (w 0xb2205cc683096e 0x52e5de81950c66 0x52c3e888c70ed1 0x45c08e80b9095e) (w 0x1cac22a845707ca 0x45421b846f080e 0x181440940b99046 0x28a217bc2e70c12)) (q (w 0x115422b88230172 0x163c3eb40b9886e 0x2e22c6c7d5080f 0x2e621b845716d6) (w 0x3ac07487d1150d 0x208c08a82f50172 0x12da05cc11d013a 0x101443743c5878a))) (q (q (w 0x21ba349c85314a2 0x1f4418246ab870a 0x2ef42c083048e3b 0x257c57c471d8e3a) (w 0x30523b4c7c10fa2 0xa9c2f447a188da 0x285455f85870b0a 0x1da43d0882b8252)) (q (w 0xf9425087c10e3a 0x1c7621b845508ae 0x784219808113ed 0x15449a8ad10ea2) (w 0xad4338817304ea 0x18141a4884b0bee 0xfec26f87d70242 0x1f4426d8c35078e))))) (q (q (q (w 0xd94250814b0a9a 0x10dc22a845707ca 0x27405c82f50e3a 0x1f044af414b823a) (w 0x12843e087691056 0x10dc22a845707ca 0x30d462c858c8a9b 0x52c2a6471d8fa2)) (q (w 0x2a1a0a5c0b9013a 0x153607587d101c6 0x154a3b4c4dd0b19 0x1f442a9c3c7052a) (w 0x146437947698ed2 0x11cc201876914aa 0x3ac07184370a9a 0x148c5e586a28a9b))) (q (w 0x269c07180eb022e 0x1a8e34186de8a47 0x148429485e90e32 0x128c6118453146e) (w 0x100c2a984370936 0x15344d3852308e6 0x3ac3e880e3086e 0xa47))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(21,990910677895028869),(22,118759605084293),(43,235),(56,15053043121985788936263),(68,828755250437587089),(78,6678478016600699740185),(79,5476443726140886613743508215889926),(81,1842018980395655174),(86,13893091503),(87,120406859186310),(92,50778721769967956357619737),(120,3099287203109908037636),(144,828761299429081140),(155,1031445275444158597),(157,959367887042322580),(159,752161617890566214),(164,1126021967399051411),(165,415979288481314050060102828036),(186,486445941139071012),(189,140752254050512),(190,127008962699433),(191,137451705696443),(192,56631627399206),(193,1071984270167023791),(207,10773132750418941878276),(208,10773348923201055662084),(209,10773348927599370608644),(213,959366238378991749),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(226,31435871731119442756968455),(227,1324083581899038726),(228,1324114368224616454),(229,1324114368627269638),(232,8634116660276118233255),(240,1035923583082487942),(250,274854729056008854737420501036),(252,69827377856572),(253,262470492037476331143924383783),(256,1107983376008478752),(257,1819524075560099884),(258,4575269962973801201733),(260,468429893160902701),(261,162179173105668),(262,70124745022643199228035236),(273,4649056922773817245740),(277,118761551593620),(280,1000283964893958988116212998162),(281,554003234286264358),(297,8634076146570498359444),(302,69827176046639),(306,59380607877137),(312,135252279730351),(315,2150192940044241336510272697122852),(318,1071953480082833553),(327,32988368936977),(331,468396903651024913),(335,90713736257556),(336,572014334193483838),(341,1842004136921817106),(358,1819488887564034066),(360,1144052858717175953),(368,12752191654),(372,101167217877125),(379,828760199112147046),(384,88859885123832280323784710),(386,307041169782267329751430627332),(387,11601829023916354619596714968864118572356066271236),(389,1135011022027194523),(391,1108009767241474203),(392,68727664451629),(403,1053946228801650850),(405,1139539361270186146),(410,572014334193680422),(416,1148546560659128482),(417,1148555356550946997),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(441,972890232742617221),(448,382843355748802585),(463,1035945575865442438),(470,463926292795531271),(482,1567320847227265100),(483,1837526928123871308),(485,923326993851793540),(487,468430992672546863),(488,932334193106534532),(489,77380661434355422365843618),(490,101552757571491346751102985),(491,986377388634980484),(492,14899929301),(493,119860593524899),(501,9445872495206566863053),(506,108313439240333),(507,130307430121613),(515,139100301541428),(519,140752254075087),(540,314474553411832532015380021308),(549,3837242545447534395399),(550,981902380739747986),(572,544758000333760900843413717028),(574,122060287959238),(577,14497276111),(579,563017029469773901),(592,52232909922324),(610,16980336855),(640,55528894382125),(641,32947139749155317058322478),(653,213861857525859),(657,29909739525851990048038709678418599940),(664,486445940602413104),(679,1148557009710989502),(685,1071984270166769830),(703,135252681318439),(708,118209849270420),(709,468418345805676589),(710,98964503232564),(711,2089213),(721,13429788191944442740780),(726,130307430383788),(727,138554371571884),(739,139654017630414),(740,139654017630382),(741,16040902799),(742,139654017433774),(744,572025879468318782),(751,563010433540989008),(781,15053110685878018850874),(786,1148555905367113890),(788,1144052860663316666),(791,1159778963441930563139139264268357170305843204),(804,1112492474403037348),(819,972894627433259077),(820,139102651064468),(822,1153061708313116862),(823,8412706192894945697940),(827,213856219611140),(828,16913375373),(829,216055242866692),(830,218254266122244),(831,14899724475),(832,1751958533056086060),(833,222652312633348),(834,3318039),(835,224851335888900),(836,945855437886095507),(837,885524789128048197636),(839,3318025),(840,3350793),(841,2576175533086661006099687254900780),(842,563017030409093165),(843,3318029),(844,3318031),(846,3252501),(848,3318037),(849,2140056527769685770244),(851,3252503),(853,2150190460839210870385627984412716),(854,3186971),(855,3219739),(858,3318049),(859,3350817),(861,3219749),(862,3252517),(863,3285285),(865,3350821),(866,3186983),(868,3252519),(869,3285287),(871,3350823),(872,1769972931565568044),(873,1787960941393371154),(874,1783483730447679532),(875,1801471740275482642),(876,1819512527466643500),(877,1842030525603495980),(878,1769946542883889170),(879,1819486138784964626),(880,1751958535203831884),(881,1769972933713313868),(882,1806001730732277836),(883,37480611392548597437677612),(884,3219773),(885,9445768893167844687974),(886,3187007),(888,3350847),(891,1062975421309026341),(892,3252549),(893,3285317),(894,3318085),(896,3187015),(898,3252551),(899,3285319),(900,3318087),(902,1824016129241759820),(903,218259904036963),(904,1783483732595425356),(905,140752388325521),(906,222108194734179),(907,1801498680323637266),(910,29910145159187271452707580688854081540),(911,3318097),(916,3318109),(918,3318111),(922,815235655193903188),(923,80273342496875),(925,756685010740740136),(926,1026900988382969956),(927,954843394345042004),(928,1134987379439861884),(932,1143994578694602878),(933,963850593599782998),(934,1035908187637710950),(935,684627416702812184),(936,810728206269186100),(938,125908376821907),(939,1053969319149895852),(942,54429382639636),(951,810742502202318997),(955,3984965149811403989012),(961,2150185509078721687464053985058853),(964,60480052568102),(966,56631627014151),(968,69218973125734253294755900),(969,3984965149812410720297),(970,1837528577726980174),(972,92919001415815),(974,127005942497455),(978,1139527814585942150),(980,722994766375841373051123204116),(981,69825901404230),(983,68726255427661),(986,3837377668281373466665),(992,391835709247488007),(995,37480722248671019093557292),(1001,1000343807017002160010809196548),(1004,262461424171356899302904479748),(1005,262461424171356899304313880582),(1006,68916741540235554669666452),(1007,1044962122311188646),(1008,1044962122311188649),(1009,1148546562806874247),(1010,6788973833459308732510),(1011,9445872513899875238061),(1016,98531291680769657035685929),(1022,68725584339004),(1027,563017031013433421),(1031,4160954385),(1035,2150187984959132326650525448847366),(1037,140752388325591),(1039,135252682408117),(1040,69827377741886),(1041,51682885672982),(1042,68726255534148),(1043,69825297276990),(1044,382838957635182617),(1046,1071984270166614182),(1047,69827176489022),(1048,122609238179892),(1049,51682885394454),(1050,9445872501803837989012),(1051,1153061709319864540),(1052,50583374045204),(1053,1148539965267435730),(1054,69827377725500),(1055,103366240919692),(1056,495453140528439366),(1057,1580821749363753036),(1058,140204712886460),(1059,1148557007965823149),(1060,60480052396080),(1061,17114267814),(1062,17114267826),(1063,9076843046387410722982),(1064,15503909077),(1065,69827377872990),(1066,135254360342681),(1067,572017632124526614),(1068,118761551708365),(1069,69827377872958),(1070,34087612129297),(1071,6863004042621361627236),(1072,1761415),(1073,108099036648620036),(1074,1112492474403037332),(1075,990910679573176468),(1076,1139548159443697773),(1077,140202229817542),(1078,9371635122109512581172),(1079,32039854985043497118449708),(1080,1107986675349659783),(1081,959370087072440467),(1082,968383332164452484),(1083,110016271317446433922424869),(1084,140200484733106),(1085,104465954054279),(1086,47834460618772),(1087,9445872513899271258316),(1088,1153060609606779061),(1089,84122639433780),(1090,1139529467276443796),(1091,101715093651496),(1092,1053947328648847525),(1093,101715094102056),(1094,125354526973976),(1095,1745043),(1096,1071984270166769833),(1097,139100570427540),(1098,104465954103465),(1099,139102516584617),(1100,990909029164671124),(1101,66498779274588898083504276),(1102,1108004270018969779),(1103,1044936279962443912),(1104,14497276102),(1105,14161477798),(1106,9335052421375286984858),(1107,135252279607347),(1108,382843355748802580),(1109,69825901346878),(1110,140754468946101),(1111,17281992421399176251771459177069854741),(1112,38387490413869084560539692),(1113,572008835561537558),(1114,118209849475238),(1115,14429913251),(1116,454896551270359060),(1117,118761551667348),(1118,118757524668561),(1119,4026794001),(1120,1044961022799683748),(1121,45633759518740),(1122,9445881522749001547998),(1123,144296839291692997547935750815162031980548),(1124,20771662150582052776581281220162371590),(1125,76170960756909156876255428),(1126,9335106447525834768546),(1127,631423777164660349730556756038),(1128,32040223973969267557703684),(1129,554002134774620196),(1130,9335097462319832735940),(1131,9335160511064610136211),(1132,828761849185075261),(1134,71334740861516985945653381),(1135,463926291520200745),(1136,3984965149814021595204),(1137,9076852027745121878164),(1138,1126026915603955899),(1139,3837377660034230853670),(1140,454892702644117542),(1141,7859069664260307075112),(1142,69827377856604),(1143,5132058759699407531524040141357188),(1144,68723033899040),(1145,8389607469),(1146,70126147164337935236415580),(1147,68727664771125),(1148,57180980633648),(1149,103366442524836),(1150,70730683861146837389246631),(1151,125906430894253),(1152,67623992074260),(1153,563000536660877337),(1154,68725651185684),(1155,4612172464368527114300),(1156,563000536661000252),(1157,1126021967399051474),(1158,140202498285778),(1159,55528894308390),(1160,828761849185280148),(1161,382835108740366361),(1162,9335097462319832473764),(1163,108307600261140),(1164,69825297104947),(1165,1107989974287294630),(1166,128656552288446),(1167,122604070322238),(1168,8560320698775009263749),(1169,68727664844892),(1170,140204511707358),(1171,238708374114467845),(1172,120958896734355),(1173,68725651243059),(1174,427889798859579414),(1175,1126035161941188755),(1176,120960977436820),(1177,170158797719304950284180415973943501037574),(1178,113260906021007),(1179,32988100558865),(1180,247615816287243020933561106436),(1181,14765711568),(1182,1044961022799618212),(1183,990910679572062229),(1184,8560262142083107954821),(1185,1035926878865449012),(1186,4058752127208035762198),(1187,936844941103079560),(1188,69827176489054),(1189,9408915964908889538722),(1190,127008291619031),(1191,118761685827731),(1192,140204712812734),(1193,1062975421308764229),(1194,495453140528439334),(1195,1107994922089595015),(1196,828761847171096613),(1197,139654017376430),(1198,262474420308376188456381071364),(1200,8486452634594114289798),(1201,66498779220541854063067284),(1202,554003234286264390),(1203,140752254075085),(1204,140754468667597),(1205,626468994951359375908892221589),(1206,68727664844860),(1207,563007134804508708),(1208,972894630654935133),(1209,846777897163456665),(1210,9335097462319832539309),(1211,121504558719036),(1212,1126004373065261234),(1213,262470492037476330044412796974),(1214,99517145055293),(1215,120958897053844),(1216,1035944471051493460),(1217,9076843046387410083975),(1218,122604070346814),(1219,69827377815646),(1220,1022420481855627428),(1221,8781690634858913120422),(1222,1107986675349397639),(1223,122058542801041),(1224,1031423832416788613),(1225,127006345199797),(1226,109407715909714),(1227,8560329700476370092167),(1228,12349390911),(1229,12348547111),(1230,4161011729),(1231,572016533284118576),(1232,14899675311),(1233,9408893421071893889186),(1234,990895283188695173),(1235,563007134804648013),(1236,1139531664621265005),(1237,1071978770998018193),(1238,2619671858843062804484),(1239,4612176960270029594628),(1240,17114267829),(1241,1130533264211607716),(1242,1761487),(1243,17114243225),(1244,828761848581095557),(1245,125356406022196),(1246,139653278580841),(1247,138553766936681),(1248,125358553505876),(1249,28412966877247168307175428),(1250,454896551270432809),(1251,68726255165481),(1252,468429892288651341),(1253,846777897163571333),(1254,1747442840008957956),(1255,4612172464368527310884),(1256,455616642962511951453179519044),(1257,130307430383781),(1258,563000534983155732),(1259,387322213545590788),(1260,9445881522749001416894),(1261,131407545172016),(1262,752191854459879465),(1263,15053034114787272507470),(1264,7822234720708013883476),(1265,122060556402833),(1266,563007134804615245),(1267,4026867744),(1268,7181500464),(1269,130857387729111),(1270,14429888659),(1271,563007133730840624),(1272,4501496501875354673202),(1273,722988418703555085364703068164),(1274,1153060607593251003),(1276,120960709206197),(1277,1139548160517644476),(1278,1139529467276443853),(1279,3837377674879047172133),(1280,936845489248206981),(1281,1144034165945630846),(1282,114361021636741),(1283,123616465476733266517180420),(1284,8634058123376835305605),(1285,792728651904909447),(1286,7181500496),(1287,12349464742),(1288,486445940736655439),(1289,572016533284118608),(1290,32040223960462313543352340),(1291,16912310332),(1292,69827377799228),(1293,8389484636),(1294,118761685901510),(1295,68725651243067),(1296,468430992672415785),(1297,103366241058964),(1298,127008492937429),(1299,3099395315889445421062),(1300,30226576976614541754556420),(1301,58830852235300),(1302,1819512527466668073),(1303,3689767687441614946308),(1304,122060556378257),(1305,68725651120160),(1306,4612154448320146350157),(1307,8389361723),(1308,1067478470777864340),(1309,468430992672219143),(1310,468430992873758767),(1311,382828510462550021),(1312,486445941273698340),(1313,1139536062198382740),(1314,1837514832556367876),(1315,1459212464192790532),(1316,486445941273698372),(1317,468429892825489444),(1318,118210252128422),(1319,139102516584612),(1320,8523702366),(1321,8523595835),(1322,3837377684775725842509),(1323,77078097870495646521802942),(1324,31435871794148946349441060),(1325,1153060609606778989),(1326,454892702778163205),(1327,69827377455136),(1328,4501496501875354517541),(1329,37782953708079925550268453),(1330,108312969494662),(1331,1108012514678292655),(1332,68916630846242718391238756),(1333,3837107435808439205893),(1334,1026940575633997924),(1335,3837377657284981891077),(1336,752158315597078536),(1337,990909030104334517),(1338,76473265944723366846775390),(1339,105011884277854),(1340,1108007568621101235),(1341,3837386660635610390535),(1342,58830852235332),(1343,69826370846779),(1344,1010191112280866795431804895236),(1345,70730204196258027511496836),(1346,3689691126247949647876),(1347,2150192935810897746270452864663556),(1348,230282539526668469289428901894),(1349,69822209974304),(1350,981902380337037398),(1351,104464947396761),(1352,1035949972837957799),(1353,76473266007791356970631330),(1354,8560329700476840444040),(1355,3984965149812410654761),(1356,563007134804607024),(1357,103366442524835),(1358,74357498236003469619675302),(1359,68722698330144),(1360,127008492945623),(1361,1044953874766020741),(1362,70126110225840185393381574),(1363,8523395679932774629508),(1364,70730019589193056174588066),(1365,139654017458350),(1366,1026922432013565992),(1367,3837386693622704234528),(1368,1468220762757849127),(1369,8560081976655523119113),(1371,10773389459995748507652),(1372,454914145603756037),(1373,68727664902197),(1374,8117526753722108256404),(1375,3689691126247949672454),(1376,828761849185116221),(1377,140752388292815),(1378,1139529467276329108),(1379,57177356402696),(1380,563007134804508732),(1381,563007134804508725),(1382,125355600715816),(1383,104465954103431),(1386,7785255666367503343748),(1387,1148557009711120606),(1388,631423777164660390964994629766),(1389,8412674663849263308932),(1390,626473226376236005192212324514),(1391,69826236964912),(1392,130300651561008),(1393,756688860038086696),(1394,815243901531111464),(1395,414377900465627161),(1396,572008835561693263),(1397,125908847075538),(1398,140752254075025),(1399,1153060608667197628),(1400,1031425481885761669),(1401,59380540940324),(1402,131406539243695),(1403,120960776315013),(1404,144296340851476987808024374821573366038548),(1405,1148545463832297679),(1406,108307734503444),(1407,122106193749526507837579308),(1408,1040450275608510662),(1409,1031443076219551892),(1410,70126147096801536703266948),(1411,25691629129781720024924164),(1412,140754603188405),(1413,1062977070777933988),(1414,972894631594926228),(1415,47833453633555),(1416,972894631259308180),(1417,37783470230429187420225597),(1418,1153042465382195281),(1419,1062976521022226645),(1420,118757524668551),(1421,140752388325529),(1422,122060556402893),(1423,69827377815614),(1424,1031445275444158612),(1425,1031445275242569881),(1426,990910679572709523),(1427,1134976383651840024),(1428,1031443076219043987),(1429,1044962122512498852),(1430,120960776274127),(1431,990904630581084305),(1432,122060287901901),(1433,60480119504937),(1434,1819482840182947858),(1435,118759605313689),(1436,1062977070777794597),(1437,262474420123940274566078980100),(1438,135254628827351),(1439,8560329682881567031432),(1440,423386199231766547),(1441,118759605084295),(1442,4161241129),(1443,76473782453557429170470960),(1444,17114218662),(1445,468412297149218821),(1446,8560262142083107987609),(1447,1139529467276443844),(1448,127005942497449),(1449,7859141737249454194841),(1450,120960776274015),(1451,101167217803412),(1452,12349284500),(1453,14757877198009343049746),(1454,1787985130246430726),(1455,810740302977540228),(1456,103366241099924),(1457,125906229469332),(1458,127008761233577),(1459,981901280825409620),(1460,954847243642388564),(1461,57179235491845),(1462,139654017433777),(1463,8449455565305607004329),(1464,1040435979876712614),(1465,47834460635158),(1466,8560118005452407775367),(1467,887308094182588581),(1468,88859885128367218314510342),(1469,127008962560169),(1470,1135008822265348120),(1471,981897982155882520),(1472,4649056940368151035980),(1473,128657491894407),(1474,69826371084375),(1475,633901773896631326170330546338),(1476,563017029805056045),(1477,8560068465856640852101),(1478,122060220711065),(1479,563000534513369133),(1480,1468229559052197894),(1481,122604070322279),(1482,101166412406932),(1483,135254830145746),(1484,14899929286),(1485,9371513495230343659596),(1486,131398888128592),(1487,114906347962472),(1488,468429893161033796),(1489,11342651540),(1490,8275532635339926829492671884132356),(1491,1130524467044843668),(1492,20771337617170998147547140217255280644),(1493,1918569481602930360324),(1494,572011034853392434),(1495,99517144965268),(1496,10773348927599706152964),(1497,563007134804443172),(1498,981897982155816976),(1499,139105000063164),(1500,57179973738535),(1501,140754602918095),(1503,563005484463202345),(1504,4575269962973801201740),(1505,68727664771117),(1506,68726724984891),(1507,314468810017979606455237853228),(1508,1053962173599064197),(1510,32038674249289996760563716),(1511,1697280620208058318852),(1512,1108016365720871081),(1513,5132034008152693178374542444535970),(1514,1475820599486753849348),(1515,247606143699950350403966746630),(1516,32038674249289998237229062),(1517,572017631654699070),(1518,495453140528029734),(1519,122060287959187),(1520,454892702778335252),(1521,1153060608667254963),(1522,1071983716921057446),(1523,130306893258900),(1524,3911128627875431432268),(1525,572024230133956687),(1526,32644834507263269157642261),(1527,310765968152494085),(1528,103366241099940),(1529,8560329705974398263431),(1530,1918569482702643314692),(1531,631424986976139924156146090146),(1532,990909029164458132),(1533,120960574496901),(1534,140754468831420),(1536,130857387729065),(1537,572025878461669447),(1538,32040297760945562395926534),(1539,382835107062530056),(1540,79790579982723954497339396),(1542,32040223973969267557703701),(1543,2150183033198901380137632523296789),(1544,309517956961044677848734318638),(1545,4685936904520669290535),(1547,1567320846287626316),(1549,3763487110841554223108),(1550,549493036112404539),(1551,37782842978067640652111918),(1552,1071984270166999206),(1553,68726725271643),(1554,71335183677961894102401192),(1555,3468402264857574121497),(1556,549493036447842323),(1559,122058542735495),(1560,68725584339012),(1561,33551528880983088218537992),(1562,1842020078028251140),(1563,7342533809698187034756),(1564,26297162157911442179801092),(1566,68726724976693),(1567,727940178971597776978400575511),(1568,12349284488),(1569,12349415577),(1570,104465752727718),(1574,1319612968828518444),(1575,68726725238869),(1576,97927603561242183510564868),(1578,3837377684775725506565),(1582,8523726907),(1583,314474250590032280053149786188),(1586,135252682383529),(1589,13429788191944442781740),(1593,122060556378320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c3078487078d 0x2a1c457454d89ba 0x1f4429180e301d6 0x52c075809d0172) (w 0x3a45a584568173 0x2e605c8069086e 0x52e18e819b0591 0x197c330849f00e1)) (q (w 0xc7c16240718406 0x163c42687c30546 0x30d434180708a47 0xf9407583690296) (w 0x2462038c117022a 0xa448982c9069e 0x1c455f812d1452 0x1efc17a85230f8a))) (q (q (w 0x3ac22a845707ca 0x45421b846f0f66 0x47404e8823022e 0x99c34945538172) (w 0x3022349c8531042 0x11cc0948127008a 0x1f12379c691186a 0x1bcc1e384df0a46)) (q (w 0x115c1f287bf06d2 0x154c250843708aa 0x1ecc075811d05ea 0x12da38cc0b9013a) (w 0x1c8c01482c9063e 0x137c1e386e1186a 0x1c6450a85230f8a 0x115c1f287bf05ea)))) (q (q (q (w 0x154c250843708aa 0x27405c87b301d6 0x28b4183409d823a 0x17a428c838b0e12) (w 0x12c529886301a2 0x10dc24f83c108de 0xda41f28823013a 0x28b41c283068a47)) (q (w 0x12dc39187290dc2 0x208c22a846f07ca 0x294c21b845706d2 0x154e1908694860f) (w 0x294c183860f0d26 0x115422b83e508de 0xbbc4c94307886e 0x115429183068d2b))) (q (q (w 0x2c22183c43708ae 0x1dd43c387850ce6 0x1a0c14a8b348a47 0x1c6628c85e901a2) (w 0x85c130832506a9 0xa4c0f681cb043a 0x1a44292830100da 0x1c2c2f486e90d9e)) (q (w 0x306c1c580d10e06 0x12bc237804b0e32 0x27421b83c1093e 0x1152036c3691046) (w 0x10dc10ec457040a 0x125c1778b36864b 0x10141fe8b328d23 0x115c03683250dd3))))) (q (q (q (q (w 0xc9621b846f08aa 0xcf40e1826712a9 0x184c3188a2d06aa 0x1bc434380d10bd2) (w 0x14641c283c70e1a 0x172c33846f18096 0x10142ef471982e6 0x1bc460283fd0ed3)) (q (w 0xf94183806d064a 0x208c237804b08aa 0x1b621b845706d2 0x17a4068800716b5) (w 0xda403685870b0a 0x10dc237804b08ae 0x14fc2f4406d9046 0xf0424f8b850716))) (q (q (w 0x1c94192c4b7060f 0x34437a86f90e02 0x12c1f28a8506da 0x1bc6411843708de) (w 0x150c0e5470196d6 0xf1c12086cf03da 0xa2419084050c6e 0x1a4c429860f042e)) (q (w 0xf945298701095e 0x208c21b846f0096 0x1ba446845438a46 0x11bc2a184af16d6) (w 0x10dc22a845707ca 0xa46198c048a87 0x214c20288d10042 0xbbc4494693895e)))) (q (q (q (w 0xc1c35546e98202 0x1b1c36a86d30396 0xa2451687090da2 0x7cc0f7825b14a6) (w 0x1bc400180210052 0x10dc237804b07ca 0x12c1f286931046 0x1a4e411843708de)) (q (w 0x462348c6910b19 0x1c2438a46ab8d0a 0xf0424f838b0bd2 0x1a4634986908de3) (w 0x85c13081a303d9 0x18c45168355067a 0x146c36185e90c26 0x1bd437f86fd0dda))) (q (q (w 0x2a141b6838501a2 0x18c602583e511a2 0x18c2376c3191789 0x18c6257843716d6) (w 0x1a42380c4971179 0x115422b86930c62 0x150c411843708de 0xdb2036c09d00da)) (q (w 0x18c636085438dfa 0x1b4348c29513d1 0xe140e1886e80db 0x1c965ae86d48d27) (w 0x1e043e886e91029 0xcd44cd88aa8f43 0x22be0ef85589057 0x17ac3068a7705c9)))))) (q (q (q (q (q (w 0x236e00e8a6a917b 0x257e00e802503e5 0x28b24fbc2ef0f09 0x1ba429146ab8d56) (w 0x28a614a895e8a47 0x16142f449c39386 0x2744e14a6b8b0e 0x12c43149c380da)) (q (w 0xa0e14186d494ef 0x114c23780271359 0xb224d6c4371046 0x2c1a543c18f063a) (w 0x18541e34ab581da 0x2b46330865f080a 0x2342569c23d03e5 0x2c1e1c285b3170a))) (q (q (w 0x198430a84051781 0x16ec3304b098cbe 0x2cde0768862966b 0x1c325a5c0a100b5) (w 0x246432d82cd080a 0x197a5adca510bc2 0x202a30bc61705f2 0x64c4314b5d8b1e)) (q (w 0x1aac0f94bbd8096 0xb1c1528a770042 0x11bc22b804b177a 0x175a355c823086e) (w 0x14fc37e874510ee 0x127c2f486f106da 0xa040ca83e5086e 0x1c9c37d836c8de3)))) (q (q (q (w 0xdb237dc3e5096e 0x1bec37886d50df2 0x6541f28317063e 0xa9c16382c5031e) (w 0x115422b86ab0006 0x208c21b846f0096 0x1b604e806d0d22 0xbaa1dfc3bf0789)) (q (w 0xa1436a43c58c0a 0x12bc38846ab851a 0xa2c14146f18962 0x96c34581ee8507) (w 0xa0e33e86d50506 0x7b2145c3bb182d 0x2cda141c95d0506 0x12c03680cb013a))) (q (q (w 0x1b6411843708de 0x270a345c0cb10c5 0x18642f4406d80da 0xf1c51e82310daa) (w 0x1a0c33e86871836 0x115a118c0070e2e 0x24e230cc455145e 0x186a37dc3bb0516)) (q (w 0x1bea17fc49f05fe 0x18f224fc6870e56 0x12c55a461b87ce 0xc5414f46fb88de) (w 0x1d1630f8a028e4f 0x7ba225c0450895 0x112c23980490082 0xd5c14981788897))))) (q (q (q (q (w 0x63c160820306aa 0x115c250820490ef 0xa5447c869108aa 0xf7c1f385da9273) (w 0x14c24e1c8d112bb 0x1e1a298cbc107d2 0x134458d8a2f8b1e 0x2c6e0198b5e94ef)) (q (w 0xfc09980850e91 0x94c0a18a85092e 0x37c33987870f62 0x134402b80e501da) (w 0x29de26d83bd14ee 0x138c397895d0dc5 0x257614a88f914ee 0x14c647c849b0a61))) (q (q (w 0xf142c885510a65 0x172c2f985f70bae 0x1814336866b0b62 0x107c24b850c8cdb) (w 0xf1259bc5db14ef 0x17cc2fb853913ba 0x16c453b8b32977b 0x2cdc2c88bbd0ce2)) (q (w 0x18141a48365052a 0x2b641e24a778f0a 0x7c43a081bf00fa 0x141c099805d009e) (w 0x5bc0a1866d14ee 0x20241a4860502e6 0xd944ae881d0f0a 0x136c21b853108a6)))) (q (q (q (w 0xd52027c0df052a 0x19641f387c7063a 0xa5447c8b330bb6 0x28c43b844a80fb) (w 0xf7c1e3870d0d6e 0x13c22984dd00fa 0x1a4447c89390a62 0x1b404e8437052a)) (q (w 0x6240c382e2809f 0x1e54153868680fb 0x115c3bb82c706d2 0x30e2283c19508aa) (w 0xda4153866d8806 0x10dc22b82c70a0e 0xa941414507832a 0x128c2f485970507))) (q (q (w 0x306c1e3851915e6 0xd9c43184730806 0x28c07280ed1456 0x10dc0ca844b0a0e) (w 0x292c24d84b68d6f 0x28c39586b708a6 0x13c0ca844b0a0e 0x13e036809d086e)) (q (w 0x2cca35bc8f9078d 0x234443bc3ff0812 0xc7c1648a170326 0x115c25084b10c56) (w 0x2a1249cc43708aa 0x1784228863b07ce 0x10dc15f844b057a 0x1bc231dc0e501da))))))) (q (q (q (q (q (q (w 0x10dc225867d0cda 0x285c336c0e501da 0xafc15e863b08a6 0xaf649c84370c56) (w 0x1ff431e83e70d6d 0x29ac18f8a37145a 0x3b40518683086e 0x24e422882bd01ca)) (q (w 0x17a430986aa857f 0xdb437a86f90a36 0x10402481f10a96 0x2e04201840908e6) (w 0x186c21b8a6b01da 0x112c160883d0ffa 0x10dc15e8451057e 0x274036804f1272))) (q (q (w 0x100c08c8472857f 0x1c1e386a90c37 0x39407684370146 0xd5410184e28147) (w 0x1c34371872f052a 0x29ac43b84b10936 0x19b40c782c1086e 0xaf453582bf08a6)) (q (w 0x13c036809d1272 0x168414142bd886e 0x306c28c8af30bd2 0x218c1e084a308e6) (w 0x141c07680e50146 0x6544d38a2b0896 0x1b404e8437057a 0x304c239404f809e)))) (q (q (q (w 0x1cbc352811909c6 0x1c3436683010dc6 0x8436f82cd03de 0x1bd41b680030052) (w 0xf94250870d0dc2 0xa0e21b845508ae 0xa401086cb0601 0x34408c88630d52)) (q (w 0x100c20484730a8a 0x10dc22b85e50506 0x150c36087d28507 0xa0c00280010896) (w 0x10dc22a845707ca 0xa0e027806d013a 0xa0c027809d0f41 0x21dc1f28b808507))) (q (q (w 0x12841418a6b18be 0x115422b83e500da 0x18c44f94283886e 0x100c23980410092) (w 0x6144d142bd8002 0x27dc1568b571222 0xafe02b87d5103a 0x37c15f85230b19)) (q (w 0x141e4af89c2857f 0xa54283853108a5 0x2d5c0c6844a8a0f 0x29ac17780cd0d46) (w 0x88606f82210f02 0x137421b86910a0d 0x2d6215fc2bf09be 0x141e3ea878513ee))))) (q (q (q (q (w 0x13c036809d057d 0x170c56b42838506 0x169c0dc42bf8c02 0x150e14a85da8a47) (w 0x8d231dc5750ab1 0x15c3ab423580ae 0x1a9602b88fc8cdb 0xcaa354c05711c5)) (q (w 0x15c193432b80ae 0x1aae02b88ca864f 0x222235bc0571239 0x15c1a0475780ae) (w 0x1e8602b88cc8683 0x4a006c0570019 0x15c00b401380ae 0x1f4e02b87e2802f))) (q (q (w 0x2aa23f1c0571411 0x15c541486380ae 0x232e02b8adc9113 0xf4a466c057170d) (w 0x15c5c143d380ae 0x23f602b8a9291c7 0x94a48ec0571791 0x15c5e9425380ae)) (q (w 0x257602b8bf69273 0xa0a02bc05703a1 0x68a0e8c1e30c56 0xbec36b49a38482) (w 0x1ae435f851b0bd2 0x128c61187fd1346 0x11441418a1b181a 0xaf42258005004e)))) (q (q (q (w 0x10dc0f1806d009e 0x1bd428d85e88daf 0x128c5d4836d019a 0xa0c0368437181a) (w 0x146e36b802703c6 0x24b2110c2210fa1 0x1b436b851b0d16 0x2e402780270442)) (q (w 0x27ca28dc43703c6 0x1b5e23980490082 0x1bd62258bb10fe2 0x1bd4345838b08e5) (w 0x1cbc39986bb0e0e 0xef41f388ed09c6 0x2e421b851b0776 0x78c141804f00da))) (q (q (w 0x1b5a28dc02708a2 0x1a7c37086bf0806 0x407782210d36 0x100c60246d7800a) (w 0x186a37ac68b08e6 0x1b1c36686e30d0a 0xc00e80250602 0x2ec230dc6d70dea)) (q (w 0x1a7c22581c50d7e 0x13c21b80ef1756 0x11ca0e2c1e30172 0xeec20182bd0d16) (w 0x1a7e2e58172857b 0x7b237ac00d0ea1 0xc8436881a30386 0xf9c35d8a2d0c7a)))))) (q (q (q (q (q (w 0x138c5c0872f0e5a 0x28dc027806d0a36 0x10dc0f18453004e 0x268c14081ec8d77) (w 0x2a042a086c30db6 0x3345e184730bd2 0xef42518c230196 0x1b428d86bb038a)) (q (w 0x114c0138a37009e 0x9c15e843703c6 0x1b405c843708a6 0x2e0215ec1e3009e) (w 0x2fd428dc4730806 0x126c05c804f086e 0x28a425881e300da 0xaf424d84b10dae))) (q (q (w 0x2e4027806d086e 0xbbc46c42bd83c6 0x1f445358a170546 0x2e421b82bd0f02) (w 0x37c0f181d1009e 0x216c4798202857b 0x33423985e90a7e 0x1c3436b81c517ea)) (q (w 0x183c243861b09be 0xaf421b804f09ba 0x28a40f1806d0172 0x216c1a6895e838b) (w 0x7142c18221142e 0x74402780b9086e 0x2e020e2c2bd03c6 0x12c403684a110ee)))) (q (q (q (w 0x78c21b81c508aa 0x7145b584568443 0x137c46842bd886e 0x128422b82bd0442) (w 0x71422a84b100da 0x2b020e2c1e3086e 0x29ac50b82a305de 0x10dc0e287810fa2)) (q (w 0x78c0e8804f0172 0x11ca0e2c1e30506 0x18f20e8c1f10082 0x8862c989cf12b2) (w 0xa0e47682ab13e1 0xaae3498a5910dd 0x301215ec69314b1 0x2fd423984030556))) (q (q (w 0x184c29485a10896 0x1b43fe86390c7a 0x269c0f180b9009e 0x71421b845306d2) (w 0x17a40668baa8557 0x308c29485210896 0x126c5c045418946 0x146e065851a8c27)) (q (w 0x7b4131826110b5 0xc02131c60f04ba 0x740128c550a32 0x1b6200ec0ef0002) (w 0x16842f482a9057a 0xaf628c852d0c5a 0x742180c62d13e1 0x1a0451684030382))))) (q (q (q (q (w 0x2eac34d86a10dc2 0x27c447640ef81de 0x3bc066851b0c1e 0xaac1b483210a82) (w 0x10dc41c8453146e 0x269c027806d0172 0x177a077c1e3038a 0x184c0e0c3ff0812)) (q (w 0x3bc0f189a700da 0x298c29541d1838a 0x72155c519057a 0x301200ec69d0d92) (w 0xaf6002870d057a 0x3441808c1f0c6d 0x183c13182bd08e6 0x344458881684c7))) (q (q (w 0x80c2f4865d0552 0x10dc13181910a4a 0x269c26f870d0c1e 0x78c036849b038a) (w 0xaac6024263800a 0x115c06580cd08e6 0x1c3421b800504c6 0x126c0e289a709be)) (q (w 0x78c03681d101de 0x18dc18c86d2800b 0x112c29285290bd2 0x7422b83690cfa) (w 0x137c3078711000a 0x10dc077849b03a2 0x269c05c804f00da 0x25ca002c1e3038a)))) (q (q (q (w 0x285c177818d062a 0x143c087d11456 0x7140f1804f0172 0x13c59340058c56) (w 0x3be0f180050172 0x125c15682ef0fb9 0x37c28f80b9145e 0x71421b81e308aa)) (q (w 0x14027858d01de 0x290c3ba41d183c6 0x115406f85070a3e 0x13c00281c5086e) (w 0x141a131c1e30172 0x10dc22a80df0dd2 0x78c05c804f000a 0x32400e42a984c6))) (q (q (w 0x4cc03c80850ea2 0x1c4413182a9092e 0xd9c0e884dd09be 0x10dc22a845301be) (w 0x71405c804f00da 0xd04335401d83c6 0x19cc30e88470c0a 0x1dc43ba87870f0a)) (q (w 0x74437480ee83a3 0x136c002801d095a 0x78c05c804f00da 0x78c002804f0b1a) (w 0x27241f48542809f 0x126c02784df1782 0x140e2806d003a 0x5c3a0400583c6)))))))) (q (q (q (q (q (q (q (w 0x10b421388e3001a 0x10b42138a02803b 0x5c009874c809f 0x1a44002406d801a) (w 0x1404e8772800b 0xd9c50383c6813b 0x2ae422a845301c6 0x15e41d740b9886e)) (q (w 0x100c204884081df 0x10dc22983671702 0x7461a48b70838b 0x98e3eb8ae70f0d) (w 0x308c5c083ff1421 0x4c37a42a98b26 0xb5a15ec0170557 0x5ca180c189030a))) (q (q (w 0xd24426808915b2 0x138a044c6050f32 0x1cea271c3bb077a 0x224a283c00d002e) (w 0x2e43e7451b81be 0x38c50345418eea 0x168621b87750f9e 0xb0a30dc31f0c79)) (q (w 0xbb404e462d8bc2 0x23dc3ba469b85de 0x8843be469d8f0a 0x1aee04683b28d43) (w 0x1b62369c5771655 0x1a8236bc317063a 0x213440946a196c6 0x2d4437f836d038a)))) (q (q (q (w 0x2e042018473186a 0x20e421b8453004e 0x25720e2c69b055a 0xc5416d81a5173a) (w 0x202c31e860d0c0a 0xf7c1f384870602 0x2d8c35081c506ce 0x20e406f84db013a)) (q (w 0x71634d843708a6 0x1a8600289b70f89 0x20e406f869b0441 0x8844db880a8443) (w 0x20e406f86a116c6 0x236431c41c5838a 0xab441c80df0d36 0x2e020e2c1c50946))) (q (q (w 0x10dc22983670382 0x14ec2bb877e8383 0x100c204818d0a8a 0xc7c5c085910586) (w 0x1df42f085dd0c36 0x114c1b2869d0eea 0x70404e81c5086e 0x11cc08b8a848443)) (q (w 0x8840718b810806 0x20e421b8453004e 0x1ce427142218382 0xe0c5bd85a109c7) (w 0x11cc61a84e28d43 0x186c3ba87cd0d42 0x9c0e0822107ce 0x71441c843708a6))))) (q (q (q (q (w 0xef415441c1813a 0x16845d242218382 0x1f3421b838316f6 0x11cc61a8ba48553) (w 0x1a7407582210552 0x7041e083bd0946 0x10dc2298027013a 0x18e20e0c1c51072)) (q (w 0xc7c29482218c5a 0xaa65d187b30c36 0x151429d85750f79 0xb0c2018409031a) (w 0x1ff42f085dd1702 0xc7c2c883e70c72 0xd943d987bb0c36 0x114c0e281c10552))) (q (q (w 0x1441c80df086e 0x136c04487d689c7 0xbc441c80df038a 0x682271c1c109c6) (w 0x2e3c161862d8c62 0xc7c1f386390bc2 0x70415484e30c36 0x37c2298027038a)) (q (w 0x70600284371072 0x1a6c0e089b11039 0x1e145be8088838b 0x1f5422a80df01d6) (w 0x7043e1881d038a 0x70626d8005086e 0x170446684cd16fd 0x180456b89d90b86)))) (q (q (q (w 0x716339861d0ee2 0x10dc34d851b08a9 0x73c10842a98382 0x1f34075877c89c7) (w 0x1a7617880888c63 0x2e8a0e0c58f0381 0x1f14131845501be 0x1421b82a90382)) (q (w 0x98e34d89b08383 0x2e52154c57b0a75 0x21439d46a18202 0x143409988e30deb) (w 0x50c0a38707892e 0x29405e472f84a6 0x1f7602f812a8e67 0x2802309c6130381))) (q (q (w 0x2843a8807f123a 0x5bc0b98143028e 0x9fc14c83490eb6 0x1ecc26d861311f2) (w 0x98c0e084b1000a 0x1d4403b8c408fe3 0x205e17880f301fe 0x98e13187f10b19)) (q (w 0x4b416483530a61 0x1fc618280210052 0x1f0c5be80890f85 0x51411a4089823a) (w 0xcac0b1815f012a 0xad407f8740908f 0xd24426808910f6 0x22608e87c316fa)))))) (q (q (q (q (q (w 0x26c03f891d018d 0x29411a874f16fe 0x5140a181470142 0x5cc0b7827f0ea6) (w 0x1dc41a488f90532 0x68204dc3fb09b6 0x19dc29482410d72 0xb242f080290c6e)) (q (w 0x45c08a8381058a 0x26c3a9c00501d6 0x2e04201831f16e6 0x12c404e82630936) (w 0x28bc3c2409b8382 0x1a040e4826890ef 0xd4c1a7831d0d8a 0x102439182a50a8a))) (q (q (w 0x1d7416484030816 0x2f0425b812d058e 0xf9401080290002 0x21dc0758457060a) (w 0x126c00284370136 0x1c1a04dc2630382 0x72625684db01be 0xfc39d80ff0e0d)) (q (w 0x51c0e484571512 0x136c1a4816f0286 0x1a720e4c11d095a 0x2132134c4db01be) (w 0xbc413482c50546 0x2e0420184730392 0x26c24d8005086e 0x98c18f81c10962)))) (q (q (q (w 0x98e24b89e28393 0x140e4858f0111 0x1f0a044c09b09b6 0x726002809b8b1e) (w 0x8d2134c1ad17e1 0x23fc182c345067e 0x21040df880b05c2 0x10245a888130a96)) (q (w 0x102e15687b10806 0x2e6a34ec51916f1 0x126c3eb869b0816 0x70425880050f8a) (w 0x1d4c49646c58112 0x70425884370c26 0x310a309c6c5063e 0x184c3c386c585e2))) (q (q (w 0x184e04480050f8a 0x1c8e5e083e508ad 0x10dc449840b01be 0x143e281c10936) (w 0x1a6c0448613103a 0x70430987f08817 0x1f5c21b80eb08ae 0x1b1404487870816)) (q (w 0x22604480050f8a 0x47421b89ad08a9 0x149417f85e88383 0xb1c1628a5d0d0e) (w 0x2a402d42ff88ae 0x2f9c32640a9839e 0x102e050875a839f 0x94a24dc24d0c9d))))) (q (q (q (q (w 0xa1c49942538286 0x17542ec87150b36 0xf1c1fe84050bbe 0x3a461a8683118e) (w 0x45421b846f0096 0x2e443b445df9046 0x30d4463870b078e 0x11bc411804b06d2)) (q (w 0x42c3a74613886e 0x1774243471581f2 0xe143c485471752 0x1d443e785b10036) (w 0x6fc0e981d50ce2 0xad427a884b0692 0x1634090846f0bee 0x18144118117022a))) (q (q (w 0x22421b89b10eea 0x18442524121813a 0xa1c4f785de8ed3 0x1da46138a330daa) (w 0x3a433e86b1027a 0x115451b846f0096 0x1da621b8823022a 0x102a3f8c4330d75)) (q (w 0x6c096875102ee 0x115c3098619157e 0x5cc0b781430bbe 0xd243b484b1095e) (w 0x1dd408a858d09ea 0x208c237804b0d36 0x48604484370242 0x1cba205c10116b1)))) (q (q (q (w 0xbcc3c5810109ea 0x70425680050816 0x102e15a87508383 0x1ecc44388171729) (w 0x48400281c10bbf 0xc7c3a941218112 0x184e01486188383 0x2ad217fc2c705fe)) (q (w 0x14a430c4753823a 0x178415380290c6e 0x10dc16282c908ae 0x12c18f87530ed3) (w 0x115c17f84548ea7 0x70455a876885ff 0x2ad23b4c04b063e 0x205e237804b01d6))) (q (q (w 0x4840448823086e 0x11bc3b488769163 0x48421b80891046 0x7fc0fe83b290ef) (w 0xa8c00e884d1692 0x51c22b836505fe 0xe0c27a834902de 0x12c04e858f086e)) (q (w 0x45421b846f0ed2 0x48445888771046 0xad45a8401d8112 0x141e009850683fb) (w 0x10dc23787530391 0x48400e80891046 0x8c200ec01d0d8a 0x18bc1b385191466))))))) (q (q (q (q (q (q (w 0x19f440586f113a2 0x37c08f80e916c6 0x1f5c1568b511026 0x29405f41218f8a) (w 0x55c1938433011a 0x5dc5b182690eda 0x841b4812d1016 0x11541f284af118e)) (q (w 0x45c3d8812108ae 0x2d444098385022a 0x1f143eb869b055a 0x208c21b846f000a) (w 0x24e2090c01d0112 0x6340d28af30b22 0xcc413482d31016 0xab45a888130f62))) (q (q (w 0x207428d8455095a 0x10dc3eb869b0242 0x48600e80050f8a 0x10940abc5b70bb1) (w 0x28f41e7835902ee 0x1a0c390814b0db2 0x115c1f28c350c32 0xbfc15285e515ce)) (q (w 0x45c08a81c101d6 0x11bc1c281211046 0x22421b801d0f0e 0x15ec35d876c8393) (w 0xda4096880b02ee 0x13c0e483650042 0xf941c18bc10932 0x3ac00287c508ae)))) (q (q (q (w 0x2b9c0e0846f070a 0x1e1c4118121086e 0x17320e4c089003a 0xd141b48c1b07f6) (w 0x15e4175880b0ab6 0x204c3048b7b03aa 0x115c17f82a30392 0xe0c09080eb0382)) (q (w 0x208c08b811508de 0x1f1404484370f0e 0x2d42044c01d000a 0x25fc11a4121855a) (w 0x17ec3f041c18656 0x8c62bc8b510393 0x22400286c50f89 0x2d943a6401d803a))) (q (q (w 0xb4e61a854c8113 0x225217fc1a50c91 0x23f2317c7a1060a 0x2d6404e46498b22) (w 0x2c6235dc09d0202 0x13441294753892e 0x1d4c09980850e76 0x221c35d4253892e)) (q (w 0x1bca35dc09d000a 0x1421b845106d2 0x2d84488862e8ed3 0x38c07486868c5f) (w 0x1da63b48af890ef 0x10dc2a684dd1072 0x22c600e860f090e 0x11444688a370505))))) (q (q (q (q (w 0x137445880e301d2 0x121c21b854d09be 0x1b7a141c01d0c1e 0x23b429085e9019a) (w 0x9c22888d1146e 0x1d3a066c70d0c1e 0xd8c04445219372 0x3a450389b90113)) (q (w 0xe0c21b852101c6 0x14ac0128ab68dbf 0x1df43bf85190a5e 0x57c4d08326804b) (w 0xe1c36f87a30286 0x12b40128877007e 0x1421b80cd08a6 0x121c26f84dd09b6))) (q (q (w 0x742a686c30c1e 0x1aec34d812116c6 0x148443288708dbf 0x1a1c4d080c9064e) (w 0x1df43bf8369070e 0x4845b182ad0ee2 0x1aec36f84570506 0x10dc239854d09b6)) (q (w 0x1e12141c69b003a 0x148615687710c5e 0x484317c8931021 0x38c21b8a070dbf) (w 0x2366449880890e3 0xf1c52a85190dbd 0x148446c80e910e2 0x7426f84dd086e)))) (q (q (q (w 0xf1a438cb630d36 0x115c41c83e50ed2 0x10dc00e84df09ba 0x23de11c835a8ed3) (w 0x14843b488710d75 0xa0e35d82830d36 0x153406686c30049 0x137c26e8005086e)) (q (w 0x9600e860f090e 0x7401280e905a5 0x1a6c141812116c6 0x1e3434e40258d76) (w 0x217a361c77d0efe 0xc9c0af82db028a 0xb4c1b483011342 0x12b42a686cf0d86))) (q (q (w 0x10dc012883908ae 0x11b400e84db000a 0x1a6c141812116c6 0xbec36e40258d76) (w 0x196432985e906ae 0x30fc42085190d8e 0x10dc08f88d90c5e 0x45434d846d000a)) (q (w 0xbec391883885f7 0x2d8c09080250a42 0x1aec21b82830d36 0x9600e84df09ba) (w 0xc14173832705fd 0x1a6c43d81d31342 0xa0e3b88715055a 0xbee21b88b108ad)))))) (q (q (q (q (q (w 0xbfe1b482d10ec5 0xc5431b85910551 0x5dc17f81ad04d2 0xbec61a8021025a) (w 0x1944315860f0506 0xf1c1b284ad09b6 0x137c26e883907ca 0x7421b80df08ae)) (q (w 0x137441c83e51782 0x10dc06f845709be 0x9635d8025003a 0x332141c5bb0cb9) (w 0x3363078487086e 0x94154cbaf0d75 0xbfe1828a8e85f7 0x1e8c40887a104d1))) (q (q (w 0x69418245219006 0xbea329c7a117e2 0x2322012c0250202 0x46419d86a70de2) (w 0x12c529860f1042 0x74411843708de 0x19540e389548233 0x40415442fb8676)) (q (w 0xf1c0748c348553 0x183c2438119095e 0x10dc22b80cb08a6 0x48208cc01d1046) (w 0x462353c77f0d36 0x10dc2378853080a 0x1f9446c4119803a 0x37c5b181210c5e)))) (q (q (q (w 0x1aec34d843708ae 0x18be0128119003a 0x1b0e06584511191 0x14fc2f480d116b5) (w 0x1b0c41c84af180a 0x214c243833b080a 0x12c529860f1042 0x74411843708de)) (q (w 0x14645d680b881a3 0x2d8c36f88d9070a 0x37c025868b086e 0xbee17d84a48a7f) (w 0x9c228869b0a7d 0x74411843708de 0x1aec06580270d46 0x10dc237804b14a6))) (q (q (w 0x18bc068801d1046 0x232c44a453f804a 0x200c40887a30a42 0x18544a445218242) (w 0xda429083851782 0xab445e83e5095a 0x1c2c39583248a43 0x12c52986870d46)) (q (w 0x1aea192c43708de 0xc9421b846f0a42 0x34429f883907ca 0x18bc00e80251046) (w 0x1f9458345218d36 0xc08a86a70d36 0x10dc23786bb0a42 0xf9401282a91046))))) (q (q (q (q (w 0x18bc00e853f1072 0xaa64438b94804b 0x16c42f482cd10b5 0xe0c3f0855b0a2e) (w 0x168423981d50af2 0x121c2a682d30e1a 0x137c26e84370c1e 0xb363ba80e901c6)) (q (w 0x2814063824f0379 0x2342198bd1041e 0x1d6c30481d50af2 0x9fc14c85b11286) (w 0xfa41f085310baa 0x37c15482cd1782 0x1ecc21b845708a6 0x7426f84dd000a))) (q (q (w 0x256c5e842cd804a 0x177a169c60916f6 0x1d6a243c025000a 0x84096817705a2) (w 0x33441c86f3095a 0x194421b862b0a9a 0xb34243877509b6 0x7400284dd09be)) (q (w 0x1fc43ad40cd804a 0x114095817705a3 0x2e42a08c050af2 0xe0c3ba836506ce) (w 0xf9c4a185d48173 0x1f344688b7b07be 0x137c1c1846d0172 0x9400287b309ba)))) (q (q (q (w 0x30044a140b9803a 0xf9c3e685d50b62 0x11cc38e836707be 0x10dc01384510172) (w 0x7426e80050f66 0x3342438775059a 0x81441c40b9804a 0x137c16680cd0172)) (q (w 0x1eca05cc01d09ba 0x115c06f80050552 0x284a066c025086e 0xc1c46383e907c2) (w 0x1c2c395828b1836 0x1dd407488770d46 0x114c08c80cb019a 0x12c529802508ae))) (q (q (w 0x2e4411843708de 0x15ec16840cb803a 0xda409687cd02ee 0xd941c183250042) (w 0x4543d9843708de 0xf1a066c3e508a2 0x19ec3638c1b05f6 0x15e40e482ea8233)) (q (w 0xe143e7860903aa 0xd9c56883370232 0x1ac409e88770706 0x115402580270cfa) (w 0x1ecc23780d1019a 0x45421b80050196 0x208c01284870eea 0x46600e80b914a6))))))))) (q (q (q (q (q (q (q (q (w 0x306c1ef83e71425 0x1bfc08c849f06da 0x33422a802710ee 0x3442438775022a) (w 0x208c237804b0196 0x9400e84370172 0x37c0984025800a 0xbc421b808f08ae)) (q (w 0x2e612082c2804f 0x32e32e85d306a9 0xc7c31b83110406 0x137c38680cd8c1e) (w 0x12c400e802509ba 0x18c428b8a5481a3 0x7542bc8c010aae 0x16c42d9877f0c12))) (q (q (w 0x2f041f483e10baa 0xae421b845701d6 0x7426f84dd004a 0x10dc229802701a2) (w 0x37c256872e804f 0x1e2c04e845708a6 0x136c0028437004e 0xc1433f8234804f)) (q (w 0x4f612e83548233 0x7426f84dd0409 0xaa618f87a88393 0x974166c5bb0bad) (w 0x23b407689ae85a3 0x137c26e80d11072 0x346012801d004e 0xbee06881c9004d)))) (q (q (q (w 0x16c42d98c010efd 0xf7c1f386310baa 0xcac0e7430786ce 0x17ec1758345060a) (w 0xd1457a41cf8be6 0xc963f0855712b6 0x18240ea8579039e 0x28c46883ad0efe)) (q (w 0x9c26f84dd0ca2 0x134407680df0ee2 0x2b9c41c80d10f0a 0x7436282fb086e) (w 0x20e4183802509b6 0xae421b82fb15ce 0x1b14013801d004a 0x115406f82528147))) (q (q (w 0x27406887c30392 0x136c01380a30f16 0x1bc2013c005086e 0x114c07280ed0cfa) (w 0x1af4154409d88ae 0x27430784510de2 0x11bc0258853080a 0x3b45e6409d886e)) (q (w 0x11545c4861701ca 0x12c133809d107a 0x2084411846f10a6 0x7400284370c1e) (w 0x1e8a04ec027004a 0x115a051c18916a2 0x9421b8823102e 0xd3c16440d1804e))))) (q (q (q (q (w 0x2afc30c812d0052 0x114421b8071022a 0xe2a038c04b07ca 0x1c2439483350516) (w 0x2a2418e820317b2 0x294c584833b00e2 0xf94012801d000a 0x208c21b846f0096)) (q (w 0x76068809d004e 0x1c60e386c90e21 0x2b9c01386fb1045 0x9400e843708aa) (w 0xb1411f81a0803b 0x151c090880c804b 0x87c38b86cb038e 0x1f443df85850b06))) (q (q (w 0x1cdc08589b8804f 0x2dec406409d8192 0x28ac1c18387100a 0x408b819f08e6) (w 0x86c38b80270d7e 0x310c3c0809d0f7e 0x10dc32e833710f6 0x143df85830b0e)) (q (w 0x9e00e87d10d36 0x6fc0ea85471019 0xb8a04ec5850b06 0x143df809d0692) (w 0xab401388190c0a 0x9e00e87d10d36 0x3262c385811575 0x163c40c89990cb9)))) (q (q (q (w 0x1efc04e85830b0e 0x9c00280c9102a 0x1cac1df40d1803a 0x39609480210de6) (w 0xbac2a286091019 0x197419b80e508da 0xa8c2c1858f1032 0x3ac22b8ae7013a)) (q (w 0x2aec40a888b0f02 0x161421b85e901a2 0x161c01380050f7e 0x2062013c01d0b02) (w 0x274013865b1692 0x161c21b85e90546 0x743df85850b06 0x256c2ab4005800a))) (q (q (w 0x9e33c803c803b 0x256a01ec1170d05 0x2d445f282e104f2 0x5c2068c1d50462) (w 0x6a448a40e58b96 0x8d43128342833f 0xac407c82d48393 0x191c1f785108437)) (q (w 0x187433984f510fe 0x2be0a680ae8463 0x282a0a6c3651211 0x16cc4b2425380e6) (w 0xaa62d382348517 0x2dbc4c489150469 0x84410a826b0f42 0x1de03b8748842b)))))) (q (q (q (q (q (w 0x21fc32383ef0a29 0x6b444f821484d7 0xac60a080d4842b 0x8d217dc07b09c5) (w 0xb5416d82af034a 0x94e14e8252855f 0x30420a9c15302e1 0x133c00b42db8b32)) (q (w 0x10042eb4307897e 0xc1c15543438bb6 0xcec09e42ab897e 0xeb614382cc827b) (w 0xe7a1dfc7ab0efd 0xf1e1da83b9081a 0x15ec0d783790a75 0x6bc1bc802707df))) (q (q (w 0x101601488a8804f 0xd7a243c5ed0a6d 0x12bc437449f92ae 0x149422b44e38962) (w 0x14960bb88be8a43 0xb4c29fc34505d5 0x256c3f0454183aa 0x186401484568a9b)) (q (w 0x252c4164029858e 0x1ae22d0cb710566 0x6820a0c1410d5a 0x177e16282c7063a) (w 0x19ea0d0cc4d0341 0x1bc34686af0562 0x150630485408563 0x12dc2dc872915fd)))) (q (q (q (w 0xcac4224205840a 0x184c164461789a2 0x17c406e46139152 0x45c1c389448c5f) (w 0x19fe1488bd88c63 0x71415f84bd1199 0x7163b8861d13b2 0x6e215fc9790469)) (q (w 0x19040b1468b849a 0x3fc29b85330066 0x148c29b464186f2 0x6dc29b45238a66) (w 0x15cc3b9468d86f2 0x1a8e2b98acc8d37 0x1f12353c5730f79 0x15cc3c546ad8ae6))) (q (q (w 0x1ac6047889e8d5f 0x1eca35dc5c30aad 0x1eca35fc7cd0ae2 0x6bc36946c38ae6) (w 0x17cc29146cb86f2 0x115c25683650c9a 0x1b7606f80ff08aa 0x156236fc5670009)) (q (w 0xe3c2ad401d803a 0x1bce05380be8de3 0x182417581db057d 0x1bee2ee8948857f) (w 0x1230cc2a70c31 0x2fbc54247178ae6 0x159c401471d90fa 0x8d402b86ba8e47))))) (q (q (q (q (w 0xdc446a46bb8c02 0xafe18282be8e5f 0x8d239bc1db0655 0x1594520417f82fe) (w 0x1da626888448acb 0x1ea60b1802b16bd 0x10921e9c5c307a5 0x141a366c6cd0e3e)) (q (w 0x25437947e589d2 0x1bce55582350b9a 0x44a3f8c3050cd9 0x58406b81470fc6) (w 0x35e2d5824b04ae 0x1f8e03581770259 0xaa240bc6830dad 0xc140bf42a98c42))) (q (q (w 0x191a0bfc64d0b4e 0x1f1a41cc5a509b2 0x18c095485f87c6 0x192c154864e90e3) (w 0x76c29f42a98656 0x169c24d89148a7f 0x21de32c85d88937 0xaa2445c2870dad)) (q (w 0x170c0c1489f89a2 0x190c1998c248b87 0x7d62da81f49163 0x1a7e1a4869f1249) (w 0x1364217809707f1 0xb0a26cc5a506e2 0x299c47e48c7831e 0x44a464c609060a)))) (q (q (q (w 0x58c0b088cb8286 0x6d648a81b5049e 0x76c5558b2d0b99 0x235630485550ab2) (w 0xfd20dac3330369 0x4cc3d4808b122a 0x182429f408b82c6 0x36c254844c87eb)) (q (w 0x36e15988e50626 0x2532189c10316d1 0xab40d544a98916 0x14fe15689908357) (w 0x2dd2090c2ed0241 0x15cc34847a985e2 0xbce17986a08d23 0x722350c6071539))) (q (q (w 0x3c05741c9864e 0x9e0438026801f 0x1aa2057ca9b055d 0x160416d42af8602) (w 0x140e2c0850285b7 0x22f20fac58303e9 0x18040e246a98bee 0x22f61ff8ae8838b)) (q (w 0x73a298c9e90a61 0x2e8c38341cf8bda 0x9de51582768bdb 0x712383c045157d) (w 0xcac0bf41c58ce6 0x73e0c581ce82ff 0xc9242fc85f0bb1 0x232a192c1d50c12))))))) (q (q (q (q (q (q (w 0x95c1078161010e 0x2edc15f824b04a2 0xc942f985fb039e 0xfd20e7c4d103aa) (w 0x73c192832b0bf6 0x17ac2fb82ea839f 0x156c20985cc84af 0x75c02d80a9076e)) (q (w 0x1e41db40a9872e 0x8d431080da857f 0x25d4209c7a1060a 0x232e156851d07ea) (w 0x90c2eb48d98aea 0xc144c7811891ff 0x10b4213800c9213 0x24b60a3816e923b))) (q (q (w 0x2ba499c42b0a21 0x236435340af8f42 0x11a417a86a30ace 0x236600286af089e) (w 0x1562480c34f1201 0x143c0ed84db132a 0x142af8437113e 0x24e626886090a3a)) (q (w 0xd9443e80df0115 0x13442af86410a46 0xbbc24b851d1272 0x1a8c2b386a711b2) (w 0x24e445880050d5e 0x1abc2af82ef092e 0x159c353851d11b2 0x2cb2045c0050d46)))) (q (q (q (w 0x9e43364641884e 0x19b6002855f0306 0x1abc2af889f0936 0x1a9c28e84d10116) (w 0x126e00286a30ace 0x169c31f866d02fd 0x126c268808b0d5e 0x142b386a70d46)) (q (w 0x6d436e81628937 0x14d4612824d049e 0x157c21b844f0936 0x159c353851d09a2) (w 0xd7a0dac0050d46 0x19b4209449b872e 0x22c357844f08d2 0x1a9c28e81b512ea))) (q (q (w 0x142af86a30ace 0x202c2b188128117 0x104e0bb8126836b 0x18fe3d089f50469) (w 0x1b763cf85630f45 0x146a458c55f0d61 0x146e07589bb05da 0x26f2391c56d0e45)) (q (w 0x192a46cc0050b1e 0x137448c49398be6 0xc741a782051297 0x184c38e8029040b) (w 0x201450a8117022a 0x10dc22b845507ca 0xcdc4a584b6929b 0xa8c61a82eb0e56))))) (q (q (q (q (w 0x11426f8c1a9297 0x252c094847116e6 0x149c1b48913054e 0x14f431588d9129a) (w 0x22c39181d50c12 0x223422b845507ca 0x26ea1b4c437000a 0x1c8c04583690242)) (q (w 0x146c4464369800a 0xda6002808b06d2 0x2cfc109824505fd 0x1c8c0ea808f0abe) (w 0x141b482f11162 0xacc35d42ff8116 0xd045b883698bf6 0x15b43cf451b83aa))) (q (q (w 0x22c613c82d28d77 0x146a46cc5670f9d 0x157c33682d30146 0x14740cf853d000a) (w 0xbc417f80050abe 0xc5c5eb40a38116 0x22c417542198432 0xb1c18a82a3108a)) (q (w 0x12b4369818d0592 0x10dc43e845506ca 0x22c0ea86091802 0x7140e7451b85fe) (w 0x113c28d80eb0ee2 0x11bc26d80050abe 0x22c5bd83830146 0x1502051c43705fe)))) (q (q (q (w 0x1b2c1cb86510816 0x18ac5bd80a30b1a 0x204a051c2ff0116 0xa438e8613040a) (w 0x285408b81150b1e 0xf9417f851f0c56 0x203443e843708aa 0x1dfa0e2c0050ace)) (q (w 0x22c2b381c50d8a 0x71600280a311b2 0x3ac2b38ba30efd 0x28c46c81c501be) (w 0xb8a051c08b000a 0x191431f81cd041a 0x14ec243818b0c86 0xbb415681ad0a6e))) (q (q (w 0x10dc48b8269065e 0x28c17f808b0abe 0x37c5b141c5800a 0x22c17f80a3038a) (w 0x28e15382c68117 0x1f620e2c20306b1 0x73e0a582c9033a 0x72a102c11708e1)) (q (w 0x1b4436381cb8086 0xd6418b831d04c2 0x2b12106c2951172 0x23042488523006e) (w 0xbfe28e857506ea 0x2212205c42b0a19 0x2d2a243c0fb088a 0x146e0ef839700ea)))))) (q (q (q (q (q (w 0xb2201bc03708cd 0x20da0f4c35b03d2 0xb9a31fc61d0fce 0x2a2a322c189030e) (w 0x1b5c3fa82818502 0x1fbc34181e90b1e 0x1c762488aec8cdb 0xd623f3c76d0992)) (q (w 0x4343a448b9852a 0x1db428d87a5111e 0x182417a8645108a 0x1a0c101491789ae) (w 0x2a1c14a869106b2 0x19b6045866d122e 0x1a4336831503d1 0x4b408b811500d6))) (q (q (w 0xd5c445835883d3 0x1a8c297466d8406 0x7c3ae82ff0f76 0x1f1433686830042) (w 0x1edc3f8809b046e 0x18ac09681e90f7e 0x191408b81150116 0x22e20f4c60905ea)) (q (w 0x4b403486830406 0x1f442c687f1046e 0x45c32281e90f66 0x182417a862b022a) (w 0x15c43bb41e9824e 0x193c3f585910ebb 0x89426883330552 0x193e30486450fe2)))) (q (q (q (w 0x1f9e26488450fcd 0xbdc5ae81db0551 0xb1416482a3032a 0x14f426487e7062a) (w 0x150a154c6090c8a 0x14442d3841f0d46 0x1aa417384db0d4a 0x192c2c885f50bee)) (q (w 0x13243048aef1272 0xa8c39b82e68d4b 0xaa43528315058a 0x193c304864502ee) (w 0x17dc0bf42a985ea 0x6fc3f5864f85ce 0x13440f981f1032a 0x1fc41128573052a))) (q (q (w 0x2d72352c6090c8a 0x7c40ca81bf0c9e 0x1fc414a822503e6 0x193e30486450d5a) (w 0x19342c883ad102d 0xb9c19b85f706aa 0x7c40c981bf05c2 0x15cc14a869103e6)) (q (w 0x193c3f883330c12 0xbd432284c90ce6 0x1f0415486a50c12 0x7a409181150116) (w 0x146c3a8412385ea 0xccc04a8163021a 0x13243f8875b111e 0x191409187c902ee))))) (q (q (q (q (w 0x18240f482f50116 0x44c46e8b668247 0x51c0a180d7014e 0x2540b08163017e) (w 0x19143f840d78666 0x134406b81138c12 0xaa6045875f0866 0x2fc0b081650a19)) (q (w 0x229a327c0950866 0x65448782c7037e 0xbfc32787628d4b 0x17435284c90922) (w 0xccc089860900d6 0xbd415482f50226 0x48c094806b00ba 0x11c421a89fc8227))) (q (q (w 0x10cc28684db1062 0x1f243ad84c90922 0x48c094806b0226 0x146c39d41138116) (w 0xccc04a8163021a 0x13243c587f1111e 0x44c3db81770eb2 0x44e0f482f50116)) (q (w 0x48e27980a702e5 0x7a625e84cd16cd 0xaa628e85751181 0x10d62d2837b0a71) (w 0x1dd435282ff0ef9 0x1de417a86090ee6 0x83a089c1130116 0x9b411a44cd96da)))) (q (q (q (w 0x193e14381ce84db 0x155c3f083f512b5 0x182432589390bee 0x10342ae46a583aa) (w 0x2aac2ab46a99556 0x26418282568d5b 0x43451c81630c9a 0x193401a8ba68e6f)) (q (w 0x13240868a3902c6 0x4b413f8ab2806b 0xa4410147e786b6 0xa7e14f87e68fe3) (w 0x1f9e28e81af1241 0xcdc2d8882d05d5 0xbac00a8304908b 0x146c15180d70e7e))) (q (q (w 0x194163875f0866 0x19b4341801b003e 0x134430487ef0fea 0x17cc192401b80ba) (w 0x59e0b0864d02ce 0x83c0de824f04a2 0xcdc01a835904fe 0x75430482eb0a82)) (q (w 0x63420a84cc837b 0x17ec41682c70fc2 0x6a266c1d50546 0x133426881d5037a) (w 0xa7c18a831d00ba 0x49c0968115022e 0x155a00dc1d50116 0xf9c5e341bd8a9a)))))))) (q (q (q (q (q (q (w 0x2464141852f0a5a 0xa7e2f085e50576 0xeb45ed8b8513bd 0x30d433e86d50b76) (w 0x52c18b829f14ba 0xd522a6c117022a 0x153608b854d0c9e 0x156c0b18c3702c1)) (q (w 0x1bcc04a8b8b04a6 0x1534094805d060a 0xcdc19f87eb1382 0x1fbc17583f50a82) (w 0x1e5c3fa860903aa 0x260c03f835e867f 0x17ec15a84cd0fc2 0x18243af8797067e))) (q (q (w 0x223c1298748867f 0x1ec43b68737060a 0x156c1cb83628c9f 0x197426d85b1064a) (w 0x1bce0ea85e11232 0x1d8c3b3856d0a99 0x31c2f986ac8e6f 0x83c128824f0c9a)) (q (w 0x23414e81d50c12 0x1d9e2a6879e8d5b 0x1ab418287a70d76 0x193c19b83f50e6e) (w 0x22c19f82eb0a82 0x59a356c1d50c12 0xb1a0b3c24b0492 0x59c107818d0de6)))) (q (q (q (w 0x193c19b888f006a 0x62c0de416783aa 0x4a402e8167060a 0xbac1fa85410d5a) (w 0x18240ea84d1067e 0x21c1af41678116 0xad426687e11306 0x92630481890bf6)) (q (w 0x1e9c35d87670f61 0x83c02e81290656 0xb241aa818d04fe 0x15040b38337062a) (w 0x18240ea82eb07ea 0xd7c3f041678492 0x8b40de424986c6 0x6f60ea86090316))) (q (q (w 0x59a19fc8b11801 0x6e2c7801b02ee 0x5ac1f9815108c9 0x2f8c3f0827b0d6e) (w 0xfd42fd85fd105a 0x754199832b060a 0x13243c786a50992 0x94c3ad41678b1e)) (q (w 0xc1401a880f0ea2 0x18241758541066e 0x223c2c7878f03aa 0x20c41f98b4e899b) (w 0x17f432683250a0a 0x132426685f70bf6 0x54444244cd8b1e 0xc9413d850502d6))))) (q (q (q (q (w 0x23242fd85fd105a 0x190c199832b060a 0x13243c781d5099a 0x6c3e481670b1e) (w 0xa9414f401b8116 0xf4a0a8c2c9058e 0x59e33986170c7e 0x6c089429f8992)) (q (w 0xc9636b81ce8037 0xcec199c34f039d 0x49c08a803c87a7 0xf61628a5d069e) (w 0x13361ab87f106b5 0x6e08985790035 0x17841538283102d 0x141616482c7069e))) (q (q (w 0xaec297c0210a5d 0xf4341812d0bca 0xcec10183d3039e 0x133410b86d68577) (w 0x185e34184cd8cda 0x18fe37286b302f1 0x2a62bc807b0151 0x1e9408684870491)) (q (w 0x12442bc87710152 0x28bc328808b0ef2 0x2d1a00dc1130036 0xb12089c31506a6) (w 0x17ec5b8466d854a 0xe0c2d883370aba 0x11c423a8857104e 0x3ec3a846a58c12)))) (q (q (q (w 0x51459785ac8d5b 0xa7414d823511fa 0x1ace07d89288b5b 0xb2235bc42b16cd) (w 0x20d2372c31d11ee 0x124459046f38922 0x1bce26486f30e6f 0xf6c009801706b9)) (q (w 0x185a1bfc37f06f6 0x384073812500c6 0x1fc626d87128ecf 0x205e24880a90f49) (w 0x39c08b811f0c2d 0x6f440b461781c2 0x6f632880df0af2 0x22141cb85f90fc1))) (q (q (w 0x1f8624885790f4a 0xd520dec1bd0035 0x1d9c19b81f30582 0x1e9c3c5807d052a) (w 0x20b60ef88a2902f 0x20b406f88170f49 0x124417f88850d46 0xbd400d80df0c12)) (q (w 0x251c0e041bd837a 0x1d7c06bc43301ae 0x494266868300be 0x38407380df00ba) (w 0x205e3cb87ef09a2 0x5dc3af808d01ad 0x134406f88170256 0x22c3f786170f2e)))))) (q (q (q (q (w 0xf8c2eb40d78036 0xce432c8bc71666 0x6fc1aa86a50676 0x7cc0f882c1031e) (w 0x1edc14a85730ece 0x1fbc30b80d705ea 0x35e00d808b037a 0x6f624882ff1069)) (q (w 0x24c30bc1430e7d 0x21c2352c15f02c6 0x37c3f04817822e 0x20d604587c90f1e) (w 0x12443d2882d1109 0x37c41a82f510e3 0x1e3c04587c90036 0x110c48540d781ae))) (q (q (w 0x28b241ac4d70c3e 0x222e1ad83570672 0x21c2453c58f0f61 0xbd40de86730f62) (w 0x6c06f87b10fc2 0x19cc37941bd81ae 0x6f600d80df037a 0x59a379c149002d)) (q (w 0x6f43cb87f509a2 0x2d2206bc0d70116 0x10f423841678312 0x190400941bd89ba) (w 0x1184562844306de 0x37c24887e18f4a 0x1de426487710036 0x150a00dc08b01ae)))) (q (q (w 0x191c28a8591083e 0x34617880d081af 0x1cec0ca82ff0e79 0x21c6081801a85ff) (w 0x1d62458c4190a19 0x7f245cc2950532 0x2b1c39d41fd85e2 0x1d4c1ae86af05fe)) (w 0x1114562813300ba 0x2ff910a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6980034645),(3,220453289377796),(6,119860593524869),(7,14698045584),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,1139537711398584407),(14,76775866388575340004229286),(18,722987208043732520057752944644),(19,1135033011521355909),(20,247613700556247612207537471494),(21,990910677895028869),(22,118759605084293),(26,1139536064346030213),(27,8117540287062857785477),(30,1002761960408120516797352058900),(39,139652608172158),(43,1040433780048076967),(54,1035947774888738918),(56,262470492037476321796867547142),(59,76773025234156882953797758),(62,135252682408099),(68,7305671841799350550630),(69,16979255381),(77,140199007846440),(78,92919940604008),(79,5476443726140886613743508215889926),(81,29139474219027),(84,1144041313442013319),(86,13893091503),(87,76471347307691621823561876),(92,490925348289396781),(100,8389484597),(101,572024230200721468),(102,1819524076835520565),(104,139653480259737),(107,77380587633858431832358953),(109,619039843447665090482360778939),(114,1076486769678467226),(119,8523368653935823323305),(120,3099287203109908037636),(137,76473782453511248071335969),(140,122057469034658),(144,15503630505),(145,13893091473),(155,1031445275444158597),(157,959367887042322580),(158,69827176136751),(159,752161617890566214),(160,161084493742107),(164,1126021967399051411),(165,55528894341140),(166,887277852243435580),(168,21103644626025583317729963198636130324),(169,999903583565627533),(171,468430991464464431),(179,17114120355),(186,486445941139071012),(189,140752254050512),(190,127008962699433),(191,9335178527112722497698),(192,56631627399206),(193,1071984270167023791),(207,9335097462319832473769),(208,262473513614020486333089488900),(209,10773348927599370608644),(213,117110136447109),(218,1144040764491153513),(220,810742502202318980),(221,1026915284316102788),(222,69825095983126),(224,9335043388884110295188),(226,14905541226987331616800),(227,1324083581899038726),(228,1148517422460141730),(229,1324114368627269641),(231,32040260732335680246677510),(232,1148544910921973926),(240,1035923583082487942),(244,1139532215988371540),(250,4095641104608263618604),(252,69827377856572),(253,262470492037476331143924383783),(254,127004935659667),(256,1107983376008478752),(257,1819524075560099884),(258,423386199231766535),(260,468429893160902701),(261,162179173105668),(262,2150187988282423767324715278041097),(266,76473118411300978417803400),(268,30225322444884697820577798),(269,103366442524819),(270,37480611523167832051925012),(272,563000534983155748),(273,4649056922773817245740),(277,118761551593620),(280,140204712952028),(281,554003234286264358),(282,102266259734690),(292,70126220694607953212260484),(297,95119098388615),(299,16845881510),(302,69827176046639),(305,122060555886737),(306,59380607877137),(308,125906699329705),(309,9445872513899271258328),(310,860289795288826018),(312,135252279730351),(315,257522057164271571864060805156),(318,1071953480082833553),(320,69822142816288),(321,69827176153135),(325,572024779621326918),(327,32988368936977),(331,468396903651024913),(335,1148557008704282786),(336,572014334193483838),(340,127008962683044),(341,995408781038223412),(343,135252279730324),(344,122515277854998205340307488280559128461316),(349,1416241617112281731390511120477174665379463174),(350,981897982156111924),(351,8560262142083242074247),(358,572016533283668015),(360,572024230133956655),(361,1144041314314469545),(365,4612176960270029504558),(368,12752191654),(372,101167217877125),(377,12148088985),(379,828760199112147046),(381,8560118008751278293127),(383,42041521138170886929214143251797278773),(384,101167217795220),(386,12819202210),(387,14832746643),(389,1135011022027194523),(391,1108009767241474203),(392,68727664451629),(393,84122639843412),(402,122105418945713875579994118),(403,103915996954786),(405,139100905914530),(409,262473816029974357023912001542),(410,572014334193680422),(415,1144041314314608809),(416,140200551743650),(417,59380607868976),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(436,77077581330112742876848290),(441,972890232742617221),(447,1031444175731146949),(448,382843355748802585),(463,1035945575865442438),(470,69826236973103),(479,8486186890875520991256),(482,140200484683942),(483,70126184012817578937352326),(485,923326993851793540),(487,468430992672546863),(488,932334193106534532),(489,314468810239232436302633926662),(490,101552757571491346751102985),(491,986377388634980484),(492,14899929301),(493,119860593524899),(501,9445872495206566863053),(503,129757741392005),(506,15503605935),(507,130307430121613),(514,3136216737647807332357),(515,139100301541428),(517,999920078052515985),(519,140752254075087),(521,13745371906065),(538,9335083949870810767524),(540,314474553411832532015380021308),(549,3837314625581896466439),(550,981902380739747986),(572,544758000333760900843413717028),(574,122060287959238),(577,14497276111),(579,139102718173331),(589,1040440926202380420),(591,74356280539201229489848452),(592,52232909922324),(596,15503941847),(610,16980336855),(614,1819524075560017952),(620,139103590523025),(625,309517049787042102961060036652),(640,55528894382125),(641,4021845121114304888878),(642,314468808468223397040589160452),(643,981897982156013608),(653,15503335559),(656,3726688205987186515988),(657,626467786025566774630070681732),(658,4026736657),(663,3837377684772436910085),(664,558503534774689840),(671,125906229338245),(672,1144041314314502313),(673,59380607877161),(678,21103644626025583317729963197360955412),(679,1148557009710989502),(681,68727664844845),(685,1071984270166769830),(690,486445391383175204),(703,135252681318439),(708,118209849270420),(709,468418345805676589),(710,98964503232564),(711,2089213),(720,631419546256333135840313393314),(721,13429788191944442740780),(726,626466576767534619442185257105),(727,138554371571884),(737,1148545463832322223),(739,139654017630414),(740,139654017630382),(741,16040902799),(742,139654017433774),(744,572025879468318782),(751,88255274419400942389723140),(758,67103500537873192738504744),(777,247613700556279139054196506630),(779,954848342147366996),(780,247613700556247612757293187076),(781,68726725247029),(786,1148555905367113890),(788,1144052860663316666),(790,30225949706237499448532996),(791,1112504567017406611),(792,4058752127208035393543),(797,9076838541688271585446),(799,32039854985043495440547856),(800,14765719759),(802,16510288035),(804,9335043388884110295149),(807,345768926251974324475483005514697197731856),(809,9334912788343341523106),(819,972894627433259077),(820,139102651064468),(822,32989308690452),(823,8412706192894945697940),(827,213856219611140),(828,16913375373),(829,216055242866692),(830,218254266122244),(831,32038674262801896630968326),(832,1751958533056086060),(833,222652312633348),(834,3318039),(835,224851335888900),(836,945855437886095507),(837,851279296895164548),(838,1044961022799421573),(839,3318025),(840,876585),(841,17614360255194815450199064448174727207),(842,127006345175193),(843,3318029),(844,3318031),(845,92369178140696),(846,88859885128368867581952006),(847,140204511641822),(848,8560329703775375245478),(849,15302197353),(850,66498742345049960996716628),(851,126455112343654),(852,628947897418293169825456177318),(853,9298203974172413624516),(854,7859123705255805616180),(855,11275624553),(856,1044936279962443929),(857,120960574783635),(858,3318049),(859,8043735294171023548500),(861,15302156393),(862,3252517),(863,1026919682362122292),(865,98967321649204),(866,1384601),(868,3252519),(869,127008962322565),(870,1328606425530335248),(871,3350823),(872,1769972931565568044),(873,1040457421158686884),(874,1783483730447679532),(875,1819512527668027438),(876,1819512527466643500),(877,1842030525603495980),(878,126459139350633),(879,6912925781),(880,1751958535203831884),(881,1769972933713313868),(882,29140078297108),(883,37480611392548597437677612),(884,16980025497),(885,9445768893167844687974),(886,8389492795),(888,1071984270166843558),(889,9224371956932157210771),(890,6198795139782940868648),(891,1062975421309026341),(892,3252549),(893,69825901387870),(894,3318085),(896,10268868753),(898,3252551),(899,3689691127350883926025),(900,3318087),(902,1824016129241759820),(903,218259904036963),(904,1783483732595425356),(905,140752388325521),(906,815235105438089240),(907,5839167529),(908,9408965512754081022142),(910,140752254050449),(911,3318097),(913,15436906601),(914,32040297616812779986280454),(915,103914922221588),(916,3318109),(918,3318111),(919,1139538264443338957),(921,792729751416569992),(922,815235655193903188),(923,125908847075476),(925,756685010740740136),(926,1026900988382969956),(927,954843394345042004),(928,1134987379439861884),(930,9372085538152712339582),(932,1143994578694602878),(933,963850593599782998),(934,1035908187637710950),(935,684627416702812184),(936,810728206269186100),(937,10268868743),(938,125908376821907),(939,105015844151461),(942,486444288650321940),(947,38387305721221424638763017),(948,17114833084),(951,810742502202318997),(955,3984965149811403989012),(961,2150185509078721687464053985058853),(964,60480052568102),(966,56631627014151),(968,69218973125734253294755900),(969,3984965149812410720297),(970,1837528577726980174),(972,92919001415815),(974,127005942497455),(976,1139514621721690274),(978,1139527814585942150),(980,1044928033289609351),(981,69825901404230),(983,68726255427661),(986,3837377668281373466665),(992,391835709247488007),(995,37480722248671019093557292),(1001,140202699489415),(1004,262461424171356899302904479748),(1005,262461424171356899304313880582),(1006,144128933447737351),(1007,1044962122311188646),(1008,9335043411976605941908),(1009,22541666254865),(1010,1004415980292866088),(1011,8560329707623531487365),(1016,140752253493343),(1022,68725584339004),(1027,563017031013433421),(1031,4160954385),(1035,391835709717291015),(1037,140752388325591),(1039,135252682408117),(1040,69827377741886),(1041,51682885672982),(1042,68726255534148),(1043,69825297276990),(1044,382838957635182617),(1045,828732157404700766),(1046,127007754485895),(1047,69827176489022),(1048,122609238179892),(1049,51682885394454),(1050,139103120875733),(1051,1153061709319864540),(1052,1153060609606852813),(1053,1148539965267435730),(1054,69827377725500),(1055,103366240919692),(1056,495453140528439366),(1057,1580821749363753036),(1058,9076843046383383339071),(1059,9335043388883439091857),(1060,60480052396080),(1061,17114267814),(1062,17114267826),(1063,9076843046387410722982),(1064,15503909077),(1065,69827377872990),(1066,135254360342681),(1067,572017632124526614),(1068,118761551708365),(1069,69827377872958),(1070,34087612129297),(1071,2515291170608515873905359559458860),(1072,1761415),(1073,7859141737249454276770),(1074,1112492474403037332),(1075,990910679573176468),(1076,1139548159443697773),(1077,140202229817542),(1078,9371635122109512581172),(1079,32039854985043497118449708),(1080,9335092949921024876631),(1081,959370087072440467),(1082,968383332164452484),(1083,4685941421315644186672),(1084,140200484733106),(1085,104465954054279),(1086,47834460618772),(1087,9445872513899271258316),(1088,1153060609606779061),(1089,84122639433780),(1090,1139529467276443796),(1091,101715093651496),(1092,8043748802220791185540),(1093,14905541226988136898592),(1094,125354526973976),(1095,1745043),(1096,1071984270166769833),(1097,139100570427540),(1098,104465954103465),(1099,139102516584617),(1100,990909029164671124),(1101,66498779274588898083504276),(1102,1108004270018969779),(1103,1153060608197116066),(1104,14497276102),(1105,14161477798),(1106,9335052421375286984858),(1107,16979878014),(1108,382843355748802580),(1109,69825901346878),(1110,140754468946101),(1111,9076843046387410583687),(1112,1076481271717822671),(1113,572008835561537558),(1114,118209849475238),(1115,14429913251),(1116,11275468849),(1117,118761551667348),(1118,69824827498575),(1119,4026794001),(1120,1044961022799683748),(1121,45633759518740),(1122,9445881522749001547998),(1123,270245118056177705),(1125,626467786099367271621543239842),(1126,77380587633858430155210914),(1127,631423777164660349730556756038),(1128,32040223973969267557703684),(1129,554002134774620196),(1130,76775349875234927328035014),(1131,9335160511064610136211),(1132,126455917649972),(1133,468396903785209861),(1135,463926291520200745),(1136,3984965149814021595204),(1137,14631444615),(1138,1126026915603955899),(1139,3837377660034230853670),(1140,454892702644117542),(1141,7859069664260307075112),(1142,69827377856604),(1143,5132058759699407531524040141357188),(1144,68723033899040),(1145,8389607469),(1146,70126147164337935236415580),(1148,57180980633648),(1149,103366442524836),(1151,495453137709432877),(1152,553977392339886100),(1153,563000536660877337),(1154,68725651185684),(1155,4612172464368527114300),(1156,122057334734993),(1158,140202498285778),(1159,55528894308390),(1160,828761849185280148),(1161,382835108740366361),(1162,9335097462319832473764),(1164,69825297104947),(1165,1107989974287294630),(1166,14631444613),(1167,122604070322238),(1168,8560320698775009263749),(1169,68727664844892),(1170,140204511707358),(1171,238708374114467845),(1173,68725651243059),(1174,14899962046),(1175,1126035161941188755),(1176,120960977436820),(1177,1153043565163176081),(1178,113260906021007),(1179,32988100558865),(1181,14765711568),(1182,1044961022799618212),(1183,990910679572062229),(1184,8560262142083107954821),(1185,1035926878865449012),(1186,4058752127208035762198),(1187,936844941103079560),(1188,69827176489054),(1191,118761685827731),(1192,140204712812734),(1193,1062975421308764229),(1194,495453140528439334),(1197,139654017376430),(1199,468400752277233669),(1200,8486452634594114289798),(1201,66498779220541854063067284),(1203,140752254075085),(1204,140754468667597),(1205,626468994951359375908892221589),(1206,68727664844860),(1207,563007134804508708),(1208,972894630654935133),(1211,121504558719036),(1212,1126004373065261234),(1213,262470492037476330044412796974),(1214,99517145055293),(1216,1035944471051493460),(1217,9076843046387410083975),(1218,122604070346814),(1219,69827377815646),(1221,8781690634858913120422),(1222,1107986675349397639),(1225,127006345199797),(1227,8560329700476370092167),(1228,12349390911),(1229,12348547111),(1230,4161011729),(1231,572016533284118576),(1232,14899675311),(1234,990895283188695173),(1236,1139531664621265005),(1237,1071978770998018193),(1240,17114267829),(1241,1130533264211607716),(1242,1761487),(1243,17114243225),(1245,125356406022196),(1246,139653278580841),(1247,138553766936681),(1250,454896551270432809),(1251,68726255165481),(1253,846777897163571333),(1254,1747442840008957956),(1255,4612172464368527310884),(1257,130307430383781),(1258,563000534983155732),(1259,387322213545590788),(1260,9445881522749001416894),(1261,131407545172016),(1262,752191854459879465),(1264,7822234720708013883476),(1265,122060556402833),(1266,563007134804615245),(1267,4026867744),(1269,130857387729111),(1270,14429888659),(1275,1135008823070654488),(1276,120960709206197),(1277,1139548160517644476),(1278,1139529467276443853),(1279,3837377674879047172133),(1281,1144034165945630846),(1283,123616465476733266517180420),(1286,7181500496),(1287,12349464742),(1291,16912310332),(1292,69827377799228),(1294,118761685901510),(1295,68725651243067),(1296,468430992672415785),(1297,103366241058964),(1298,127008492937429),(1299,3099395315889445421062),(1301,58830852235300),(1304,122060556378257),(1306,4612154448320146350157),(1308,1067478470777864340),(1309,468430992672219143),(1310,468430992873758767),(1311,382828510462550021),(1313,1139536062198382740),(1314,1837514832556367876),(1315,1459212464192790532),(1316,486445941273698372),(1317,468429892825489444),(1318,118210252128422),(1319,139102516584612),(1320,8523702366),(1321,8523595835),(1323,77078097870495646521802942),(1325,1153060609606778989),(1326,454892702778163205),(1327,69827377455136),(1328,4501496501875354517541),(1330,108312969494662),(1332,68916630846242718391238756),(1334,1026940575633997924),(1335,3837377657284981891077),(1336,752158315597078536),(1337,990909030104334517),(1338,76473265944723366846775390),(1340,1108007568621101235),(1341,3837386660635610390535),(1342,58830852235332),(1343,69826370846779),(1347,29140078370836),(1350,981902380337037398),(1352,1035949972837957799),(1354,8560329700476840444040),(1355,3984965149812410654761),(1356,563007134804607024),(1359,68722698330144),(1360,127008492945623),(1361,1044953874766020741),(1362,70126110225840185393381574),(1363,8523395679932774629508),(1365,139654017458350),(1366,1026922432013565992),(1367,3837386693622704234528),(1368,1468220762757849127),(1373,68727664902197),(1374,8117526753722108256404),(1377,140752388292815),(1378,1139529467276329108),(1380,563007134804508732),(1381,563007134804508725),(1383,104465954103431),(1385,4021858607171692167176),(1386,7785255666367503343748),(1387,1148557009711120606),(1389,8412674663849263308932),(1391,69826236964912),(1392,130300651561008),(1393,756688860038086696),(1394,815243901531111464),(1397,125908847075538),(1400,1031425481885761669),(1401,59380540940324),(1403,120960776315013),(1405,1148545463832297679),(1406,108307734503444),(1408,1040450275608510662),(1409,1031443076219551892),(1410,70126147096801536703266948),(1413,1062977070777933988),(1414,972894631594926228),(1415,47833453633555),(1416,972894631259308180),(1417,37783470230429187420225597),(1418,1153042465382195281),(1419,1062976521022226645),(1421,98967322140813),(1422,122060556402893),(1423,69827377815614),(1425,1031445275242569881),(1426,990910679572709523),(1428,1031443076219043987),(1432,122060287901901),(1433,60480119504937),(1434,69825297104943),(1436,1062977070777794597),(1437,262474420123940274566078980100),(1438,135254628827351),(1440,423386199231766547),(1441,118759605084295),(1442,4161241129),(1444,17114218662),(1446,8560262142083107987609),(1447,1139529467276443844),(1448,127005942497449),(1449,7859141737249454194841),(1450,120960776274015),(1451,101167217803412),(1452,12349284500),(1454,139103522766948),(1456,103366241099924),(1457,125906229469332),(1459,981901280825409620),(1464,1040435979876712614),(1465,47834460635158),(1467,887308094182588581),(1468,88859885128367218314510342),(1469,127008962560169),(1471,981897982155882520),(1474,69826371084375),(1477,8560068465856640852101),(1478,122060220711065),(1481,122604070322279),(1483,135254830145746),(1484,14899929286),(1487,114906347962472),(1488,468429893161033796),(1489,11342651540),(1497,563007134804443172),(1498,981897982155816976),(1499,139105000063164),(1500,57179973738535),(1501,140754602918095),(1503,563005484463202345),(1506,68726724984891),(1507,314468810017979606455237853228),(1510,32038674249289996760563716),(1511,1697280620208058318852),(1514,1475820599486753849348),(1515,247606143699950350403966746630),(1516,32038674249289998237229062),(1518,495453140528029734),(1519,122060287959187),(1520,454892702778335252),(1523,130306893258900),(1524,3911128627875431432268),(1525,572024230133956687),(1526,32644834507263269157642261),(1528,103366241099940),(1529,8560329705974398263431),(1532,990909029164458132),(1533,120960574496901),(1534,140754468831420),(1537,572025878461669447),(1539,382835107062530056),(1543,2150183033198901380137632523296789),(1550,549493036112404539),(1551,37782842978067640652111918),(1552,1071984270166999206),(1553,68726725271643),(1556,549493036447842323),(1559,122058542735495),(1560,68725584339012),(1562,1842020078028251140),(1566,68726724976693),(1570,104465752727718),(1575,68726725238869),(1576,97927603561242183510564868),(1578,3837377684775725506565),(1582,8523726907),(1586,135252682383529),(1589,13429788191944442781740),(1593,122060556378320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc464c0310265 0x6c24b8ba3158a 0x22c44142ff90e2 0x23243a848718036) (w 0x124c5628885088a 0x6c43887530036 0x28405f42ff85fe 0x23260ba89c490e3)) (q (w 0x6543da893f0591 0x8341a7815091bb 0x7cc02e813301be 0xa5418e819511d2) (w 0xe5c2ba88d482a3 0x5443f583130a3a 0x134406887b70ae6 0x22c29e87ef0fea))) (q (q (w 0x57c3a9861681a3 0x125c068802b8056 0x34604584d1062a 0x1e6409880830e7d) (w 0x2d4415182c501be 0x23a2098c2f103fa 0x6a0a8c9c50afe 0xfc3ed457f892e)) (q (w 0x185e06f8313150e 0x1cfc32180310a71 0x95c3a982b501ae 0x7cc0ed83f5031a) (w 0x4cc015805d0656 0x14743cb87ef0c2e 0x1edc14a81510fd6 0x15fc04586090262)))) (q (q (q (w 0xcdc19d857309a2 0x4c43db829506aa 0xbfc3fa87c901a2 0x254a015c08b0036) (w 0xa9c51340318b22 0x110c22f40d18592 0x17406041318982 0xf6c22185fe8183)) (q (w 0x23320a8c1890316 0x1e4a1a5c61d0696 0x12544fe44c186ca 0x7741cd855c8aff) (w 0x10b428541dd8b8a 0xf6c1b045c58922 0x17d441c80130c2f 0xdfc5a78487026e))) (q (q (w 0x2ac20e46438992 0x4cc2228ad48ea7 0x1644464479988c2 0x6543258837062a) (w 0x2fec3cc464b8c3a 0x125415f4799892a 0x15940f28788857f 0x40c26b879883cb)) (q (w 0x7cc0e581ec8f33 0x2b7c2d981e4906f 0x232608184649073 0x232246ac60d14b5) (w 0x77400948c986ea 0x2b7c63585d891d3 0x125458148f78b66 0x242e133822291fb))))) (q (q (q (q (w 0x23564a488d515bd 0x1ed248bc2a310f1 0x3460ca89c501a2 0x1ed626b8a3913f5) (w 0x2102494c069124d 0x2a5a49cc5b5070a 0x40c233494b8b2e 0x26aa4a9c495129b)) (q (w 0xe0c42380c504de 0x4ac23980df00ba 0x9be21480a7024e 0xdd424a84d71299) (w 0x25361ba8bf88853 0xee24abc5b31709 0xdd424a808f0af6 0x25762fc872e92b3))) (q (q (w 0xeca05ac0b506b5 0x8521d9c57b06ea 0x3f43a742158af6 0xb8444a81d3015e) (w 0x25960d582ed0ee2 0x25ce2f1846b0a89 0x14be493819d0a5d 0x14ac0c683651135)) (q (w 0x1464326859115e6 0x226e2bd88c08a57 0x1d541ba849b0769 0x6143f38495011e) (w 0x159c3bf449b8552 0x4c4ae857e8fcf 0x4c41da840d073e 0xdd424a808f12b2)))) (q (q (q (w 0x249e00683608aff 0x7340e98a69015d 0x6a4acc1ab05da 0x126e154849b035a) (w 0x14ac0c685f508f1 0x11e608785191446 0x35a04dc62b0135 0xfac3a2495d8c3a)) (q (w 0x1324207851501ae 0x1eec3d587c487d7 0x1d1662e8692881f 0x10941ad80b303e5) (w 0x1f1c38d82430482 0x2ccc1f188bd0dc6 0x16cc14a8b8515be 0x192c37587ce92eb))) (q (q (w 0x132431588130ce6 0x836282820c8c97 0x14163e7810f1485 0x132430e867304d5) (w 0x1bae3c5879884d7 0x80c38d880f0849 0x165c2ca870d0dc6 0x1f924bfc5d70bb2)) (q (w 0xebc286864106de 0x2e144bf88b90866 0x1f1420785b30706 0x15f43dd89390136) (w 0x1dcc24884c90f7e 0x254204dc6eb0ace 0x1eca1a5c6730696 0x25ac29c864d0e4e)))))) (q (q (q (q (q (w 0x103e06f85f90bea 0x103c2d286410a0d 0xdd457587370262 0x26e26484910136) (w 0x11e2207c5e5079d 0xf540f944798662 0x1f1c37182410e36 0x2b7c2ec83e3117a)) (q (w 0x24321eac5b3170a 0x238c1cf46eb8886 0x4c41dc83b5084e 0x237c0f9836500ba) (w 0x1d121cfc491032a 0x25545c285970b2a 0x1f5c4a18adf0f56 0x176238dc691052a))) (q (q (w 0x1c9e2d988d5162a 0x1d161dc8053075d 0xa544ae872707d5 0x1c6a1f5c4910992) (w 0x1324234839f08f2 0x159c2be83eb0ce6 0x202a1cfc09b052a 0xfac339839f12ea)) (q (w 0x26c2b3862b0d22 0x12442b380d6873f 0xe7c2648aeb0bea 0x10a43c340d78136) (w 0x1934126876e87d7 0xfac56f85910a72 0xfae14a83750572 0x193223cc86d0f0d)))) (q (q (q (w 0x4c2d284350d16 0x1e447183b10722 0x4c45fd8b230ea2 0x17e42fa849106ea) (w 0x10d62648aeb088a 0x10d43ba8ae112d5 0x22c14a83eb08f2 0x17e42fa83750e6e)) (q (w 0x228a1f5c4c915d6 0x4dc0bf874903b2 0x10d622285f50f62 0x11e608e82b905ea) (w 0x16c41c884f30ea5 0x1d242eb80130d17 0x25ac08885910b4a 0xf5402784790fae))) (q (q (w 0x19cc1f58691052a 0x1cdc098844501ae 0xe7c28f837515d6 0x159c04d84c90922) (w 0xe44036409b8c56 0x110c1b788e3057e 0x1e8c4428ac50f4a 0x83206bc1030922)) (q (w 0x243c0f980630ece 0x141414a8a6f032a 0x200c32580d70efe 0x20343de86a70afa) (w 0xd1417240d78136 0x1e8c15c82f502fe 0x2bac2fe85f50bde 0x26c06b84290992))))) (q (q (q (q (w 0x1b4471868a841b 0x16442d283610bae 0x8343e7896b0222 0x1cdc0988445052a) (w 0x124406b837515d6 0x1a9c3de87a30992 0xa9c33d409b8136 0x195c0e385e90d8e)) (q (w 0x165403840d7879e 0x8c2038c5d51772 0x171443f41118992 0x1e1c30e867309ea) (w 0x4e407b8076841b 0xbc42498135005a 0x83404d849304d6 0x66c3ba402d8992))) (q (q (w 0xcec4b28bd904ee 0x1e040f183370672 0x1dc5aa88aa80ef 0x2e141c38071083e) (w 0x78c3d5893912aa 0x16cc28c87810992 0x1de1488ade80e3 0x2e141c38bd90a06)) (q (w 0x16cc3d5893912aa 0x1c2106c33b0672 0xb4362877d0922 0x2ba016c7230136) (w 0x2f32038c89501fa 0x16fc280878d022a 0x198452989191166 0x2bc0738a5c815f)))) (q (q (q (w 0xd1432940af9232 0x2be52880ae8463 0x9ae07080e70d05 0x25544208387179d) (w 0x10f41818c1c84ef 0x19f43778711067a 0xe1c23a4007800e 0x10fc5a042bf822e)) (q (w 0x14bc07383328607 0xa9c070803c8667 0xcc4087852a807b 0x24fc524433d89ae) (w 0x1c3418595064a 0xf419240078a32 0xf3c248800701c2 0x1e40c89390a32))) (q (q (w 0x10c09480df0f49 0xfc08b83870302 0xf41998006807b 0xf3c26481111032) (w 0xb439188a70a32 0x18ac19e858c800f 0x1c43a443258c3a 0x1f5c17681ab10f6)) (q (w 0xcdc4538007064a 0x9da003c7230136 0x384073827d0b62 0xcac0e781cd0536) (w 0x2f2038c1e3062a 0x1cc050825307ee 0x1acc4fd85ad0e92 0x2f63d884c9006a))))))) (q (q (q (q (q (q (w 0x1c6195825900e1 0x1ec440c803d017a 0x95a05ec80f0eda 0x1acc3a481d30c9e) (w 0xf403884c9006a 0x1ec4407876d017a 0x1c8c04d81111032 0x1f5a003c007005a)) (q (w 0x26c0038111112e 0x11ac06b400796ba 0x28ac5288387033a 0x16cc10687ab12aa) (w 0x28f45ec403d8a32 0x17842c3850112fe 0x20bc4aa8a7f070e 0x137c26e85b30f56))) (q (q (w 0xf60f1803d015e 0x8343e8809d1889 0x19fa038c1e3066e 0xe1c2c3897f147a) (w 0x20bc5c2895514fe 0x1c42d989390f56 0x171a01ec1e3007a 0x178c26d846d04de)) (q (w 0x151c2a5833504fa 0xa4414c8bd90ec6 0x1e7c328835b04fe 0xce42d98723100a) (w 0x10640a940718676 0x29420f85c70186 0x1d8c2ec829b04fa 0x734038817706a2)))) (q (q (q (w 0x19440f183150656 0xcdc2d987230f3e 0x4b400f87d880e3 0xd341a882910592) (w 0x27ec06f859115be 0x74c12b833b0f6a 0x1c401a86b30e7a 0x1c01e84c9100a)) (q (w 0xcdc04d802d0e46 0x136c5188762806b 0x132401a88ab101e 0x26c01e85b30c62) (w 0xd60168723000e 0x2ab44ac823105c1 0xf43cf80350f9a 0x78c0168723000e))) (q (q (w 0x15ec2bf40078136 0xb604d800708d2 0xa44371859d15bd 0xd60e38bd90d8e) (w 0x17e4397864116fd 0xdd42bd8aeb0262 0x26c01684c90922 0x17e444d402d800e)) (q (w 0x1c60d6803d95d6 0x190a04ec2a50431 0x12441ba81311776 0x2be00384c90ce6) (w 0x10d402782070771 0x15ec575803d0262 0x1324057849106ea 0x23da027c09b000e))))) (q (q (q (q (w 0x1a045eb8743069a 0x2e456f40af813a 0x2bc05cc291063a 0x151c2f285dd105e) (w 0x2be2d9809d006a 0xb142ef82fd0281 0xc15380e101aa 0xa1c42f83ac817b)) (q (w 0x15ec1d740d5842e 0x283420f849106ea 0x11ac05e80d5015e 0x251442b8383070a) (w 0x2e1431881e30a3e 0x294405740bd8b66 0x2e141c2846d01aa 0xcec01a40af8b66))) (q (q (w 0x1bec41784df01af 0x152c2a285dd0b0a 0x2f408a809d015e 0x13c2d98631170a) (w 0x1c28f81e30c56 0x1632027c02d0136 0x1c6264862b00e2 0x43c3ad84330765)) (q (w 0x49c1c1805d02ee 0x27606f89450252 0xcd45288a530069 0x2e141c2846d01aa) (w 0xce406b40af8b66 0x161437d882f09be 0x2bc2a585450bba 0x18c45c28737013a)))) (q (q (q (w 0x18ac02780710b66 0x1c264851f03c6 0xee2003c02d0136 0x159c003402d91c6) (w 0x1dfc3d18798800f 0x444409404f800e 0xdbc0094071800e 0x1e944428ac50886)) (q (w 0x136c459409d8922 0x1d94129890907a6 0x1e8c40681270826 0x45415d40af807e) (w 0x1d3401f80af0a9a 0x27406f810d0296 0x26c2488641090e 0x200c26487a3101a))) (q (q (w 0x13e003804f00e2 0x1f3c248810f0fc1 0x1c26487a3009e 0xd843978012809f) (w 0x4dc24381310bf2 0xdd42bd8aeb0c82 0x13243d1809b0922 0x1c8c027c007009e)) (q (w 0x1d3403d802c80e3 0xf40988445035e 0x1c4248837515d6 0x1c264804f0abe) (w 0x82437340078136 0xf617f8006805b 0x1934027c9d305b1 0x1e9447487a080e3)))))) (q (q (q (q (q (w 0x17e4221836f00e2 0x2b142f785f50bfa 0x1c624884c9110a 0x293a04dc1df05d5) (w 0x1c0878071030a 0x182448d4071807a 0xeba04ec1d505da 0x3f41b088e3072e)) (q (w 0x124455e8aeb0262 0x169c01e81b70992 0x15d40c285330936 0x1c428e82a906ea) (w 0x15e42ac4007800e 0x5f43df403d8726 0x1fec40688050d22 0xe4c24580ee80e3))) (q (q (w 0xd944068a0d083e 0x1fec34887bf14fa 0x15b403840af80e2 0x15ac2a24071815e) (w 0x1b3c34881c6815f 0x151c02683890e16 0x87c1e185670a8a 0x1c603885850b06)) (q (w 0x1f3a05ec8c308a9 0x164455d40d58726 0x3be279840a81af 0x4462c9856f0bad) (w 0x1752098c4bd0a1d 0x191c3fa85911302 0x12ac20f801b0696 0x13140a385110fd2)))) (q (q (q (w 0x187c25e88810f2e 0x6c24587e8826f 0x4c409b85670fda 0x20d430f84bd1102) (w 0x4b209bc131092e 0xa9c30941418082 0x62c2ff41538bce 0x22c3e5419d8312)) (q (w 0x22c39f41ab8f92 0x13a409b4207800e 0x122c2758ac2826f 0x2a340458b668413) (w 0x11ec2fc855c841b 0x180c56b42198c0e 0x8c626186ea843f 0x94e1908319178d))) (q (q (w 0x153a137c6650b99 0x117a13bc60309da 0x231a13ec37f098e 0x247c23f42bb8646) (w 0xbf62f585f50c1a 0x37622482b501b9 0x194a17fc3710d45 0x27417682ad0f3a)) (q (w 0x1b6c3a385a2813b 0xcce0bb8936864b 0x6342f080d70a75 0x35e18f82c9058a) (w 0x8443d480830491 0x20e0fe82f103aa 0x37c2fc86f70591 0x12b42c8894d1192))))) (q (q (q (q (w 0x7f61ba86390c6e 0x9260c3818b0ab1 0xcf63cd86070726 0x6ae3e580070355) (w 0xd2e0c581871315 0x22da1bfc31f06a9 0xbc445b438585de 0x1e3c44182d88723)) (q (w 0x6140c48315063e 0xece42184e0873f 0x44210fc4ed043d 0x1cf439d83c3852a) (w 0x2c00a85750af2 0x2d343c543d38022 0x17541b28295083e 0x1cf42c989070bae))) (q (q (w 0x1cfc1cf84950552 0x541e9833d000a 0xcf60c280110016 0x1abc1e9c2f10d61) (w 0xcf63d1833d0abe 0x54005886b0e95 0x2c00a82070022 0x106423e43d58022)) (q (w 0x123c1c983d50b9a 0xcf43d682070e96 0x2c00a822d0b62 0xd2a116c7a30022) (w 0x25b439e433d8726 0x1cfc1cf82a90697 0x183c3d18185000a 0x5400882070f5a)))) (q (q (q (w 0x61c610855f0016 0x1e8c19e879b0316 0x119c256863c87ab 0x164c3c7873507d7) (w 0x1cec39f839f138e 0xe841d280050e7a 0x15742af85750af2 0xf543a486010aae)) (q (w 0xcf43cd82070f5a 0x62c0c387a3045a 0x8b6008800b002a 0xb142f081fd0695) (w 0x5406f81090ea2 0x2d4a0fec0110016 0xcf60c2818905de 0x164c56586670c79))) (q (q (w 0xcf43a887910e7a 0x1cfc1cf849503fa 0x1eb40c2855f000a 0x440058015040e) (w 0xcf44e2875083fb 0x12b439d86390bc2 0x11a41e38467011e 0x1cf4227839f092a)) (q (w 0x14f40c581851182 0x4410387ad045a 0x1e2a19ec00b002a 0x29221a5c19507a6) (w 0x1b7419e83650b26 0x62c0c288c10e7a 0x81c3d6822d0a7a 0x7f4008800b002a)))))))) (q (q (q (q (q (q (q (w 0xcf436f8796867b 0x4bc1e3433d845a 0xd943c5808f0d62 0x44002887d0ad6) (w 0x4be06f84690a7a 0x1d4439e834b0591 0x1cfc1cf87351182 0x7f419e80df025e)) (q (w 0x1eb4116818b030a 0x440058015040e 0x14a41f5412f8ee2 0xe3447741fd86ca) (w 0xcf6008800b002a 0x1e3a1a5c4fb07b5 0x4bc3a58771070a 0xe1600880150016))) (q (q (w 0xcdc1cfc31f1689 0x6240c3860b05d6 0x4400583910e76 0x169429c43a1802a) (w 0xe960c5818506e2 0xe3419e844707b5 0x111c1a5433d874a 0xe9419e848108fa)) (q (w 0xd2e24788a0867b 0x54008800b0e96 0x1ec42d980ae874b 0x1cec1d283830692) (w 0xcf439e85190722 0x123c11683a10f5a 0x6240c3860b05d6 0x4400a800b0e96)))) (q (q (q (w 0x8b62678b1c815f 0x180c20b841b14ad 0x2bc1c2433d82e6 0x1152057c771025e) (w 0x131c4b3412f8876 0x62c0c2893c870b 0xb5a1c8c5350b5e 0xe860c28189021e)) (q (w 0xcdc0c3818905d5 0x6141138390874b 0x2ac42a243918316 0x17d40a843c78a8e) (w 0x157c1c886ba82a3 0xf4e25d850e8723 0xf56320822d07b5 0xf520b3c18702cd))) (q (q (w 0x13b4245819d088e 0x183c25687b10c06 0x164c4b6863d0c1a 0x12b4277881a87ab) (w 0x18ac3d88675107a 0x12b40a6853887b7 0x10cc116850d0b5e 0x13b429280190916)) (q (w 0x89c1ea879f07b6 0x18ac3cb818b030a 0x53600880150016 0x23e436d873909c1) (w 0x183c41082830942 0x1e9c1a781670f62 0x804190831908d2 0x2fc4305873b052a))))) (q (q (q (q (w 0x6140c482d901be 0x540058797030e 0x5360a683150022 0x16c43d184770ab9) (w 0x107c2eb8adf0a1a 0x19340ce81130b22 0xbf2089c18b030e 0x13bc089819d8916)) (q (w 0xe9414a835506b2 0x1ec45f8860b0e76 0x1eb419884d10ed2 0x540058185029a) (w 0x181c01e41138022 0x159c2b987a30f16 0x27e20a6c18b030e 0x53408981858996))) (q (q (w 0xdbc0a84113815e 0x124423384610c82 0x1439f810f0996 0x44c3cd82070722) (w 0x536008800b002a 0x5342f7849108c1 0x1439f810f0996 0x44c3cd82070722)) (q (w 0x44e00880150016 0x1a0c21e84dd0409 0x39c07580e10966 0x19d438e414d8e52) (w 0x20f42928019095a 0x2bc18f81670f62 0x44c3a882070f5a 0x54600880150016)))) (q (q (q (w 0x1426d85cf10a5 0x12b40a887970e26 0x19d4307883d0c6e 0x149400c81670f62) (w 0x44c3a880af063e 0x5400582070f5a 0x10c09441518022 0xcfc58f874c8317)) (q (w 0x22dc17583a505ea 0xc7c4b6879f0c16 0x4740c381890c1e 0x59c3d881510e96) (w 0x2c05781130ea2 0x24ea089c011002a 0x203c00c843309a2 0x2c05781510e96))) (q (q (w 0x44c3d68011002a 0x6430583a48033 0x2c00881510e96 0x10cc49d400b802a) (w 0xd7c27784848033 0x44e305800b06c2 0x38e07180e90d05 0x15642aa82750b99)) (q (w 0x59e307892282a3 0x157c2b686ab14d9 0x80606f89708313 0x1cfc102c4cb15d5) (w 0x2a341b08573000a 0xf5c1e583d10226 0x124411542278016 0x2efc3ae873f01be)))))) (q (q (q (q (q (w 0x89c39e859306ba 0x81c3a042278016 0xf440898a8d044e 0x89e00583d70796) (w 0x117a17ec5930eb9 0x2c1b0835d0922 0x159c044436f8996 0x89c39d835f000a)) (q (w 0x44c1b78a8d0e7e 0x2c1e883cb07ae 0x89e2568a728113 0x273c31e818d12f9) (w 0x1aac1b7c73d0b26 0x1439f8361044e 0xd7404487510312 0x2a34103874106c6))) (q (q (w 0xf2c1e883d70226 0x15ec1b743918016 0x1d041b082270722 0x81c0c480050e7e) (w 0x44c546836306ba 0x2c1eb83cb07a2 0x118a0c4c0890ea2 0x1cfc1b0835d021e)) (q (w 0x2243a88491000a 0x44c54680050e7e 0x2c1eb83cb07a2 0x2260c4873b0ae6) (w 0x62621e8c2308dd 0x4c2103c4930455 0x16e442941318ce6 0x42416a422791f2)))) (q (q (q (w 0xd8e070867a86c3 0xdbe28c83cf155d 0x271203ac07510e1 0x177431c43919256) (w 0x10ac2188a02874b 0xde01d8036879f 0xdc26384bb0019 0xee13d85cc806f)) (q (w 0x90e121823d06b5 0x18da13dc51d0fbd 0x281c20182210f2a 0xa9c41980e708e6) (w 0xb0c16485e10bce 0xf5e265873687ab 0xc2e0ae830b02c5 0x2c4a1d2c4ad0749))) (q (q (w 0x40c10343db8bba 0xfae2658c72840f 0x3f622280fd08c1 0xe36444838d0019) (w 0xf43a888d700ad 0x1b2c5f98607033e 0x26ec36188d90a3a 0xdec588403d8abe)) (q (w 0x67e07f813280af 0xbaa1bdc5b909c5 0x15140df8383113a 0x2a8c3a843f78a8e) (w 0x104e4bb85108817 0x165c56f823915e5 0xe4c3d587ce8473 0x5140ad44178706))))) (q (q (q (q (w 0x9f613e82bc8853 0x121221ac0fb08c9 0x143e4446b8c16 0x123424984758f96) (w 0xfb421382aa88ef 0x109c25482bc8557 0x396072867087db 0x99223cc4cb0f91)) (q (w 0x10cc3e6875b0b26 0x159c155841f15d6 0x13dc27d82bc84cb 0xf601e81aa88f7) (w 0x126e2d889eb1285 0x6aa25ec47d0355 0x87c3eb44f78916 0x126e0d585b10936))) (q (q (w 0x9dc3398279113d 0x87e0d5878f043e 0x14742ba82750ab1 0x171c2e686070726) (w 0xfdc06a847c84eb 0xcdc2ee84ef0c16 0xbaa06ac6610cb6 0xcdc0df860b14f2)) (q (w 0xe4c3e782a10a96 0x35426d847d0706 0x13dc24d821f0fae 0x12f206ac03d0356) (w 0x105c26d81ab0916 0x87e06a87cd0356 0x3543e684170355 0xfde0d5834b04ef)))) (q (q (q (w 0xbac0a881ff05e9 0x13ec2fe85f905ca 0xcdc30584bd0902 0x87c32882770cc2) (w 0x6ac24583f70356 0x2f640f182f484ef 0x8e40df804d05c2 0x9dc3e787890a8a)) (q (w 0xcdc19d85dd07ee 0x1f44330865b14a6 0x87c06a87cd007a 0xe4c24588a0807b) (w 0xf60d5803d1286 0x101a06ac08515a9 0xaac287403d807a 0xe74580421f8a26))) (q (q (w 0xdd4222843484ef 0x11f442c847a8557 0xe562208489072a 0x4ca1fbc1030265) (w 0x43435644079106 0x10d626a847a882f 0x10d621a886708f5 0xe3423f84a70c5d)) (q (w 0xe541bb875108fa 0x118421a84410f1e 0x2c3422084630882 0x14c43843778882) (w 0xddc1ca841680a7 0x9e446243778912 0xe5630e866b119a 0x173221ac03d0fa9))))))) (q (q (q (q (q (q (w 0x108c048444184f2 0xd8a048c0bb016e 0x91c13640b781ce 0x178415d40bb8612) (w 0x10bc03a424791e6 0xe0c09f82ea84db 0x4fe23f847d0bfa 0x12d215dc02106d5)) (q (w 0x22ba1b1c4b9077a 0x155a217c609072e 0xb5416e83410882 0x118e156860901b6) (w 0x76c0c1827905d5 0xc2423141838c12 0x18243ef82eb082a 0x8a400a82ad0a3a))) (q (q (w 0x36422484450bea 0xc2416e82d488c7 0xfcc2d742dd855a 0xb2c1f9c5370a6a) (w 0x147406d89930652 0x112422285f50452 0xb74231855681b7 0x147430480d901b6)) (q (w 0x264c16783f281b7 0xc3c310830d0d12 0x182411480db0bfe 0xb6206dc2ad0a3a) (w 0x6cc29a825501f2 0xab428e81db046a 0x1102114c0db002a 0x36417585ff0cc6)))) (q (q (q (w 0x155c3ef8415055a 0x8a6304851d0452 0x6cc29a825505b1 0xb2c0c182348597) (w 0x147400a80db0452 0x14742174015855a 0x14d42178a6481b7 0x11341e685af0d56)) (q (w 0x147430486250bfe 0x8a64658015055a 0x14dc01c842f06b9 0xab428e81b30596) (w 0x12b43f842cf802a 0xd7c1e8815085bb 0x5428e860901b6 0x147434682cf0452))) (q (q (w 0x36e00582ad0306 0x54629b892106b9 0x15540ef835f036e 0x2c00a851d0aae) (w 0x222114c60901b6 0x14da0a8c151036e 0x17fc0d982cb08ba 0xbac4ad86630682)) (q (w 0x5440ef87df0306 0x2c00a82ad0a3a 0x36e114860901b6 0x546304839d115d) (w 0xb6429a83290b5d 0xd7401c8a6506fa 0x6dc08940398a3a 0xb3c11a80390a6e))))) (q (q (q (q (w 0x18242ac824903b6 0x36c0a88015055a 0x5606d83930a3a 0xe60db837d0a71) (w 0x5b200ac5750029 0xb6206dc14709d2 0x1932089c1b3065e 0x182404d415189a6)) (q (w 0x3e408580888137 0x1de4045877a8453 0x1edc04587b88493 0x1474304863a8597) (w 0x18a2167c08903be 0xbd2117c95b045e 0xc3e17582e1055a 0xc7c30780cb1575))) (q (q (w 0x12ec26385068197 0x4cc44786f48653 0x241a1aec8eb092a 0x2b6c2c987b3063e) (w 0xd941ba87bb0d46 0x15d454c87ba86bf 0xec41da841f0abe 0x1e424a88b906be)) (q (w 0x1f0c00483970a36 0xd7442887b9000e 0x1d5a1aec7730f6e 0x2d4417082130566) (w 0x15e404182f1011e 0xa8c16288828107 0xa541aa833705d6 0x4cc06f81df0c12)))) (q (q (q (w 0x101a159c49500f2 0x125403c82b3063e 0x4cc04280888567 0xacc24a8103111e) (w 0x75404142b3889e 0x113c159835d0107 0x1f52159c11d015e 0xe521aec7cd104a)) (q (w 0x5140b8435f8ce6 0xdf62b386a6828b 0x9ba0f4c4c903d1 0x13bc1ec426f84f2) (w 0x4c62738130873b 0x21621ecc10f082d 0x124c1fb43f38922 0xcf627f833c87ef))) (q (q (w 0xfb2192c5810649 0x38405143ed885a 0x101e2b987c28147 0x2dca20ac5671021) (w 0x11541f281290e0e 0x234220bc87d086e 0x105c41180030806 0x3ac3ea441796e6)) (q (w 0x2bf406b44418f0a 0x142af80eb089b 0x118e00a86c288bb 0xdf4045840708ba) (w 0x1a8a23dc0050d46 0x118e002837d08c6 0x1136002855f0899 0x186c11085911671)))))) (q (q (q (q (q (w 0x88618f836508a2 0x2c6c185824d02c5 0x19e45f3830a849b 0xea61d4813288a3) (w 0x1f4c27380170111 0x1454286867515f6 0x14ec17f83790752 0x114c256824d08a2)) (q (w 0xae422680df0442 0x11ec34d849708c6 0x1a8c1be84070a3a 0x22c002855f086e) (w 0x1052126cba30443 0xe5c46c8723089a 0x21f40448365076a 0x93406f80f301fe))) (q (q (w 0x22c002855f05e6 0x936110808f092e 0x22c4df80150829 0x2d242a042f3800a) (w 0x45401482a305ff 0x7541c18473022e 0xbcc3ea844116f6 0x1e144df84150a3e)) (q (w 0xa60458437000a 0xad40c18b4905a5 0x14740ea842f0e9e 0x113406f80eb004e) (w 0x93401480050abe 0x1f9a013c08b0442 0xa4002802708ba 0x105a013c221049a)))) (q (q (q (w 0xf942938153022e 0x285c16482c510fa 0xc7c07589030ffa 0x22c0028027111a) (w 0x9e110824d0052 0x9c4dd81210e45 0x8a2014c0050442 0xbb45b1832705f6)) (q (w 0x157c46c81ad04d2 0x75417f41218016 0xad4365808882a7 0x48428e842f02a6) (w 0x9c11080050abe 0x13a428840278052 0x2c1a04029897e 0x54e00680888243))) (q (q (w 0x1faa0c1c1470286 0xcc40b142218116 0xde429b424d89a2 0x15d442742d38aea) (w 0x9b2179c6070a3a 0x10cc5da426d812e 0x8c427a83eb045a 0xbee26584910c82)) (q (w 0x1fb217fc0fb1649 0x17521bcc08b000e 0x12841d943a9864a 0x8a4049824c876b) (w 0x1fe2203c9ed0112 0x105e277837986f2 0x1434036840d08f9 0x10361bc84d1098a))))) (q (q (q (q (w 0x103427584e500d9 0x105c116406d86f2 0x122c1bc406d80da 0x100c601406d80da) (w 0x1f0c00387b6881b 0x984133854a882f 0x1c2c787f4886f 0xf4e27483d28883)) (q (w 0x2a92042c085033d 0x21320cfc3af07e2 0x15a44cf43f18bee 0x11462658af6889b) (w 0x12aa22ec22d0719 0x2baa231c147097e 0x2a8223dc4430976 0x1d02240c4fd091e))) (q (q (w 0x392082c10501ea 0x4d2072c623028e 0x125408e89f70212 0x4d62478b428213) (w 0x1ffa0a3c2ad1169 0x4243f98027026a 0x162209ac11d13ee 0x47409a810513ee)) (q (w 0x4243f980270ffe 0x17f402789fa820b 0x124423088bb0bea 0x13e08784d70662) (w 0x2a7a084c5631491 0x27742ab41358512 0xa262ba851d0552 0x2892244c60f11e5)))) (q (q (q (w 0x1b844e6449b89fa 0x18f40cb861107b6 0x164c2b789cf1246 0x29bc61a870a832f) (w 0x1dd401f838b08e2 0xf6424e81891846 0x15bc3e88be91106 0x1f2414a84350b26)) (q (w 0x99c3c1852c8313 0x25b41aa85dd0c22 0xa540888401178a 0x15bc2c9854313ca) (w 0xaf427883ea86ab 0x124420f81891176 0x10040cb8be90932 0x150c4f282950222))) (q (q (w 0x1f3c3e4849b0f96 0x1f442b784350b26 0x65e245850c8313 0x11d425684ed07da) (w 0x29c410c42bd889e 0x4441d885b100ba 0x164c2b788e106ca 0xfb42458393052a)) (q (w 0xaf4227847509da 0x1f3c0c4856f086a 0x138c0bd87c88313 0x150c16684ad083e) (w 0x12243768beb02ce 0x6243eb86750c1e 0x164c315856f0fa2 0x4420bdc295086a))))))))) (q (q (q (q (q (q (q (q (w 0x1f220c4c59303ca 0x27940fa8c4f040e 0xc6419085430312 0x1f44084835506ca) (w 0x10d40bd85930ade 0x21bc37e8c508313 0xc842a183df0db2 0x15bc08483550632)) (q (w 0x1f442db85b50b26 0x6243ba829514de 0x44421a856f02f6 0x23d2088c295086a) (w 0x2c120c4c5dd0a2e 0x1aac1e483f3006e 0x147415483750aea 0x14f43d9817b0f9a))) (q (q (w 0x124405440378922 0x6c01387c9006e 0x223c3a84037823a 0x12442658af7006e) (w 0x214a01bc0270f92 0x201c5f58c4f0766 0x26ec30785b10b26 0x15e43ea88910f9a)) (q (w 0x1f4401e839302fa 0xdc3e583770f92 0x3043ad40a98fae 0x2ddc14b81ef048a) (w 0x3063d9818d1636 0x8dc17c828509c5 0x16bc0fc86350bae 0x18ac1fd83c90b22)))) (q (q (q (w 0x30429a417b8c1e 0x216c0bd86c30d56 0x1b0c3d987d10c56 0x10d41e483770f92) (w 0x15442e68aab0836 0x16c428e81bf03b6 0x1f5c01b87cb0152 0x1f3401b87cb05e6)) (q (w 0xdc3e587cd13d6 0xfb44a7840a806f 0x44401b40c18916 0x87a01bc0a90f66) (w 0x123427780a98cea 0x5ee01e80370eea 0x1f24249803d0151 0x1d42054c0370eea))) (q (q (w 0x41c07b85fd0136 0x208402b827d066e 0x136c41884f309d2 0xf43ea87d70152) (w 0x1dd401387c90926 0x15e0bd87cb006e 0x1f5401b82b30ee9 0x13bc55040a9807a)) (q (w 0x1afc23b80a908ea 0x78c01b877500ae 0x2a619d868080af 0xdc3ba878f0105) (w 0x212c01bc0570f66 0xad45a4405783aa 0x2d22041c1d5006e 0x15e421780f78bf6))))) (q (q (q (q (w 0x175a083c03703aa 0x26ec2c98359108a 0x92c0bb83ef0f9a 0x2e2c107875b04fe) (w 0x41c3a881a7010e 0x15e40ea86090106 0x221c3ba803d0faa 0xf1201ec1e300ae)) (q (w 0x15e401e834106d2 0xf60ea80370f1e 0x15e01e81110f65 0x20e11a862511c9) (w 0x14ca083c03d0d85 0x15d41ba828913b6 0x18240838475052a 0x1f3428e803d0f66))) (q (q (w 0x15d4060405780ae 0x1ecc1c981110f9a 0x30602b8009007a 0xb3a06ec14301b9) (w 0x13f41c984850892 0xdc30481110f9a 0x15c060803d0f66 0xa8419b813e806f)) (q (w 0xe0c34f87d71286 0x2154277834b0bea 0xdc3e78567091a 0x1f3c2b384750c16) (w 0x62201ec44f006e 0x151c20687cd09c6 0x7fc0fb854b0f12 0x293417281bf05ea)))) (q (q (q (w 0x317447983370676 0x1f444a1860f163e 0x11d4305803d0f9e 0x10d4227803711b2) (w 0x13f438c403d8bfa 0x17d401e87d70692 0x236422784750c16 0x122c41d403d806e)) (q (w 0x136c5cb405789fa 0xf402b87d7130e 0x236423a860b086a 0xf601b87cf089e) (w 0x1f5426582650a21 0x2e4c3e483770356 0x19d43ea860f0f9e 0x19443e483770356))) (q (q (w 0x3065ec895480af 0x1f5441084db07d5 0x15a083c3770356 0x114202bc03d006e) (w 0x13241af417b8922 0x62601e847882fb 0x1464412836508bd 0x12440c48aeb0f9a)) (q (w 0x181426d817d0faa 0xf43e480570fae 0x5f601b87cf0f1e 0x1ecc44388830275) (w 0x1f2446487cd0222 0xf43e484cb007a 0xf41ce87c88223 0x236430288ce8277)))))) (q (q (q (q (q (w 0x1f3c23783490bc6 0x5dc17d4189806e 0x4b406f822a834f 0x12441d8805d034e) (w 0x5f43e581890706 0x1dd409d80570fae 0xd720bec03d0f92 0x5f20c4c7cd0a32)) (q (w 0x8140c4836504ca 0x6ac3ea803d0f92 0x13d401b87cf0276 0x15e08880570fae) (w 0x11143c780d507ed 0x44601e87c900ae 0x2404382f512c1 0x14417a88a28013))) (q (q (w 0x1e3c004875100f6 0x1f2402b8445006e 0x15f2004c111007a 0x127c1db83b106ea) (w 0x17f42f7878f05ea 0x242488111006e 0x110c222875111c6 0x2601e87c900ae)) (q (w 0xcdc08383490fad 0x238c00481d305d6 0x11142fe85ef0ea2 0xf43e480570886) (w 0xf43e4849108a2 0xde27a83ea8013 0x2a3201ec48b08b9 0x3c202bc4e709e2)))) (q (q (q (w 0x1c11040f191b6 0x13a42798a6c820f 0x4ee26189308223 0x25e20bec0970221) (w 0x189c0a482b702b2 0x28453682350e7a 0x2543cf80a7014a 0x5cc0be8093012e)) (q (w 0x1e7c04a830502fa 0x8d418684628293 0x5660b480a50f3e 0x1974204828310dd) (w 0x12c440288291042 0x202430683151206 0x229437981611016 0x56411b8307121a))) (q (q (w 0x50c0a48a6d0932 0x3640b480a7066e 0x3cc3be80fb0fd6 0xfe206cc0f90012) (w 0x31c11a82550756 0x58428680bb0612 0x1e7c06c83070862 0x29405381430292)) (q (w 0xd2440540d982d2 0xcac2568809107a 0x3640ad815d062a 0x50c0a4879f014a) (w 0x133c088816c81b3 0x30c218811082b3 0x5b40ac81610176 0x50c0a4879f01b2))))) (q (q (q (q (w 0x5ac05383068177 0x9c3fb40c38286 0x57407d87eb09de 0x50c0a4816f0186) (w 0x9dc04440bb8176 0x36614589488187 0x4463ff80270fe5 0x3ee08680fb0111)) (q (w 0x2220acc2c103d5 0x13a4231415b90c2 0x5a618d8a1e82c3 0xe420bec4cb0a1d) (w 0x13042334189895a 0x2220d3c4ad0c66 0x1e6042813300f2 0xec20d5c2a71851))) (q (q (w 0x1fca02cc05900a2 0x1dea0edc785180e 0x1fd20f2c779004e 0x2d9a0f5c801004e) (w 0xe320f7ca8d004e 0x182c245894f167a 0x2cf44da801283ef 0x22ea0ffc60b0916)) (q (w 0x9c3f642058922 0x30f443742078ff2 0x86612082c8841f 0x1fda082c1050f09) (w 0xc5c4144107820e 0xa0436b888a843f 0xb140708bd68443 0x20e2e180828457)))) (q (q (q (w 0x2aea125c4f91259 0x37c0d342558bc2 0x69e0ca89cf0eee 0x99657b82ff0111) (w 0xb1213bc3210db5 0x62446e425584aa 0x30c41680888313 0xa9418b89c48187)) (q (w 0x9fe4e387fe84fb 0xa2626784bf0019 0x2782145c32702c5 0xc4410742a58216) (w 0x241c0fe8bb2841f 0x260c4cb41fd8b26 0xad64698aba8567 0x249a15bc91d1545))) (q (q (w 0xaf6216842711c6 0x54a006c00d0c2d 0x165c0ba41538026 0xc1c25f815282eb) (w 0x5c0a942c1899e 0x54e30a83b2802f 0x5a006c0130019 0xf7c2ed42cd885a)) (q (w 0xf840fa42cf8f26 0xaf20fac5d70bb6 0x2bac1dc82bd888a 0x2bca17dc37508f6) (w 0x22183c5970336 0x11ec28343099396 0xc36351842d084e 0x14321a0c0270f6d))))))) (q (q (q (q (q (q (w 0x11ec2488aeb057a 0x1cec07e81b8857b 0x1aac01785a9098e 0xaa428e83b90a66) (w 0x1a8c1be830d06ea 0x9ba017c4910abe 0x148448940fd8832 0x9be07585e50bc6)) (q (w 0xd563db80050f71 0x2c5a00ac0150011 0x16442c987bb0a3a 0xd7e1fd838886bb) (w 0x220c2c1850011 0xdde18f8369821e 0x221d5c0270f71 0xe3450e41018202))) (q (q (w 0xec63c58b3d0a0e 0x1762087c10f0515 0xd62145c5bb04ba 0x1c3f743c590ee) (w 0x2dc16243c9902a 0x71c004831d0d8e 0x178419d82ed17b2 0x252419a88ab1056)) (q (w 0x294c0f182bf0ace 0x27604e801a838f 0x18ac1e481c706f2 0x1c124808b0f2e) (w 0xa945b142bf88d2 0x30611c80c087b3 0xcec43d83d90fd6 0xbb42b381e3066e)))) (q (q (q (w 0x7a43248af287b3 0x2fc44d5818d034a 0x8543d085c90fd6 0x1d7c219808d128e) (w 0x1c3f68797101e 0xa841c182ed0116 0x194431583c907b2 0x26043188c5d09b6)) (q (w 0x1c04587ed0ace 0x29741588128842b 0x211c0bf80df0fd6 0x1344219808d128e) (w 0x11b42f0860d0ebe 0x1e5c150882f101e 0x137400381e30116 0x16cc4b9863118ba))) (q (q (w 0x16cc06042b18ace 0xf8c56f40c18ace 0xd341a783c507b3 0x179405c822b178e) (w 0xcec06080350a8e 0x85462e80090562 0xafc31884df09ba 0x18ac1e485b30ace)) (q (w 0x47404e87ed03c6 0xd6003808b0f2e 0x2bcc318819517b1 0x8aa04ec56312aa) (w 0x1f6a060cbd917ba 0x30631880c104d6 0x159c060834d15bd 0xcec19c809d0406))))) (q (q (q (q (w 0xd34424409d8fde 0x2f1c28183e30182 0x159c1018b8509be 0xbd2060c33b0672) (w 0x159c060882b038e 0x1fbc15c811d013a 0x2e142ce8710813b 0x100c1c384410cfa)) (q (w 0x11c423983d503b6 0xa9c073811f024a 0x90416182c90bce 0xc743f7811d0486) (w 0x22f431f40c180ee 0x21245c280c10b3a 0xd6c3f6898100ee 0xae432887ef0056))) (q (q (w 0x2c43f48291063a 0x30427789088183 0x1a4a060c2370f2e 0x1edc14a8b3307b2) (w 0x17740f28547006a 0xa844178c5d092e 0xac3f689810ace 0x1fa43f782b90182)) (q (w 0x1d411440358fea 0xd141828847012a 0x1ada08fc4d10f2e 0x8a435241c78862) (w 0x48c06d801683b7 0x284219826d023e 0x1344004833103b6 0x142409b81c681b7)))) (q (q (q (w 0x2e1404e8034823f 0x1fa401587ed1302 0x304245849703ca 0x134428886730fea) (w 0xd608f80db0572 0x1c8c15f82f51055 0xac3f6849709b2 0x13bc3fa80170fd2)) (q (w 0x136c27a84f309d2 0xae06d82b9006a 0x1fb44c0809d1155 0xd615c87790036) (w 0xd204ec3130e01 0x8a412640358182 0x1d404e80350012 0x3bc00b809709b6))) (q (q (w 0x1fd427787e909a2 0xac27481c709ea 0xae268802b13c6 0x2201ac32d0011) (w 0x694004409d8362 0x36e16b80088183 0x22077c2e90011 0xb54004411f903e)) (q (w 0x6c616c8008834b 0x220e3c83f0011 0x3e4004410b8216 0x3d607a800881f3) (w 0x220edc2ed0011 0xab4004421585de 0x6b60d680088457 0x220d9c1b30011)))))) (q (q (q (q (q (w 0xae417a41b7836e 0x6e615c81b88487 0x22135c3310011 0x224c0044291865e) (w 0xac647d8008855b 0x22157c2af0011 0x26dc00442bf864e 0xb5e488800885ab)) (q (w 0x22138c2710011 0x288c00442d993da 0xbb6431800885d3 0x22177c8ad0011) (w 0x26c400442f5955a 0xc9e57280088627 0x22196c9630011 0x2d5c004432f95e2))) (q (q (w 0xe1e5b080088663 0x221eac53f0011 0x1ba400443d998ca 0xf8638a800887b7) (w 0x220e4c1c90011 0x9a4004421b8436 0xfae432800884d3 0x22180c3010011)) (q (w 0xae429143ed9486 0xfce34a800887df 0x6a1d0c3a10011 0xd84004401b8572) (w 0xfde439800886c3 0x2201cc0390011 0x8a400441138226 0x93612680088453)))) (q (q (q (w 0x220a3c1470011 0x13c00443f9880e 0x4160828008809f 0xc2a152c2a50011) (w 0x43c00442b98572 0x115c2f389128013 0xb4a010c021003e 0x14742ba83ef0a3a)) (q (w 0xb44107410f8da6 0x183c2c98beb189e 0xeca107c56d0f5e 0x183c32e88210812) (w 0x3b420282c885a7 0x130c26a801681db 0xbe412e897a8617 0x7e45f585d71846))) (q (q (w 0x183c403885310b6 0x1aa4458855c8767 0x17bc0ee81df0736 0x223456441dd8bf2) (w 0x109c166439b8efa 0x138c51a886e859b 0x2fa1f7c593189e 0x122c54a43fb8102)) (q (w 0x9de18c82768803 0x222202c215023d 0x2e140fd44078286 0xcd449c8a531156) (w 0x1fa40fdc561060e 0xf74286893b09b6 0x19043f78017059a 0xc1e29e8981092e))))) (q (q (q (q (w 0x107c3af82991091 0x260424b850d04c6 0xf7c2ea43dd8a7a 0x1fa40fd85950212) (w 0x260424b87ef0906 0xf72084c5610a7a 0x4240f4830709d2 0x15f2084c9870fe6)) (q (w 0x21041c1819f0d8a 0x125c1ee81e9084e 0x136c2b0853d1302 0x14320f4c7eb0212) (w 0x164c0b384ad173e 0x42426d81e90fe6 0x260424b87eb0ac2 0xe743ff41098a7a))) (q (q (w 0x17c406d41e98fe6 0x7ee0c78ad281b7 0x1ffa183c06303e5 0xf7618a831f17fa) (w 0x23f2204c10116b1 0x116c099440b8206 0x1d5400580d5092a 0x55e142815681ab)) (q (w 0x102c1ba80d512a5 0x1114221800c81ab 0x79c59d82c6801b 0x13d43c582bc83cf) (w 0xd9444c42858996 0x241218acb10f2 0x4640448099021a 0xc3c0b9827300aa)))) (q (q (q (w 0x1a8c44786050692 0x132c27a878b0f76 0xa142c787c3023a 0x1dcc08185ec8013) (w 0x132c44782310012 0x9c20b400989ea 0x25bc1ba87ba8133 0xba4233818d06ca)) (q (w 0x1494478831506ee 0xa1604c877302ee 0x1d12187c4cb0c81 0xbc351830d06ea) (w 0x157c1ce87b9000e 0xc360068460805f 0x1ef2205c329040a 0x142c1ae84db130e))) (q (q (w 0x243e2867503f2 0x102c1bb8329000e 0xe743dc8099061e 0x22e408182848013) (w 0x102c00484330eb2 0x1ee4017830f0652 0x6c2004c491073a 0x6cc0d8402f813a)) (q (w 0x2f6405c822a8133 0x178419b804d149a 0x198406c81bf04c2 0x159c19a8a531292) (w 0x2763dc85b30f7e 0x272026c04d17b1 0x2e600487b7004e 0xe5206cc48f0761)))))))) (q (q (q (q (q (q (w 0xb2c339860309da 0xba2142c0090f16 0x6de39d8327036e 0x1f14276848b0459) (w 0x13b40cb42cb8172 0x65e29287590866 0x122c0ff8bdf036d 0x13b40cb8315063e)) (q (w 0x1dca0cbc2850f86 0x180c165819701b2 0x1edc1d580b90f8a 0xcec59a40b98012) (w 0x241d587b681b3 0x1cec1b881f6832f 0xb3415b82b3075e 0x14743c584a90916))) (q (q (w 0x6de1c986070aea 0x2e605c87bd032e 0x16cc1458bb90465 0x7de305813e832f) (w 0x2c7c245833709b6 0x6dc3de80b90b66 0x1c0c558823283ff 0x29fc368865d0542)) (q (w 0x97412d8232850b 0x182c245813e84b7 0x136c3df8285066e 0x22e209fc5b308d2) (w 0x4fe09f88f90032 0x8f4424841f1275 0x197203bc0770b66 0xf8c3e384a30676)))) (q (q (q (w 0x65c12d83ff15be 0x147c2d98077027e 0x7fc0db87bd0172 0x117203bc1b706fa) (w 0x2e426d84470f16 0x20ec05c84db08fa 0x1dc3e280b909b6 0x243db83ab0916)) (q (w 0x2e6004834080ef 0x114c22a83df181d 0x133c25f8506827f 0x2e43dc89b500ee) (w 0x12fc4da850680ef 0xe8c49d40b9899e 0x123c57181330696 0x67a05cc8610172))) (q (q (w 0x12fc1c68aa10afa 0x1dc004878b099e 0x122c28684ed0916 0x158454c419789da) (w 0x12a409887bd0f86 0x107c21982cd1172 0x1dc3dd848b032e 0x13440b387c2832f)) (q (w 0x67e03b87bb095a 0x1c342dc86a30765 0x1eec2c987bf038a 0x1dc35141b780ee) (w 0x22e40bb81b6838b 0x12c427789e30eb2 0x1edc0b388f3189e 0x122c05c87730012))))) (q (q (q (q (w 0x183c03b87bb0b26 0x67c3e181970f8a 0xf120cfc1970f8a 0x1d6445c841f02ee) (w 0x6de26d89e30a1a 0x12a40ffc2cd1275 0x13440db809d0f7a 0x1f1424581c5033e)) (q (w 0x11a405c8773032e 0xeb45f583ee813b 0x164c30788f30dda 0x2ce05980b48173) (w 0x1dc04e86a306a9 0x1c12440098012 0x276279893280ef 0x291205ac02b0ebd))) (q (q (w 0x1a0c11041978d0e 0x54446419f9252 0xcec5e341b78fce 0x2c7c4c3880718ba) (w 0x71630788f30b66 0xda40d883870cdd 0x28640b38315095a 0x7143bf80150efa)) (q (w 0x1e040db80050ef2 0x1dc3c2822b0f0e 0xd14526407788d2 0xf840d8416783b2) (w 0x5cc0f68055031a 0xcdc52684ef037e 0x543be42218456 0x197c3bf85dd005a)))) (q (q (q (w 0x1e0406c8a531156 0x122c553402d836e 0x1dc400a83ed0216 0x11344d4882e847b) (w 0xb426d823d0efe 0x78c14a8221168a 0x134413581b70c56 0x1f9c19f869a805b)) (q (w 0x6143bc41b7911a 0x543bd877d0172 0x16cc065877f00ee 0x1e0432881b710b6) (w 0x9a400440b9866e 0x2e41a48786830b 0x1fd404588008173 0x1d7c0458760836f))) (q (q (w 0x46c001806e8117 0x8f610a84088443 0x22124c56d0fed 0x84400441ad835a) (w 0x9760ca82b48423 0x54a134c33b0505 0xf8c192415387c6 0x239c0e581f2850b)) (q (w 0x73415f41cb832a 0x76c115807d05c6 0xf6454882ea80fb 0x181411584f50692) (w 0x50c01780888517 0x5bc08c82bf0452 0xfd45a484f5030e 0xa2c11583490136)))))) (q (q (q (q (q (w 0x1d84013875e830f 0xd145678a648517 0xbb4447846501b6 0x8ac26583690742) (w 0xd440f642a18bde 0x136c0df856b1042 0x22544d082e10012 0x44415f818d060a)) (q (w 0xfac06d82d70602 0x1824103822b055a 0x182c0c382a103d6 0xa94013874a81b7) (w 0x1de03b877a855b 0x4c0a7843110e1 0xb7c028812302d6 0x2842f785eb02c2))) (q (q (w 0xad621980748027 0xb8418282b7812a 0x440bb828b0026 0x42c07c82ad00ee) (w 0x61c30582a101b6 0x26344384011847a 0xd404a81c70e7e 0x47a009c22b01de)) (q (w 0x1e5c00980db860a 0x1e6c07780da8027 0x1d2c028887081b7 0xc1415f80950436) (w 0x36c08f82e704e2 0x8ac00980270f36 0x5dc008828b0866 0x4e0c3823d00ee)))) (q (q (q (w 0x6941a2807d0659 0x132c1b483a105da 0x4e008822b0026 0xc14077849f1731) (w 0x13bc16c8645023e 0x4611580110026 0x1d3c15f802f0231 0x5cc02a827307c2)) (q (w 0x8ac52682d909de 0x8f403b80af0172 0xb40824013830e 0x61c3c380770026) (w 0x440ed8009047a 0x2ac1cc841c8027 0x5c114841f0b62 0x16ac5f385430bae))) (q (q (w 0xb626282950b22 0x14a017c3370339 0x1db41e783f9012a 0x17d4235802f098a) (w 0x61c277801302ee 0xbc0168bb6805f 0x9ac0ed80090ae6 0xb6277801109a2)) (q (w 0xbe1b48113009d 0x211c04a82b50451 0x4c0bb802d0516 0x8ac017822509a2) (w 0x13bc6178a4c805b 0x14415b828a80a3 0x14e11583ed0452 0xe9c145809500e9))))) (q (q (q (w 0x17cc114891500a2 0x6cc2d381131366 0xbc016805302fe 0x440ed822b044a) (w 0xb6268801302ee 0x9c54685a514e9 0xac2d984db09d2 0xa2c0db81231212)) (q (w 0x542015c30509a2 0x76400b82570b4a 0xda409d81c1015a 0x1b4268826b0056) (w 0xae11583050136 0x2840b5814f0569 0xac1f6804f0516 0xcc203402b860a))) (q (q (w 0x8a412682e902be 0x462017c4d104d6 0xbc01584ef02ce 0x76c0c3802d0456) (w 0x2c00981770022 0x1d404083d08057 0x5b40a18155017e 0x10cc27980a7013a)) (w 0x5b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,6980034645),(3,16980287575),(4,1376296),(5,163),(6,117112150016204),(7,14698045584),(8,12348456993),(9,3489931288),(10,15504023604),(11,14631420108),(12,14765711505),(13,1139537709519003701),(14,76775866388575340004229286),(16,3136185197056112009221),(18,722987208043732520057752944644),(19,712789),(20,17181663440),(21,16978968609),(22,140751381217425),(24,1031448570488528965),(26,12684992564),(27,17114505424),(28,8707894651364148551732),(29,139654017433743),(30,999918978473713826),(38,32039153918680209994088487),(43,1148540514888941654),(44,972891881876021383),(54,16980426854),(56,876630),(60,118757524668562),(65,631419546256508799318075211938),(66,14496768133),(68,9798992004),(69,1139528367697166352),(72,663550369790256805917331881988),(76,8449455560357066211380),(77,127006345150599),(79,5476443726140886613743508215889926),(81,29139474259987),(84,14352138904777051815980),(89,44534247596041),(90,139102448680976),(91,1769943792292634630),(92,105013562023960),(93,125354191757412),(94,414377898989232148),(96,95119098552372),(97,8523368657783174086788),(100,8389484597),(101,69827377479733),(102,1819524076835520565),(104,257522056647699677509469937670),(106,15369674905),(107,8560320682276428357652),(108,8523595823),(110,14429618323),(113,1824004580007124998),(114,9408947489558941622462),(118,46733271146501),(119,101166680678452),(120,257516917532217056534332588038),(122,84122639949876),(123,17114620070),(124,10000425012),(125,14295408774),(126,16040845503),(128,10268876852),(130,138546787024920),(131,139103523487844),(132,68916593826641684697088053),(133,10000310324),(135,9335092958718191763509),(136,138552828133500),(144,17114325164),(151,50583239294995),(152,140204712878296),(154,68722496970784),(155,140754468692052),(158,69827176136751),(159,2150183033803548788914180938383385),(160,144128933514870791),(162,122058542899342),(163,118209849376820),(164,125354057506916),(165,55528894341140),(166,1002769818647417039807144206357),(169,314473948469307381533257637966),(171,468430991464456233),(172,18438074320190232779202568),(173,14429601924),(176,16779010258),(180,68725651234869),(186,468429890006655012),(189,1745029),(190,140752388292821),(192,56631627399206),(193,113263389139078),(194,125906698272808),(195,2089012),(196,534854476883333206077973372969),(197,175654130839355399),(203,3099395315889243996164),(207,314468808468245914489305841670),(208,262473513614020486333089488900),(209,10773348927599370608644),(211,4381527874628413211676686955225129),(213,549493036447866899),(214,125905154768936),(216,846774597487591476),(218,1144040764491153513),(219,1144053407936053374),(220,774711505958502453),(221,1026915284316102788),(222,69825095983126),(226,4686036002956743860311),(228,1148513574035144756),(229,727940178934704265738620092457),(231,32040260732335680246677510),(232,1148544910921973926),(237,12416524340),(238,76775312932201685845663879),(240,1035923583082487942),(242,117661972496408),(243,2150190449655060461316387402489860),(244,138546787303508),(245,139652339761278),(247,981902380739707084),(250,267426484357400283168182239276),(251,67103352950430142594613351),(252,69827377856572),(253,4021858611570007154696),(254,65289853238766847010840636),(255,14765736151),(256,972894630654484501),(257,1819524075560099884),(258,14295867540),(259,126458200227942),(260,17181630671),(261,162179173105668),(262,9335034403677772824780),(263,4686036002956542386229),(264,8560118003803140194344),(266,12416393268),(268,490925348289355796),(270,37480611523167832051925012),(271,46733204037657),(272,688374454119786135678038908934),(273,4649056922773817245740),(275,572025879132758064),(276,10000318516),(277,1466420),(278,14899937485),(279,9372081034555299676359),(280,17114554581),(281,554003234286264358),(282,102266259734690),(284,69825901404205),(286,1253428),(289,101716101103669),(291,68723033874473),(292,125358687723606),(293,17114554558),(297,314474552821487180410968842286),(298,563009331076177940),(299,16845881510),(301,4685968447862754123823),(302,4612172464368526991401),(305,122060555886737),(306,120960776315014),(308,8523825199),(310,13758505095),(311,454917993894682649),(314,1144045712361316558),(315,1842040974185308206),(317,1044962122512515238),(318,55529297059881),(319,9298122839000980299817),(320,69822142816288),(321,69827176153135),(322,37480722248666069948809260),(324,14832746629),(325,117661972430864),(327,32988368936977),(328,139100905906228),(331,468396903651024913),(335,1148557008704282786),(338,954845043612090420),(340,127008962683044),(341,125908847075475),(343,135252279459892),(344,103366442385460),(345,74357498236005668710121607),(348,9298149899635568771125),(349,1459212463857246217),(350,1031446375224221858),(352,1810638),(358,1786065),(359,32644834507268216423055401),(360,572024230133956655),(361,38388006936213947981332542),(362,17114013748),(364,14429610036),(365,4612176960270029504558),(366,140747219918941),(368,12752191654),(374,7859141735599918301236),(375,140754468945972),(377,127008962699430),(378,1026922426577354792),(379,828760199112147046),(381,70126147137344930680422536),(382,563005482315620372),(383,120960776315027),(385,51682885181459),(386,12819202210),(387,3837138962656105013255),(388,846777896961876020),(389,14832804046),(390,8117540287063529193620),(392,68727664451629),(393,17114267700),(402,37480722248663321169739820),(405,139100905914530),(407,1031425481684066356),(408,101166076821556),(409,32988100501521),(414,140202162643134),(417,59380607868976),(431,1468287283748200454),(432,7859159753297231028276),(433,191323345494100),(436,14295408692),(439,468430992873742368),(441,972890232742617221),(444,139103657705574),(445,2576175538225186111841110199746604),(447,68723637919792),(448,382843355748802585),(450,140751985615053),(456,4612140932571314167849),(461,8412399913478956482584),(462,1761493),(463,68723637919785),(466,121504424288316),(468,2515291169097210935354792943665196),(470,69826236973103),(473,4686036005156035575912),(474,32040039488517980377677844),(479,8486186890875520991256),(481,68726859538473),(483,98531513050719486512644174),(484,68176902283348),(485,923326993851793540),(489,140752186966229),(490,125904350126132),(491,15369674900),(493,16979796020),(494,9445795932904865898549),(504,17114816696),(505,127006344945716),(507,959370087072161844),(509,936828446616682629),(512,1044962121573073032),(514,135252682154036),(519,468430990323638319),(521,9445732879214299815996),(522,138553901154409),(532,103366643581068),(535,127558852821127),(539,468430990793498671),(540,314474553411832532015380021308),(549,3837314625581896466439),(550,572016533216559145),(573,15369724117),(574,122060287959238),(576,140203236450457),(579,139102718173331),(591,74356280539201229489848452),(592,52232909922324),(596,15503941847),(610,16980336855),(614,1819524075560017952),(620,139103590523025),(625,309517049787042102961060036652),(640,55528894382125),(641,4021845121114304888878),(653,15503335559),(658,4026736657),(664,558503534774689840),(673,59380607877161),(681,68727664844845),(685,1071984270166769830),(690,486445391383175204),(709,468418345805676589),(711,2089213),(720,631419546256333135840313393314),(741,16040902799),(742,139654017433774),(744,572025879468318782),(751,88255274419400942389723140),(780,247613700556247612757293187076),(786,1148555905367113890),(790,30225949706237499448532996),(800,14765719759),(820,139102651064468),(822,32989308690452),(827,213856219611140),(830,218254266122244),(832,1751958533056086060),(833,222652312633348),(834,3318039),(835,224851335888900),(839,3318025),(840,876585),(843,3318029),(844,3318031),(846,88859885128368867581952006),(847,140204511641822),(848,8560329703775375245478),(853,9298203974172413624516),(858,3318049),(862,3252517),(868,3252519),(870,1328606425530335248),(872,1769972931565568044),(874,1783483730447679532),(875,1819512527668027438),(876,1819512527466643500),(877,1842030525603495980),(879,6912925781),(882,29140078297108),(883,37480611392548597437677612),(886,8389492795),(888,1071984270166843558),(892,3252549),(894,3318085),(896,10268868753),(898,3252551),(900,3318087),(902,1824016129241759820),(903,218259904036963),(907,5839167529),(911,3318097),(914,32040297616812779986280454),(916,3318109),(918,3318111),(919,1139538264443338957),(921,792729751416569992),(923,125908847075476),(966,56631627014151),(972,139102516428953),(978,1139527814585942150),(992,391835709247488007),(1005,262461424171356899304313880582),(1006,144128933447737351),(1009,22541666254865),(1011,126454038601752),(1031,4160954385),(1035,391835709717291015),(1040,69827377741886),(1043,69825297276990),(1044,382838957635182617),(1051,88859885123836129285840932),(1052,572016533216993321),(1054,69827377725500),(1060,60480052396080),(1061,17114267814),(1062,17114267826),(1064,15503909077),(1065,69827377872990),(1070,34087612129297),(1072,1761415),(1076,1139548159443697773),(1077,140202229817542),(1080,936828446482432135),(1082,968383332164452484),(1090,1139529467276443796),(1095,1745043),(1108,382843355748802580),(1117,118761551667348),(1119,4026794001),(1135,463926291520200745),(1142,69827377856604),(1144,68723033899040),(1148,57180980633648),(1151,495453137709432877),(1152,553977392339886100),(1153,563000536660877337),(1154,68725651185684),(1156,122057334734993),(1157,4649079464411789738028),(1159,55528894308390),(1161,382835108740366361),(1163,140200484732979),(1168,8560320698775009263749),(1170,140204511707358),(1174,14899962046),(1175,1126035161941188755),(1178,113260906021007),(1180,468430992874070095),(1181,14765711568),(1184,8560262142083107954821),(1189,468429891147505705),(1191,118761685827731),(1195,69825901322327),(1199,468400752277233669),(1204,140754468667597),(1207,563007134804508708),(1218,122604070346814),(1228,12349390911),(1229,12348547111),(1230,4161011729),(1234,990895283188695173),(1241,1130533264211607716),(1242,1761487),(1246,139653278580841),(1247,138553766936681),(1251,68726255165481),(1258,563000534983155732),(1259,387322213545590788),(1260,9445881522749001416894),(1265,122060556402833),(1267,4026867744),(1269,130857387729111),(1279,3837377674879047172133),(1287,12349464742),(1292,69827377799228),(1296,468430992672415785),(1298,127008492937429),(1301,58830852235300),(1309,468430992672219143),(1311,382828510462550021),(1315,1459212464192790532),(1317,468429892825489444),(1318,118210252128422),(1327,69827377455136),(1328,4501496501875354517541),(1335,3837377657284981891077),(1336,752158315597078536),(1338,76473265944723366846775390),(1341,3837386660635610390535),(1347,29140078370836),(1361,1044953874766020741),(1387,1148557009711120606),(1397,125908847075538),(1405,1148545463832297679),(1413,1062977070777933988),(1415,47833453633555),(1428,1031443076219043987),(1432,122060287901901),(1433,60480119504937),(1438,135254628827351),(1442,4161241129),(1450,120960776274015),(1464,1040435979876712614),(1468,88859885128367218314510342),(1471,981897982155882520),(1478,122060220711065),(1481,122604070322279),(1488,468429893161033796),(1499,139105000063164),(1507,314468810017979606455237853228),(1514,1475820599486753849348),(1519,122060287959187),(1520,454892702778335252),(1525,572024230133956687),(1526,32644834507263269157642261),(1539,382835107062530056),(1551,37782842978067640652111918),(1559,122058542735495),(1560,68725584339012),(1575,68726725238869),(1578,3837377684775725506565),(1582,8523726907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x50c0b283fb0795 0x25c136822902ba 0xb416080170a22 0x19d400584330052) (w 0x812014c1870056 0x13a4145801706d2 0x1244145402d89de 0xb04016850f0916)) (q (w 0x1d9400a8762805b 0xac33a802c805f 0x4c0bb8029030e 0xd3c2e888ec805b) (w 0x107c2888413095a 0x16cc2c9802e8067 0x13cc0198b330a86 0x1db43b58573005a))) (q (q (w 0x61c01586750052 0x5dc00881db0012 0x9c1e440118026 0xa61b482a48027) (w 0x24e2015c4ed00ad 0x12441c2402d8ac2 0xce2b48a20805f 0x55a027c00b0579)) (q (w 0x2c17d40518ad2 0x15612f825a80a7 0x39202bc31f04a9 0x183c09e407589f2) (w 0x1f62ca82ce80ef 0x622010c0e90041 0xa740044081834e 0x2ae0608008813b)))) (q (q (q (w 0x22056c5770011 0x15e400440af8af6 0x30614d8008817f 0x22046c08d0011) (w 0x1fc004408f811e 0x1ce039800880ff 0x2203dc07b0011 0x76c00440db85e2)) (q (w 0x3a60e6800881cb 0x22089c1d70011 0x6a4004411983aa 0x48e0d78008823f) (w 0x22043c0870011 0x84c004413b83a6 0x4f60f181e08013 0x6e20a7c1e30375))) (q (q (w 0x78c121415183c6 0xc8c0fd81f882ab 0x14cc128815082af 0x4642ac41518a6e) (w 0x8ac10a836082bb 0x576304815c82bf 0xb0c06885e70895 0x59e40b819e82cb)) (q (w 0xb1a05dc0bb0ec5 0x7e0738129003e 0x15cc08c839704f5 0x18620b5c415137e) (w 0xf941b6416d8bce 0x20c117417f88ae 0x2241e6892f088a 0xdd4091811f0d56))))) (q (q (q (q (w 0xbcc2ab81110552 0x15cc304827b0a3a 0x222041c7ad082a 0x23c108411f911e) (w 0x20c4df418781b6 0x1e340218c068107 0x20e0b580828313 0x4be071812f0d05)) (q (w 0x1fa20b5c0a502e1 0x28409e417189de 0x1ffc0fc88008143 0x1e140038778833b) (w 0x11a400d8378834b 0x12ec2638b7e834f 0x2062c980808353 0x10441598aa30111))) (q (q (w 0x27ac2ba851d04ea 0x65a0d7c3930c0e 0x4a20cbc57114de 0x202022c0450096) (w 0x37403c404b8ae2 0xe5c089855a81bb 0x147409189208227 0x6b41984123815a)) (q (w 0x6ce18d866c835b 0x6e6239840308e1 0x6ee08c80ad04f5 0x5a050c0a50141) (w 0x5f2052c3d309e6 0x13f434f417d8922 0x2ae05582b08383 0x51a07ac0f5055d)))) (q (q (q (w 0x2aa0a3c0e50276 0xc4a055c0e50522 0x8ec2c541c781ca 0x74e1b68c30839b) (w 0x75619e824b002d 0x204209cc0db0271 0xfc434f406d80da 0xbba0ebc0db09ea)) (q (w 0x76608886730c3a 0x75209cc08f0271 0x122c2768349045a 0x904294862c83ab) (w 0x3b416488a90962 0x3ac18f890300ae 0x4e624b813883b7 0x1dec0ed858f0221))) (q (q (w 0x76e0ea80270272 0x13d409b82cd0a21 0x88a09bc67309a2 0x7860d982c5081e) (w 0x31404b80a703dd 0x172c0a24097818e 0x3043128235124a 0x23403a8097013a)) (q (w 0x2c292875f0866 0xd2427a8605063e 0x75c3bc81370fe6 0x1d60e381d503b6) (w 0xf204bc3671741 0x2344f183b7097e 0xf6245800b0866 0x29e257863303e9)))))) (q (q (q (q (q (w 0x572062c9170589 0xe4c05f811901ee 0x4842d040f780ea 0x36c0c38009048a) (w 0x2608c80bf011e 0x23e245839310d5 0x26005800900e9 0x1ee03d80870111)) (q (w 0x21e04a809d018d 0x8ac072811903a1 0x31e0ed809d80ea 0x69a06dcafb002d) (w 0x1fa403a853d0012 0x242203ac0c701ee 0x13d4219808d010e 0x2c18f85250ebe))) (q (q (w 0x243bc80750fe6 0x24d2004c09d018e 0xcf40b982570142 0x2427683490382) (w 0x2d142c883dc80eb 0x27642d883370bae 0x276339829515ae 0x5cc61782730279)) (q (w 0xcdc050c69f04ae 0x4441cf84f50012 0x31e00480750b1e 0x17f442640f78902) (w 0x13f43008393090a 0x2407b8155018e 0x14742ba872e81ef 0x180427a809c8243)))) (q (q (q (w 0x4de00487170ae6 0x7ba09ec5511249 0x125c2ba822d15f6 0x9fc3fb851d125a) (w 0xd2427a80c7026e 0x4de07b80090e2e 0x35c4d9813d16e1 0xcdc1b282a3031a)) (q (w 0x22a416282c90b22 0xc7c02b837f0fee 0x13d404e811104fe 0x4dc3bd815501d6) (w 0x242b98717052a 0x27607b80c70c02 0x313a063c3430849 0x6c2018cc310062))) (q (q (w 0x26207bc10b134a 0x23c03a4035806a 0x23e00889e680eb 0x18c0d1812f0d81) (w 0x175c0f881ed0c66 0x88c13382610786 0x76417c82950642 0xcdc202877b147e)) (q (w 0x15cc32889e706b2 0x4430282950ff6 0x1d404e80090e2e 0xb34015851280c7) (w 0xae339813112d2 0x40416c848f00f1 0x18c2c787f280eb 0x15d4217808880f3))))) (q (q (q (q (w 0x26628e8497010a 0x13d40b781430142 0xcdc4e387eb0ef2 0x2403c8063073e) (w 0x55418f80c4813b 0x2861cf8337023a 0x4940f881bf1095 0x4740aa85730142)) (q (w 0x274004807911e2 0xb5404ec009052a 0xa2050c0630ef2 0x1d7c01a809510e2) (w 0x17403587eb083e 0x7240f883c31666 0x88c12c826104ce 0x279c1ac83210632))) (q (q (w 0x2c32882950022 0x2403c85730fde 0x274031822b0142 0x44af87da8013) (w 0x91c190808e8053 0x18e1b68456806b 0x22203cc19502c9 0x15a039c07300fe)) (q (w 0xd94233807f81be 0x1df418f85930736 0x196c4808660811f 0x2ccc485839e812b) (w 0x10ac2188016813b 0x2cf42f581608143 0x30439940c5888e 0x4062dd837a8183)))) (q (q (q (w 0x5a062c0c503fd 0x5e24589b5167a 0xcaa085c00b0469 0x2c3d241318016) (w 0x4f600582ec826f 0xa7a0a1c00b0609 0x2c3cc41458016 0x596005849e82c3)) (q (w 0x42a005c00b10e9 0x30606081310852 0x42e2d98b9303ed 0x155a01bc2cd006d) (w 0x2b628e8119015a 0x1a0a0b7c60f0871 0x5ec08f417380ca 0xd5c1478202823f))) (q (q (w 0x7062e086f0830f 0x1f6a0e3c6150e19 0x8ec47f41c980ee 0x75e30480ac83a3) (w 0x5a20ecc3791021 0x209a0b4c1b30402 0x11641a783530a62 0x78e075838108ae)) (q (w 0xb220f7c223073d 0x151a0d0c8290342 0xb8a026c545009a 0x174c02641f581d2) (w 0x17940f0837f050e 0xae20f0c2c50b36 0x28404d808701f6 0x8c41a4814900e6))))))) (q (q (q (q (q (q (w 0xc7c16280bb0546 0x2c400484cb000e 0x80c1f4814c80e7 0x32c41e815703f2) (w 0x77c1704087863e 0x204c0ea87f88137 0x20740ea87fe8143 0x32e18b866c8177)) (q (w 0x2d207dc0b503d1 0x86412a4149800e 0x27ac3b1414d8646 0x176a0abc7610eca) (w 0x7a063c325018e 0x298416341df8236 0x5060a0812683ef 0x80640086690fe9))) (q (q (w 0x49c09681410441 0x12a416684008423 0x84e0eb87f7017e 0xd8c21184a50e19) (w 0x17a40fb826f0bb6 0x34c06786590caa 0x46c14c880f054e 0x16e4342868f0422)) (q (w 0x1741098141024e 0x33e2d8806d025a 0x55e109808d02ad 0x2fc1c981190ab5) (w 0x1d8428d811e8427 0x84e10987e90433 0xd3c1a889ff0591 0x10941da86150cbe)))) (q (q (q (w 0x78c13780970e1a 0x33c0bb81570426 0x33e03685b10b72 0x16540fb8421038d) (w 0x34c2eb85d90bbe 0x46c14c8065054e 0x49c342868f0422 0x19635e8141025a)) (q (w 0x28943fb84c9009d 0xea20e3c1e901f6 0x128427083bb07fe 0x8620e3c4db038e) (w 0x2f20f1c0fb144a 0x1c3425b88f906a6 0x78c13780970942 0x5dc04a84db038e))) (q (q (w 0x1cac39c80cf00ca 0x1b6c36c86d50e42 0x242032c06d0196 0xa6402f812b008e) (w 0x1a5c3418213008f 0x384075806d099a 0x84a02fc06501ce 0x3ac036805f02ee)) (q (w 0x4dc07d405f80ca 0xfc023809183d2 0x11c0bb8090808f 0x1b6434b8683007e) (w 0x38402f85b118ba 0x19406f80eb01ce 0x202c0ea87f6808f 0x88c4ce821080bf))))) (q (q (q (q (w 0x32c36c86850d1e 0xfc00181de80cb 0x24bc15180890bbe 0x1474091825705d6) (w 0x246304811900be 0xd4c2eb825710d1 0x47a04bc1cf062a 0x13240488097007e)) (q (w 0x78c07d85b101fa 0x5dc08c80bb0426 0x131426881fe8123 0x113c0ed81b7012f) (w 0x1af40328091017b 0x32c36c86d50d0a 0x19602380bb0142 0x24609182ab0111))) (q (q (w 0x804067c1450011 0x2ec03280df01d6 0xa0a023c0470142 0xcec2ec88f902a6) (w 0xa1c1d685bb01b2 0x175c2c88bb680cb 0xc5419b826704ae 0x464143835b06b2)) (q (w 0x10640a285cc81b3 0x2f410981e301f6 0x2ec12c80d902ee 0x1c402380650142) (w 0x3660dd87ea808f 0xd6207ec94f035d 0x177c14c86b90152 0x104010806f02da)))) (q (q (q (w 0x1334093812d0d1e 0x1a82037c21f01d6 0x16c404a84db0232 0x3ac037817702ae) (w 0xe4c2b6839d01b2 0x1c4023806d0abe 0x11c0dd89bc8153 0x2a405081d50726)) (q (w 0x147421780908153 0x1ec02982488123 0x13442af8491111e 0x136c0c1816a81b3) (w 0x9e40bb80950ec2 0x741c785b100de 0x48413d80ad085e 0x19443fd851f0a3a))) (q (q (w 0x924304811901d6 0x1fe42af80d90fd2 0x7605487ff008e 0x17c28e812101b5) (w 0x242af82310ada 0x24bc044406f9002 0x1ffc00e806e812b 0x7602380a90ff2)) (q (w 0xe5c089803b00b5 0x223c08f864100f6 0x194424881190996 0x11a40ec80bf0222) (w 0x24457d830a8077 0xda023c0bf0a3a 0xec40e80378462 0x7423481a70222)))))) (q (q (q (q (q (w 0x16e0bb80b4803b 0x5742fd81431499 0xe4c05f82370232 0x302037c01d00da) (w 0x223c0448093021a 0x1fdc0c6810e8123 0x22a40a582c906ca 0x146c04887e901d6)) (q (w 0x8dc1478761011a 0x76400e801b063a 0x5d4280408d80de 0x20c02388090336) (w 0x44401d881d0232 0x76405f808d0ffe 0x56200ec01d00de 0x11a407d403b8092))) (q (q (w 0x30c1b980168093 0x19f41a7814080df 0x179c21d8827058a 0xeec1de84e1043a) (w 0x72c41b80c70326 0x1b5438f872d0d92 0x15cc14a80650db2 0x19606587e300e2)) (q (w 0x214423487e30092 0x4ac01d819e8107 0x1ac0bb82930666 0x20c07580e10092) (w 0x1c400e806d10a2 0x253c037403b88d2 0x3ac3f1876d0916 0xe4c0aa88510fea)))) (q (q (q (w 0x75400e803b0142 0x82a01dc60b08d2 0x7cc41b830700d2 0x63c10b828d0ae6) (w 0xec00e818f0146 0x3ac54380648077 0x1f8c28d87608093 0x134424882ff0112)) (q (w 0x774006406582f6 0x19406f8885040a 0x12440bd82ff0112 0x1fa2032c4d10ca2) (w 0x6c00e80650092 0x2002024c03b03b2 0x764024801b019e 0xcdc42e401b8076))) (q (q (w 0x47c28d809b0ed6 0x4440ec801d02aa 0x1c200dc03b0036 0x1b5c0c3401d8026) (w 0x12600987fa8077 0x244a032c009036d 0x96075816d004a 0x1bf409780d302fd)) (q (w 0x9435c86c10cee 0x6240c0402581d6 0x9a2036c0eb008a 0x16cc2b581c30466) (w 0x2de42de838880df 0x7c2f28083809a 0x1a1400180010236 0x1b4436386d90e12))))) (q (q (q (q (w 0x1522001c0710196 0x7e0228a3b0316 0x177c2f282a70d06 0x1b6434086b90006) (w 0x4a2001c0cb00e2 0x66400f89d717aa 0xb1416485e5054e 0xc372831d02ee)) (q (w 0x1b6438480828007 0x31200fc6d10d8e 0x1c1439840458916 0x151420183c709c2) (w 0x197433085dd0c2a 0x7a041c5bf0676 0x1464036801f8296 0x14a001c21f0006))) (q (q (w 0x7a029c491015e 0x1a7200fc5190196 0x1b1c381800d06be 0x37c05b88851176) (w 0xfc02987f7003e 0x121c0bd807b0112 0x1243f484d10922 0x50408a8172801b)) (q (w 0x1f7200fc127025a 0x39c0708683022e 0x2d402d803b003e 0x36024800d000e) (w 0x20c1ac800700b5 0x3600680550676 0xe07580830005 0x25c024800d004e)))) (q (q (q (w 0x104012400d8036 0x3ac093812d0042 0x6c2b3800c803f 0x21241f180c6801b) (w 0x15ac14a85b3089a 0x1b405186828043 0x960ca851918aa 0xa4c0f8899b06b1)) (q (w 0x1c7c010806b02ee 0x7454380cb0db2 0x59a01dc56b00de 0x38439b87e900b6) (w 0x1344083803b01be 0x65a01dc097003a 0x28c2b283e7052a 0xec0ca88df14f6))) (q (q (w 0x94010403b8ad6 0x2a1c3f186d90e3e 0x7401d80eb043e 0x342b5815500de) (w 0xe743fa400d8036 0xac400401d83aa 0x7403280070922 0x1db2010c0bd003b)) (q (w 0x6dc3f184d10032 0x113c07580210012 0x292006c00d003a 0x19d4248817d005e) (w 0x343f986510033 0x1dac277803c803b 0x157c2b1801f02ee 0x44401388150006)))))))) (q (q (q (q (q (q (q (w 0x2cc400b4003889e 0x1f8c3b5843309de 0x44424580030c16 0x6c00e844f01d6) (w 0x9b40444003801a 0x207401b80088037 0x1fd2001c00d0006 0x2bc585400d8012)) (q (w 0x814320830c803b 0x2fb200fc4cb0922 0x37c23381fd06ca 0x132c39b880b0b26) (w 0xe2a010c0df0922 0x10f40de846f022e 0x682012c3c109ba 0x9425980eb01da))) (q (q (w 0xc442cc87090e52 0x20f450c81f9019a 0x32418f860f00ee 0x1d8c039880a804b) (w 0x164c0c6801d1006 0x37c02b82c90b22 0x3418f8525003e 0x71200ec025004e)) (q (w 0x82012c5670192 0x32c0f04021806e 0x159c064831f00ae 0x1b7c012800d0042) (w 0x7a00ec01d0ace 0xae006802181be 0x5a00ec01d0005 0x122c305802f845a)))) (q (q (q (w 0x8401dc7e902e2 0x68201ec01d01d6 0x22a4164852900ee 0x3b40a6807100ae) (w 0x6401d403f863e 0x7401f86510c56 0x200201fc003007a 0x112020c39d006e)) (q (w 0x244008905095a 0x7401e803f0082 0x18ac00c401d8006 0x89a00cc0030ca2) (w 0x1dc2718573052a 0x24140a680710196 0xf601d831f01d6 0xba01fc39301f9))) (q (q (w 0xbe305848b09de 0xc00e80190079 0x1f0418f81c88033 0x8401ec60f0622) (w 0x15d44a081508043 0x82020c2a90a3a 0x49404340218192 0xf42b9831f13ce)) (q (w 0x6401080270fde 0xaa00cc003003a 0x22010c01901d6 0x24ec05088010552) (w 0x12b42f2818d0a8e 0x7bc1338261083e 0x2744ea82c50592 0x534038831f168a))))) (q (q (q (q (w 0x15cc0d982fd00be 0x7400c80030042 0xae01b880a8043 0x9741c883e900f1) (w 0x1640aa82e6806f 0x2bac13285ef0bfa 0xdd423d82cd0996 0x15cc24880810056)) (q (w 0x84013800d003a 0xda001c0030032 0x5a00cc31f0ae2 0xbc3bd40178c16) (w 0x8bc04a401d8006 0x6ec091847b085e 0x182405f851d03ae 0x164c18f81f88043))) (q (q (w 0x1c32880210efa 0x9c0d2846903ca 0x792003c003003a 0xc00e8469008e) (w 0x1e1c0e081a9011e 0x124405f8119000e 0x9c0d2846903ca 0x7f2003c01d0006)) (q (w 0x8618f859300fe 0x37c1dc8b2900f5 0xdd423d80d7059a 0x79424880210efa) (w 0xc01381a508d2 0xc00387e7003a 0x2bc010877c8057 0x124400387e70056)))) (q (q (q (w 0x9c0d2846903ca 0x692003c01d0006 0x1e04107401d804e 0x42c3bf40218006) (w 0x2e4010877d007e 0x1e1c00385730c1e 0x1e12010c00303aa 0xe743bc8021012e)) (q (w 0x102010c0030916 0x1df423d82cd06ea 0x7400384910096 0xc01081e50ef6) (w 0x15cc3c081c48057 0x84003877b003a 0xde001802b0efe 0x13d401983a5009d))) (q (q (w 0x5a412387810446 0x1244025877d06ea 0xdc3c3802b0efe 0x1c00e831f073e) (w 0xc010877b03ca 0x1e00f81030007 0xa010c1610ffd 0x123406e402b8272)) (q (w 0x3fc0ad40378006 0xde001803701e6 0xdc3f480030042 0x107c5aa8a748043) (w 0x16cc2268b330b22 0xf6268802b052a 0x264090800f0419 0xc24b8641006e)))))) (q (q (q (q (q (w 0x7ec192400f89a2 0x2ccc18a84230166 0x16cc226803d18ba 0x125c007820700de) (w 0xa5401b80650006 0x3e058851f0056 0x136432084e90419 0xc01b849704c6)) (q (w 0x3c045844f09a2 0xdc3ff8021089e 0x17841348724807b 0x37c5438be103ce) (w 0x9f403384970266 0x7cc021805d00ca 0xac4878295032a 0x113c3fd803d020e))) (q (q (w 0xc01b87ff0042 0x3cc00d820c807b 0x1c04320808509d2 0xc01b849704c6) (w 0x1ffc01e808b09a2 0x6e010844f006e 0xac4e380d50fed 0x8600180370036)) (q (w 0xce414a822705b5 0x12bc258807705a6 0x1fa40f5819d107a 0xac18f80210012) (w 0x6c31580370ff6 0x1400c802a8037 0x3c3f940198036 0x52400d8005000e)))) (q (q (q (w 0x6c00280070fe6 0x9a42f08be0801f 0x424099872501be 0x243fa802b0006) (w 0x6c00287eb0fde 0x125c068831d000e 0x10c02e827d00fa 0x243c14a819503e6)) (q (w 0x1c015800f0fd6 0x3e001801b000a 0x18453840198032 0x6ac151868305d6) (w 0x1b5421e870f0bd2 0xce40b781790c12 0xa435a8207066e 0x91c1cf89e7044e))) (q (q (w 0x6414a80cd004a 0x3c307831f00ee 0xac01b8003023a 0x1c3f780090fea) (w 0xac2b9801b000a 0x3a44cc83568007 0xc1b4801e800f 0x6600180f0801f)) (q (w 0x6e001823d0ef5 0x7e001836907ad 0x4b2010c00300e9 0xc077402580d2) (w 0xae00183688053 0x68a01bc0030455 0xc158403d8006 0x10600182d8807f))))) (q (q (q (q (w 0x4f2021c0030dcd 0xc17a40458006 0x1260018308808f 0xf52025c003065d) (w 0xc1ed404f8006 0x15600183f280a7 0xe202bc00307ed 0xc00a40398006)) (q (w 0x1660018104802b 0x85202dc00301f1 0xc008405d8006 0x17e00180e48023) (w 0x6b2030c0030309 0xc0af40658006 0x1a600180f480cf 0x6c2035c0030155))) (q (q (w 0xc0a3406d8006 0x1ce00180f680df 0x2002001c0030809 0x243c340758012) (w 0x1e600481ea80ef 0xdc025805b0111 0x12e037805f00ca 0xc54003c0070261)) (q (w 0x16e008805f00c2 0x1fbc00685670389 0x543f6804b0fd2 0x16e00f805b0fe6) (w 0xc5400f80070221 0x12c008805f00c2 0x1d8416e8852800f 0x19d445f85b3107a)))) (q (q (q (w 0x24013820700f2 0x18418a8015003e 0x18ac02d804b0022 0x7441424007800e) (w 0xa0462e8849089a 0xa54008851f13ce 0x12e2d980070ad2 0xee00f84690075)) (q (w 0xce423480710085 0x17e401c800a80b7 0x11fc23e8bdf0b4a 0x13bc305848b002e) (w 0x7b411f805a8017 0xd6419b8a4d037e 0xdc2b9835b0502 0x5e00382950022))) (q (q (w 0x5c234800b0175 0x10ec25880628017 0x5e0718683025e 0x13c02e81651719) (w 0xcdc4c2860b006e 0x182c02e800300d2 0x1dfc245810a8007 0x542b980030172)) (q (w 0x5a001c60f000e 0xa542b983070a3e 0x1b6435e86f9007a 0x297c1408a3f0daa) (w 0x4428f8003026a 0x1c01d846900e2 0x634018813e8007 0x7b41fe85e30a2e))))))) (q (q (q (q (q (q (w 0x70c21b803300a2 0xd6418c8223014e 0x1dc09a829513ce 0xc050856b0042) (w 0x1c00a801f0a3e 0x2c23480710022 0x28fc0e940038076 0x89c37e859905b6)) (q (w 0xc6419d82030766 0xd642d9804b006a 0x1fe403a856906b6 0x147c00d87e900e2) (w 0xc0088015003e 0x12a001c007052a 0x340038569038a 0x5400f87ef0fda))) (q (q (w 0x1c00187170006 0x15c02480888007 0xb84074813b0262 0x17c01b806b0286) (w 0xc544f38a1900b2 0x1fdc008877b00ce 0xa40a140078006 0xdc02082e50112)) (q (w 0x2e037805f0c16 0x11402f80e9141d 0xc0838808802b 0xdc02f8014802f) (w 0x2c3c0dc838a8037 0x7e40b8115087e 0x5200cc0190049 0x560018047006e)))) (q (q (q (w 0x23b4258839d0ef1 0x6433e40258b3e 0x1b54392870b003e 0x53a00cc8170db6) (w 0x58c039806d049e 0x1dea00fc0030056 0xefa014c48b092e 0xa423e83830726)) (q (w 0x13bc001877d0ef6 0x402014c0530ef6 0x23b41d983190642 0x164c2b687e9033a) (w 0x1c432887f7000e 0x1e001802900b2 0x12bc2dd85b9183d 0x23b41d981f90ef2))) (q (q (w 0x164c2b68025073a 0x16400380210efa 0x1e00180710052 0xdbc11c8c5d0099) (w 0xb9a010c5b30a32 0x1fe4012c6090232 0x1fec3fb856d0042 0x17c0088037005e)) (q (w 0x8e402140298006 0xce4140835b0ff6 0xa5401787f706b2 0xc600180110052) (w 0xce414087fb0085 0xa54008835b06b2 0x1b32019c029005e 0xa5c41b834307be))))) (q (q (q (q (w 0x6442cb894b039a 0xd6c14080310066 0x15bc14a8011000e 0xc01787f70052) (w 0x40400f87e8800f 0xd6c4768315095a 0x15bc01b87fb0766 0x1bb430780110aa6)) (q (w 0xa5401787f70b26 0x1e00180070052 0x255c62e85031071 0x4c1b78021005a) (w 0x442d980170ada 0x9200fc00708d2 0x7c0ec803700be 0x72010c00708d2))) (q (q (w 0x291c4a5401d80aa 0x19f434386d50dfe 0x150c2eb86590606 0xbe41408013004e) (w 0x7440b8a6f13ce 0x4414a8359066e 0x5c2b6801f03b2 0x96010800708d2)) (q (w 0x80c5e383030d05 0x205c01285970b2a 0xbe419b801d14de 0xa0414a89e706b2) (w 0x7c0ec80130022 0x1c23480170ada 0x543f540138042 0x560018007004e)))) (q (q (q (w 0xaec0008023013d 0xd342ed842506d6 0x1bfc39086991042 0x292c13b86d904a6) (w 0xc64013896f1456 0x164c30782d10642 0x62b680070026 0xc54000818d007d)) (q (w 0x15b447681f917d6 0x183c02f80150b26 0x1b2000c0110026 0xfc02e87790056) (w 0x643648837031a 0xa0434881c50daa 0xd41ad83150632 0x440008573052a))) (q (q (w 0x4c0038027006e 0xdc1a381f48003 0x2002003c60500be 0x240da80050016) (w 0x429e801b001a 0xdc022400b8006 0x204c004800700be 0x46417b40078002)) (q (w 0x17c01b800b000e 0x3c00640078002 0xa24287400b8002 0x25c33a80890412) (w 0x104277848b10c2 0x202c2b8800500ea 0xc003800b0002 0x78009001e)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h44 h56 h58 h59 h60 h64 h75 h78 h79 h91 h96 h100 h112 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4132,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1026,(R u37 Z1961 37),(R u121 Z3036 121)⟩,⟨(R u100 Z180 100),(R u32 Z1187 32),(R Z2220 u75 75),Z3323⟩,⟨(R u78 Z497 78),(R u21 Z1458 21),(R u112 Z2464 112),Z3642⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,(R u37 (R u21 Z2710 21) 37),Z3934⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1057 21),(R u56 Z2021 56),(R u121 Z3138 121)⟩,⟨(R u79 Z331 79),(R (R Z1232 u96 96) u120 120),(R u37 Z2287 37),Z3418⟩,⟨Z567,(R u32 Z1515 32),Z2547,Z3696⟩,⟨Z906,(R u100 Z1847 100),Z2771,Z4003⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1083 21),(R u121 Z2093 121),Z3198⟩,⟨Z402,Z1305,Z2361,Z3495⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u91 Z1592 91),Z2610,Z3774⟩,⟨Z942,(R u37 Z1879 37),Z2849,Z4029⟩⟩,⟨⟨Z147,(R u21 Z1140 21),(R Z2166 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z462,(R u91 (R Z1388 u75 75) 91),(R (R Z2404 u15 15) u48 48),Z3559⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 (R u65 Z1703 65) 101),(R u56 Z2648 56),Z3908⟩,⟨Z985,(R u37 Z1907 37),(R u57 Z2925 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1032,(R u37 Z1972 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z184,(R u32 Z1193 32),(R u100 Z2251 100),Z3328⟩,⟨Z501,(R u85 Z1475 85),(R u112 Z2478 112),Z3649⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1787 u33 33) u36 36),(R u101 (R u85 Z2736 85) 101),Z3981⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1062 85),(R u100 Z2044 100),Z3155⟩,⟨(R u79 Z343 79),(R u57 Z1254 57),(R u101 Z2320 101),Z3427⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1533,Z2560,Z3747⟩,⟨Z922,(R u100 Z1857 100),Z2798,Z4008⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1105 85),(R u121 Z2106 121),(R Z3206 u122 122)⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u112 Z2367 112),Z3501⟩,⟨(R u78 Z651 78),(R u91 (R u79 Z1598 79) 91),(R (R Z2618 u59 59) u179 179),Z3823⟩,⟨(R Z960 u27 27),(R u101 Z1889 101),(R Z2854 u120 120),Z4039⟩⟩,⟨⟨Z155,(R Z1154 u151 151),Z2170,Z3259⟩,⟨Z474,(R u91 (R Z1392 u75 75) 91),(R u112 (R u79 Z2412 79) 112),Z3599⟩,⟨(R u79 Z770 79),Z1732,(R u56 Z2654 56),Z3913⟩,⟨Z1001,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R u101 Z1987 101),(R u57 Z3111 57)⟩,⟨(R (R Z272 u5 5) u14 14),(R u56 (R u32 Z1197 32) 56),(R u112 (R u100 Z2260 100) 112),Z3359⟩,⟨Z505,(R u85 Z1493 85),(R u112 (R Z2485 u80 80) 112),Z3665⟩,⟨Z896,(R u100 Z1798 100),Z2753,Z3990⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1068 85),(R u112 Z2052 112),Z3168⟩,⟨Z353,(R u121 Z1271 121),Z2346,Z3445⟩,⟨(R (R Z612 u75 75) u80 80),(R u78 Z1545 78),(R (R Z2567 u58 58) u178 178),Z3753⟩,⟨Z926,(R u100 Z1866 100),Z2806,Z4016⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1109 85),Z2135,Z3211⟩,⟨(R u1 Z420 1),Z1331,(R u112 (R u78 Z2371 78) 112),Z3517⟩,⟨(R u78 Z703 78),(R u32 Z1614 32),Z2627,Z3872⟩,⟨Z969,(R u101 Z1894 101),(R u56 Z2862 56),Z4044⟩⟩,⟨⟨Z172,(R u85 Z1166 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263⟩,⟨(R Z484 u14 14),(R u91 Z1428 91),(R u112 Z2416 112),Z3612⟩,⟨(R (R u79 Z774 79) u80 80),(R u100 Z1750 100),(R u60 Z2662 60),Z3921⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1936 101),(R u121 Z2938 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4160,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1046 21),(R u101 Z1998 101),(R u57 Z3124 57)⟩,⟨(R u78 Z290 78),(R u56 (R u32 Z1202 32) 56),Z2276,Z3388⟩,⟨(R (R Z533 u15 15) u27 27),(R u32 Z1504 32),(R u57 Z2490 57),Z3689⟩,⟨Z900,Z1809,(R u56 Z2767 56),Z3997⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1077 21),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z375 u136 136),Z1288,(R (R Z2355 u14 14) u48 48),Z3488⟩,⟨(R (R Z616 u75 75) u80 80),(R u32 Z1557 32),(R Z2592 u122 122),Z3757⟩,⟨Z930,(R u100 Z1870 100),(R u56 Z2814 56),Z4024⟩⟩,⟨⟨(R u65 Z130 65),Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3231⟩,⟨(R u65 Z441 65),(R Z1339 u122 122),(R u78 Z2375 78),Z3524⟩,⟨(R u78 Z717 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2644,Z3900⟩,⟨(R u91 Z979 91),(R u101 Z1901 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4082⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1170 85),Z2213,Z3318⟩,⟨(R u78 Z491 78),(R u21 Z1449 21),(R u79 Z2424 79),Z3635⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),(R u100 Z1754 100),(R u100 Z2683 100),Z3929⟩,⟨Z1021,Z1957,(R u121 Z2942 121),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4141,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1027,(R u37 Z1969 37),(R u121 Z3037 121)⟩,⟨Z181,Z1188,(R Z2221 u75 75),Z3325⟩,⟨(R u78 Z498 78),(R u21 Z1462 21),(R u112 Z2466 112),Z3644⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R u37 (R u21 Z2716 21) 37),Z3935⟩⟩,⟨⟨(R u1 Z42 1),(R u21 (R Z1059 u5 5) 21),(R u56 Z2027 56),(R u121 Z3143 121)⟩,⟨Z332,Z1235,(R u37 Z2290 37),Z3420⟩,⟨Z570,Z1518,Z2548,Z3742⟩,⟨Z908,(R u100 Z1851 100),Z2778,Z4004⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1085 21),(R u121 Z2096 121),Z3199⟩,⟨(R Z403 u80 80),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2362 78),Z3496⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1595 79),Z2613,Z3810⟩,⟨Z943,(R u37 Z1880 37),Z2850,Z4032⟩⟩,⟨⟨Z149,(R u21 Z1142 21),(R Z2167 u122 122),Z3252⟩,⟨Z463,(R u91 Z1389 91),(R (R Z2406 u15 15) u48 48),Z3560⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 (R u65 Z1704 65) 101),(R u60 Z2649 60),Z3910⟩,⟨Z989,(R u37 Z1908 37),(R u57 Z2926 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1033,(R u37 Z1973 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u100 Z185 100),Z1194,(R u112 (R u100 Z2254 100) 112),Z3351⟩,⟨(R u78 Z502 78),(R u85 Z1481 85),(R u112 Z2482 112),Z3651⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1788 u33 33) u36 36),(R u101 (R u85 Z2742 85) 101),Z3982⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1064 85),(R u112 Z2046 112),Z3158⟩,⟨(R u79 Z344 79),(R Z1256 u27 27),Z2325,Z3428⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1536 78),(R (R Z2562 u58 58) u178 178),Z3749⟩,⟨Z923,(R u100 Z1859 100),Z2799,Z4013⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1106 85),(R u121 Z2109 121),(R Z3207 u122 122)⟩,⟨(R u1 Z408 1),Z1325,(R u112 (R u78 Z2368 78) 112),Z3503⟩,⟨(R u79 Z656 79),(R u79 Z1599 79),(R (R Z2619 u59 59) u179 179),Z3854⟩,⟨(R Z962 u27 27),(R u101 Z1890 101),(R Z2855 u120 120),Z4040⟩⟩,⟨⟨Z158,(R u85 Z1156 85),Z2181,Z3260⟩,⟨Z475,(R u91 (R Z1393 u75 75) 91),(R u112 Z2413 112),Z3603⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R (R Z1734 u33 33) u36 36),(R u60 Z2656 60),Z3916⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1932 101),(R u121 Z2935 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1040,(R u101 Z1988 101),(R u57 Z3112 57)⟩,⟨(R u78 Z284 78),(R u32 Z1199 32),(R u112 Z2262 112),Z3372⟩,⟨Z509,Z1496,(R u112 (R Z2486 u80 80) 112),Z3666⟩,⟨Z897,(R u100 Z1799 100),(R u56 Z2764 56),Z3992⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1073 85),(R u112 (R u100 Z2055 100) 112),Z3178⟩,⟨Z371,(R u121 (R u91 Z1274 91) 121),(R (R Z2351 u14 14) u48 48),Z3472⟩,⟨(R (R Z613 u75 75) u80 80),(R u78 Z1546 78),(R Z2588 u122 122),Z3754⟩,⟨Z927,(R u100 Z1867 100),(R u56 Z2811 56),Z4017⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1110 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3225⟩,⟨(R u1 Z421 1),(R Z1336 u122 122),Z2372,Z3519⟩,⟨(R u78 Z705 78),(R u32 Z1620 32),Z2639,Z3895⟩,⟨(R u91 Z970 91),(R u101 Z1895 101),(R u56 Z2863 56),Z4045⟩⟩,⟨⟨Z173,(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u112 Z3293 112)⟩,⟨(R u78 Z486 78),Z1434,(R u112 (R u79 Z2417 79) 112),Z3613⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u100 Z1751 100),(R u60 (R u56 Z2665 56) 60),Z3922⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1937 101),(R u121 Z2939 121),Z4122⟩⟩⟩,⟨⟨⟨⟨Z35,Z4161,Z35,Z35⟩,(R u21 Z1048 21),(R u101 Z2000 101),Z3129⟩,⟨(R u78 Z293 78),Z1214,(R u37 Z2278 37),Z3412⟩,⟨(R (R Z538 u15 15) u27 27),Z1507,(R Z2511 u33 33),Z3690⟩,⟨Z901,Z1810,(R u56 Z2768 56),Z3998⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1078 21),(R u57 Z2074 57),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z378 u136 136),Z1293,(R u112 Z2356 112),Z3489⟩,⟨(R Z617 u80 80),(R u32 Z1562 32),(R Z2593 u122 122),Z3765⟩,⟨Z932,(R u37 Z1873 37),(R u56 Z2815 56),Z4026⟩⟩,⟨⟨(R Z139 u75 75),(R u21 Z1130 21),Z2150,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z450 65),(R Z1340 u122 122),Z2382,Z3525⟩,⟨(R (R u78 Z718 78) u80 80),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2645,Z3901⟩,⟨(R u91 Z980 91),(R u101 (R Z1904 u69 69) 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1171 85),Z2217,Z3319⟩,⟨(R u78 Z492 78),(R u21 Z1452 21),(R u79 Z2426 79),Z3637⟩,⟨Z830,Z1755,(R u100 Z2689 100),Z3930⟩,⟨Z1022,Z1958,(R u121 Z2943 121),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1028,(R u37 Z1970 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u100 Z182 100),(R u56 Z1189 56),(R Z2222 u75 75),Z3326⟩,⟨Z499,(R u21 Z1464 21),(R u112 Z2467 112),Z3645⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,(R u37 (R u21 Z2719 21) 37),Z3938⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1060 85),(R (R Z2033 u36 36) u48 48),(R u121 Z3144 121)⟩,⟨(R u79 Z334 79),(R u57 Z1242 57),(R Z2299 u173 173),Z3424⟩,⟨Z576,(R Z1525 u14 14),Z2551,Z3745⟩,⟨Z920,(R u100 Z1852 100),Z2796,Z4006⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1103 85),(R u121 Z2100 121),Z3204⟩,⟨(R Z404 u80 80),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3498⟩,⟨(R u79 (R u78 Z647 78) 79),(R u91 (R u79 Z1596 79) 91),(R (R Z2615 u59 59) u179 179),Z3816⟩,⟨Z946,(R u37 Z1885 37),Z2851,Z4033⟩⟩,⟨⟨Z152,(R u21 Z1143 21),(R Z2168 u122 122),Z3257⟩,⟨Z469,(R u91 (R Z1390 u75 75) 91),(R u112 Z2409 112),Z3561⟩,⟨(R u79 Z765 79),Z1712,Z2651,Z3911⟩,⟨Z990,(R u37 Z1910 37),(R u57 Z2927 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4148,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,(R u101 Z1985 101),Z3105⟩,⟨(R u100 Z186 100),(R u56 Z1195 56),(R u112 Z2256 112),Z3352⟩,⟨(R u78 Z503 78),(R u85 Z1488 85),(R u112 (R Z2483 u80 80) 112),Z3661⟩,⟨Z883,(R u100 Z1796 100),(R u101 (R u85 Z2745 85) 101),Z3983⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1065 85),(R u112 (R u100 Z2048 100) 112),Z3166⟩,⟨(R u79 Z346 79),(R u121 (R u91 Z1265 91) 121),Z2329,Z3441⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1543 78),(R (R Z2563 u58 58) u178 178),Z3750⟩,⟨Z924,(R u100 Z1864 100),(R Z2802 u120 120),Z4014⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1107 85),Z2112,(R Z3209 u122 122)⟩,⟨(R u1 Z414 1),Z1326,(R u112 Z2369 112),Z3505⟩,⟨(R u79 Z657 79),(R u32 Z1608 32),Z2625,Z3866⟩,⟨(R u91 Z967 91),(R u101 Z1891 101),(R Z2856 u120 120),Z4042⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1157 85),Z2188,Z3261⟩,⟨Z479,(R u91 Z1422 91),(R u112 Z2414 112),Z3606⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R (R Z1735 u33 33) u36 36),(R u60 (R u56 Z2658 56) 60),Z3917⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1933 101),(R u121 Z2936 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R u101 Z1996 101),(R u57 Z3117 57)⟩,⟨(R u78 Z287 78),(R u56 (R u32 Z1200 32) 56),(R u100 Z2264 100),Z3375⟩,⟨Z516,Z1500,(R u112 (R Z2487 u80 80) 112),Z3668⟩,⟨Z898,(R u100 Z1800 100),(R u56 Z2765 56),Z3995⟩⟩,⟨⟨(R u65 Z68 65),(R u85 (R Z1075 u69 69) 85),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z372,(R u121 (R u91 Z1277 91) 121),(R (R Z2352 u14 14) u48 48),Z3473⟩,⟨(R (R Z614 u75 75) u80 80),(R Z1548 u96 96),(R Z2589 u122 122),Z3755⟩,⟨Z928,(R u100 Z1868 100),(R u56 Z2812 56),Z4021⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1111 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3226⟩,⟨(R Z429 u137 137),(R Z1337 u122 122),(R u78 Z2373 78),Z3521⟩,⟨(R u78 Z706 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2641,Z3898⟩,⟨(R u91 Z971 91),(R u101 Z1896 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4048⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨Z488,(R (R Z1446 u96 96) u124 124),(R u112 (R u79 Z2418 79) 112),Z3632⟩,⟨(R u79 (R Z776 u75 75) 79),(R u100 Z1752 100),(R u100 Z2676 100),Z3923⟩,⟨Z1016,(R u101 Z1938 101),(R u121 Z2940 121),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4167,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),Z2009,(R u121 Z3132 121)⟩,⟨(R Z296 u69 69),Z1220,(R u37 Z2281 37),Z3415⟩,⟨Z565,(R u32 Z1511 32),(R u121 Z2516 121),Z3691⟩,⟨Z903,Z1811,(R u56 Z2769 56),Z4001⟩⟩,⟨⟨Z87,(R u21 Z1080 21),(R u57 Z2076 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z400 u80 80),Z1294,(R u112 Z2358 112),Z3491⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z1579 u15 15) u27 27),Z2594,Z3769⟩,⟨Z934,(R u37 Z1875 37),Z2823,Z4027⟩⟩,⟨⟨Z141,(R u21 Z1131 21),Z2152,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z455 u75 75),(R u91 Z1372 91),Z2394,Z3555⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 (R u65 Z1692 65) 101),Z2646,Z3905⟩,⟨Z981,Z1905,(R u57 Z2923 57),Z4088⟩⟩,⟨⟨Z178,Z1180,(R Z2218 u75 75),Z3321⟩,⟨Z495,(R u21 Z1455 21),(R u79 Z2427 79),Z3639⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,(R (R Z2695 u120 120) u124 124),Z3932⟩,⟨Z1023,(R u37 Z1959 37),(R u121 Z2944 121),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4143,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1029,(R u37 Z1971 37),(R u121 Z3039 121)⟩,⟨(R u100 Z183 100),(R u56 (R u32 Z1191 32) 56),(R u112 Z2250 112),Z3327⟩,⟨Z500,(R Z1470 u157 157),(R u112 Z2473 112),Z3647⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,(R u37 (R u21 Z2720 21) 37),Z3939⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1061 85),(R u112 (R u100 Z2042 100) 112),(R u121 Z3150 121)⟩,⟨(R u79 Z335 79),(R u57 Z1245 57),(R u101 Z2311 101),Z3425⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1532 78),Z2557,Z3746⟩,⟨Z921,(R u100 Z1856 100),Z2797,Z4007⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1104 85),(R u121 Z2102 121),(R Z3205 u122 122)⟩,⟨(R Z405 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u112 Z2366 112),Z3500⟩,⟨(R u79 (R u78 Z648 78) 79),(R u91 Z1597 91),(R (R Z2616 u59 59) u179 179),Z3817⟩,⟨(R Z957 u27 27),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2853 u120 120),Z4037⟩⟩,⟨⟨Z153,(R u21 Z1144 21),(R Z2169 u122 122),Z3258⟩,⟨Z473,(R u91 (R Z1391 u75 75) 91),(R u112 Z2411 112),Z3598⟩,⟨(R u79 Z766 79),Z1729,(R u60 (R u56 Z2652 56) 60),Z3912⟩,⟨Z992,(R u37 Z1911 37),(R u57 Z2928 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4149,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u101 Z1986 101),(R u57 Z3106 57)⟩,⟨(R u100 Z187 100),(R u32 Z1196 32),(R u100 Z2258 100),Z3357⟩,⟨(R u78 Z504 78),(R u85 Z1490 85),(R u112 (R Z2484 u80 80) 112),Z3663⟩,⟨Z894,(R u100 Z1797 100),(R u101 (R u85 Z2746 85) 101),Z3984⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1066 85),(R u100 Z2050 100),Z3167⟩,⟨(R Z349 u69 69),(R u121 Z1268 121),Z2335,Z3443⟩,⟨Z607,Z1544,(R (R Z2565 u58 58) u178 178),Z3752⟩,⟨Z925,(R u100 Z1865 100),(R Z2803 u120 120),Z4015⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1108 85),Z2117,(R Z3210 u122 122)⟩,⟨(R u1 Z417 1),Z1328,(R u112 (R u78 Z2370 78) 112),Z3506⟩,⟨(R u78 Z702 78),(R u32 Z1609 32),Z2626,Z3868⟩,⟨Z968,(R u101 Z1892 101),(R u56 Z2860 56),Z4043⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1159 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3262⟩,⟨(R Z480 u14 14),(R u91 Z1423 91),(R u112 (R u79 Z2415 79) 112),Z3610⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u100 Z1749 100),(R u56 Z2660 56),Z3920⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1934 101),(R u121 Z2937 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1044 21),(R u101 Z1997 101),(R u57 Z3118 57)⟩,⟨(R u78 Z288 78),(R u56 Z1201 56),(R u112 (R u100 Z2267 100) 112),Z3378⟩,⟨Z521,(R u32 Z1501 32),Z2488,Z3670⟩,⟨Z899,(R u100 Z1801 100),(R u56 Z2766 56),Z3996⟩⟩,⟨⟨(R u65 Z69 65),Z1076,(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z374 u136 136),(R u121 Z1280 121),(R (R Z2353 u14 14) u48 48),Z3475⟩,⟨(R Z615 u75 75),Z1553,(R Z2591 u122 122),Z3756⟩,⟨Z929,(R u100 Z1869 100),(R u56 Z2813 56),Z4023⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3227⟩,⟨(R u65 Z437 65),(R Z1338 u122 122),(R u78 Z2374 78),Z3522⟩,⟨(R u78 Z714 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2642,Z3899⟩,⟨Z972,(R u101 Z1898 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4049⟩⟩,⟨⟨Z175,(R u85 Z1169 85),Z2198,Z3317⟩,⟨Z489,Z1447,(R u79 Z2421 79),Z3633⟩,⟨(R u32 Z794 32),(R u100 Z1753 100),Z2677,Z3927⟩,⟨Z1017,(R u101 Z1941 101),(R u121 Z2941 121),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1052 21),Z2011,(R u121 Z3137 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1230 u96 96) u120 120),(R u37 Z2284 37),Z3417⟩,⟨Z566,(R u32 Z1513 32),Z2541,Z3694⟩,⟨Z904,Z1817,Z2770,Z4002⟩⟩,⟨⟨Z88,(R u21 Z1081 21),(R u57 Z2080 57),Z3186⟩,⟨(R Z401 u80 80),Z1296,(R u112 (R u78 Z2359 78) 112),Z3493⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u91 (R u79 Z1591 79) 91),Z2606,Z3773⟩,⟨Z936,(R u37 Z1876 37),Z2824,Z4028⟩⟩,⟨⟨Z146,(R u21 Z1133 21),(R Z2164 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z459,(R u91 Z1385 91),Z2399,Z3557⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 (R u65 Z1698 65) 101),Z2647,Z3907⟩,⟨(R u91 Z982 91),(R u37 Z1906 37),(R u57 Z2924 57),Z4090⟩⟩,⟨⟨Z179,Z1182,(R Z2219 u75 75),Z3322⟩,⟨(R u78 Z496 78),(R u21 Z1456 21),(R u79 Z2428 79),Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,Z2700,Z3933⟩,⟨Z1024,(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122),Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
