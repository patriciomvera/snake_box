import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2695513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550545711156) (lf 57349) (lf 57349)) (lf 1433773) (lf 16040714383) (lf 141303419314385)) (node (lf 79174032212100) (lf 16174686381) (lf 9076770979996205891734) (lf 68727664902204)) (node (lf 5838921751) (lf 1548349) (lf 53332622934096) (lf 3227943)) (node (lf 29140078370853) (lf 127008023044231) (lf 1117020816129425576) (lf 10604380176))) (node (node (node (lf 2483101701) (lf 16644595832) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 7583965201) (lf 2056437)) (node (lf 113811198828687) (lf 12550856883) (lf 14967087323) (lf 8188182590)) (node (lf 2147663892) (lf 139100905971885) (lf 1594330349893869602) (lf 3277117)) (node (lf 125905692565637) (lf 1695949) (lf 13429734148748914294828) (lf 12080889908))) (node (node (node (lf 1543577607) (lf 15772450916) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 712787) (lf 16712114405)) (node (lf 936845489248256136) (lf 34638307581975) (lf 12839492374438441861196) (lf 3195139)) (node (lf 981886983952621714) (lf 2105535) (lf 9003074083391570215076) (lf 3260747)) (node (lf 127005338443943) (lf 7315628109) (lf 9298226494919463764140) (lf 12215148598))) (node (node (lf 7305658333200028598407) (lf 62125695688721) (lf 5503483924) (lf 9445854497302812360920)) (node (lf 1220629) (lf 136351657132200) (lf 6376054863) (lf 3277083)) (node (lf 999886538786652302) (lf 6778560517) (lf 8781695141208057757862) (lf 3228003)) (node (lf 26391030841352) (lf 7449747535) (lf 1076488969238724782) (lf 123156577386536)))) (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 7583965263) (lf 8892402629997261095088)) (node (lf 9731940485) (lf 132503030800529) (lf 15034163414) (lf 141304224653533)) (node (lf 100615985488019) (lf 1423205656064114732) (lf 141302345490649) (lf 3195179)) (node (lf 55528894308389) (lf 4765294601) (lf 1958123) (lf 100065222246416))) (node (node (node (lf 4630683653) (lf 126458199326806) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 123709085573265) (lf 2056439)) (node (lf 26940249612297) (lf 33538661834789) (lf 14967070875) (lf 141304224751841)) (node (lf 1269787) (lf 4228341815) (lf 59930162520101) (lf 3244351)) (node (lf 1368103) (lf 1695939) (lf 132507057823949) (lf 15033679968))) (node (node (node (lf 4764917767) (lf 15772467302) (lf 4764917767) (lf 4764917767)) (lf 11879702671) (lf 5839151123) (lf 16443547829)) (node (lf 1812111379) (lf 34088551759894) (lf 139103322218701) (lf 3285391)) (node (lf 103364428988556) (lf 140750240579760) (lf 61029808365607) (lf 3178845)) (node (lf 127005338427527) (lf 15906513101) (lf 62129856897071) (lf 15033720928))) (node (node (lf 2751537159) (lf 62125695639569) (lf 51682885648454) (lf 8389615675)) (node (lf 3556941829) (lf 8254890043) (lf 123710025162959) (lf 3211553)) (node (lf 8191210140077751713934) (lf 1630279) (lf 132506789404901) (lf 3195245)) (node (lf 128104984289447) (lf 7449862223) (lf 62129856716849) (lf 131952670539816)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 62127843434513) (lf 1007715)) (node (lf 13758734477) (lf 3959857203) (lf 6376104027) (lf 9445872513899808129212)) (node (lf 118208171532423) (lf 139100906021045) (lf 9445746397716005191888) (lf 3326251)) (node (lf 88253503491431971867082756) (lf 43985163288584) (lf 68727060930661) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 138552827412566) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 132505178579089) (lf 2056419)) (node (lf 2951695233922430500872) (lf 29140413874196) (lf 1810525) (lf 17249050849)) (node (lf 10671579283) (lf 12819325087) (lf 59380406698020) (lf 3162439)) (node (lf 56628540153895) (lf 1925339) (lf 132507057627309) (lf 16107421808))) (node (node (node (lf 11208302727) (lf 16108052592) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 14698569875) (lf 16577781975)) (node (lf 3025491222364862709779) (lf 1499317) (lf 1135030266232520908) (lf 3178765)) (node (lf 120958896734348) (lf 1859779) (lf 60480052543526) (lf 3342685)) (node (lf 8486322024707295297670) (lf 13758931085) (lf 7449927727) (lf 1925283))) (node (node (lf 73733) (lf 11879702697) (lf 119311441748167) (lf 16980598971)) (node (lf 12147925139) (lf 3959840795) (lf 122609976598687) (lf 3326241)) (node (lf 319523) (lf 5839052807) (lf 132506789404841) (lf 3211631)) (node (lf 128104447385737) (lf 14966989007) (lf 62129789599792) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 15302418532) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 62128917192781) (lf 811059)) (node (lf 96217938927759) (lf 92484965266054652776169490) (lf 6376087635) (lf 8255299647)) (node (lf 2214780949) (lf 1548461) (lf 1153045214564909264) (lf 3326257)) (node (lf 125906229469349) (lf 647245) (lf 68727060930605) (lf 136349106503696))) (node (node (node (lf 11074183301) (lf 131956428636256) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 1080978823360118928) (lf 1859763)) (node (lf 792713258540826760) (lf 9002857884217955877012) (lf 6510321741) (lf 17248952545)) (node (lf 14698111123) (lf 105015911309471) (lf 9003074085041039229124) (lf 3342663)) (node (lf 56628540137479) (lf 6241787981) (lf 139104127393965) (lf 11275624488))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715618958) (lf 5570600981) (lf 16712130793)) (node (lf 10403111059) (lf 2039991) (lf 53332690001999) (lf 3227927)) (node (lf 105014032031887) (lf 827461) (lf 127008828350631) (lf 3293535)) (node (lf 26940786663433) (lf 8707854109071898083468) (lf 132507192058031) (lf 98967321215016))) (node (node (lf 2751602697) (lf 132503030849681) (lf 118211661586583) (lf 68727732019293)) (node (lf 3691175955) (lf 12819325107) (lf 53332690051153) (lf 3309861)) (node (lf 1368227) (lf 12027736550504854511622) (lf 136904835899561) (lf 3342703)) (node (lf 483373) (lf 16040714439) (lf 132507192107185) (lf 126455917625396))))) (node (node (node (node (node (lf 155653) (lf 13087719478) (lf 155653) (lf 155653)) (lf 1417379) (lf 8781650092566125265038) (lf 132506789224625)) (node (lf 92368171745412) (lf 132503030833297) (lf 9076798002144061472918) (lf 68727664771132)) (node (lf 47832446984211) (lf 68723570860085) (lf 53332622934048) (lf 3309863)) (node (lf 24741763391493) (lf 963883583311200390) (lf 1117024664621465768) (lf 10939924496))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 62128917192721) (lf 2007267)) (node (lf 927837190414786694) (lf 12550824083) (lf 14832853203) (lf 8188051518)) (node (lf 1476558856) (lf 16980091061) (lf 15504023779) (lf 3309885)) (node (lf 125906229436549) (lf 1679555) (lf 13429788193594314162220) (lf 12215107638))) (node (node (node (lf 2617319431) (lf 131956697071716) (lf 2617319431) (lf 2617319431)) (lf 4058562945784431820814) (lf 745555) (lf 16712114357)) (node (lf 936845489248239752) (lf 34088551858214) (lf 139103322218715) (lf 3227907)) (node (lf 10403094669) (lf 1548465) (lf 9003074085041038983332) (lf 3293515)) (node (lf 127005875314855) (lf 6241755149) (lf 1957999) (lf 1597603))) (node (node (lf 1122313) (lf 26941055115281) (lf 6174572564) (lf 2056315)) (node (lf 3556941843) (lf 1531963) (lf 12913153249393756520526) (lf 3293467)) (node (lf 999903581552459926) (lf 125907840311429) (lf 9076843046387410583718) (lf 3309923)) (node (lf 26391030824968) (lf 6375989319) (lf 1974385) (lf 125355600674856)))) (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 5436465169) (lf 9445818464107209818288)) (node (lf 11611021453) (lf 16174686353) (lf 16644776150) (lf 9445872513900345131228)) (node (lf 118208171532435) (lf 1423205656064065580) (lf 123709890961617) (lf 3244331)) (node (lf 55528088969221) (lf 5436399625) (lf 1925347) (lf 13087408144))) (node (node (node (lf 4630814725) (lf 15772336214) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 132505178595473) (lf 2023651)) (node (lf 44532435656713) (lf 33538661720085) (lf 14698569883) (lf 17249050873)) (node (lf 155035032051730) (lf 4228309039) (lf 55531981545509) (lf 3309887)) (node (lf 30239724216359) (lf 1794255) (lf 132507057823917) (lf 15302115428))) (node (node (node (lf 4765048839) (lf 131956831289446) (lf 4765048839) (lf 4765048839)) (lf 16040468655) (lf 6107586579) (lf 16712130791)) (node (lf 5570207763) (lf 12282388647) (lf 15101305037) (lf 3293443)) (node (lf 120956615032972) (lf 1614019) (lf 56631493189671) (lf 3244381)) (node (lf 127005875298439) (lf 14027432077) (lf 7584211023) (lf 15301640227))) (node (node (lf 73735) (lf 11215841098488869093392) (lf 51682885648406) (lf 1007707)) (node (lf 172037) (lf 4228341811) (lf 123710025162911) (lf 3244321)) (node (lf 6509830161) (lf 5839118407) (lf 136904835916005) (lf 3244397)) (node (lf 11342766217) (lf 7449731087) (lf 62129722499121) (lf 136350717116456)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 6510223437) (lf 1007699)) (node (lf 918828891648401540) (lf 3557187603) (lf 6241869907) (lf 9335178535360133824700)) (node (lf 118209782210711) (lf 16980091067) (lf 1013431976714764496) (lf 3178801)) (node (lf 88255274378863047984037892) (lf 4698177544) (lf 62129722662989) (lf 126453501706256))) (node (node (node (lf 10000375941) (lf 125359358771296) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 132506252353681) (lf 2056403)) (node (lf 2951695242168969035784) (lf 32988905898004) (lf 6510321755) (lf 141303956250849)) (node (lf 12550660251) (lf 12819292335) (lf 55531914428452) (lf 3211591)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 139104127590605) (lf 16644292728))) (node (node (node (lf 13355786375) (lf 16644923512) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 981902380672499858) (lf 16577781943)) (node (lf 10134659219) (lf 12282405033) (lf 1826911) (lf 3211535)) (node (lf 87421577519247) (lf 1613893) (lf 56631426072614) (lf 3211615)) (node (lf 1384489) (lf 15906611405) (lf 7449731119) (lf 16107462768))) (node (node (lf 2751537157) (lf 97318524493969) (lf 119311441748119) (lf 16846119099)) (node (lf 12147925125) (lf 4501284810151336230938) (lf 1008928926708973774) (lf 3178789)) (node (lf 417827) (lf 6912794631) (lf 136904835915945) (lf 3244399)) (node (lf 15637749897) (lf 16040730831) (lf 62129655382064) (lf 117659824472116)))) (node (node (node (node (lf 873787397950718084) (lf 15436636262) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 53331750395921) (lf 679987)) (node (lf 113810124972175) (lf 12282405043) (lf 8255168603) (lf 8255168575)) (node (lf 1543675913) (lf 16980091053) (lf 1153045214430691536) (lf 3309875)) (node (lf 125905424130181) (lf 745549) (lf 68726792429645) (lf 138548129792016))) (node (node (node (lf 13221666949) (lf 136354475212896) (lf 13221666949) (lf 13221666949)) (lf 3154436111) (lf 1080987069898670224) (lf 1728691)) (node (lf 936828446616682632) (lf 1499191) (lf 8389402717) (lf 1157563659344281824)) (node (lf 14698373275) (lf 105015642808479) (lf 9003074085041039229092) (lf 3162443)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 9298240007368016167084) (lf 12080021539))) (node (node (node (lf 11208417415) (lf 138555109113976) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 6241689621) (lf 17249018101)) (node (lf 12013756563) (lf 1482921) (lf 6510338135) (lf 3277079)) (node (lf 122606218076303) (lf 565253) (lf 131407143297191) (lf 3318163)) (node (lf 26940786647049) (lf 1695823) (lf 132507191861423) (lf 100066832859176))) (node (node (lf 335881) (lf 11879686313) (lf 9076798002144061571270) (lf 68727731888189)) (node (lf 5838659603) (lf 12550824091) (lf 53332690051105) (lf 3326245)) (node (lf 1466531) (lf 127008023109831) (lf 136905372803241) (lf 3252619)) (node (lf 385059) (lf 13893165199) (lf 132507191877809) (lf 15772057652))))) (node (node (node (node (node (lf 155655) (lf 117659958689846) (lf 155655) (lf 155655)) (lf 1532077) (lf 1712209) (lf 9445818464107210014928)) (node (lf 1155085) (lf 11879653521) (lf 9076798001593970114710) (lf 68726725247036)) (node (lf 47832446984199) (lf 68723570810925) (lf 53332622835744) (lf 3326247)) (node (lf 55528357437477) (lf 1035941177349128326) (lf 1117024664621449384) (lf 92368640737296))) (node (node (node (lf 2483134469) (lf 123159664394326) (lf 2483134469) (lf 2483134469)) (lf 12684992677) (lf 101553901350691461298487312) (lf 2007251)) (node (lf 927837191354310790) (lf 6863008549520194945170) (lf 14832853147) (lf 7382745150)) (node (lf 2147663880) (lf 16980091053) (lf 1876069) (lf 3326269)) (node (lf 6641602578041397330052) (lf 1794253) (lf 13429788191944442740780) (lf 1597598))) (node (node (node (lf 4764803079) (lf 136354743648356) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 679955) (lf 16980549861)) (node (lf 1204243) (lf 34088551858198) (lf 15101305051) (lf 3252619)) (node (lf 14832328845) (lf 2105533) (lf 1892455) (lf 3342667)) (node (lf 127004935774343) (lf 14027432133) (lf 7584211047) (lf 14362001443))) (node (node (lf 1140924423) (lf 62125695672361) (lf 1761367) (lf 1024123)) (node (lf 172051) (lf 4228358203) (lf 123710025195735) (lf 3326235)) (node (lf 999903581552459918) (lf 112163408068740) (lf 9076870068535266164902) (lf 3342691)) (node (lf 11342766245) (lf 7449731143) (lf 62129856946257) (lf 126455112319016)))) (node (node (node (node (lf 1335429) (lf 15772074038) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 62128917192783) (lf 9445818464106941382832)) (node (lf 13758505101) (lf 1466419) (lf 16644833497) (lf 9445872513900345131196)) (node (lf 118209782145171) (lf 12685107381) (lf 141302345474257) (lf 3260715)) (node (lf 55528894341157) (lf 5436383241) (lf 2056427) (lf 117657408552976))) (node (node (node (lf 10000343173) (lf 131955757547606) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 132506252353741) (lf 2023635)) (node (lf 44533509529617) (lf 32988906012708) (lf 16846119067) (lf 141304224686305)) (node (lf 155037179535378) (lf 1432179320012849198) (lf 59930162274341) (lf 3326271)) (node (lf 56628003282983) (lf 1925327) (lf 139104396091597) (lf 15436333158))) (node (node (node (lf 9597689991) (lf 136354877866086) (lf 9597689991) (lf 9597689991)) (lf 12819226791) (lf 14698602707) (lf 16712130775)) (node (lf 3422740499) (lf 12819292327) (lf 16980386013) (lf 3326211)) (node (lf 120958896783508) (lf 1630403) (lf 61029808136231) (lf 3277149)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 7584210991) (lf 15302156388))) (node (node (lf 2751537159) (lf 11216124826914795126824) (lf 47834259308566) (lf 1007675)) (node (lf 434197) (lf 4228341787) (lf 123710025097375) (lf 3277089)) (node (lf 158336117121040) (lf 6912860231) (lf 128108608659625) (lf 3309933)) (node (lf 15637749927) (lf 4058707078566841466894) (lf 62129789829200) (lf 138549740404776)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 7583965261) (lf 1007667)) (node (lf 1216014783430647814) (lf 3959873587) (lf 8255152219) (lf 9445872510601273245884)) (node (lf 819742003734659206) (lf 1548469) (lf 1153045214564942040) (lf 3211569)) (node (lf 88255274414894044026257412) (lf 5369282568) (lf 62129722662957) (lf 15771762704))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 1080987069898670284) (lf 2056371)) (node (lf 97316511015053) (lf 12685058213) (lf 68725987057755) (lf 17249018097)) (node (lf 14698143899) (lf 12819292319) (lf 59380406452260) (lf 3227975)) (node (lf 30239724199943) (lf 1679437) (lf 139104127590573) (lf 16912728188))) (node (node (node (lf 10134610055) (lf 16913358972) (lf 10134610055) (lf 10134610055)) (lf 16040583343) (lf 6241804357) (lf 16577650871)) (node (lf 10403094675) (lf 16711606453) (lf 53332690034775) (lf 3260687)) (node (lf 105014032031895) (lf 630853) (lf 60480052314150) (lf 3244383)) (node (lf 26940786663461) (lf 14832738445) (lf 13503521126143398363182) (lf 16644333688))) (node (node (lf 2751602697) (lf 11879702673) (lf 122610110881991) (lf 1135045110511911098)) (node (lf 98966046916740) (lf 12819341499) (lf 1008928926708908190) (lf 3195173)) (node (lf 811043) (lf 56630687948871) (lf 136905372803301) (lf 3285391)) (node (lf 8560081976655523119240) (lf 14027448463) (lf 141303419363565) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 1925315) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 7584096337) (lf 67076786634802)) (node (lf 96217938911367) (lf 12550840499) (lf 6376087579) (lf 7449862207)) (node (lf 2214780937) (lf 2072765) (lf 1859683) (lf 3178813)) (node (lf 99517413499013) (lf 745551) (lf 68726792429613) (lf 1335454))) (node (node (node (lf 13221798021) (lf 138553498501216) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 1080987069898653840) (lf 9224480056518695862450)) (node (lf 7674638247921714299016) (lf 34638307680295) (lf 68725987057741) (lf 3162371)) (node (lf 120407194820755) (lf 1564861) (lf 8707908163813707907236) (lf 3195211)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 8855504637150434525356) (lf 12080930868))) (node (node (lf 13355901063) (lf 26941189333009) (lf 6174687300) (lf 17249018089)) (node (lf 14161240211) (lf 2039989) (lf 6510338127) (lf 3195163)) (node (lf 105014031999119) (lf 6778560517) (lf 9076870068535266394310) (lf 3342687)) (node (lf 26391030841380) (lf 5436465223) (lf 131407143362735) (lf 13087604776))) (node (node (lf 92918464454791) (lf 97318390276241) (lf 8191327264458147414166) (lf 68726792364093)) (node (lf 3691175943) (lf 16845856923) (lf 53332689952801) (lf 3162407)) (node (lf 1859747) (lf 118211393151111) (lf 1117024664621465828) (lf 3187075)) (node (lf 483375) (lf 16040845519) (lf 132507057856721) (lf 131953475846196))))) (node (node (node (node (node (lf 1161947396767268868) (lf 123157516910646) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1925293) (lf 6510223439) (lf 9445818464107210014896)) (node (lf 1207006484530044932) (lf 16174686377) (lf 136904298930391) (lf 139105067180253)) (node (lf 10256777044238822162438) (lf 1423171021246464044) (lf 53332488618016) (lf 3162411)) (node (lf 29139809902597) (lf 5436399685) (lf 1941739) (lf 98965710602256))) (node (node (node (lf 2483200005) (lf 125358687682646) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 132506252353743) (lf 2007219)) (node (lf 1187857) (lf 1482805) (lf 14967070931) (lf 141304224751857)) (node (lf 2147647496) (lf 1564735) (lf 59930162520133) (lf 3211583)) (node (lf 8412490009117514285188) (lf 1925325) (lf 139104396091621) (lf 14362591318))) (node (node (node (lf 2617434119) (lf 138553766936676) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 6107619411) (lf 16980549813)) (node (lf 1543675923) (lf 30239925518358) (lf 16980353243) (lf 3260675)) (node (lf 14832607381) (lf 2105521) (lf 61029808365639) (lf 3178833)) (node (lf 127005875364007) (lf 14832771277) (lf 62129856897103) (lf 14362632278))) (node (node (lf 1140924423) (lf 62125695672337) (lf 52232641372183) (lf 8389615707)) (node (lf 3556941843) (lf 4094124083) (lf 123710025195679) (lf 3178785)) (node (lf 999903581552427150) (lf 125357547602052) (lf 9076870067985174806694) (lf 3178861)) (node (lf 11879653543) (lf 5302181903) (lf 62129856946225) (lf 15771959336)))) (node (node (node (node (lf 1597573) (lf 131953610063926) (lf 1597573) (lf 1597573)) (lf 1053944579064430754) (lf 53331750412305) (lf 9445818463007429755056)) (node (lf 13758472325) (lf 3691421747) (lf 1794139) (lf 9445872513900345000124)) (node (lf 100615985488007) (lf 1548475) (lf 141302345441489) (lf 3309867)) (node (lf 55528894275589) (lf 5369282628) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 136353804124246) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 123709085556881) (lf 2023603)) (node (lf 2951623176328392572936) (lf 32988906012692) (lf 9224371956933029675162) (lf 17249050865)) (node (lf 155037179789339) (lf 12819325111) (lf 59380406698052) (lf 3350935)) (node (lf 30239321546759) (lf 1794243) (lf 139104396091565) (lf 1925278))) (node (node (node (lf 10134560903) (lf 138553901154406) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 14430134419) (lf 16712130743)) (node (lf 5570224147) (lf 9076653868811560468630) (lf 16980353229) (lf 3350935)) (node (lf 120958896783500) (lf 1728707) (lf 60480052543558) (lf 3293533)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 7449927759) (lf 15436374118))) (node (node (lf 2751537157) (lf 11216124826914795126800) (lf 51682885550102) (lf 16980599003)) (node (lf 3556941829) (lf 8254906427) (lf 122610245099679) (lf 3293473)) (node (lf 303139) (lf 6912925767) (lf 136905372803303) (lf 3342701)) (node (lf 11342749833) (lf 14027448519) (lf 62129789829168) (lf 100067638165556)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 5436448785) (lf 811091)) (node (lf 87420906365063) (lf 3691405331) (lf 6241869851) (lf 8255299679)) (node (lf 963870385950048390) (lf 16980091061) (lf 1153045214564942032) (lf 3260721)) (node (lf 125905692598437) (lf 5369266184) (lf 68727060930637) (lf 131951059927056))) (node (node (node (lf 13221601413) (lf 15772418144) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 1008921229322190992) (lf 1859795)) (node (lf 114910844559503) (lf 12148056213) (lf 8389369947) (lf 17249018081)) (node (lf 12550627475) (lf 12819226783) (lf 130307766132901) (lf 3293511)) (node (lf 56628540203047) (lf 5436448837) (lf 130307497500845) (lf 11274616867))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 6241804309) (lf 2039929)) (node (lf 12013707411) (lf 1499305) (lf 6510338139) (lf 3162391)) (node (lf 122606218076311) (lf 6778626117) (lf 128108608413863) (lf 3277151)) (node (lf 22542605918217) (lf 15906480269) (lf 132507192058063) (lf 16912769148))) (node (node (lf 139273) (lf 16174686383) (lf 119311441649815) (lf 2072701)) (node (lf 1237015) (lf 12685107379) (lf 1843297) (lf 3227941)) (node (lf 1351843) (lf 56630687883271) (lf 132506789388457) (lf 3309935)) (node (lf 385069) (lf 14966972615) (lf 132507192107217) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 16107724912) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 6510223377) (lf 2023669)) (node (lf 113810124955783) (lf 12148170899) (lf 4501428942933745877018) (lf 8188182622)) (node (lf 2214764553) (lf 12685058221) (lf 6913040483) (lf 3244349)) (node (lf 125906229502117) (lf 181425459019852) (lf 13429788193594314358860) (lf 11275583528))) (node (node (node (lf 1105927) (lf 126459138850916) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 1728595) (lf 16980582645)) (node (lf 936845489248256140) (lf 30239992635415) (lf 8389369933) (lf 3187075)) (node (lf 120409073901723) (lf 1564849) (lf 9003056068993060733092) (lf 3244363)) (node (lf 88859811120685952352403462) (lf 7315497029) (lf 9298240007368015970476) (lf 12214255651))) (node (node (lf 13356032135) (lf 62125695688745) (lf 6174687252) (lf 16712016089)) (node (lf 7748434236364146507923) (lf 2039977) (lf 6376087639) (lf 3244315)) (node (lf 855771350710796430) (lf 6778626117) (lf 9076870068535266394278) (lf 3195235)) (node (lf 22542538801160) (lf 6376005711) (lf 1080995317913600174) (lf 117659019165736))) (node (node (lf 92918464454789) (lf 11879686289) (lf 9076798002144061571222) (lf 68727664902236)) (node (lf 5838659591) (lf 9224227824150620029082) (lf 53332555735073) (lf 3211559)) (node (lf 1351717) (lf 127007486173319) (lf 1080992019110461608) (lf 3219847)) (node (lf 1342104577880981538) (lf 14966972559) (lf 132507057660081) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8a42ec36f08d1 0x1104235485f8cca 0x894113814890c3 0x19fc309845c90c7) (w 0x16441ac853490cb 0x21a630986a290cf 0x1a4634a86210d21 0xa3c34ac0ed055d)) (q (w 0x21b61b7846e90d7 0x150a437c0ed0241 0xb0a29ec53d0c46 0x64c0ff832b0356) (w 0x1afc36286f30e16 0x150e00386bd0d86 0x157a438c2570145 0x1a82439c62f0c72))) (q (q (w 0x185416248758b8a 0x13b427383b290ef 0x21ee30d846a90f3 0x117a43ec28f0589) (w 0x3c40a4487f8882 0x18b424148818262 0x169c3fb447d88fa 0x20f2241c7fd1002)) (q (w 0x1a2a441c6ab0d6e 0xcdc10748858c52 0x147c2a748878662 0x222e3bf873c9113) (w 0x14e2446c6170a65 0x199434f488f8b4e 0x224e309869e9123 0x1994350489588d2)))) (q (q (q (w 0x1b2636486d4912f 0x83a36ac77f0db9 0xa3c158427b84f6 0x2266010801f0dbb) (w 0x8fe11f823b0585 0x226e258858f0d25 0x190e321863f1001 0x17c244ec5a70d21)) (q (w 0x1d6c3a1489f8b8a 0x22860ff839f0e1e 0xf9e1f383eb1129 0x191c1f5c3170d1d) (w 0x12c4180868e912b 0x7fc36787109147 0x229631284808e23 0x83a453c6190a65))) (q (q (w 0x1dec36c48a98ce2 0x22ae2e286a48db3 0x20863ea88210035 0x133c456c5ad0d21) (w 0x22c631d8480915f 0x1a8a459c58f0d21 0x185435148b58cd6 0x22e633784ae916f)) (q (w 0x118245dc4eb0f3d 0x1c3c0ff48bd8c36 0x22fe26688948e1f 0x12ba460c6270d15) (w 0x6a09cc4510272 0xa92228c79d0f4a 0xb7c16e81cd0416 0x199434047a582f2))))) (q (q (q (q (w 0xfdc25484f29187 0x18f2254c16702be 0x136c23444f38ce6 0x231e30d82ae918b) (w 0x23261cf888b0ee1 0xd4c1c748cb8baa 0x233e3bd86c2919b 0x16fa468c0070e16)) (q (w 0x234e29c853f0452 0xc861888321041d 0xe7c00388cf0e7d 0x235601581de919f) (w 0x14c246bc28f0559 0xd6422e48d98c22 0xda422088c491b7 0x4d426384ae91bb))) (q (q (w 0x23862d9853a91bf 0xb0a471c6190585 0xc9410748e5851e 0x62429943138626) (w 0x1b3636786cc91cf 0x1174367c6170a5d 0x19cc150863c91d3 0x12b433a48eb889a)) (q (w 0x36423c87a50c7a 0x11e602f816502ce 0x4aa3d2c0d9022d 0x219a476c45f0192) (w 0x199433f48678312 0x23c620e850091df 0x18f2479c61708c1 0x122433048f58cde)))) (q (q (q (w 0x23e60c4853491ef 0xd2247dc61b08b9 0x164440748fd8602 0x110423448ff9012) (w 0x240e20e85069203 0x79e12281e70399 0xe52482c2df0399 0x242603d8907883a)) (q (w 0x11ba485c07b0729 0x1a02486c4db0202 0x10742f9490f8b32 0x244e21185049223) (w 0x19fa48ac35908c5 0x246629d89178b1e 0x245248dc9151011 0x1b0c003491d81da))) (q (q (w 0x190448c46c38d8a 0x247e32085388d8b 0x5fc0c486c5104d 0xac430d845e9243) (w 0x24960d481de9247 0x249e12682450691 0x1a0c18082d9039a 0xb7c25d805f02f2)) (q (w 0xf242e049298cca 0xe4a2e0c6070c1a 0xb743ec492b86b2 0x24be03d8392925b) (w 0x492498c13302c5 0x3dc164493380ea 0x13ce22684f2926b 0x1de249bc3590fed)))))) (q (q (q (q (q (w 0x163c30449398e22 0x24f61ac88089277 0x83a49fc3bf0cfd 0x1ad43fe49418382) (w 0x1a824a1c7f70b22 0x4cc0a74945864e 0x252607686dc928f 0x19fa468c8d103fd)) (q (w 0x118a4a5c4bb1286 0x19944a580ed0976 0x1f8a4a5c92906b2 0x1ad416f88431212) (w 0x252e49483691296 0x247c46983d302a1 0x69401e8039006a 0xb640e68201041a))) (q (q (w 0x196c33b81790d6a 0x1a0c362830103ca 0x155c02f894b0cca 0x196e25d89290ab2) (w 0x7fa362c0ed1245 0x184c33f470b8e16 0x1844297492988be 0x1cfe39f839e9297)) (q (w 0x196a4a6c30d041d 0xc7c4a6465b85ba 0x253e3098682929b 0xd641c7495188ba) (w 0x255631a82b892a7 0x3b41584957912a 0x36e06d82a492b3 0x2e24adc08b045d)))) (q (q (q (w 0xa3415c495d82b6 0x1ec03b878492bf 0x258e18e892692c3 0x5e435582d9039a) (w 0x14ea4b2c2df00be 0x12e422e49678b6a 0x1afc35e800692d3 0x1afe03d81de8d7b)) (q (w 0x1ec32180ed024d 0x1704100890492d7 0x5e40b5879b0516 0x1fb2482c6b510aa) (w 0x24144b5896d85be 0x11e43da49058c82 0x734105824f049a 0x2414330847505be))) (q (q (w 0x17c0bc864b05b2 0x21542ac855b0aae 0x1fb223cc8590d6a 0x11e41b482df1212) (w 0x49a23cc65b12ca 0xb64409465b80f6 0x2596080846c920b 0x11041b482d91026)) (q (w 0x21fa4b5c4791062 0x25c625d896f81da 0x25ce0b7817312b1 0x19943ef89210d89) (w 0x12ec2ac855705be 0x1fca2acc47911ba 0x25ac46e855905ba 0x3f4092455988f2))))) (q (q (q (q (w 0x2486393832c91bb 0x25ae1cf873d0efe 0xeca4bac6ab0ab1 0xa8417f4977826a) (w 0x79e0bc81e692f3 0x23da4bdc2d91009 0x11e42ac863f12ea 0x11e62ab84f70c96)) (q (w 0xb1a1c1c34d0705 0x6240ef4559851e 0x25f60b3879e92eb 0x19fa4bfc07b0249) (w 0x3a409349818b22 0x261635a880e9307 0x1a0a4c3c08b017d 0x2fa4c4c2af0c2a))) (q (q (w 0x1ec4ba498b8506 0x263e26d87de931b 0x1e960b287a502cd 0x2e4060808d0869) (w 0x264e09a814c9323 0xe524cac0f7058d 0xbec31e499780c6 0xc1434042fd85fa)) (q (w 0x222c3a949998b32 0x93c051488b873e 0xc3c18c820e9337 0x58c1fd8976933b) (w 0x21e61a6887902ce 0x14fc4bbc3cf0a75 0xac430c8530933f 0x18341e486069343)))) (q (q (q (w 0x269603d81e09347 0x153a4d3c37b0911 0xe524d4c46d0c2e 0x171434f49ab8842) (w 0x15ac2918562935b 0x139423d49af8c96 0x113c24049b1889a 0x19fa086c655021a)) (q (w 0x26d629789b38c22 0x26de18b88551299 0x177a4dcc3530a81 0x174445049bb87f2) (w 0x185c2a949bd8b9e 0x2706291855e937f 0x153a4e1c5c50bdd 0xe1c22e49c58c22))) (q (q (w 0x27262758518938f 0x272e21384e90a31 0x14524e6c4cb0a35 0x1a024e7c4e5098a) (w 0xda42b349d18b22 0x27562c8853493a7 0x1e44ebc421072d 0x276e332868293b3)) (q (w 0xbfa4eec4cd0d1d 0x170c2ae49df8266 0x278e2d3868c93c3 0x22424f2c6b1117d) (w 0x159c2c149e78b8a 0x27ae018853e93d3 0x159a4f6c353072d 0xf2428d49ef8ca2))))))) (q (q (q (q (q (q (w 0x1b36366800693e3 0x148c2b486510ac5 0x27d6111854093e7 0x59a4fbc079072d) (w 0x108444f49f98132 0x27f628f855093f7 0x5424ffc24f02cd 0x147c2a94a01806a)) (q (w 0x163c33186929407 0x281e04d8402940b 0x14602880570171 0x282642182690f21) (w 0x1502505c5230ab9 0x283e3458a0d8c62 0x69a508c359108d 0x21c2509c035044e))) (q (q (w 0x15c4cd48718802 0x284e0bb8a129337 0x19d2152c17b0549 0x16242f046758b1a) (w 0xe161a683848bc3 0xd92229c34f08a5 0xd2c1b343658696 0x7360bc81cc86cf)) (q (w 0x73a0e8c17903a1 0x16242ef41cf82f2 0x16f62c385bc8bbf 0x16ea2dfc5870b7d) (w 0x5dc0d345bb8b0e 0x6960bb81a4834f 0x26ea06dc2fb01b5 0x5c40dd42fb8b12)))) (q (q (q (w 0x6fe0b881be8377 0xa620dec1710379 0x5bc0c8429982e6 0x64e0b781928323) (w 0x23820cac16f0329 0x19144b348e18c8a 0x26ee3228a0e92cf 0x150a1f3c4e107cd)) (q (w 0x1b2c003454382de 0x1b0636080068d97 0x7fa003c6c7000d 0x1c240ff46c78e0e) (w 0x7fe38681fe8e0f 0xe7a14cc71b0531 0x1cf41cf47098e76 0x1c6e3a0839e8e1b))) (q (q (w 0xe7a39dc743073d 0x1d84290439f8e8a 0x1d063b285208e7b 0x14823a1c75f0a41) (w 0x1df436b45218ec6 0x1bf63be86fc8daf 0x1b1a398c77d0e61 0x1df438446c78efa)) (q (w 0x1bd63bf86f48e13 0x1b023a2c77f0ed1 0x1dfc38346c18efe 0x1c363bf870c8e0f) (w 0x1bda3a1c77f0e85 0x1dec38046f78ef6 0x1cd63bd87348e03 0x1c5a39ec77b0e79))))) (q (q (q (q (w 0x1dd400347178eea 0x7fe3ba81fe800f 0x1b8a38dc7750e35 0x1d6c37746e38eb6) (w 0x1cde3ad87368ddf 0x1d623a7c75b0e9d 0x1d6c36547598eb6 0x1cee3ad873a8d97)) (q (w 0x1bea396c72f0e59 0x1cbc37246fb8e5e 0x1c1639787048dcb 0x1bc2392c72f0e49) (w 0x1cbc38c46f18e5e 0x1cbe40e801a8e33 0x6a1d4c3a90035 0xd2c00d434f869e))) (q (q (w 0xd361a6801a8697 0x6a1a8c3510035 0xebc00d43a38746 0x1d6e3ee801a875f) (w 0x6a3afc8190035 0x207c00d47619046 0x1d9640a801a8ec7 0x6a3b4c8030035)) (q (w 0x205c00d47759036 0x1df63f8801a8ef7 0xeca00dc78b0035 0x1f0c1d940198032) (w 0x3e00783b28eff 0x1dfa00ac0150765 0x1f4439743b38fa2 0x36e0bd80da8e5f)))) (q (q (q (w 0x1d021a8c17d06a1 0x5d4290474182ea 0x1d0e0ba87428a43 0x1d6a39ec1750e79) (w 0x1f343af475b8f72 0x1d863eb87608ebf 0x1d923b1c7d30ec5 0x1f043b447658f8e)) (q (w 0x1dd63e787748ed3 0x1df23bdc7c90ef5 0x1e0c00d477d8f7a 0x1dfe0c489a08037) (w 0x1a143c1c58f0a81 0x62445382ac8f17 0xa4c14888d08f87 0xacc15781870fa3))) (q (q (w 0x5400c88208fbb 0x158a3f8c853001e 0x20560e188038ca6 0x205e2d4842d0c09) (w 0x20662de822b0d1d 0x228240dc28f055d 0x14c42998217077e 0x11241b886c2903b)) (q (w 0x1fe240fc46b08de 0x1a2a411c7fd0b8a 0x10842f948199032 0x283e0e1855e9343) (w 0x9a450ac07503c5 0x28662e186a0942f 0x286e31886630ace 0x54250ec28d0589)))))) (q (q (q (q (q (w 0x26cc2984a1f9426 0x111422188ce9367 0x288e20e83969443 0x289e5088a2580f6) (w 0x22a245ec8bd055d 0x22a6348868f0446 0x28a60d681b311a1 0x28ae13f8275041d)) (q (w 0x284c0f180630185 0x1b0a516c1d302fe 0x6c42a84a2f81f2 0x1c3a518c51f0b8a) (w 0xb0419481dd030a 0x135c45a4a338656 0x103420c839e916b 0x13742c9839e946b))) (q (q (w 0x22d451a85050be6 0x3e436686cb1466 0x49c090806f00d2 0x28de335849e9467) (w 0x28e627f84fd146a 0x17c429486990c39 0x3240658a390be6 0xca4388870f0d96)) (q (w 0x6ac15c828d058a 0x5fc0c2818b035e 0x47c08c81e303c2 0xb0409140c981c2) (w 0xa5c06840cb83c2 0xe7c3658493092e 0x1bc034811d0a02 0x32c34e87110e1e)))) (q (q (q (w 0x19ac34f44978652 0x13f42f48a351473 0x16f431a86929477 0x284c045808d0572) (w 0x17b251ec64702a2 0x1a7439d8a3f8b26 0x28ec28084dd09ae 0x28ee19487110e1e)) (q (w 0x75435184dd1039 0xb2430a8619052a 0x12c451d88b5058a 0x74c0708119147a) (w 0x2076132825f0bc6 0x1a92520c6330901 0xb22521c4fd0bd2 0x28e2522c12303b2))) (q (q (w 0x28e62f48a3509ae 0x17ca523c1b113f9 0x277a44dc5071136 0x292e3388a49853a) (w 0x782526c3491456 0x233a527c1250582 0x198c3474a5181f2 0x294e28086a30962)) (q (w 0x141252ac29511a1 0x117a52bc5f10d3a 0x103420c8a599442 0x172c24b4a5b89fe) (w 0x17cc2f885950b26 0x32c037806914b6 0x127a064c32b0192 0x110c335849791da))))) (q (q (q (q (w 0x7fc38886e1146a 0x1a408f8a5a91db 0x148430e4a5b80de 0x2884365869914bb) (w 0x6bc15e80e50bde 0x32c013821b0362 0x23b452d81e303c2 0x13fc27e840d0832)) (q (w 0x18252dc3290656 0x4441c0820f0392 0x1d7c1088063012e 0x3cc07887110196) (w 0x28f41cf867101c2 0x12c425c84b30d26 0x172c34e883f0a02 0x17cc2f8858f0b8a))) (q (q (w 0x21043d5879114b6 0x178c0e980c90f9a 0xca4195816b0c8e 0x5c40b781dc94bf) (w 0x234252fca5f14c3 0x6140c581af01ca 0x32e0f181e10196 0x19bc277844d11bd)) (q (w 0x113c08580de91a3 0x37e0788131053e 0x57c2b3814300a1 0x1da404b81110702) (w 0x1a4c51e863101e6 0x202c28086510962 0x163c2e185c50d3a 0x37c20e85f30be2)))) (q (q (q (w 0xd1c52f87890f46 0x191c2f181d305a2 0x1e620a1c16b064e 0x214e3ea88531456) (w 0x1e2440687c11455 0x12cc26b8a3691bf 0x1b0c36f873f0256 0x3ac07280691442)) (q (w 0xca41958a330196 0x295c20c840d14c2 0x4ae03d8a4e8197 0x1c36d4a338286) (w 0x39402386db820e 0x49c09281e101d6 0x25c3b44a3794c2 0x18c06180c10112))) (q (q (w 0x10143d180df146e 0x1e2251ec2d114ae 0x295c2118a3d05a2 0xb444084a3d868e) (w 0x50c5198a3c94c7 0x28ce08c82c48287 0x21a430a8a3d88be 0x299627f84fd0d46)) (q (w 0x38408c8a1d0571 0x62c2c988ce943b 0x1cec3b685a494cf 0x29ae1df846294d3) (w 0x3e45338a690972 0x86c0d78a1d0246 0x19dc0f181e102fe 0x117a533ca610c8e)))))))) (q (q (q (q (q (q (q (w 0x185430d86a309f6 0x299c08e811f058a 0x29942f985f10b96 0x110c22f4a67916a) (w 0x1a408f8a5894db 0x3f43664a5980de 0x49c09280eb01ca 0x3e4072812094df)) (q (w 0x1bc03486cc94e3 0xe7a537ca7114de 0x141c28284b909ba 0x29d65378a73946a) (w 0xb1253bca61116a 0x29da53cc0f9052e 0x23ec1794a6794ce 0x14351812d09f6))) (q (q (w 0x1c440df830b0cda 0xe7c37287050e4a 0x86c45a85930a5a 0x23ee1688808800b) (w 0x29640f1800503c1 0x1c4433686a309f6 0x23ec2c98595073e 0x17c42e285cb0b9a)) (q (w 0xa9c45a841d0be6 0x1872002ca610cee 0x17cc2f886970a4e 0x33c23088fb0a0a) (w 0x39409080cd083a 0x28dc03780690d9a 0x299c00288b514e6 0x11820a1c143000b)))) (q (q (q (w 0x29840a14a3781c2 0x32606480ca8287 0x324065c2d11009 0x299c06540c9904e) (w 0x29840a180c98192 0x12cc22e40cb8c8e 0x4ae52f812a8287 0xb4446f8a4b0f45)) (q (w 0x140a46fc16b0692 0x295a525c4b309ae 0xc9c09588df083a 0x32453080cb000a) (w 0x118a002ca610c8e 0x186c16240c98056 0xae2095c45f0197 0x1a3a52bc0e102fe))) (q (q (w 0x25c0b34a598ce2 0x299e03d81e294bf 0x29ce27884ef0fe1 0xe5c0f1852d0be5) (w 0x1253bc07b083a 0x28ec52140058646 0x281434f4a7b89fe 0x172c53ec5ed140b)) (q (w 0x12e425984fb073e 0xca451d87110962 0x18541614a3b94f6 0x19b425c88a094ff) (w 0x1a9435185010b96 0x4740ef4a81916a 0x5c40b9816f058e 0x1ec1ac83969507))))) (q (q (q (q (w 0x99412f8a7b150b 0xca44764a7b9506 0x23b627f8a4309fa 0xe7c2d285cb0bd9) (w 0x2a1e3b784b90966 0x1b0c544c1af058d 0x3ac07281190c36 0x17b41df846308ba)) (q (w 0x135c26e869d0e76 0x1c3c3858a870a02 0x2a1e54183290e22 0xb1407581af14a9) (w 0x291653c8a450592 0x194452ac48d08fd 0x10fc16181b1107e 0x3dc08c845f0c36))) (q (q (w 0x2a0426984fb148a 0x13dc53d88ed150e 0x2a0c132825f0cee 0x2a1e2c785ec94f7) (w 0x1cb4545c66d0659 0x290c51c84fd0d3e 0x44452f4a398bd2 0x2a3604580b894bf)) (q (w 0x23ec12f8a391509 0xd845104a3994f6 0x3f422f846306be 0x291427d84dd14f7) (w 0x23b451d881d1502 0x2014132825f0c8e 0x1f14413878d05a2 0xc8c00282691472)))) (q (q (q (w 0xb4449e8a24903b 0x28e620c850691db 0x1a6c51dc4550c39 0x5d43e582c30a66) (w 0x29d40b8817302de 0x5ce52585070a0a 0x5bc0ba85310f95 0x5cc2f58a7502eb)) (q (w 0x1447681739496 0x3f45174005903a 0x23b62e285ec903b 0xde2517ca4b14e9) (w 0x12ec4774a75835e 0x29ea47fc81311fe 0x291427d84dd0232 0x290c132825f1502))) (q (q (w 0x29ee2c8852e9487 0x199433f85e70d41 0x2a0c52188470976 0xd24168832711fe) (w 0x13dc2f186bb04b6 0x178c16888fe9487 0x27420b9ca4302e6 0xc540b948ff8cca)) (q (w 0x290e38e830682e7 0x2a461748a8f8d8e 0x26ce2c884bb1365 0x3ac549c0e50d85) (w 0xb1c22f870b035e 0x2a5630a86130cd2 0x2a5434182e5151d 0x140b94a8f948a)))))) (q (q (q (q (q (w 0xba43848a4282e7 0x19fc20684190cce 0x16440c285f30d0a 0x29524d9c4bb1366) (w 0x1874162843f01ee 0x19443878521052a 0x135c34e883f0e76 0x17142e685cb09a6)) (q (w 0x23ec27b85f10a02 0x2a5452d8a64952b 0x199433f85970b32 0x26cc47d84bb14c2) (w 0x204a4d9ca27054e 0x29845178a2785a2 0x28bc25d8902945f 0x5ce0b980051366))) (q (q (w 0x26ce3428a910cfd 0x1872517c3270691 0x19a43414a5b852a 0x99425d89b29523) (w 0x16443e282a704be 0x209c4188a77104e 0x23ba002c00502e6 0x44441041738b22)) (q (w 0xca438347c58216 0x85c1378a450e2a 0x8d411b86a0948b 0x2a0c16887be94ef) (w 0x8d411b86a48f7f 0x18543098a3c952b 0x49402381de947b 0x1d1438a4a9780d2)))) (q (q (q (w 0xeec3a2c26f0b46 0xd644744a99842e 0x5ac54a8a991537 0x168a54eca8509fa) (w 0xeec54fc7090ece 0x110c46d4aa1842e 0x140c1ef8aa11547 0x1454e8a9b0a0e)) (q (w 0x2a864438348953b 0xda41ca4aa58b5e 0x2aa610b8a9e954f 0x8d41198a7f14ed) (w 0x9bc363871294ff 0x2ab638487469557 0x2abe14a83290585 0x2ac609281d9058d))) (q (q (w 0x257a559c029024d 0x1c641cf495f82fe 0x8542cd826f156b 0x135c26e867f14ee) (w 0xb2255bc66513b6 0x2a3c55cc2350466 0x28f411a89b2951f 0x26ce342867f042a)) (q (w 0x2ada55dc2e70c39 0x5bc0ef4abd82d6 0x107c55b417182e2 0x1a1255bc507000a) (w 0x2afe2ce8685842a 0x2b062cd835f11d1 0x26d62cd83b71369 0x2a740028abd156d))))) (q (q (q (q (w 0xb943df8aaa956f 0x2af64ed885f152a 0x2afc55b850302d6 0x154a54ec005153a) (w 0x3f45584ab78092 0x2aac38a82950d82 0x3ac0934abf84de 0x147c2984ac380de)) (q (w 0x2b1e1f4854e958b 0x1bc5594ac987c6 0x2ade0238ab69567 0x76c30c8a990a61) (w 0x2b2e0928ab11572 0x7ee0fd8a9902e9 0x203a566c51f0a5d 0x14d2567c8130d5e))) (q (q (w 0x1cfa568c3bd0782 0x85c3a24a939526 0x141688ace8e8b 0x3f407c86c095a7) (w 0x9bc092871515ab 0x5bc10981db0316 0x2acc5288ab095af 0x5d429885350c32)) (q (w 0x5d654b8ad11552 0x25405783c3010d 0x1b0435e86d30da2 0x2b5c09280fd01f2) (w 0x5bc10981db0316 0x13e424884dd02ea 0x291429740af89f6 0x48c163861908b6)))) (q (q (q (w 0x1c5456a81d503b6 0x5d6109818b04de 0x1ddc39b83790729 0xf941ca43c38baa) (w 0xb1c0ec81af0786 0x47416081de8787 0x1844351869f0786 0x1d1456285310c32)) (q (w 0x13fc541817515a2 0x17520baca7f02d6 0x1b0c34f877307c2 0x2a5c07c86111566) (w 0x2b2c56285310a6a 0x29fc54c81fb15ae 0x5d4282841f03f7 0x145698a7f015e))) (q (q (w 0xc9c46f43c3953a 0x204c323831714a6 0xf0c002817505a2 0x5d654e84fb09fe) (w 0x1a42369c5af110d 0x203c3d18317154a 0xb44409880d0f82 0x2ba39bc4b104b6)) (q (w 0x1a8a057c73714fe 0xc5c3478663145e 0x7ec16888130c8e 0x7ee28284b104b6) (w 0x255a39bc6350d1d 0x7ea3a2c647062e 0x140578505083e 0x2be0ba83c3153a))))))) (q (q (q (q (q (q (w 0x1a8a0b8c07b02e1 0xf0429741758cda 0x12cc25c839e83f7 0x237e32389568787) (w 0x137428283e10d3d 0x167410a868092af 0x19e4294861c948b 0x29464a586808cf3)) (q (w 0x14d2529c03d0695 0x107c1cb4a838cfa 0x167446c8a449533 0x2a7425d80ae91b3) (w 0x2a5c52b8126815f 0x39432d4a4580d2 0x25fc56187cb0db6 0x211c1918647148a))) (q (q (w 0x2372522c8090536 0x198c4ab4a5780d2 0x29bc1cf86af112a 0x1f2c25c84b3148a) (w 0x2932522c8470962 0x1b4e35786910da6 0x5ac3d587910646 0x12c425d8847148a)) (q (w 0x2bc42188410f9a 0x9c0ef4a45800a 0x1bdc0ca8a96953b 0x2a5e387870b0d96) (w 0x1d7a552c413073d 0x2aa60078019002a 0x106c33485a10cfd 0x1a1254bc26f152e)))) (q (q (q (w 0x2a5e54b8685842e 0x2afc1a48211110d 0x1abc525839f0836 0x29fc54b8847062e) (w 0x21043e682a70f56 0x29bc3b7850707be 0x1f2c53886c10e2a 0x210c28188fb14ae)) (q (w 0x117254bcac304b6 0x29ac1cf4ab1876e 0x137426b87190232 0x26cc55e826f151e) (w 0x1a160b582a70d0a 0xfa413783551569 0x22d43518211072e 0x221c5328a3d0d42))) (q (q (w 0x1abc1a4807b064e 0x23ec53f8685108e 0x2a5c0b587ab062a 0x21043e58843148a) (w 0x1412d80af0f9a 0x62c03781e2815f 0x26ce0bf81e28d0b 0x26de18b87d7136d)) (q (w 0xb4456788df1025 0x49c07089b3062a 0x2bc00284b100f6 0xbcc38549b38976) (w 0xc2c2d1852f0c22 0x6140d582bf025a 0x49c0f181e108b6 0x1dac03d8a4f024a))))) (q (q (q (q (w 0x1c36186e10e42 0x295c5618a7114c2 0x12ec25c84b31366 0x1e0578005054e) (w 0x1e00384ff1509 0x11f23b5c17714a5 0x44c16749b381ee 0xedc1dd88e8947b)) (q (w 0x11740238a20948b 0x2914203812503c2 0x5bc09380eb072e 0x2bc03d835903c6) (w 0xb9449c416f800e 0x1dcc2ea49398baa 0x101c02588ce949f 0xe4c2218445148a))) (q (q (w 0x1ec0f0845d150a 0x13743514a5386b2 0x29c633686a094c3 0x2a3e04d842b017d) (w 0x10ac2eb837b0805 0x294a54bc4f10136 0x1c0b787bf0d0a 0xeec4324007815e)) (q (w 0x1db42d0416f876e 0x1efe10e86858e76 0x141c4ed867f02de 0x255c3328a4b0976) (w 0x1de42ea4a538cca 0x9dc55087aa9567 0x1a3c2d78671041e 0x1abc42087cd0d22)))) (q (q (q (w 0x2a8632383171086 0x2ad604585af045d 0xa2c1a48a2d110e 0x29bc1cf841b0f22) (w 0x10141ef84d70f56 0x2a8425885070a06 0xc5c35782d11012 0x21043e68a53108e)) (q (w 0x1cfa20dc8430f96 0xd54516c3790e6a 0x137426b8397072a 0xf8449c4a5389fa) (w 0x294c34f86a30a02 0x7840d881ab035e 0x12ec4ed821900f6 0x24e603d81e30cca))) (q (q (w 0x1f3449c86d3108d 0xc5447d87cb1082 0x106c3d5816b0f22 0xc9c52646d39086) (w 0x211c28086af14ca 0x1b4c258893914a6 0x1ec0f081b1035e 0x1eac3c8831511f6)) (q (w 0x1f2c421841b02d6 0x2bc00387cd1082 0x71c2af4005800a 0x543b240078bb2) (w 0x2be4158019001e 0x1fc220dc44308b9 0x11f2369c4cf098e 0xe4a3e5c7c514e6)))))) (q (q (q (q (q (w 0x147c29948fb86ba 0x24960bf89249273 0xd22529c2770691 0x170c34f4a658516) (w 0x2a8604480be94df 0x1a3255ec6710d19 0xc8610783210b5e 0x1cea446c88d08b9)) (q (w 0x1cfa55fc4dd09ae 0x50a565c4dd09ae 0xfbc21a41438886 0xa0413b820e95a7) (w 0x2b5e20f850495ab 0x2b6624286370ac5 0x1256dc4bb1025 0x1644474400585ba))) (q (q (w 0x199c33f4add8976 0x2b8609a814895bf 0xd340bd88f50765 0x9440e64ae386a2) (w 0xae2572c5630aba 0x24d423e4ae78646 0x27f40ea85ee926b 0x113c1a749fd8a62)) (q (w 0x2bae046815095d3 0x9e4576c099017d 0x2bbe04b80b884f3 0x27f2578c3db015d) (w 0x177a4fec51f0b8a 0x1ce41bc4af387e6 0x2a6603b8a9895eb 0x2bde1c783e30a09)))) (q (q (q (w 0x2bda57cc6fb0321 0x166c2974af7880e 0x1bdc0c84afb86ae 0x2bfe1b4847a95fb) (w 0x2074580c1b9058d 0x2c0e387870b0d96 0x2c161f083dd0a9d 0x642583c369071d)) (q (w 0x3ac2314b098436 0x3640a04b0b86c2 0x2b5e0b58ad68283 0x58c0b082530145) (w 0x2c3e2d3868a961b 0x14ba588c98f0fc1 0x156c0e74b138b1e 0x141258ac05f04a2))) (q (q (w 0x108c2f94b17883a 0x2c6e26985009633 0x153a58ec4bb0fd9 0x171e2e38b1f86da) (w 0x14ea4dfc9bf10b9 0x157a590c5ab033e 0x14ea23cc55d08f2 0x148c48f4b238a46)) (q (w 0x3c43ad4b258ad6 0x2ca612d85ee964f 0x192c2b5852308f1 0x2cb6076845e9657) (w 0x2a7a597c5cb0d3d 0x3fc3664b318436 0x1cfc1cf881f01f6 0xf9e1f383ec9667))))) (q (q (q (q (w 0x1cfa1f6c5cb06d6 0xd642994b358dee 0x2ce603b89d6966f 0x11824d5c0771355) (w 0x3cc5934b3b8d9e 0x124424c845e964f 0x1904291863c967b 0x2d0635b8514967f)) (q (w 0x145a5a1c6510abd 0x2d1e3568b458866 0x14645a4c3f502cd 0x2d3632884809697) (w 0x1a425a7c2290349 0x16cc3494b51863a 0x2d56214851896a7 0x2d5e23f83f70901))) (q (q (w 0x18725acc64b0cc1 0x15bc3304b5b851e 0x15ac5ac4b5d8c96 0x11ec02e847e96b3) (w 0x4441be847c96bf 0x2d8e088848496c3 0x193424386b30cc1 0x2d9e2d3853a96cb)) (q (w 0x14ea5b4c05b0901 0x1dc09242b5856a 0x244e0b5891296d7 0x2c3a5b6c37d0909) (w 0x27c43484b0f8c8a 0x2dbe358851493e3 0xd225b8c5c5112d 0xa1c3074b738bf6)))) (q (q (q (w 0x2af62d38abc96eb 0x14fa5bbc22d0b7d 0x139445c4b798a46 0xfae35883ea96f7) (w 0x78a5bec64513c5 0x132c2894b7f832a 0x2e0e21085f09703 0x12ba5c2c22b0b7d)) (q (w 0x11345af4b87898a 0x2e2e04680c29713 0x28645954b8d8862 0x2e460bf853c971f) (w 0x11fa5c9c1cd0abd 0x19144474b95889a 0x2e5e356889c911f 0x6925ccc655059d))) (q (q (w 0x21ec1634b9b844e 0x11fc1c08ae8973b 0x177a574c65108fa 0x9c413d4b9f8496) (w 0x1584328838284f7 0x12441cf4ba18abe 0xcac4504ba38782 0xf40d24ba58652)) (q (w 0x14ec48f8225174f 0x169c44e868b0c62 0x8f40dd4ba98d4e 0x20525d5c54f0aa6) (w 0x1c8418448158a46 0x2eb612082e503fe 0x2ebe1ca811d0a09 0x2ec618e86af0d21))))))))) (q (q (q (q (q (q (q (q (w 0x2ece07380ef0d99 0x2dea4a8c4bb12a1 0xb125bdc4c3089a 0x83a43dc10110f6) (w 0x1a3c345822b05ea 0x1f463e882ae976b 0x28c1bd83ff0909 0x16de2db8540976f)) (q (w 0x1a3240ac56d1029 0x188c3188bb9863a 0xb1c025846c9777 0x12c44ed4bbd820a) (w 0x27060e389c0977f 0x49a449c89308d5 0x4041634bc180ea 0x2f160cf89669787))) (q (q (w 0x177a5e3c25b0691 0x2f260b382570802 0x5c616d81710f6d 0xd923dbc3bf071d) (w 0x134c4d64bcb879e 0x199426d869e979b 0x2f462d08680979f 0x2e825e9c0f70909)) (q (w 0x18725eac56107de 0xfe41c14bd78886 0x14f25edc55f17b3 0x25cc3dd4bdd8336) (w 0xc04459417182e2 0xf5c11685bc8f77 0x28e625c8a3892e7 0x146a5efc4db0a01)))) (q (q (q (w 0x19ac30e4be187e2 0x2f9619d816697c7 0x26224e0c6531381 0xfcc2f04be78976) (w 0xd925f4c6070c1e 0x14e42678beb807a 0x18c432286910a76 0x13244f84bed96fa)) (q (w 0x2fbe18e88ae93e3 0x36c09a86750c79 0xf5c5bb4bf185fa 0x2fbe3578bee96ef) (w 0x2af223cc64b08f1 0x192c59f4abd8c8a 0xfae32383ea967f 0x2ea2560c4bf1581))) (q (q (w 0x19445db4ba98c82 0x286e3148a1a976f 0x2362190c6470641 0x13841f648d98426) (w 0x10f41d0843a87db 0x158431585648877 0x15861dc8a44887b 0x26d22b2c5751751)) (q (w 0x12fc0b749b58772 0xfb620483ec82df 0x1b72522c31d1499 0xf440a74a4d8312) (w 0x147c4734ba9879a 0xc0c1828aaa97e7 0x25cc0a84bf582e2 0x18725fcc69117ef))))) (q (q (q (q (w 0x63c1584bfb8e82 0x2ffe22088da97fb 0x300633784c71129 0x2fb635385a717d9) (w 0x1a42601c10110d9 0xf345f54c05879e 0x112407d846c980f 0xb945814c0986de)) (q (w 0x5c416382c5036e 0x303624585149817 0x303e17282e70585 0x8dc11a88e30aa1) (w 0x3046080812291c7 0x2fe2554c8411551 0x117a609c31d099a 0xdd44674c158c2e))) (q (q (w 0x5c4430846901f6 0x305e1b7846c919f 0x185c1ab85930a5d 0x12fc49f845c9833) (w 0x307610981949837 0x307e20e841f0f2d 0x1c40918029072d 0x404237836b1666)) (q (w 0x86c2d14c2182e2 0x308e30b85330a5e 0x5400780190035 0x2f8428a4c258f2a) (w 0x118c1ad8a2097c3 0x5c433e859708be 0x30a62668692984f 0x30ae21684cb0a2d)))) (q (q (q (w 0x30b624984990a01 0x30be119823d0be1 0x1dfa597c613165d 0x85c5344c3181da) (w 0x11f2619c5ed0be2 0x11f261ac05b00be 0x2ba261bc04f00a6 0x5c00584eb0216)) (q (w 0x19ac26f869e9873 0x30f643b86a09877 0x3a61fc2910d29 0x140a620c42f0852) (w 0x26f2621c5050772 0x5c454049bd82e2 0x1f760b887dc9503 0x1af2514c1711451))) (q (q (w 0x5c436046bd82e2 0x28860b88a208d83 0x1b0a366c1710d99 0x5c436546c382e2) (w 0x1c3e0b8870e8d97 0x1c2a388c1710e21 0x5c4363470b82e2 0x1c1e0b887068d8f)) (q (w 0x207a0ffc17103fd 0x5c436d481f82e2 0x22860b888a08db7 0x2a4a555c1711555) (w 0x5c440e4a9382e2 0x2c0e0b88b02903b 0x2eb2599c1711665 0x5c45d24bad82e2)))))) (q (q (q (q (q (w 0x1f460b887d0974b 0x6f20b8c1711765 0x1c3a5d9c6cb0e06 0xdcc2a94c458d96) (w 0x70c2b6855e988f 0x17843044c498a46 0x313620e88569897 0x313e0c986cb0df1)) (q (w 0x6ee38587010375 0x1dea628c41d0be1 0x20dc00c800f002a 0x3156366839e98a7) (w 0x315e16386190aa1 0x31660db832b11c9 0xac2602c3cd1809 0x18d44604c5b8312))) (q (q (w 0x8b411581509183 0x25060bc8940845b 0xab41578027189d 0x8ac111834898bb) (w 0x225c11e88e48447 0x12fc25b8ba51142 0x17b2115c3050606 0x317e2e5869f07be)) (q (w 0xd6423082ab0a69 0xdc40b8874098c3 0x6341564c6386de 0x7141c0856298cb) (w 0x135439f4c678ca2 0xd5462a44d589b2 0x274e0d489d298d3 0xa3c635c1010589)))) (q (q (q (w 0x31be19a87ae98db 0x159a638c4cd0d21 0x7342b34c738386 0x1634322868c98eb) (w 0x2fac29d4c778b0e 0xe9c63dc53918f3 0x157a63ec58b0b0e 0x194c6244c7f8352)) (q (w 0x320e26d885e9903 0x10743ca828b10a1 0x14c1c14c85883e 0x2c1e1a98b06990f) (w 0x78a507c653141d 0x31ac4064c898312 0x157c02f855c98d7 0x32362c585891917))) (q (q (w 0x2d8a647c1e90399 0xe0c2b34b638702 0x1634323868c9923 0x6c41614c938b0e) (w 0x18fc3464c95851e 0x32662e28c50992f 0x248a64dc6250909 0x12c45548c9d8312)) (q (w 0xeb41d3869118ee 0x325a64fc5870762 0x26e264bc5870b1a 0x161c0f1839702fe) (w 0x3b43fd4ca18b16 0x203451082d108c2 0x105c0f081b10366 0x1e400e8ca10816))))) (q (q (q (q (w 0x30943f3835306ca 0x102e1d383b1075a 0x102c2a0817f1429 0x30943f3858b0b0e) (w 0x96c1d383b1075a 0x3b4091440b8516 0xb3c651c0f7142b 0x7840d481b1101a)) (q (w 0x189c32487fb00f2 0xa2c612840b0c3e 0xec41d683a704b6 0x314a205c7e7067e) (w 0xc7463b4ca59932 0x1fec1558c26994f 0x269432481e30366 0x1a0c2c18c7d00f6))) (q (q (w 0x134c1ef85170962 0x270c2f8869f080a 0x21042a285c50cca 0x215465287e710a2) (w 0xe9c12d834318ee 0x102c42883b1075a 0x2282205c3471082 0x6c44d24c7d8b32)) (q (w 0x96c16c880d194b 0x1562205c40b0fce 0x6c40f04ca98362 0x32b603d87e69957) (w 0x324c3fd80ed193d 0x32be16887fa993f 0x78c4068cb18312 0x1f9c12d8cad1956)))) (q (q (q (w 0x1aac64b440b8816 0x96c4fd4cad863a 0xec41d68285184a 0x102c1438851074e) (w 0x27ee181881a8817 0x1fea659c2d903cd 0x2aa412d82dd1912 0xeb41d383b10ad6)) (q (w 0x21242b987e700f6 0x32346594c898816 0x162c2c48c890abe 0x322620588490c96) (w 0x73414280a30f49 0x28e19f83ad041a 0x1e9602b805b02cd 0x28e26987af0146))) (q (q (w 0x136c659c1011739 0x15740d486511056 0x32d62c58589087a 0x1f9c03b82850f29) (w 0x1f9a65bc90b072a 0xd645544cb9934a 0xe4c0bf83530a7a 0xa143f3807b03c6)) (q (w 0x181442884210f2a 0xe9c12d8cb7080a 0x16242c383b1075a 0x28c5ce460586d2) (w 0x1944406882b0202 0x10f42ae81a90ca6 0x102c424858b0c0a 0x1e92051c589067e))))))) (q (q (q (q (q (q (w 0x2e740e687af09a6 0xcfc10681a903d2 0x782302c80d0202 0x40443047a580ea) (w 0x1194644848a9977 0x6a40f48cb8997b 0x2bc328856703d3 0x21242c5825b197a)) (q (w 0xec405185890816 0x7a265cc3a7075a 0xd6449741e984b6 0xa1c2b487e71552) (w 0xec41d683a7197b 0xb8265fc40b1092 0x5fc1a985410c92 0x161403d81e30726))) (q (q (w 0x10843ca82850fce 0x32dc65f8cc190a2 0x161c12d8cb906d2 0x32e664480a30b16) (w 0x162c2c3825b1981 0x32f464480a3196e 0xec4051840b1092 0x32f61b483a7075a)) (q (w 0x218265fc4eb0f5d 0x330628c810109a6 0x1614650c07b1941 0x180c21c82850fce) (w 0x159c30f8cc1080a 0xeb41d3825b0c0a 0x162420588490b16 0x323a301c80d1912)))) (q (q (q (w 0x194465f8567186a 0x83465e8603015e 0x162420588490b16 0xe9c1d683b10146) (w 0x321465b46039972 0x1624328856706d2 0x181620588490b16 0x12c425e868b10a9)) (q (w 0x161c64285011842 0x136c080846b088e 0xda42b3861f0b1a 0x20ac08084db08de) (w 0x180c62981e90c0a 0x102c424858b101a 0xe9c1d683b10b12 0x328c3fd46038146))) (q (q (w 0x15043138649059e 0x78c1c9817f06a6 0x161c12d858500f6 0x162c0f4856706d2) (w 0xcfc20588490ca6 0x18163f38c890b12 0x2aa403d8cb103c5 0x96c3f386050ad2)) (q (w 0xeb41d8840b1092 0x181630180a3074e 0x30944288421196d 0xda43028285050e) (w 0xec405181e90ace 0x162c2c483a7075a 0x102c42486030ca6 0x21fc00240a3868e))))) (q (q (q (q (w 0x1ac43498c530962 0xec41d683a70b1a 0xec1b241e98b0e 0x180e0c487fa8817) (w 0x2592302c17f0a75 0x1a2a610c2c70c36 0x30962c3858d0c7e 0x215410689b71925)) (q (w 0x14ec5d38538936f 0x162c2c38207174f 0x322602c8166990b 0x2e4a647c05b0399) (w 0x16245074b938702 0x22dc1614a0f8b16 0x32e06589649927 0x121c1c14cb18202))) (q (q (w 0x16243298c72996f 0xaac2314c738b16 0x32f601381909973 0x32fe10c821d0a61) (w 0x33060a780330299 0x28a2612cc2510a9 0x1ce2661c2910526 0xd645f94cc58d9a)) (q (w 0x26fe1b789be97e7 0x309625884bb1849 0x644663c6f70e15 0x199c25b867e9993) (w 0x2da602f8b689997 0x732642c6411909 0x3236325855f191a 0x325e42a831d192d)))) (q (q (q (w 0x3232666c1891589 0x32362c5820d0b12 0x321442085911999 0x1fec3f38c8d1092) (w 0x325c642c2dd05be 0x28c303885105b2 0x3212646c5870b12 0x215435a885105b2)) (q (w 0x1c0a642cc8d0d56 0xaca381cbab0d96 0xb944504c8d82fe 0x16542c988a0992f) (w 0x20340d88974999b 0x1ec16e82d90ff6 0x15d43f388491082 0x3214428857b0ade))) (q (q (w 0x32b44338854999f 0x1fec16f87e7199e 0xc044c4486785ba 0xd2461280ed199f) (w 0x32b442a8c95064e 0xb743fd865d0146 0x219c420856b1092 0x203416f87e7190a)) (q (w 0x3b44c44c2585b2 0x20ac2758b410962 0x1ebc1a483011786 0x32b442a8c95064e) (w 0x21240d88c25106e 0xa3c43388410ad6 0xb643fd87e7101a 0x197405182dd05be)))))) (q (q (q (q (q (w 0xe1232ecc850cbe 0xd64230486780b2 0x1a44258891c9787 0x10145424c25863a) (w 0x15a442085710fce 0x162405186070c16 0x3092642c8510b0e 0x1c440e4c258b0e)) (q (w 0xb142a68acb072a 0xa3c472889710d2 0x3a40718b02995b 0xc041578c6519a3) (w 0x32b419383290692 0x199457d8c590c3a 0x1fec1478c2510aa 0x15dc420851f05b6))) (q (q (w 0x181c4248837080a 0x28c2c385890c16 0xca453c86c0984b 0x9bc0158aab0e2a) (w 0xe5c1b9821311c6 0x1ec48581e103be 0x29c61287e70362 0x10141d683a7086e)) (q (w 0x162405188490c16 0x2032612c8510b0e 0x12ec4ed4cd385ae 0x31bc1a4830119ab) (w 0x334c2c08ca710aa 0x197441b8c25101a 0x161c42885890c0e 0x5fc2a04c258146)))) (q (q (q (w 0x16040d8864903be 0x21242c582db0fce 0x101432e839706a6 0x181c219879500ee) (w 0x28c2c385890c16 0x61c40e870a98df 0xb1c47182630652 0x6c46558c9503be)) (q (w 0xd6442085770fce 0xe5c63787fb051e 0x1dc42484050c0e 0x162430584330f2a) (w 0xaba637c0a30b0e 0xa4c653c3490602 0x48c3d786db066a 0xdcc1b780ed06b6))) (q (q (w 0xb443fd8395072e 0x1e5403b8c6f101a 0x32144248c250866 0x161c2c4860b080a) (w 0x2522612c8510146 0x161c29e8c6f82fe 0xabc10c870a990b 0x1c408d881d0dba)) (q (w 0xca41ca8cd7851e 0x6a447282c70656 0x1fec1478c671742 0x162c1d6858905b6) (w 0x19445c98369080a 0x32d41b4890d1056 0x28c304858b041a 0x83615d85870b12))))) (q (q (q (q (w 0x14025c9c4db1805 0x32d6565873f096a 0x319266cc0f90241 0x26f458f4cdb860a) (w 0x32b41948cdb1142 0x147c30e8afb185a 0x2c7e3328c59051e 0x27ee08d89fb19ad)) (q (w 0xab407183051815 0x6a40fa817f0dba 0x18c03889fb058e 0x21046428353072e) (w 0x1fec1478c59163e 0x28c304840505b6 0x83442485870b12 0x2104002860293f7))) (q (q (w 0x77c1a9817f0a7a 0x6c45c9807b072e 0x83442489fb0fce 0x16240518609080a) (w 0x1ec553420d8b0e 0x283c32987e70aba 0xaca301c58b0b12 0xd7429686c301c6)) (q (w 0x78c0d68cb517ea 0x6244ba8357158a 0xdb41b9807b072e 0xd140a849759216) (w 0x1344044803913f7 0x25d4420853d034a 0x29c1d882070ff6 0x1f9c03d839706a6)))) (q (q (q (w 0xe9c1d6843705ae 0x182420286031092 0x20342c385890146 0x20dc3578855041a) (w 0x203416888510d72 0x215435c8837041a 0x2ff2103c8510d5e 0x217c1948b0301d2)) (q (w 0x42c098816309a6 0x22404b872f018a 0x7cc1a080c30182 0x20ac20f8cdb0f2a) (w 0x2c7c1478c590f5e 0x21240518cd31726 0x14cc584852e818b 0x31416d87fa841b))) (q (q (w 0x18042b885771082 0x1ae441b86af10aa 0xd06510845e818b 0x3b41d3c35506b6) (w 0xe5c1b9836d0976 0x1fec3f3807b1216 0x12d44de869e875b 0x1a7a1d8c66509f2)) (q (w 0x1db43638abf0ba2 0xec433f85a10ece 0x33543328303060a 0x21543fd83ad0826) (w 0x214435c88370d5e 0x19742a285810a4a 0xab21d6c851018a 0x2fd455583b18522)))))))) (q (q (q (q (q (q (q (w 0x12439a8378886f 0x4941ab84db1596 0x2a6456b890b12ae 0x236421b841f02d6) (w 0x21040c481e314ee 0x1fec1d688490ad2 0x20dc35788550cca 0x3143f3807b0d72)) (q (w 0x2aaa1abc851040e 0xd4c54c83ad955e 0x77c0bf82130a82 0x20340d88cab11c6) (w 0x15142c0864905a2 0x1ec32e858b0b0e 0x2bec46444378fce 0xdac30b84470baa))) (q (q (w 0x2034080890d08d6 0x2f3c42f824105a2 0x15a4420800509b6 0x1f9c1ab84371092) (w 0x1abc42a8207018a 0x31642886b9106e 0x81e26e85cf0d3d 0x22f2062c0c51849)) (q (w 0x31521abc0ed06b2 0x12dc20d443789be 0x11a2301c3590b03 0x1cbe1b7844709be) (w 0x1b6a3cac6c70ecd 0x2ab421247af8526 0x62407682b290a3 0x236607281229193)))) (q (q (q (w 0xd84299497581f6 0xddc501418b8316 0x13841cf4a0f8366 0x48406686c29533) (w 0x292c07689590e7e 0xef42834aad9586 0x482557c413072e 0x3b445e4b09903a)) (q (w 0x191c1918c28963f 0x327a5c9c5870b1a 0x5b25fac6b1063a 0x1bc40c281e300ea) (w 0xb9425b839f1142 0x19fc4e88c5f10be 0x26d42f785cd0cca 0x2fd442a85910be6))) (q (q (w 0x302e06287e7106e 0x6a42c28b430915 0x134c289807b03c2 0x16242f984051816) (w 0x12c429285e30b16 0x215433285910cfe 0x1f9c062883717ea 0x1bbc0b64b438cba)) (q (w 0xb94612c70f1817 0x19944e8885f185b 0x9a441b8bf510aa 0x1f9c5a1826504be) (w 0x1bc40b64c85818a 0x2032656c39f193f 0x18643fd82c305a2 0x2b4453d88f903aa))))) (q (q (q (q (w 0x17b434e8cad077a 0x19fc248826918be 0x2fd442a86650b22 0x225a47cc0c5106e) (w 0x17a465ac8a105ca 0x321424888f9136a 0x27445a1825f04ca 0x19942c8867f18be)) (q (w 0x31441b8bf510aa 0x27f442448f98fce 0x2fd442a859111f2 0x23e63f380c5106e) (w 0x26d661f8caf1019 0x2d0e25b88a1174a 0x1734642c6650d06 0x125a657c0c50b96))) (q (q (w 0x1c3c45086e30886 0x32bc24bc2e50cfa 0x217c2f985990b2e 0x199434f85cb0b9a) (w 0x86453346e3818a 0x334e1dc84b71142 0x26840f182191849 0x179434082e500f6)) (q (w 0x217c34f85cd0dc6 0x20dc5fa88550cca 0x78a371c7e7018a 0xc0c61f4cd5823e) (w 0x3b459e88a119af 0x172c65086490ff6 0x17c42cc85970b9a 0x1e9266dc0c50be6)))) (q (q (q (w 0x225c5a1816d0472 0x2e8c2cc85e50de2 0xf7c33289db0d02 0x20dc5fa885502de) (w 0x3b45bf4cdd818a 0x2cf43798029023e 0x2dfe45086c70836 0x1bc034811f0681)) (q (w 0x19f45bf823903c2 0x1a7417285ef0b32 0x11042714341818a 0x2dfe29087530c3a) (w 0x334c39d870d05ce 0x17342f2867f0922 0x5bc66e8341112e 0x210466d83df0cca))) (q (q (w 0x31441b8bf510aa 0x338614b861c99bf 0x23e43f38cdf0dc5 0x21541a08cdc8dc7) (w 0x165c1ef883717ea 0x270c4d685f116e2 0x215433286e30b8a 0x1f9c062883717ea)) (q (w 0x12fc64b434191f2 0x179c33f8681096e 0x199442f869f0b96 0x1a0464f8ba28dc7) (w 0x23e6371866513b6 0x179c33f84911959 0x199447c8c2d112e 0x97c13286e304d2)))))) (q (q (q (q (q (w 0x31441b8bf510aa 0x325e1f1890a91f3 0x165c64fc4bf0cfd 0x1b8c64b88f919bb) (w 0x20dc5fa88550cca 0x23e6062826504be 0xd0235fc1b10d7d 0x1a0247cc7e711f2)) (q (w 0x17a42f58897185a 0x9a412f826511f2 0x2fd442a86650682 0xd063f380c5106e) (w 0x199434f8caf10bd 0x166424b8bf510aa 0x1a7c2e585cd10be 0x3145fa88550cca))) (q (q (w 0x17cc1728cd2892f 0x23e6062867f0d02 0x172c47c8597092d 0x199442f869f0b9a) (w 0x125e0628bf510aa 0xb4430e82951019 0x30fc27187fb0882 0x1c3445085210ea6)) (q (w 0x19944ed84910e76 0x23e641b8bf510aa 0x2cf438e80ed060d 0x2032616c8a10d8e) (w 0xb4429086cb14ae 0x126459e861d01ca 0x1c345bf4caf9586 0xc0c3fd8caf0e76)))) (q (q (q (w 0x2dfe3328c2d05ce 0x16642e285cd11f2 0x21542f985f10b22 0x20dc24b80c517ea) (w 0x32be11c89a491f3 0x225c2cc89db1686 0x20dc5fa88550bca 0x32bc6164b43818a)) (q (w 0x179444b8b4305ca 0x20dc5fa88550b32 0xb446354b43818a 0xb9c18184e30ff6) (w 0x1a743868cd30ea6 0x1a042f784910b9a 0x199447c8b430cfe 0x125c0628bf510aa))) (q (q (w 0x172c2f848f9906e 0x23e2635c3df1687 0x199424b8c6b19ba 0x31441b8bf510aa) (w 0x30b224bc7e70682 0x325c47ccc8505ca 0x179c2f58597112e 0x2154132825f0dc6)) (q (w 0x2a12616c0c517ea 0x2dc444b8b7f0bd2 0x19fc34084bf11f2 0x19943718c2d18be) (w 0x99412f8bf510aa 0xcb2371c837018a 0xe5a47cc2e10576 0x1b8c24b4b7f80f6))))) (q (q (q (q (w 0x1fea1a0c7e70682 0x30fc3fd44979726 0x12cc34988a10c8e 0x17342f285010962) (w 0x164c2ca85870b1a 0x14b466a46e3818a 0x13fc309845d08be 0x1b8a5c9c5f10d3e)) (q (w 0xc740628b930b96 0x1fec61f88a08dc7 0x136c2f880050b9a 0x1b8c27e84d709ba) (w 0x31429285950b26 0x2fd647880c48dc7 0x12c45fa84fd1941 0x1b8c42086450d26))) (q (q (w 0x1b8e2c3858d063a 0x312616c23903c1 0x23243fd4c85962e 0x149464284db000a) (w 0x325e18e86929193 0x10742c6831d1135 0x1b8c46488410c8a 0x2a02371c855018a)) (q (w 0x2e4c2e685e5175a 0x226e371821d018a 0x1fec464c0ed1939 0x226c27d84db000a) (w 0x1a4556489b8a4a 0x1fec0768189024e 0x321426e84db000a 0x31429285931136)))) (q (q (q (w 0x29a420c8ca09137 0x12c45fa84d709ba 0x226c42086450d26 0x16343718301043a) (w 0x1b8e42a80c50b0e 0x1a4c393864711f1 0x140433684b10e0e 0x161c2c68a810d3e)) (q (w 0xd0418e865d018a 0x1fec1728c3e9137 0x136c450800514e2 0x14942c984d709ba) (w 0x6bc36148f9818a 0xca41638a818e16 0x1fec35082d1101a 0x3b4075861b0c26))) (q (q (w 0x118c22e811901ca 0xf042834aad89f6 0x23e461983bf155a 0x17ac44d84d709ba) (w 0x1b8c12f82650bce 0x215406287e70682 0x7a408c88608dc7 0x1fec4db80050c8e)) (q (w 0x215418e85251862 0x1461887fa83d3 0x23e648880c49137 0x1a7c335866d1141) (w 0x244620c840d0bd2 0x210418e86450d25 0x141428081e90962 0x21542c3858d1222))))))) (q (q (q (q (q (q (w 0x31447c826504be 0x226e292889a83d3 0xd4c2b389250a81 0x1ec4858b7f06d2) (w 0x17b42e288490ca2 0x3142c585870b12 0xb9419489b49223 0x10642f488a114e2)) (q (w 0x226c42086451222 0x135c26e84db1056 0x23e412f826503d2 0xd043718855018a) (w 0x28bc44b41e98fce 0x1aec0518cdb0bca 0x21042f184f70cee 0x12ec5fa89db0602))) (q (q (w 0x1b8e32e80c50b22 0x1b8c12f85e71969 0x276c5fa84d709ba 0x3142cb85990976) (w 0x1b8c25d867e8dc7 0x1f9c1a081e90cca 0x199c248867e83d3 0x3ec07f86cc8683)) (q (w 0x19a418186808dc7 0x7a244dc8a10fcf 0x23f443548f985ae 0x26dc3fd88f9101a) (w 0x215405183270d62 0x12c4180869091fb 0x21a445b845f055e 0x1ac44db87fb01da)))) (q (q (q (w 0x215441b858711fa 0x244610a88a091fb 0x2e92492c85f11f9 0x1a0425f84b70b32) (w 0xe7a4dac66513b6 0x19fc38884430b2e 0x3b4115830508be 0x7a44da82db0ff6)) (q (w 0xca41958665018a 0x199434f85cb136b 0x23e440688fd018a 0x10745d748fd924a) (w 0x31cc1b4846f124b 0x26de06288fd03d2 0xda4420841d12a5 0x7a42c48c731892))) (q (q (w 0x17b2556c0c511fa 0x22825c9c5f1042e 0x1b742308219165e 0x1fec1ac80ed06ae) (w 0x1a4c32286471082 0x12c425c84b3063a 0xcac194841d0a02 0x31447e85870b1a)) (q (w 0x2eb625c88a08b1b 0x215447c858d1019 0x26dc45588488b1b 0x16344158cbb101a) (w 0x2ab4424482b818a 0x19542c680c51156 0xda449249b79056 0x6a442486510ace))))) (q (q (q (q (w 0x1a8c64988ab10ee 0x31447e858b0b12 0x163441589b7101a 0x2e94180890e8b13) (w 0x140425a84bd0692 0x1aec34f85cb083a 0x13dc2f180a30cca 0x31447e85890cee)) (q (w 0x23e440683270cba 0x125a051c58910be 0x1d34260449781da 0x163627085898e36) (w 0x210232ec3710d85 0x1a4463b84b1122a 0x125c2c386b1063a 0x141a24bc83710aa))) (q (q (w 0xb6c0f4474d8972 0x20de40e82c49057 0x28c26e8acb174a 0x161c32285409093) (w 0xd7c42445878b16 0xd4c01585871082 0x2cf4231817f0432 0x3b443586dd051e)) (q (w 0x28c27d882b0ff6 0x215424b88f9101a 0x86401088488b0f 0x1b741478b3d024e) (w 0x20ac3fd80ed10d6 0x23e440685871472 0x28e06284970146 0x40402280431841)))) (q (q (q (w 0x161e176812e892f 0x17b22c5c7070dfd 0x21062cb867f0772 0x21261ef83e3071d) (w 0x164433e80c90325 0x26d43638c5f0de6 0x3140f481d30656 0x6f2064c0a30cca)) (q (w 0x11c2e6858b8b16 0x23943508b71058a 0x3b418283030192 0x7a40e9886b1292) (w 0xa3c06280a30cca 0x20ac3fd88f9101a 0x3162208c1a8147 0x32635884cd16a1))) (q (q (w 0x15420f4c1a90aa9 0x17144d687fb8c22 0x1b1c38e8308901b 0x215630f85669057) (w 0x21de11c82410aa1 0x17ca47cc03106c9 0x18ec24248fd843a 0x249607786c2921f)) (q (w 0x26d603480ff0245 0xbfa4dbc04b03c1 0x6409886730672 0x26c3ad894d041e) (w 0x1ee414d80970132 0xddc2364a398146 0x106a1bbc6e30d9a 0xbc424f4aad8922)))))) (q (q (q (q (w 0xd7c0fd845c85e3 0x30c624a861c97eb 0x233e4678375158d 0x1cfa563c3e51121) (w 0x233e22086c3119e 0x2f0a639c3e3158d 0x1a44db4c778882 0x26de37186cd08da)) (q (w 0x2a4a642c6670d05 0x236c1b885610922 0xf8c0758441150a 0xf74259873e9943) (w 0x14142348c430a06 0x137c1cf4caf8882 0x1b34301839e996b 0x33562ce868099a7))) (q (q (w 0x187414c82eb116d 0xa9c22f8cdb892a 0x110428f886101f6 0x14cc4af861c99bb) (w 0x257e070845b092a 0xbc630a82f10531 0xc8c4af8cdf97c6 0x257e22082a70c8e)) (q (w 0x12dc33382f10c39 0x233c66e895f144e 0x147c0c58bf50d96 0x3fc07d82a70882) (w 0x2a5461642f190c2 0x19b4196811d12bf 0x130434f86a50a0a 0xbac14c4cdd8cee)))) (q (q (q (w 0x78c11981be99c7 0xf9466e4ce583be 0xf0c25c84b307ba 0x1d44430844108d2) (w 0x18d44f2880711b6 0x191c19182b905a2 0x110439386e301c2 0x1b0437f8ce502fe)) (q (w 0x31dc08d80fb01d6 0xbc643080ff05e2 0x289c5608ac719a5 0x3fc63b80eb05e2) (w 0x1104430846901f6 0xf8c27d8cac85e3 0x25d4236812100ea 0x117c59e88cf01f6))) (q (q (w 0x2fd40c58a0f05e2 0x233a4bac4410a3e 0x2fd44ba80e509be 0x110428f8a0f0316) (w 0x1b8c1e148cf85e2 0x117c27d84d90242 0x1a409149758882 0x2fd61938896941f)) (w 0x1a4236804b03bd 0x6981fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(3,74357830281905344559374511),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(40,792725353370058887),(52,391858250309730311),(81,235),(87,981902380337037398),(98,68727664730189),(100,16980476129),(101,391851654649405462),(109,100067639189659),(111,118209647992979),(134,972895730301067411),(149,414365254269714452),(156,1126021967399051411),(160,981886983952621719),(161,6510305348),(183,8389271629),(184,224853684822022),(185,68727060865116),(186,6308741179),(197,55531914207237),(200,10773132750418941878276),(201,10773348923201055662084),(202,10773348927599370608644),(210,810742502202318980),(211,1026915284316102788),(221,17531416839961858464342022),(222,10847144907794660253702),(223,10847144912193109417990),(230,819750800968704134),(231,1035923583082487942),(232,1035927981531652230),(243,100067437764742),(244,91816603738182),(253,454917444675936324),(255,220455974060076),(259,67077122302031),(262,88255311515560969450618884),(273,140753394712749),(277,4612104896077780934709),(278,130306893258900),(287,30239925592079),(316,8892267488468435869836),(317,1053944579265732770),(332,14905230450026009223186),(338,837769598330101906),(346,73753182904656193364926645),(376,6678176269928107524137),(381,131957435981998),(382,9076897086833086128283),(393,1139539361270186146),(400,5192923331761462141452026243301538),(416,68726725271643),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(427,6778486837),(434,13691822212),(435,15302434948),(443,15089900570890291265540),(449,117661570228358),(450,126457663250566),(463,224306412503116),(465,923326993851793540),(467,414374051302244358),(468,932334193106534532),(470,33851952311759398404145168),(471,986377388634980484),(472,32989308690468),(473,119860593524899),(481,224306882388046),(499,4058707082415199346758),(501,1139548159779504309),(502,7584014415),(517,13691822229),(525,6174761028),(539,28715198300638821946015748),(541,131956429430928),(542,1071984270166769830),(552,86871217586308),(553,119861130453138),(572,9187550532977523703905),(574,999917878962077846),(577,8744567407048492089396),(587,47832446869511),(596,67707742001203571594543246),(618,1783478785128718412),(633,74357940935341591244529842),(656,222108194734179),(670,1062977070777794724),(673,2028384578034299038793861311807492),(684,30240126844950),(688,6778658893),(690,76473745654667421699965096),(704,8389353540),(707,155037179830299),(708,4575224926977527496780),(709,30829748429675369062522886),(710,37480242610808754581200972),(731,73752924623204367514050724),(733,1135039063399366828),(734,1080994217999302828),(735,1135039063399170220),(736,5192920853161189796119410466226348),(739,62129319985231),(751,131957436039342),(752,131407076245678),(769,8389435483),(770,9003074085041039228965),(801,136905640345652),(813,2751725588),(814,1787976885586771972),(826,138555311210682),(828,37782953708079925550268453),(834,33853944789827131569438764),(840,1153060608667254972),(842,4026966066),(862,213856219611140),(863,56628540153892),(864,216055242866692),(865,218254266122244),(866,6174449700),(867,213858904293420),(868,3285263),(869,222652312633348),(870,224851335888900),(871,59380406575172),(873,1139547059999326328),(874,3219739),(875,3186967),(876,3252503),(877,3173083187703512612868),(878,30240126828564),(881,224855966539780),(882,3350811),(887,3318049),(888,3350817),(890,3219749),(891,3252517),(893,3350821),(894,3186983),(896,3252519),(897,255045269358156281734655688708),(898,3350823),(899,216057927548972),(900,213861052039244),(901,217707194990636),(902,216060075294796),(903,222105241501740),(904,224854020571180),(907,3285297),(908,3350833),(909,220458121805900),(914,3350845),(918,3350847),(919,6912958551),(920,3187015),(922,3252551),(923,9445872510600199241907),(925,222657145061452),(926,218259904036963),(927,217709342736460),(928,224307217989731),(929,216060880781411),(930,9445872497403442266260),(934,53331683287072),(935,3318109),(940,3318111),(941,756685010740740136),(943,1026900988382969956),(944,1134987379439861884),(945,1080944183911415920),(946,963850593599782998),(948,819735405523927094),(949,108312969494662),(954,1035908187637710950),(957,1008886589873487968),(958,810728206269186100),(959,486444288650321940),(961,9003042556542897651821),(965,604183958513249628683049336892),(970,200664764760108),(978,26391030841361),(983,25993897608793307228454916),(987,59928753053766),(989,1153060607592603709),(991,33853944789827131569438781),(993,454900949786730537),(994,9150553421901131186296),(997,614083549412826601206813065336),(1000,18135842856281024290144260),(1006,18135842856281025699545094),(1011,68726724976693),(1016,1117012568181407864),(1021,67627347927078),(1025,8560329705973257527462),(1030,62129319952422),(1034,1040457421293019305),(1035,77380144857964065217847501),(1036,633901773896676373164203933900),(1037,32989040254996),(1038,218256749289476),(1039,1787980734951243780),(1040,1116972980930379896),(1041,1080990366486618164),(1045,558479892791279660),(1051,1787963140617945092),(1056,563017031214809165),(1060,6375989316),(1064,33853465129440271045066768),(1065,1116994974048518160),(1066,9039976579837755703462),(1070,56631157776466),(1071,8389378110),(1072,6308945942),(1073,95118830026900),(1074,68726725247044),(1075,126457663250575),(1076,6308913214),(1077,4026982453),(1078,56631157776406),(1079,3557031958),(1080,131401304367238),(1081,1071984270166614182),(1082,67077793439806),(1083,56631426015279),(1084,70730462401132714161070230),(1085,51682885484599),(1086,34088551882774),(1087,6174728212),(1088,846776246419480716),(1089,141303955292256),(1090,9445872512251077689564),(1091,1053947327709200543),(1092,60480052568134),(1093,192970331111500),(1094,55531511775268),(1095,9335137996365948010692),(1096,8389509214),(1097,60479448473622),(1098,1153060609606779061),(1099,8389509182),(1100,30240126607365),(1101,309517654139239919536151314476),(1102,9445872508951536042172),(1103,62129319837744),(1104,3320765255823988736044),(1105,9445872513900343959613),(1106,9076901584935490994326),(1107,55529901023268),(1108,5192923329947815094563755007525026),(1109,62129319952446),(1110,9445872508950931939516),(1111,1153060609002676412),(1112,9076770979995400429718),(1113,1153060607593250925),(1114,6510305342),(1115,6308741171),(1116,9335052421375286984858),(1117,1013432526134640680),(1118,37387422310420),(1119,1153060609606820021),(1120,1153060608667254963),(1121,8389492796),(1122,53332153090118),(1123,45633759518740),(1124,55531511652393),(1125,33854018585810625662386222),(1126,13221101638),(1127,6678185280975652962345),(1128,139102919516319),(1129,5111771407403575510474127448834244),(1130,310770916827136005),(1131,32989040255012),(1132,1476550664),(1133,6778749010),(1134,30238717313031),(1135,77380587498732848476881044),(1136,9335097462319832735908),(1137,463901001477644326),(1138,34088551882790),(1139,454917442998018089),(1140,59380406648900),(1141,74357940935341591244529847),(1142,62129655570512),(1143,8389492828),(1144,62128917299292),(1145,6644334612),(1146,76473634987712128990462130),(1147,77380440041904638860722390),(1148,13691822217),(1149,55530034888709),(1150,508950742452011053),(1151,68727060865084),(1152,6308945990),(1153,62128917282848),(1154,138555176222774),(1155,62128917102600),(1156,62128917102633),(1157,5369282601),(1158,53332152991799),(1159,9076798001593164652694),(1160,27203708975711765798461486),(1161,62128917299217),(1162,6778748948),(1163,130300517498972),(1164,604184865318429912086009036892),(1165,1026920776773058580),(1166,6778748981),(1167,9187541525778134745284),(1168,1765445692438265902),(1169,50581091942420),(1170,1787958190533656582),(1171,140750106255527),(1172,68726725246996),(1173,6778568712),(1174,136900472373288),(1175,4698177577),(1176,999903583431549078),(1177,22542136033297),(1178,67103352950434537419497510),(1179,125356405727284),(1180,56631627382820),(1181,8892402627796626964589),(1182,125356539945014),(1183,563017029805252677),(1184,8634116660276118233255),(1185,77682671415708311308050484),(1186,12818792558),(1187,990895284665180300),(1188,3691421732),(1189,67627213692996),(1190,1053946228801650850),(1191,68725651431484),(1192,68725986852924),(1193,6778650694),(1194,9261364506677514371220),(1195,67076719501344),(1196,3557179428),(1197,8707709976289488437393),(1198,67404108413587084887031944),(1199,423373002743554056),(1200,11275468809),(1201,140754468331687),(1202,47834259308599),(1203,9335097462319832473764),(1204,53331817504836),(1205,27203708975712865310130222),(1206,138555176222760),(1207,6174728245),(1208,68725987008565),(1209,131957302001805),(1210,436901396495892484),(1211,73753035317191154129739940),(1212,9224227824150620070042),(1213,136903559659574),(1214,8191210145025285537832),(1215,2751725590),(1216,563017031214735452),(1217,29139205685253),(1218,1157562005646606390),(1219,936845491127328910),(1220,563000534983155732),(1221,8892267487367984693388),(1222,55528894308390),(1223,963862685744357416),(1224,72543814246061062355009672),(1225,990912327162519700),(1226,83016819294246),(1227,9194569798),(1228,563017031214342189),(1229,113260906021007),(1230,128655545450658),(1231,9003056068993060806820),(1232,62129655119889),(1233,9445818464106941358256),(1234,3221561382),(1235,1040454673789214919),(1236,495452589698629654),(1237,7583875089),(1238,67077793439838),(1239,1121523316177813670),(1240,9076811514592278274246),(1241,999917878962077719),(1242,47831507435527),(1243,123615875158386219050745860),(1244,9003074083391569952837),(1245,77380587570812985120686244),(1246,4095641104608263618604),(1247,56631157776422),(1248,8781695141208258961583),(1249,62129655570480),(1250,67627347927110),(1251,50583038468167),(1252,9445746394417134698655),(1253,9445818456959042117839),(1254,1153045214162190541),(1255,1153045214363582679),(1256,563017031214735420),(1257,9076870067985173766183),(1258,563012082606833700),(1259,62126970511368),(1260,62126970707985),(1261,8389361724),(1262,9445872513900345041084),(1263,9224227824150620029087),(1264,9076843046387410583663),(1265,77380587633871627650638012),(1266,139104999973045),(1267,68727060881502),(1268,5030646720749273548753976197185702),(1269,73753035317191151377784965),(1270,13221101576),(1271,8781690634858913120422),(1272,9445872500154570481852),(1273,8892371100950437871782),(1274,73752924623199418436657316),(1275,43985028849681),(1276,8191210148874180280465),(1277,141302009331852),(1278,508966138433806377),(1279,8191210148874717225110),(1280,990895283188695173),(1281,56631627399206),(1282,76473561092628545058742366),(1283,71939277558301698171330705),(1284,8855464055267173736489),(1285,9076870068535266418886),(1286,9261364533069014925476),(1287,22541464928263),(1288,138553766936645),(1289,125355601207437),(1290,3556950024),(1291,62125158727697),(1292,16040017982),(1293,1130530513351917630),(1294,604171565363247440832281976853),(1295,8412706192894945697940),(1296,373841655125557252),(1297,62128917086216),(1298,62128917086249),(1299,138550612820022),(1300,31131979875570177766735876),(1301,1053944579265675409),(1302,30830929201458765682499590),(1303,140750106263615),(1304,508963389520142377),(1305,279253416822448149),(1306,1837530776884428881),(1307,9999892548),(1308,33899026021659107245107911783481376808),(1309,549493036850651186),(1310,74356870862035935812698271),(1311,508967237811044429),(1312,9261373529272213880982),(1313,1747430194417139756),(1314,633901773306137335985597571217),(1315,495452590638030889),(1316,9224227824150620053663),(1317,6510305312),(1318,454893802491289620),(1319,14610325770565971460142),(1320,563009333827764284),(1321,1153054008510218415),(1322,74962477623119650682978454),(1323,30239321489415),(1324,9445872510600199241915),(1325,549493036112371767),(1326,14905518706793661481010),(1327,8191322747111201710215),(1328,67076719501374),(1329,136351589531702),(1330,1153054008510218385),(1331,3221561380),(1332,37480722248671019093557292),(1333,59929558360084),(1334,6174760980),(1335,16040018014),(1336,7382483003),(1337,9150589481488032718968),(1338,807167736395659412763515887655),(1339,8187682863),(1340,4161200147),(1341,563012082607079492),(1342,626471412470813042770552012880),(1343,3691388975),(1344,143617668984422448746939432964),(1345,4612140933121606918180),(1346,6778650665),(1347,130299712094288),(1348,247725470047715335),(1349,1432212305697226798),(1350,792728651904958600),(1351,8892262985418564313228),(1352,68725651243067),(1353,3320765255821505380356),(1354,6308634671),(1355,8892371093253319286929),(1356,1837520880809992268),(1357,7248584796),(1358,184668476852469765),(1359,37480832969667857997201452),(1360,936845489248256133),(1361,6778749019),(1362,1837521980321570894),(1363,13355319304),(1364,1026940575633997924),(1365,4132331908230449299472),(1366,6376087620),(1367,53331481591816),(1368,50583038468173),(1369,15053047628335000698926),(1370,76473450268042321884119185),(1371,56631425687559),(1372,30239858483222),(1373,549493036112388155),(1374,9445872508951535780027),(1375,222657614962764),(1376,8389435469),(1377,2751725573),(1378,59380540940324),(1379,68725785616455),(1380,56631426277455),(1381,217709812637772),(1382,59380540940356),(1383,1157525168114761782),(1384,55531578957860),(1385,1080987069898653895),(1386,1085496165540438178),(1387,6510329873),(1388,609136625549340423124380074134),(1389,1135007168165814326),(1390,563012082607071300),(1391,68726725247067),(1392,986391683158671500),(1393,42041825443638678169279933591151755396),(1394,609136625549358428175966994566),(1395,9335151479123860553876),(1396,69823657410009289765077124),(1397,990904630581035153),(1398,7674638264415529607308),(1399,6493970066010503446663),(1400,981902380201853007),(1401,131957436063918),(1402,15053002578593220976646),(1403,53331616104480),(1404,15089670863666976956420),(1405,68726255534157),(1406,14646949005897947717636),(1407,9076798002144061571143),(1408,463901001544548359),(1409,255033179546539802133392408580),(1410,56631426162767),(1411,13356277840),(1412,1787959290783498244),(1413,6778748933),(1414,67102983763327300746215558),(1415,9445872513900143747292),(1416,1008923975550230568),(1417,130298906689604),(1418,131404995559591),(1419,62128917299232),(1420,508966138030718993),(1421,122602056810576),(1422,1134999471584419880),(1423,4563894325),(1424,73753367372096930460377261),(1425,9003074085041173471396),(1426,1121526065091354820),(1427,815243901531111464),(1428,97314363261036),(1429,1121527164602982497),(1430,6174687285),(1431,62128715882575),(1432,37480832969667857997201445),(1433,3468393257657849970692),(1434,161084493905996),(1435,6778798116),(1436,7583858705),(1437,59380406452244),(1438,6376087572),(1439,9224493560170953719986),(1440,1121520017173348568),(1441,62127776325680),(1442,9445818456959444811921),(1443,9335137992517187502225),(1444,8191295734861366812822),(1445,633893310382795283698187231382),(1446,8523368657784919343254),(1447,1067452079008948356),(1448,140754468831452),(1449,76473782561666368001384636),(1450,9445746397715736682641),(1451,9076770979996205965462),(1452,9445854496202428293336),(1453,549493036112338997),(1454,9445854496203099398360),(1455,9076798002144061571207),(1456,8191327264457945768071),(1457,74357461301979076927676551),(1458,9187577559523157352663),(1459,76473561187228334476247204),(1460,9076770979996205637767),(1461,2147663889),(1462,74357129229057803783684231),(1463,1139534415682830552),(1464,68727060881470),(1465,9445818464655153545404),(1466,9445818463007429755049),(1467,138554573168781),(1468,9003056070092773687460),(1469,1139534415481462938),(1470,9445872513900143747260),(1471,5369266217),(1472,1013431976446263501),(1473,62129789337617),(1474,1135039063399170237),(1475,9224385468831423414426),(1476,9076798003793396162695),(1477,936861434247258248),(1478,1085480221950484616),(1479,9187519006123548745790),(1480,1062977070777794597),(1481,62129789599789),(1482,9076798003793396162710),(1483,9335137994716412084412),(1484,7932955736241568268438),(1485,810740302977540228),(1486,423386197419933718),(1487,131957436039345),(1488,71939646596776409689276550),(1489,1837528577726980174),(1490,3320765255824324354092),(1491,604186074354943536044875022504),(1492,112713163833498),(1493,88859848212345678522023942),(1494,29319882625419318772744236),(1495,436900846270726167),(1496,139104396083420),(1497,30829305680793252013326340),(1498,5192923331761572821935160869372066),(1499,571993285661066193087746924678),(1500,1153060609606975724),(1501,140754468831459),(1502,391858251249369095),(1503,14832083004),(1504,22542136016913),(1505,6778667028),(1506,9335097462319832539309),(1507,140750240579633),(1508,8855513637750068994198),(1509,15906414724),(1510,122603734704231),(1511,68726859505751),(1512,901258132033129809412350246956),(1513,9076798001593970114583),(1514,71939646596776409890603142),(1515,67076786708530),(1516,131406002446470),(1517,609136625549358436973200851078),(1518,8707908163811694420101),(1519,53332488675408),(1520,1153045214430691535),(1521,53882177339442),(1522,8191178623676788686990),(1523,563003283762225172),(1524,77380144848956866029813934),(1525,13691822245),(1526,9335174030110970650812),(1527,16980517069),(1528,5111776360372363224599643454431387),(1529,56631627259945),(1530,12818817134),(1531,8855504633851362640020),(1532,77380587588826833874288788),(1533,15053092659383337893938),(1534,454892702778163205),(1535,6778749015),(1536,140754468692149),(1537,56631157776439),(1538,1153060606586691772),(1539,14832672933),(1540,6912925715),(1541,222657547345936),(1542,9445849982156836405462),(1543,33539064520742),(1544,47832446959624),(1545,9445872508401713160340),(1546,6644531220),(1547,56630687973398),(1548,62129185644621),(1549,68727664689229),(1550,10773348927599706152964),(1551,131951059804241),(1552,391851654179504150),(1553,110016824881920224040419396),(1554,3542036096222341898256),(1555,37783101318053064498905094),(1556,9335178535360133865660),(1557,1153054010859307213),(1558,283753167957860360),(1559,62127776063527),(1560,441403896880578610),(1561,307043285955912527111399260236),(1562,999917878961823879),(1563,999917878961578119),(1564,8523409190731656716435),(1565,7382720599),(1566,60477300727830),(1567,4027015221),(1568,8634089656273022886021),(1569,53332622811168),(1570,2140029502323630850052),(1571,56631425810439),(1572,9076870067985376010409),(1573,596758434119235748101247860910),(1574,1117024657037074513),(1575,30224768984008543076139012),(1576,62129789739056),(1577,1008926177124515936),(1578,3320765255821304053764),(1579,495452587550883862),(1580,56628540252207),(1581,454892702778335252),(1582,247606143699950350403966746630),(1583,67077793480783),(1584,486444290596642869),(1585,3689794718938540974101),(1586,454896551270432813),(1587,8560329705974398263431),(1588,3320765251973013356548),(1589,62128782958640),(1590,47832917008437),(1591,11073413173),(1592,1153060608667295932),(1593,8389255239),(1594,4990062091780815668180820811907206),(1595,6778707988),(1596,73753182904656193365049541),(1597,9003074085041039229132),(1598,309519165997544756920166334510),(1599,9076870068535266394151),(1600,1071983720276615337),(1601,68725987008574),(1602,68725651497020),(1603,117661570228361),(1604,8191250689517163823239),(1605,9076870068535266394247),(1606,90713736257556),(1607,819750800968704151),(1608,609138438938087858917432672390),(1609,51681207705638),(1610,463904850171043881),(1611,1139548161054703836),(1612,62129319977008),(1613,9076901588234025877654),(1614,454914143456403476),(1615,68727664902221),(1616,3726670192687450497045),(1617,10133872648),(1618,56628540211241),(1619,9445588746429071245332),(1620,463901001746030614),(1621,463901001410486280),(1623,1783478785061609504),(1624,47833453936695),(1625,51682885427238),(1626,1837520880608591948),(1627,9187491977934352736390),(1628,414368553207504933),(1629,6308945975),(1630,10773132750418941878293),(1631,55531914371117),(1632,120958896783493),(1633,31131795439656287464644612),(1634,179771359150084),(1635,161082346160172),(1636,17531343052985563626119172),(1637,8389492827),(1638,34156176249234388490338350),(1639,851249055224209428),(1640,255033179546553315131432206357),(1641,37782658456582604623757316),(1642,563017030409093165),(1643,8389091381),(1644,30238717411347),(1645,8194336144536163051022715021852690),(1647,8194336144536126157534567602749458),(1648,549493036112338963),(1649,14905252968024146075666),(1650,88859811120683203371794438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695513,get4 s2695513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b437f811b19c9 0x11040348ca10d82 0x23ba656c0e501d6 0x19e43404cdd8a5a) (w 0x17545388ce305ca 0x5b453b82690e1e 0x201a33cc1850cca 0xae431a89e509b6)) (q (w 0x338e32382d10646 0x76c26086790249 0x1b8c4db87490ee2 0x1c24386873b0de2) (w 0x110426f84e1073e 0x76e65680e501d6 0x11040ed8cdd08b9 0x289c0edcac1195a))) (q (q (w 0x32b4070817f19c6 0x233c26d82a718ee 0x328463b42f185e2 0x404430844112ca) (w 0x1f6a178c2f10cf3 0x328617888cf85a2 0x29e414b858701a1 0x125c1cf86e50d9a)) (q (w 0x304459e83bd06c2 0x25941f1845f08c2 0x125e08088610882 0x161e35884cd1819) (w 0x1b9626984651622 0x137c5d28cbf19a9 0x12c30a86190592 0x25941f18cd3177a)))) (q (q (q (w 0x39437287ed0882 0x404430849701d6 0x1b943f68ac10cae 0xbc4650810110c2) (w 0x1d2426042f18cae 0x6540fc8298892f 0x1be424a8ce50c3a 0x1ec1b58b330dfe)) (q (w 0x1b8c36086cb0e82 0x11a407f80fb0202 0x198c34f4299877a 0x2f423a4c6930dcb) (w 0x1c2445087670cd2 0xd6c14c4965896e 0xa9c22f846106de 0x2c46430844108d2))) (q (q (w 0x12fc22e83bf11dd 0x3286220885c97a3 0x6540f081f7037d 0x32840dfcce5183a) (w 0x1b0437f86cb0df2 0x2c44075811b054e 0x3fc07d810105e2 0xdbc14c4b1190c2)) (q (w 0xf7c1cf429988d2 0x32b623386e31216 0x125a669c5490c39 0x163224bc70912ca) (w 0x334c44b458d8cee 0x228424b82e505ce 0x5b413482630cca 0xe7c38286f119ca))))) (q (q (q (q (w 0x77c11984fb0882 0x289c24bc4e103c6 0xac56184fb0b1a 0xbc40808cad0046) (w 0xef44da8b11167a 0x1636220845f08c2 0x16344b2c07b0245 0x334e26f8cac8b1b)) (q (w 0x1ac40f18887178d 0x201c0bb817f033e 0xb4467188090f46 0x2f440518315144e) (w 0xbc466984db0882 0x40407580e11622 0x1a2513c58d0236 0x1bec4db86cd183a))) (q (q (w 0x26de10a85f280d3 0x12445bf83b9073d 0x1a423683e308b6 0x110415380eb01ca) (w 0x11741aa8cb4978f 0x1a423683e3178e 0x110415380eb01ca 0x77c60e81e0978f)) (q (w 0x16345138bc697a3 0x2f922c6c2f11622 0x4cc046820f1472 0xae40a68151033e) (w 0x28c14d86490f72 0x11b41c48122944f 0x13ec01181269473 0x1104230845f12ea)))) (q (q (q (w 0x2c46099815e92eb 0x1182467c101119d 0x233c51cc4411472 0x337c1cf48cf8b1a) (w 0xdbc1aa836b0e82 0x11a436582a708b6 0x336c1cf4bc78882 0xdac1cb87410772)) (q (w 0x11a45e3845d06de 0x2f1e36582a70882 0x68c0cf8a270125 0x133419182b902a2) (w 0xed41df88ef0fda 0x1e7c3f0829b0c92 0xf7c65a4a2789a6 0x1f8c22d8a27072a))) (q (q (w 0x2f1c233839301c2 0x141a513c7db01ee 0x136426a83c31562 0x1b8c3618a27195e) (w 0x40407f81190236 0x39407582f10882 0x1b32178c58d119e 0xdc421b44d586e2)) (q (w 0x11b41f180e501d6 0x233c17888610882 0x303226cc355086f 0x12c425f87ed0d62) (w 0x1f8421b84d908ba 0x134c22084650cae 0x263c2c682f110c2 0x11942c682f110c2)))))) (q (q (q (q (q (w 0x10de33e82b285e3 0x20aa26ccac7073d 0x8ec058458d842a 0xa44387825d03c2) (w 0x21c0b684950c3a 0x148467281810982 0xe24093836f070e 0x1b2c0808c770532)) (q (w 0x1bfc37486e30ea2 0x3ec35e86d10d82 0xef443080ff08d2 0x21e220845f08c2) (w 0x21c25b836b1665 0x11a422f8461077a 0x270c24140878882 0x24a11dc58f037e))) (q (q (w 0x2fe41458ad5001a 0x4cc1eb823b0a4a 0xd240a6815104b6 0x1334064831d0446) (w 0xcd43fa88010d62 0x8ee05187a10fde 0xcb224ac4b709b1 0x224442f82e50482)) (q (w 0x2b0424a89db09b3 0x6fc2a688908da3 0x46c11d86d117a2 0x1be404380e101da) (w 0x1b0436586ff0e4e 0x3fc07d81010dc6 0x21e220846910c2 0x1ac40dfc31d0691)))) (q (q (q (w 0x1fd440083350477 0x1632368c7ef0f42 0x1b444ac82b30522 0x1534672458d84b6) (w 0x12543828891119f 0x12560ef844108d2 0x289e44883e51141 0x78c11984950b19)) (q (w 0x11841de802b03be 0x21c075806f08be 0x1104430810101fe 0x32b451c408785e2) (w 0x117c23083bd167a 0x2a6224ac0870882 0x76a2c6c6e309be 0xf8c26f839f06ee))) (q (q (w 0x2004560858d08da 0x119432b86790b0e 0x1fd407284d30882 0x3141cf41db81da) (w 0xdde26f84e10cca 0x76c03485871002 0x125407680e50fea 0x195c178844108ca)) (q (w 0x1b42034c08709a6 0x304459e8001092e 0x117c1de80871586 0xac0f1825b06c2) (w 0xbc422080eb08c2 0x33920edc06900de 0x1c1c1f486ff0a9e 0x77c0f182331142))))) (q (q (q (q (w 0xacc30c8291042a 0x119c0f181db12b2 0x304409183bd0056 0x1bc22f8461167a) (w 0x21c034800101d6 0xd6414c40018882 0x110422f846110c2 0x30cc38288ce80d3)) (q (w 0x29f2043c1df073e 0x1abc3fe808707ca 0x96c19a831d0692 0x13fc3fb81e30c8a) (w 0x1bc56183610056 0x12e425d880100d2 0x117c23084b10966 0x1fbc07f844108d2))) (q (q (w 0x1a643087a10202 0x3ac3618119195d 0x218407d80ff00d2 0x1b8c1b5839e80d3) (w 0x854119882a810f 0xacc0ef81e30522 0xe24043802b12b2 0x118425984b90976)) (q (w 0x11a403480ed08be 0x426d844110c2 0x3b45e1400185e2 0x110400087d900d3) (w 0x169c21c41db85e2 0x1ac428d8be113e2 0x122c064831d014e 0x12dc374816d0fda)))) (q (q (q (w 0x12c423280870d82 0x1f8407f80fb077a 0x249c16742998fc6 0x1a3c1a486291152) (w 0x125605186450d62 0x224442f8241144d 0x12543f684b7060a 0xacc14682910602)) (q (w 0x49c14c802b12b2 0xcd40ed83890fc6 0x3dc08087db0f3e 0x12c43dc886108d2) (w 0x3b422f8461077a 0x195c17884410fb2 0xb3a0edc0010fc2 0x4c4329875b00ae))) (q (q (w 0xa3430c8bab0fca 0x1b8c00e802b12b2 0x1f6c07f80f70e0a 0x59c54c879f0202) (w 0x1f6c3cf833502c6 0x28e407b810108ce 0xef40ed84d3167a 0x1f64076845f08c2)) (q (w 0x76e17884410002 0x22dc1f2824112d5 0x256430a82910d3e 0x11a408080870056) (w 0x76c4ba84b310c2 0x3b422f8461077a 0x110417880010fb2 0x21e14a870e8003))))))) (q (q (q (q (q (q (w 0x31520edc6fb0e81 0x187214cc35b06d6 0x72c2b142f185d2 0x163600f8a9c892f) (w 0x19e600f802703c5 0x17b2368c6ff19c9 0xe7a467c3dd07ca 0x1a8c1f2896b8cd6)) (q (w 0x85c0f149758d4a 0xa646318be2944f 0x39c220835906aa 0x125432287369533) (w 0x5d61948174892b 0x62414781810a85 0x18604b80608e6f 0x2a7633682e50d45))) (q (q (w 0x12ec1e187250611 0x2b1e39d85209563 0x2f1e132825f0e15 0x2f8e25f84b70e7d) (w 0xec25f2c4cd1065 0x13343da43b18606 0x3bc0c386dc98c7 0x32be30a867e995b)) (q (w 0x26ea65ac057039d 0x169c44e8301191a 0xd541b88298991b 0x334e2d38bb08533) (w 0x2e6a66ac3bf0be5 0xe7a5cdc541006a 0x29a266aca3519aa 0x163c5944cdb877e)))) (q (q (q (w 0x11841de85889653 0x40c0684cdd88be 0x338e0d8855499bf 0x1a5e34b85c514b9) (w 0x297640386ad101d 0x692673c5690a71 0x6bc3664ce98b6a 0x339e2918ce699d7)) (q (w 0x1fe424187fd0c8a 0x28c1074ced8fee 0x221e0518886841f 0xc4a2e0c0a30b81) (w 0x28c4a643138146 0x234e05188d2929b 0x21e24cec0a31339 0x28c00748798146))) (q (q (w 0x29160518a44801f 0x28aa454c0a31151 0x28c00a4a2b8146 0x660518018802b) (w 0x2b52190c0a30641 0x28c5da4ad58146 0x9ee051827a976b 0x2502620c0a31881)) (q (w 0xee41c740a38146 0x33be0e980009283 0xdc6082837108d9 0x296a678c21d0b41) (w 0xb444034a5b8cd2 0x33d6007877c99e7 0x33de11e8239112d 0x2fe2521c6c71485))))) (q (q (q (q (w 0x643b44cf9863a 0x643b04cfb801e 0x6400a877499fb 0xa3c5de4cff801e) (w 0x33d600a8cf4977b 0x19c1ca4d018032 0x65c2d5853c9a07 0xc043c54d058aee)) (q (w 0x341e2c387f48f17 0x342600780190eb5 0x1e82685c0ed0fdd 0x2adc5d54d0d81da) (w 0x2de62b68b789757 0x33f6007801519f9 0x1fd22a5c54b0379 0x3b43fe4d0f81da))) (q (q (w 0x344e07687f69a23 0x3456324819916f1 0x83a68bc1011471 0x5340458d198266) (w 0x64a68dc31302a2 0x14b410d8d1d8de6 0x185401586810d7a 0x3ec58f82af0566)) (q (w 0x347e67780ed01fe 0x83a2a5c54b0c39 0x1182690c33b0672 0xb5c3f74d23877a) (w 0x189c4ef4d2585b6 0x34a604b87869a4f 0x1a42695c32711c9 0x199c24f4d2d844a)))) (q (q (q (w 0x342600a8d089a5f 0x83a67dc01519f5 0x17242f84d31865e 0x34d611c81bc9a67) (w 0x310c37183dd073d 0x46407585051496 0x231426d886109b6 0x34940004c438882)) (q (w 0x34dc08182989a6f 0x310c230845f0966 0x110426d8861118a 0x3ac1b886cc918b) (w 0x3ac26a4c4381ca 0x310c68b44d581ca 0x42208d2506ee 0x341e683880086ef))) (q (q (w 0xb1c34d832b0a95 0xb6c683454b858a 0x195c23284d306ee 0x34921bbc8c50002) (w 0xdde00083771976 0x181a462c3331a61 0x1ff43fb84830aee 0x118400f83929a0f)) (q (w 0xd6c6344d1786b6 0x349638281bc98d3 0x34c607280eb0d99 0x34de07d80ff18d1) (w 0x312269cc5cd0d41 0x2056329881505f6 0x312627384ed1a01 0xddc22080ed08c1)))))) (q (q (q (q (q (w 0x1ab421385169a77 0x3484498820e9a7b 0x35062e685ee9a7f 0x350440786b91819) (w 0xc0c33e870f14ee 0x199451c8d1f060a 0x12c41de85890e76 0xb5c4038d0b165a)) (q (w 0xa9c32b844108ca 0x137c26d84d306ee 0x60008d3b09c2 0x187412082910659) (w 0x30ec4ba87410e52 0xdbc37186c30cd6 0x11041ad83590532 0x34ec1de80ff01f6))) (q (q (w 0x11041bb846910c2 0x61bb896f0002 0x3192394c2190325 0x2e8c30e874118c2) (w 0x8e434d83290e0e 0xb1c16286ff0e0a 0x1104233836f0a96 0xe7a233c4e1051e)) (q (w 0x40c3668c691282 0x33bc233846d1a2e 0xddc0008441177a 0x2081c4e109be) (w 0x31a2081c1031976 0x1174233c4df09c2 0x40c22f80e7177a 0x11b61bb80010882)))) (q (q (q (w 0x117c2368a991201 0x2ef4147810308ba 0x40e00083770882 0x158a1bbcad50691) (w 0xbec2af446d97b6 0x240610e8a428a97 0x136c4304a998482 0x277635489dc977b)) (q (w 0x1e625edc19712cd 0x17642af4c3b80ee 0x319626287f098c3 0x146428a8c2b084e) (w 0x10a421787f099df 0x4de09b820e9a2f 0x145a68fc4ed0fe1 0x34941e14d3b8792))) (q (q (w 0x350e3568b0e9a4b 0x83a4e2c5c51389 0x165429a4d458b6a 0x35262e1855e9a8f) (w 0x35026a5c8e106c9 0x34c41cf4d4194ee 0x14ec01d8bca9a9b 0x6dc2a8403b8a7e)) (q (w 0x165c63e4bcb8b92 0x1314265801898fb 0x7042ef855c9a9f 0x354e21480929aa3) (w 0x1fc26aacc2f1765 0xd944694d57826a 0x356e26685149ab3 0xb6c6aec2df0ffd))))) (q (q (q (q (w 0x132c6324d5f8206 0x13146a78cf498cb 0x83c0518c6099eb 0x34026b0c6310ce2) (w 0x48a6b1c4c30992 0x170c21e4d6580d6 0x35a60d482c69acf 0x22826b5c441182d)) (q (w 0x31da6b6c4bf096e 0x1c445fd4c7781da 0x21ac194832b060a 0x11046b58c7718da) (w 0x4046af828f0cca 0x2fee08182d71022 0x2042295c52b08c1 0x2ef46b7c10105ae))) (q (q (w 0x35ce3ca85a09ae3 0x35d62d2866d0f29 0x35de0b584230a0d 0xb3a6bcc42d06c9) (w 0x10b428d4d7b8676 0x13b43f88c651afb 0x33be3d98cef09ce 0x2fee0818bfb10b5)) (q (w 0x2fea5dec1011779 0x6e46224bfb85be 0x359e1b48d66988b 0x83a6bfc0210725) (w 0x331c0c94d818132 0x1ac426d883a998f 0x36160818bfb1b07 0x11826abcd5702c5)))) (q (q (q (w 0x3ec2208d8798d2 0x36146b788609b13 0x13345da4d6f8206 0x130c26487f0976b) (w 0x362e26685169b0b 0x5426c6c4c30fe1 0x31841074d8f8602 0x348416786390542)) (q (w 0x11946064d918ca6 0x20ec266883b09a6 0x365610c882a9b27 0x364c4304d9785ca) (w 0x2fec16b88110202 0x40c6b881031ade 0x35be07f8d8897f7 0x53a6b8c41f0729))) (q (q (w 0xbec5954d898262 0x366620a85889b27 0xaba6cdc17f0a7d 0x61c39b48a39146) (w 0x228e451887e8e6f 0x58a6cec31d13b9 0xfbc28b4d9f910e 0xd40a443f787ee)) (q (w 0x368e1a9845c9b43 0x203a6d2c41f13ed 0x193c18e880913c6 0x203a4f1c63f0c52) (w 0x201a6d3c8090aea 0x18fc314864f1b3a 0x36a603c89069b3b 0x2b925ffcbff0fed)))))))) (q (q (q (q (q (q (q (w 0x5ac4994bd997b2 0x12c4372868e9267 0x1b9626d8441165a 0x1f6c49e8a25101d) (w 0xb642b5856f1976 0x18fc23284890cc2 0x136c27b86ab05be 0x2f060b58bc09b57)) (q (w 0x1b9618e85c50dc9 0x1aac31f846511ed 0x2fcc6d348f789ee 0x202c3ed86e511ee) (w 0x1aac6d58bbd05be 0x1fba47bc2d90c7e 0x136c16e87f91806 0x36ac47b82d91807))) (q (q (w 0x369e5e1880891ef 0x36ae07684411976 0x2c9429d84c917d5 0x2fae29185a70aca) (w 0x3b46d6c10112c9 0x3b42208da71b5f 0x11942448beb1b63 0x2fae2b782a70c7e)) (q (w 0x148c2d386051291 0x2fac3ed8c770fc6 0x1aac31f856f0cc2 0x78c3808bc68c0b) (w 0x15144ac829119ca 0x1ec43080ff1976 0x36ce1a9846097d7 0x203c5f5817f0a7e)))) (q (q (q (w 0x11046d585231976 0x181631f860501da 0x137c03d8d6f1429 0x1816076860509c2) (w 0x1816302856b1b61 0xca41958219198d 0x2854636894900e2 0x1f6c080886b18ee)) (q (w 0x3282302c2d90c0a 0x3fc07d839308ce 0x202c1b7807b182e 0x3fe30284411b5e) (w 0x1f6c5f5c101182d 0x181422080ff0fca 0xb743fa40ff85b2 0x83c4938c608c0b))) (q (q (w 0x18c43388bf9045a 0xc744ee84cd0192 0x18fc16e865f0f7a 0x304a63bc0e10d56) (w 0x18fc63b86610ade 0xd22609c0e10d56 0x249c2af824b04aa 0x32433885b5041e)) (q (w 0xb743de831d13ba 0x18fc609856b0a46 0x36b43f74c138d56 0x1fba609cc1305ba) (w 0x110416e87f917d6 0x24b407f86051826 0xb7c47b82d901fe 0x1816372880e81ff))))) (q (q (q (q (w 0x18142f18bc313c5 0x11040768bbd1016 0x193c32586ab0c7e 0x192c601460581fe) (w 0x181630280ff0c9e 0x181407f8daf1b39 0x1f6c14788a28dcb 0xb7c31f80ed0dca)) (q (w 0x3fc32786290d56 0xc7431f89dc8c9f 0x18a416e87f50dcb 0x3fe327860501fe) (w 0x181616e82d90fdd 0x193e15987bb0efd 0x6923ddca1312a9 0x277c56a48a3844a))) (q (q (w 0x221c3d948f78692 0x255604e820e925b 0x191429c8ce90a7d 0x278e02d856293bb) (w 0x2d9a509c3130691 0x1f544964b678c8a 0x2fae5fd87ea925b 0xa8417f81330f65)) (q (w 0x1f5419f8ad50ce2 0x4cc338897885ff 0x136c48987b310a6 0x300e2a5856292f3) (w 0x2fee3f580ff17f5 0xb82524c3311491 0x215a17fc1d305fe 0xcd41a482ff12f2)))) (q (q (q (w 0xbfe0e982e10f66 0x21aa4bcc6451089 0x2d2a609c9490e52 0x363424a4b4b89da) (w 0x20ec5a587d513e2 0x218407b831d05fe 0xcd442284650916 0x11045e18daf1022)) (q (w 0x3fc3ff80ed0f66 0x1454258887e85ff 0x122c26984db1076 0x1ffc07682ff08ca) (w 0x40c07f8bfb01fe 0x288c1f68d3685ff 0x21fc259807b10c2 0x215c41d80ed17d6))) (q (q (w 0x1abc07f87ff1b06 0xbfe08182ff0d62 0x134c26d85871075 0x161e07f84651976) (w 0x298a5f5cabd15a9 0x40c07f82ff0b0e 0xbfe263868e81ff 0x1fc22c3c5af041d)) (q (w 0x5340a881350122 0x188409d84ae97f7 0x87c3074c778c4a 0x14ea650cba70a76) (w 0x1a4a674cba7043e 0x359a69bc66f098e 0x6a421e4d678352 0x15d45f64d6f8b86)))))) (q (q (q (q (q (w 0x360e690816697db 0x2c8a6c6c66f1a11 0x103c2824b238ad2 0x35163388d44881f) (w 0x1a426cec00917b1 0x3516189868f1a8a 0xc4c10785b90d21 0x35ee0e38d7a9b57)) (q (w 0x340bb8d4b13b9 0x36c61b289dc9a97 0x34b44b34db58012 0x1b448349678b6a) (w 0x36de2668d449a5b 0x35ea6dcc1810559 0x12ac2294d7b8ca6 0x1b40f044ab81ba))) (q (q (w 0x27412b8c909b77 0x19045ac409d8142 0x1e329800696b3 0x33b256cc65115b1) (w 0xa5c66f4c918cee 0x33b63228d4499bf 0x2726a2c6451b6d 0x6dc471409d849e)) (q (w 0x337e2248cde91c7 0x1a426dbc413153d 0xfbc2ae4dbd8a6e 0x1a4433885869b7f) (w 0xb3a2c3c3130d1e 0x347a6e0c6290c6a 0x8742f74d1f89ce 0x34844fc8d3e9b87)))) (q (q (q (w 0x34860c382b093f3 0x145a50fca1f11bd 0x287a6a9c1511aa6 0x30a250fc323099a) (w 0x191c5fb81510f76 0x287c3568323099a 0x287e2168d1e8f77 0xd92614c6a716b9)) (q (w 0x8945d34d1f878a 0x12ba112c5231646 0x29641074dc5827e 0x114252cc6470646) (w 0x188c3474dc78032 0x6243274dc98c62 0x372e14982b08c9f 0x203a6e6c66f1031))) (q (q (w 0xb644034dcf85b2 0x374e16c87da9ba3 0x22a20dfc28b037d 0x161a6eac34904ea) (w 0x59a529c31d14a6 0x37662768dd78136 0x376e10d82130be5 0x229a6eec247041d)) (q (w 0xd760c78bfd06ba 0x11ac24e86d5025d 0x229e15082ce8dab 0x1bfa6efc291055d) (w 0x6f42248cdf0daa 0x1ac03882e51766 0xb1c608881b0472 0x1b56080828f18da))))) (q (q (q (q (w 0x224a224c4491765 0x30464868b9d1ace 0x11222a5c54b135d 0x21ec5ce846b0656) (w 0x40460844498202 0x34640b2487b89b6 0x30461f983f104b2 0x183266fc04b08dd)) (q (w 0x17f44394d198516 0xf9452748739182 0x207e2378893103e 0x21a2368c6c10da1) (w 0x207c449846b0482 0x2e7466f8448903f 0x261c44344498202 0x4f43be48c1867e))) (q (q (w 0x337e2108d02949f 0x340e26f844708d5 0x378619581ab11c9 0x1a5a082c1051511) (w 0x1c445594a898d96 0x26e62c789b89567 0x182a6f1c6451645 0x15a41124de587e2)) (q (w 0x185c23442258b4e 0x37a616c87a29bcf 0x6c41b781011841 0x193c0708cf89843) (w 0xdfc2b34deb9086 0xad21bfc5dd0392 0x2c3c44e85650c62 0x1e1215ac5750b4e)))) (q (q (q (w 0xe841b24ded817a 0x94400485df13ba 0x192c4d7855d15ca 0x1c3a4eec5230ad6) (w 0x8f44504def8652 0xc6c18b8ba69be3 0x169c587889d0c62 0x88e11185bc9be7)) (q (w 0x26b24f6c41d13d9 0x2172545c8ab1516 0x28ba6fac9ad0c26 0x6c44064a2f84b6) (w 0x37e60d88c569bef 0x37e26fdca2f0d41 0x9042ea4df98b8a 0x148c2c14dfd8d3e))) (q (q (w 0x163c0bf85410a7a 0x27dc2f981e306a6 0x1fa24fbc26900f2 0x1abc5ba4dff8d5e) (w 0x286050825896eb 0x38061e483c50a71 0xdbc4974e03886a 0x37ae6f587fc9c0b)) (q (w 0x270a703c2db0f79 0x1c447d4e098426 0xdbc604870291f7 0x382e16b88068e07) (w 0x32c4436869d1351 0x1c41c949a98202 0x383626d8df49963 0x1ffa707c2d91015))))))) (q (q (q (q (q (q (w 0x1b1c3894e118c0a 0x2b761ac8adc9c27 0x2cda70ac4a509a1 0x169c0644b378312) (w 0x38662eb8a0a9c2f 0x11ea70dc6b90a2d 0x12c45a04e1d8c4a 0x388621f84849c3f)) (q (w 0x1fe2463c8c708bd 0x6ac5404b8f971e 0x13b45a485129503 0x2c141ef8de69693) (w 0x120427883849bcf 0x20741634e2388fe 0x38c0748e259502 0x18846934e27851e))) (q (q (w 0x157402f81cc9a4f 0xd6c2304e298abe 0x38b626185149c57 0x16f2717cb5f0709) (w 0x29405c4e318c8a 0x1c414787ae9c67 0x48409382af0082 0x24dc59d87f68f5f)) (q (w 0xcec4ff82ce9c6b 0x5ec0be863c8677 0x16bc18d869093ff 0x2645158a128637) (w 0x21c44398b989c6f 0xe1471b84391336 0x44c0b3848500b2 0xe941d5813f066a)))) (q (q (q (w 0xd22439c44d0caa 0x38de56a85af118a 0xb419980091c65 0x16f40458a2b01ea) (w 0x38dc21c8bf70446 0x32409d868f0c8a 0xeac4398139063a 0x2dec3378895074a)) (q (w 0x139426186b10a2e 0x5445a380928273 0x3d4322831d17f2 0x80c00b800d13fe) (w 0x130c44a83a50272 0x139422686550cde 0x3fc3f941398d62 0x21ce07f882e8667))) (q (q (w 0xb5c076877f0fbd 0xccc2c780ff104e 0xc743478645112a 0x4e4064866f0986) (w 0x163c06441398d62 0x2fde2748d3c93ff 0x182a719c3591599 0xb443f94e3787f2)) (q (w 0x2e9a71cc0ff01da 0x48a71dc53b044e 0x12543c680f700ea 0x2314266831d1baa) (w 0x1dfc41386450b6a 0x163c3f987df0f8e 0x3fc71c82d10192 0x27a23bfc6b105ae))))) (q (q (q (q (w 0x1eca4f4c3690b86 0x29dc0f04e3989d6 0x38fe27585169c7b 0x1a44230858f0d9d) (w 0x1f8c1ac8b1f0602 0x28244d04e418fb2 0x145c6f584290f22 0x282635884e91a7a)) (q (w 0x2e7c2ae89c3107d 0x145c1a4847504b6 0x27c46f58585118a 0x2aa445785b90792) (w 0x195409c87cd1412 0x163c18e8dc905b2 0x13341688e410192 0x22be35882d70efe))) (q (q (w 0x3904457864f1c69 0xb5c26682d10d62 0x3402327c0c90b1e 0x2fe41eb8bf701da) (w 0x32432780e102a2 0x1ac426682d1063a 0x502327c77f0272 0x3d424a814d0226)) (q (w 0xecc00c800f118a 0x16cc168877f0272 0x1a3c33880c90b6a 0x125632286b1063a) (w 0x53c0a680330125 0xfbc24281130282 0x125427485170852 0x16cc2da86330ce2)))) (q (q (q (w 0x1ac418e80c90d1e 0x19143bf86550272 0x1142019c4cd0c9e 0x3fc057413989d6) (w 0xfbc00a83848283 0x193e18e89f0892b 0x22123bfc4e916a9 0x139471648858c3e)) (q (w 0x231630f8e1c915f 0x2902504c4eb1ab5 0x22943454a418c52 0x452442ca41110a) (w 0x129c27a48a58012 0x1a9227ac47d0902 0x2fde26e8b558b96 0x66c29f803103e9))) (q (q (w 0x148c2b5855c8063 0xc146dc4bf98c96 0x35862b88d609b73 0x28826f5c2191141) (w 0x118c22f80410046 0x11ea70ec121024e 0x11ea716c62f0c76 0x2012720c34d069e)) (q (w 0x10844fb4e4381fe 0x1c443b785a493ef 0x28fe20c8a3e8b4b 0x2282722c56b0a7d) (w 0x2dfc3ec4e4795f6 0x185c5e14e49926e 0x5f42b14b37966e 0x2d3c48f4e4b82f2)))))) (q (q (q (q (q (w 0x2d3e2ba86410a7e 0x772726c4c50765 0x393e0c28ac5042e 0x27ba728c5c50ee9) (w 0x26ba4f7c17d02f2 0x364e10481791b26 0x378a2a5c56b0a95 0x10bc5c04de38b4e)) (q (w 0x39362658e4c9703 0x5f40bc801308d9 0x25061de894088db 0x21b2445c88b09c5) (w 0xdb41c74e538582 0x11341d94b05960a 0x19142d385409cab 0x228272bc17d02ee))) (q (q (w 0x39c4924e5987c6 0x6e41b98554924b 0x39c222845e9cb7 0x110c43b88a09cbb) (w 0x2ac422f4e5f8c2e 0xac417282191cbe 0xe12558c28f1036 0x11ea72fc47d07f6)) (q (w 0x2bfa730c50109a6 0xfbc1c24aff89a6 0x399619a84509cc7 0x267a4a7c94f08bd) (w 0x16fc4cfc17d02ee 0x39545714e678a76 0x194472ac56706f6 0x171426d87cf0eca)))) (q (q (q (w 0x4c00680170b86 0x39a631f817d02f2 0x4c00680171ca9 0x114272ac17d02f2) (w 0x5c5cc8e6b8226 0x5e4009800d02f6 0x39be08187c69cdb 0x4c00b800d1042)) (q (w 0x1da47328e6d05b2 0x3996009800d002e 0x399a736c2df0f71 0x399e0be81770406) (w 0x3992738c1031041 0x23342a04e739976 0x27bc466c5b306d2 0x170c3e786511caa))) (q (q (w 0x191418e8a7d0b8a 0x140425884bb0fae 0x1d9420e817d02ee 0x4c00b800d1ce6) (w 0x170c4f787ce9ceb 0x239253eca7d0b8a 0x1dd40b8854d1562 0x170c1f28567073e)) (q (w 0x5e4009800d002e 0x9aa558c36902fa 0x1c1c308871511ce 0x2a40ba869f14fe) (w 0x2ac42f68c510b2a 0x29f430f86470efa 0x1f5c1b48045063a 0x254c25c84b31446))))) (q (q (q (q (w 0x39cc3b2835915ba 0x1d7c28084b1162e 0x4c00680171cea 0x9aa53ec41d1cca) (w 0xc044354ab19c26 0x1aac18e8c049c27 0x39ce610875a980b 0x333273ac32914e1)) (q (w 0x1a842f683290656 0x39e60768b369cef 0x111460c801f18a9 0x21240a188db122a) (w 0xe5c4a9804514fa 0x3400b875f06b2 0x2c2260cc41d0026 0x12e439f80711526))) (q (q (w 0xe5c0228c1909f6 0xd640a189531092 0x4c00680170ebe 0x306653e8e65083a) (w 0x39b262ac6971865 0x233472a4e6d80f6 0x1f3c32888cd8ace 0x137461985c30b8a)) (q (w 0x1f5c07f86450eca 0x5c24884b90976 0x5e40bb8013001a 0x149453e841d02fa) (w 0x5dc4664e7b9832 0x3944322817d02f2 0x149420e8c330b86 0x5c00687651832)))) (q (q (q (w 0x118a466c7d70026 0x40c4668355023e 0x137420e8e7b0a0e 0x30ca466ca7d09ae) (w 0x171408f85ed14d6 0x2334328877509ba 0x30642928a7d09ae 0x1d9420e8e7b0a0e)) (q (w 0x4c00b800d0206 0xca41958c7c919b 0x2dc426b84dd11de 0x3400b86510eea) (w 0x31a41c74a6b8026 0x1d6c1b4844500da 0x157c2b6856714b6 0x1f3c39e85c318fa))) (q (q (w 0x2e945b886a11a72 0x19942cc85970e7e 0x4c006801711de 0x39f6292817d02f2) (w 0x21961aa859710c9 0x39f273fc4dd14f9 0x23345358e7f09ae 0x5c41081030eca)) (q (w 0x399420e8013001a 0x233673d8c1914fa 0x2332535c07b0eb5 0x15e473948cd9cda) (w 0x19046c98e670eea 0x39c4009800d002e 0x3400b85e301fe 0x364e60c8e650026))))))))) (q (q (q (q (q (q (q (q (w 0x163c2a0848d1189 0x5f40bb84bb11de 0x1d9460c84d309ee 0xda41cb83531b26) (w 0x5c00688cd072a 0x39b653e841d0026 0x160c0e98c131c0d 0x30cc37b85c313de)) (q (w 0x191426b853f0e7e 0xda41f18e6d0fae 0xe541a9835506b6 0x5f40bb85e3072e) (w 0x149453e8e65083a 0x364c3b288cd1832 0x27be0098017001a 0x344f78c0506c9))) (q (q (w 0x364e20e85ec980b 0x15042d98e690b1e 0x19040bb8c0514fa 0x29f660c89ef02fa) (w 0x5c3ba858f11d9 0x1502602c013001a 0x399c2b58c0513da 0x23344f7864114fa)) (q (w 0x5f40bb85e31832 0x2b9c3de48cd883a 0x5dc0bd80e101da 0x27b432387bc93db) (w 0x12d456f49ed81da 0x29f625d892893df 0x1d6a56fc2191749 0xb7c3be8ae79cf2)))) (q (q (q (w 0x3400b875f05ba 0x13243454c058026 0xe141d98a410b66 0x5c27584e9022a) (w 0x2722345c8af0026 0x11fc23d81151cc6 0x306431986e49833 0x1d9432f86590d16)) (q (w 0xb7407f82df1a96 0x1f2435b817d0066 0x346028641119a 0x117a32cc0170026) (w 0x193460c843f1c3e 0x1df407682d9090e 0x23343e486b705ba 0x4e4009800d002e))) (q (q (w 0x4c00688cd0f92 0xb643b4468b802e 0x1a2c3e38c210dcb 0x196473385790eb6) (w 0x178c60286410eea 0x15e600b8013001a 0x2d64236837b196d 0x15e4325856b135e)) (q (w 0x5e400986b7180a 0x152a236c8cd0f92 0xf1c28a454b8c96 0xf441e280c28af3) (w 0xf24061465986ca 0x19642a085bf16ee 0x1a2e2c788ee8cb3 0x59c05bc0b70a2d))))) (q (q (q (q (w 0xd1c07b879d09d6 0x19642588123067e 0x1d6c041894f00f6 0x192415c82db01c2) (w 0x80c2f188ff0f9a 0x19dc0be817702f6 0x3446687c9062a 0x1d6a4a7c0170026)) (q (w 0x1f3432482db13ee 0x178c4a7801b11fe 0x4c00b800d08da 0x59c72680b6929f) (w 0xd1c3ce84eb1bb2 0x48c32c80f7067e 0x20c4fb807b0036 0x80c2f182db0eb6))) (q (q (w 0x19dc46687c902fa 0x5dc0bd82b901c2 0x11b44a783010c92 0x6e0098017001a) (w 0x1864657845b14f5 0x116c47740b78b22 0x285c56f885e8407 0x1ba43a9816d09c6)) (q (w 0x19664668c5f0e1a 0x19ec32d8ac108ca 0x29ee2c88929096e 0x19645f18a570d85) (w 0x5cc33d84b718be 0x1da453d80eb01ca 0x2b0416d82d10eb6 0x5c3af859108ca)))) (q (q (q (w 0x253c00d8013001a 0xf241f78ae28037 0x1e742758517090a 0x18cc03d812301ee) (w 0x2794064875b0c52 0x3400b82db0d62 0x196632384cd0026 0x196233dc42f0185)) (q (w 0x1f2400d87d713da 0x11b44108e6f119a 0x6e0098017001a 0x5c006846d1ce1) (w 0xfdc1c1446d8026 0x196662f822a87ef 0x6c3be85911302 0x19940098017001a))) (q (q (w 0x196633e8658929f 0x5c006801b0efa 0x48a53dc6650026 0x150c07e82c70086) (w 0x117c23184450056 0x3b4181894f14f6 0x2664147886b1292 0x3400d877d0cca)) (q (w 0x14ba2a1c013002e 0x118c30b84b11166 0x3b41ac8bc30602 0x4c006877d10d6) (w 0x13241b248b3802e 0x253e32286910a82 0x18a42f68e551ca1 0x145c347840515e6)))))) (q (q (q (q (q (w 0x253c2c785b3099a 0x5f40bb886b0602 0x19143ce84eb0412 0x11b43b288b30f9a) (w 0x4c00b800d0efa 0x178c46687c90036 0x1f242a187d70d62 0x363c340401b919a)) (q (w 0xb3a104c58f16ee 0x150e32a8113066a 0x6c3e4c76908a2 0x11b43b2817902f6) (w 0x6e0098017001a 0x11ea236c11313f1 0x1dd2459c64d090e 0x170c2e281a90ace))) (q (q (w 0x44c3b48c3d0592 0xd341a8848501ee 0x1dd2466c01b069e 0x11444668b710ca2) (w 0x27e625b8682929f 0x2282432c4bf10c9 0x184417782170b8e 0x17c44d685ed0472)) (q (w 0x9aa53dc5c5101a 0x1c545d181d31aee 0x14e438387110b06 0x17b4554858f042e) (w 0x178c20e8c511cee 0xea41a583af06a2 0x1dd42e2801b0746 0xca430f84dd09ae)))) (q (q (q (w 0x19543b4869b0656 0x9aa56fc64d0ca2 0x242c1ca8ae380ee 0x2e9438383e30e2a) (w 0x17b42f883c1042e 0x12442e2832b0652 0x1054204888a980b 0x1d6a602c491180a)) (q (w 0x1df46718c1985b6 0x2cf420d80ed070e 0x119420a84091116 0x39407586ca9a97) (w 0x30542e384e29c0f 0x1c3c3ac8e07167a 0x352c2f685f1042e 0x119456f8e5b180a))) (q (q (w 0x1dd42e2832b0652 0x2b7e32a87690ca2 0x305409183890a9d 0xb6c3be438988c6) (w 0x33721c4c38901da 0x352e16d877d01da 0x17b453d83c10a01 0x19ac2e38d4b083a)) (q (w 0x26b43ad86110c26 0x171456f8df713ce 0x195432887690eea 0x35dc26e8ba294f7) (w 0x235440e4adf95ae 0x37e40d8807b16fe 0x1c4438a8adf04d6 0x17b410b870b0e0e))))) (q (q (q (q (w 0x23562e2841d18a2 0x184c33585c71a95 0x30144f389ad0c22 0x3dc6fc875b0712) (w 0x235462984eb090a 0x11941a7834d0b8a 0x6c1d183af0752 0x1144195832914f6)) (q (w 0xd245cf85668713 0x21ac16383010352 0x1ac416d877d051e 0x35442b14ba386a2) (w 0x317c6f58534980b 0x23fc30183591582 0x19942b6875f0b22 0x178c5d18761180a))) (q (q (w 0x6c1d4834d06a2 0x1b040d78bd09747 0x27dc0b686e90dea 0x394075877d0c92) (w 0x1494091812501da 0x1d6c572858500f6 0x13ac24280f71746 0xd341a885e318a6)) (q (w 0xe8c1d783a9069e 0x195c53d83270036 0x114419583290576 0x116c2468e609747) (w 0x31f433f4c0589ee 0x301660281229a97 0xd3407b848d0901 0x301427b801b069e)))) (q (q (q (w 0xd3c1a6841d1446 0x301603d8a7b0036 0x354607682d10ef9 0x37ae07b81390909) (w 0x2e8c3b48d510246 0x1d6c03d8c0518a6 0xd342b5856d1042 0xe8c1d783a9069e)) (q (w 0x177a602ca7b0036 0x35462b1855d04a2 0x387e27588b30b09 0x7741328e27178d) (w 0x143be8189149a 0xca42288e1f18a6 0x71c0e087690eb6 0x11941a783a3075e))) (q (q (w 0x29ec6a88c050ebe 0xd4400d834d0752 0x7320eec1a90bc6 0xea453d8d5103da) (w 0x178c1a8801b069a 0x30142c241dd83ba 0xd341d48a7b1aa2 0x70c2f183510036)) (q (w 0x7760ee82d903ba 0x354460282d90b09 0x6c1a683a914f6 0x2f1e16b85e306a2) (w 0x1c4438a8adf04d5 0x2b7e2f682170e0e 0x74c5d1841d18a2 0x159c2ef82310b86))))))) (q (q (q (q (q (q (w 0xea453d832903ba 0x178c1a8801b069a 0x20841708bc70ed2 0x2b9a5e3cbc7054e) (w 0x30143af8bc70ae6 0xd4453d834d1aa2 0x15ce2f1801b0752 0x1074628832915bd)) (q (w 0x143ad82d30ed2 0x177c11885c308ca 0x7742b9877d0ace 0xd441a68d51180a) (w 0x6c1d48a7b0bc6 0xb4c5d1876883bb 0x15cc3be82dd1042 0x1df416e858503ba))) (q (q (w 0x178c6a88c050ae6 0x6c1d4834d06a2 0xe243b441dd94f6 0xe2473587688ae7) (w 0xd3444884d3090a 0x171453d801b069e 0x15ca1c4c1dd0eea 0x1d840ee87750066)) (q (w 0x15cc3ba43898712 0xd342428e6b03ba 0x29ee00d8a7b069e 0x1c1c51a82650be1) (w 0xb5c393872d0eb6 0x19ac2e282bb1516 0x8e41778573135a 0x29ec269880d135a)))) (q (q (q (w 0xea41d7838918a6 0x7743ba801b0746 0xbbe03d8a1483bb 0x253a1c4c8cd08a1) (w 0x7743b0885f09a6 0x1dd432888cc8ae7 0x1a8426985c508a2 0x3062406c1dd0d46)) (q (w 0x194416187750362 0x114416888cd0ed2 0x203430a81dd09a6 0xa6c6498768919b) (w 0x19442b3863d0352 0x22ac35287750b86 0xd444068663119a 0x191c0ee834f069a))) (q (q (w 0x11f214dc01b0ae6 0x8645d64573891a 0x29e40768d86901b 0x23942a781b907c6) (w 0x1df430886130cd6 0x171414d88ab0d42 0x195432887690eea 0x37ac16248cd83ba)) (q (w 0x29ac091494f851e 0x159c07b81c301da 0x134c2e18775090a 0x1d8442f889716e2) (w 0xd444a787690066 0x77400d834f069a 0x253e14d877d119a 0xe2646681dd0711))))) (q (q (q (q (w 0x17344ac880d055d 0x1a9445b866d08be 0xe2426986a310d2 0x2fdc14d877d01da) (w 0xea44a78c53116a 0x77400d83af0746 0xa6e25d850083bb 0xea40ee8d5f015d)) (q (w 0xa9c00d83af0746 0x16445928aa88713 0x10244a9480d8b1e 0x1104621436b86d6) (w 0x12dc230836b073e 0x1da4220867f097e 0x2b942b5875f06b2 0xb541a683510c96))) (q (q (w 0x5043b0880d0712 0xea40ee80af0696 0x252c00d83af0746 0x2b942b5875f06b2) (w 0xd2c1a8864b101a 0x5043b08389069a 0xea41d183af03ba 0x1da21b5c2d50036)) (q (w 0xe243ad82d51842 0x774057836b0eea 0x6c1d783a90746 0x77408080ae86d7) (w 0x6c1d783a30752 0xaac52843898dca 0x1b961ac8bc30a6a 0x1dd210fc21f13e9)))) (q (q (q (w 0x1904469856b182e 0x11041a583510bc6 0xea40ee80af01fe 0xe2400d83af0746) (w 0x1d7c2c886e48713 0x3fc22087610712 0xe8c1d481dd015e 0xdac3be801b075e)) (q (w 0x15740e1858486d7 0x40c05741c38ace 0xebc1d183a903ba 0x7761b588210036) (w 0x22421b5c4e516bd 0x11e21c4cc6b0b96 0x11451646e58c6e 0x10744a98a23119e))) (q (q (w 0x20361ac84b90966 0x1c0a466c0e30d81 0x141a381c07100d6 0x3862467c413097a) (w 0xfd405c494b86f6 0x13bc5ca494f8186 0x28d610085de93eb 0x1574528c3fd08f5)) (q (w 0xff423e4a6b8ca2 0x11c0924a7b87f2 0x278c5724a8b80d6 0x237603588dc93c7) (w 0x52256fc5231005 0x183206cc0d301b2 0xc0c5404ae797aa 0x2eb62048d989747)))))) (q (q (q (q (q (w 0x14425e3c4e51729 0x3912288c4270d66 0x2e125eac6410a46 0x84c1594317862e) (w 0x18fc4bc4b85842a 0xe406b834c92f3 0xfc41e38d00980b 0x109c67a4c178942)) (q (w 0x10a46804c19885a 0x132c6804c43885e 0x361e2e58d6c9abf 0x34026ccc4eb0f41) (w 0x22c41674deb898e 0x15442a781a906d2 0x386670687f89163 0x340270fc0ff1001))) (q (q (w 0x391630689a30856 0x3404046843104f1 0x1e82722ce450bb6 0x42c7204e518226) (w 0x37aa720cae90222 0x175c2ec8587099e 0x2c4c5dd45878f7a 0x1fdc49b84790a3a)) (q (w 0xc742b78bed0b0e 0x161e32188010d56 0x1ff420e82df1c91 0x241a730c5871cab) (w 0x398416c89dd06d2 0x1f6403d85870ffa 0x2a1a2c3c80105be 0x1ff420e85871046)))) (q (q (q (w 0x2776400831d17da 0xd2412d8cab0c09 0x27743468663128a 0x161c3fc8bed1046) (w 0x2004355807b063a 0x277616f87d90c86 0x34643c34a879caa 0x39246d284051a33)) (q (w 0x291c2e189370fb2 0x181432f87f70fb2 0x2a1c35385870ff2 0x395616f89dd1002) (w 0x1e82730cc231785 0x39963de85af110e 0x182c3198a511a01 0xd24732868d1a6e))) (q (q (w 0x369420287870516 0x24dc50183691c92 0xc745f786050362 0x1fdc54386a71caa) (w 0x1f642c387f913ba 0x387c3f9864d05be 0x34022c3c6431002 0x2822321c427085a)) (q (w 0x20043d084870d52 0x200419985870fea 0x146c2728c428b0f 0x1dfc6af49dd8a2a) (w 0x14524eec9dd098a 0x28264e58c2b19ea 0x145428d84e50c85 0x29442728d5e94a3))))) (q (q (q (q (w 0x2d024e5c9cb1412 0x1fe2528c4b11b32 0x117449b8b59194a 0x10e41f7847b087e) (w 0x366428c8b410996 0x19344ee878704d2 0x1f643028a510ffa 0x121c4eec6b705be)) (q (w 0x272c3fe4a518bc6 0x294624386b714a2 0x272e24386b71395 0x1fcc3ec8c210c09) (w 0x294616f87f914a2 0x1ffa543c59113f9 0x145a69bca510206 0x16345814bbf977e))) (q (q (w 0x124407c859908be 0x185c44582c70682 0xca42a883e30c32 0x13dc0d88ce30656) (w 0x279c3328841112e 0xfec4334d5f8fb2 0xb3c19d8cb490cf 0x59c43384850c76)) (q (w 0x357c3f786550226 0x225c19387f30f42 0x1fe44f384d31046 0xb8219dcd370ffa) (w 0xcee19d88010066 0x2b1265ac3e31115 0x2b162ca89c30426 0x34de20e829b0b0d)))) (q (q (q (w 0xd226afc071072d 0x19745f14da5933a 0x395614a8a809c3f 0x18123d2c2690f49) (w 0x290a732c7ff177a 0x217c733c3290656 0x199433f86830b3a 0x39a63ff86050b0e)) (q (w 0x39b63ff86410fee 0x39be35a85750cc1 0x1fdc7378d370ff9 0x39943f9864d1cd2) (w 0x1fda734ce6d0ffe 0x161a501c3691406 0x250c5ae4e6d8976 0x14944c0867f0ffa))) (q (q (w 0x163c5d349438b0e 0x177c20e85ed0402 0x1ff457285c307f2 0x39bc2b585231656) (w 0x134c720800905b2 0x39a43de864d0f42 0xb7c73287f31cda 0x24dc4974e718ffe)) (q (w 0x250c3fb4e7386d2 0x161c3328e6d1ce2 0x39cc46249438ffe 0x39a426989430c82) (w 0x1f6473287f31cda 0x23124a1c7ff05be 0x280e0d886411406 0x154c34e83691269)))))))) (q (q (q (q (q (q (q (w 0x1fe40d8851f148e 0x39b473484d31286 0xb7c3ec8e650fe6 0x352a2a9c7ff0c0a) (w 0x208c35083290656 0x154c3fb8e6f0ffa 0x13744a187f91406 0x39b473484d309ae)) (q (w 0x1f6473287f30c9a 0x161c33282df0c0a 0x17642e045538ffe 0x399a2e0c99d0632) (w 0x107c68c4935843a 0x22442e1829b080a 0x154c32f86b50b0e 0x4d40b2429b8ffe))) (q (q (w 0x267472280991287 0x280e3de828b14ca 0x291e501816b0f0d 0x1e1a68cc41f0a0d) (w 0x1e845238d191406 0x12ec35a829b09a6 0x1ffc2c385530cbe 0x23042188d008537)) (q (w 0x22c5478159026a 0x154e19f87bd110e 0x3e407e8c6908c5 0x154c0a480e10246) (w 0x135c19e807b0116 0x1ef43d0888709ba 0x18142c384bb0536 0xcf66ae87d90ffe)))) (q (q (q (w 0xcf43c3816b1a31 0x217c3ff85870976 0x1ffc2c3829b064e 0x19945b88b8e8537) (w 0x165c2cc8ba50b0e 0x19944c0867f0fee 0x137426b85870976 0x9942f9433d9a6e)) (q (w 0x1ffc19e86048aa7 0x1fda14dc29b0ffa 0x17c1fb433d9302 0x15ac2918bf90abe) (w 0x17c0f343f78c96 0x181202fc55d0abe 0x1fd2460c7ff1976 0x27743ff829b1396))) (q (q (w 0x1ffc14d87f5090e 0x3ac32e83929397 0x36b41ac8be301ca 0x197603d85910cfe) (w 0x38a24eec4ab17e1 0x5944f1809d05f6 0x278c0b04a0382c6 0x38a42ef82fb0802)) (q (w 0x19d2501ca03066e 0xbf431e8675895a 0x280c25580db171f 0x1fdc320856b0a46) (w 0x134c33286770cba 0x1fcc46087a109c2 0x181416c85871396 0x192c3fe82df0fb2))))) (q (q (q (q (w 0x1ffc14d87f514a2 0x36b426a83928cbb 0x2ffc25f839f1c22 0x138426f858700f6) (w 0x272c3f988c1126e 0xb7c3ec44d58ffe 0x21e226ac7ff09aa 0x2c5728887022e)) (q (w 0x2f545a7803f10c6 0x39422e835318d2 0x11042b78dad01c2 0x192c16c82df0a46) (w 0x53a431c6b71856 0x17642fb899d1c76 0x218c25883f70a2e 0x181416c87d913ba))) (q (q (w 0x1354320852305be 0x13843d0865d0ade 0x1fcc46084d309be 0x1adc528864b1396) (w 0x161c33b829b0fea 0x229a14dc7bd0ffe 0x2faa197c655065e 0x252a13bc2770626)) (q (w 0x125423e44d58ca2 0x44c32a84848bef 0x1c403586c28cbb 0x21e608187f290c7) (w 0x22403f82850171 0x44408983a905c2 0x1e84246847d0216 0x305c3de816b0f0e)))) (q (q (q (w 0x195c1fa83ef0fea 0x13dc25884050a0e 0x13343fa48a78666 0x229e1e38deb114e) (w 0x2e52460c11302c5 0xeac268494b891a 0xf1c67a49cb886a 0x148c42a89f693bb)) (q (w 0x17cc0d4852d0fee 0x1e40f081e313ae 0x1ff432b87d904d2 0x9841338e4690ab) (w 0x17cc30886670cd2 0x21e2130c5911302 0x148c2b6855d0ca2 0xf6c20282610fee))) (q (q (w 0x10a43c383ef07e6 0xfbc214878710aa 0x12c420289dd07e6 0x272c45388010ffa) (w 0x3064130c8a7078e 0x1f642b48bdc84cf 0x39042c78353126e 0x1e84477838f1216)) (q (w 0x19443de847b06d2 0x200413084a3091a 0x195c20284b1182e 0x99c45383c709a2) (w 0x9845ef87f284c3 0x99c3fa84b1080a 0x17404b816084c3 0x38409542679cc6)))))) (q (q (q (q (q (w 0xc0410e81491cce 0xebc4ed88ef0112 0x3dc08581110fde 0x1234133847d0cba) (w 0x10ac68084a50946 0x1ef40b587870f42 0x13dc32b83c7182e 0x229c40082610a0e)) (q (w 0x2822095c4b1080a 0x1fd42868c170a16 0x28bc2f8412b8256 0x276c4118b710602) (w 0x1ff425884050a1a 0x200413087f90256 0x4ac1e389cb114e 0x4ae14d8879114e))) (q (q (w 0x1e52130c5ab19cd 0x99e54f85a30ba6 0x99c5fb85cd1999 0x99e29785330436) (w 0x3402251cab71601 0x1df2252c4ef09e2 0x1abc13b450d8216 0x134c728847c84ef)) (q (w 0x11ec1b4854e8b47 0x1ff22e9c43f0c2e 0xd544b4479597de 0x13562b484d4914f) (w 0x101c28084b11761 0x19dc2f18a9f09ba 0x37f435149698b1e 0x1a7c1f2838e9303)))) (q (q (q (w 0x4924e5c4dd080e 0xe5c4eec04909fe 0x272c549806b0726 0x38d429780eb0c22) (w 0x24dc3fb814312d2 0x13e434f49698972 0x1dc403585d5072e 0x18444e5870d1526)) (q (w 0x38d4719852f01d6 0x12e449b87f70286 0xe5c02283789407 0x101c2804a09871e) (w 0x2a644484a5189ba 0x217c4ed82e50cfe 0x15b46334a998cca 0x272c5104b018a46))) (q (q (w 0x3ac510845c97bb 0x28fc73a88a097bf 0x171428f8ac51796 0x2944634845c958b) (w 0x267404881510962 0xcdc44388b514f2 0x3d43f78167064e 0x340431d843f0a86)) (q (w 0xfc0088b8908fe 0xdf400487bd186a 0x2d32048c47d00b2 0xc740a8437d8702) (w 0x2e2632b829a969b 0x14d2286c1110a19 0xa546f84bcb8432 0x2e9444b82c50592))))) (q (q (q (q (w 0x13625f5ca9909ae 0x2e226cc73b0e56 0x5ac5b5415382a6 0x2fdc5628c328e57) (w 0x1ff4411841d16e2 0x2002562c8b50ff2 0x2fe654c8b6b97de 0x9d4515899d128d)) (q (w 0x29612980a4928f 0x177a129c8630e7d 0x15b45ed4bff84aa 0xf441b24bdb8a46) (w 0x164471a4037806e 0x164459d4c178fee 0x3a44664b3b86b2 0x30661ee8de6919b))) (q (q (w 0x88617a82211bb9 0x2c4217ac8991305 0x1612588ca2b0662 0x6a421e85670a46) (w 0xe4c2f4836903c2 0x30d603d81d316fe 0x7842f781a91a91 0x22446ba869e98cf)) (q (w 0xb3c4cd815e99eb 0xf62150c2a10266 0x25840914b9b9736 0xda40f48a3c9a33) (w 0x44c23f847d0c76 0x11a430b8baa83d3 0x186c1584bab88de 0x378c3e94d3788c2)))) (q (q (q (w 0x2c826a4c1770036 0x7743b14b218c92 0x194c1c084968ec7 0x6e00d87d2892f) (w 0x15023e9c44d11e9 0x23d632481a306c6 0x16de324819f0b6d 0x2fd26a5c0f30ec5)) (q (w 0x44c3cf4bf58b86 0x352e0788d4a9abb 0x1f7a6bac0370a81 0x21e43ff4ddd81fe) (w 0xf441e58b9a9bcf 0x2c921e5c3d507ae 0x34ba1e8c3d707a2 0x24021eac443096e))) (q (q (w 0x301c6f143d785ca 0xdc2603c5a719ce 0x1e2c15c43718c36 0x3b422d87bd0c92) (w 0x5f40bb817b01c2 0x34d4163417d86a6 0x11145e1478b858a 0x1bcc37c86bd1c0e)) (q (w 0x1f62697c06b00e2 0x1fdc2f48c81134a 0x11c024892b072a 0x49c07280eb0db6) (w 0x32062e182bb0206 0xd542f284d90d01 0x34d62e58393072a 0x1f6466585e71349))))))) (q (q (w 0x159c40a888b0352 0x18dc6bd8c1b0386 0x44c32e863b087e 0x195427b85e30f42) (w 0x4920e1c4d30b86 0x20562f188231902 0x1c34698844308c1 0x118a39cc7330e72)) (w 0xeec3db4bdf97be 0x3dbc94111de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885302),(2,1026920227353051177),(3,8892375605650314944687),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1966243),(24,604184865318429918686031954053),(25,16980385975),(27,1613965),(29,9003056068993060470933),(40,792725353370058887),(47,74357719601440902302056625),(48,59847953106111429574983815),(52,6778667061),(67,1819484489450373164),(72,40878264100173257138258769816591278132),(78,74357461319992923332534415),(80,71938724074897649618436255),(81,1040433780048076967),(82,927846537203146886),(87,981902380337037398),(91,563012082606694421),(98,68727664730189),(100,16980476129),(101,391851654649405462),(108,103364227653772),(109,100067639189659),(111,118209647992979),(127,2072663),(129,991319),(130,391843407506776071),(134,972895730301067411),(149,121510062096436),(155,783720904035360915),(156,8302039254093500825732),(160,1139530566855147724),(161,6510305348),(169,53198602825800088426741896),(183,8389271629),(184,224853684822022),(185,68727060865116),(186,6308716599),(190,1031413933254680597),(197,55531914207237),(200,10773132750418941878276),(201,10773348923201055662084),(202,10773348927599370608644),(210,810742502202318980),(211,1026915284316102788),(221,17531416839961858464342022),(222,10847144907794660253702),(223,1153060609002553489),(225,1520408451815376522650130709302768337276477028767049039924),(230,819750800968704134),(231,1035923583082487942),(232,1035927981531652230),(237,161085299392611),(238,80273342496881),(243,100067437764742),(244,4990022473165680848059294754390119),(253,454917444675936324),(255,220455974060076),(257,68726725058581),(259,67077122302031),(260,76171182140351086490263674),(262,88255311515560969450618884),(263,102266259734690),(271,9003042556542897758381),(272,105016045478050),(273,9445813959957289730238),(274,626471413245770012427306827944),(277,4612104896077780934709),(278,130306893258900),(285,139103321964720),(287,30239925592079),(297,405366852517249033),(304,9003096602489420021933),(307,20605285532225711562727157575763607610),(315,1139543212245262498),(316,8892267488468435869836),(317,102266461036706),(332,405371799984447506),(333,12080578612),(336,609128766018722270408799862928),(338,837769598330101906),(346,633901773859782885566607753384),(375,3557105686),(376,441397847553171506),(378,30240126795781),(381,131957435981998),(382,9076897086833086128283),(383,9445872513900344991932),(393,139100905914530),(395,1080994216388567221),(397,1153060609002799277),(400,633901773896662832675353378978),(407,968376736504135830),(409,139102583685172),(413,74962256289214010850869300),(414,68915413108917429611495476),(416,68726725271643),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(427,6778486837),(430,55528894136325),(434,13691822212),(435,15302434948),(437,74357239927539943622721671),(440,47832447213575),(443,9445818437715709345954),(446,8523368657784918950023),(447,9076838540037728886919),(449,117661570228358),(450,126457663250566),(452,68727060684848),(463,224306412503116),(465,923326993851793540),(467,414374051302244358),(468,932334193106534532),(470,33851952311759398404145168),(471,986377388634980484),(472,68723436593188),(473,119860593524899),(481,224306882388046),(485,73752924623204366440267917),(488,1121523316177870989),(490,68725785714714),(491,490926998093725742),(499,4058707082415199346758),(501,1139548159779504309),(502,7584014415),(507,633900564528076347923328893142),(517,13691822229),(519,436900846203306001),(525,6174761028),(539,4612176961917619044372),(541,131956429430928),(542,1071984270166769830),(548,3763559177234168479748),(552,86871217586308),(553,119861130453138),(563,427889797986664454),(566,67103315912816914985115793),(572,9187550532977523703905),(574,999917878962077846),(577,8744567407048492089396),(586,1035947775090065607),(587,8560329705974398378119),(593,463924641380319239),(594,8228216242956611608628),(596,67707742001203571594543246),(597,14363025563),(618,1085494519158989007),(620,37782400256209871622873142),(633,74357940935341591244529842),(634,609134207144267341509550129302),(646,7932910687049342812212),(648,75264524615086170844102863),(656,222108194734179),(661,454917993693224980),(670,1062977070777794724),(673,968374537145335967),(677,75264487748623469882228902),(681,508966136889843753),(684,30240126844950),(688,6778658893),(690,76473745654667421699965096),(697,9150593988936689303702),(700,9445746397715736699085),(704,8389353540),(707,136901278269492),(708,4575224926977527496780),(709,30829748429675369062522886),(710,22542538678277),(721,65289927250955014155001908),(722,37480722248663321169739820),(731,8449626711987857039533),(733,1135039063399366828),(734,1080994217999302828),(735,1135039063399170220),(736,5192920853160968421677525428994210),(739,62129319985231),(745,74357129233564145680179283),(751,131957436039342),(752,131407076245678),(763,569519521498016850241197277334),(769,8389435483),(770,16710549556),(801,8892344073304956895284),(807,1153060607929024717),(812,37783433377469036117811253),(813,2751725588),(814,8191322758108935544991),(826,138555310948507),(828,26391030702085),(829,8301958167859664355464),(834,33853944789827131569438764),(837,15905824860),(840,1153060608667254972),(842,4026966066),(843,122105677245192745599516722),(862,213856219611140),(863,56628540153892),(864,216055242866692),(865,218254266122244),(866,6174449700),(867,213858904293420),(868,3285263),(869,222652312633348),(870,224851335888900),(871,59380406575172),(872,252556090025577527100190015492),(873,1139547059999326328),(874,3763527634444456624148),(875,3186967),(876,3252503),(877,3173083187703512612868),(878,30240126828564),(881,224855966539780),(882,9187550532977523581025),(887,3318049),(888,3350817),(890,3219749),(891,3252517),(893,3350821),(894,3186983),(896,3252519),(897,3800470679780029956105),(898,3350823),(899,216057927548972),(900,213861052039244),(901,217707194990636),(902,216060075294796),(903,222105241501740),(904,224854020571180),(907,3285297),(908,3350833),(909,220458121805900),(914,3350845),(916,10773348932546904498180),(917,6509740049),(918,3350847),(919,6912958551),(920,3187015),(922,3252551),(923,17531453764973553806098438),(924,1472719964204466182),(925,222657145061452),(926,218259904036963),(927,217709342736460),(928,224307217989731),(929,216060880781411),(930,9445872497403442266260),(932,76473561164703736517214302),(934,53331683287072),(935,3318109),(940,3318111),(941,756685010740740136),(943,1026900988382969956),(944,1134987379439861884),(945,131951194325124),(946,963850593599782998),(948,819735405523927094),(949,108312969494662),(954,1035908187637710950),(957,1008886589873487968),(958,810728206269186100),(959,9445746394417134690449),(961,9003042556542897651821),(965,88859811125191751070040070),(970,1139523417747095604),(978,62125158744081),(983,387342556859727892),(987,8389238854),(989,9335079445719279796372),(991,33853944789827131569438781),(993,454900949786730537),(994,9150553421901131186296),(996,64986330592854370226831414),(997,614083549412826601206813065336),(1000,18135842856281024290144260),(1001,76473634987712128990503090),(1006,18135842856281025699545094),(1011,68726724976693),(1016,1117012568181407864),(1021,67627347927078),(1025,8560329705973257527462),(1030,34156139360255889287913558),(1034,453140460504952872547930865672),(1035,77380144857964065217847501),(1036,633901773896676373164203933900),(1037,32989040254996),(1038,218256749289476),(1039,4132530091355816509444),(1040,1116972980930379896),(1041,1080990366486618164),(1045,558479892791279660),(1051,1787963140617945092),(1056,563017031214809165),(1060,6375989316),(1064,33853465129440271045066768),(1065,1116994974048518160),(1066,39881667659021291904176260200419196945),(1070,56631157776466),(1071,8389378110),(1072,6308945942),(1073,26642366473),(1074,8389533773),(1075,15436669071),(1076,6308913214),(1077,4026982453),(1078,56631157776406),(1079,3557031958),(1080,131401304367238),(1081,139104865665144),(1082,67077793439806),(1083,56631426015279),(1084,117659824758836),(1085,1044962113653235767),(1086,34088551882774),(1087,6174728212),(1088,846776246419480716),(1089,141303955292256),(1090,633901773380059439514267467926),(1091,105014904504479),(1092,60480052568134),(1093,3542202753600629358668),(1094,55531511775268),(1095,9335137996365948010692),(1096,8389509214),(1097,60479448473622),(1098,1153060609606779061),(1099,8389509182),(1100,30240126607365),(1101,309517654139239919536151314476),(1102,9445872508951536042172),(1103,62129319837744),(1104,3320765255823988736044),(1105,851279296895164548),(1106,819742003734659205),(1107,6510231629),(1108,633901773675207329297907171490),(1109,62129319952446),(1110,9445872508950931939516),(1111,9445872500154771898583),(1112,4990007617582055599845310571798626),(1113,9187491980683735875782),(1114,6510305342),(1115,6308741171),(1116,9335052421375286984858),(1117,1013432526134640680),(1118,37387422310420),(1119,1153060609606820021),(1120,8191322747112812437658),(1121,8389492796),(1122,1103503968993730758),(1123,50581561843732),(1124,55531511652393),(1125,33854018585810625662386222),(1126,216057591799814),(1127,68725986926624),(1128,139102919516319),(1129,623995533130310267332200071364),(1130,4169428084750184538158),(1131,32989040255012),(1132,1476550664),(1133,6778749010),(1134,3691249671),(1135,77380587498732848476881044),(1136,9335097462319832735908),(1137,56628540219439),(1138,34088551882790),(1139,454917442998018089),(1140,59380406648900),(1141,74357940935341591244529847),(1142,62129655570512),(1143,8389492828),(1144,62128917299292),(1145,6644334612),(1146,8707894651364148945029),(1147,633900866870027045895014727839),(1148,13691822217),(1149,6778568709),(1150,508950742452011053),(1151,68727060865084),(1152,490925898380771374),(1153,62128917282848),(1154,138555176222774),(1155,62128917102600),(1156,62128917102633),(1157,5369282601),(1158,53332152991799),(1159,9076798001593164652694),(1160,27203708975711765798461486),(1161,62128917299217),(1162,6778748948),(1163,130300517498972),(1164,604184865318429912086009036892),(1165,1026920776773058580),(1166,6778748981),(1167,9187541525778134745284),(1168,1765445692438265902),(1169,50581091942420),(1170,218256615055366),(1171,140750106255527),(1172,68726725246996),(1173,6778568712),(1174,136352261046392),(1175,4698177577),(1176,999903583431549078),(1177,53329065590801),(1178,490926998093750324),(1179,125356405727284),(1180,56631627382820),(1181,8892402627796626964589),(1182,125356539945014),(1183,563017029805252677),(1184,6241755206),(1185,999919526551478414),(1186,12818792558),(1187,8117364618637360636044),(1188,3691421732),(1189,74962477623119650951454870),(1190,103915996954786),(1191,932341889620869256),(1192,68725986852924),(1193,6778650694),(1194,6862963503626974257287),(1195,67076719501344),(1196,3557179428),(1197,8707709976289488437393),(1198,67404108413587084887031944),(1199,423373002743554056),(1200,11275468809),(1201,140754468331687),(1202,2751643668),(1203,77380587552798587014054061),(1204,626470506071560199383770628140),(1205,224308627095628),(1206,138555176222760),(1207,6174728245),(1208,68725987008565),(1209,131957302001805),(1210,1837520330114523198),(1211,73753035317191154129739940),(1212,139104663568484),(1213,136903559659574),(1214,8191210145025285537832),(1215,2751725590),(1216,13503566162689428013134),(1217,29139205685253),(1218,1157562005646606390),(1219,936845491127328910),(1220,563000534983155732),(1221,8892267487367984693388),(1222,55528894308390),(1223,963862685744357416),(1224,72543814246061062355009672),(1225,990912327162519700),(1226,83016819294246),(1227,9194569798),(1228,563017031214342189),(1229,113260906021007),(1230,12685000866),(1231,1099005867796832419),(1232,62129655119889),(1233,9445818464106941358256),(1234,3221561382),(1235,1040454673789214919),(1236,56630687875127),(1237,7583875089),(1238,67077793439838),(1239,1121523316177813670),(1240,9076811514592278274246),(1241,999917878962077719),(1242,47831507435527),(1243,508966136889974829),(1244,9003042556540749717573),(1245,77380587570812985120686244),(1246,4095641104608263618604),(1247,56631157776422),(1248,8781695141208258961583),(1249,62129655570480),(1250,67627549253702),(1251,50583038468167),(1252,9445746394417134698655),(1253,67076719501380),(1254,1153045214162190541),(1255,1153045214363582679),(1256,563017031214735420),(1257,9076870067985173766183),(1258,563012082606833700),(1259,62126970511368),(1260,62126970707985),(1261,8389361724),(1262,3579087229599984189447),(1263,9224227824150620029087),(1264,9076843046387410583663),(1265,609136625549358428175966994583),(1266,139104999973045),(1267,68727060881502),(1268,5030646720749089049756153724919879),(1269,73753035317191151377784965),(1270,16979877909),(1271,68726725288027),(1272,9445872500154570481852),(1273,8892371100950437871782),(1274,9076784491345179041942),(1275,614092012816013680791435681809),(1276,68727664762940),(1277,141302009331852),(1278,508966138433806377),(1279,16980385901),(1280,990895283188695173),(1281,564555063708573178270113497134),(1282,76473561092628545058742366),(1283,71939277558301698171330705),(1284,12027736550504988786756),(1285,9076870068535266418886),(1286,9261364533069014925476),(1287,22541464928263),(1288,138553766936645),(1289,9445872480910432387234),(1290,3556950024),(1291,62125158727697),(1292,16040017982),(1293,1130530513351917630),(1294,604171565363247440832281976853),(1295,74962293160183062567575672),(1296,373841655125557252),(1297,62128917086216),(1298,62128917086249),(1299,490917101146767368),(1300,31131979875570177766735876),(1301,102266460979345),(1302,30830929201458765682499590),(1303,140750105337905),(1304,508963389520142377),(1305,279253416822448149),(1306,131957436039341),(1307,9999892548),(1308,5838651412),(1309,549493036850651186),(1310,74356870862035935812698271),(1311,508967237811183693),(1312,1130522268155822230),(1313,274751466596843564),(1314,77380587363621010089959569),(1315,42540184500303068607472540049161486369),(1316,1126003273486475423),(1317,6510305312),(1318,454893802491289620),(1319,66195330167925044650475572),(1320,6510313551),(1321,77380587606848379209367714),(1322,74962477623119650682978454),(1323,30239321489415),(1324,77380587498728999716487330),(1325,563003834994483255),(1326,9482765964655509372982),(1327,8191322747111201710215),(1328,67076719501374),(1329,136351589531702),(1330,1153054008510218385),(1331,3221561380),(1332,37480722248671019093557292),(1333,574474002033400409435856822470),(1334,6174760980),(1335,16040018014),(1336,7382483003),(1337,9150589481488032718968),(1338,807167736395659412763515887655),(1339,8187682863),(1340,4161200147),(1341,1076479072627450006),(1342,68726725287956),(1343,3691388975),(1344,17531453724441157293981700),(1345,4612140933121606918180),(1346,6778650665),(1347,563012082741321769),(1348,2292187138128010853389459626442756),(1349,2617507847),(1350,792728651904958600),(1351,8892262985418564313228),(1352,68725651243067),(1353,3320765255821505380356),(1354,6308634671),(1355,8892371093253319286929),(1356,68725785722932),(1357,7248584796),(1358,6308732987),(1359,37480832969667857997201452),(1360,936845489248256133),(1361,6778749019),(1362,1837521980321570894),(1363,13355319304),(1364,1026940575633997924),(1365,4132331908230449299472),(1366,6376087620),(1367,53331481591816),(1368,2140043014223769698320),(1369,33854018585804027250196524),(1370,76473450268042321884119185),(1371,56631425687559),(1372,30239858483222),(1373,549493036112388155),(1374,9445872508951535780027),(1375,222657614962764),(1376,8389435469),(1377,2751725573),(1378,594280738732875130614021808180),(1379,3763586205431351590988),(1380,56631426277455),(1381,217709812637772),(1382,59380540940356),(1383,1157525168114761782),(1384,55531578957860),(1385,1080987069898653895),(1386,132503634845858),(1387,6510329873),(1388,70126220933327874010955926),(1389,1135007168165814326),(1390,68727060865121),(1391,8560329707622524969126),(1392,986391683158671500),(1393,11215841098488869093385),(1394,609136625549358428175966994566),(1395,5192893617573409778599405383106694),(1396,69823657410009289765077124),(1397,990904630581035153),(1398,7674638264415529607308),(1399,6493970066010503446663),(1400,981902380201853007),(1401,131957436063918),(1402,15053002578593220976646),(1403,53331616104480),(1404,15089670863666976956420),(1405,68726255534157),(1406,14646949005897947717636),(1407,9076770979996205047879),(1408,1040457422433755271),(1409,255033179546539802133392408580),(1410,56631426146372),(1411,13356277840),(1412,1787959290783498244),(1413,6778748933),(1414,67102983763327300746215558),(1415,9445872513900143747292),(1416,6530877072654057218190),(1417,130298906689604),(1418,131404995559591),(1419,62128917299232),(1420,508966138030718993),(1421,122602056810576),(1422,1134999471584419880),(1423,4563894325),(1424,8892375604550803300525),(1425,9003096605238333579428),(1426,1121526065091354820),(1427,815243901531111464),(1428,130304007086190),(1429,1121527164602982497),(1430,6174687285),(1431,62128715882575),(1432,37480832969667857997201445),(1433,3468393257657849970692),(1434,161084493905996),(1435,55528894308372),(1436,7583858705),(1437,68727060865044),(1438,6376087572),(1439,9224493560170953719986),(1440,1121520017173348568),(1441,62127776325680),(1442,9445818456959444811921),(1443,9335137992517187502225),(1444,68010194893606654997422230),(1445,77379554463060768196911254),(1446,139102986076300),(1447,616566985794377865346520776836),(1448,140754468831452),(1449,76473782561666368001384636),(1450,62128715849790),(1451,9076770979996205965462),(1452,1153058409308528856),(1453,549493036112338997),(1454,9445854496203099398360),(1455,9076798002144061571207),(1456,8191327264457945768071),(1457,74357461301979076927676551),(1458,9187577559523157352663),(1459,9335137996365948010660),(1460,9076770979996205637767),(1461,1085480222218747956),(1462,74357129229057803783684231),(1463,1139534415682830552),(1464,68727060881470),(1465,9445818464655153545404),(1466,9335137998565172445353),(1467,138554573168781),(1468,9003051565391419875492),(1469,1139534415481462938),(1470,9445872513900143747260),(1471,5369266217),(1472,1013431976446238865),(1473,62129789337617),(1474,29140346839060),(1475,9224385468831423414426),(1476,16711581748),(1477,936861434247258248),(1478,1085480221950484616),(1479,76171403532808471092543643),(1480,1062977070777794597),(1481,62129789599789),(1482,9076798003793396162710),(1483,9335137994716412084412),(1484,7932955736241568268438),(1485,40546241087151246336802813209816236200),(1486,423386197419933718),(1487,131957436039345),(1488,71939646596776409689276550),(1489,2535452245765937192140834678652932),(1490,3320765255824324354092),(1491,604186074354943536044875022504),(1492,112713163833498),(1493,88859848194340626935234600),(1494,4575301489820661661777),(1495,436900846270726167),(1496,139104396083420),(1497,30829305680793252013326340),(1498,633901773896676364915383320738),(1499,571993285661066193087746924678),(1500,1153060609606975724),(1501,140754468831459),(1502,6510272567),(1503,9445746397715199139900),(1504,53329065574417),(1505,6778667028),(1506,9335097462319832539309),(1507,9076811514592278274198),(1508,8855513637750068994198),(1509,486444289657118765),(1510,122603734704231),(1511,68726859505751),(1512,88255274414892394825711620),(1513,9076798001593970114583),(1514,1121523316177797284),(1515,67076786708530),(1516,4990064567963310287404147288637574),(1517,1139537714687090857),(1518,36875816540437044558610436),(1519,414374051772399622),(1520,1153045214430691535),(1521,217711691669582),(1522,1139536064882180192),(1523,563003283762225172),(1524,77380144848956866029813934),(1525,2535541388632252052282518289088534),(1526,1139547611097505980),(1527,16980517069),(1528,5111776360372363224599643454431387),(1529,56631627259945),(1530,16040583293),(1531,62128917176382),(1532,8892253980413970317364),(1533,614084758006532751171282698360),(1534,454892702778163205),(1535,131957436039359),(1536,140754468692149),(1537,74357793388417197140197542),(1538,7342610376390283010182),(1539,9335151512112766689501),(1540,6912925715),(1541,222657547345936),(1542,9445849982156836405462),(1543,33539064520742),(1544,4239536171769933726358021562687630),(1545,10773348929249242054660),(1546,6644531220),(1547,8412526014271542689812),(1548,56630687965263),(1549,68727664689229),(1550,10773348927599706152964),(1551,131951059804241),(1552,56630687752233),(1553,110016824881920224040419396),(1554,3542036096222341898256),(1555,37783101318053064498905094),(1556,9335174031760842088664),(1557,1153054010859307213),(1558,283753167957860360),(1559,62127776063527),(1560,441403896880578610),(1561,307043285955912527111399260236),(1562,5030646720749273539684648696184873),(1563,999917878961578119),(1564,8523409190731656716435),(1565,136349106503689),(1566,60477300727830),(1567,4027015221),(1568,1013429776952729733),(1569,8302016732799110881332),(1570,255033179546521786635035754500),(1571,56631425810439),(1572,8302039248048468779060),(1573,596758434119235748101247860910),(1574,1117024657037074513),(1575,30224768984008543076139012),(1576,62129789739056),(1577,1008926177124515936),(1578,549916910270331125088648207700056758386738),(1579,495452587550883862),(1580,56628540252207),(1581,454892702778335252),(1582,247606143699950350403966746630),(1583,67077793480783),(1584,74357830281905344559308966),(1585,123709890478204),(1586,1117016417478754424),(1587,4990047236500343860770863308939272),(1588,405366852047486982),(1589,62128782958640),(1590,47832917008437),(1591,11073413173),(1592,1153060608667295932),(1593,8389255239),(1594,4990062091780815668180820811907206),(1595,1103503969262198971),(1596,73753182904656193365049541),(1597,9003074085041039229132),(1598,37783101318059662709833774),(1599,9076870068535266394151),(1601,68725987008574),(1602,68725651497020),(1603,117661570228361),(1604,8191250689517163823239),(1605,9076870068535266394247),(1606,633901773564567414845756317716),(1607,819750800968704151),(1608,76471790025011701868167220),(1609,51681207705638),(1610,463904850171043881),(1611,1139548161054703836),(1612,62129319977008),(1613,9076901588234025877654),(1614,454914143456403476),(1615,68727664902221),(1616,42540245369819033059736523455644205224),(1617,10133872648),(1618,56628540211241),(1619,9445588746429071245332),(1620,463901001746030614),(1621,463901001410486280),(1622,30240126869509),(1623,68726725247027),(1624,4698177541),(1625,51682885427238),(1626,3542202753600629342279),(1627,9187491977934352736390),(1628,414368553207504933),(1629,6308945975),(1630,10773132750418941878293),(1631,55531914371117),(1632,120958896783493),(1633,31131795439656287464644612),(1634,179771359150084),(1635,30225285519868054475153412),(1636,17531343052985563626119172),(1637,8389492827),(1638,34156176249234388490338350),(1639,851249055224209428),(1640,255033179546553315131432206357),(1641,139104396026076),(1642,123314603001751481291939888),(1643,8389091381),(1644,30238717411347),(1645,37480722248671019093499948),(1646,4575224925327723184148),(1647,62127104729095),(1648,549493036112338963),(1649,495452588557656105),(1650,88859811120683203371794438),(1651,9003096605238333579460),(1652,604186074354943536044875063464),(1653,15089684372816524361732),(1654,9445872502353861918882),(1655,9445849990953130721400),(1656,13429734148748914294845),(1657,123157449801782),(1658,33249481880022015870877740),(1659,8388993063),(1660,9445872508401713119380),(1661,981897982156128310),(1662,1135026966690889852),(1663,1035947774888738918),(1664,981897982156111924),(1665,6107619350),(1666,1085493417432424617),(1667,5192886172401683367290121199845428),(1668,981897982156013608),(1669,100067638165525),(1670,12080889877),(1671,123157382692885),(1672,131953475846165),(1673,125356405981205),(1674,1040457421158785193),(1675,9150598490336890331256),(1676,92368640589844),(1677,76472675441733133778714769),(1678,14315123785353289572356),(1679,14027366532),(1680,238718270792957957),(1681,51132794249236),(1682,252569087896788934609271578630),(1683,1103486374928408735),(1684,6641544017500331999248),(1685,105007051874342),(1686,508960088904769543),(1687,19663724553),(1688,27447697414),(1689,508963388110798895),(1690,2535603291982294440465967197110280),(1691,37386952409108),(1692,67077793103919),(1693,9445800442560935329997),(1694,9335137992517187502287),(1695,67102135280663800927477910),(1696,67077793480751),(1697,9335178533710396661980),(1698,9445872502354197463202),(1699,508962287793840164),(1700,139103724937379),(1701,131953543258246),(1702,405366852517273606),(1703,123709890871443),(1704,74357793388417197140459718),(1705,42539859956990005559425744925705273476),(1706,279805279438555332391464910852),(1707,614085362469514625425756831864),(1708,623995533130310267332200071300),(1709,1153060607929073880),(1710,968374536474124328),(1711,5369266181),(1712,626473529050466815860102471842),(1713,9335065932723052249140),(1714,1476558855),(1715,1044962114592628775),(1716,91812912316438),(1717,6912925718),(1718,4612104896077579534380),(1719,1044962120431427623),(1720,53331011706888),(1721,33853944789819433645621292),(1722,9003074083391569952909),(1723,62128917282833),(1724,1085491219281780868),(1725,8523220018653901873302),(1726,9445818456959310561485),(1727,38487470678021),(1728,6862963503626974273679),(1729,67102135271651103913197710),(1730,9335169517714511872120),(1731,37783101327068509889740844),(1732,990895282786033804),(1733,1153060607929073872),(1734,9335183018066892357672),(1735,120956212314173),(1736,4888635188480499354405059534512278),(1737,62129789829217),(1738,558479892791279653),(1739,558480992504234021),(1740,1013432526134738996),(1741,9003056068993060732965),(1742,4990064567963310287404147288637573),(1743,8191129076934062063766),(1744,846767449990922373),(1745,13221199954),(1746,1153025970024071330),(1747,1026920776101969940),(1748,508960088904769553),(1749,77380587498742194661343394),(1750,47832447131668),(1751,47832447229993),(1752,626467786025566779028117192836),(1753,13221117972),(1754,626467786025566779028117192839),(1755,307042983687550624507871477804),(1756,562979093835259945),(1757,26391030841351),(1758,77380587557302186238509221),(1759,74357719601440902302277839),(1760,1130507972356915350),(1761,508967235126427693),(1762,75566055071195379099197599),(1763,8043708269821393158276),(1764,1153060608063275196),(1765,29139474219027),(1766,633901773675297423283573186764),(1767,136905304703030),(1768,136904230830134),(1769,136900472389672),(1770,633901773675207330398156898449),(1771,8191286718314182787217),(1772,8301967182756440096913),(1773,62127776047141),(1774,139102583586856),(1775,32989308690452),(1776,30240126918697),(1777,1139543212379906212),(1778,77380144857966263838302384),(1779,136353804615732),(1780,16711401526),(1782,515036255277526834930159779856),(1783,1819488887765319724),(1785,633901773675301929082827800744),(1786,62129319952471),(1787,508963389050380329),(1788,508963386433019926),(1789,1153024866888040497),(1791,1157564203730337832),(1792,9003056068993060839629),(1793,604187283280763150677002821838),(1794,56630687858729),(1795,27179261958),(1796,508966138433347621),(1797,123156644495414),(1798,62129319977047),(1799,136904633532470),(1801,12684025909),(1802,1135030266232406171),(1803,139104396026081),(1804,8486312983968237674548),(1805,1085491220154384592),(1806,414374051772104724),(1807,37782363349210924985761796),(1808,9076798001593164415059),(1809,609136020532996765649718132870),(1810,982941922646343402674364497924),(1811,119988027666791615414214677),(1812,609138438975003871658447847592),(1813,5503090693),(1814,999917878962077875),(1815,609136020754362200886062203079),(1816,9335156015163040694444),(1817,7248601189),(1818,1026919678335156244),(1819,77380144848943670346965168),(1820,1117016417613045880),(1822,549464995814227976),(1823,9445746396616157954207),(1824,609136322985817104540134269060),(1825,139102583701558),(1828,1026919682361917492),(1829,1108013067185733795),(1830,123709890871459),(1831,463926289976598566),(1833,3800452665382124576807),(1834,16624611785777595736539140),(1835,1139543212245418147),(1836,28715308972093318854197292),(1837,60480052191239),(1838,6174449683),(1839,69521425955105631666036870),(1840,110016824881920223570591764),(1841,126457864577158),(1843,283760315320401964),(1845,7932924193449842884740),(1847,9187586568372283547864),(1849,1026930128527458345),(1850,7382458423),(1852,6778429481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695513 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217c640c2411121 0x37c609981649bd7 0x6a6fec9470185 0x18fc6144e119cae) (w 0x30160bb8c049853 0x39ba1b5c44d06d5 0x195451e4e3b8c82 0x36ae2678daa947b)) (q (w 0xad2112c6450449 0x18a46b042b58c82 0x29ae1bd8a6a9ac3 0x2302720c6511c81) (w 0x1abc6f948c1866a 0x152e291854a9be7 0x294a446c3591119 0xfd46084a538d5e))) (q (q (w 0x1c0e03d87029823 0x27da458c6551161 0x3b440049f783a6 0x157c1228e289c8b) (w 0x131470d4e478c12 0x395e00787629ca3 0x1872732c1350262 0x137c4c04ac7958e)) (q (w 0x25ae4b58779073e 0xc14461821b11ad 0x39b625d86829cd3 0x39be33384910d05) (w 0x39c621684271551 0x34c273bc0ff104d 0x39ee093812501fa 0x33623a6c4130e99)))) (q (q (q (w 0x1c403586cd1a62 0xf845594cd99cf6 0x14044de82410bca 0xb1273dc85f1122) (w 0x2df273ec2e705ca 0x191435785a7141a 0x3a0661088349cff 0x2674741c08b029d)) (q (w 0x391a742c337110e 0x19440d181991a3e 0x15a46738b230a46 0x15d45b24e878c92) (w 0x1bc07581229d13 0x13ac2bc89c89d17 0x3a362178cfe8af3 0x202a747c8d10f59))) (q (q (w 0x10a47464e918caa 0x3a4e27587ac9d1b 0x145a74acb3d1115 0x20a426686b11d26) (w 0x20a47478e8d01fe 0x3fc4144e8d81fe 0x1ac46ad8e931d1f 0xd64676883e9ab7)) (q (w 0x96c11d8b39066e 0x33fc69e884b1342 0x143c064858f0792 0x3a343c984cd0f9e) (w 0x1eb474788d11ab6 0x3a4c35884cd0a2e 0xf7c448450f9d1e 0x9042aa43e187c2))))) (q (q (q (q (w 0x12c46c747cf8472 0x3296652884e99ff 0x2d926adce2f1189 0x1ce41bc457b8af6) (w 0x27242bc85f696cb 0x3dc5e387b509d6 0xb74400828f058e 0x3084418864d090e)) (q (w 0x6c42a284f71106 0xb742c345f792da 0x2f1e73c88468b0f 0x13dc4418b590b0e) (w 0x17de4b685f7109e 0x121c4188daf0b0d 0x161e482896d0bee 0x1e6a2fbc135170d))) (q (q (w 0x1534449488382d6 0x58425084d0970f 0x40c42d4e2f829e 0x12a2747c5871d1b) (w 0x27412a838300ba 0x356204ec2fb07f2 0x354457283a10012 0x136c41e42558a46)) (q (w 0x3a321fcccbb1d1e 0xfe61fc881305b2 0x72421e805904b1 0x19744f144a98ad2) (w 0x113432884ef090a 0x2a6c6db85069d1b 0xe9e1d384629b6f 0x118c5e183c11441)))) (q (q (q (w 0xb742454e8f86b2 0x9ba749ce790fe6 0x84c55c80ad016e 0x6bc0f081df058e) (w 0x1b0c40e871919b2 0x24bc1ee873f073e 0x20145608603150a 0x20943dd883105a2)) (q (w 0xd6429281d3000a 0x39407580e100f6 0x2ba05bc0ed0fe6 0x1ac43378be113e2) (w 0xc8c2668e9313ca 0x20944188e790fe6 0x39e43f98525000a 0xde44f3882c84df))) (q (q (w 0x144c39c86b909a6 0x10141ee80490a36 0x9bc1ac8a85125e 0x118c25884bf0246) (w 0x2094137807b06b2 0x39e43f98525000a 0x34c457a426f9d26 0x2de05b826e8e33)) (q (w 0x9be2ce8cbf1185 0x12d626d84b51531 0x314239cc4db1bd5 0x13fc54c4ab984b6) (w 0x1c040148bab0cb6 0x1c0c39f8b330726 0x2ebc0808c190826 0x21742378617088e)))))) (q (q (q (q (q (w 0xccc400836f09b6 0x184c4e5470388ca 0x2a1257acbc31d1e 0x33e2599c7f5083a) (w 0x38d447480e10962 0x1ac41ac85e30a4a 0x2eae40089ff1002 0x2cca57ac35915e9)) (q (w 0x94409b4b339756 0x200c044808b0efa 0x53401f855d15ca 0x1e1c38c851d02a2) (w 0x102407083010962 0x2a6c59c892f0a5e 0x24dc7248c1711fe 0x178c0e987bd0b0a))) (q (q (w 0x39cc32881030b22 0x195c6f385251666 0x23ba09bc7f90536 0x40c14d48038962) (w 0x4dc5438b328537 0x17240d68550950f 0x3dc21f847e8b93 0x2eae3208e889667)) (q (w 0x18f25d7c6251ab5 0xe7a255c4ab01b6 0x16846654c1799b2 0x1a0a60cc76f073e) (w 0x32fe33288ef07ae 0x1be24c5c08b1315 0x86457e4c0b9816 0x27540758c5f17c6)))) (q (q (q (w 0x2cec2c8817313a2 0x9824e8c3590cca 0x44c2a18d910c4e 0x1ec1c983530f42) (w 0x1f643de8adf06d2 0x2c8a130c7f70ad2 0x16a43be8ba70342 0x19746808625089e)) (q (w 0x15a424b84d51d1a 0x224426987a10a46 0x2e5c246810c8efb 0x378c1128c070ed6) (w 0x15145c486451922 0x148c2b484970bc6 0x1df4400410d8fee 0x1fdc130855b021a))) (q (q (w 0x168c67a410d8b86 0xda41aa825f04ca 0x24245118c510bda 0x2e243fa848d083a) (w 0x44c5e4426180f6 0x224419384d30f42 0x9840198801112e 0x1fcc2e1810d0ffa)) (q (w 0x43616b87d90536 0x34042c784cb1735 0x1024445848f1996 0x24bc4858353080a) (w 0x150c1b4837b0c4e 0x1f6429186530ace 0x125e3d084f70fe6 0x17ac2adcccb1115))))) (q (q (q (q (w 0x18942a045eb8812 0xda41a9858f0cba 0x17ac1ca8b7f0bda 0x6a44d281df02fe) (w 0x13dc26987a1092e 0x1ec29182611122 0x1fcc3fb88650fb2 0xda42f2890a892f)) (q (w 0x1f6444581c31996 0x2e243f988650cca 0xb5c08684970b96 0x2a620e1c4f70536) (w 0x21540b645eb88b6 0xe7c1b483870de2 0x58c09483d51a6a 0xc9c3d0811309d6))) (q (q (w 0x13dc40a81c310be 0x172c432866500f6 0x1ff43ec8497186a 0x1fcc08686530576) (w 0x2e2416b87ff0536 0x2a641b485a28387 0x1fd424684bb1212 0xa6c3f987d90386)) (q (w 0x70e3fe8b8905ae 0x14045e886fb0785 0xd6c2b385a30352 0x242451185cb06d2) (w 0x1fd42468261083a 0x1ff40e188010066 0x1f6403d85230ca6 0xa6c3f987f7021a)))) (q (q (q (w 0x30620e1cb8905ae 0x65440086fb07c2 0x84c1aa835b1bc6 0x784485839302fe) (w 0x15740d4836903be 0x70c2f185690abe 0x1fdc291810d00f6 0x43616b87d90ca6)) (q (w 0x78427e80ad0849 0xde4024804b024a 0x1ddc39a87471302 0xf7439d873f0e12) (w 0x1ec5428603125e 0x1514560866506b2 0x277446d4195950e 0x1db439a8c2306f2))) (q (q (w 0xf740a1873b0e7e 0xcc3fa41c38ac2 0x392403d892f0386 0x2a1c0ca8801126e) (w 0xb5c3ec810d0a4a 0x8ba086c5450536 0x16ac6828197006e 0x70e3138692832b)) (q (w 0x12f428083bb0cfd 0xdde357837684c3 0xddc411848d03d1 0x4cc25d8801063a) (w 0x13dc3de86551182 0x1fe45c487a1066a 0x1c0c3f941e9821a 0xf5608687f906f3))))))) (q (q (q (q (q (q (w 0x12ec58b87951001 0xf540f484d3094a 0xe142b941e98f42 0x44c0b3809b012e) (w 0x107c3c384db0fe6 0x7a4281850709a6 0xcd45c484f7021a 0x24472f41e98f42)) (q (w 0x4345c48167091a 0x44c32a833509ee 0x10745fc87fc8123 0x24426984a50a02) (w 0x38621eac3d50f42 0x12344584425821a 0x44c4d685c50c22 0xcd427b84250fe6))) (q (q (w 0x4343fc8b890f42 0x7a60f483d509f6 0x24425284bb16d5 0xf540f487fd06f2) (w 0x2463d0810d0ff2 0xcba0f4c35516fd 0x96c56a81e10352 0x113425685f6865f)) (q (w 0xd241808bbf0c86 0x1f640b1807b065e 0xcd416b84eb0226 0x200435c87bd0f42) (w 0xa6c3f987f50066 0xb5c19d429b8122 0x43414d80910fea 0x2e2417080919712)))) (q (q (q (w 0x1cfc40e8bea821b 0x2a6426b80910fde 0x7a620981e88537 0x135c3428b0b0535) (w 0xa6e25d8a9909ba 0x186c2318e671465 0x1fbc4678c1b077e 0x87433284bb0122)) (q (w 0x6bc0368bd0865f 0x2443f786f70d86 0x137466c83c28677 0x8c01581e286f3) (w 0x10962cc855287ab 0x393a24bcc731195 0x21ec3f744a58362 0xcac65f45538122))) (q (q (w 0x168e04887ef0976 0x1a0c477821d0535 0x23bc2f1832f0cca 0xa6e3fa86650d06) (w 0x148c2b68c7f181d 0xcf42e68c7d0ca2 0x170c14d87fd1046 0x199434188ef112e)) (q (w 0x1fd445a8a51021a 0x14e214dc0910fde 0x1944291855d160e 0x229a197c5c31046) (w 0x30cc19ec6a10c26 0x22d42928645065e 0x1c0e3fe841d1002 0x24543a3c11f1445))))) (q (q (q (q (w 0x107428387f7126e 0xcf456247778ffa 0x1ddc381856d1046 0x294408680910fde) (w 0xcf62c7829b0fea 0x86c30d8a331b6d 0x1fdc48a888d11b6 0x1dde2f180910fde)) (q (w 0x170c35782871a0d 0x200408686130d42 0xcf43bb85250bc6 0x1fd452888b50536) (w 0x1c243b3859e8efb 0x1ddc292877d114e 0x22d4528833d0bc6 0x31a219ec29b0fea))) (q (q (w 0x31a22cfc0c7156e 0xb2416281b9052e 0x324429c851d0b3e 0x120c1a985770c8a) (w 0x236c22f845d0fee 0x200408680910fde 0x7c510459f8bc6 0x1dde1c783930826)) (q (w 0xda42a689f30ff1 0x2a6c3bb87f70352 0x1a840238c69074e 0x184c22282c3058a) (w 0x22d4528859f0c36 0xa6c04887ef0fea 0xa343e9459f867a 0xdec0d48d010586)))) (q (q (q (w 0x1c0c2ae855f0b66 0x1944291856d0c8a 0x2a6c2e188230fee 0x167c3fe841d0bda) (w 0x1fbc14d8801067a 0x1fd4528810d0122 0x288c054826a8537 0x169438383550e2a)) (q (w 0x31442f68217199a 0x141c28084d70d3a 0x291a19eca51083a 0x1014283850109a6) (w 0x1fdc241857716ea 0x20043fe86af0fea 0x86c6644483821a 0x120c54d888d1616))) (q (q (w 0xc9c08681d3067a 0x1fbc3d0832b0652 0xa6c3fa85a30122 0xcf626b8c7c8537) (w 0x169c50181f712d1 0x178c25d88010b1e 0x12c425d88011762 0x1c62241c7f50536)) (q (w 0x83457a86111396 0x20340e98d2f00e2 0x254c511804508ca 0xa6c24187fd083a) (w 0x15142cfc7f5021a 0x2e243fb857d126e 0x85c2d245a38906 0x17c473a85ed0656)))))) (q (q (q (q (q (w 0x15b43bbc823158a 0x12ec25c85a30a4a 0x2443f7810d0536 0x1fd424187fd083a) (w 0x1fbc2a287768b47 0x1dde3fe841d0122 0x1694197821718a1 0x14943fe841d0b1e)) (q (w 0xcac19488010c8a 0x34023bec0910fde 0xcbc2ae85b306f6 0x23443be85ed0b86) (w 0x19143fe841d0f42 0x1fe429186511002 0x532197c5250eee 0x1f4c09d8b79180a))) (q (q (w 0xe3c680831306a6 0xda41bd81c10146 0x16cc2e1855d0abe 0xcbc5fb87031866) (w 0x1944580852317b6 0x149432287770ff2 0x200425984b90f7a 0x43414d84b10976)) (q (w 0x1fd424187fd083a 0x1514516432f8b46 0x2443f78ac517ee 0x23542cf45a38ffa) (w 0x1142d183290656 0x1fdc49b89531446 0x120c3fe841d065e 0x119414d84b90966)))) (q (q (q (w 0xa6e3fa80910fde 0x31f45d289b71185 0xca419583ed04c2 0x1ff420e885f096a) (w 0x2443f7866509b6 0x120e72989be865f 0x4343fc85710aa5 0x1fbc42f832f0906)) (q (w 0x136c19988010122 0x4363fa829b0fe6 0x254c5e183691c41 0xcbe112889c8537) (w 0x4346cc8e1b0219 0xed422384968907 0x11bc448886d1bd6 0x145c2698c4908d6))) (q (q (w 0xccc08088010f42 0x1ae42f184830fe6 0x11be04887ef021a 0x4343378d43126d) (w 0x48c27185ea8907 0x1cfc386881d0ea6 0x13dc081835506b6 0x2443f78077021a)) (q (w 0x20046398b890ffe 0x1dc1cb83950906 0x10cc3218787091e 0x11be086846f080a) (w 0xe9c241c0fd1ac9 0x11bc266810c892f 0x182c5fa8348896b 0x23bc170858f050e))))) (q (q (q (q (w 0x200433286830602 0x24408686b9096a 0x2e24237812b0962 0x1c7c73e83068257) (w 0x39422d833b0d06 0x3a2c2128b7f0246 0x2443f7813700f6 0x2ac209bc12b0ffa)) (q (w 0x10962f685f1042e 0xc9c0648b290475 0x1fbc3fe810d187a 0x159a237c12b0122) (w 0x2154328855d03da 0x17b43c385c31046 0x234428b84051886 0x37242c787a109d6))) (q (q (w 0x133418e86b10192 0x1ffc08688010666 0x7b609587fd1712 0x74c2b689d10fed) (w 0x332a25ac12b0ffa 0x30d44d28c690bce 0x159c0d484b50fb2 0x3e424286370aba)) (q (w 0x172c2e180f701fa 0x1ff404887ef0ca2 0x154e5c481ed0256 0x4dc09185e50405) (w 0x1514332807b186a 0x4ac3fe86510b86 0x282c3fb42039712 0x80c3ec89d1096a)))) (q (q (q (w 0x7b409587fd0aa6 0x4346cc86510b86 0x80e5c487ff10f2 0x4ac3fe8a8713a1) (w 0x163c1ed855a896b 0x15b40cd853b1aa2 0x39419d86ea8aa7 0x494091833b82da)) (q (w 0x154c3ec807b13ee 0x11ec07b801d0c6e 0x1ef423e88c51c82 0x40c332884109ee) (w 0x134c25a87f70ca2 0x379c09587fd1122 0x1ffc10187a1021a 0x31d22a9c1ed1712))) (q (q (w 0x1e1c04d80990bbe 0x189423989f702ce 0x2e2409587fd0122 0x11ce0e985230ca2) (w 0x49409184210675 0x11cc24280f7026e 0x199427b8009003a 0x1fdc32883270a8a)) (q (w 0x379c03d8553096a 0x4ac3fe889109a6 0x80c44b87a1021a 0x34a209bcb8903da) (w 0x59c312847313ee 0xc9c09b850d090a 0x134c25a87f70ca2 0x379c09587fd1122)))))))) (q (q (q (q (q (q (q (w 0x2e2410188970f42 0x32fa09bc55303da 0xf6c445833b896e 0x4dc3ec856d1aa2) (w 0x194425a87f70a46 0x210427b81031bce 0x43444b832b0cca 0x7b409587fd1122)) (q (w 0x1ffc04887ef0406 0xcac19d41379712 0xcee04887ef0407 0x9ac09180a90241) (w 0x1c1c38787151c0e 0x15542cc82c10372 0x31cc62f8c6b19c6 0x2244081833b1116))) (q (q (w 0x225c42083290656 0x1fbc09b87f91046 0x1ff408684f70122 0x19945c487ff0256) (w 0x2e246f3413783da 0x46c73e870a83db 0x17941ca8a7910c6 0x332c59e8e6f0b32)) (q (w 0x173408684f71116 0x1ff404887ef0b96 0x1edc232885f0256 0x7b60f6813706d2) (w 0x17342cc8d6d1531 0xcee09587fd0b96 0x8544d0816d19b1 0xe7c45084738de2)))) (q (q (q (w 0xcec46184b59996 0x1fbc2e585cd09ee 0x43409587fd0122 0xca409b83690f6e) (w 0x2443f781ed0d3a 0x1fbc101889683db 0x2b8a101c1ed0122 0x1664383871500f6)) (q (w 0xf8462f8c6b072a 0x224408182031116 0x225c42083290656 0x2443f7866503da) (w 0x2e243ff810d09ee 0x4dc1b4812b0ffa 0x66c5278b7a83db 0x1e1c3228b791886))) (q (q (w 0x1dc1a989370fb2 0x10141ca838f1216 0xe041b484eb0a2e 0xccc09b837b1ac6) (w 0x7b4400810d0d62 0x2884230410d8f42 0x7b423788008407 0x153c30886a10582)) (q (w 0x4343fc88230aaa 0x1fbc095813706d2 0x4364a680918122 0x4ae26184c9015d) (w 0x26a209bc3bd127d 0x15a459041ed86de 0xca417943338a46 0x41219dc66d052a))))) (q (q (q (q (w 0x1f34443410586e2 0x139c2768aa886e3 0x13c42778aa8877b 0x16c60880c088df) (w 0x344a027c75f009e 0x12ec22f405b85a2 0x110407f88470a1b 0x11bc41383bd1066)) (q (w 0x32ec404805b011a 0x134c046846f104e 0x28ac0278aa880b7 0x37c40b381350262) (w 0x16c044808d02ca 0x13e3e6808b110e 0x1d7c33982a313bd 0x25c554820f133a))) (q (q (w 0x221c027809b0132 0x224046808b0f9a 0x16e09b88a0809f 0x25240bf8917045d) (w 0x9fc19a88090cca 0x12c42638147108e 0x154e0788091009e 0xfa44508d390d09)) (q (w 0x3a122adc85f0d42 0x1f3455483710aa6 0x8ba1b8c09b0262 0x28ac1e9880918de) (w 0xcc47428335133a 0x24402787cd110e 0x4c407883710aa7 0x26740a443718132)))) (q (q (q (w 0x13c3e6809906e2 0xfc455443718262 0x88425080bf078e 0x8863e681490296) (w 0xef42378e771c5d 0x154a2cfc161009e 0x167c1e380bf048e 0x13c0b08221028e)) (q (w 0x58411080f11d0a 0x4c402787cd06e2 0x88619b899c828f 0x13c3e6814701b2) (w 0x12841e38aa8828f 0x2fc06983f10296 0x26413a816502be 0x4c402787cd133a))) (q (q (w 0xb7c04140d3828e 0x1a141f08500848f 0x91c35d89290bc6 0x2624182845f0886) (w 0xed426983490186 0x91e42388331552 0x26241828e7b1251 0x2cbc5d242758886)) (q (w 0x9d422f437190d2 0x211c1238a2b05c6 0xed41e384cf1066 0x134c04d8aa91a9e) (w 0x12c4250809101c2 0x22040a4816302be 0x51c06980d9029e 0x13c3e680110262)))))) (q (q (q (q (q (w 0x36625d88f081a7 0x8b42dd414789a6 0x132c21783d901ea 0x13c1b381471066) (w 0x178c33b82a701a6 0x91e689850c845b 0xa9c11683bd1066 0x91e1538246845b)) (q (w 0x10cc13ac28b017d 0x8b442182471066 0x34c3af8097009e 0x13c07a8b4c845b) (w 0x11bc26782a7048f 0x133c12343bd81a6 0x211c07f882708de 0x8b606982a7045a))) (q (q (w 0x8b422083bd104d 0x210c2188274848f 0x20cc04b804f028e 0x1104413846f09d6) (w 0x211c069875f045a 0x221c6f8404f848e 0x26b2069ca2b04fe 0xa5c72a4147938a)) (q (w 0x91e18a8090845b 0x243213ac3f91061 0x3b45f343bd8a9a 0x189c31088f687e3) (w 0xcdc2d58be88a1b 0x17022a9c33f110e 0x17e4674459f8686 0x16ee18e8bec8b47)))) (q (q (q (w 0x77a2e0c81d1595 0x3f439b86dd0236 0x2394654832901f2 0x139c2fb45eb8362) (w 0x6dc47182428bef 0x6de195823f0ba2 0x90a2fcc2f51039 0xc0c548424394fe)) (q (w 0x39f411c8d948c87 0x3112339c2c7058a 0xa3c43e82c70472 0x58c1ff815e8e07) (w 0x1dde168809087ff 0x2e423becd6d08bd 0x230a3c3c58f06a6 0x110c34247958b1e))) (q (q (w 0x62422f8463026e 0x24a43418923043a 0xc8404847a18cca 0x169c13b860e8643) (w 0xaca3dec6af0ad2 0x1f3618288c30436 0x182a3ecc0ff0f4d 0x3fc41247ef9432)) (q (w 0x1fd608188268fe7 0x217c3fbc7071241 0x1ff60088cb68ff3 0x8040088bd91c51) (w 0x192c01c81a501ea 0xd92008c56b0a46 0x228c114891f1752 0x3d406a82df034a))))) (q (q (q (q (w 0x190401d82b70072 0x177a3ffc56b0a46 0x10044c348018d6a 0x10061008af30bbe) (w 0x11e42e18bcf1025 0x2014403856b0a46 0x201a406cb590d6e 0x148c35985f508f2)) (q (w 0x177c71445f58ad6 0x16fc411c201102b 0x2f5429d83cf0bea 0x2b941bd8b590c82) (w 0x192c291856b0012 0x152a42ac80d05be 0x19040d08ba70bea 0x2c545ac88550346))) (q (q (w 0x148c2b5800915ca 0x17ba2a5c2df0c96 0x95c05e878904d2 0xbc2e1854b0496) (w 0x1f6c407858f006a 0x2d642fa85bf0792 0xb7c32081a1174e 0x21540d185230ad6)) (q (w 0x11e435b8806817b 0x2d642b58523017a 0x1da461c87a2817b 0x38a42af88070392) (w 0x15ac291864b08f2 0x152e05e82df101a 0x24642fac2010349 0x95425d866505f6)))) (q (q (q (w 0x178c35b82dd100e 0x15ac29186410c96 0x2f416f881316b2 0x1aac5ac89850a96) (w 0xa943e940bd96b2 0xbec67d820b0a97 0x2c0048ae5134e 0x203672185231b62)) (q (w 0x16cc2ef8201174d 0x2036291880d0742 0xb744068c07065d 0x190432586ab05be) (w 0x15ac291847909ee 0x301c587432f817a 0xad2406cbdb1ac2 0x121c7214855980e))) (q (q (w 0xcbe05e832f100e 0x33ea02fc05f0c19 0x17c1e985d7098a 0x1836291850b1942) (w 0x33ec187813b0299 0x1f042d585a9041e 0x183c01e8d788277 0x168c09d891f0a76)) (q (w 0x18343ff85d70bb2 0x2f4359852305ba 0xfdc32586410ad6 0x192c35982dd0c1a) (w 0x201c243856b0c82 0x68c5d3413b817a 0x234c2df83650a76 0x8040e483830742))))))) (q (q (q (q (q (q (w 0x148c714855f0aba 0x11046d9891e8393 0x12ac18786748707 0xe0c5bb814b02a2) (w 0x201429182dd1a16 0x15ac40384870276 0x2f43ff864b0c82 0x342c43f413b865e)) (q (w 0x201409d82dd0962 0x2f605e8807090e 0x2f209dc05d02cd 0x183c2ef40bd85be) (w 0xd941d083c51002 0x33a45d3803d0402 0x245c187c641123e 0x190433284bb1232))) (q (q (w 0x2f423c832f1026 0xb7416f856b0a46 0xcbe3208854817b 0xe0e15780e318b9) (w 0x22ba05ec2d90179 0x3a2dfc6a9090e 0x161c41e436386c6 0x1b3c6858da68c1b)) (q (w 0x181233ac809127a 0x181616f87db1cf2 0xdf205ec0bd1012 0x1ffe3b486cf8222) (w 0x21566ee8e79104d 0x21a61bd84f10909 0x1ec2828aff0729 0x16002809090db)))) (q (q (q (w 0x2f243cce791065 0xb5404840bd85b2 0x132c262800e85ab 0x21fe73c879e90f7) (w 0xb7404848818f56 0x175c1bd843c9163 0x234e70a8148918b 0x23561b28b4f1ab1)) (q (w 0x2c2a548e38012 0x2b941d08db48a97 0xbee29182fb0bbe 0x226a47bc6b516b9) (w 0xa8c59f489b9332 0x142c1fb42a38ce2 0x2f415d864b00be 0x17e5ac856b0a46))) (q (q (w 0xb22285ca2f0be5 0x2e8a116c2c5045a 0x24661568917860a 0xaec32585dd05f5) (w 0x245a17dc56b017a 0x2f52490c0e701de 0x159451a493792ee 0x5a22b2c641174e)) (q (w 0x353c1a6493f8262 0x5472b487b90f6 0x132c6a784c5129b 0x25de05b882692d3) (w 0x35624a6c0191299 0x261629181c91b3a 0x26a65658b550e7d 0x29ea4dbc66b1115))))) (q (q (q (q (w 0x222a4dfc37b13c6 0x148c49b49c587d2 0x166465749378ad6 0x31f24e8c2c5045a) (w 0x34c458449d58b96 0x36c24eeca571586 0xb7c42a454b8a96 0xa9242ac8b101fe)) (q (w 0x2cfc6a882f70ffa 0x19bc2538d430d1e 0xaec1fb83fd0282 0x15ac291863f017a) (w 0xa9c42a84890d52 0x1e9a17bc64b1162 0x322c02c8bff02d2 0x12ac6a88cb700ba))) (q (q (w 0xaec0a0866f1a86 0x15ac291863f017a 0xa9c07f88550912 0x16617b864b1162) (w 0x2f40b4ce130d1d 0xfda17bc8b10c7e 0xbdc338820f0bba 0x1aa44b387c700b2)) (q (w 0x2154244856b0a46 0xb7c5d3405981fe 0x18fc4b380590b66 0x22c4153856b0a46) (w 0x16642a84890d52 0x15ac2918c791649 0x22c463780bc85ef 0xbe41ff87a687ef)))) (q (q (q (w 0x114c08b8b3f054a 0x2f541b2800b0012 0xbdc34384ab07ee 0x16426184c90256) (w 0x2f415d864b0912 0x22c415380ff0c7e 0x26ba02cc8550a46 0x36c423a85b50146)) (q (w 0x18fc1d288b905ee 0x18ec2b5852300b2 0xa9c152800b01b6 0x45e05e82bb1162) (w 0x45c4a683d10295 0xaec06d82a501ae 0x35e05e88b1054e 0x25342d982df0ac9))) (q (q (w 0xa9c32580d70fa6 0x148c31f8b2b1162 0x253206bc0590ad6 0x35c08bc4c7099e) (w 0x1a9c406832e81af 0x1ea2095cd490c7e 0x11dc23a8763127e 0x2ffc6a882570062)) (q (w 0x28c1078ba1173e 0x18fc3258bdb1602 0x35c6a4856b0a46 0xc602c84870256) (w 0x2e9a051c54b1299 0xc405185b31046 0xa9c05e82bb0c96 0x148c02c863f1162)))))) (q (q (q (q (q (w 0x2052018c12b0ad6 0x148c05e82bb0c96 0x12ba051c20b0ad6 0xbf46a88475022e) (w 0x148c31f864b089a 0x4ac01886710ad6 0x113c15140d780b2 0x24dc592819b0696)) (q (w 0x2c0406b894d0b66 0x16431f80310146 0xbea018c12b1a92 0x121c4d3855d05be) (w 0x4ac2b585230c96 0x16401888b1054e 0x10042de8bba8063 0x26c21e856301a6))) (q (q (w 0x45c26789a709e2 0x258c64784848147 0x175c37280d788de 0x234455489a7118a) (w 0xaec32587ab17de 0xc402c8487017a 0x4ae16f86a70ade 0x1e140a5c16b024d)) (q (w 0x342454b82a392c2 0x39e443f88d117de 0x22c407680590256 0x39e43f0412b85be) (w 0xb7c09582a59066 0xc402c84871162 0x21bc2fc89a88257 0x3b448a84b30972)))) (q (q (q (w 0xbe6038898285ef 0x1c2c2e585950bd9 0x207443742fb8e7e 0xca419582f905f6) (w 0x245425c84b305ee 0xd5a17bc41d01da 0xbe6194832b1b2a 0xbe4162811d072d)) (q (w 0x3b415882f7083a 0x1fa43f18359051e 0x269c06b80a285ef 0x11e44a686371b92) (w 0x221c19b84011b56 0xaec3258a2b0692 0x1aac16f801b090e 0x164468812b063a))) (q (q (w 0x28e05e80310f56 0x1a3c34684cf0445 0x197c05186710662 0x18fc0b58791063a) (w 0x39e43d5812b0d56 0x1ec09388b10062 0x4ac16f80ed05ee 0x2f445886770062)) (q (w 0x35e73c87e88147 0x20cc73c82df0fc1 0x16424388b10146 0x1aac5ac40318062) (w 0x389438540598062 0x60453340a3851e 0x5d4184412b84ca 0xbbc40e871f1596))))) (q (q (q (q (w 0x28941ad83550256 0x22c416f82f710d6 0xc46148677017a 0xb7c06b412b80b2) (w 0x30a4458812b1086 0x346202cc0590062 0x13a43bf847d01ee 0x3b44a680d786f6)) (q (w 0x15e4440412b915e 0x2d6442a82a50256 0x30a445882df0d56 0xb1a018c0590062) (w 0x24da02cc28f1232 0xa9c46a88010bea 0x148c32080311162 0x29ac16f812b8ad6))) (q (q (w 0x2d64595856b0a46 0x2c044df812a85ef 0x192c17b844f069e 0xc43eb80bd0576) (w 0x2d64595856b0a46 0xda448488588257 0x192c3f68ae511ee 0x190401880bd0576)) (q (w 0xb7c004856b0a46 0x39e44b6412b8256 0xc409582f7908e 0xc417b412b9162) (w 0x2fc40b142f79162 0x11c423b847517fe 0xb7c2918255134e 0xa9c05e82bb0c96)))) (q (q (q (w 0x15ac32080311162 0xc427b85e30f6a 0x4ae17b8b2b0256 0x221c2d5830f1645) (w 0x26742d187b50692 0x216435a85d905be 0x1f5c45882a70256 0x15ac29186410062)) (q (w 0x2472095c2f71656 0xbe645882f78976 0x3b417dc35b08c5 0x3e46f080a285fb) (w 0x1f8c17e82ef0147 0xfc4182830305f2 0x4ac05e82df0976 0xc3c29d42fd9162))) (q (q (w 0x148c32088b1054e 0x2cac345830f8ad6 0xbf409582df0976 0x11f41f78aa88257) (w 0x1eac27585791392 0x1dfc68c42fd81ee 0x2aa42bc87aa865f 0x3b473c82fd065e)) (q (w 0x121c35b89cf1162 0x1f8c2bc887e85fb 0xcc406b8d088663 0x22c407689cf05fa) (w 0x22c415286b7090e 0x2b843d440d785be 0x24572837b18a6 0x2f5449b803711aa))))))))) (q (q (q (q (q (q (q (q (w 0x21ac0bf83010076 0x2f415d864b1292 0x19044588031054e 0xb7c06b856b0a46) (w 0x121c35b8b58854b 0x35e09580d7054a 0x4ae4bb82df0fbd 0x228c0a842a581ae)) (q (w 0xf445ec80110012 0x26140e484cb126e 0x22c415380bd0576 0x148c32080d70062) (w 0x192c15282df0ad6 0x2f642d488e28023 0xb7c008805f061e 0xa9432085230ad6))) (q (q (w 0x2f415d864b0d6e 0x35c01888b1054e 0x442448e3a8023 0x95202fc64b01ae) (w 0x1e9c16f805f013a 0xc405e82bb0c96 0x2cac2b585230c82 0x4ac06b8011104a)) (q (w 0xcac69c401181ae 0x1c2c7138dac8063 0xa3c08082c70356 0x2760768a3880bf) (w 0x2f445880d78202 0x36e402f40118022 0x13ac413405f851e 0xaa451d40bd8f56)))) (q (q (q (w 0x72632689b08257 0x35c2152c4271a11 0x3712154c78512c2 0x1a3a17ec44d09de) (w 0x364a187c6911c62 0x1f943f483318b8a 0xfde0f687de87a3 0xe5c1b684131441)) (q (w 0x48c03480fd0726 0xd6414782b1031e 0x1a443f6443d81da 0xc04258858f0cfa) (w 0x3b41ab84631c66 0x299455a888688a7 0x25843cf817f0516 0xa3c21e80ed0562))) (q (q (w 0xb6416e86050122 0xc7400887e50f72 0x10f63f687e10d6a 0xf1c1f984c71a11) (w 0x169c13b860f0c0e 0x10f43f18575056a 0xad635a87b90fda 0xc042a98a650545)) (q (w 0x24407689890f3e 0x443dc84bb05ba 0x15d415a87e10d6a 0x1f8415a82f90fc6) (w 0xad64b083968547 0x2eac3f1835908a5 0x1ad400887e507ee 0x24416c87db0546))))) (q (q (q (q (w 0xfdc3ed42a385ba 0x443f2846505b2 0x342407b832e85f3 0x121c07681c908fa) (w 0xb7616e80910d6e 0xb7424a836b1cc5 0x121c4e484eb0af2 0x4417c87df0c9a)) (q (w 0xe946e642dd8d6e 0xb7616e879e85f3 0x135c5b88ba51ba5 0x16642cb89e709ba) (w 0x443f2841d11da 0xa8c3f482dd0fc2 0xc7455c8348865f 0x1fa435582dd0fc2))) (q (q (w 0x1a8419387ed0546 0x1fa400887e50b8a 0x12c45a843a58546 0x1b2c37c8c12878f) (w 0x10f618a8a4887ef 0x163c34686630749 0x4431f83d1063a 0x1aac15182dd0fc2)) (q (w 0x30ca151c32f0fda 0x1074528850109ae 0xcbe1458b8a85bb 0xc0418a886b0121) (w 0x5446a582e0862b 0x1c40748122874b 0x114e08187de87a3 0xf1c2d688d11a11)))) (q (q (q (w 0xc1a1e3c5e31bfe 0x1c6c29687210d8a 0x11be10e81370d0a 0x11bc238c0ed08c5) (w 0x217c5d284d888df 0x11e62fb879e88eb 0x186430b852b12b1 0x115c280448981da)) (q (w 0xabc22c852f0bca 0xcc16887e10122 0x23fc17587ed0c3a 0x1f6c3368a9d0d46) (w 0x14042598ccd174a 0x1a7c2e685cb0bca 0xb462ca85930d46 0x19b4335869904cd))) (q (q (w 0x4c4047875a84cf 0x1b2c01f879f1cca 0x2a54450870f07b6 0x5440a682670be2) (w 0x14b40c780e101ce 0x164c2f182ad055e 0x19b433586150b2a 0x12c43f682d1063a)) (q (w 0x2a542f8408f8a02 0x23c41582678b9a 0x1074168866d0b2a 0x23c06487e0811f) (w 0x23e2c8858f0fda 0x12ec269829b18a9 0x135c26e841d0a0e 0x33406780f7157e)))))) (q (q (q (q (q (w 0x20743ed865510c6 0x484565812700e2 0x252c684429b931e 0xa0c54780c30862) (w 0x11b4045829b0fd2 0x3dc40e87db0caa 0x484031807112c2 0x134c27b87b9024e)) (q (w 0x2b2c3cf898f0cae 0x30455080828507 0x2e40298e628537 0xb46433808b130e) (w 0xa6e4338e630535 0x1e7c443813502bd 0x1740608431092a 0xa2c168829b00a6))) (q (q (w 0xda43dc88670552 0x59c02e829a82bf 0xaa4628886704b6 0xc9c0a3879f09a6) (w 0xda42a786110d42 0x1f940af87e90b8a 0x35401c875a80bb 0x2342a08151029e)) (q (w 0xc743228d090b66 0x12c425d87ed11a2 0xa0a06ac41d0a02 0x2884698845f09f6) (w 0x35426b84dd073e 0xd6c03587e30a46 0xe544a9835306aa 0x1f7c154841d071e)))) (q (q (q (w 0xa8c3f5879f0206 0x39b43df88ee81ab 0x135c33284bb0f6e 0x301c6f9414789ba) (w 0x15a40a387ed0c8a 0x2f7a0afc7e90fc6 0xe3c035841309f2 0x13740af83591256)) (q (w 0x28845498bc282bf 0xe3c03584070826 0xd6447d892b0286 0xa6e1e38b1c8507) (w 0x224447785c31275 0x140420287bd0fda 0xa0c3f185690536 0x3543f4828b02be))) (q (q (w 0x1f7c3cf837b0702 0x17415487b90206 0x17615187eb06d2 0x13e438687711301) (w 0x3b470e40d5880e 0xa0e274851082bf 0x13a421384cd1c35 0x2c2c59a820c8537)) (q (w 0x13c468442a98c06 0x24222cc4a1078f 0x1884506429f853e 0x386c61582a48943) (w 0x29dc2f842a58d72 0x23fc1c144a78b9a 0x19944cc83030522 0xc6e357831a8957))))) (q (q (q (q (w 0x3a12257c21b1385 0x221c13f898702b2 0x4dc20a83968a23 0xc7e18f80908a57) (w 0x2420cec19d0121 0xae4048430d861a 0x3d615380f48573 0x242079c0f30121)) (q (w 0xadc04840f181e2 0x152e3238090856f 0x2422b2c6490121 0xb4c04842db85b6) (w 0xa7614e809085a7 0x242188c3110121 0x67c04841998332 0x68e0d18090833f))) (q (q (w 0x692170c2a705c1 0xc8c04841a5854e 0x15ae44a80908647 0x24206dc2a701b5) (w 0x298c048456f93ca 0x37e06f80908baf 0x2422faca450121 0x1d140484605943a)) (q (w 0x183e46f80908c0f 0x242323c8bf0121 0xfac0484649964e 0x192e600809087d7) (w 0x3432343c2a71a1d 0x345404846a9854e 0x1c861538d108dcb 0x2423a2ccf30121)))) (q (q (q (w 0x2f14048477f8f76 0x89615382248f77 0x2d3a3deca590121 0xc5c04847bf854e) (w 0x1ff615388a2862f 0x242400c2a71c89 0xa9c1e5480d91ea 0x16de2db80908797)) (q (w 0x24240acd4b0121 0xa9c2d148239d0e 0x21561538db08b47 0x19d2199c3330121) (w 0x10f404842a7854e 0x8c0108d368123 0x2960ae80a48047 0x283a0aec26903c5))) (q (q (w 0x139c3d3443d81fa 0x2f8428a8675815e 0x195c24584cd0d62 0x21fc24589f090ff) (w 0x21fe18e86b10cae 0x317c6658d411135 0x156a440c6650b22 0x2b04440455b967a)) (q (w 0x209c56088a09103 0x65411e83e9167a 0x221c47286a110be 0x1ae41438349064e) (w 0x162a0cac6650f8e 0x239469c8b7101fa 0x1e2a3e3c66510fa 0x19405480ab113e))))))) (q (q (q (q (q (q (w 0x196090812302da 0x2074015865908c5 0x1c2c373870100ca 0x20b43e3832b0d8e) (w 0x13dc33287a7032a 0xc0414780ed03a6 0x9d443583050606 0x196402894910fe)) (q (w 0x199435089c510bd 0x19603282da8153 0x8644ee8a1702d9 0x31f41cf86ed0d02) (w 0x19945d28be30e36 0xca419584bf096e 0xf84639890a8157 0x2732055c0ab032b))) (q (q (w 0x139c057842d0916 0x20b435c8c0d09da 0x1f7c32b84f70156 0x21fc13a84b100ca) (w 0x12fc05488050f4e 0x21fc13a84f7096e 0x1d5407588368157 0x306c27184630c36)) (q (w 0x296a273c39b026e 0x1c7c60c83070a4e 0x8b407e881d1a62 0x110c59e841b01d6) (w 0x201427b84e70152 0x23bc10e80650fbe 0x217c1f480ab0d06 0x21fc13a86650d42)))) (q (q (q (w 0x239449087a089db 0x1a8442f83e909da 0x1a0c03287df100a 0x21fc13a86650156) (w 0x13b41708e6689db 0x87403288050cae 0x1994055868311de 0x23ba276c87f04ea)) (q (w 0x19940558683126a 0x1966402887f04ea 0x24844928041058d 0x1b439b4041851e) (w 0x10422f86dd088a 0xe52020c6650d06 0x77a036c3e118e6 0x48a380c6dd1242))) (q (q (w 0x61c1558755903a 0x1c2c32c80410e02 0x874402832b0652 0x1943ef86650d06) (w 0x21fc13a80ab11de 0xc0c490855a8083 0x217c10e866511ca 0x31c5108a888ab7)) (q (w 0x6bc61385cb0cf2 0x240473e82e7181e 0x34e42f385cb0ab6 0x165c02086a110be) (w 0x1a0c47784ed02e6 0x21fc13a86650156 0x10603287df100a 0x146c5f0842d0ce9))))) (q (q (q (q (w 0x1e82032c6b9181a 0x12c426584c515e2 0xb5c24587df00ca 0x9d40208657105a) (w 0x11d2032c0ed10fe 0x117c1ed84431116 0x13dc25889690d06 0x2ae43285e30cca)) (q (w 0xe9c3ee84b708e9 0x129c1ca8c730092 0x146c28a840509a6 0x219403d848b0156) (w 0x1f7c33280ed0cae 0x21fc13a804105ae 0x3a544f340c780ca 0x321c1e5867a85cf))) (q (q (w 0x27dc2b380af0f1a 0x189c31d82cb0bee 0x194c0e985e30c6a 0x332c44d40af8a46) (w 0xb3c0d481e10bce 0x1e9c5a48347015e 0x224419385c30b9a 0x20a43298e9510be)) (q (w 0x3dc06380ab05ce 0x10427b807b05de 0x209c43286570916 0x3b43e686651676) (w 0x1f7a055c87f04ea 0x10405580af85ae 0x31cc48580ae8157 0x21fc13a80ab07c2)))) (q (q (q (w 0x27a429e40ab8082 0x17c41ca86230352 0x7841a9817f0b1e 0x5744d0842113ee) (w 0x195c134807913ae 0xe52057c1d30bc6 0x226a063c1e113a6 0x5763328ccb18be)) (q (w 0x2ae02080ab0eed 0x1d92165c1810565 0x1dda084c10f0212 0x10602080ab00ca) (w 0x19614780a3058d 0x28e4bd89491161 0x28c055c3290e6d 0x239416380f901fa))) (q (q (w 0x25ec0d888b1051e 0x4441482df0fbe 0x43e0748d208147 0x604472832900c9) (w 0x29dc4884065830e 0x317c2f7834105ca 0x210444888971186 0x3c6e342cf8cca)) (q (w 0xc3415c42e7802a 0x2e9444b430d853a 0x18d420582b88797 0x22745be8e7f079a) (w 0x102e2b2831d0d5e 0x864581802b1afd 0x1744147881b0dba 0x2c223ac0ed0cda)))))) (q (q (q (q (q (w 0x5b413684630772 0xac0108025012a 0x1c5c36486f105ea 0x1d4c3ab875d0d82) (w 0x110c44584e30432 0x1a8c43580ed12b2 0x15342a484750c3a 0x23946368c950372)) (q (w 0x17442e785c5051e 0x25607f83f8804b 0x204c16b89a50fd9 0xcc4d287da8163) (w 0x9b44d287e084db 0x203c5c1878884db 0xc4c1a48287050a 0x382c01986b10f82))) (q (q (w 0x8e412080b104da 0xc9c118832b046a 0x111420482528163 0x11841c9838f096e) (w 0x31a4658423588c6 0x111420484151442 0x214c54642398886 0x1212102c2050f32)) (q (w 0x289a129c4810a12 0x2a0c446426d8302 0xf042d043b986b2 0x12ec020882487f3) (w 0xcf6253833c88eb 0xc0c4778a510a02 0x13b6332841d13b6 0x2392284c0a3105d)))) (q (q (q (w 0x17c411ec23d0482 0x6241fc424184be 0xfe60fc83b10fce 0x1f42034ca2100d1) (w 0x6040c386190b92 0x34ca2a4c2b3055e 0x2e1c224455b84be 0x136c0808cb3121a)) (q (w 0x98426c444981d2 0x17261348b1889b3 0x224a311ca9d1055 0x187c5d7465989b6) (w 0x11ac080832c8ceb 0x232c4b584470e5a 0x19e602286cc888f 0x67618f819d0571))) (q (q (w 0x1b1c55f8c811169 0x29443b3876d0d0a 0x1a8218fc67d0b42 0x13bc1e345a1847a) (w 0x19ee15187ea878f 0xfac3478e130fb5 0x325a364c6b10066 0x1b243f083310b1e)) (q (w 0x1fb432289ad0cc6 0xa6c6c6433193ce 0x386a14dcd4317de 0x1fac22984e9084e) (w 0x33468c47018546 0xe7c634861d1a62 0xd541b985471442 0x123c1cb839506b6))))) (q (q (q (q (w 0x10b42198d0912c2 0x22ec70d4717880a 0x22442e787010e2e 0x114c14d87ed0cca) (w 0xa8c3f583310fd2 0x1c5e66987ec8537 0xc7a3abccd30fd1 0x23bc13082e5043a)) (q (w 0x199442f8e6d0976 0xa6c3f08717063f 0xa6e29283310fd2 0x3212198c5b31a11) (w 0x30fc38bc8a11ada 0x19f453689d48f8f 0x172c0ae87c7153a 0x224443287cd0b9a))) (q (q (w 0xcc3f647c781da 0xb843e3c7770f8e 0x1f4614d87e50022 0x1a8c2c784050a15) (w 0x1ac433186910a2e 0xf5c25a450b8d92 0x2244432832b0b96 0x13dc28587ed10be)) (q (w 0x114c3cf84eb02ea 0x198c36443d78602 0x12d642f86a30fda 0x198c33286c90fd9) (w 0x142e18e850a906f 0x1c5e46185990e2d 0x172c28587ed10ca 0x12d419588370d3e)))) (q (q (q (w 0x13ac3e8856507ae 0x1f1c3ed81750f3e 0x443f587e908a6 0x5421ebc29b0fca) (w 0x290225ac08901e6 0x234349814f02ae 0x55e32283c70b66 0x4441d2c0890749)) (q (w 0x55c23e8e410226 0x1e7c25d87ed063a 0x244c02e85010f0a 0xf5c3f0848d083a) (w 0x1fac3dc87e908a6 0x55e14d87e50022 0x37ca1e3c6ad0a2d 0x1f940ab85690c8a))) (q (q (w 0x149418f43d78536 0x40c45d87de8a17 0x170c553855c8f8f 0x101421989611122) (w 0x194429186b90a2e 0x1f8408187df0f8e 0xf5c3f685e30a16 0x443f581570ad2)) (q (w 0x59a0abc29b0fca 0x2284453861b132a 0xcdc12787db181e 0x39b410e82311382) (w 0x6a425d88ef0cca 0x13b4181846e8537 0x39b425d88ef0eee 0xa6c71443d78cca)))))))) (q (q (q (q (q (w 0xa6e1eb85230abe 0x135407089931a11 0xed41aa87e908c6 0x39d41958ba518fa) (w 0x1f6c14d85c3112e 0x39b4180821d07ae 0x135c26e88ef0f3e 0x134c3f684bb0cca)) (q (w 0x31ea14dc65102ae 0x17b4619858f076a 0x135c26e87e9083a 0x19dc0ab85251be6) (w 0x148c14d85c30c8a 0xf42468e4087af 0x134c3dc85390a76 0x55c3cf85230c8a))) (q (q (w 0x11be00884f70536 0x1a744e082c30fb5 0xbf46c9828d041e 0x34243f487d30cde) (w 0x163c2da85b30b4e 0xdec0d4879f08de 0x19141eb855d0abe 0x148c0ab87b90536)) (q (w 0x19bc364429b8ca2 0x271217ec5b31a12 0x1fb43db82cf1996 0x1f84232815705fa) (w 0x57217ec7e90b1e 0x5763db82cf0b9a 0xdec1b4829b05f9 0xbf632885230aba)))) (q (q (q (w 0x148c4e088eb041d 0x18d423c43d78ca2 0x12b40b2879e88df 0x934127846f0c7a) (w 0x342422683d7039a 0x1ee417e85ab0b52 0xa6c3f0815709a6 0x157c2ae837b1916)) (q (w 0x37b217ec6510a46 0xe3c1c9842100c6 0x391c122824f0fd2 0xda42af8c8b039a) (w 0x3b469b42458aba 0xf468f82450eee 0x14ec1a9803702fe 0x194429182fd0a72))) (q (q (w 0x3b421b86c4848b 0xbf43c3823485fb 0x3b43f4886502ba 0xd2463b8ad4846b) (w 0x267440b82cd1a12 0x1ee44e082350d72 0xa6c3f0815709a6 0x15741bd83690abe)) (q (w 0x19143f686510a46 0x25f2166c2450aca 0x934127855901ee 0x159416687db039a) (w 0x322c2af81a9048a 0x1944291815709a6 0x8d41f184e2848b 0x17dc5ad82a50886))))) (q (q (q (q (w 0x1c1c3cf873d0ea6 0x39d4734832b0e16 0x55c26985250fb6 0xa6c3f0854508ca) (w 0x19942b286250c42 0x1fb412285c3112e 0x2c5451e424d8c8a 0xc9c126879f0cba)) (q (w 0x170c0ab84d3112e 0x1fb43138625048a 0x219465a424d8c8a 0x3b459e87e9046a) (w 0x168c6d2423582ae 0xc9c11a85d90d72 0x148c23287b9112e 0x9142e1829b0fc2))) (q (q (w 0x8945cb4235849a 0x1c2468e86c4844b 0x10545d68b85003a 0x17b42f7885507be) (w 0x1fb4292858f0b66 0x34da152c0ed167a 0x14e429d835302fe 0x1fa415282cd81da)) (q (w 0x55c11a87ed044a 0x170c14d87e10a46 0xcc2112c24d048a 0x1ef4348866f0bba) (w 0x1eec18e86b10d92 0xa6c3f085230f72 0x8d6112824d048a 0x194426a837b04a9)))) (q (q (q (w 0x14ec085876a854b 0x95c2c781670a72 0x9542ef82cf0702 0xc9c32885230fd2) (w 0x1fb42e188970f3e 0x2dcc28b4255854a 0x9542ec86b9021a 0x134c3dc8897064e)) (q (w 0x170c14d87e102ae 0x8943bb824d048a 0x1972086c2350fda 0x8962a1863b00ba) (w 0x1e7c11285570ae5 0x89600884d30fc2 0x222c2a0858f18bd 0x3b42308b3d06a6))) (q (q (w 0x34fc312843f0342 0x72c0e38485069e 0x119426987b90aae 0x15a43f486510a46) (w 0x1e0a0d0c4f70eee 0xdec0ae875b06c6 0x19740bf83690702 0xa34313863b12b2)) (q (w 0x4c409a81a10a86 0x219429184d31182 0x1fb433285690fd2 0x8943cf87770066) (w 0x57608681571aba 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885302),(2,1026874047126208553),(3,8892375605650314944687),(7,119860593524869),(8,2040039),(10,119860593524871),(12,119860593524883),(13,1966243),(17,29138400387077),(18,33551491955964796545179666),(24,67077793046575),(25,16980385975),(27,1613965),(29,9003056068993060470933),(32,123709420413014),(39,68916999682042801622384693),(40,792725353370058887),(44,309501634506904309066553769988),(45,309521885379608566890307633196),(46,109412682047528),(47,4612077863484497764393),(48,59847953106111429574983815),(50,247727119315288101),(52,3726593625445262999556),(54,8389255176),(67,1819484489450373164),(71,415982009376137011153716289576),(72,137451504132148),(74,1015895),(78,5838905366),(80,71938724074897649618436255),(81,16711860310),(82,927846536733384838),(84,4612118413475410706494),(85,19042611039491840274481158),(87,9076829475107804356625),(88,68176163889199),(91,117654522871849),(94,1026944425064693846),(98,68727664730189),(99,609138438938087785239549386760),(100,16980476129),(101,391851654649405462),(105,8191151594932198842510),(106,302091223272154688026212704332),(107,5838921781),(108,68727060832350),(109,100067571884085),(111,118208171499572),(120,10000425012),(121,10000310324),(122,81923415244853),(127,2072663),(129,991319),(130,47832447131655),(132,7896030709700805820502),(134,70126220964855821322485800),(135,29140413915141),(139,139104328851662),(149,36875853478957339491344421),(155,68727664648261),(156,8302039254093500825732),(157,8191250689517163757703),(160,1139530566855147724),(161,6510305348),(163,4612190476567745126470),(165,53327656263688),(169,53198602825800088426741896),(171,1031445272221958184),(174,69823915682440721617715240),(175,414374051772276768),(180,77380587633871626239926325),(183,8389271629),(184,224853684822022),(185,68727060865116),(186,6308716599),(190,1031413933254680597),(197,55531914207237),(200,10773132750418941878276),(201,10773348923201055662084),(202,8389255209),(204,125905424130100),(206,9002812843821622140980),(207,125905692565556),(209,125905155432500),(210,774711505958502453),(211,1026915284316102788),(219,56628540227631),(221,17531416839961858464342022),(222,10847144907794660253702),(223,1153060609002553489),(225,9335178530961013309619),(228,9187491979034535583942),(230,819750800968704134),(231,1035923583082487942),(232,1035927981531652230),(237,161085299392611),(238,80273342496881),(243,100067437764742),(244,6510190633),(246,6912925751),(253,454917444675936324),(255,220455974060076),(257,2878034386455107780612),(258,9150364261369926058000),(259,67077122302031),(260,76171182140351086490263674),(262,88255311515560969450618884),(263,102266259734690),(271,9003042556542897758381),(272,105016045355167),(273,9445813959957289730238),(274,4726373433656767877088742688415784),(277,4612104896077780934709),(278,2287643987311497232388),(284,508952393061810182),(285,139103321964720),(286,61026586763311),(287,30239925592079),(288,4169324478868675223593),(289,4058562949632722518030),(291,1548340),(297,77682560721752317327098006),(304,563017030140936269),(307,62128715857967),(310,490921499461754888),(311,68726255534125),(314,16913186940),(315,1139543212245262498),(316,8892267488468435869836),(317,102266461036706),(321,75264524615085071064031439),(332,405371799984447506),(334,12550823988),(335,12013690932),(336,609128766018722270408799862928),(337,16711483432),(339,1026920777846800437),(340,2535551293966471582599470312226856),(346,92368641065028),(347,11074183220),(348,9002857882567748780084),(357,270245117720600596),(358,9003074085041039228981),(359,68727060938860),(360,1035937327514755217),(361,12282306612),(362,16711606324),(365,1384500),(366,37480869867665103877013580),(368,136351657033781),(371,119860593524894),(375,3557105686),(376,441397847553171506),(378,30240126795781),(379,68726255525941),(380,77380587606847829990670555),(381,6174179333),(382,68726792036388),(383,9445872513900344991932),(390,1098981124422664244),(391,633901773896658347768967299244),(392,139100906020916),(393,139100905914530),(394,1548343),(395,1080994216388567092),(397,139104395952301),(399,563011532784148574),(400,633901773896662832674883518516),(401,16980090932),(407,1085481873164083336),(409,1085494519158644788),(413,32989308706842),(414,2535603291982220667003220691370042),(416,68726725271643),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(427,6778486837),(430,55528894136325),(433,1031444175261311109),(434,13691822212),(435,15302434948),(437,9076811514592278274183),(440,34155622797368732877774892),(443,9335137973273452036258),(444,436901396898832416),(446,8523368657784918950023),(447,9076838540037728886919),(449,30225359338372845508296710),(450,126457663250566),(452,68727060684848),(463,224306412503116),(465,923326993851793540),(466,5030631859422328121994690188853381),(467,50582769532934),(468,932334193106534532),(470,33851952311759398404145168),(471,986377388634980484),(472,68723436593188),(473,119860593524899),(476,68726255231012),(478,4095641108457292488743),(481,224306882388046),(483,9335137992517187502288),(485,37782990552020230328475692),(488,3556950021),(490,37936372719621),(496,8389271631),(499,4058707082415199346758),(501,1139548159779504180),(502,7584014415),(504,68725986787381),(507,30225174870926609109532676),(508,110016861775403971802210345),(511,932349587141902486),(512,1080995314021015697),(517,1139543212245155892),(519,436900846203306001),(525,6174761028),(530,34156213048129349400985616),(541,131956429430928),(542,30239321391111),(547,18611443541023008537133668235911577646),(548,3579060193707361107989),(552,86871217586308),(553,117659019452456),(556,67405768872782237457965096),(563,427889797986664454),(566,67103315912816914985115793),(568,6174572597),(569,123616834506198031880609837),(570,963839047854956630),(574,999917878962077846),(577,3691151367),(580,6778806325),(586,1035947775090065607),(587,50582769819668),(592,1130533264211607716),(593,463924641380319239),(594,463926290647719977),(595,67077793251375),(596,596759038545247553771170816135),(597,4612194957624430886918),(599,508963385963290661),(602,990895281846394932),(618,1085494519158989007),(620,309521885637935053062493675574),(627,20771662125824158943510829121701134391),(630,563012082338594869),(633,74357940935341591244529842),(634,609134207144267341509550129302),(644,14362280022),(646,77380292445404361280209055),(647,139103657795686),(648,8117504246168929165457),(656,222108194734179),(661,563017031214538760),(670,1062977070777794724),(673,968374537145335967),(676,34155954703637575805075462),(677,16980549684),(681,633898146455071686178555314335),(684,30240126844950),(685,508963388110790697),(688,6778658893),(690,16443547700),(693,1153060609606778932),(695,139104999972916),(697,9150593988936689303702),(700,9445746394417134674079),(701,9187577559522687508649),(704,8389353540),(707,138555177050236),(708,4575224926977527496780),(709,30829748429675369062522886),(710,22542538678277),(719,633901471333126028036807303330),(720,549473243091083311),(722,37480722248663321169739820),(731,8449626711987856973876),(733,139104932995301),(734,1080994217999302828),(735,1139547610023682263),(736,3579096234049386242052),(739,62129319985231),(740,508966138030661649),(745,74357129233564145680179283),(747,136347495350324),(752,131407076245678),(757,56628540252201),(762,77380587363610564528054324),(763,1126023616599310495),(764,1787959292192882711),(769,8389435483),(770,604171564735598771315673407509),(771,9445872497402301284404),(774,138555176222816),(775,77380587498732847335899188),(785,558498034934464556),(801,68725651234869),(803,1153060609606819892),(804,756686660007526440),(805,140754468692020),(807,1153060607929024717),(812,60479649800214),(813,2751725588),(814,8191322758108935544991),(825,4575067280097163911190),(826,9039940546092263465166),(828,1842011281465352196),(829,11275272232),(834,33853944789827131569438764),(835,123151745196053),(837,15905824860),(840,1153060608667254972),(842,4026966066),(843,122105677245192745599516722),(852,10603634709),(862,213856219611140),(863,56628540153892),(864,216055242866692),(865,218254266122244),(866,6174449700),(867,213858904293420),(868,76473782561664168977825832),(869,222652312633348),(870,224851335888900),(871,8523368657784919023751),(872,252556090025577527100190015492),(873,1139547059999326328),(874,3763527634444456624148),(875,3186967),(876,3252503),(877,3173083187703512612868),(878,30240126828564),(881,224855966539780),(882,1040457421158686772),(887,3318049),(888,3350817),(890,3219749),(891,3252517),(893,3350821),(894,3186983),(896,8892344074404334207016),(897,255033179546553311831286497284),(898,3350823),(899,216057927548972),(900,213861052039244),(901,217707194990636),(902,216060075294796),(903,222105241501740),(904,224854020571180),(907,37783101178440376471994414),(908,3763523143490420776966),(909,220458121805900),(912,131948911960085),(914,3350845),(916,10773348932546904498180),(917,6509740049),(918,3350847),(919,6912958551),(920,3187015),(922,3252551),(923,17531453764973553806098438),(924,68725987008559),(925,222657145061452),(926,218259904036963),(927,217709342736460),(928,224307217989731),(929,216060880781411),(930,123151745204276),(931,508960088770486293),(932,76473561164703736517214302),(934,6510190624),(935,3318109),(938,1787959289978093572),(939,9335083946569255223336),(940,3318111),(941,756685010740740136),(943,1026900988382969956),(944,1134987379439861884),(945,131951194325124),(946,963850593599782998),(948,819735405523927094),(954,1035908187637710950),(955,1499188),(957,1008886589873487968),(958,37781957480297909935505428),(959,9335079445718407217204),(965,88859811125191751070040070),(970,15905824828),(976,37783064348003722877804564),(978,62125158744081),(983,387342556859727892),(987,8389238854),(991,616566985794377865345715175477),(993,454900949786730537),(994,9150553421901131186296),(996,64986330592854370226831414),(997,614083549412826601206813065336),(998,68723033874452),(999,56629546967087),(1001,76473634987712128990503090),(1004,16980295838),(1006,18135842856281025699545094),(1011,68726724976693),(1015,77380144848943668265959486),(1016,1117012568181407864),(1017,139103255052384),(1018,125358687854692),(1019,283758665985802284),(1020,4612109388681822191660),(1021,67627347927078),(1022,851272699623800885),(1023,4685771473528018408750400775684150),(1024,138546787033109),(1025,14832083052),(1030,8707894651364148551732),(1034,131951395651636),(1036,633901773896676373164203933900),(1037,32989040254996),(1038,218256749289476),(1039,4132530091355816509444),(1040,1116972980930379896),(1041,596759038729724023150615117876),(1045,558479892791279660),(1051,9003024538843973902376),(1060,6375989316),(1064,33853465129440271045066768),(1065,1116994974048518160),(1070,56631157776466),(1071,8389378110),(1072,6308945942),(1073,26642366473),(1074,8389533773),(1075,15436669071),(1076,74357461270451130555687062),(1077,4026982453),(1078,609131789255712046174341242912),(1079,3557031958),(1080,131401304367238),(1081,139104865665144),(1082,67077793439806),(1083,56631426015279),(1084,1026943866785669161),(1085,8302030241950000758918),(1086,34088551882774),(1088,68727060865077),(1089,1134986279256858657),(1090,633901773380059439514267467926),(1091,105014904504479),(1092,60480052568134),(1093,3542202753600629358668),(1094,6778748964),(1095,9335137996365948010692),(1096,8389509214),(1099,8389509182),(1100,30240126607365),(1102,9445872508951536042172),(1104,3320765255823988736044),(1106,819742003734659205),(1107,6510231629),(1108,633901773675207329297907171490),(1109,62129319952446),(1110,9445872508950931939516),(1112,2039860),(1113,9187491980683735875782),(1114,6510305342),(1115,6308741171),(1117,1013432526134640680),(1118,37387422310420),(1120,999917327058460826),(1121,8389492796),(1123,50581561843732),(1124,55531511652393),(1125,33854018585810625662386222),(1126,216057591799814),(1127,68725986926624),(1128,139102919516319),(1129,76170591772474340338204812),(1131,32989040255012),(1132,1476550664),(1133,6778749010),(1134,3691249671),(1136,9335097462319832735908),(1138,34088551882790),(1139,454917442998018089),(1140,59380406648900),(1142,62129655570512),(1143,8389492828),(1144,62128917299292),(1145,6644334612),(1148,13691822217),(1150,508950742452011053),(1151,68727060865084),(1153,62128917282848),(1154,138555176222774),(1155,62128917102600),(1156,62128917102633),(1157,5369282601),(1158,53332152991799),(1159,9076798001593164652694),(1161,62128917299217),(1162,6778748948),(1163,309503447969474753250602401796),(1165,1026920776773058580),(1166,6778748981),(1167,9187541525778134745284),(1169,50581091942420),(1170,218256615055366),(1171,140750106255527),(1172,68726725246996),(1173,6778568712),(1174,136352261046392),(1175,4698177577),(1176,999903583431549078),(1177,53329065590801),(1180,56631627382820),(1182,125356539945014),(1184,6241755206),(1185,999919526551478414),(1186,12818792558),(1187,8117364618637360636044),(1188,3691421732),(1190,131956026753228),(1191,932341889620869256),(1192,68725986852924),(1194,6862963503626974257287),(1195,67076719501344),(1196,3557179428),(1197,8707709976289488437393),(1198,67404108413587084887031944),(1199,423373002743554056),(1200,11275468809),(1201,140754468331687),(1202,2751643668),(1204,131956496638158),(1207,6174728245),(1208,68725987008565),(1209,131957302001805),(1210,1837520330114523198),(1211,125358687567913),(1212,139104663568484),(1215,2751725590),(1216,13503566162689428013134),(1219,936845491127328910),(1220,563000534983155732),(1221,1085481871016599694),(1222,55528894308390),(1224,72543814246061062355009672),(1227,9194569798),(1228,563017031214342189),(1229,113260906021007),(1230,12685000866),(1231,1099005867796832419),(1232,62129655119889),(1233,9445818464106941358256),(1234,3221561382),(1237,7583875089),(1238,67077793439838),(1241,999917878962077719),(1242,47831507435527),(1243,4538331439929351585868),(1244,9003042556540749717573),(1245,77380587570812985120686244),(1246,4095641104608263618604),(1249,62129655570480),(1251,50583038468167),(1252,9445746394417134698655),(1253,67076719501380),(1256,309519165370229344977742381060),(1257,9076870067985173766183),(1258,37783101327077308130345006),(1260,62126970707985),(1261,8389361724),(1262,1842190504343969824),(1264,9076843046387410583663),(1267,68727060881502),(1269,73753035317191151377784965),(1270,16979877909),(1271,68726725288027),(1272,9445872500154570481852),(1273,8892371100950437871782),(1274,9076784491345179041942),(1275,74962403908204791326908433),(1276,68727664762940),(1277,141302009331852),(1278,508966138433806377),(1279,16980385901),(1280,990895283188695173),(1282,76473561092628545058742366),(1283,71939277558301698171330705),(1284,12027736550504988786756),(1288,138553766936645),(1289,9445872480910432387234),(1290,3556950024),(1293,1130530513351917630),(1295,74962293160183062567575672),(1296,373841655125557252),(1297,62128917086216),(1300,31131979875570177766735876),(1301,102266460979345),(1304,508963389520142377),(1305,279253416822448149),(1307,9999892548),(1311,508967237811183693),(1312,1130522268155822230),(1313,274751466596843564),(1317,6510305312),(1318,454893802491289620),(1320,6510313551),(1321,9335151512112028172450),(1322,74962477623119650682978454),(1323,30239321489415),(1325,563003834994483255),(1326,9482765964655509372982),(1327,8191322747111201710215),(1328,67076719501374),(1330,1153054008510218385),(1331,3221561380),(1332,37480722248671019093557292),(1335,16040018014),(1336,7382483003),(1337,9150589481488032718968),(1338,807167736395659412763515887655),(1339,8187682863),(1340,4161200147),(1342,68726725287956),(1343,3691388975),(1344,17531453724441157293981700),(1346,6778650665),(1349,2617507847),(1351,8892262985418564313228),(1353,3320765255821505380356),(1355,8892371093253319286929),(1356,68725785722932),(1357,7248584796),(1358,6308732987),(1359,37480832969667857997201452),(1361,6778749019),(1362,1837521980321570894),(1364,1026940575633997924),(1365,4132331908230449299472),(1366,6376087620),(1367,53331481591816),(1369,33854018585804027250196524),(1370,76473450268042321884119185),(1371,56631425687559),(1373,549493036112388155),(1374,9445872508951535780027),(1375,222657614962764),(1376,8389435469),(1377,2751725573),(1379,302088200883787143912926838834),(1380,56631426277455),(1381,217709812637772),(1382,59380540940356),(1383,1157525168114761782),(1384,55531578957860),(1385,1080987069898653895),(1386,132503634845858),(1387,6510329873),(1388,70126220933327874010955926),(1389,1135007168165814326),(1390,68727060865121),(1392,986391683158671500),(1395,5192893617573409778599405383106694),(1396,69823657410009289765077124),(1397,990904630581035153),(1398,7674638264415529607308),(1399,6493970066010503446663),(1403,53331616104480),(1404,15089670863666976956420),(1405,68726255534157),(1408,1040457422433755271),(1409,255033179546539802133392408580),(1410,56631426146372),(1413,6778748933),(1414,67102983763327300746215558),(1415,9445872513900143747292),(1416,6530877072654057218190),(1417,130298906689604),(1419,62128917299232),(1421,122602056810576),(1423,4563894325),(1430,6174687285),(1432,37480832969667857997201445),(1433,9076798002144060530711),(1434,161084493905996),(1435,55528894308372),(1436,7583858705),(1438,6376087572),(1440,1121520017173348568),(1441,62127776325680),(1442,9445818456959444811921),(1443,9335137992517187502225),(1445,77379554463060768196911254),(1449,76473782561666368001384636),(1451,9076770979996205965462),(1455,9076798002144061571207),(1456,8191327264457945768071),(1457,74357461301979076927676551),(1458,30830781591476279139926022),(1459,9335137996365948010660),(1460,9076770979996205637767),(1462,74357129229057803783684231),(1463,1139534415682830552),(1464,68727060881470),(1469,1139534415481462938),(1470,9445872513900143747260),(1471,5369266217),(1472,1013431976446238865),(1474,29140346839060),(1478,1085480221950484616),(1479,76171403532808471092543643),(1481,62129789599789),(1482,9076798003793396162710),(1483,9335137994716412084412),(1484,7932955736241568268438),(1486,423386197419933718),(1488,71939646596776409689276550),(1490,3320765255824324354092),(1493,1121528813736173783),(1494,4575301489820661661777),(1496,139104396083420),(1497,30829305680793252013326340),(1498,633901773896676364915383320738),(1499,571993285661066193087746924678),(1500,1153060609606975724),(1501,140754468831459),(1502,6510272567),(1504,53329065574417),(1505,6778667028),(1507,1135032458744864809),(1509,486444289657118765),(1510,122603734704231),(1511,68726859505751),(1512,88255274414892394825711620),(1513,9076798001593970114583),(1515,67076786708530),(1517,1139537714687090857),(1518,36875816540437044558610436),(1519,414374051772399622),(1521,217711691669582),(1522,1139536064882180192),(1527,16980517069),(1529,56631627259945),(1531,62128917176382),(1533,614084758006532751171282698360),(1534,454892702778163205),(1537,74357793388417197140197542),(1539,9335151512112766689501),(1540,6912925715),(1541,161084896190480),(1543,33539064520742),(1544,517521505343009488080813179039),(1545,10773348929249242054660),(1546,6644531220),(1547,405366852517552160),(1548,123315045791168742289932332),(1549,68727664689229),(1550,10773348927599706152964),(1551,131951059804241),(1552,56630687752233),(1554,3542036096222341898256),(1557,1153054010859307213),(1558,283753167957860360),(1559,62127776063527),(1560,441403896880578610),(1561,307043285955912527111399260236),(1563,999917878961578119),(1565,136349106503689),(1567,4027015221),(1568,1013429776952729733),(1571,56631425810439),(1573,596758434119235748101247860910),(1574,1117024657037074513),(1575,30224768984008543076139012),(1576,62129789739056),(1577,1008926177124515936),(1579,495452587550883862),(1580,56628540252207),(1581,454892702778335252),(1583,67077793480783),(1584,74357830281905344559308966),(1585,123709890478204),(1586,1117016417478754424),(1587,4990047236500343860770863308939272),(1588,405366852047486982),(1589,62128782958640),(1590,47832917008437),(1592,1153060608667295932),(1593,8389255239),(1598,37783101318059662709833774),(1601,68725987008574),(1604,8191250689517163823239),(1605,9076870068535266394247),(1606,633901773564567414845756317716),(1609,51681207705638),(1610,463904850171043881),(1612,62129319977008),(1613,9076901588234025877654),(1614,454914143456403476),(1615,68727664902221),(1617,10133872648),(1618,9298194909237321531433),(1619,9445588746429071245332),(1620,463901001746030614),(1621,463901001410486280),(1622,30240126869509),(1626,3542202753600629342279),(1628,414368553207504933),(1630,10773132750418941878293),(1631,563000535184474158),(1632,120958896783493),(1633,31131795439656287464644612),(1634,179771359150084),(1635,30225285519868054475153412),(1637,8389492827),(1639,851249055224209428),(1640,255033179546553315131432206357),(1641,139104396026076),(1642,123314603001751481291939888),(1643,8389091381),(1644,27447975968),(1645,37480722248671019093499948),(1646,4575224925327723184148),(1647,62127104729095),(1648,549493036112338963),(1649,495452588557656105),(1650,88859811120683203371794438),(1651,9003096605238333579460),(1653,15089684372816524361732),(1654,9445872502353861918882),(1655,9445849990953130721400),(1656,13429734148748914294845),(1659,8388993063),(1662,1135026966690889852),(1663,81373256458301),(1665,6107619350),(1668,981897982156013608),(1675,9150598490336890331256),(1676,92368640589844),(1677,76472675441733133778714769),(1681,51132794249236),(1682,252569087896788934609271578630),(1683,1103486374928408735),(1685,105007051874342),(1686,508960088904769543),(1687,19663724553),(1688,27447697414),(1691,37386952409108),(1692,67077793103919),(1693,9445800442560935329997),(1694,9335137992517187502287),(1695,67102135280663800927477910),(1698,9445872502354197463202),(1699,508962287793840164),(1702,405366852517273606),(1704,74357793388417197140459718),(1705,42539859956990005559425744925705273476),(1706,279805279438555332391464910852),(1707,614085362469514625425756831864),(1708,623995533130310267332200071300),(1711,5369266181),(1715,1044962114592628775),(1716,91812912316438),(1717,6912925718),(1718,4612104896077579534380),(1719,1044962120431427623),(1721,33853944789819433645621292),(1722,9003074083391569952909),(1723,62128917282833),(1725,8523220018653901873302),(1726,9445818456959310561485),(1728,6862963503626974273679),(1729,67102135271651103913197710),(1730,9335169517714511872120),(1731,37783101327068509889740844),(1732,990895282786033804),(1733,1153060607929073872),(1735,120956212314173),(1737,62129789829217),(1738,558479892791279653),(1739,558480992504234021),(1741,9003056068993060732965),(1743,8191129076934062063766),(1744,846767449990922373),(1745,13221199954),(1746,1153025970024071330),(1748,508960088904769553),(1750,47832447131668),(1751,47832447229993),(1756,562979093835259945),(1757,26391030841351),(1758,77380587557302186238509221),(1759,74357719601440902302277839),(1760,1130507972356915350),(1761,508967235126427693),(1765,29139474219027),(1767,136905304703030),(1768,136904230830134),(1770,633901773675207330398156898449),(1771,8191286718314182787217),(1772,8301967182756440096913),(1773,62127776047141),(1775,32989308690452),(1776,30240126918697),(1777,1139543212379906212),(1778,77380144857966263838302384),(1780,16711401526),(1783,1819488887765319724),(1784,999903583431549070),(1786,62129319952471),(1787,508963389050380329),(1788,508963386433019926),(1789,1153024866888040497),(1790,66498594654009828322672776),(1792,9003056068993060839629),(1793,604187283280763150677002821838),(1794,56630687858729),(1795,27179261958),(1796,508966138433347621),(1798,62129319977047),(1799,136904633532470),(1800,139103590449315),(1801,12684025909),(1803,139104396026081),(1805,1085491220154384592),(1806,414374051772104724),(1807,37782363349210924985761796),(1809,609136020532996765649718132870),(1813,5503090693),(1814,999917878962077875),(1817,7248601189),(1819,77380144848943670346965168),(1820,1117016417613045880),(1822,549464995814227976),(1823,9445746396616157954207),(1824,69823657410009289765150852),(1825,139102583701558),(1829,1108013067185733795),(1830,123709890871459),(1832,1085491220154376400),(1836,28715308972093318854197292),(1837,60480052191239),(1838,6174449683),(1840,110016824881920223570591764),(1842,8855365009064680710278),(1843,283760315320401964),(1844,68723168157741),(1845,7932924193449842884740),(1846,68727664812092),(1848,8892357587952733921380),(1850,7382458423),(1851,139103523487844),(1852,6778429481),(1854,33539064520726),(1855,9335137994714465665188),(1856,8486511133005321789481),(1857,990895283725615249),(1863,4021845114513342382084),(1864,1112515566226948150),(1866,3542202751401069215764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695513 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285407081a30c0d 0x19bc62089611a32 0x134c35886c90a2e 0xe920d0c64502ae) (w 0x1f843958785062a 0x4408685690342 0x35d20d0c15d0fb6 0xc5407981510412)) (q (w 0x71e3f681a30aca 0xcac19484830b15 0x21f42ac80ed1cd2 0x6843f68665038e) (w 0x1e7c08581110eb6 0x4342b485230a8a 0x42e07b815d0fb6 0x332c47784bb0151))) (q (q (w 0x21942328a430b32 0x1c5c14a86651a72 0xfa40ae87db052a 0x199469c8157112e) (w 0x4342b487e910ca 0x1d0c5eb870c8343 0xb1402381bd0dfe 0xa3c0d041cb8586)) (q (w 0x225c69c83e90396 0x55c29288650cca 0x4342b487e90a8a 0x36f20d0c15d0fb6) (w 0x3843f082b90d62 0x19140ab8b3d09ae 0x1ac42464235863a 0x14dc0d1869115d2)))) (q (q (q (w 0xc7432280110572 0x31a401f8814848b 0x8d412280e108c2 0x186c14b86a107d2) (w 0x134c3dc828d0c2a 0x1f6c086856902ae 0x6843f6810b02ba 0x30bc69283a6846b)) (q (w 0x3422126c41d09ba 0x1a4450d85b306f6 0x9343f086b10d92 0x1ee43e9824501c2) (w 0x148c2a2815709a6 0x42c2b487e90ca2 0x6843f6831d0c8a 0xb0c16280470352))) (q (q (w 0x4340ae87db046a 0x18ec1f58a54846b 0x55c26982350c6a 0x1fb408586510022) (w 0x3b412642358342 0xed40e5424591ca 0x34e41bd83e91a12 0x20dc3378a1b0d42)) (q (w 0x6a412287e10d92 0xa3c43e88e5008e 0x6843f68645046a 0x1fa42a281570a4a) (w 0x5743ed810d0ad2 0xe2466f826a8343 0x110c2428c7d06d2 0xd3a0e5c599087e))))) (q (q (q (q (w 0xa345c7844f038e 0x1ee401f81cb0c3a 0x42c26981630a46 0x1a6c3cf82e10aca) (w 0x1c1c38a8651064e 0xb3c2cc870b0e7a 0x1fb40ab869d0022 0xcac08685690fd2)) (q (w 0x5743ed81a10652 0x2e920e3c5450a4a 0x33820e5c8490b02 0x72c1ad86c3088a) (w 0x1664385873d038e 0x14943f68865059e 0x4342b487e90a8a 0xcac0ab869b0d3a))) (q (q (w 0x5743ed81a10652 0xd2412488a8838f 0x15940e386b1063a 0x134c3dc816705c2) (w 0x55c193810b0022 0x42e0ae81a10f3e 0xd540e3c7331411 0x31f410b8c330e0e)) (q (w 0x135c26e8d9318a2 0xca408587e1083a 0x1f6c0d0869d0656 0x4342b487e902ba) (w 0x11940ab85250a8a 0x1d343a384628217 0x31f461984b906aa 0x107426b84dd1b26)))) (q (q (q (w 0x1c1a086c7e50b8a 0x1d4c2f885ed042e 0x119444584e3082a 0x8ec3f6415d8b8a) (w 0x163c4e18ccb04b6 0x147407685650a72 0x178c2c183870a9e 0x124420d8353167a)) (q (w 0x55c24d86a1064e 0x68608587e50b8a 0x1c9c1968e5b1c0d 0x17b410b87070e1e) (w 0x126c35081a10be2 0x1f842e2815d167a 0x1f942928157021a 0x2494068410d8216))) (q (q (w 0x1b841608565025e 0x1c2c0dd86c30a72 0x10c350858f03fe 0x185c28e85ed042e) (w 0xd4c1ad86190c22 0x10246358555072a 0xe741f188491592 0x178c0ab8583021a)) (q (w 0x34608587e50b8a 0x121c0e4836b0709 0xa8c068410d8c9a 0x1f942e28a7081a3) (w 0x1f6c34a8776825f 0x4bc19482e505d6 0x129c61787fa825f 0x1f942e2841d02bb)))))) (q (q (q (q (q (w 0x5762e2815c8377 0xf7c20a81a11115 0x1f843f2846502ba 0x42c09780d10376) (w 0xe3a068c2a302ae 0x1d5a097c3550826 0xd5444541a181a2 0x123c1ca839707c6)) (q (w 0x10b42198d0912c2 0x134c3808e1b080a 0x3443f4846502ae 0x47c1cb41bb89ee) (w 0x1a141aa84130e9a 0x23bc1b9821d074e 0x137425d8e6d028e 0x1f820e4c66509ae))) (q (q (w 0x6843f681c90376 0x1f940ab852501a2 0x1242ac40d18216 0x29dc11987fa8217) (w 0x19ec068845282af 0x441d5810c81a3 0x6860d182b8821b 0x384324803f074d)) (q (w 0x110c1aa8b348377 0x117c231802b0326 0x290a0e4c0ed0d8a 0x3f473e82c9036a) (w 0x139c5b88c18836b 0xc1c0fe8c0f1766 0x6d47038d310e46 0x29e4351849701d6)))) (q (q (q (w 0x7243bb87db1cce 0x1994341821d0a4a 0x72e06884b111de 0x7fe472804710f9) (w 0xa8c3f581030395 0x13143f68d0907b6 0x34427b84cd0996 0xdc1e688d28397)) (q (w 0x186c51988ce8467 0x22d4634845d17be 0x125c73380e5036a 0x276c10e87770fb6) (w 0x29440e48a5111de 0x14944ed88ef043a 0x72c3f080d10962 0x314410b81c8846b))) (q (q (w 0x14943f285c50bda 0x1f8420e80d10962 0x3bc66242178396 0x288c5048445008a) (w 0xd54453812f08c6 0x44c1124245883a 0x159c0d488e50fb6 0xb742e1869d0aba)) (q (w 0x148c1bd8651048a 0x14043cf82170a8a 0x1f842588525083a 0xf6c04a87df0396) (w 0x34426384cf1a12 0x1f7a10bc2350fda 0x134c11a80950ae6 0x1f8406884b10a02))))) (q (q (q (q (w 0x19c49242258396 0x2ec0bf87851246 0xd4c03181450a82 0xfec1c7839502c2) (w 0x1914112836907de 0x342410b87e90b4e 0x8d43f684c7099e 0x12c4280879f09a6)) (q (w 0x19e0e587e101a2 0x19c31b805d0909 0x134c11a80950fbe 0x34425885011596) (w 0xe9a033c1cb0fc2 0x44c03340bb924a 0x2ec0ff87db0caa 0x133c68483db1596))) (q (q (w 0x2543ef87ed098e 0x12c4280879f046a 0x19e0e587e101a2 0x153432e88e50fb5) (w 0x229c097843f06d2 0x134c34e879f00ce 0x72c3f084b10a02 0x85c3f484d50fca)) (q (w 0x34426384cf1a12 0x8d404a87df0fda 0xf6c27e815e80cf 0x17420141458826) (w 0x1e143cf84f10136 0x170c0338405083e 0x133c68480950fbe 0x8d43f680d1098e)))) (q (q (q (w 0x153a033c1cb0fc2 0x1a7c3088613138e 0x3b41d34145828a 0x133c68483db06e6) (w 0x2ea0afc4b1098e 0xe542aa8acb0086 0x514280815f025e 0x72c3f084b100ce)) (q (w 0x1fa426a87e507b6 0x131c2678d09042e 0x2543ef87ed01a2 0x38b2033c2a3046a) (w 0x1d6c0d182b900ba 0x1e7c06f845916c2 0x191404a87df091a 0x294403381bb0646))) (q (q (w 0x342425881cb0fc2 0x1fb406884c7099e 0x387202ec2a3046a 0x174a033c463076e) (w 0x3462e28613179a 0x2420a2c0e10571 0xda4495415f8ce2 0x71e38681c68377)) (q (w 0x1f820e5c41d1759 0x10743f6860f0d62 0x17cc461824701c2 0x84c10c818d1786) (w 0x14d430b84b102fe 0xd642ca852f1536 0xb1a10bc05d0fc6 0x24ac3ed804b0092))))))) (q (q (q (q (q (q (w 0x1be469787771c0e 0x9c02e87e30322 0x186430b8bc301da 0x1f8c1ac852f0a6a) (w 0x3a3a10bc21700ba 0x23c26e8acb124a 0x1f8c2c985290042 0x272c39f408f80ba)) (q (w 0x34dc29989250c22 0x1140a18593011e 0xd6420e838f1446 0x2f0a047c05d0fc6) (w 0x184430b89cb0e32 0xd6423285331272 0x832112c05d0fc6 0x89429480211a5e))) (q (q (w 0x288c1c78045011e 0x1fb406487e1083a 0xd6410b858f0b22 0x2be2047c05d0fc6) (w 0x118c1cf80270556 0x166c2ce888d0286 0x12ec47789db14a2 0x1743f183590fda)) (q (w 0xe5c02286bc841b 0x6442b0812f0de6 0x4be0138445153e 0x294444688db043a) (w 0x14d20c8c14311d2 0xf0c54f86fb197a 0x2c4c34942178972 0x2f2a112c6630c22)))) (q (q (q (w 0x1d9c7304235843a 0x8944e58709042e 0x50c33b84b10972 0x85e2a582350602) (w 0x19dc10b819108c5 0x85e65c888c8323 0x14cc54f86111395 0x2a7c297424d8a6a)) (q (w 0x118430986171396 0x85c25c824d0556 0x50c33b82350322 0x184406a8a088323) (w 0x1c34719852f0e66 0x236a11ac4b9153e 0x23a45288463025e 0x8944e5412f8286))) (q (q (w 0x19dc09784b1046a 0x71a097c54b0286 0x12e406ac9cb01aa 0x38cc2978a9b0c22) (w 0x86c09741c78286 0x2b4430880d4825f 0x4bc2998939111a 0x64458f8323038e)) (q (w 0x1f8c1ac84650286 0x356106808f00ba 0x4be1cb83dd1255 0x71e63983e1071d) (w 0x30aa106c67d08c5 0x23c3f486b91176 0xad2112c0d50fc2 0x13947288b45080a))))) (q (q (q (q (w 0x1f8c1ac87011a12 0x23c3f486b900ba 0x23e11280d50fc2 0x14a407683db0551) (w 0x118c3f68d090b36 0x13342628a9b111a 0xd64112808f0962 0x3543f0805d0fc6)) (q (w 0xa8c22987ea80bb 0x1284346405d80ba 0x221c2a585b5033e 0x9dc1a4831d1c22) (w 0x1324456408f863a 0x89607f804081ab 0x2c45242358a12 0xb7c610805c84ab))) (q (q (w 0x117a12bc8730146 0xfbc25888b3087e 0x121c27489c91682 0x318c5a0429b81da) (w 0x19dc24384e90536 0xcdc12c42a38d62 0xc74676892704e2 0x133428b83f507e6)) (q (w 0xb8435887b30faa 0x95c27482a30576 0x211414d87aa84af 0x95e35882571cee) (w 0x44414829b0f59 0xb82138c0ff0d62 0x79c509429b8576 0x15742b188870bba)))) (q (q (q (w 0xa6c580856d17b6 0x148c328837b0f66 0x21cc3ea8845109a 0x1ac415d825704e2) (w 0x215c59c879883cf 0x2ed212bc287050a 0x3dc24286330c4a 0xc4c1a4832710fa)) (q (w 0xdec12b86510d62 0xd6473c805d0faa 0x9c60f3887309d2 0x17740e083370141) (w 0x1ecc1ac825704e2 0x2860f38e7900ba 0xa1c1a1822318e1 0x14941d086b10476))) (q (q (w 0x95e0f38e7900ba 0x133428b8405072d 0x1ac42be81f500c6 0x3b4158817f0a4a) (w 0x17419f80a106b2 0xa3c16181a91cf2 0x13a40f38257064e 0x12c41d3427190e6)) (q (w 0x6e413883db1a7a 0x213412b83270586 0x21cc274828f0142 0xb7c02e40a181da) (w 0x28412bce790373 0x9ec60840a183ce 0x82c19b896305c2 0x3246a285170b6a)))))) (q (q (q (q (q (w 0x195c15d86b1099a 0x79e050822509d2 0x82e00683651c21 0x2854314863317a5) (w 0x1e0418080770d1e 0x145c21483ef055e 0x79c63184e901da 0x82c322828f0cee)) (q (w 0x28411286b10742 0x85c0fd806883cf 0x63e1ac8489031e 0x940ea835b1765) (w 0x239453c8b390b9a 0xc9c3c885ed0be6 0x88c20284290b1e 0x34f428b86911086))) (q (q (w 0x120c0c784970962 0x13dc15786dd0602 0x3b41d0828f0d62 0x8941ed81e709d2) (w 0x36c3e940258142 0x3fc28440a196f6 0x1f54443823a81b7 0x79e0128d850636)) (q (w 0x1ecc0f3828705c1 0x39e473841e78576 0x9412b8aa883f7 0x85c264851a842f) (w 0x16fc5d5805d03f6 0x79c31f84870af6 0x14ba06dc6b101b6 0x79e3d583590912)))) (q (q (q (w 0x1ac43488b970b1e 0xb9a0fdc86b0602 0x7ee01281fb0986 0xd4c1ac8e7f0ebd) (w 0x118c0078019002a 0x7d210bc4b10986 0x3400981790102 0x17fc1a482e1110e)) (q (w 0x1a4428b8b470bfa 0x7ec27582170636 0x3b44a4830102fe 0x9435882bb10d6) (w 0x2fbc11280db0cae 0xe1444240db81b6 0x26ec3fe800904aa 0x27c42d9851b078a))) (q (q (w 0x19844a6857f0992 0x193424385bf05be 0xaec3d980110c7e 0x7ee06d80250d62) (w 0x121c2df85791299 0x19140b442178d62 0x1ac410b8d850cde 0x36c0fd8025129a)) (q (w 0x14c03f83ae82d3 0x5540ac84850172 0x28ac22689730446 0x6e09e801b027e) (w 0x14e348830106ad 0x39e430f805d0036 0x19bc0b488451032 0x145c4a6843916f6))))) (q (q (q (q (w 0x85c27586b11b0a 0x2e60fd802501b6 0x145c05c83c90191 0x7ec27582171b0a) (w 0x2e606d80250d62 0x234418785b503cd 0x1a442c7894d0cde 0x21ac18084630962)) (q (w 0x2f428b40c981da 0x4f62d983c9017b 0x119406d80250192 0x12c4348858f0a5e) (w 0x21ac18086b108c6 0x32607684610c2e 0x145c21c801b05c1 0x1a3c2da861f0f56))) (q (q (w 0x2dec3378691061e 0xaec4a684c309ca 0x195c06d80250d62 0x2e605c886b0602) (w 0x2e4264813d0d21 0x21ac18084650d62 0x132469d86908173 0x187c00d8438827b)) (q (w 0x2dec17c86910a2e 0x13ac09e894d0986 0x14940f3401b8d62 0x4f429680c8827b) (w 0x149462d805d0036 0x252443583010172 0x36c012828f01da 0x6c07f82348037)))) (q (q (q (w 0x9616d805c8037 0x102c04781a306c9 0x2e61f98dbe811f 0x28da064c01b05b5) (w 0x69c29786070c2e 0x16b4554800f06b2 0x15ac3378b970636 0xc7435886910b1e)) (q (w 0x2d9474a8df6827b 0x10f45bf84090472 0x118430b852f1086 0x4fc1ac80bc827f) (w 0xed42c780ff09ee 0x4f44a685b30792 0x1334348856b0cde 0x17400d831d0d62))) (q (q (w 0x3843bf40bd8192 0x4f44a685b3017a 0x15ac337831d0d22 0x324358801b099a) (w 0xe8469e85bc817b 0x354a09ec22909d2 0x181c114813d0346 0x133418e869101c2)) (q (w 0x13a41d086b10036 0x2f4c68c413d817a 0x18a428b842907de 0x6c266856b0c66) (w 0x2f427480c90d62 0x22c443940bd827a 0x6e00d80bd044a 0xd5c4a48b05031d)))))))) (q (q (q (q (q (q (q (w 0xa3c28f84a306b2 0x3264b9814e817b 0xf9a09ec32b0b41 0x4fe1f085cf09c2) (w 0x1720aac3b90f85 0x199c4fc415985a6 0x15245148c4682d3 0x18641488293030e)) (q (w 0x19e20c7c2af0566 0x7e1cb838f003e 0x79e07c80fd0d79 0x156450a80430f15) (w 0x304c37986fd03ce 0xcac7348dee8087 0x85e25d885a83f7 0x8cc0a842238022))) (q (q (w 0x8e60818804844b 0x17211dc28f0085 0x164441942558332 0x9c613480af1342) (w 0xae213dc4d31121 0xb94538429b81e6 0x13c42778c528547 0xaa6140822e854b)) (q (w 0x34e2155c3e91565 0x165c47642b58162 0x1e34081879885a7 0xb7e081876485bb) (w 0xb9e2cd81371599 0xbae09880f10299 0x35217ccd311549 0x3cc0d040d58d5a)))) (q (q (q (w 0xda42698e2d1c82 0x17403d83950a02 0xc3e2b2824705b6 0x1f0456e880909da) (w 0x2b6c0818805083a 0xbba189c7a30cee 0x171c0e483a7156e 0x231c48a8c150432)) (q (w 0x48a198c0ed0d8a 0x1cfc1d38863156e 0x2cf42e3844506aa 0xd0e60a845f08c6) (w 0xae408881a30ed1 0xe541b48e2d08fa 0xdae2b280e1023e 0x47c1b5893d072d))) (q (q (w 0x37c123834306d7 0x1e8c28084d30662 0x40c402841d0a0e 0xdae076836a8663) (w 0x1ac1878ca308fd 0x117c1d38809087e 0x3904005836b122a 0xc7428084d314a2)) (q (w 0x19443e085070f46 0xc4c4098103100a 0x2e20e83311016 0x256410e82911055) (w 0x1284253817f0566 0x24f432286930cc6 0x163c18e80ed06a6 0x1ac0388bdc861f))))) (q (q (q (q (w 0xc4e2308a230c26 0x1cf461f82e91575 0x17345c2873f1142 0x364c2f985cb0b8a) (w 0xc4c1ac8455061e 0x12ec258841d01da 0x2f42174c4b30972 0x1ec4848ce50096)) (q (w 0xd6c3728c1d00ba 0x28241a9893d06b2 0x202c37d87050e6a 0x172c2e283c30e7e) (w 0x40c20e8d930be6 0x160a187c4b30972 0x14e40cc81a30ffe 0x18c41a9893d0942))) (q (q (w 0x6662a586930c66 0x178c0cc858f061d 0x12c44088103100a 0x47c57b8a928333) (w 0x288c189806b00e2 0xc8c3d180df0332 0x12e42598adb05d2 0x201427b848d0016)) (q (w 0x1a4a005c8110206 0x7fc1d3411f8942 0xba62bb888e8333 0xc3e27284e90765) (w 0xe7c42880ad19b1 0x32ac1b28581076a 0xda41b389f30eea 0x1ec5bf839307ba)))) (q (q (q (w 0xd4c02e81dd0ec6 0xc4e27b834b02f2 0xd2c198c99f06c9 0x22f41e68d8e86d7) (w 0xdc1b280ed01ea 0xdae1a9836b0aca 0xe1e019801b0ed1 0xc4c3e085430f39)) (q (w 0xdac2bb83870ec2 0xd2c0bc817b0ec6 0x1904198431386ce 0x40c3ea87630aea) (w 0xd9c1a583130eca 0x118c18081448627 0x12ec23884bb12a2 0xf345d8433182f6))) (q (q (w 0x1d8c3eb85a70416 0x8921a5c34b06ce 0x118c18080e1006e 0xd2c33b84bb12a2) (w 0x896189877b06a6 0xc4e4f68b370009 0xb6c1ac819106ad 0x77404a831300ba)) (q (w 0x1dec1128e110ebe 0x1b720c8c761070e 0x1d8c2d3854102fe 0x21aa16dc22506a2) (w 0x1da414786dd0ce6 0xebc0a080f70226 0x6441d483a30ec2 0x1d7a189c45101da)))))) (q (q (q (q (q (w 0x1da43ba82db017a 0x120430f86550ca2 0x5041a7834d0626 0xea41d18761075e) (w 0x13dc24680ed0322 0xe1c3bd42db8cae 0x1efa16dc76105b6 0x95c3af42e985d2)) (q (w 0x1d8c16d87f105d2 0x1d841d7822506a2 0x95e0c883a90746 0x642052c0550149) (w 0x13c45b04191802e 0x426089810885b7 0x252152c4eb0549 0x393443d42e992e2))) (q (q (w 0xcbe218832e8627 0x301a062c0c50129 0xc9455a434b8c8a 0xdae2ec84a886cf) (w 0x27520abc23702ad 0xce415042378b9a 0x4fe1ba813e8543 0x8a19cc3450b3d)) (q (w 0x19dc104402381d6 0x9f613e805c8413 0x172142c28500b9 0x15dc02e4287850e) (w 0xe762b6805c868b 0x1721d2c57100b9 0xa2402e42d785ae 0x9ce139805c8513)))) (q (q (q (w 0x17203fc07f00b9 0x7cc02e407d80fa 0x7060e0805c83e7 0x1720e2c1c500b9) (w 0x66c02e4197832e 0x7ae0f5805c8337 0x1720f2c1e500b9 0x7bc02e41f183e2)) (q (w 0x1760fa805c83df 0x73a0e6c1d30399 0x74c0d341cf83a6 0x6960e981a4834f) (w 0x160a0fac1d30b09 0x74c04143ab83a6 0x74e0e982e08107 0x27da047c20b011d))) (q (q (w 0x14012420b8bc6 0xb8612b876101fe 0x1d84170801b0ef5 0xd3432e845085c3) (w 0xe8c1d483af0282 0x1da43b08191069e 0x140ac43b385c2 0x3fc1d98451054a)) (q (w 0xe8c1d483af0282 0x95c0c882e10ed2 0x23c08a41598ec2 0x123431484810eee) (w 0x1abc18e838716fa 0xebc0a0834f069a 0x15d40c883a30752 0xd4411285a70a72))))) (q (q (q (q (w 0x1d8c12b87610a96 0xc7c152408f82b2 0x5fc0a2411589a6 0x1ec35f82470246) (w 0x11f471680f70bd6 0x77422881150cea 0x23c1d483a3069a 0x39ac24041418eea)) (q (w 0xd340a087690caa 0x200c28b4141869e 0x5fc2a0858f0bfa 0x123435f84eb0d72) (w 0xd443b481d30aca 0x14941a28141044a 0x23c2b4877508a2 0x19720a0c7630aea))) (q (q (w 0xd340ee8141022a 0x23c29283a3069e 0x9b4461411588a2 0x17ac2b24141860a) (w 0xd4435f817f0a7e 0x13ac2464145844a 0x1954084865d0902 0xd3c1a681450ed2)) (q (w 0x195c228811508ca 0x73413d865c8213 0x158c2ae85c304a2 0xd3404783510ca2) (w 0x1dd20a2c115069e 0x42622881450212 0x5162b282550a7d 0x14f20acc17f0d89)))) (q (q (q (w 0x51425d81590d16 0x4540478351044a 0x646443850c82b3 0x14fc29e86b90b56) (w 0xabc36e830102fe 0x19743b4828f01da 0x5140ac877b054a 0x1d8c11283510212)) (q (w 0x4541d1834f069a 0x6e4410410988a2 0x69445841598212 0x247c29f822902b2) (w 0xd4408488210c82 0x692084c115044a 0x190448f853f0452 0x5161a28144822b))) (q (q (w 0x624047835902a9 0x5e40bd87c882ab 0x1d7c08485eb02b3 0x15d408a422982aa) (w 0x5dc3ca853c822b 0x1d8c04781090ad2 0x242a128c775044a 0x22440ac822b07be)) (q (w 0xda42c785c311de 0x5e4725853d1742 0x15a426a825102ee 0x19440aa875f0212) (w 0x8943b182290eea 0x2020aac08f06a2 0x17435c830f168a 0x12c425d82870ef6))))))) (q (q (q (q (q (q (w 0x16a40bc80ed1252 0x4240bb853d0b1e 0x1d8c0aa8345044a 0x8341ab4081811e) (w 0x55607683591c66 0xbf4296820d163d 0x4ac461415981da 0x14c4297866511de)) (q (w 0x1d7c047848902b2 0x1d7a040c2df0102 0x20840dc81151cf2 0xd4411287630102) (w 0x45641088b10103 0x30ac258809302a1 0x32fc3878a650422 0xcac1948e07048e))) (q (q (w 0x1d8c35c812701c2 0x13ac07e808f0102 0x24e193812508a2 0x2a4665821d02d1) (w 0x17447038c1b0e1e 0xa5430d84f708ca 0x23c16186150d42 0x17540fb8c188257)) (q (w 0x306c38c87791256 0x324c1f4812b1a62 0xb0c30a861b0d42 0x77416480fd024e) (w 0x4ae0498465011e 0x15a40bcc92b0ebd 0x19442b3855f06d2 0x5e20fbc3510ec6)))) (q (q (q (w 0x1dd40d8854d028a 0x1d8c44b85c303ee 0x23c0408351044a 0x24e09581a90126) (w 0x20404987770ed1 0x1ec04080248127 0x20412340938126 0x39341ed83a68257)) (q (w 0x38470d84830962 0x14fc2a082b90bfa 0x5160bb817b0aca 0x12c40f081af17bd) (w 0x10144288e1b015a 0x2b043018a85025e 0x2b603d84f706b2 0x2b43af81450211))) (q (q (w 0xd44112876303ba 0x1da40128093011e 0x4e409580810eee 0x163c0be8a7c8127) (w 0x4240bb83310a82 0xd4411280050aca 0x24c3bd84650102 0x2060408025011e)) (q (w 0x2043b281030229 0x5d41f284468103 0x1ce45e7890d04c2 0x23e33284db1906) (w 0x12c1b783d11765 0x48c01082b08127 0x79c33940ad81d2 0x1884079819c8213))))) (q (q (q (q (w 0xc7417f412b8c6a 0x2640b241398cde 0x223467f87c2828b 0x22720bbc18906b2) (w 0x121c14141798d5e 0x5f616b881082f7 0x2fa0cec27315d9 0x692026c0c3009a)) (q (w 0x15041ec8227006a 0x77671f87b4806b 0x367a0fbc02d0105 0x9c0c9420d89d6) (w 0xc0c14883b1055e 0x1b42112c6f50e0e 0x48c1498cc3008e 0x1ec0c48c5b06ba))) (q (q (w 0x38c6e54227931a 0x11402481228453 0x37dc65a8ce2808b 0x8ae25f84b70b8a) (w 0x59a128c4f11bad 0x379212bc47d10ce 0x255408a426187fa 0x58c0b381310266)) (q (w 0xac01486dc84db 0x9ce1818dde8053 0x78a141c07d15dd 0x3962037c06f030e) (w 0x1a84444889110ee 0xb7e332851f137a 0xb8618e834b1139 0x313a17ec3ef1c6d)))) (q (q (q (w 0x70463042ff86b6 0x152c5dc430f874a 0xc041a98b1e8663 0xd36076889d191a) (w 0xa9c404858f00a5 0xf40d24053869a 0xd3673c8842834b 0x6400a800f0101)) (q (w 0x2b9a00ac427001f 0xe942ec81c106d6 0x661438da50a46 0x65c045827d045d) (w 0x201c005880e869f 0x116c00f400b8cae 0x85447e40e781ce 0x110c0e5839686a3))) (q (q (w 0x1b7423184610042 0x1bca010c0ef0052 0x30c2077cc130212 0x143c42741cb8926) (w 0xdae04d800e86af 0x2524435828f01dd 0xa444c8a2281df 0xe8e1a180d8870f)) (q (w 0x17e409043a988ea 0xd3e2da834e875f 0x20921d8c5b9001d 0xc1466343b38206) (w 0xee640d86dd04e6 0x253c11783c90869 0x35521e2c08b0186 0x10a1c3c387083a)))))) (q (q (q (q (q (w 0x29f423185910052 0x20b414784bb01da 0x1f408880608087 0x36ea030c381038a) (w 0xdcc69641c58366 0x1aa425d83a28793 0x93c0e743a38f6a 0xc0c3348e6c839f)) (q (w 0x1b0c321870a849f 0x38459b43d79cba 0x26e4665417782ee 0x280415c43d98b02) (w 0x12345af43dd81e6 0x20540a443df8ec6 0x2764057893c87c3 0xfa614e84f287cf))) (q (q (w 0x242c2f881f51acd 0x9a421080af134a 0x8640f143eb8cae 0x68640a81a083c7) (w 0xc8c0cf85b512b5 0x46c3798bd087df 0x73a08dc58d03ce 0xa3c6dc405780ae)) (q (w 0x1a0c10e867e87e7 0xff63aa870a87f7 0x1d8a20fc11116d9 0x202219c07d00fe) (w 0x3600b800d0026 0x4e433813b0709 0x29e447281ff070d 0x4ee40e8558802f)))) (q (q (q (w 0x1bdc43187290451 0x8c26e8acb00d2 0xe34101402380d6 0x204a034c505080e) (w 0x365440d420385ae 0xdac06043858dba 0x119401187ae8183 0x1a407681270e9a)) (q (w 0x1d34093807100d6 0x2e34060402381da 0x30635781be80d3 0x2e34034842b001d) (w 0x8f435241bf8512 0x30fa144c3850656 0x22dc157436b953a 0x1cb4450832d06a2))) (q (q (w 0x12e425980ed0786 0x172c196c26706d6 0xdac1338425070f 0x245410c81c8871b) (w 0x109616b800a880f 0xb5c4098acf00a5 0x13ec25d838d084a 0x5ac27b84b109fe)) (q (w 0x101c463438d8046 0x3b41c68a510d8a 0xd6c1ac80ee871b 0x12ec339811d072e) (w 0x2524435828f09fe 0x118c48a82fe81df 0x86407782ff9cba 0xe3443589490906))))) (q (q (q (q (w 0xa22011c0ed0046 0x3be27d84bb02ea 0x39d419485c5002d 0x7bc1b388868513) (w 0xa1446880c1037e 0xdc29e40c1801a 0x6fe2d581970552 0x11821b3c4f108d9)) (q (w 0x28841cf845d01ce 0xe5c1da836d00e6 0xd4c1b28143071e 0x18dc6cd822880e7) (w 0xd4c1ad84810db6 0xf4039436586d2 0x127a01ec53b0a72 0x29c417684d70966))) (q (q (w 0x16945348a210cda 0x7641cb835506b6 0xf428e85c70aa2 0x31446c98b930b1e) (w 0x14941e485c50ab6 0x1241b2403d883a 0x44c177890916fe 0x202c32a87ad091a)) (q (w 0x13dc32b841d007a 0x1ce32284650046 0x16d446883671299 0x1e5c3d881d98b66) (w 0x19143908bc1059a 0x2da471142ed801a 0x3dc1b3c54306cb 0x18dc24682ef0f62)))) (q (q (q (w 0x203c32a82ed0c72 0x8c1d584f700e6 0x340ec40738cae 0xe8c089836683b3) (w 0xf43128627091a 0x204c42788590caa 0x8c1d584f700e6 0xcf406c403d8cae)) (q (w 0x1e82039c665083a 0x23bc52880730e42 0xf406cc4bb049e 0xa8c415403d8046) (w 0x2e4c076818f049f 0x19dc20e85c50ab6 0xbb673c883e831f 0x2fcc423418f831e))) (q (q (w 0x210a19ec0d9109e 0xcf40c7884b17e6 0x364a01ec023007a 0x3dc177418f940a) (w 0x242402480ba867b 0x14041228acb05de 0xf6c196436794a2 0x196c1b484fb09ea)) (q (w 0x107427b86a91212 0x2340fb80c2865b 0x155c0078e031a36 0x37041be8b571af6) (w 0xd1c31986351482 0x19440ec8dd50d26 0x234418e86450a46 0x63a1a3c00d066a))))))))) (q (q (q (q (q (q (q (q (w 0x3b432d84fb070e 0x1074322831d0962 0xf42a2846506ce 0xaba1b3c023083a) (w 0x8a41b582671b2a 0x11f436d84d3019a 0x2dfc024836906b6 0x200419e82ef1212)) (q (w 0x10741b380d9091a 0x119401184f70cae 0x117c21f8b568093 0xcf41a384b1022e) (w 0x1c845e087970f62 0x8c27b8657091a 0x36442c40cd8ca2 0x8c024880f019a))) (q (q (w 0x272c1e14049807a 0x239c44680e70c22 0x24f4066c189166e 0x35bc0f040e79012) (w 0x36a403c8c5106d2 0xb44ae407984d2 0x5440a78947009e 0x13c4007808d02ee)) (q (w 0xec4349404f801a 0x11b4319862506f6 0x1944027847f08fa 0x13e00688d1063a) (w 0xcb20bbce790f21 0x13e32884b1009e 0x11f405d83691a59 0x91428084d31596)))) (q (q (q (w 0x10742a2804f14a2 0x12340bb833d08ca 0x1e420e80e709ee 0xf432b804903ea) (w 0x2844066403d8046 0x107401e80d9108e 0x93201ec0490046 0x14d40a187c3043a)) (q (w 0x6241ac888d15a2 0x8c01e884305ee 0x13c46c1403d8092 0x44c215809b1316) (w 0x195c0e94049801a 0xc2203cc023009f 0x2ee15782b10302 0x1c946ca895f12e9))) (q (q (w 0xa4c11480bb055e 0xdac022835b0db6 0x13fc27d890b16fe 0x3b403d82ef0cb6) (w 0x2cb2066c4bb0972 0x134c19e847f087e 0x38f46ca40e78caa 0x231c1d380470c26)) (q (w 0xbbc362836b08be 0x39c18f80ed00f6 0x12340668a511192 0x8c27b865700f2) (w 0xf601e85e308ca 0x31442f983e514d1 0x303c0eb81d5120e 0x206c36e838506a2))))) (q (q (q (q (w 0x2b1a023c41d0482 0x255c64a81ff1442 0xe14077866d0652 0x12cc25d8cad051e) (w 0x1e60768de10972 0x8c03c80ed1499 0xd540234079807a 0x14044648463167a)) (q (w 0x1ca023c0ed083a 0x294402388ef0c86 0xe9c0d78c0e808f 0x2944076881b070a) (w 0x245c08540739bc2 0x39a418f814707ae 0x32b4023807313b6 0x1e46f088c91cba))) (q (q (w 0x314201ec03d0046 0xac2023c5cd04be 0x150a039c2af1b2e 0x103428240798352) (w 0x18d40e140cd89ba 0x21bc5fe881c81cf 0x3a077c0ed051e 0x169c166410b876a)) (q (w 0x4520a1c5230ad2 0x69429c41478262 0x169c587863116ce 0x626353863f0aea) (w 0xf120d2c325069d 0x4c421980810072 0x80468d814f0506 0x34045827d064a)))) (q (q (q (w 0x7562d9800e8387 0x75e214842f001d 0x13ac6158d3d001d 0x27ac02e41ff8d5a) (w 0x221c52942018336 0x1eaa10ec00d0636 0x62431f821d1cf2 0x62625881b90636)) (q (w 0x6c414780650561 0x2b6c2f5884e80cb 0x17ac40342418976 0xb641208835048b) (w 0x6260c481b90022 0xa3c64a832b00e5 0x19dc0668c328483 0x10742e284b90966))) (q (q (w 0x212c032880e819b 0x21b427d89ac80cb 0x37542e4841d0f26 0xcdc31986630b1e) (w 0xc74676868f0d22 0x1aac31f80110962 0x44032800d0c9a 0x8c4039424d85b2)) (q (w 0x1e8c676828f192a 0x12c416c824d0f5a 0x3b435586770022 0xb64032424d801a) (w 0x11dc20140658022 0x92c21d84f102ce 0xd246ea800f0492 0x33b434883370b66)))))) (q (q (q (q (q (w 0x92e006831d0272 0x9f6355863f0962 0x1eb44d684fb0199 0x12c418e868f0cc6) (w 0x1494355863f0022 0x624126827d0f62 0xc9c64a40cd8372 0x5dc41f88091baa)) (q (w 0xd342e4800d1cf2 0xb6418e86910b1e 0x1aac31f80110962 0x3360c480cd0372) (w 0x32545d282651385 0x20d416c824482ef 0x6e4126c011048b 0x12ec42c40cd819a))) (q (q (w 0xa0e25d884e84fb 0xca425e8c7d02ed 0x1ca0bbcc950656 0x135c26e817701da) (w 0xa3c64a832b1bee 0x4414182d915b6 0xb2a0bbc27d0372 0x8ac6e842cb860a)) (q (w 0x6e4008883508ca 0x3340bb860d1072 0xcdc1a440cd8312 0x10741bc850482ef) (w 0x1cc352418990ae 0xcac455422b8b8a 0xa3c076884d0456 0x1fc40f788e08457)))) (q (q (q (w 0x26412c85dd1322 0x69444382850382 0x6960068523073a 0x346c60181e50075) (w 0x19441ce8523034a 0x13ec0b587990456 0x215c33b84b10312 0x20ec3d988d10c8a)) (q (w 0x3340be800d019a 0x349c06486928313 0x2b2a064c6710266 0x211425c84fb01de) (w 0x12cc5d286a481df 0x265c4c841a58972 0x17140d283db06da 0x2346c441a5850a))) (q (q (w 0x17744c887f10866 0x69442681c104b2 0x3240c6820f0132 0x12c40e188870562) (w 0x10741478845063a 0x1e64142883b10ae 0x1074282816b001a 0x3b43d988d101de)) (q (w 0x6240be883b10ae 0xaec0e940c9819a 0x3b427d865a81df 0x626066883b0192) (w 0x18cc246834706c9 0x76407386930a86 0xc7432287b30226 0x215c48987990caa))))) (q (q (q (q (w 0x2cdc42240e79076 0x3bc408818901ce 0x33407684b10192 0xc740c8821c8193) (w 0x1ecc073c00d0636 0x33425880c90d5e 0x62618c8e828193 0x19720c6c65116c5)) (q (w 0x32410b41919912 0x30ea064c0cd1076 0x2042066c063065e 0x33020d2c01b0066) (w 0x19f443541c19c26 0x215c0f2c5c50bda 0x35a20f7c1a510b6 0xdec5f18563103a))) (q (q (w 0x85e328828f07b6 0xc0c1828d870bd9 0x14f42c786810062 0x85c0e0813506c6) (w 0x7bc4268523073a 0x1994258801d0336 0x1ecc0d2885b10ae 0x58443384848063)) (q (w 0x11342fb81350c52 0xdec64d8d5882c3 0x66e29186510742 0x4c410681891619) (w 0x66c6a88381022a 0x21343288523073a 0x12c401887c503ca 0x1ecc42b81a510b6)))) (q (q (q (w 0x740a34031801a 0x18407b881d02c6 0x279c0b6884d0242 0xe7c44585110de2) (w 0x1084204879917c6 0x12c42328031080a 0x12dc076885709ee 0x1ecc0d2885b097e)) (q (w 0xc6064817d001a 0x216c42b88811089 0x38e40648031034a 0xd6c6af40318192) (w 0x1c2c40e8ca880c3 0x32541f9810f0652 0x150a0a3c28f18b2 0x219c129863b039e))) (q (q (w 0x66e32a811302ce 0x18ec1fa899b0a85 0x4d432e81671a2e 0x219c19a81131182) (w 0xcd40cd81670a2e 0x12c400487b30337 0x3d45fd41c181ee 0x4c404fc319013e)) (q (w 0x23040cd826d02ce 0x7043d9800d066a 0x51c40882ef01ee 0x3240d2885b0962) (w 0x222a07ac84d0062 0x51e134889118d6 0x361a0cdc0ef0061 0x108406341c18b9a))))))) (q (q (q (q (q (q (w 0x1ec3cc887104d2 0x2fec0168dfc839f 0x2246ec8d170632 0x12c400481cf08da) (w 0x44c19a81670ca2 0x1ecc40888c1026a 0x27c08a4009801a 0x59c098800904da)) (q (w 0x1ecc19a81131182 0x32401888570962 0x26006819b1022 0x2204fc02d13f5) (w 0x32471c80f50a46 0x2473c88448013 0x266c10040098062 0x59431086310f8a))) (q (q (w 0x4d42fb81610aa6 0x30ac3f8844d050e 0xc600683450d72 0x6411081bf110d) (w 0x341a286b90062 0x2c3466087c48033 0x21341d2818d0672 0x4d400c884502aa)) (q (w 0x109c3f8844d0f66 0x12c46158e1b168a 0x32435c81a510b6 0x32471c800d0012) (w 0x4d446081d28033 0x109c3f887b30063 0x1ae42588c2b1c36 0x38e406480090032)))) (q (q (q (w 0x193c00740098192 0x121c2df8b6f09d2 0x279c3d640198d6e 0x2d0426984eb0f62) (w 0x121c00880190b0e 0x3d606484b10012 0x5ec0868d7d001d 0x3d435984870962)) (q (w 0x90a004c0c90012 0x326195823f185e 0x3d6044807f129d 0xa1404d81670f8a) (w 0x1f14016815282c3 0x23423e8151029e 0xa140b087f10026 0x1e640e188871636))) (q (q (w 0x1ecc468850702d6 0x215c20e831d0012 0xb6246800d1076 0x1fc569848d0f95) (w 0x5844438205130e 0x5ac3cc82850136 0x1ecc20e84f10a0e 0x1b4c41d88570012)) (q (w 0xb6006802d099e 0x1fc4c881331b01 0xa1472081611982 0x1e640e1800d110e) (w 0xc74246890302d6 0x107428084d3005a 0x2441d88570f66 0x1e6414280f482a7))))) (q (q (q (q (w 0x240c72086d302d6 0x1404269848d02a6 0x215c00487b3083a 0xb6006802d1076) (w 0x135c26e8ba516e1 0xb4c47689e70b32 0x3d64268857189a 0x65c60181eb0789)) (q (w 0x5cc422839d0a46 0xd240bb888710ae 0x240c0b58799050a 0x3d432883f10602) (w 0x216c00486bb0f66 0x3441d8857005a 0xbf42b9402d82fa 0x5ac09085af01ee))) (q (q (w 0x1fc40768799110e 0x234453980c10692 0x1abc18e82871076 0x1ecc006802d17de) (w 0x140c4678abe8183 0x206c18183050e1e 0x1fc052820481eb 0x221c53987cb08fa)) (q (w 0x268a052c00d0f32 0x1784052832f03e6 0x1e64168808b151e 0x221c24680f502d6) (w 0xc04143834902ee 0xb440d884d18b2 0x30442d80091076 0x30ec0934153801a)))) (q (q (q (w 0x336066812682cb 0x244268c5901e9 0xe4300805c81eb 0x2640a481d10186) (w 0x4d4088808900fe 0x3c23e87cb1286 0xa1c53981610026 0x2041e98d888027)) (q (w 0x1f403f819d1896 0xcbc046843103e6 0x4e14380130742 0x16c462581f1045d) (w 0x2a3c052832f0862 0xcdc44382d10116 0x3d40b587990026 0xaec1438153091a))) (q (q (w 0x20ec016881b0602 0x4e00680c110b6 0x1fc06184050a0d 0x345398e410112) (w 0x594143848d019a 0x4c01680091076 0xe46b4805c80fb 0x22403f814901ee)) (q (w 0x3c7208135172a 0xe94328828714e6 0x182201cc00d152e 0x56c0a783d314de) (w 0x2fc03f8e4109a6 0xe4218832f011a 0x1f40b58799091a 0x206c180828f050e)))))) (q (q (q (q (q (w 0x30442d883b0cca 0x340168013074a 0xc0c182870a8027 0x1ecc0768012805b) (w 0xdec0ea401382fa 0x1944291847b0a82 0x2ec1728875109a 0x14041cf84d30e4a)) (q (w 0x107433b800914a2 0x25640bf8979108a 0x10fc221835306aa 0x117c231861b0c26) (w 0x23442468e79118e 0x215c00480ed0f66 0x11fa01cc0131076 0x8dc32a811304f6))) (q (q (w 0x19fc0e9843f0886 0x3b424687b308be 0xfc418186650012 0x211203ec83b0026) (w 0x1f442d407f993a 0x74a01cc8570072 0x196a03eca65066a 0xc7403e40a581da)) (q (w 0xd54342407d8d5e 0x117c231867f0886 0x4cc154820e8177 0x7dc0418149005e) (w 0x2342d4804d04f2 0x34145832f0862 0x1244fa800e805f 0x3dc01781d30caa)))) (q (q (q (w 0x216c1f8830105de 0x5ac3d9879900fa 0x123473c8845014a 0x4e41d80390026) (w 0x11ea01cc04b0729 0x18a431982fd04c2 0x9dc44e8b7d0da6 0x126006831d0b4e)) (q (w 0x48c07c806107ed 0x120c3cc8c3b0842 0x302c609404b81da 0xa3c07680ad0242) (w 0x3e417d83f6809b 0x1360768483009a 0x13dc02680a70095 0x4c0d2885b02e6))) (q (q (w 0x12e42b817d0012 0x120c07c87371291 0x3b44c4830305de 0x18ec02b8b98809b) (w 0x2eda02bc8670cba 0x87a03ec1670322 0x1f4312843f1b46 0x59c51582491a7e)) (q (w 0x148c4608133066a 0x8dc0a340ad801a 0x23bc22f85970886 0x45404f80c28183) (w 0x22c04b8d1718ca 0x3043cc8dd908da 0x4d402b80ad0692 0xcd446081670262))))) (q (q (q (q (w 0x216c27b846509d6 0x3dc3d9800d034a 0x1fc026881105de 0x2624181830110ae) (w 0x69442d800901da 0x83a025c04b0026 0x34443407f801a 0x306006899c815b)) (q (w 0x28aa066c00d0be9 0x3419040f5801a 0x51e0068ad4822b 0x34fa0a4c00d15d1) (w 0x346a2414f801a 0x56e0068dd482a7 0x37f20b0c00d1c81 0x345884165801a))) (q (q (w 0x646006827682f7 0x154a0cbc00d06ed 0x34069419b801a 0x676006850c81a7) (w 0x36920e1c00d04d9 0x3410641cf801a 0xd140df892c801b 0x2624180891d108a)) (q (w 0x2624180834901da 0x69442d800901da 0x12c14380130d72 0x15a0eac1d303a3) (w 0x30ac0b387f109aa 0x13ac19a81130062 0x21140ea804b0d72 0x1ecc00981d11cf2)))) (q (q (q (w 0xc602b81668027 0x4a025c30318f9 0xb5c40740578372 0x75616b880683a3) (w 0x79614780731929 0x2eec4a788f9123d 0xd2405685b50116 0x133c278809b01a6)) (q (w 0x26e125865f022e 0x1eb43c986ab063a 0x18fc2438011107e 0x202404d878883d7) (w 0xc74355863f090e 0x30ca04dcde905b2 0xd543098443040e 0x7ac2e2846308be))) (q (q (w 0x2f0473c841d0cee 0x13470741eb81da 0x24120f7c011109e 0x3b40f7855b03ca) (w 0x135c02541e5883a 0x279c4768989040e 0x7bc2ad81e50cca 0x12e20e80ed03d6)) (q (w 0xcd40f2c1130061 0x6b40ab81e083d7 0x5ac2f5809a835b 0x212c03d8e79024e) (w 0xc1405d409b8022 0x216433283f1040e 0x212c3908e790136 0x3742025c0110096)))))))) (q (q (q (q (q (w 0x19dc41a80ed0482 0x26e02584870022 0x1ea419a827b0061 0x20d42e282ef01ee) (w 0x26c41e804d100e 0x44243804b1072 0xc6009800900ae 0x117a025c43d074d)) (q (w 0x107458d82ef1666 0x19204dc0ed0c9a 0x2402b809b01da 0x2452032c0310026) (w 0x133400c409b8d0e 0x19402b824d0026 0x13440540198026 0x7be13d8514809b))) (q (q (w 0x146424a89b305dd 0x7bc4b484cb09d2 0x1adc16c804d0b8a 0x373a026c10d0022) (w 0x1834026884b0bd6 0xc4004824d0032 0x4c008805700ca 0x17ac00882ec8033)) (q (w 0x4c2ba80570063 0xb64404404d8032 0x15d402680659cf2 0x136009801900ae) (w 0x5ac1808a650f25 0x16ec427865b1312 0x443d680ed0336 0x43601885eb0d6a)))) (q (q (q (w 0x16ec5328ccf1209 0x5ac3d187890336 0x4416c80ed0cb6 0x13408680650d6a) (w 0x4c00c80570012 0xc601880648013 0x1360088bab0489 0xc2032ce791011)) (q (w 0x640098009009a 0x51403f400980ae 0x2406b882e8027 0x24439401982fa) (w 0x1b8c20280608063 0xe7c2458d6b0a26 0x20ec26984911282 0x2134706836f1bea))) (q (q (w 0x2441783ed0962 0x15e0188222809b 0x9a4177806f0dc5 0x12fc1f684b7073e) (w 0x1bc0b6865a80df 0x12fc25b871b0dda 0xfb4026805701da 0x215c417803110b6)) (q (w 0x269200cc0190012 0x20ba018c25f0356 0x6600c800912de 0x13633287f710e9) (w 0x15e004809d105d 0x51c09983ff0541 0x355a037c3350516 0x20ba04ec6b91856))))) (q (q (q (q (w 0x146a06bc00905d2 0x2d2c632809d143e 0x6406b883b0d72 0x404408833501ee) (w 0x24245882f00ae 0x15e03781ce8033 0x224200cc0190f65 0x25c0bd406f9196)) (q (w 0x51c19f8930813b 0x4360d2885a81af 0x373a0a2c1b90031 0x5f642581b91842) (w 0x2600480a30031 0x2e72051c01102f9 0x5f626d8659077a 0x440048daf1015))) (q (q (w 0x21720d2c1450032 0x38144da80fb08ce 0x69422080ed1ad6 0x62004c009028a) (w 0x11a2004c00905b2 0xb1a00cc4e106ea 0x207443186c30072 0x107400b832b0e16)) (q (w 0x10741a8828f0512 0x1b5201cc0e301d2 0x6f460740fb8892 0x1b0418486ff03fa) (w 0x19cc0f380f90e3a 0x162c09d41458432 0xc0c09e802d0277 0x2ff410c81450cca)))) (q (q (w 0x69614784830562 0x32209dc13b0e15 0x10c039828f047a 0x20b420e80170072) (w 0x24011828f01f6 0x110c1b8401790d6 0x584230841509a6 0x8ec00e802900c2)) (q (w 0x69441282190f52 0x20d4081886b12b2 0xa3c00b88390d0e 0x5e0048657091a) (w 0x21f4096881d0dbd 0x5d419482f309ae 0x38c46b80270cda 0x1cc28f055e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885302),(2,1026874047126208553),(3,8892375605650314944687),(4,983093),(5,1080987068086034486),(6,8302003201657854443670),(7,14631420108),(8,2040039),(9,67102393589124028188278929),(10,1085491219885859020),(11,8855446017775900205096),(12,56630687973455),(13,16980385847),(15,1842016232623218706),(16,558508479892332549),(17,968340446848131112),(18,426024),(20,37936842579973),(22,1783494176009527342),(23,72846230163908455126147113),(24,62126098341929),(25,16980385975),(26,40546241087151246336802813209815195689),(27,1613965),(28,436882153163644981),(29,9003056068993060470933),(30,118205620953141),(32,123709420413014),(34,4764893191),(35,62128916914217),(36,633901773822875880022364315768),(37,414374050362892308),(38,37783101291020471148855340),(39,100063678734377),(40,792725353370058887),(41,77380587593326032903913525),(43,633899657944207428516792492182),(44,309501634506904309066553769988),(45,309521885379608566890307633196),(46,8560081975006121230376),(47,4612077863484497764393),(48,655365),(50,1026920774222913577),(51,414375701173764116),(52,72845824349043035328356488),(54,8389255176),(55,309518863507853457226652549166),(60,968374537145278503),(62,38385961605599149009761833803297505424),(63,12483674284),(64,9798992004),(65,75325540171817),(67,1819484489450373164),(71,4612190477667256688695),(72,137451504132148),(73,215423027224516386889220145170),(74,1015895),(77,1008861848311398453),(78,797224555286503559),(79,1157546059909636229),(80,5132058769976014962597928430387253),(81,136905304703063),(82,3557105696),(84,4612118413475410706494),(85,19042611039491840274481158),(86,12819202207),(87,9076829475107804356625),(88,68176163889199),(91,117654522871849),(92,9076843046387410673871),(93,309521886191364397971055935508),(94,56631627276341),(96,1548462),(98,8187994189),(99,609138438938087785239549386760),(101,391851654649405462),(102,9445872480909291298868),(104,9076770979989695553619),(105,999896434726805646),(106,1139543211977056444),(107,1085489567866544278),(108,1080932636555649065),(109,1139543211975827509),(111,118208171499572),(115,1153060609002799263),(119,136343133265961),(120,10000425012),(121,10000310324),(122,12483698833),(125,3763572688033050697768),(127,2072663),(129,991319),(130,47832447131655),(132,117572611024802784404086788),(133,14631419981),(134,136354542354552),(135,29140413915141),(138,77380587633869974691758132),(139,139104328851662),(141,30225174866423560580292629),(143,626471413061293559543624073380),(149,138000320208948),(151,55530639360008),(155,68727664648261),(156,140754468896987),(157,2068949397241713069117247093522436),(158,67073900716079),(159,68726389661775),(160,562979093499682824),(161,9335151512112766689333),(162,2515271349058969466318715629912068),(163,16174760113),(164,8523395679932774531204),(165,53327656263688),(167,8191178623127905362070),(169,1153060608197533870),(170,68726389776437),(171,6912614447),(172,68726792429621),(173,77380587606836832323993745),(174,62129319837743),(175,139100771573812),(176,8523395679932774604932),(178,8117504228575602114696),(180,8389353532),(183,8389271629),(184,224853684822022),(185,68727060865116),(186,6308716599),(187,1153024870512451743),(188,1139543212245614780),(189,797224555286503566),(190,463924093772029974),(196,120957890150545),(197,55531914207237),(198,8523395679382683246727),(199,626471412470813042770552037470),(200,139104396026033),(201,10773348923201055662084),(202,8389255209),(203,1139543209628106938),(204,3394552224422044278804),(205,77380144830941367941718175),(206,9445836480151899570335),(207,125905692565556),(208,604187283169898012255703834676),(209,125905155432500),(210,30831334917225750680895508),(211,1026915284114505769),(214,56628003282952),(218,2287671014957313785863),(219,56628540227631),(220,2039848),(221,13355491336),(223,8892375604548253098024),(224,4612194986214417711148),(225,67102393526066485975351416),(226,56628070391815),(227,8389255236),(228,3689763188792139022376),(229,53882311630898),(230,819750800901324841),(231,140750240481454),(232,131948911968296),(233,136351656091689),(234,123151745204264),(235,123709689569425),(236,626470204172367430312216748177),(237,161085299392611),(238,77380550627780293662736508),(241,274745968568901640),(242,69521425950588290358042665),(244,6510190633),(245,8486502191233452204073),(246,6912925751),(250,1117024664621449257),(253,1819522973162725429),(255,76473450434699700372955295),(257,138546787041320),(259,67077122302031),(260,8855504629448483774586),(261,9150684064770681020433),(274,118781573913544846685339688),(275,3726485526409218695188),(276,3557064723),(278,2287643987311497232388),(281,9298167940975401861268),(282,139103322161238),(283,4612194986215491715130),(284,117659958976566),(285,3763586181239612440580),(291,1548340),(295,558506831027486764),(296,7933032301282249064593),(298,125905154768936),(299,69521425955105634350522518),(307,62128715857967),(311,68726255534125),(312,609134203786536530595302154257),(313,68723436593172),(314,16913186940),(318,1135039055009685597),(321,1135033556780458077),(323,16174686248),(324,4169401042261498044456),(332,405371799984447506),(333,9002857882567748657204),(334,12550823988),(335,12013690932),(337,7382474811),(338,1004420928095117408),(339,1026920777846800437),(341,33854018585813373099032620),(346,558513431587323951),(347,11074183220),(348,9002857882567748780084),(357,562979093499682836),(358,9003074085041039228981),(359,68727060938860),(362,16711606324),(363,1499176),(365,972895730904850567),(366,136353804320784),(367,37782732347149391365619756),(368,1153060609002889445),(371,563017030543646797),(372,6510272565),(373,990895282786033716),(375,3557105686),(376,441397847553171506),(378,30240126795781),(380,3579073718801571946502),(383,27807249404188660550762502),(390,1098981124422664244),(391,9076883578784056729640),(392,139100906020916),(393,1013431426019287174),(394,1548343),(395,1080994216388567092),(397,139104395952301),(401,16980090932),(408,1153060609606910004),(409,1085494519158644788),(413,32989308706842),(416,68726725271643),(417,508963389117792276),(418,132506789388328),(419,23112671044177686799003744285725877468707998015529),(421,1139543212379906269),(424,62127776178221),(427,126458937704550),(430,55528894136325),(433,1031444175261311109),(447,9076838540037728886919),(449,30225359338372845508296710),(450,4575053769298483200020),(452,68727060684848),(462,128108608659496),(463,224306412503116),(466,132506789404712),(467,50582769532934),(468,529876120210626744045498187796),(469,1117024664621465641),(470,33851952311759398404145168),(471,1787959292192882708),(473,123159664599136),(476,309515234996215998633901981700),(481,224306882388046),(483,9335137992517187502288),(485,37782990552020230328475692),(488,3556950021),(490,37936372719621),(491,37782326302582796237979652),(492,9003042556540749848667),(494,9003002003254322176052),(495,5030646720748756990374269919838340),(496,8855283916782322106420),(499,74355653066140205464231953),(500,74357940935341591244529716),(501,74357793383853116788908049),(502,7584014415),(503,9335083922380335226932),(508,110016861775403971802210345),(509,68727664771117),(510,17531453733450004541014020),(512,1080995314021015697),(517,1139543212245155892),(519,436900846203306001),(525,6174761028),(527,74357129229057803783757959),(542,30239321391111),(569,123616834506198031880609837),(577,3691151367),(586,1035947775090065607),(594,463926290647719977),(595,67077793251375),(597,4612194957624430886918),(599,508963385963290661),(602,990895281846394932),(618,1085494519158989007),(620,309521885637935053062493675574),(644,14362280022),(656,222108194734179),(661,563017031214538760),(677,16980549684),(684,30240126844950),(688,6778658893),(690,16443547700),(695,139104999972916),(697,9150593988936689303702),(708,4575224926977527496780),(709,30829748429675369062522886),(731,8449626711987856973876),(736,3579096234049386242052),(747,136347495350324),(757,56628540252201),(763,1126023616599310495),(769,8389435483),(770,604171564735598771315673407509),(774,138555176222816),(785,558498034934464556),(801,68725651234869),(803,1153060609606819892),(805,140754468692020),(813,2751725588),(834,33853944789827131569438764),(837,15905824860),(843,122105677245192745599516722),(863,56628540153892),(865,218254266122244),(867,213858904293420),(869,222652312633348),(870,224851335888900),(871,8523368657784919023751),(873,1139547059999326328),(874,3763527634444456624148),(875,3186967),(876,3252503),(877,3173083187703512612868),(878,30240126828564),(887,3318049),(888,3350817),(890,3219749),(891,3252517),(893,3350821),(897,255033179546553311831286497284),(901,217707194990636),(902,216060075294796),(903,222105241501740),(904,224854020571180),(907,37783101178440376471994414),(919,6912958551),(920,3187015),(922,3252551),(925,222657145061452),(927,217709342736460),(928,224307217989731),(930,123151745204276),(932,76473561164703736517214302),(935,3318109),(940,3318111),(955,1499188),(958,37781957480297909935505428),(978,62125158744081),(987,8389238854),(994,9150553421901131186296),(998,68723033874452),(999,56629546967087),(1004,16980295838),(1006,18135842856281025699545094),(1011,68726724976693),(1015,77380144848943668265959486),(1017,139103255052384),(1018,125358687854692),(1019,283758665985802284),(1020,4612109388681822191660),(1021,67627347927078),(1030,8707894651364148551732),(1034,131951395651636),(1037,32989040254996),(1038,218256749289476),(1039,4132530091355816509444),(1041,596759038729724023150615117876),(1045,558479892791279660),(1060,6375989316),(1065,1116994974048518160),(1071,8389378110),(1072,6308945942),(1073,26642366473),(1074,8389533773),(1076,74357461270451130555687062),(1077,4026982453),(1078,609131789255712046174341242912),(1081,139104865665144),(1082,67077793439806),(1083,56631426015279),(1084,1026943866785669161),(1088,68727060865077),(1089,1134986279256858657),(1093,3542202753600629358668),(1094,6778748964),(1096,8389509214),(1099,8389509182),(1104,3320765255823988736044),(1109,62129319952446),(1112,2039860),(1114,6510305342),(1115,6308741171),(1120,999917327058460826),(1121,8389492796),(1126,216057591799814),(1127,68725986926624),(1128,139102919516319),(1131,32989040255012),(1132,1476550664),(1133,6778749010),(1134,3691249671),(1138,34088551882790),(1140,59380406648900),(1143,8389492828),(1144,62128917299292),(1145,6644334612),(1151,68727060865084),(1153,62128917282848),(1155,62128917102600),(1156,62128917102633),(1157,5369282601),(1159,9076798001593164652694),(1165,1026920776773058580),(1170,218256615055366),(1171,140750106255527),(1175,4698177577),(1177,53329065590801),(1182,125356539945014),(1186,12818792558),(1188,3691421732),(1190,131956026753228),(1195,67076719501344),(1196,3557179428),(1202,2751643668),(1204,131956496638158),(1211,125358687567913),(1215,2751725590),(1216,13503566162689428013134),(1228,563017031214342189),(1234,3221561382),(1237,7583875089),(1238,67077793439838),(1242,47831507435527),(1243,4538331439929351585868),(1246,4095641104608263618604),(1256,309519165370229344977742381060),(1257,9076870067985173766183),(1260,62126970707985),(1261,8389361724),(1262,1842190504343969824),(1264,9076843046387410583663),(1267,68727060881502),(1271,68726725288027),(1273,8892371100950437871782),(1274,9076784491345179041942),(1278,508966138433806377),(1279,16980385901),(1283,71939277558301698171330705),(1284,12027736550504988786756),(1288,138553766936645),(1293,1130530513351917630),(1296,373841655125557252),(1297,62128917086216),(1304,508963389520142377),(1305,279253416822448149),(1311,508967237811183693),(1312,1130522268155822230),(1313,274751466596843564),(1317,6510305312),(1320,6510313551),(1323,30239321489415),(1325,563003834994483255),(1326,9482765964655509372982),(1327,8191322747111201710215),(1328,67076719501374),(1330,1153054008510218385),(1331,3221561380),(1337,9150589481488032718968),(1338,807167736395659412763515887655),(1339,8187682863),(1340,4161200147),(1343,3691388975),(1344,17531453724441157293981700),(1346,6778650665),(1349,2617507847),(1353,3320765255821505380356),(1356,68725785722932),(1357,7248584796),(1358,6308732987),(1361,6778749019),(1365,4132331908230449299472),(1366,6376087620),(1367,53331481591816),(1371,56631425687559),(1374,9445872508951535780027),(1375,222657614962764),(1376,8389435469),(1377,2751725573),(1381,217709812637772),(1385,1080987069898653895),(1387,6510329873),(1388,70126220933327874010955926),(1389,1135007168165814326),(1392,986391683158671500),(1397,990904630581035153),(1403,53331616104480),(1405,68726255534157),(1409,255033179546539802133392408580),(1413,6778748933),(1419,62128917299232),(1421,122602056810576),(1432,37480832969667857997201445),(1438,6376087572),(1441,62127776325680),(1449,76473782561666368001384636),(1457,74357461301979076927676551),(1464,68727060881470),(1471,5369266217),(1472,1013431976446238865),(1474,29140346839060),(1479,76171403532808471092543643),(1481,62129789599789),(1490,3320765255824324354092),(1502,6510272567),(1504,53329065574417),(1507,1135032458744864809),(1512,88255274414892394825711620),(1519,414374051772399622),(1521,217711691669582),(1522,1139536064882180192),(1527,16980517069),(1531,62128917176382),(1534,454892702778163205),(1540,6912925715),(1543,33539064520742),(1547,405366852517552160),(1548,123315045791168742289932332),(1549,68727664689229),(1551,131951059804241),(1552,56630687752233),(1554,3542036096222341898256),(1557,1153054010859307213),(1558,283753167957860360),(1561,307043285955912527111399260236),(1563,999917878961578119),(1567,4027015221),(1579,495452587550883862),(1583,67077793480783),(1584,74357830281905344559308966),(1587,4990047236500343860770863308939272),(1588,405366852047486982),(1590,47832917008437),(1593,8389255239),(1598,37783101318059662709833774),(1601,68725987008574),(1605,9076870068535266394247),(1609,51681207705638),(1612,62129319977008),(1615,68727664902221),(1618,9298194909237321531433),(1619,9445588746429071245332),(1621,463901001410486280),(1622,30240126869509),(1631,563000535184474158),(1632,120958896783493),(1637,8389492827),(1640,255033179546553315131432206357),(1641,139104396026076),(1642,123314603001751481291939888),(1643,8389091381),(1644,27447975968),(1645,37480722248671019093499948),(1646,4575224925327723184148),(1649,495452588557656105),(1651,9003096605238333579460),(1653,15089684372816524361732),(1655,9445849990953130721400),(1656,13429734148748914294845),(1659,8388993063),(1662,1135026966690889852),(1665,6107619350),(1681,51132794249236),(1683,1103486374928408735),(1685,105007051874342),(1688,27447697414),(1692,67077793103919),(1699,508962287793840164),(1702,405366852517273606),(1717,6912925718),(1718,4612104896077579534380),(1721,33853944789819433645621292),(1723,62128917282833),(1733,1153060607929073872),(1737,62129789829217),(1738,558479892791279653),(1744,846767449990922373),(1750,47832447131668),(1761,508967235126427693),(1772,8301967182756440096913),(1773,62127776047141),(1776,30240126918697),(1777,1139543212379906212),(1784,999903583431549070),(1787,508963389050380329),(1788,508963386433019926),(1789,1153024866888040497),(1792,9003056068993060839629),(1794,56630687858729),(1795,27179261958),(1796,508966138433347621),(1798,62129319977047),(1803,139104396026081),(1807,37782363349210924985761796),(1813,5503090693),(1814,999917878962077875),(1825,139102583701558),(1832,1085491220154376400),(1837,60480052191239),(1838,6174449683),(1842,8855365009064680710278),(1843,283760315320401964),(1844,68723168157741),(1846,68727664812092),(1850,7382458423),(1852,6778429481),(1856,8486511133005321789481),(1864,1112515566226948150),(1866,3542202751401069215764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695513 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b2a021c0770295 0x3652039c81d155e 0xa2407689590752 0x7b44358023105a) (w 0x326004828f036e 0x38c581821b1c11 0xa3c46b82af004e 0xa3c0db8384825b)) (q (w 0xd0a0a5c5c51cea 0x52c4f382cf0cfa 0x6dc2e28e75025a 0x6dc3858925051e) (w 0x171473a8e5b051e 0x6f610a8dc28297 0x6dc73a812d0296 0xa3c06488390b8a))) (q (q (w 0x1140834017802e 0x218c26d8123072a 0x10741578293116e 0x9ac66a40c98db2) (w 0x218c5578a2302d6 0x2fdc39d80c901c6 0x1b1c3fb8713116a 0x326385870f0e22)) (q (w 0x322096c0ff0405 0x137434f41e7987e 0x28fc1cf41ed8b96 0xab401386cd0706) (w 0x336a013c2af01c6 0x9c0358a230a5a 0x137430a8665055a 0x99c2538d9309ae)))) (q (q (q (w 0x79e20e81e70b9a 0x2401182d71009 0x18544cc81ef825a 0x10740f38ddb055a) (w 0x1c40158a2283cf 0x1ac02283948057 0x320c02d8a08808b 0xb43fb8735116a)) (q (w 0x172c0f786650606 0x10740f383510b9a 0x225c25387f6805b 0xefc504405b8cca) (w 0x1c8c26e8abf0e62 0x20ac18482670e3a 0x16c20e8351025a 0xd440168d930546))) (q (q (w 0x5c0e8841d03ce 0xdcc0358394805b 0x81c26b802680b7 0x3243368291135a) (w 0x16c2e28b9302ba 0x1344154027883a 0x5745c980270546 0xb40e8841d0b8a)) (q (w 0x5c0ea4027802e 0x1cc58b4017804e 0x5a013c07b12fe 0x15ca016c009009e) (w 0xf4004404d8226 0x60427d862280b7 0xa4c1148e5d055e 0xbbc03080450db6))))) (q (q (q (q (w 0x11c20e80ff01da 0x9d2039c0a50576 0xb400b807300b6 0x22016c01701b2) (w 0x16c416404f809e 0xb406c885901fe 0x102474a402d802e 0xda4497890b06aa)) (q (w 0x3fc32b84d3009a 0xd2039c0090fe6 0x117c20285b30962 0xd8c21f890b001e) (w 0x52423f836906f6 0x19142918657009a 0x48c07b865113ea 0x252201ac00900f6))) (q (q (w 0xa3c656886b0212 0xd1c26782a4809b 0x1b9c0268807006a 0xbbc07b87a902da) (w 0x195c246887901da 0x1fcc32883eb0f1e 0x20f40528839106a 0xd601680170012)) (q (w 0x764039831d0e91 0x3b422f84b10f52 0x2bc3c7848d01a2 0x39e432a88330c8a) (w 0xd42f585c5100e 0x5c32b883d0fe6 0xd6004802d1072 0x1ce004865701dd)))) (q (q (q (w 0x32612f8c2d1a71 0x266407682731849 0x34603d86650192 0x1cc403865304e2) (w 0x2441c8835014a 0x1ea40f283b280e7 0x279c403832709a6 0x1cc2a285eb16e2)) (q (w 0x5c0168839006a 0x13c420f40178012 0xc08383d0805b 0xd63288e908007) (w 0x3b411d81a510d5 0x2e400740218042 0x148c1ce80a11c02 0x27fc15340738c8a))) (q (q (w 0x13a46c540b98066 0xb3405085b3001e 0x1914291839d00e6 0x1ac4019880b0172) (w 0x5c0108203006a 0x1ce11a88308043 0x74a010c0170042 0x2400b86570066)) (q (w 0x1b9c0b640a18042 0x136076865b009a 0x75c0e7809f02c9 0x4d413f808b0102) (w 0x25c4b4814f0262 0x37640b181670132 0x13ac0268813066a 0x13dc17780f70f6a)))))) (q (q (q (q (q (w 0x20c432883eb0f36 0x2400b8021109e 0x12ac09d40218142 0x266446e82f5027a) (w 0xc1409d404d8cca 0x1872050c81b0906 0x8a4222819303b6 0x1ac03886db0526)) (q (w 0x3b44408121024e 0x8402686651332 0x31cc6b683d6809b 0x26ac03084a7008a) (w 0x9cc33289990842 0x3a54448404581da 0x89453b85cd0712 0x2204022816d0dd2))) (q (q (w 0x19944cc80ed10ca 0x8400b84f7009a 0x1c613983fc809b 0xb1402c81af0155) (w 0x1c407181190ab2 0x34202cc28f021e 0x5c27b8045808a 0x860268021014a)) (q (w 0x22aa022c0450149 0xad42048415136e 0xaca026c15d0162 0x1a82055cb85095e) (w 0xabc30a82910fee 0x1342e2814b049e 0x2aa026c0ed09ee 0x171402681bd01da)))) (q (q (q (w 0x1f3a026c021002e 0x52c3fb815d0716 0x26645b88273024e 0x64a055c0ed0cca) (w 0x1b9c37a86d70006 0xdcc0b682b10dd2 0x21dc3e784210c32 0x2dc40a587f702ba)) (q (w 0xb3c2c886651332 0x3b413980ab0b8a 0x8400b84f7009a 0xc022804c8007) (w 0x8e2001c01709ee 0x40c001402185ae 0x40c00440038012 0x6c019880e808b))) (q (q (w 0xc00b8859009b 0x4c40c680808157 0x18741938163087e 0x2ff43a088e501ee) (w 0x162c275801d07a2 0x4f43d8813b0e22 0x9cc425828f0906 0x3b40e88e690cca)) (q (w 0x2ae00180170156 0x225a02ccde100b1 0x2c63fb885f0556 0x1f40f0863b00f1) (w 0x8c419a879704ba 0x25a404f808080f3 0x376404b83490186 0x30413f808b03ae))))) (q (q (q (q (w 0x2c4118814f00f2 0x23040b381350262 0x216442584eb066a 0x1643d8880f009a) (w 0x196c165812301ee 0x13442c807b04e6 0xc00b80ab01da 0x5b420b839080f3)) (q (w 0x1dbc1fc407d826e 0x41402f81710c86 0x114416405f9b5a 0x306203cc00300f2) (w 0xe4c1cb836d02de 0x1dc038802917fa 0x1c441d786ef02da 0xa3c0db870b0e1e))) (q (q (w 0x21643e6827309ee 0x3b40e88071809a 0x27e03c8003002e 0x26f445087cf112d) (w 0x4fc39787b70f9a 0x5a055c27306de 0x7aa05cc003009a 0x1c440787b109d6)) (q (w 0x2ac41640718a8a 0x2e4076885900e2 0x5c0018079013e 0x105400f875c8007) (w 0x2124556888b09c6 0x20f46f18832802f 0x49c0a2816b17fa 0x120c40d828f00ee)))) (q (q (q (w 0x20a200fc6dd02fe 0x1c600488350046 0x243c780230f19 0x20c46f1882680ef) (w 0x1e60048023034a 0x2b404d84b10635 0x1abc6f18a651066 0xc03c883d0f52)) (q (w 0x1dc18080ed00e2 0x21ac4a4801f02fe 0x7e001807101da 0x1de40380231009) (w 0x20c200fc009003e 0x36c42740798036 0x2b6403181ba8137 0x3dc0d4884700ba))) (q (q (w 0x2b416288e5037e 0xc040bf8349064e 0x1ed4435894909d6 0xa3c35c828701b6) (w 0x23440ff405d874a 0x1e402e809a80c7 0x246a02ec01f0006 0x3b402984b10696)) (q (w 0x174409880b14ba 0xc2f1801f09ee 0x19140a1401f85ae 0x7e04a801e80bb) (w 0x20d203cc05b1051 0x27ca03cc07906ae 0x77c49781a906d2 0x378c673817f06a6))))))) (q (q (q (q (q (q (w 0x26e03d86450b4e 0xc04d805b10f1 0x25da04fc079003e 0x7c001809f00ba) (w 0xcc032405d80f2 0x174039809b01b6 0x17600f800300f2 0x174418805b1079)) (q (w 0x1ed419a805680b7 0x1c17780f70d72 0x13c32885230ad2 0x16c5e380031062) (w 0x1e00f805d109e 0x1a00fc3d1103d 0x135c1e54007812a 0x233c4ab89810baa))) (q (q (w 0x23341d740578cca 0x15c46e87710ee6 0x15e332813d1cd2 0x252425d848305fd) (w 0x28202dce6901da 0x349c166405d86ba 0xa94187807f0b52 0x58429181bf064e)) (q (w 0x162c00e883311ca 0x9cc24180a100ba 0x194424680ed062a 0x4f402d88250f52) (w 0x2433286571cd2 0xc0038071074a 0x16e16b800900ee 0x1ec0a0805900ad)))) (q (q (q (w 0x15c01e880480af 0x16c00380030bc6 0x164052403d8012 0x1ec0a0803d100e) (w 0x78201ec05b000e 0x15e3328a7719ee 0x15c0a08cd70161 0xaec02bc5e300f6)) (q (w 0x16c01e8003000e 0xd242c58d2a807b 0x3b418a82730906 0x4f473486b9050e) (w 0xc003803d0cca 0x20240ac82a680b3 0x73c06080ad037e 0xe942f180b10462))) (q (q (w 0xa1c35c87a31016 0x3b413987cd0006 0xb5c01e8059000e 0xa027c04f007b) (w 0xaec01e800700ae 0x1ac03e403d809e 0x24c2708ba50dde 0x7c0fd86cb1516)) (q (w 0x3a40718d030ab2 0x39a40808c6d027a 0x199407d801f8daa 0x13c1748806809f) (w 0xf400380030bc6 0x178c332801e809f 0xc027823909ee 0xf42328009000e))))) (q (q (q (q (w 0x17c02b401f85ae 0xf4003801f0bc6 0x8c00440078006 0x294410881c8803f) (w 0xd2425880ad017a 0x1abc18e828701ce 0x1c001801f1062 0xc9c0768198803f)) (q (w 0x3c1a484b107b6 0x23445f7831d01ce 0x20f441286af050e 0x1ea200fc003003e) (w 0x2400f87a70046 0x240118020803f 0x2600f81d5003e 0xc041a2819b0691))) (q (q (w 0x1ed405e886b108e 0xa1c35c854501b6 0xcc2668052803f 0x7c10180030d72) (w 0x2600480070006 0x334200fc3030071 0x112c16f4021851e 0xee428f8afb0c3a)) (q (w 0x199401083d10e06 0x8e14781b71cd2 0x104c27f8d7311dd 0x4740148bfd072e) (w 0x841d78023103a 0x39a414781b70e16 0x151c0e5401f803e 0x35cc1a088ef1122)))) (q (q (q (w 0xe5c1b684170e76 0x5b40148bfd0726 0x1bbc1d7881d023a 0x9cc387870b0046) (w 0x86734828f036e 0x2ea00fc01f01da 0xc2f181550976 0x1c3e68665040e)) (q (w 0x7c0ea80ed0012 0xc00480070bc6 0xf0424e80a8803f 0x190c194833b02ea) (w 0x38c58183030fce 0x6dc734802101d2 0x8627b85e3051e 0x163c3f7842d0029))) (q (q (w 0x173c271848f0682 0x1c3c44b885f0eb2 0x5627b86650fee 0xc9c43b8619194d) (w 0x1ae400a85d1112e 0x8414387cd04e6 0x1c001801f01da 0x20aa004c0450012)) (q (w 0xacc1488157170a 0x560c3810f14ce 0x93c415854705e1 0x8a406782af0302) (w 0x48c00a86db0526 0xdcc03d81ad0bd6 0x7842a68896802b 0x9cc1658aab0fee)))))) (q (q (q (q (q (w 0x1ec0d685eb002a 0x2a74157401f8086 0x71455b8aab0c32 0x8431187dc8043) (w 0x6045c28a668043 0x8413987f88047 0x10c00f890b09fa 0x17ac01181230cb6)) (q (w 0x2ada00fc07b035a 0x863ee82af0c32 0x20ac2e78e951539 0x6b4010801f049e) (w 0xedc03d81230046 0x5600a892f1216 0x138c1cd8d730681 0x1a8c35087590b9e))) (q (q (w 0xc0c332870f0fee 0x89c00f8021002a 0x1ec09185eb035a 0x1c00185e30046) (w 0xe02280ed0012 0x1e4198033108d 0x5ac13484230165 0xc1f4400980ea)) (q (w 0x7e0018024802b 0x866fc85c11bed 0x21a2011c0030eed 0xc45840258ca2) (w 0xc1888abc8053 0x32c4e982c88067 0xb140d580868073 0x5f4047403d8592)))) (q (q (q (w 0xeec34240438202 0x6b410983ac808b 0x1ec0d886bf1956 0x1afc0158020809f) (w 0xeec09b8b7e8043 0x199447783fb0d0a 0x171435d8dfa8057 0x91c33b86651932)) (q (w 0x135c01540538006 0xc03d806d1532 0x1fec34c82c280af 0x13e461940598c2a) (w 0x16e2e28df709ba 0x140c28384d70089 0x2b2c207404592ae 0x24cc5e0881d1526))) (q (q (w 0x116c57b405d94ae 0x17e66c865b0786 0x3c141865113e9 0xbc08882db009e) (w 0x220c25a8081091a 0x91c06f805f02d6 0x178c27b82750f6a 0x334c00184bb0962)) (q (w 0x19a02fc01f0962 0x141c52b84dd05f2 0x4a032ca4b0a06 0x2b42778135002a) (w 0x194426a8333001e 0xbc027884f0a46 0x91c032816b1106 0x178c2b282750f6a))))) (q (q (q (q (w 0x4e001801f00be 0x306c231861b1465 0x22d45308685077e 0xfec4778e67008a) (w 0x149400986651cda 0x4e001805f0bc6 0x34c42ed810b073d 0x255c20280670c16)) (q (w 0x116525850714ae 0x134c218849508f5 0x1a8c3f787d90f02 0x5ac1a48327066e) (w 0x198c3198629063a 0xc35783310cde 0x1fc331866f008a 0xb840198331091a))) (q (q (w 0x102c0c886af033e 0x7c02f80130b4e 0x7a009c00309ee 0x14944098adb00ae) (w 0x1e8a022c0130bc6 0x67c019807f02ee 0x102c18e81910d5e 0x4e0018013008a)) (q (w 0x9445208b53001d 0x5ec1f780ad091a 0x159446881110702 0xbac25a8081012e) (w 0x57a019c003063a 0x2b0c02e40458006 0x12e4259879b1106 0x1442b3405f8976)))) (q (q (q (w 0xd2405684010116 0x25c088838102f6 0x194402f84b50102 0x37c02d82830a46) (w 0x12e413e82750f6a 0x149425884bb0966 0x2f7a028c003048e 0x6d436185e707aa)) (q (w 0x399c5658a79112e 0x7b41fd85971532 0x1ec433289db11de 0x12a02dc0030f6a) (w 0xc9c056819f0c0a 0x240c12385650692 0x12e001805110b2 0x4cc04b80b507c1))) (q (q (w 0x134c02580f501a6 0x91c1cc84190a02 0x14442c8d770f36 0xc9c5fb405f8006) (w 0x216412383490096 0x376c450404b8006 0x23c40238a6709ae 0x24433181ed083a)) (q (w 0x12c12d80f505c6 0x21646bb879b00be 0x13dc35d805100b6 0x11e0018013003e) (w 0x1cfc5ef83d50d85 0x6d402b85970bce 0x29e445a889714c2 0x276c47783fb1cce)))))))) (q (q (q (q (q (q (q (w 0x149402880470cca 0x7c00984f70d76 0x5ac02e40478006 0x12cc60f879700c2) (w 0x13c425404b8972 0x1ec402580a70066 0x13dc25880ff105a 0x63c2e58c688097)) (q (w 0x10f409184fb01f2 0x2dfc030845b004e 0x12cc258807b083a 0xc7402580030aca) (w 0x12e5258c16804f 0xdec0b08e2d0341 0x1fc08b84f106fe 0xfbc29180330ca2))) (q (q (w 0x1e5c02780f51096 0x12340f4804b02d6 0x20b43d88a51008a 0xc8c07f84f70aca) (w 0x7a400f40518006 0x1cd453a8bd080af 0x840308acb0dee 0x1074478890714a2)) (q (w 0x3fc292805700f6 0x11c00f802700a2 0x2a010c0030026 0x2e01084f70026) (w 0x12c425d817910b5 0x19fc67886828027 0x2944467804a8043 0x11e3b68020804f)))) (q (q (q (w 0x20a025c6650e76 0x1a42688c37096a 0x1014209804b091e 0x294427b85250a02) (w 0x34c41d3404b8006 0x7a455f804680a3 0xa2c0178a730096 0x1234013816b0f32)) (q (w 0x19943d98bbd105e 0x4c00f84f70a4a 0xc42d8857048e 0x122009c00b1022) (w 0x4c43986af091a 0x4e005885709ee 0x18e431b829b07bd 0xc06f85650c56))) (q (q (w 0x5440428008804f 0x2741a440098962 0x68c05680810f8a 0xc06f8247033e) (w 0x9941b68ba4805f 0x213464c89091156 0x5ac27d87990066 0x12c425984b9024e)) (q (w 0x11e27b87b300f6 0x1f142a086890969 0xc2b28167004e 0x16cc267811e804f) (w 0xc2b2802714e6 0x1b4c575800e804f 0x68c15b808105b6 0x1fc0668099004e))))) (q (q (q (q (w 0x214c1a983ef015a 0x11c5e084630f32 0x1ecc46880df008a 0xc2f184f7063a) (w 0x2b45398256808f 0x22c04680330f8a 0x240a887990112 0x38418e87b30962)) (q (w 0x216c04a882f008e 0x38b2004c4f7091a 0x2fc26984cf15a6 0x9c01b850102a2) (w 0x2b403f80cd0132 0x5ac3cc885307de 0xae4317863b10da 0xc7427b848d0aca))) (q (q (w 0x70a013c003008a 0x68c05687c51636 0x3840048027033e 0x216c3d9848d008e) (w 0x178c04a882f09ee 0x204400f8003083a 0x1502004c00b0026 0x213401785230d16)) (q (w 0x13dc2b280530d76 0x1e643d986770bc6 0x12ec23183531782 0x2b2013c01f0006) (w 0x2b8426882330b6e 0x214c04484b50692 0x1b3c0b580810f32 0xc3415c863b10da)))) (q (q (q (w 0x91c27b848d0aca 0xc328852301be 0x1e642698ad6806f 0xdc0d1802f02c2) (w 0x178c02986bb109a 0x19dc20e84f7091a 0x9c07080030f66 0x2ef44174027803e)) (q (w 0x20440098009004e 0x2600188b10016 0xae2005c003048d 0xc14f40138006) (w 0xbe0018306804f 0x152a01bc0030615 0xc2b240478006 0x12e001829c8093))) (q (q (w 0x67a029c0030621 0xc0d140578006 0x17600182d480b7 0x175a02fc0030add) (w 0xc06f40618006 0x19e00180cc80cb 0x12034c0030229 0xc32340058006)) (q (w 0x1c6001864a80d7 0x1d1203bc00317a1 0xc52140798006 0x20e0018e6680fb) (w 0x2032042c003062d 0xc41140878006 0x22e0018cbe8113 0x3c2046c0030665)))))) (q (q (q (q (q (w 0xc40a408f8006 0x24e00180f28123 0x12d204bc0030815 0xc12a40998006) (w 0x276001812a8137 0x46a04fc00307b9 0x96c0f040038006 0x1ae4005834900f6)) (q (w 0x2242ec807e8143 0x3745c740a5811a 0x12c04f814d0102 0x31841c0807f0182) (w 0x234291804913e6 0x732053c6510ad2 0x2ae2af8c8b124e 0x26a058cd2308bd))) (q (q (w 0x25e04b817f0d7e 0x186c14a80030ef9 0x22a04dc2c30592 0x98c04d83291ada) (w 0x1b40278cab035a 0x7c027c1b100f6 0x149404b883d0167 0x3a04bc0091072)) (q (w 0x19c400a8693079a 0x194467380a500a6 0x20f441285a709aa 0x148c0048049012a) (w 0x303c10c807c802b 0x73446181df0462 0x322c2af858f0352 0x19442b485230112)))) (q (q (q (w 0x12c404f816080a7 0x22c26987a90096 0x225c448807f0656 0x2c02985c30bb2) (w 0x195c246808d0092 0x2400a801f00f6 0x2441c8097106a 0x20ea00ac0090766)) (q (w 0x2400a80538052 0x1f60498080802b 0x1fe0368d4d0245 0x3372044c01b0f69) (w 0x173c001861b167a 0x1a841648c930586 0x96c0058349064e 0x6c402c801b194a))) (q (q (w 0x5435c85250a8a 0x17ec72840598012 0x30ac1a480ab19fa 0x135432880ad0016) (w 0x213c291808d0ad2 0x16404484eb0036 0x16600f80150d72 0x16400f8525009d)) (q (w 0x34c425f8e94811b 0x6ac2ea877900a2 0x84c04d4051835e 0x1440f081df14fe) (w 0x1ec036889710be 0x6bc160807e80a3 0x22c05084bf096e 0x144195832700f6))))) (q (q (q (q (w 0x119400f8059011a 0x1662928009002a 0x10203fc05b0025 0x122c677408d8206) (w 0x16404680290d72 0xec0094059802a 0x236024862b0c5e 0x12fc25b888b00dd)) (q (w 0xcac049c08b00df 0x1ec027806d00a2 0x149400d8859003e 0x119402c80150012) (w 0x13e0148856802b 0x16400a882d0206 0xe6c25f802a802b 0x203c70b88128057))) (q (q (w 0x1660048015100e 0x1bec36681b300ed 0xe7c25b8020812f 0x39404b40218ede) (w 0x35c1a4409781d6 0x1e8c42f84eb064e 0x11940918e9501ee 0x26e403800b0d72)) (q (w 0x13544f98313014d 0x1dc01f880b0352 0x3840758d31012e 0x8437d86770136) (w 0x199403d806d0056 0x201c407801f00b2 0x16629280150012 0xd540108c090d99)))) (q (q (q (w 0x644da8e0506b6 0x8203bc4410cca 0x1ec03b8097018a 0x202c33284410032) (w 0x204c40881b90022 0x16472188050472 0x222a00ac0150a4a 0x2cf41f186170162)) (q (w 0x17146fb8ce30aa2 0x660d88df90006 0x584716809100fd 0x45c1bd84f105b6) (w 0x1ea418e80490066 0x82c3c78019106a 0x1242928657091a 0x7c00a84650bc6))) (q (q (w 0x240298009107a 0x1660dc883a8067 0x134c1ec805b02c1 0x119402486a30152) (w 0x243d485230cca 0x35b412d81e280ef 0xc9c005808b0692 0x1b403b83290e2e)) (q (w 0x123403d88650192 0x195c35d8019106a 0x19dc23285e30a4a 0x5401986650012) (w 0x240294033803e 0x241d980338066 0x3a02029c00900b2 0x14c081883b0022))))))) (q (q (q (q (q (q (w 0xce0048033104a 0x2e941cf84730e2d 0xcac19485cb046e 0x6400d884e80a7) (w 0x119400a80090a4a 0x216a02cc033003e 0x2d0a03bc01b0c1a 0x2374703407f8812)) (q (w 0x25e377816d0cb6 0x26e132825f0e1d 0x5b430e82bf0249 0x288439f86eb0cd6) (w 0x376c0c184150d86 0x26940d781ab0e1e 0x1ec04d807f14ce 0x624006407f812e))) (q (q (w 0x4a45b180250626 0xcec0d4843f0ace 0xb0c30e85c301ee 0x19b473a803d006e) (w 0x29e403f81f9052a 0x1c8c04484eb0ca2 0x2362006c79b012e 0x6c006402581f2)) (q (w 0x25c290807f0652 0x2bc29185450a4a 0x16403d80250ca2 0xcc00f8009002a) (w 0x36019800900ee 0x225c42f85cb1d29 0x1a5c15f8002806f 0x12dc24c809713a2)))) (q (q (q (w 0x217c01b80a901d6 0x1fa001c865112e 0xc19480970a42 0x64001c07b004a) (w 0x2402485250416 0x3400a865708ca 0x21c7324037803e 0x2440408cc10412)) (q (w 0x148c1c0837b0626 0x31a01ec00b00ca 0x170c1a085e50bce 0x14ac44b885f0152) (w 0x26404040598cca 0x22c00580650962 0xa4426408794be 0x15c02d81c28113))) (q (q (w 0x4c046890e80af 0x14ec01d83cf010a 0x14741b480570a7e 0x315c2a8855501ee) (w 0x6c400a85e30092 0x178c3d983ab09d6 0x22443a83270b8a 0xcc0068665006e)) (q (w 0xee0148015003e 0x159c00a85e30079 0x194429181a90b86 0x340198665112e) (w 0xdc01d80110f66 0x187422b867e807b 0x381c54085210b32 0x6bc4b280eb01ca))))) (q (q (q (q (w 0xf419482c1057a 0x5400686650a4a 0xf600f803b0a8a 0x1c3c5f185990cfd) (w 0x38aa02bc6cb0d86 0xa5402b808581d6 0xb0c2e580fd0c36 0x29e444b8d390592)) (q (w 0xf400680150cca 0x2e3c01380808113 0x1f1421f816316c6 0x4400ec01d010a) (w 0x3f402b40278ca2 0x16c040408581f2 0x38400580650026 0xa5c02b803f12ca))) (q (q (w 0x12404282c7051a 0x172c013803f802a 0x3433286770092 0x13ac00f8523002a) (w 0xdc01d80110f66 0xca4193803d0066 0x72013c0890656 0x194429186770092)) (q (w 0xec00887b309d6 0x2241938033006e 0xf8c1ca401d801a 0x1ec00e803f0812) (w 0xec00887b3003e 0xcac194803d006e 0x1994013869f0112 0x20ba006c015001a)))) (q (q (q (w 0x7600680330082 0x17dc4a681d7140d 0xe416e862d1702 0x6a42e18a1b13b2) (w 0xb2444b83690532 0x217c26984df0196 0x40424585e314f2 0x213429182750f66)) (q (w 0x7400d81031842 0x340198015003e 0xde0de8082804f 0x340c34e8c7d0d02) (w 0x1994080803108d6 0x9c194844107da 0xcc00e801b04ea 0xa400a801f001a))) (q (q (w 0x76024820a801b 0x1ac0ad86631289 0x9e358831d099a 0x2400688070092) (w 0x1fdc17281688063 0xb3c2cc806d1116 0x204c5b889e710ca 0x740d687890062)) (q (w 0x1ec00484650cae 0x542e2800d003e 0xc60148810803b 0x54a00ec00d003a) (w 0x1e243588067066e 0x542f1803507d6 0x7440580111022 0x3440387a3003e)))))) (q (q (q (q (q (w 0xc9c04340338012 0x204c33280590192 0x1e243d184eb0066 0x44291881107d6) (w 0x1ec00e880b006a 0x542f18465003e 0x26004800d100e 0x3400482390061)) (q (w 0x2b0405440098046 0x23c03e400d8c06 0xd7c2c988e8802b 0xce0048004803b) (w 0xe66b684a500dd 0x2a4194832b032a 0x20cc41e8ac1096e 0x296c017403b8012))) (q (q (w 0x2ab440e85270e3e 0x217c054822d0932 0x2c2c33f83fb0106 0xbe560866513b6) (w 0x2a42c88053059d 0x2b0401784b70076 0x240198833107a 0x2740168080805f)) (q (w 0x2b403486290c66 0x1940228197066e 0x2fbc038800f0f52 0xb618e88390d5e) (w 0x2441985611509 0x26c20885f08077 0x1bc44ee8e7502da 0x1d443a5874f0b96)))) (q (q (q (w 0x319a01ec4c10b12 0x179403f803f8a3a 0x2a141f580250bd2 0x5d434f81f500f6) (w 0xec01e866b0922 0x20d432885e30cee 0x24419802d1462 0x1e940128cea8077)) (q (w 0x1bc44ee816d00ea 0x4ba01ec39f0e7e 0x24419807b06b2 0x114551803c808b) (w 0xb401d8b0b003a 0x62a00ec0091066 0xba016c36111e6 0x1e400f8033003a))) (q (q (w 0x7a00ec01f0066 0x744128005800a 0x1441d401d8012 0x160148009003a) (w 0x1200ec0231015 0x4030402f812a 0xa4002802f0086 0xce011880e8003)) (q (w 0x211201dc0231011 0x1362021c0090fea 0x136c62f88ff13de 0x2112022c5910cca) (w 0x69a024c0090206 0x11402440539b42 0x14000802f177a 0x147068000805f))))) (q (q (q (q (w 0xbc0088bbd003a 0x40c0024001800a 0x446b58834803b 0x4080801d1076) (w 0x60008079000a 0x2427b8be500c5 0x210c41380010f56 0x1600488470012)) (q (w 0x1740dc8c211011 0x11940218011107e 0x2cc002c009000a 0x1bc1fd87108023) (w 0xac19583290042 0x7c03d806d00a2 0x199400084f70022 0xa44224005800a))) (q (q (w 0x24002803a8023 0x1600480110206 0xca45d2803907f5 0x3430181c70656) (w 0x13dc00f8ac106b2 0x2cc200ec665000a 0x12c454d888d0836 0x4bc202856103ba)) (q (w 0x6c00f807b150a 0x1400086b906b2 0x2a419482de8043 0x1994173800109ee) (w 0x71c049851f04de 0x341ac86030656 0x84002800109ee 0xf1c274800e8043)))) (q (q (q (w 0x35402384cd0272 0x10140118813063a 0x435c801f150a 0x282007c0050042) (w 0xc9c44889810a9a 0x1c343b8800d1116 0xd6430181c7125e 0x3c3328ac1003e)) (q (w 0x36002800109ee 0x34007c0410001 0x13400e88588043 0x8401980210002) (w 0x862cd8c9e803b 0x3400280b7003d 0x1400e804e800b 0x1ecc006c103000b))) (q (q (w 0x240298012803b 0x35c02a8df08027 0x4c00a886109a6 0x51c140804b0266) (w 0x2c35c819d0692 0x36b4075822c8027 0x4c19380ad0422 0x744088101003e)) (q (w 0x8c002800d0002 0x3442b40138052 0x28c002400d8026 0x351a002c00d0026) (w 0x6c404400d830a 0x2427b8847000e 0x27f44ff8812800f 0x1c002801f1462))))))))) (q (q (q (q (w 0x184415a40138002 0x1ec012807f0e1e 0x427b8005012e 0x5d400b8e94802b) (w 0x4bc0128415002a 0x1ec54283eb001a 0x6c42786511422 0x1400f80730bc6)) (q (w 0x4c00084f7000e 0x18c44f040078012 0x11c000805f004e 0xf9c497878906d2) (w 0xd440581f5127a 0x195c00980071026 0x1400f80730bc6 0x432003c0090002))) (q (q (w 0x8c00080070052 0x1427b8018800f 0xfac001400d8002 0x2024006883f0ca2) (w 0x142f1800109ee 0xe004801f000e 0x332c01e80eb0059 0x317c00084f70042)) (q (w 0x1400386650b22 0xfa006c01f0006 0x1ec542852f0bd2 0xd440581f5127a) (w 0x195c2f182cf001a 0x14003859113fa 0xe004801f0006 0x70a006c0090021)))) (q (q (q (w 0xc9c27587c50422 0x217c0ba87b30382 0x4600280011122 0x2a42e5803711fd) (w 0x12dc27b80111116 0x27643cc8099097e 0x2c0b984b106b2 0xa400680051022)) (q (w 0x1c001801f0002 0x142400780038046 0x1e08180038006 0x1c00084f700ed) (w 0xfb470f83928003 0xd6446d80eb01ca 0x21142208dad00f6 0x400f80070006))) (w 0xc40148009000a 0x23000e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h33 h36 h42 h44 h52 h53 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R u101 Z2000 101),Z2902⟩,⟨(R (R Z189 u76 76) u100 100),(R u96 Z1223 96),Z2220,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z522 12),Z1500,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3501⟩,⟨Z894,Z1811,(R Z2697 u100 100),(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),(R u36 Z2030 36),(R u121 Z2931 121)⟩,⟨Z346,(R u121 Z1274 121),(R u101 Z2304 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1544,(R (R Z2511 u33 33) u53 53),Z3602⟩,⟨Z928,(R u101 Z1889 101),(R Z2776 u53 53),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4143,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),(R u57 (R u42 Z2067 42) 57),(R u121 Z2974 121)⟩,⟨(R Z404 u80 80),Z1358,(R Z2353 u14 14),Z3319⟩,⟨(R Z670 u69 69),(R u96 (R u92 Z1639 92) 96),Z2592,Z3666⟩,⟨Z969,(R u37 Z1913 37),Z2804,Z3986⟩⟩,⟨⟨Z139,Z1192,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3099⟩,⟨Z459,(R u92 (R Z1444 u76 76) 92),(R u63 Z2399 63),Z3446⟩,⟨(R Z772 u80 80),(R u42 Z1732 42),Z2643,Z3769⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R Z2858 u127 127),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),(R u36 Z2017 36),Z2908⟩,⟨(R u78 Z284 78),Z1227,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3198⟩,⟨Z550,(R (R Z1524 u14 14) u32 32),Z2467,Z3519⟩,⟨Z898,(R u36 Z1822 36),(R u101 (R u85 Z2742 85) 101),Z3902⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4126,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),Z2046,(R u121 Z2935 121)⟩,⟨Z370,Z1293,(R u101 Z2317 101),Z3302⟩,⟨Z618,(R u63 Z1566 63),Z2548,Z3609⟩,⟨Z936,(R u101 Z1894 101),Z2791,(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4149,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1158 85),(R u57 Z2080 57),(R u121 Z2981 121)⟩,⟨(R u1 Z411 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2369,Z3324⟩,⟨(R (R u78 Z718 78) u80 80),(R u96 (R Z1656 u80 80) 96),Z2607,Z3742⟩,⟨Z981,(R u101 Z1934 101),Z2813,Z4000⟩⟩,⟨⟨(R u12 Z149 12),Z1201,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R u12 Z473 12),(R u21 Z1456 21),Z2413,Z3470⟩,⟨Z776,Z1765,Z2674,Z3811⟩,⟨Z1022,(R u37 Z1972 37),Z2869,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2021,(R u57 Z2923 57)⟩,⟨(R u78 Z293 78),(R u57 Z1242 57),(R u37 Z2278 37),Z3208⟩,⟨Z556,Z1533,Z2482,Z3525⟩,⟨Z904,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2764,Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,Z2053,(R u121 Z2939 121)⟩,⟨(R Z376 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,(R u96 Z3306 96)⟩,⟨(R u78 Z645 78),(R u96 Z1582 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3642⟩,⟨Z945,(R u101 Z1901 101),Z2795,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4155,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨(R Z429 u137 137),(R u96 (R u92 Z1421 92) 96),(R Z2376 u106 106),Z3372⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3749⟩,⟨Z988,(R u101 Z1938 101),(R u63 Z2824 63),Z4008⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u96 Z1213 96),Z2198,(R u121 Z3138 121)⟩,⟨(R u78 Z491 78),(R u21 Z1464 21),Z2426,Z3475⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1774 36),Z2680,Z3820⟩,⟨Z1031,(R u101 Z1986 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),Z2025,(R u57 Z2927 57)⟩,⟨Z334,Z1256,(R u37 Z2287 37),(R u63 Z3226 63)⟩,⟨(R u12 Z566 12),(R u96 (R u78 Z1540 78) 96),(R Z2486 u80 80),Z3551⟩,⟨Z924,(R u37 Z1873 37),Z2768,Z3915⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4137,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),(R Z2060 u100 100),(R u121 Z2943 121)⟩,⟨(R Z400 u80 80),Z1339,(R u42 Z2340 42),(R u96 Z3310 96)⟩,⟨(R u78 Z651 78),Z1591,Z2588,Z3651⟩,⟨Z956,(R u37 Z1907 37),Z2799,Z3982⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4163,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,(R u42 Z2126 42),(R u92 Z3087 92)⟩,⟨(R u65 Z443 65),(R u96 (R u92 Z1427 92) 96),Z2387,Z3425⟩,⟨Z764,(R u42 (R u36 Z1726 36) 42),Z2636,Z3755⟩,⟨Z995,Z1957,Z2839,Z4017⟩⟩,⟨⟨(R u36 Z160 36),Z1218,Z2211,Z3166⟩,⟨(R u12 Z515 12),(R u85 Z1484 85),Z2437,Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1791 u33 33),Z2688,Z3825⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),Z2889,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1061 85),Z2009,Z2904⟩,⟨(R (R Z191 u76 76) u100 100),Z1224,Z2221,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z528,Z1507,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3505⟩,⟨Z895,(R Z1813 u100 100),(R Z2698 u100 100),Z3899⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),Z2031,(R u121 Z2932 121)⟩,⟨(R Z349 u69 69),(R u121 Z1280 121),(R u101 Z2307 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u78 Z1545 78),(R u121 Z2516 121),Z3603⟩,⟨Z929,(R u101 Z1890 101),(R Z2777 u53 53),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4144,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1154 u151 151),(R u57 (R u42 Z2070 42) 57),(R u121 Z2976 121)⟩,⟨(R Z405 u80 80),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2358,Z3321⟩,⟨(R u78 Z702 78),(R u96 (R u92 Z1643 92) 96),Z2593,Z3668⟩,⟨Z971,(R u37 Z1914 37),Z2806,Z3992⟩⟩,⟨⟨Z141,Z1194,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3105⟩,⟨(R u12 Z462 12),Z1447,(R Z2404 u15 15),Z3447⟩,⟨(R Z773 u80 80),Z1757,Z2644,Z3773⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z2859,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u36 Z2018 36),Z2909⟩,⟨(R u78 Z287 78),(R u96 Z1228 96),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3205⟩,⟨Z551,(R (R Z1526 u14 14) u32 32),Z2472,Z3521⟩,⟨Z899,(R u36 Z1825 36),(R u101 (R u85 Z2745 85) 101),Z3905⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),Z2047,(R u121 Z2936 121)⟩,⟨Z371,Z1305,(R u101 Z2320 101),(R u96 Z3303 96)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u63 Z1571 63),Z2551,Z3611⟩,⟨Z941,(R u101 Z1895 101),Z2792,(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4150,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1159 85),(R u57 Z2083 57),(R u121 Z3027 121)⟩,⟨(R u1 Z415 1),(R u92 Z1369 92),(R u78 Z2370 78),Z3325⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 (R u65 Z1692 65) 101),Z2610,Z3745⟩,⟨Z982,(R u101 Z1935 101),(R u63 Z2814 63),Z4001⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1203 u32 32),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u42 (R u12 Z474 12) 42),(R u21 Z1458 21),Z2415,Z3471⟩,⟨(R u12 Z795 12),(R u36 Z1770 36),Z2675,Z3813⟩,⟨(R u92 Z1023 92),(R u37 Z1974 37),Z2875,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1077 21),(R u36 Z2022 36),(R u57 Z2924 57)⟩,⟨(R Z296 u69 69),(R u57 Z1245 57),(R u37 Z2281 37),Z3209⟩,⟨Z557,(R u78 Z1536 78),(R Z2483 u80 80),Z3545⟩,⟨Z906,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2765,Z3911⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4133,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1130 21),Z2057,(R u121 Z2940 121)⟩,⟨(R Z379 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u42 Z2330 42),Z3307⟩,⟨(R u78 Z647 78),(R u96 Z1584 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3644⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),Z2796,(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4157,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),(R Z2112 u106 106),(R u121 Z3040 121)⟩,⟨(R u65 Z434 65),(R u92 Z1422 92),Z2382,Z3384⟩,⟨Z761,Z1712,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3752⟩,⟨Z989,(R u101 Z1939 101),(R u63 Z2826 63),Z4010⟩⟩,⟨⟨(R u36 Z157 36),Z1214,Z2200,(R u121 Z3150 121)⟩,⟨(R u78 Z502 78),(R Z1470 u157 157),(R Z2429 u127 127),Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1775 36),Z2682,Z3821⟩,⟨(R u92 Z1035 92),(R u101 Z1987 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4090,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1083 21),Z2026,(R u57 Z2928 57)⟩,⟨Z335,(R u121 Z1265 121),(R u37 Z2290 37),(R u63 Z3227 63)⟩,⟨(R u12 Z567 12),(R u96 Z1541 96),(R Z2487 u80 80),Z3560⟩,⟨Z925,(R u37 Z1875 37),Z2770,Z3916⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4138,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1141 21),(R Z2062 u100 100),(R u121 Z2944 121)⟩,⟨(R Z401 u80 80),Z1341,(R u42 Z2341 42),(R Z3311 u127 127)⟩,⟨(R u78 Z654 78),Z1596,Z2589,Z3661⟩,⟨Z957,(R u37 Z1908 37),Z2801,Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4165,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u42 Z2135 42),(R u92 Z3091 92)⟩,⟨(R u65 Z449 65),(R u96 (R u92 Z1431 92) 96),(R u63 Z2388 63),Z3427⟩,⟨Z765,(R u42 (R u36 Z1727 36) 42),Z2639,Z3756⟩,⟨Z1001,Z1958,Z2842,Z4018⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u96 Z1219 96),Z2217,Z3168⟩,⟨(R u12 Z516 12),(R u85 Z1490 85),Z2439,Z3496⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,Z2691,Z3854⟩,⟨(R u21 Z1049 21),(R u101 Z1997 101),Z2895,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4055,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),Z2011,Z2906⟩,⟨Z247,(R u96 Z1225 96),Z2222,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z532,Z1518,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3506⟩,⟨Z896,(R Z1814 u100 100),(R Z2699 u100 100),Z3900⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4124,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1107 85),Z2035,(R u121 Z2933 121)⟩,⟨(R Z352 u69 69),Z1282,(R u101 Z2311 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u78 Z1546 78),Z2541,Z3604⟩,⟨Z930,(R u101 Z1891 101),(R Z2778 u53 53),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4145,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u57 (R u42 Z2074 42) 57),(R u121 Z2977 121)⟩,⟨Z406,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u78 Z2359 78),Z3322⟩,⟨(R u78 Z706 78),(R u96 (R u92 Z1645 92) 96),Z2594,Z3670⟩,⟨Z972,(R u101 Z1932 101),(R u63 Z2811 63),Z3997⟩⟩,⟨⟨(R u12 Z146 12),Z1195,Z2170,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u42 (R u12 Z463 12) 42),(R u21 Z1449 21),Z2409,Z3449⟩,⟨(R Z774 u80 80),(R (R Z1760 u100 100) u106 106),Z2645,Z3774⟩,⟨(R u92 Z1017 92),(R u37 Z1970 37),Z2862,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),Z2019,Z2910⟩,⟨(R u78 Z288 78),Z1235,(R (R (R Z2275 u76 76) u100 100) u106 106),Z3206⟩,⟨Z554,(R u96 Z1527 96),Z2475,Z3522⟩,⟨Z901,(R u36 Z1831 36),(R u101 (R u85 Z2746 85) 101),Z3908⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4129,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),Z2051,(R u121 Z2937 121)⟩,⟨Z373,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3304⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1574 u15 15) u32 32),Z2560,Z3612⟩,⟨Z943,(R u101 Z1896 101),Z2793,(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R u121 Z3028 121)⟩,⟨(R u1 Z420 1),(R u92 Z1372 92),(R u78 Z2371 78),Z3327⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 (R u65 Z1698 65) 101),Z2613,Z3746⟩,⟨Z983,(R u101 Z1936 101),(R u63 Z2815 63),Z4002⟩⟩,⟨⟨(R u36 Z151 36),(R Z1204 u32 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u42 (R u12 Z475 12) 42),(R u21 Z1461 21),Z2417,Z3472⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1771 36),Z2677,Z3816⟩,⟨(R u92 Z1024 92),(R Z1983 u167 167),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1078 21),(R u36 Z2023 36),(R u57 Z2925 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1248 57),(R u37 Z2284 37),Z3210⟩,⟨(R Z559 u76 76),(R u96 (R u78 Z1538 78) 96),(R Z2484 u80 80),Z3546⟩,⟨Z908,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2766,Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),(R Z2058 u100 100),(R u121 Z2941 121)⟩,⟨Z382,(R u92 Z1325 92),Z2332,(R u96 Z3308 96)⟩,⟨(R u78 Z648 78),(R u96 Z1585 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3645⟩,⟨Z953,Z1905,Z2797,(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1170 85),(R u42 Z2122 42),(R u121 Z3041 121)⟩,⟨(R u65 Z437 65),(R u92 Z1424 92),Z2383,Z3386⟩,⟨Z762,(R u42 (R u36 Z1723 36) 42),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3753⟩,⟨Z990,(R u101 Z1940 101),(R Z2829 u53 53),Z4012⟩⟩,⟨⟨(R u12 Z158 12),(R u96 Z1216 96),Z2201,(R Z3155 u127 127)⟩,⟨(R (R Z509 u76 76) u106 106),(R u85 Z1475 85),(R Z2432 u127 127),Z3489⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,Z2684,Z3823⟩,⟨Z1038,(R u101 Z1988 101),Z2887,Z4041⟩⟩⟩,⟨⟨⟨⟨Z35,Z4094,Z35,Z35⟩,(R u21 Z1085 21),(R u36 Z2028 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z343,(R u121 Z1268 121),(R u37 Z2291 37),(R u63 Z3231 63)⟩,⟨(R u12 Z570 12),(R u96 (R u78 Z1542 78) 96),Z2488,Z3598⟩,⟨Z926,(R u37 Z1879 37),Z2771,(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4139,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),(R Z2063 u100 100),(R u121 Z2945 121)⟩,⟨Z402,Z1352,Z2343,Z3317⟩,⟨Z657,(R u96 (R u92 Z1633 92) 96),Z2590,Z3663⟩,⟨Z959,(R u37 Z1910 37),Z2802,Z3984⟩⟩,⟨⟨(R u65 Z129 65),Z1188,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u92 Z3096 92)⟩,⟨(R u65 Z450 65),(R u96 (R u92 Z1433 92) 96),(R u63 Z2390 63),Z3443⟩,⟨Z767,(R u36 Z1728 36),Z2641,Z3757⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1959 37),Z2851,Z4021⟩⟩,⟨⟨Z173,Z1220,Z2218,Z3178⟩,⟨(R u12 Z520 12),(R u85 Z1493 85),Z2444,Z3498⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,(R Z2694 u100 100),Z3866⟩,⟨(R u21 Z1050 21),(R u101 Z1998 101),Z2897,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4056,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1064 85),(R u36 Z2016 36),Z2907⟩,⟨(R (R Z272 u5 5) u14 14),(R u96 Z1226 96),Z2255,Z3192⟩,⟨(R Z538 u15 15),(R (R Z1521 u14 14) u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3517⟩,⟨Z897,(R u36 Z1819 36),(R u101 (R u85 Z2736 85) 101),Z3901⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4125,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z2045,(R u121 Z2934 121)⟩,⟨Z353,Z1288,(R u101 Z2313 101),Z3301⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1553,Z2547,Z3608⟩,⟨Z932,(R u101 Z1892 101),Z2790,(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R u57 Z2076 57),(R u121 Z2979 121)⟩,⟨(R u1 Z408 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2365 78),Z3323⟩,⟨(R u78 Z716 78),(R u96 (R u92 Z1650 92) 96),Z2606,Z3689⟩,⟨Z980,(R u101 Z1933 101),Z2812,Z3998⟩⟩,⟨⟨(R u36 Z148 36),Z1198,Z2188,(R u57 Z3111 57)⟩,⟨(R u42 Z469 42),(R u21 Z1452 21),Z2412,Z3469⟩,⟨(R Z775 u80 80),(R (R Z1762 u100 100) u106 106),Z2646,Z3810⟩,⟨(R u92 Z1020 92),(R u37 Z1971 37),Z2863,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4061,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2020,Z2911⟩,⟨(R u78 Z291 78),(R u57 Z1239 57),Z2276,Z3207⟩,⟨Z555,(R u96 (R u78 Z1529 78) 96),Z2478,Z3524⟩,⟨Z903,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2753,Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,Z2052,(R u121 Z2938 121)⟩,⟨(R Z375 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2325,(R u96 Z3305 96)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 Z1580 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3613⟩,⟨Z944,(R u101 Z1898 101),Z2794,(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R u121 Z3029 121)⟩,⟨(R u1 Z421 1),Z1393,(R u78 Z2375 78),Z3328⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3747⟩,⟨Z985,(R u101 Z1937 101),(R u63 Z2823 63),Z4004⟩⟩,⟨⟨(R u12 Z155 12),(R Z1206 u32 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R u42 Z479 42),(R u21 Z1462 21),Z2421,Z3473⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1773 36),Z2678,Z3817⟩,⟨(R u92 Z1029 92),(R u101 Z1985 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),(R u36 Z2024 36),(R u57 Z2926 57)⟩,⟨Z331,(R u57 Z1251 57),(R u37 Z2285 37),(R u63 Z3225 63)⟩,⟨(R Z562 u76 76),(R u96 Z1539 96),(R Z2485 u80 80),Z3548⟩,⟨Z922,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2767,Z3914⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),(R Z2059 u100 100),(R u121 Z2942 121)⟩,⟨Z389,(R u92 Z1328 92),(R u42 Z2335 42),(R u96 Z3309 96)⟩,⟨(R u78 Z650 78),(R u96 Z1587 96),Z2580,Z3649⟩,⟨Z954,(R u37 Z1906 37),Z2798,Z3981⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4162,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),(R u42 Z2124 42),Z3052⟩,⟨(R u65 Z440 65),(R u96 (R u92 Z1425 92) 96),(R u63 Z2385 63),Z3422⟩,⟨Z763,(R u36 Z1724 36),Z2630,Z3754⟩,⟨Z992,(R u101 Z1941 101),Z2838,Z4014⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u96 Z1217 96),Z2205,Z3158⟩,⟨Z512,(R u85 Z1478 85),Z2435,Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,Z2686,Z3824⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),Z2888,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4096,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),(R u36 Z2029 36),(R u121 Z2930 121)⟩,⟨Z344,(R u121 Z1271 121),(R Z2299 u173 173),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u12 Z576 12),(R u78 Z1543 78),(R u57 Z2490 57),Z3601⟩,⟨Z927,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2774 u53 53),(R Z3963 u15 15)⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u21 Z1143 21),Z2064,(R u121 Z2973 121)⟩,⟨(R Z403 u80 80),Z1355,(R u42 Z2346 42),Z3318⟩,⟨Z660,(R u96 (R u92 Z1637 92) 96),Z2591,Z3665⟩,⟨Z962,(R u37 Z1911 37),Z2803,Z3985⟩⟩,⟨⟨(R u65 Z130 65),Z1189,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u92 Z3098 92)⟩,⟨Z455,(R u96 (R u92 Z1438 92) 96),(R u63 Z2394 63),Z3445⟩,⟨(R Z771 u80 80),(R u42 Z1729 42),Z2642,Z3767⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R Z2856 u127 127),Z4024⟩⟩,⟨⟨Z179,(R u96 Z1222 96),Z2219,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z521 12),Z1496,Z2450,Z3500⟩,⟨Z883,Z1810,(R Z2696 u100 100),Z3868⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1999 101),Z2901,Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
