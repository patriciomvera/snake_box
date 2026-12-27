import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2694931 : Store4 := (node (node (node (node (node (lf 57349) (lf 127005875314855) (lf 1794253) (lf 13577312605488510795824)) (node (lf 95118293082253) (lf 62125695688745) (lf 14698586323) (lf 3227907)) (node (lf 117110136348821) (lf 12886393012) (lf 6510338139) (lf 3473719)) (node (lf 846764701413228684) (lf 106115691372719) (lf 128108608413863) (lf 3441009))) (node (node (lf 10000375941) (lf 15637815465) (lf 1062963875027648652) (lf 2023635)) (node (lf 113810124972175) (lf 132503030849705) (lf 1761367) (lf 3457297)) (node (lf 100615985488019) (lf 1548349) (lf 123710025162911) (lf 3342661)) (node (lf 8191210140627843072142) (lf 12953559217) (lf 62129454227497) (lf 3383707))) (node (node (lf 11208302727) (lf 11879686285) (lf 16040714439) (lf 16577781943)) (node (lf 7674638247921714299016) (lf 8855301943827363070096) (lf 14564376788) (lf 3522845)) (node (lf 50029725442067) (lf 103916399665309) (lf 141302345490593) (lf 3359055)) (node (lf 29140078370853) (lf 125907840311429) (lf 139104396091621) (lf 1376296))) (node (node (lf 73733) (lf 7449468967) (lf 6510223377) (lf 7449862207)) (node (lf 1946329107) (lf 846776247694688404) (lf 68725718605853) (lf 3260715)) (node (lf 1286173) (lf 1564735) (lf 130307497435301) (lf 3408225)) (node (lf 1026919682631049348) (lf 117661570228358) (lf 7584210991) (lf 1966192)))) (node (node (node (lf 1204359) (lf 127005338427527) (lf 5436448837) (lf 132507192107217)) (node (lf 112711552966797) (lf 62125695672361) (lf 981902380739747986) (lf 3326211)) (node (lf 1237015) (lf 1531963) (lf 53332690001951) (lf 3277117)) (node (lf 10551960965571011592206) (lf 105015642808479) (lf 8781695141208057757862) (lf 3539313))) (node (node (lf 13221666949) (lf 163831125229612) (lf 7449747535) (lf 2056371)) (node (lf 927837190414786694) (lf 106114751766697) (lf 1540282755446259734) (lf 3375385)) (node (lf 118208171532423) (lf 33539064504349) (lf 1008928926708973774) (lf 3342663)) (node (lf 123705863954589) (lf 17248559265) (lf 128108608659625) (lf 3539327))) (node (node (lf 13355835527) (lf 15906218149) (lf 16040714383) (lf 16846119099)) (node (lf 1204243) (lf 12550856883) (lf 6376104027) (lf 3178789)) (node (lf 102815008792731) (lf 106115557138589) (lf 1153045214564909264) (lf 3424599)) (node (lf 55528088969221) (lf 1630279) (lf 139104396091565) (lf 105565330604086))) (node (node (lf 2751602697) (lf 11879702695) (lf 132506252353743) (lf 210014103650366)) (node (lf 3557007381) (lf 170428463505430) (lf 68725987057741) (lf 3178801)) (node (lf 10478020865789331144716) (lf 35738356211759) (lf 1062975421309026468) (lf 3514795)) (node (lf 30239321546759) (lf 7046995977) (lf 13503521126143398363182) (lf 30239321546759)))) (node (node (node (lf 4630585349) (lf 26940786663433) (lf 7315497029) (lf 9445818464107210014928)) (node (lf 1171471) (lf 62126769446953) (lf 119311307530437) (lf 3514795)) (node (lf 2080563207) (lf 12819341499) (lf 6376087639) (lf 3440961)) (node (lf 88521357615255) (lf 1441187619047702576) (lf 1908841) (lf 3219847))) (node (node (lf 1543577607) (lf 12483674284) (lf 5302181903) (lf 1126035161941164210)) (node (lf 10035389073414974177288) (lf 132504104607917) (lf 122609976533143) (lf 3490073)) (node (lf 1543675913) (lf 35738221912093) (lf 1585320401457348688) (lf 3490121)) (node (lf 106113677893777) (lf 6778626117) (lf 131957033582760) (lf 1277980))) (node (node (lf 7305658333200028598407) (lf 8707709976289488437388) (lf 7583965263) (lf 8389369917)) (node (lf 10134659219) (lf 33538661720085) (lf 16846151899) (lf 3375401)) (node (lf 102815008776339) (lf 139101174472861) (lf 9445746397715736690848) (lf 3359067)) (node (lf 125905692598437) (lf 5839052807) (lf 139104127393965) (lf 125358553464916))) (node (node (lf 92368171745412) (lf 12819226791) (lf 123709085556881) (lf 141303419248833)) (node (lf 5704687637) (lf 12819292327) (lf 68725718491165) (lf 3375413)) (node (lf 88521223397525) (lf 4362592287) (lf 57731273252903) (lf 3457383)) (node (lf 56628540137479) (lf 1477237857080344584) (lf 131407143362735) (lf 56628540137479)))) (node (node (node (lf 4630683653) (lf 10920940892388331913224) (lf 14027432077) (lf 9445818464106941382832)) (node (lf 87420906365063) (lf 91882494582086001678942224) (lf 118761551708308) (lf 3293453)) (node (lf 5838659591) (lf 16845889723) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 7010483411371519295630) (lf 175926223011888) (lf 7584161895) (lf 3441021))) (node (node (lf 4764917767) (lf 7315267629) (lf 14966989007) (lf 827477)) (node (lf 88520417992841) (lf 132503030800529) (lf 9076770979996205891734) (lf 3375389)) (node (lf 153933104447496) (lf 95509714816837451367415836) (lf 193520556802128) (lf 3244363)) (node (lf 864779649745649808) (lf 6778560517) (lf 62129722662957) (lf 125354929586206))) (node (node (lf 73735) (lf 3288719375) (lf 7583965261) (lf 1153060609606910140)) (node (lf 12013756563) (lf 12685058213) (lf 1126021967331868826) (lf 3522857)) (node (lf 837756402579759250) (lf 139100905906333) (lf 59930162274341) (lf 3342685)) (node (lf 125906229436549) (lf 118211393151111) (lf 7584211047) (lf 1835104))) (node (node (lf 42333143965709) (lf 16040452239) (lf 1080978823360118928) (lf 141303352131776)) (node (lf 117108525670547) (lf 12953510069) (lf 105181121517887267174711324) (lf 3522869)) (node (lf 103914654638229) (lf 4228309023) (lf 1612345848116068390) (lf 3244399)) (node (lf 100617059377319) (lf 745549) (lf 1974385) (lf 100617059377319))))) (node (node (node (node (lf 141838207991812) (lf 127004935774343) (lf 1794255) (lf 13577312605488242360368)) (node (lf 112710479126669) (lf 35737416622097) (lf 14295916691) (lf 3252619)) (node (lf 117110136283269) (lf 12215287976) (lf 53332690034719) (lf 3506487)) (node (lf 846763051944411276) (lf 106115691372703) (lf 131407143297191) (lf 3457393))) (node (node (lf 11074117765) (lf 15637749897) (lf 1695823) (lf 2023603)) (node (lf 113811198713999) (lf 106114751783057) (lf 188022797295686) (lf 3522833)) (node (lf 118208171532435) (lf 35738222026805) (lf 123710025097375) (lf 3211591)) (node (lf 8191210140077751713934) (lf 12953559201) (lf 7047258153) (lf 3441023))) (node (node (lf 13355786375) (lf 15906250925) (lf 13893165199) (lf 16577650871)) (node (lf 7674638256168252850316) (lf 12282405043) (lf 15034163414) (lf 3359007)) (node (lf 10404369013426366930962) (lf 139100906021045) (lf 141302345441489) (lf 3178833)) (node (lf 55528357437477) (lf 125908377182341) (lf 132507057823949) (lf 116560312827956))) (node (node (lf 2751537157) (lf 4228243471) (lf 7583965201) (lf 25636487262)) (node (lf 3556941843) (lf 1499191) (lf 53332555767885) (lf 3309867)) (node (lf 33537051025429) (lf 35738356244535) (lf 1062977070778040516) (lf 3440993)) (node (lf 1368103) (lf 126457663250566) (lf 7449927759) (lf 2064508)))) (node (node (node (lf 9798992004) (lf 127005875298439) (lf 6241787981) (lf 132507057856721)) (node (lf 774704907479523460) (lf 35737416605713) (lf 1744981) (lf 3350935)) (node (lf 2080563219) (lf 4228358203) (lf 6510338127) (lf 3350935)) (node (lf 10551960982613777399830) (lf 864796144299327662) (lf 9076843046387410583718) (lf 3252619))) (node (node (lf 13221798021) (lf 1433773) (lf 5436465167) (lf 1859795)) (node (lf 1187857) (lf 97318390276241) (lf 1540282755446259734) (lf 3408153)) (node (lf 118209782210711) (lf 35738221977645) (lf 1008928926708908190) (lf 3375433)) (node (lf 106113677910161) (lf 9445602264933595480224) (lf 132506789404841) (lf 86871082516496))) (node (node (lf 11208417415) (lf 12684992653) (lf 8781650092566125265038) (lf 138555311210682)) (node (lf 1543675923) (lf 12282388627) (lf 6241869851) (lf 3309861)) (node (lf 120407194837147) (lf 139101174472885) (lf 1013431976446263456) (lf 3473751)) (node (lf 55528894341157) (lf 5839118407) (lf 139104127590605) (lf 117659958689846))) (node (node (lf 335881) (lf 12819243183) (lf 123709085573265) (lf 141304224686305)) (node (lf 5704491029) (lf 170427993604118) (lf 53332555702301) (lf 3244337)) (node (lf 10478164980977407000588) (lf 35738356211743) (lf 1062977070777794724) (lf 3539297)) (node (lf 56628540153895) (lf 7047094281) (lf 132507192058063) (lf 56628540153895)))) (node (node (node (lf 1409392645) (lf 10920688686960707141640) (lf 7315628109) (lf 9445818464107210014896)) (node (lf 17043571204103) (lf 62125695639569) (lf 117112149942421) (lf 3547567)) (node (lf 3691241495) (lf 12685107355) (lf 52232909938719) (lf 3473729)) (node (lf 122606352326807) (lf 1441187619047702576) (lf 62129454243941) (lf 3375485))) (node (node (lf 2617319431) (lf 1417261) (lf 7449862223) (lf 1024101)) (node (lf 10035389090457605750796) (lf 132503030833297) (lf 9076798002144061571270) (lf 3522841)) (node (lf 153933104447496) (lf 68723839311917) (lf 1585320401457348688) (lf 3539273)) (node (lf 123705863938193) (lf 5167947781) (lf 131957033566376) (lf 100066161770526))) (node (node (lf 1122313) (lf 1433647) (lf 62128917192783) (lf 1711436585126035516)) (node (lf 10403094675) (lf 1387141674136010772) (lf 14967070875) (lf 3424553)) (node (lf 120407194820755) (lf 103915996946589) (lf 1153045214162190496) (lf 3178845)) (node (lf 125906229469349) (lf 6912794631) (lf 1080994217999302828) (lf 1736788))) (node (node (lf 92368641532038) (lf 11745419407) (lf 132505178579089) (lf 141304157569248)) (node (lf 29139004465157) (lf 12819292311) (lf 105181121531399715726983244) (lf 3391797)) (node (lf 103914654638235) (lf 4228341815) (lf 61029808136231) (lf 3506535)) (node (lf 10846928735012546469894) (lf 1477237857751449608) (lf 131957436235982) (lf 10846928735012546469894)))) (node (node (node (lf 4630814725) (lf 11342766245) (lf 15906480325) (lf 9445818463007429755056)) (node (lf 96216999387271) (lf 91882494649641645491191824) (lf 972894631594852500) (lf 3211535)) (node (lf 5838921751) (lf 12550824091) (lf 123710025195735) (lf 3178821)) (node (lf 8191075032088930599054) (lf 12953575613) (lf 62129454243881) (lf 3473789))) (node (node (lf 79187223900077411688054791) (lf 4094009381) (lf 16040730831) (lf 827445)) (node (lf 97317584773257) (lf 132504104607889) (lf 9076798002144061472918) (lf 3391773)) (node (lf 18790662152) (lf 106115557187765) (lf 123710025179345) (lf 3260747)) (node (lf 1008911880453079196) (lf 11953940565911115702276) (lf 68727060930637) (lf 1294366))) (node (node (lf 2751537159) (lf 7449485359) (lf 5436448785) (lf 140754468946108)) (node (lf 14161240211) (lf 12685058197) (lf 53332555817045) (lf 3162411)) (node (lf 981886983952629915) (lf 7084401006900703232156) (lf 130307766132933) (lf 3211615)) (node (lf 810742502202318980) (lf 127007486173319) (lf 62129856897103) (lf 1867876))) (node (node (lf 9887797121270329483268) (lf 8781505959783715618958) (lf 1080987069898670224) (lf 3162371)) (node (lf 117110136283283) (lf 12282405033) (lf 105181121531399715324264476) (lf 3359031)) (node (lf 103914386137229) (lf 4228243487) (lf 13208364209916567142438) (lf 3285391)) (node (lf 96218610196615) (lf 745551) (lf 62129856716849) (lf 96218610196615))))) (node (node (node (node (lf 1106053) (lf 100617059360903) (lf 14631420108) (lf 13577312604388730732592)) (node (lf 112711552868493) (lf 62126769446959) (lf 14698602707) (lf 3260675)) (node (lf 810733704834072708) (lf 12886393000) (lf 53332690001999) (lf 3522871)) (node (lf 846764701413179532) (lf 106115691307167) (lf 9076870068535266394310) (lf 3482023))) (node (node (lf 13221601413) (lf 8560081976655523119240) (lf 5436465223) (lf 2056419)) (node (lf 96217938911367) (lf 132504104607919) (lf 188022797295638) (lf 3277077)) (node (lf 118209782145171) (lf 35738222026781) (lf 122610245099679) (lf 3227975)) (node (lf 88521357631633) (lf 106115557105825) (lf 7584161833) (lf 3473791))) (node (node (lf 10134610055) (lf 12684992677) (lf 16040845519) (lf 16980599003)) (node (lf 7674638256168252850312) (lf 12550840499) (lf 15034163412) (lf 3490079)) (node (lf 10404369013426501148690) (lf 139100906021021) (lf 123709622460577) (lf 3391829)) (node (lf 29139809902597) (lf 116561924366468) (lf 132507057823917) (lf 117659824472116))) (node (node (lf 2751602697) (lf 7449600047) (lf 62128917192721) (lf 25636487230)) (node (lf 5704425491) (lf 34638307581975) (lf 68725987057749) (lf 3326251)) (node (lf 51131384569883) (lf 35738356244511) (lf 1062977070778040484) (lf 3473761)) (node (lf 30239724216359) (lf 4765294601) (lf 7449927727) (lf 30239724216359)))) (node (node (node (lf 1089541) (lf 1035923583082487942) (lf 7315529805) (lf 132507057856689)) (node (lf 918828891648401540) (lf 62126769446957) (lf 51132995510293) (lf 3449251)) (node (lf 3691175955) (lf 4094124059) (lf 53332689936415) (lf 3375425)) (node (lf 10551960982613777399822) (lf 864796144299262110) (lf 9076870068535266164902) (lf 3449251))) (node (node (lf 7231862348606289805445) (lf 1532077) (lf 6375989319) (lf 1859763)) (node (lf 44533509398537) (lf 132503030833321) (lf 122610110881991) (lf 3424537)) (node (lf 118209782145159) (lf 35738221977629) (lf 1843297) (lf 3424585)) (node (lf 123705863954577) (lf 1613893) (lf 132506789388457) (lf 1179664))) (node (node (lf 13355901063) (lf 15906349229) (lf 1712209) (lf 2072701)) (node (lf 1812111379) (lf 12550824083) (lf 1558297154291458074) (lf 3211559)) (node (lf 102814874558611) (lf 106115557073053) (lf 1153045214564909216) (lf 3490135)) (node (lf 10773348927599370608644) (lf 6912860231) (lf 139104127590573) (lf 1490998))) (node (node (lf 92918464454791) (lf 11879702671) (lf 132505178595473) (lf 141304224686273)) (node (lf 3556941829) (lf 1396149973036613654) (lf 68725987057693) (lf 3309873)) (node (lf 10478164998020038606868) (lf 4362592311) (lf 1892455) (lf 3359079)) (node (lf 56627600613383) (lf 1477237857751449668) (lf 132507192058031) (lf 56627600613383)))) (node (node (node (lf 2483134469) (lf 10920940888539839889416) (lf 14027432133) (lf 8892402629997261095088)) (node (lf 9961593105863934074886) (lf 62126769446929) (lf 119311307415701) (lf 3383707)) (node (lf 5838725143) (lf 16845873339) (lf 6376054863) (lf 3506497)) (node (lf 122606218076311) (lf 175926223028284) (lf 7047274597) (lf 3391869))) (node (node (lf 1543626759) (lf 3288703013) (lf 100949364644900102929432590) (lf 1024085)) (node (lf 10035389090457605750792) (lf 106114751733905) (lf 8191327264458147414166) (lf 3293467)) (node (lf 153933104447496) (lf 68723839311901) (lf 193520556818524) (lf 3162443)) (node (lf 123708011454621) (lf 6778691653) (lf 1941613) (lf 105563719991326))) (node (node (lf 1140924423) (lf 3288719399) (lf 53331750412305) (lf 139105067180221)) (node (lf 10403111059) (lf 12148170901) (lf 14698569883) (lf 3457321)) (node (lf 120409073901723) (lf 139100905971885) (lf 15504023779) (lf 3277149)) (node (lf 125905424130181) (lf 12027736550504854511622) (lf 1135039063399170220) (lf 125358687682646))) (node (node (lf 92368641532036) (lf 16040452263) (lf 132506252353681) (lf 141304157569216)) (node (lf 83418980840616371454885892) (lf 12282290327) (lf 105180088500219139439820828) (lf 3424565)) (node (lf 86322065875085) (lf 4228341791) (lf 1612349146718330950) (lf 3539303)) (node (lf 10847144907794660253702) (lf 1477237857751433224) (lf 131957436039342) (lf 10847144907794660253702)))) (node (node (node (lf 9463472261) (lf 11342749833) (lf 13758931085) (lf 2056439)) (node (lf 113809185431687) (lf 106114751783081) (lf 117112082825364) (lf 3293455)) (node (lf 47832447049751) (lf 16845856923) (lf 123710025195679) (lf 3227973)) (node (lf 8191210140627843104918) (lf 106115691421857) (lf 7047274537) (lf 3539325))) (node (node (lf 9597689991) (lf 7315365933) (lf 14027448463) (lf 696373)) (node (lf 6493974569610265067656) (lf 8855234388183685070992) (lf 9076798001593970114710) (lf 3440925)) (node (lf 18790645768) (lf 106115557187741) (lf 141302345490649) (lf 3293515)) (node (lf 1008911880453062800) (lf 125908377247941) (lf 68727060930605) (lf 126455112319016))) (node (node (lf 1140924421) (lf 4228243495) (lf 62128917192781) (lf 139105000063164)) (node (lf 7748434236364146507923) (lf 12148056213) (lf 68725987057755) (lf 3195179)) (node (lf 981886983818403986) (lf 9298023808194401632412) (lf 130307766132901) (lf 3318163)) (node (lf 1026915284316102788) (lf 127008023044231) (lf 62129856897071) (lf 131956831289446))) (node (node (lf 86321394720901) (lf 1450033) (lf 1080987069898653840) (lf 3187075)) (node (lf 99516339626117) (lf 12953510057) (lf 1826911) (lf 3408183)) (node (lf 720662262378037388) (lf 106115691405495) (lf 131407277777095) (lf 3342703)) (node (lf 127005338443943) (lf 181425459019852) (lf 13577312605488510992464) (lf 127005338443943))))) (node (node (node (node (lf 1204357) (lf 127005875364007) (lf 1679437) (lf 141303419363565)) (node (lf 112710479093893) (lf 35737416605737) (lf 14430134419) (lf 3293443)) (node (lf 954848892909928580) (lf 12886376616) (lf 6510338135) (lf 3244349)) (node (lf 1302559) (lf 105015911309471) (lf 9076870068535266394278) (lf 3506545))) (node (node (lf 11074183301) (lf 385069) (lf 6376005711) (lf 2056403)) (node (lf 113811198828687) (lf 132503030849681) (lf 188022327394326) (lf 3277079)) (node (lf 100615985488007) (lf 68723839311931) (lf 122609976598687) (lf 3293511)) (node (lf 106113677910173) (lf 17248559281) (lf 132506789404901) (lf 3506559))) (node (node (lf 11208351879) (lf 11611185293) (lf 14966972559) (lf 16980598971)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 1794139) (lf 3522847)) (node (lf 87421711769747) (lf 106115557138605) (lf 141302345441441) (lf 3359063)) (node (lf 55528894308389) (lf 125358017388676) (lf 139104396091597) (lf 1474612))) (node (node (lf 139273) (lf 91277957943850287122137102) (lf 101553901350691461298487312) (lf 25636356158)) (node (lf 1946329093) (lf 170428463505446) (lf 53332555767837) (lf 3457327)) (node (lf 51131384569877) (lf 4362592315) (lf 1044961022799544484) (lf 3490145)) (node (lf 56628003282983) (lf 5436399625) (lf 7449731119) (lf 56628003282983)))) (node (node (node (lf 1409359877) (lf 1384489) (lf 6241755205) (lf 132507057660081)) (node (lf 918828892453707908) (lf 35737416572945) (lf 1531274456545656852) (lf 3482023)) (node (lf 5838659603) (lf 4228341787) (lf 6510338079) (lf 3408193)) (node (lf 10551960982613777367054) (lf 1581121) (lf 9076870067985174806694) (lf 3187075))) (node (node (lf 1105927) (lf 1532079) (lf 7449731143) (lf 1728691)) (node (lf 10035244958226898321416) (lf 106114751766673) (lf 119311441649815) (lf 3473689)) (node (lf 819742003734659206) (lf 68723839311925) (lf 53332690051153) (lf 3457353)) (node (lf 123708011454623) (lf 5704884293) (lf 128108541542568) (lf 100066027552796))) (node (node (lf 13356032135) (lf 15906218125) (lf 6510223439) (lf 8389500989)) (node (lf 1812127763) (lf 1482805) (lf 14967070931) (lf 3309863)) (node (lf 120407060603027) (lf 139101174472877) (lf 1153045214564843680) (lf 3539287)) (node (lf 95119098552453) (lf 6912925767) (lf 130307497500845) (lf 1572928))) (node (node (lf 92918464454789) (lf 16040468655) (lf 132506252353741) (lf 141304224555201)) (node (lf 5704425477) (lf 12282388631) (lf 68725718556701) (lf 3326257)) (node (lf 10478164998020038557708) (lf 4362592303) (lf 61029942616135) (lf 3424615)) (node (lf 56628540203047) (lf 1477224662940811272) (lf 132507191861423) (lf 56628540203047)))) (node (node (node (lf 2483200005) (lf 10920940892388331929608) (lf 15906513101) (lf 9445818464107209818288)) (node (lf 9961593105864873598982) (lf 91880723694654925561987088) (lf 118761551708356) (lf 3490055)) (node (lf 3691175943) (lf 12819325083) (lf 6376054815) (lf 3522881)) (node (lf 105014032031887) (lf 175926223028272) (lf 57731273498665) (lf 3416479))) (node (node (lf 2617434119) (lf 4094042157) (lf 14027448519) (lf 1024053)) (node (lf 10035389090457605734408) (lf 132504104607913) (lf 9076798002144061571222) (lf 3326235)) (node (lf 18790662164) (lf 33538661785629) (lf 193520556818512) (lf 3195211)) (node (lf 123708011454609) (lf 5704818693) (lf 62129722662989) (lf 117658348077086))) (node (node (lf 2751537159) (lf 4228259887) (lf 6510223437) (lf 140754468946156)) (node (lf 14161207443) (lf 103915996995749) (lf 16846119067) (lf 3506473)) (node (lf 120409073868947) (lf 139100905971869) (lf 1876069) (lf 3293533)) (node (lf 125906229502117) (lf 127008023109831) (lf 1957999) (lf 1753174))) (node (node (lf 1155085) (lf 16040583343) (lf 1080987069898670284) (lf 141304157438144)) (node (lf 99516339626131) (lf 9076653868811560468630) (lf 105181121531399715726983196) (lf 3506485)) (node (lf 103914386186389) (lf 4228309039) (lf 1612349146718330918) (lf 3309933)) (node (lf 10847144912193109417990) (lf 647245) (lf 131407076245678) (lf 10847144912193109417990)))) (node (node (node (lf 13221568645) (lf 15637749925) (lf 15906480269) (lf 2023651)) (node (lf 96217938927759) (lf 97318524493969) (lf 118761551593620) (lf 3440913)) (node (lf 84023517546408279781031942) (lf 9224227824150620029082) (lf 123710025162959) (lf 3293509)) (node (lf 8191210140627843104910) (lf 17248559295) (lf 7584161893) (lf 3359103))) (node (node (lf 10134560903) (lf 11879686309) (lf 14966972615) (lf 16577781975)) (node (lf 7674566190327676371080) (lf 8855301943827497287824) (lf 123709622509781) (lf 3490077)) (node (lf 1269787) (lf 139101174472891) (lf 141302345490641) (lf 3342667)) (node (lf 1351717) (lf 117111747289221) (lf 13429788191944442740780) (lf 131952670539816))) (node (node (lf 2751537157) (lf 3154436111) (lf 7584096337) (lf 140754468831420)) (node (lf 1220629) (lf 103915996881045) (lf 53332555816989) (lf 3244331)) (node (lf 981886983952621714) (lf 9298010295745849426076) (lf 128108474179749) (lf 3375457)) (node (lf 1026919682362613892) (lf 126458200178887) (lf 7584211023) (lf 1884262))) (node (node (lf 112709673787525) (lf 35737416622121) (lf 14430150867) (lf 3195139)) (node (lf 117108525670533) (lf 12953493673) (lf 53332690034775) (lf 3424567)) (node (lf 846764701413228692) (lf 106115691405471) (lf 131407277777063) (lf 3375473)) (node (lf 100616656707719) (lf 1695949) (lf 13577312605488510992432) (lf 100616656707719))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x128a3f2c36b0729 0xc8432e47e7879e 0x1fae3c687628fd3 0x1fbe29a87ed8d5a) (w 0x112a3f8c3790ccd 0x57c29181a1009a 0x1fce117826b04de 0x1aa434a87470951)) (q (w 0x1fde28487f58276 0x12a23fcc41d0119 0x1e843a347fb8a12 0x1a3c3b885788ffb) (w 0x7ac254868f8e96 0x1bea3ffc3cf0b3a 0x200e35488018f42 0x201e09b880585d2))) (q (q (w 0x1e52404c50f0fe1 0x17c001480b8f2e 0x794173480d80ae 0x9e4054480f86ee) (w 0x188c31685869023 0x205608d81369027 0xf1a40bc5d90cc9 0x125c24c85c10052)) (q (w 0x206624086450cae 0x206e0b880d302b1 0x5f40c2831302bd 0x207e3fe86a8903b) (w 0x208e09d8821894a 0x1e8c333482580ce 0x1012346c7490d1a 0x20a629188278a3a)))) (q (q (q (w 0x195c415c6270931 0x20be08e82e8905b 0x1292418c7a10f3d 0x47428b88338d1a) (w 0x12d431084ba906b 0x12ee08a87fa896b 0x1fee34a879f0cd1 0x8c241bc61d0cad)) (q (w 0x1aea41cc37f070a 0x6bc3e746bb8f2e 0x1c3a41dc7d90f76 0x1e4439b483d8f2e) (w 0x20fe3d0875e8e6f 0x210e29b88418f3e 0x1c3434a879f0ccd 0x1bd63c686f4908b))) (q (q (w 0x1d1a3a2c7970e89 0x211e251883f907e 0x1d9a3fdc7fb0ebd 0x212e38a88498ed2) (w 0x1a443d3484d8a6e 0x21464218666909f 0x199a429c84d0731 0x1e84386485586da)) (q (w 0x1a54386839690af 0x216e33288598f3e 0xb9c42ec8010e19 0xaa4118485f872e) (w 0x98c12f82e68553 0x21861b6839684bf 0x1972431c361072d 0x1e843bf48658b6a))))) (q (q (q (q (w 0x197a434c76d10cf 0x1a4435f486b8b82 0x1b8c3ae873c8d23 0x128a35fc22907fa) (w 0xd2c32d486d8862 0x8a434586e490df 0x21c623f84988dcb 0x8c2439c3570cb5)) (q (w 0x141c29b48758c8e 0x21e62ec866890ef 0x215243dc7970de5 0x197a3b3c767109e) (w 0x51c005487d8b8e 0x220642c866890ff 0x1db2441c5b50cbd 0x1704308476d8f42))) (q (q (w 0x221632284d88c23 0x1e7a371c6e30451 0xab430d479f90ce 0x216440b48678b92) (w 0x221e30e865a90b3 0x222634a87470949 0x21741ca488b8ebe 0x223e1b68394911b)) (q (w 0x217a448c027093d 0xdb4173485f86da 0xdb444682e69127 0x1e5641e8794911b) (w 0x20f6369878d0e21 0x1c1425586930e9d 0x225e3248630912b 0x1d2244cc5070945)))) (q (q (q (w 0x226e3d187498f1a 0xdc41cb489d8946 0x1a543a384a2913f 0x228e3c6872c9143) (w 0x229e1f988a58ec6 0x1e3437f48a98a6e 0xb9c455c7a30dff 0x1e2c34048ad8cce)) (q (w 0x1752457c0030dbe 0x22c62b185670492 0x1b4a459c3550461 0x22de3c088b58f1a) (w 0x1362459c3431165 0x172c2b248b98296 0xd141ac82309177 0x22fe4208666917b))) (q (q (w 0xdc4428c50f10a1 0x66c18b838a9183 0x1a2c344419b8342 0xe2e16380dc862f) (w 0x14c2344c2c90c61 0x1d32345c7a71092 0x231638188c38ed2 0x22b2463c6450c61)) (q (w 0x14da464c50f06f2 0x212c1ca48cb88be 0x14d2467c535119b 0x117c29c4847908e) (w 0x234e148839691a3 0x1fda462c8c505d5 0x1da439847f7822a 0xfcc46bc6d711ab)))))) (q (q (q (q (q (w 0xa442d2845f042e 0x1ace34986b291b3 0x1a0400148db827a 0x9a41d548dd8d06) (w 0x1fbc09e427184e2 0x237e2d183f08fdf 0x4ea470c1490339 0x121444b48e380ca)) (q (w 0x237e03588de912f 0x1b4a472c6e50ef9 0x1a4c36c46d38fd6 0x1c1634987048db3) (w 0xfca3f5c1fd0461 0x1ac473c45f0b4a 0x1be634986f891d3 0x14e2457c8af0451))) (q (q (w 0x117c1f648eb914a 0x1b7e36f822891db 0xff2477c06b07e1 0xcec11847398e72) (w 0xd4c1a082308677 0x1e0e3c2878291e3 0x18a417048f38eca 0x1aaa47ac35710e6)) (q (w 0x1e22379c6f30f2e 0x1a4e38b86050d26 0x1abc397c7850e5d 0x23de04082508f2f) (w 0xe5a47cc7970279 0x23e447348fb8e22 0x1fb429c48e780d6 0x203247fc13d11fb)))) (q (q (q (w 0x1592480c6830d02 0x44c17649038b9a 0xbb4401813a920b 0x241e3a286aa9007) (w 0x19ee33e867b0005 0x1b5233ec3791209 0x241635786d58f0a 0x198a484c81f094d)) (q (w 0x4ea3a6c74d109e 0x2034001890b822e 0x1012340c6830d02 0x1e3435646838296) (w 0x4dc406c7110d5b 0x234a487c397121b 0x141c42348d386e2 0x1ece08a87b29223))) (q (q (w 0x2392489c24d06b5 0x199c13285e906ce 0x1d7c46548e58cc6 0x2456030813c9197) (w 0x1d1a3dcc63b0f71 0x17ec29b474790ae 0x245e1e1856690af 0xe6448cc80d0275)) (q (w 0x2476035813a9237 0xd7248fc5070a69 0x4f2490c24d062a 0x168c10a492381da) (w 0x1bec1754925838e 0x51c0bf46958d2a 0x24a604080c2924f 0x6140bf807d10fd))))) (q (q (q (q (w 0x20fc29b487f892a 0x1e5c09d492b8952 0x24be15980c2925b 0x199a498c3c3093d) (w 0x682499c3710a1e 0x1ac49249358212 0x120c1658630924b 0x244626e8910926f)) (q (w 0x3e449cc14701b9 0x24f624182cb1277 0x247a46dc8db0ed5 0x212c29c491f8ebe) (w 0x250631d87d0927f 0x31405e841908ed 0x1bec3d086d09287 0x251624184988df7))) (q (q (w 0x5fa4a3c3791069 0x11fc25b49498296 0xc7418d86309297 0xff439b875a8637) (w 0x2a613980a88e6f 0xcea3adc28f0731 0x110c341433b868e 0xd1e41481a1033a)) (q (w 0x85a4a6c3ad093d 0x24341cc494f916e 0x126e23f849a921b 0x199a4a8c3350731) (w 0x4f24a9c51706e2 0x169410b8955920a 0x1ac10b495780d6 0xfca4adc5a512b3)))) (q (q (q (w 0x27c062495d88c6 0x25862ec866292bf 0x199a4b1c78d0f45 0xe32427c6b1109e) (w 0x12ca4b2c22b045a 0x121c25c49678a3e 0x2a4b4c643024a 0x1da43b9496b824a)) (q (w 0xcf41a6823092db 0xd364b68730867b 0x4d61f987970269 0x6123cbc4410be9) (w 0x179435f496d848e 0x21a42ba496f8bc6 0x15542c348698bfe 0x25ce3c6878092e3))) (q (q (w 0x1fc24bac77f0c05 0x17642ba49778a2e 0x25ee2ec85fe92f3 0x1dc24b1c9630edd) (w 0x147c2a847718f0a 0x146c2a6455188d2 0x25fe1e4858e92fb 0x1814396c9730e59)) (q (w 0x25ce034846307ea 0xc7a4c0c09f04f5 0x226c25249838292 0x252e25f894a9137) (w 0x19624c2c14902fd 0x10c2c549878b82 0x1da439883f29313 0x262e1d683f48e63))))))) (q (q (q (q (q (q (w 0x154a4c6c46307e9 0xc5c001498f882e 0x26460f587de862f 0xfd24c9c6350fa5) (w 0x251c3dd499580d2 0x266604f81a0932f 0xfca4cdc22f06b9 0x118c2ec86030e5a)) (q (w 0x267e18a8630933b 0x61238bc7190e2d 0x226c4a949a18046 0xa3c3d6489b8a2e) (w 0x1dbe3c6876e9347 0x1e361a7833f0461 0xd7e115822f06bd 0x1b1a4d2c5550b09))) (q (q (w 0x18942b446c78e32 0x7724d4c657134f 0x2042123c023048e 0x943fc48118892) (w 0x2a602380a88ff3 0xd1a490c6551241 0x145443643478352 0x25ce149897290db)) (q (w 0x26723f9c26d0fe5 0x1a1c001499d8b32 0x19fe33f80028d0f 0xea001c6850005) (w 0x1b6c114403b8d2e 0x1a5e36e82288d0b 0x99a114c6e10451 0x1cd41fe42678dce)))) (q (q (q (w 0x1b7639d83fc8db7 0xff2370c73d07f9 0x1d0421a43fd8e7e 0x13363a884cc886b) (w 0x10d2361c7a10d85 0x1e8426644358f42 0x1a863c286a0899b 0x1ac2133c78504cd)) (q (w 0x1da436246b18ed2 0xee3b4803a8d8b 0x1a8a360c7190d81 0x1e3c34246a38e32) (w 0x1b6e3c786da8d0b 0x1a5a33fc7910cfd 0x1e2c38e46978f22 0x1c663c587248dcf))) (q (q (w 0x8a2001c77b0005 0x1dec36e42298ef6 0x1a663ae86988dbb 0x1ad234ec75d0d39) (w 0x1d7438f46b58eba 0x1c7e3ae87268e3b 0x1a1a392c75d0ead 0x1d7437046878eba)) (q (w 0x1ade38586b68dc3 0x2062377c70b0ddd 0x16944b9470b8802 0x1cd600487f28e4f) (w 0x162a39dc1a510fd 0x1cfe100873d8c82 0x1ea43a0c70505d1 0x191c156835a8ea3))))) (q (q (q (q (w 0x170432f86570c36 0x93432d47578b5a 0x106c313875d8ba6 0x1da64168499093e) (w 0x195a3bdc379105d 0x11a42a4475d8eba 0x1e2e45b86048f0b 0x1e3e17481130f75)) (q (w 0x163c3c8c5d70cc9 0xf2447447a18c4a 0x206619083988fe7 0xfd2416c2470309) (w 0x241c247482f88be 0x139c075887f827a 0x23ae47583f4920f 0x21d24b9c4fd0979))) (q (q (w 0x21d632f865b0486 0x22be0f381ed115d 0x26ae15782a30461 0x15da4d6c10d11b9) (w 0x26c62ec89af83d6 0xff24d9c5010ccd 0x19724dac45308ba 0x20c17085d30c52)) (q (w 0x26de0c282470102 0x198a4dcc6270971 0x26ee2fd89b50a02 0x4f22fdc5fb0cc9) (w 0x219430249bd81ce 0x140e281853490cb 0x85a4dfc3a90cf1 0x14da172c13b05ca)))) (q (q (q (w 0xe624e0c6030cc2 0x121445c49c38522 0x3724e2c6450a4a 0xb1c4e3c4870246) (w 0x1f6a4e4c0f7028e 0x1acc17249cb8c72 0x1e244e042e58db2 0xc35349cd8ed6)) (q (w 0x1a9e01b811f823e 0x16fa4e7c9cb0fa5 0xc5a2dfc6e10eee 0x3bc0728777822e) (w 0x4da4e8c13d0276 0xc5a4e9c10d01ca 0x27444eac05f00ae 0x210429a49d193a6))) (q (q (w 0x136c28089b313a7 0x276608682e893af 0x85c0e481e9062e 0x27564ec89d50432) (w 0x1f6a4edc2f90f99 0x140429a45a18b42 0x18124efc4db13bb 0x136c28148839106)) (q (w 0x394085813693c3 0x37c0df82e093c7 0x279e323865a93cb 0x8a619c82290e11) (w 0x1ab409e89e50431 0x93c3fc4709916a 0x19740c2849d136e 0x91c17049b78202)))))) (q (q (q (q (q (w 0x26da4f4c101030a 0x1a924dbc9e90c52 0x3d408b80038006 0x4ec10c89d9002e) (w 0x1acc38282e5027a 0x137c4ee46a58db2 0x27a620e808e93bb 0x4ea4f5c06b05c9)) (q (w 0x39c35349ed8226 0x4f409d821701c2 0xf1a353c6d90d66 0x106c17089ef8056) (w 0x196c32f849d0c52 0x4da4f8c47f0202 0x1b7a4f9c10d01c2 0x19a2480c2e51202))) (q (q (w 0xff24fac3790a1e 0x1b644ea49f793aa 0x16cc2c249f98e0a 0x18944fc87330fe6) (w 0x277443289c107fa 0x18142db85f9041e 0x18fc2ef85d70fb6 0x168430185d90fbe)) (q (w 0x21961b989008fe7 0x21944d989f907f9 0x1d7c359883113e6 0x17842ef87f30ed6) (w 0x181430185b90b6e 0x27e23f9c7db0b42 0x13ac28583fd13d6 0x21244ee85390a6e)))) (q (q (q (w 0x117c3f987890f0e 0xfd23f9c7db0b42 0x6c439987ad08ca 0x1684167806b0d4a) (w 0x83c2fc89b70916 0x1ec4080849d075a 0x1ec44f8867908fe 0x1a962fc852d0fe6)) (q (w 0x26da3f9c1010931 0x219623f89f1137e 0x240629385250809 0x227c3e749bf896e) (w 0x14dc3b5871705f2 0x1e2444149c18a1e 0x276c33c806b0d4e 0x117c43287b11382))) (q (q (w 0x83c2fc85a10a5a 0x273c3eb86a50f9a 0x219607086868d4b 0xfd410c85590c09) (w 0x1f6c2d0806b08be 0x1c4c45a88a30f06 0xd2c3e783990e22 0xfd22acc6a50642)) (q (w 0x17f2352c06b076a 0x20405e48838b6a 0x117429c49c18132 0xdd61ba866688bb) (w 0x273e02b81110275 0x12724d6c1171359 0xfd409e83ad01be 0x17ec1b986e493d7))))) (q (q (q (q (w 0x69c3d545fb9376 0xde417447ab8362 0x39c3bb49bb8226 0x1dde09e89f30276) (w 0x26c447481e907a9 0x20043b6872f05ce 0x1ac3bb86a90d5e 0xff438c86e306e6)) (q (w 0x13ac28587390dc2 0x7a64ee85390a6e 0xdcc17382110eed 0x1ea437287050d66) (w 0xa2414085fb136a 0xa2414089dd03d2 0x11fc03589ea83d3 0x20c445185fb0423))) (q (q (w 0x1dac3af87630d66 0x26da2fdc2890502 0x7a24d8c34b0362 0x1f342d087d70bf6) (w 0x11fc4d887b105f2 0x1eb43eb89cb0fa6 0x156414887cf0526 0xeaa0f4c20f0bf2)) (q (w 0x941e3455986c2 0x4040c2849d083a 0x26c631987da8bf7 0x2a0f4c1e90fc6) (w 0x25aa4dac1230252 0x96c332496b825a 0x37c09e49b784ae 0xb84161830493d7)))) (q (q (q (w 0x4ec01b821493e3 0x27ce36c86b300ae 0x17244fdc8390755 0x1e463c8861693fb) (w 0x26023a1c6db0e85 0x9d445949818712 0x1bbe37783fc93ff 0x280612b825505d9)) (q (w 0x27c2001c00301e9 0x9542bb40f5837e 0x3bc09e4a0384b6 0x10cc2ba4a0580be) (w 0x1ac09e442d885a 0x1bae46e86ea8867 0x13e2503c44f0e71 0x23743aa80e501c2))) (q (q (w 0x197a504c7390dba 0x18a432d49fd93fa 0xd2c506c2e11417 0x28461b38666941f) (w 0x632509c47f0939 0x1b7c1b28395061a 0xd9608f89cf11ba 0x198a50ac06b07e5)) (q (w 0x285e28585370852 0xa50cc3670729 0xac0054a1b8196 0x287e23083f4943b) (w 0x17ea510c20705ed 0x288e23f8357034a 0x4f2512c0df05c1 0x1acc02b89f313ca)))))))) (q (q (q (q (q (q (q (w 0x242e02b890a93cb 0x284a4f9c0170429 0x17c10c4a27875a 0xdc50d4a298392) (w 0x28ae10b813b027a 0x4f4516c9050431 0x28c606f8a26945f 0x4f410c80df01e9)) (q (w 0x28d60d3815e9467 0x28de23f81010939 0xbda416c82d13e1 0x1b645194a398256) (w 0x30a519c20f0d66 0x112a51dc0a108da 0x28423685eb07ae 0x1df42f44a3d8a4e))) (q (q (w 0x28fe32389828efb 0xff2520c7ed0275 0x32c50d831713ba 0x28661938a189487) (w 0x291613f82870dc5 0x291e2f682070b0d 0x229629b88a507e9 0x85a524c7171431)) (q (w 0x28aa525c397107a 0xed435986d90d4e 0x14e4475876b0772 0x274c42a46a780d6) (w 0x293619a87b09457 0x293e321896b096d 0xe52528c0fb0931 0xd9c1928a538e2e)))) (q (q (q (w 0x13ac1f986bf0e66 0x288c25e87b10792 0x18e43e94a5588fe 0xa1c3d68a5514af) (w 0x168c3e7828f04fe 0x28ca52ac06b0fb6 0x12f240cc7171032 0x1a941e487d308fe)) (q (w 0x295440c873307e6 0x1ac3ed85a30a5e 0x140428587cf09fa 0x14e2519c50f0f76) (w 0x28c41f848a7914e 0x1c4435688a3027a 0x288c3d88325072a 0x229c22b86bf06ce))) (q (q (w 0x168c23f84bd0792 0xa1c13f806b0fb6 0x1b8a52ac28f0f5a 0xd9c1b78a598662) (w 0x290a52dc3970732 0x4ec09e8217006e 0x296c38886ad116a 0xfc451183b90f62)) (q (w 0x1ccc3b587ad0dc2 0x20641e4846108ae 0x11fc52a84bd0d4e 0x4ac5198a570916) (w 0x142c280850f0f76 0x1f8c3e782cf09fa 0x1ac3ed85a31362 0x1a9e3eb87cd0c86))))) (q (q (q (q (w 0xc94519c8450729 0x1d4c1b384f91487 0x85252ac6db0d7e 0x259436c82f703c6) (w 0xac1f881dd0e66 0x28dc17083ad037e 0x1ec451183570202 0x102c2278a5509be)) (q (w 0x83c25e83c91152 0x190c3ed85a30fc6 0x1eb4143827f0586 0x11fc24587cf051e) (w 0x594186822894bb 0x1b0c388818b072a 0x1eec35486ad06e2 0x596084812b0276))) (q (q (w 0xeb435989eb1425 0x14dc45286c38ed6 0xb841ff89ee94bf 0xd5c0808a370a56) (w 0x131c26f87b11446 0x297c205844f14aa 0x1f8c296848b14ba 0x1eb416187db0b46)) (q (w 0x9fc1438165051e 0x59616787cf00d6 0x279409e8a051411 0x1ea433349ef8d66) (w 0x113c35f836713de 0xed43d888a506ae 0x1f4c27184e709b6 0x1f8c13f828702ca)))) (q (q (q (w 0xb0c03587db0b46 0xdc50441658f9e 0x4ec09e8a29042e 0x296c38886ad116a) (w 0x1b6c370875309f2 0x23ea4f7c06b0b46 0xd5c3dd870906e2 0x27bc26f87b11446)) (q (w 0x1f6c2d187e30916 0x113c3d68a5700d6 0x1dac29b840b08c2 0x1f6c2d181651032) (w 0x5963e782c300d6 0xd9434d84310129 0x229c1dc80390cfe 0x1b1c38b85a311d6))) (q (q (w 0x1acc09d813d0196 0xd9603585350ed6 0x1332218ca110d7d 0xb841238183027e) (w 0x15e43ef470986ae 0x279401c88b3040e 0xdc417b811f03c6 0x1f5c32185a306c2)) (q (w 0x32c08487cd0586 0x1ac359813b027a 0xe540b184cc8197 0x1db438b80e70196) (w 0x32e03586b3027a 0x10c406587090f61 0x37c1b2844f08ae 0x4f4147827f050e)))))) (q (q (q (q (q (w 0x1d7c35988191062 0x1a9c0b285350ed6 0x1f5c10787cd0586 0x168c4d887e30f9e) (w 0xe52065c06b0fb6 0xc940b1c6ad0e22 0xff435f81658eee 0x37c47c436589d6)) (q (w 0x6943e9882d0d4a 0xd943d883571446 0xa3c13f82870f5a 0x1f6c2d187cf041e) (w 0x103c4f7436580d6 0x206439986a507ea 0x168c3f1852f06ca 0x1f3c1b6806b0fb6))) (q (q (w 0x143c3dd85010a16 0x1ce44ec868086cb 0xee41d887050d66 0x168c29c88eb0ed6) (w 0x288c52b468180d6 0x1eb435f81650f62 0x1f6c147827f050e 0x27520b2c3fd00d6)) (q (w 0x1c343888801116a 0x115c1fe8165072e 0x143c3dd83650d02 0x168c3f1850b0a02) (w 0x5963e7836d0fb6 0x229452f83b50fa5 0x1ea435989d086cb 0x9fc21883fd14aa)))) (q (q (q (w 0x1c143c746a7850e 0x1f4c3d887a91446 0x1a9c26d84df1366 0xdb43f1828f0f5a) (w 0x200445a89f68d4f 0x1ea438687111366 0x113c3538819072e 0x1f6c2d183650816)) (q (w 0x5943e7836d00d6 0x1f5c06581651456 0x4f2065c9b10f9e 0x191c32e4165901a) (w 0x1a9e40082e886cb 0x1e3e1cb87098e1a 0xfd240cc58f1321 0xfc24c8c6af0e5e))) (q (q (w 0x12f446e83c90772 0x2746084810d022e 0x14e434082e50ed5 0xbaa172c06b0b46) (w 0x1abc400872f13a2 0x1ce41fe87770d52 0x69c0f187b109d6 0x29c2f783ab04f6)) (q (w 0x20e41188405054a 0x187431386470c8a 0x197c32d85c70b92 0x1dde336806b0b46) (w 0x26bc38c890b07a9 0x198439c86b30eda 0x1a041d8876b0ebe 0x168c45388eb0a72))))) (q (q (q (q (w 0x1ddc280850b00d6 0x140428787bb13b6 0x1f8c1a584fd0a16 0x7a43f080cb1362) (w 0x27f2340c7db0fae 0x11843d689af8356 0x19b41a5827d0d02 0x1f8406589b10fc6)) (q (w 0x1a0628787bb03d2 0x140428582e50fb5 0x17243d4879085cb 0xeac1b0883913f2) (w 0x1eb41fe82bb0356 0xb94226846108ae 0x1eec4ed87770d02 0x13f428585010a1e))) (q (q (w 0xd2c3ed85a30fae 0x32c4d887e30cda 0x1ec2172c1e90fc2 0x1ddc1d584df034e) (w 0x101421189011072 0x8c415286450b8e 0x196c323865f0b92 0x213c09d44238cda)) (q (w 0x108c3dd83790226 0x852211c06b0fae 0x8443e9468183d6 0x1d8c35988a30d4a) (w 0x8462d185330ed6 0x44c299c8050275 0x26bc3dd46a586f2 0x11843d682bb0d4a)))) (q (q (q (w 0xbe43e684230422 0x1f8c1a5866d05ca 0x1f5c3ed806b1362 0x32e06581e90fc2) (w 0x10120f4c4070809 0x1b5410c42118c8a 0xaec0d583aa85cb 0x1a9631987e28847)) (q (w 0x8c23bbc5d70cc5 0x191c2c5858504ea 0x197c32d85c90c4a 0x213e2f584048f23) (w 0x1012404c8ab1011 0x191c32c48ab90fa 0x27464e98666935f 0x24624e9c5ed0b19))) (q (q (w 0x5941cb49d58212 0x22cc2e4865893cb 0x13409746598462 0x2372097c4b70966) (w 0x273e4e789e3140a 0x20044f7c36d05d1 0x1b824fcc6a913ef 0x1ce24fec50b0a02)) (q (w 0xb9a508c50b0a02 0x1ea43344a238e0a 0x212e42585349457 0x196a482c9050275) (w 0x13b429a4a5585b6 0xac4152823094b7 0x1c8e39183d494bb 0x298609e87ed0a6d))))))) (q (q (q (q (q (q (w 0x2a531c7051375 0x1ab447d4a6581f6 0x1e3e1b6878e91f7 0x299e1b8850f1101) (w 0x1dd2534c4870015 0x21043314a6b8d66 0x20c0c248418a6a 0xa9c04f80c294db)) (q (w 0x29c604c80bc94df 0x29ce123862f05c1 0xf5253ac1130f6d 0x19c50f47298e52) (w 0x28961908a24943f 0xba2501ca03072d 0x12ca53bc11306d6 0x106c1e34a798792))) (q (q (w 0xfb402c83d494f7 0x10b429b43d587ea 0xda40f782e6885b 0x26b40f882ea94fb) (w 0x29fe37186df0d0e 0x2a0621484250ae9 0x74061442d885a 0xa2c1cc4a83818a)) (q (w 0x143628685368517 0x2a162be844107c5 0x13421f84b107c1 0x2a1e18c864a8963) (w 0x14da06bc0d70911 0x740474a8988c2 0x195a00ec0c3018a 0x170432b4a8b8cd6)))) (q (q (q (w 0x2a3e21b83e0951b 0x26224cec3cf1339 0x222c29a49898082 0x180c47985389117) (w 0x2a4e2e6865c9523 0x159254ac4810939 0x159254bc5c503ae 0x49c0054a998aaa)) (q (w 0x11fc25c4a9b8242 0x2a7e4b18576953b 0x1292550c3cf0951 0x46418b4aa38236) (w 0xff42528aa5821e 0xf2c4368434954f 0x17f221ac7fd0bbe 0x19c4ce479f8f3e))) (q (q (w 0x21c625f887090db 0x129a554c0671319 0x1cac1f94aab8ffa 0x2abe4b18664955b) (w 0x5f2558c12d1539 0x222a0c9c193032a 0x129a0cac4dd09fe 0x155431844ff8236)) (q (w 0x125c01484989567 0x2ade0748136956b 0x1a3255cc36b072d 0x1d3a55dc50706da) (w 0x9e40d047418e82 0x19ac23a854e957b 0x2b0605381a0957f 0x12e2561c7a70ccd))))) (q (q (q (q (w 0xd4432f4ac58c7e 0x2b261a8865a958f 0x1272565c5610939 0x148c5604acd8786) (w 0x2b3e23f8ab49583 0x12e240fc81f026d 0x12aa568c4b7087e 0x1c241ca44ab903e)) (q (w 0x2b4e1478396903f 0x256a56ac717072d 0x12da56bc711116a 0x12d256cc4b3009a) (w 0x1c0a56dc12907b2 0x29dc1b5818b0d8a 0x4a425e4a778226 0x2b7e2e0856495bb))) (q (q (w 0x2b862e085c7078d 0x682571c0670275 0x27ba048c3610122 0x1b145614ae58e0a) (w 0xf6425e46c58316 0x191c26b815c87b3 0x2b9e313865a9587 0x196a574c3130cb5)) (q (w 0x2ba40ac4aeb869e 0x18743138ad895d3 0x2bbe0b9865a95db 0x5fa4c7c98f0cbd) (w 0x26ba578c1b50692 0x93c2ea49af8b82 0x2bd628d888495e7 0x1dea57bc66f10dd)))) (q (q (q (w 0x195a3bdc11d112a 0x105c44ac4970c4e 0x46c4f74af9882a 0x164e2c9897895f7) (w 0x1c424bcc24d0ba9 0xa443014afd9146 0x18063c1860095ff 0x1992515c7051455)) (q (w 0x4241744b0186da 0x2c1642186689607 0x2c1e2398083018d 0x16ba584c35710d5) (w 0x121425b4b0b841e 0x218e43182f6961b 0x21aa587c44d0a9d 0x190c17b4b118cd6))) (q (q (w 0x2c560a8831e9627 0x12d425b83dd14d1 0x20c0be4a698c7e 0x2c6613785f4962f) (w 0x184a154c29d0551 0x197c45e85ed0542 0x104c26483fc9637 0x1a263208688963b)) (q (w 0x2c7e1b983770d7d 0x914590c02b03b5 0x9840f94b238ac6 0x1cfa0f9c5750af2) (w 0x139442045798aaa 0xd44336865e9083 0x8c445e8364964b 0x120c07d838a86cb)))))) (q (q (q (q (q (w 0x2bd62428af4964f 0x2004594c11b05d1 0x93418882309657 0x892596c65b0cae) (w 0x73e03781cf0556 0x15e2597c5cf0ad1 0x141c25245798b52 0x1c143d488169663)) (q (w 0x1c3441889529667 0x58e0b18136966b 0x2cde03583cf0fed 0x279259cc45f114d) (w 0x226a4f2c065051e 0x13f4252489b822a 0x25c610389709677 0x4f259ec5070cc5))) (q (q (w 0x23142524b3f80ca 0x2d060eb8902918b 0x2a7e40b85d9153d 0x25ca5a1c41b0789) (w 0x13f44b049738792 0x2d1e2308538968b 0x12f24e9c1fd13a5 0x11041f04b498212)) (q (w 0x2d3639f85871697 0x2d3e20f824f0ba5 0x127222ec4e308b9 0xa7c4af4b518c4e) (w 0x2d5621c855296a7 0x13e25abc3710729 0x19044b84b598816 0x2d6e164898292e3)))) (q (q (q (w 0x186a5aec02b0789 0x21f25afc5c708de 0x107c5794b6186a2 0x2d863368b6095e7) (w 0x2c5a558c6431561 0x16ac4e94b178366 0x1cd6201873493a7 0x10d23d0c61d0f41)) (q (w 0x16ac58d44358a2a 0x1cc00280749637 0xafc11582c080e7 0x11f41ff847a80eb) (w 0x162430f858c857f 0x11ee2418a508583 0xff221ac4510869 0x219223ec4db09c6))) (q (q (w 0x189c565458981ce 0xd5c32d865f141a 0xac53d458d8202 0x283432f8627093a) (w 0x2196080835710e6 0x197c528cb4f0309 0x2d8e3228872969f 0x129a5b2c41b0cbd)) (q (w 0x15325b3c3cf021e 0x208409b4b698982 0x2db6375829896d7 0x15da5b7c30b05cd) (w 0xf3c2ba4b7184b6 0x2dd608d813896e7 0x2dde2e483550cbd 0x129a5bcc10f0949))))) (q (q (q (q (w 0x40c5324b7b879e 0x2df611a81cc94cb 0x9e42f783df00a1 0x20fe41f84a896ff) (w 0x4745c0c5170949 0x2d565aa854c9707 0x125a5c2c46f0a9d 0x8e42df4b87897e)) (q (w 0x25825c4c5fd0c06 0x1c241c948439086 0x13c25a470986da 0x10c25a404b8096) (w 0x48c5344b8b807e 0x198a091c0070a42 0x4545c04b8d8a22 0x45428984a49703))) (q (q (w 0x144428a86be8a27 0x2e462358404971f 0x173432b4b9388e2 0x18ac24e4b958eba) (w 0x2e6608a813a972f 0x2e6e29b840b0a69 0x7d25cec44f0d7d 0x1d525cfc6870d9e)) (q (w 0x1d565ac86dd8dba 0xd60c580350319 0xf442f488dd0ef1 0x10be3f38899085e) (w 0x155410085a90b0d 0x1de652987a88bd3 0x180a499c3711266 0x46c5b54b5988be)))) (q (q (q (w 0x2e8e18b83fc9743 0xe541cc83631489 0x190c09284b6974b 0x18a432b4ba7890e) (w 0x93c12681849753 0x36c26a815c9757 0x1b6c3a984f4975b 0x93412183aa89eb)) (q (w 0x2ec608a8b6a975f 0x2ece115822f06b5 0x18fc10183dd0b15 0xba442e87e4976b) (w 0xebc5d1485d86d6 0x2ee6081849c976f 0x2eee312862d063d 0x25fa5dec8b50f45))) (q (q (w 0x2d742b2497f83c6 0x78c2c74b5d8ac6 0x2f0632085e8977f 0x16125e1c04307c1) (w 0x2b725e2c587009e 0x20c440b4add87ba 0x2f263598138978f 0x2ada5e5c5bd0d7d)) (q (w 0xf3c1f64ab78d62 0x262e035898a979b 0x15925e7c0290789 0x2c842b14bd1837e) (w 0x46c3c74bd38aca 0xa4069800a8f1f 0x141c55d84a897ab 0x2e1e23f8b8697af))))))))) (q (q (q (q (q (q (q (q (w 0x2f66191832b0dc9 0x292a5edc7fd0fcd 0xccc35f4bdd80d6 0x4543fa4bdf864e) (w 0x2f8e035821897c3 0xe625f2c5dd0d7d 0x2b5c1cb42d185a2 0x117c4214ad78522)) (q (w 0x1d443344be78a0e 0x2fa6283811b06da 0x2dea56bc1eb15ad 0x1a1c3674beb8ffa) (w 0x15cc45641f383e6 0xdb45f4850717ae 0x6fc1694bd78236 0x2fbe1e3849697db))) (q (q (w 0x1dca5f8c3cf0b25 0x1d243f347318e62 0x2cf62838b3d0f46 0xe625f9c50f1085) (w 0x16dc35f484b9096 0x20345cc4bf58b72 0x5941cc4bf7872e 0xf3c44e896097f3)) (q (w 0x236e46d88d0913b 0x7ac40b8bbd12b5 0x27325dec29106da 0x117c1cc88590e2e) (w 0x2fee02483e2939b 0x76a5fec9ad0dbd 0xd844d94bff804e 0x142c2f186629803)))) (q (q (q (w 0xf3c28884a29807 0x70c1438218980b 0x119e3a18466980f 0x120c16581211275) (w 0xfd420785388e87 0x164375493b88ae 0x1992375c29900c2 0x177c3014c0986ce)) (q (w 0x303603583f49817 0x14e2551c7fd1545 0x1a5c3664c0f89c6 0xd9c3714c1183ea) (w 0xd9c5c74c1386de 0x305e3378ac6982b 0x15ea498c0ff1261 0x78c1764c1983c6))) (q (q (w 0x307601281849837 0x97612e82650aed 0x892132c23d0c09 0x1ff45984c1f83c2) (w 0x30863438c129663 0x23d2611c66b10e5 0xd5c41648f58cd6 0x86412a81f6905b)) (q (w 0x19410c4c25842a 0x2c263358b08984f 0x85a614c22703ed 0x6625bec21516fa) (w 0xa543024c2b8292 0xcac0e582d2985b 0x21d413882f68397 0x19bc32d83ab0c3a))))) (q (q (q (q (w 0xedc1e58ba2985f 0x30ce31682f69863 0x27ca61ac20b0b15 0x5c10c49f3801e) (w 0x282c6174c37801e 0x30be1b986669417 0x199a61cc09900a1 0x98c04b4c3b8616)) (q (w 0xc845f689a8987b 0x30c25f6c5c110d6 0x5a21d7c3af07a2 0x18942b1407b80f6) (w 0x30fe2d385629863 0x30fa620c1670729 0xa443024c3f8aaa 0x31161b486e29887))) (q (q (w 0x17f2623c5d915fd 0x1f401644118822 0xc8c19586e29893 0x313604f80bc9897) (w 0x313e15082ad0461 0x204628c1490461 0x314e45e818502fe 0x31561c483870461)) (q (w 0x197a62bcbab0cb9 0x16a42c24c59848a 0xdf61be823098b7 0x8c22eec5dd0c05) (w 0xff24c2c8bd130a 0x277c5cd8aa5084a 0x109628380ef0a6e 0x2eda1bec38106f9)))) (q (q (q (w 0x3bc18b4381876e 0x1e5c2f44bb781ca 0xb022f4c6410af2 0x11a42a74c5d8c12) (w 0x23841184c5f8cd6 0x17842ff48e198aa 0x315445e8c5698c3 0x189431682f70712)) (q (w 0x1e5c1c48abc98af 0x30c255ec73f0b0e 0x30c654685ad0b82 0xeaa631c40b07d9) (w 0x4840054c6594ba 0x31a63cb858698cf 0x180a635c0eb0f61 0x109425148f391e6))) (q (q (w 0x10964618849094a 0x31b63a5877116e5 0x1f1a637c1d11205 0x17b42c34c7185f6) (w 0x1a3e34784fe98e7 0x2da432285231155 0x1f8c1ab8c230cd6 0x148c62f48ab8352)) (q (w 0x308e2f7861696d3 0x2aee2838abb0949 0x1b44e04c758236 0x10d41e58aac9383) (w 0x31e63358a8c98ef 0x68263dc5cd0461 0x2d0c2b2426b84d6 0x1c5c3c44c7d8ace)))))) (q (q (q (q (q (w 0x2f265e4874e98ff 0x159c2b280291685 0x270615589c09687 0x7825e5c5bb1795) (w 0x9f443641e1800a 0x320e63f83969903 0x4ea642c2c10fbd 0x19c14a88fb91f6)) (q (w 0x1f7c2eb8c5a990f 0x316e5bd85fd0792 0x1e0c461844d07da 0x16d40d4854b0e5e) (w 0x1eec27e87010e06 0x20d441982e90cba 0xb8431186290c5a 0x123447a83570fc2))) (q (q (w 0x74c08d80df18d6 0x322624584a10982 0xba438186b11029 0x1f8c644811b1917) (w 0x316c27f4c898fb2 0x152c3c188c3089a 0x1c0438185b50352 0xba432e87bb09fa)) (q (w 0x18a431688351066 0xd5c3f082e10c46 0x46c06f8c6b11ea 0x122c25084c103a6) (w 0x4e41f284fe906b 0x1d1435888c3091e 0x20d417486fd0e06 0x1f643f1811b1912)))) (q (q (q (w 0xa141cb43e586da 0x18d455d83e48dfb 0x1f3c3e6811b1396 0x4ea1f2cc7105fe) (w 0x14541c048359322 0x23d639783f28703 0x31ca1f2c3e50f8d 0x189432382310fd6)) (q (w 0x1d063a08b7a9323 0x31821f2c63d07c9 0x16409c4abb850a 0x2e8e1e88ba298b7) (w 0x15da630c5090a69 0x31b43f34577955e 0x31b60f182ea955f 0x2ab61e78aab1559))) (q (q (w 0x1012644c4650a71 0xa545fc4c8d88d2 0xe2417b4c8f80ce 0x324e23785529923) (w 0x5f20b2c1650729 0x172c2024c958296 0x181264cc65d192f 0x141c3ec4c9b8f06)) (q (w 0x1eea64ec7cf0cde 0xf842c74c9f8a2e 0x31161b18c449943 0x2da463c846f0421) (w 0x21e61b888789947 0x31e430d8647189d 0x328e2d685c11946 0x2ec2652c29d10e9))))) (q (q (q (q (w 0x32a63dd8ca78a2e 0x18b41648c730461 0x32ae3208c5505ee 0x11a4656c46f0809) (w 0x1d5e63c87570c8a 0x1e464e988bd0f21 0x4da4cec2951339 0x123429849d3822a)) (q (w 0x1b4e3698218891b 0x26524c6c0691319 0x1e0c5ac4caf88c2 0x2f265e484a49963) (w 0x2822516ca2d0271 0x11744ef805708a6 0x3bc09d888b0a6e 0x1ff43af874f0d66))) (q (q (w 0x8c2229c507094a 0xd2c590445d9306 0x222e2b18565069e 0x2d724efc0a50461) (w 0x15542e085a716c2 0x2d7631e87c69643 0x1f82659c9470f99 0x123a65ac7db0b3e)) (q (w 0xbfc3e04cb78022 0x1e341d54cb98b4a 0x32f65f387d89977 0x1f6265fcc690b15) (w 0x330663581b508a6 0x114a661c5071065 0xbe43e6811b0c9a 0x331e1518874998b)))) (q (q (q (w 0x190417b820708b9 0x330e08d8cc288bb 0xeaa664c83918c9 0x1bcc1694ca5994a) (w 0x263c5aa84048de7 0x330466287d9131f 0x1f7c5b18b210fc2 0x19345e487ff18d6)) (q (w 0xd2c250848b0982 0x15323ffc11b00d6 0x145c28387d91076 0x18e43ed87ff09fa) (w 0x2d74250848b0982 0x2c864d78a5c8fff 0x1ffe5ae87ff13b5 0x1ffc3e082ff16b9))) (q (q (w 0x1d7c2468c0c8fff 0x2f243a587fd0e5e 0x276c035811b094a 0xf92246c45f0b4a) (w 0x1f6424687c11972 0x19b43378c9d0fc2 0xf963e78b5d0ffe 0x8c222ecc5508b9)) (q (w 0x291c32f848d8b92 0x1d2e32d86250c8e 0xf823ffc2a712bd 0x2da41608cab024e) (w 0x257e45e81a9040e 0x18625e4cb5b0461 0x315417b827504d2 0x8fc2b24cb98462))))))) (q (q (q (q (q (q (w 0x191432e423f97a6 0x191c52382309983 0x17b44af4cc58c4a 0xe024afc8bd06b2) (w 0xebc25384a30232 0xebe62a81a08703 0x14da54cc5a71531 0x194517445588aa)) (q (w 0x333612986be9997 0x2f2263dc64718f5 0x2f2632e85cd18aa 0x2f4a667c5cb0cad) (w 0x4ea5e9c6570c4a 0x166c0fb405780ae 0x304c11d82130432 0xe64343836f0d9e))) (q (q (w 0x1b5c08c8131072e 0x39407784530e2a 0xa4432684250f1e 0x2982229c50707ca) (w 0x105c3ae4cd180d6 0x196c63d865e99a7 0x334c32b4c7b917a 0x335622f8cd099a7)) (q (w 0x2fe2648c2071921 0x82c1f04bf980d6 0x335e2fa85870b0a 0x240e2e68c591205) (w 0x15a262ccb931505 0x177c4ba4cd9848a 0x312a21ac451086a 0x2cac3544975850a)))) (q (q (q (w 0x30dc46b882e99b7 0x176c5f248d7801e 0x30de3208c9097cb 0xc7c06d84d50911) (w 0x328206dc2c90d12 0x135605380a504f2 0x2b3a344c02513d1 0x19ac5af49e9897e)) (q (w 0x291e3208a46959f 0x13524c6c5a51319 0x17b45bf44d584e6 0x2dc60f78b7096bf) (w 0x315a5bfc45118ed 0x16ac3c84c578c3e 0x16362c688648f23 0x2702432c59516e5))) (q (q (w 0x9d45af49c1834a 0x2f2645e8bc896bf 0x2dd24e6c5991399 0x16743ee4b7580d6) (w 0x141c5d047dd8b4a 0x197c323848c9743 0x31de45e848d8cb6 0x18943238c6f0461)) (q (w 0x19c09e4bc99792 0x8043208abc98df 0x187431482f6957b 0x67405386829923) (w 0x19742e588290342 0x2f240fc83891922 0xc8419687b10352 0x315406d82308d07))))) (q (q (q (q (w 0x30dc5a088b3198a 0x2f2616185550c82 0x22aa650c7df0b4e 0x10cc3e048ab8c9a) (w 0x1f9c0848ca099bb 0x328624584a1094a 0x16745b3838107e1 0x2f221c0c06b079e)) (q (w 0x2a640ec85a71536 0x328428883810fbe 0x1abc3dd87fd0e5e 0x1f0466e8ca70d52) (w 0x1f345ae848b0942 0xbec31c87db0b82 0xe5a1c0c7cd16ba 0x266447046399826))) (q (q (w 0x78c43148e198aa 0x255c084871510c7 0x33741488b6b0d62 0x1f7c32082fb0f82) (w 0x2e3a4ccc2c3113a 0x198411d8aff08b2 0xe5c1cc836706de 0x1ac451787830e2a)) (q (w 0xa4403585a50d5e 0x266417d87c119ba 0x1f845ae87cd07ca 0xdb4645423b8702) (w 0x8ee11d83e50236 0x1aa21c0cad50e65 0x7ac44646958d2a 0x23ee03288fa9333)))) (q (q (q (w 0x9fc1438c3b0451 0x84a56ac397072a 0xbdc34381e3148a 0x84e08481310232) (w 0x61447181a50f59 0x2f26252874f0d66 0x1b7c3ef8597180d 0x46410988dd0c82)) (q (w 0x1f6c1238bc90262 0x84e0df87c101be 0x14d4552844f08f9 0x1acc3af813b0a6e) (w 0x1ac650874f0ffa 0x1f343dd82c30426 0xdb41b8836706de 0x1f844f88ad506c2))) (q (q (w 0x1c5436b87a706ae 0x39421287c708a6 0x31ac07780f101d6 0x1f0411d80df0c9a) (w 0x1f641f2838f0a0e 0x84e0d4854e81d7 0x2202123c46b0a9d 0x9ac0cd44258bc2)) (q (w 0x6a4414854e8337 0x29c54d81a084d7 0x1eec0d48c551052 0x172c20283051136) (w 0x2d8c506865f03b2 0x1f1c115838f06ae 0x31ac0788c7b07ca 0x272c075823b01be)))))) (q (q (q (q (q (w 0x2b5627e889c88a7 0xdc41cb87470949 0x1f7a3a3c1150a2e 0x315461b81a115aa) (w 0x1f3256ac2c31536 0x1b444008ad515f6 0x2c1188219014a 0x51c0a4806b0b4a)) (q (w 0x1d1c3dd81a902fe 0x27c40df81d703b2 0x8ec06f8c6b06ae 0x19bc3e782911396) (w 0x114c33587e10f82 0x1f7a075cb5d01d6 0x28ac53e4453902e 0x1f32515c36d0bca))) (q (q (w 0x3ac1f282fb18ea 0x1b9253ecb5d0fb2 0x2e4256ac28d050a 0x321c2a587ad0832) (w 0x5fc0c2814b0982 0x13f445581a90fc2 0xdb44a388330f76 0x31ac3e683570236)) (q (w 0x37c24584a105f6 0x29f41f280eb0476 0x2c8c54c40eb96ba 0x55426c423b8aaa) (w 0xbdc1b0866887cb 0x162c160862d0bae 0x226425283c90212 0x141c32087fd1062)))) (q (q (q (w 0x19ac2e08b1a8833 0x22cc4f382309067 0x279e312865a9157 0x1f6a53ecc5505ed) (w 0x2c8e3e38b1b8c76 0x1f0a472c83111c9 0x1f1a3e1c7d10c76 0x109437147d18c76)) (q (w 0x43c5b544259826 0xc8c19584249723 0x24e624189389793 0x2c425e4c9751791) (w 0x8ee2d385c10476 0xc1a61dc46b0a95 0x23cc29b4c8b871e 0x328607c894491e7))) (q (q (w 0x4f4359876b10ed 0x337e3f6813690ef 0x184c38583bd109d 0x17042618563047e) (w 0x1f8458d85550b4e 0x1f1c07587d30942 0x33543e0423f8a5a 0x335211fc23f0a0e)) (q (w 0x19b43f087c1193a 0x8fe64587cf047e 0x8ee3e3823b1635 0x2602663ccc70755) (w 0x1e341d082070eee 0x1aa4418866f198e 0x16d44d447778706 0x28bc30283ad037e))))) (q (q (q (q (w 0x1ac1498463131a 0x2eb431849818b4a 0x67c09082ef1586 0x1e3427e809f0342) (w 0x331c3bb8351067e 0x190441d87bb0706 0x2e043e787d90cde 0x1aa43fe89810f5a)) (q (w 0x155435787830e5e 0x1f643e7866f1636 0x1f1c11d87e119ba 0x1f3411f87d90f82) (w 0x27c3c6423b9916 0xbbe1038230847f 0x1dde1ca8975072d 0x3fc0c249759826))) (q (q (w 0x2cec2a5498180fa 0x2b0e05081a0931b 0x10e40624b818a46 0x15a25d6c0a10342) (w 0x1262645c5cb077a 0x1d342514ce1820a 0x15e45e083c90bae 0x8ec31d85070fb6)) (q (w 0x1aa2251c7c70fb2 0x128c3e6474d9662 0x2b3c23482108947 0x93415688670cae) (w 0x804320874b1956 0x1cfc61b87968423 0x196c4f386290b0e 0x2af2433c2010c82)))) (q (q (q (w 0x1f6c2aa8c8b1052 0x1f4c169863b037e 0x3ac08a87bb0212 0x1841468c209663) (w 0x1c3c09e8399072a 0x308637b887b0d62 0x18942aa84710eb9 0x338e0d68abd0a9e)) (q (w 0x4640878c211661 0x1f8464787ad035a 0xc84598c1150f76 0x1f1c3e7821110ce) (w 0x84608a87bb0212 0x844610c5a91635 0x1d5c58d42118f8e 0x1904250874b12be))) (q (q (w 0x13f45b547578f8e 0xc8464787ad19c6 0x2d32433c7e110ce 0x30524afc2010c82) (w 0x72c0b18b6b1576 0x1aac357887b0f06 0x16d4203859f026e 0x195c3ae87db0642)) (q (w 0x257c312855513ce 0x1d5c3f08867024e 0x8443e787c70942 0x1d2c1908b568397) (w 0x11642fe42118c82 0x2e3c3c18bf50eaf 0xa3428885150cc2 0x2dac357836f06ce)))))))) (q (q (q (q (q (q (q (w 0x1d7609b8163121a 0x329c3dd8c210395 0x315c4af41cb8f8e 0x219e100800501fe) (w 0xa542318c9b0d5d 0x16d44e087ad18de 0x189431687e908ba 0x307a486c32d0f62)) (q (w 0xf6c3cb8b190456 0x24342c3873f1312 0x24f42cf88670016 0x1a0c3d887db0352) (w 0x1f1c1008641065a 0x2d4c66b46838fc2 0xbdc5c0853f0c5a 0x27040368c5511c2))) (q (q (w 0x190449e88670016 0x14fe0d6866b0402 0x128408486831661 0x3ac3e3866b0fa6) (w 0x155452887e890cf 0x6a44af80ff0c4a 0x1a0c3d881271536 0x2af2341c7c7065a)) (q (w 0xd8427e82f70c5a 0x804320816316d6 0x1f8464787ad035a 0xf8416041638cd6) (w 0x150c1ff8b530bea 0x155432e8ab50ba6 0x73c03786250c56 0x58c0938a9b12be)))) (q (q (q (w 0x1a0c64787ad035a 0x1f4c10084a110ce 0x58e075866b0fc2 0x14fc5d985e91635) (w 0x1f4c64787ad0942 0xc843e3866b0fc2 0x73e07587cf02c6 0x15543ed859f0eb9)) (q (w 0x73c084812712be 0x1f3c25081630642 0x1aba0b1c66b0fc2 0x19c23181cf91ea) (w 0x945a8453f98de 0x3fc52881850cba 0x30840b146838352 0x1f340e58ca90f8e))) (q (q (w 0x1f320b1c23b0946 0x58e11d816305fa 0x245a0e5c28d1825 0x2cb211dc55503aa) (w 0x5dc24e44a38c4a 0x9e41a381990836 0x18bc4098ba90e7e 0x22f462a8c370c5a)) (q (w 0x5de10081a906b2 0x2cb42518c690f41 0xc9452c434786c2 0xe540e583988947) (w 0xff42db87568397 0xcdc37145b7971a 0x10541e343298652 0x72c1138c4a866f))))) (q (q (q (q (w 0x1d5e343873f92ea 0x58a3aec0f9124d 0x27bc3e747a1902a 0x46c3d086a91002) (w 0x8d41cc47a182c6 0x2a8a433c32b05a6 0x16a411248f58a0e 0x1fac31d81bf0fb6)) (q (w 0xc841a7833f05a6 0x10140a9819e921b 0x17c427e85551176 0x9ec00584a50fb6) (w 0x874036806f0c76 0x1e34486809f0446 0x249e33782b5198e 0x153c160843b08f1))) (q (q (w 0xf2465185551176 0x209425387db09fa 0x2434111821d0c76 0x249c3d68ca50742) (w 0xd840f187bb1076 0x1ff459482eb1706 0x1aac354887b1002 0x14b41c7811b102a)) (q (w 0x2e843ec48258cde 0x1f1c0b187a1104a 0x20964fc81368f43 0x58c3d082e30605) (w 0x1e861e484fe82c7 0x163a45dc90317a5 0x31dc3d7490d8be2 0xb02493c20103fa)))) (q (q (q (w 0x183c30482251786 0x183e2d5854f18be 0x17ac2028c4f159d 0x189432386450b0e) (w 0xf8249ec5ab0c3a 0x317462f860f03c2 0x17a20f0c5ab0a9e 0x5da307c7af1766)) (q (w 0x1eec2d4823b1536 0x13455e41778f9a 0x16a42aa857912be 0x161c22084048477) (w 0x12743f583bd0b16 0x187431386470c8a 0x2a3a3d7c5a90aaa 0x17b46558619024e))) (q (q (w 0x1e4463b83590542 0x80432085ab0e96 0x183c3d7865a8e97 0x183e2d485551206) (w 0x240c3d781770cb5 0x1f6c30785a90aaa 0x58c06f80e90c76 0x8942408aca82ef)) (q (w 0x11041378989080a 0x15e45e085e912be 0x17a62d485550c82 0x5dc2f4889b0f91) (w 0x195c66783450fd6 0x240c30787af0cb6 0x18ec3ed85550b52 0x58c07480df0942)))))) (q (q (q (q (q (w 0x2da441381e082ef 0x171c32d83590352 0x12843dc893d0cae 0x78444d87ce83c3) (w 0x5dc49387b11066 0x1da20bbc16301d2 0x1f620f0c4a10986 0x6b455f417782ee)) (q (w 0x2ea43058812868b 0x182e1de84048bd3 0x3ac3e98177060d 0x10642d481e082ef) (w 0x1f84465852d0402 0x10620f0c5070f9a 0x8443dd44198402 0x1c343d887cf0e96))) (q (q (w 0x7842d583010832 0x58c07480df0942 0x6945a7417782ee 0x1f4c0bb830683c3) (w 0x4643ab417781d6 0x2e8a108c0e301da 0x10661fa83f30762 0x22432e83c716a1)) (q (w 0x26143418a51030a 0x3162307c1a9117a 0x23840cf8a9b0296 0x8ac0d4809f053e) (w 0x84409d46838712 0x106439987170d66 0x1a0c3d6846300ce 0x8ec3ed860f0b3e)))) (q (q (q (w 0x145c28a87bb0352 0x3b425084fd0a22 0x3a43d887e101c6 0x182c24f421181be) (w 0x257c1ed853d0a3a 0x15542d485790476 0x1ec425081a91636 0x1fd211dc0df01d2)) (q (w 0x1cfa20cc05907a2 0x45420c8687166a 0x1f84108823b0f76 0x38c07687cd0f9e) (w 0xc1c0bb867902c6 0x1f62108c0eb0fa6 0x8460bb82110cd6 0x161c45e86070cb9))) (q (q (w 0x8ee313862b18e6 0x1ec411d84c30931 0x14b425086410402 0x3a406f87cd0b56) (w 0x3ac3e9852d0cf2 0x26cc1b7842e8477 0x141c2278aa7171a 0x84411d8306885f)) (q (w 0x1eba0bbc16302ee 0x6d432d8b4f0b9a 0xdf46634211982e 0xd440c28bab0ff2) (w 0x8ec0da84c28477 0x196c313849d0932 0x1f4c3d88351158e 0x37c07584a10f9a))))) (q (q (q (q (w 0x8ee0bb816301d2 0x22922bcc71b0775 0x117c2d284c3129a 0x58c06f84a10262) (w 0x1f043ec80eb0fa6 0x2532307c7e105fa 0x1ac2d2882f0986 0x1f0430788890e56)) (q (w 0x32743ec87e105fa 0x19bc33687cd0fa6 0x12840bb838f0476 0x5de0b180df01d6) (w 0x106202bc11900ad 0x5dc3e3423b8232 0x191424088b882ef 0x183e646826a8833))) (q (q (w 0xc060bb82e30601 0x8461a8866f0421 0x23145cf80330275 0x23d43548cc306ee) (w 0x8443ec85070236 0x3ac3e9856d041e 0xb8c06f87b10606 0x3b407481770602)) (q (w 0x3072019c16301c6 0x12642618a7b036a 0x21ac32d8627093a 0x1f4c3d88351158e) (w 0x128407480330cda 0xc040b180df01d6 0x58e1b08b2a8067 0x862019c0330f8d)))) (q (q (q (w 0x10bc29b417785a2 0x141c46a88491276 0xb4647a88ca8423 0xa4419883250849) (w 0xd9c52241cb8396 0x1eca180c399072a 0x1b640bb44258236 0x144425241778e2e)) (q (w 0x1a0e0d28c52885f 0x2e6c29b89dd140d 0x12a401b88d88e97 0x235a02dc3d100b6) (w 0x214a3b4c5a50032 0x244a3c8c45f0522 0xbdc32d86570592 0x112402842c99922))) (q (q (w 0x2fa3d7c3db0b1e 0x1b943be47b38132 0x191c2e48cc88efb 0x1eec3dcc65b0cbe) (w 0x204e24084988fd7 0x2ec2413c481092d 0x2f6c395483381d2 0x22265ed875e90a7)) (q (w 0x4f445ccbdb0d51 0x1ee60d387b8918b 0x4745948ab70e05 0x232e03387ac823b) (w 0x29da46bc00714f5 0xde408e40cd819a 0x73e0e7813c823b 0x3a4379c6f30279))))))) (q (q (q (q (q (q (w 0x24b41f948d9865a 0x30c4322860a9207 0x1c2c6564913951a 0x249e1d1855316aa) (w 0x185a496c627092d 0x11a462f893d888a 0x15a45ff849c929b 0x1e3452e8c2292bf)) (q (w 0x1ac5cc4975867e 0xde466d8cdc9383 0xe3c41d87ea93f3 0x281e6488a548fd7) (w 0x145c08a88211381 0x315454d8a069043 0x12363c6848c940f 0x2fba3bdc5170ef5))) (q (q (w 0xf3c3474a55956a 0x3540ae4a5983d6 0x163a547c1a1033e 0x2a8e2f8820907b6) (w 0x161a553c0d10209 0x60a55bc3ab1632 0x1aa45cc4a35946a 0x2c7c1744abb9656)) (q (w 0x23660e388d8957b 0x171c565c62714a9 0x249e493865f0cb6 0x334c58cc3a30aa5) (w 0x2c645b24b298cb6 0x189c52a849715f2 0x24b2493c9271652 0x2c6632f865b0ab6)))) (q (q (q (w 0x22563058c971129 0x1f743df85990f79 0xb043fe87a08f7b 0x200c09d81e30d52) (w 0x2ddc45547a18236 0x1f7628b8be08f7f 0x1ee2594c59d14b1 0xa9c00e47b986a2)) (q (w 0x94c2514b2b8456 0x1b845bb88ab174a 0x14d45cd844f09be 0x13ac29c4b2d8a6e) (w 0x9fc1cb4b3188ae 0x2d360848c36966b 0x7259ac36f1669 0x222a5a7c0c30496))) (q (q (w 0x1704546886b0c4a 0x26a416f849c9117 0x2d4e15382309353 0xba2496c92d0cb5) (w 0xa346224b8386c2 0x6125ccc399072a 0x13e2539c5fb14e6 0xee441746dd8dba)) (q (w 0x294432e406380c6 0x26f602f89bc94a3 0x285a02fc05f1245 0x27c59549239062) (w 0x20b6080882c942f 0x2cae19882870731 0xca5d0c07d078d 0x15542d84ba385f2))))) (q (q (q (q (w 0x16d40df85690ad6 0x26543028219075a 0x1c6a4cac29300d2 0x13ac504471b8cf6) (w 0xdec3344ba589be 0x128c1b486fc86f7 0x128c5cc43699732 0xfb400883ba8dfb)) (q (w 0x38c18b401187e6 0x10542b143ed81da 0xf3c4774415882e 0x2ea60d2882c91df) (w 0x2dca5e0ccd912bd 0x6b42a74b738bb2 0x2f6e2c484a297a7 0xc1a5f0c12705ed))) (q (q (w 0x641f84307859e 0x4dc2c486fc97df 0xf3c5b381f297ff 0x19fc2c4891483e7) (w 0x309a60ac6cd0d9e 0x11140cf4c1f8526 0x78c1b0858f0892 0xb1417582e902ba)) (q (w 0x1126311862d058e 0x189c2e98b650939 0x2bdc32f82498492 0x174e337834b141e) (w 0x9c45518385156d 0x162448a86869547 0x2ade20d865c922b 0x1efa5f0c20b17c1)))) (q (q (q (w 0x24543714c21845e 0x15862b082e09847 0x309e0ec83c30ad1 0x2272618c66d0f9d) (w 0x30c43ef87e1193a 0x1ff43b681f2989f 0x14dc02c80610ebe 0x1ba20f9c3cf1152)) (q (w 0x1ba614c86858d0a 0x2a941fe84df108d 0x1fd4423c8c501ce 0x141c454844f08ae) (w 0x1f043d8859700d6 0x16341e787d90fb6 0x211c3d848c59646 0x115c23087ad1752))) (q (q (w 0x1eec3fa88a9089e 0x165c2838b3700d6 0x2c8c3ec87db0f82 0x2314627838f079e) (w 0x23162278430908f 0x1afa423c8470fbd 0x8140054ba986ce 0x12745dc8a0701f6)) (q (w 0xeb42268cb90c42 0x42442988ef142a 0x2ddc61085970fea 0x1f743dd82c30f7e) (w 0x2192429c3cf00d6 0x1c5c3b683970cc2 0x246a432c7330e56 0x1b841fe84a3154a)))))) (q (q (q (q (q (w 0x219447783b10772 0x14441a287ad051e 0x1eec42984fd0a2a 0x1f3417c87cf0fba) (w 0x1efc129806b14b2 0x16343d885af108e 0x1f043ed85971646 0x2c3a1dcc7df079e)) (q (w 0x1eec3d68a15035a 0x1f7443684fd10ca 0xbe43e78291113a 0x1f840358a590f9a) (w 0x1f7c2cb83cf0772 0x2c8c42387db0f82 0x1b8460986648773 0x2e3422c84510b72))) (q (q (w 0x1dfc3d28aff0bfe 0x17645f8876d0ee2 0x1f3c3de87e10522 0x19ac3ed87c10fbe) (w 0xee642383b90cde 0x165e03486d30a6d 0x1f34035811b1045 0x1b4e3e0850705f2)) (q (w 0x226421883e7180d 0x113c3fe8831116a 0x14dc5cd870d0e22 0x94c3b38b2d13ba) (w 0x1ec428385a30f7e 0x17b43df43e78b1a 0x1dc608a88228ecf 0x1efa3a6c74d0275)))) (q (q (q (w 0x1eec3a68109186e 0x1f34161806b0ee2 0x1b4c3e7850707ce 0xee459187c10fb6) (w 0x50426f84cc87cf 0x18c62188dd17ea 0x228c3c186df00b6 0x178419883250ffa)) (q (w 0x1e443af87630eca 0x141c22f853711e6 0x16e2d18291086a 0x16c3d8858d0fa1) (w 0x1f3202dc7e10fb6 0x14dc3af82f911ea 0x1f3c3f0845f00c7 0x1f4428387c100b6))) (q (q (w 0x16e3ec83e70fb6 0x117c28380630cf1 0x16c59187d90fc2 0xa3c230859680c7) (w 0x1ac08a874c8283 0x5021f3c1a50f76 0x29cc1f387ad01ea 0x1f6c2d1810106ae)) (q (w 0x239207ac5070f82 0x14dc454875f0796 0x1d7a0a0c5070b46 0x128c1ca43e791ca) (w 0x9fc46244cd966a 0x301c598853713ba 0x20c445a88490432 0x168c38687110e2a))))) (q (q (q (q (w 0x1b8460984cc8b2f 0x113c22b83e713ba 0x50659585070282 0x1ff441881c90421) (w 0x168c38687150b2e 0x43c0a0806b0a0e 0x3d43d8806b0e9a 0x1f043ed83b90ada)) (q (w 0x19b46188b1b0f8e 0x1f6402d80630bf2 0xd8460d834680b7 0x200441888ab175e) (w 0x1eec41d86a91546 0x1f3408d89f916ea 0xcc3e087cf05f2 0x18e32d861d13ce))) (q (q (w 0x2a6c61b87af19ad 0x329c18287bb0416 0x18744c48063071e 0x2c32f865b13ce) (w 0x3ec08182db05aa 0xcc29684a101be 0x196c12489f080c7 0x7da07ac5d30cbe)) (q (w 0x4ec4ad8119182a 0x38438888b50d5a 0x22cc5fc839904a6 0xa4417180f50642) (w 0x18c2e987cf060a 0x16cc3f0805b0ada 0x16343d887c100d6 0x268a031c3b90066)))) (q (q (q (w 0x1c5427e8399068a 0x42409d86b11046 0xc1403582c3186e 0xcc3e787bf0f82) (w 0x3154306827a81eb 0x187466284d5040e 0x197c32d89e7060a 0x20843dd80f50642)) (q (w 0x2ddc3b387c10942 0x16c1dc80330f7e 0x32cc3f540f580c6 0xcc07a834b05f2) (w 0x16c29683b900c6 0x4ec5a687ba80c7 0xe6438886ad1042 0xb0c03583211166))) (q (q (w 0x2a6c08189f081eb 0x254c10c87bb037e 0x1aa435788310daa 0x1f3c3e081090276) (w 0x1c54431895a8283 0xa4435786b10daa 0xe5c33081ca83ef 0x20c438987890b6e)) (q (w 0x86436886d50db2 0x2a944f88589037e 0x26f409d80df0232 0x3d40a081f719ba) (w 0xb0c32085a316fe 0x1f3c148806b060a 0x270207ac0330f82 0x6a40a087bb03ee)))))))))) (q (q (q (q (w 0x3d43d8882d06ae 0xb0c32087db0b46 0x1f3c148806b060a 0x19bc3e0866b0fc2) (w 0xee4019805b00c6 0x18e0d9854e80b7 0x3d635981770279 0xe0c0d0823f0845)) (q (w 0x72e2f589a48283 0x21a2108c60b170d 0x30ea11fc2910b36 0x16945ac42498a46) (w 0xd1e1b58bf685ab 0x354189817302b1 0x64632d81738322 0x1004201870b08f1))) (q (q (w 0x31e44e543e78fa6 0x100420183e708f2 0x15340d685490c8a 0x12d400483e287cf) (w 0x196c189817302b2 0x15345778af482e7 0x64458644cd8c8a 0x191420181730c7e)) (q (w 0x133457a83e70a9a 0x196a0b9c0eb0fae 0xc4c40d41918746 0x1914240849909b2) (w 0x1534322865b0fa6 0xbda0b9c17307ce 0x1914574404f809e 0xdf4510823087cf)))) (q (q (w 0x12f41f18aeb099b 0x2406a815701b2 0x100c0d781b507ce 0x1214322864315ea) (w 0x197a26ac66f0a36 0x13342e48597869e 0x55c06c84bd07c6 0x11e41f3800901aa)) (w 0x121432184010806 0x1ab 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25389360799403214108672004),(8,812186592599971418776158175302),(14,515044718053547161499015979150),(25,139103724535895),(26,10551960982613777399815),(29,129659876868988179732037639),(37,999917878961823879),(39,74356280566225577106915463),(43,153937466695687),(45,1139536064345866327),(47,153935184994309),(49,9445746397715199402129),(57,11275468937),(58,1080969475564830864),(61,47193029724323313617874886896212115460),(72,8191075032088661450767),(84,113260906021007),(101,1026920227353051177),(102,3468280650071825096723),(106,2854839788057763014953602450961042229593071760),(107,981902380739747991),(109,5071174397523272421231499501068471),(117,16979255381),(122,130870057188814055807459336),(142,391843407708020765),(143,25993897505195122300600324),(145,8523409190731656716435),(151,609133602681357536392912289938),(154,3837283093786159906824),(160,42540427911501233245348448159417942161),(177,227061969641527),(178,292768064666238984),(185,9445872500154973249752),(187,1072087508490764745174706987016),(200,1153060609606557857),(201,8227964015537009361036),(202,563003285842878486),(205,549703412597462412191520178318),(229,74357830281905344760897734),(231,468418346409426952),(240,5192923328738667769889108981350545),(244,14631419981),(249,257522661590305910379017322536),(251,695796657768600068369876000809),(264,8449622215536330580174),(265,9445746397715199418525),(276,37478951172067865758367772),(285,6308945927),(287,34156213174254879589802025),(291,9445746397715132317841),(292,8302007724499002450065),(302,1612345848116011055),(303,170427993677839),(306,111225344837124888237309997),(307,128452426897000134244352014),(309,9445746390018349588637),(312,9445602263833211363488),(325,1441187618913361937),(340,106115355779241),(351,131956429430928),(352,1071984270166769830),(356,42540427923871566583874687742927667350),(360,508960090515759159),(362,13577312605487772336169),(370,15680200863405396230152),(375,1040433780786299047),(384,1819630175680692265),(387,12886278197),(395,224851335888900),(397,1108009767241474203),(404,1819487788119474205),(411,125358352932996),(413,106115557138606),(414,106115557081245),(418,9335137992517187002513),(419,3210026233041032306696),(422,2941257),(431,1135011022027219100),(434,1139540459775164573),(436,14906410425564845760541),(442,210013029621791),(445,1720435537103675423),(446,106115691372716),(448,180874025353264),(453,7748447747163028619411),(471,67102135271650004401569934),(476,9335088454569949462615),(490,812187197062890234389511913540),(492,74357129229057803783684231),(498,9224371956382669693087),(502,224853684822022),(510,224306412503116),(520,111225344864159681416372293),(522,1044961022799651021),(524,9335052420825128099997),(529,77380144655278989489987729),(530,100066162040855),(534,13209454081026391023695),(535,188022595969046),(536,945814603091556729632995000364),(537,18790817812),(538,508963938336628784),(548,3456929962904943368284155977807455041161191446),(553,210022156869694),(554,1585320401457242129),(558,5071174386037333283627667467509910),(563,33853465129440271045066768),(573,118761551470739),(574,1837521980522930254),(582,1153060609002578094),(589,972895731307806868),(593,1819489987679600669),(597,423386198426435604),(600,14966907031),(602,999917878962077846),(605,1540284404713701407),(614,609136321915770822685046964374),(618,76472860111864993446027425),(634,29017651170518961356374044),(639,188022327394359),(641,1585320401323122719),(646,1585320400517718047),(649,188022595969055),(665,34088551628808),(671,508963937195294737),(680,77380144799408473029337248),(684,9445602263833278414911),(688,71637304308265030409142420),(699,495453140528119846),(700,14315123807345938309124),(708,222653050953734),(710,1153060607123431581),(713,1612350795918647366),(715,1153060608667033773),(720,125351909728297),(735,37480722248671019093557292),(750,111225344837137533896097839),(756,633901773564607953290590052518),(765,68916630976868551216070813),(768,15680241429891399680048),(773,1031444175731146949),(775,77380144799409571802374301),(776,77380587593335931865440464),(796,1819630175680593964),(812,77380587633869974691815598),(829,213856219611140),(830,170427993604127),(831,216055242866692),(832,89464348038150891455676424),(833,9334836215053907296401),(834,167679415926828),(835,222652312633348),(836,108313439338637),(837,1724931989905834064),(838,23019110462),(839,3837386685926659776550),(840,3514653),(841,11843318661460032880688),(842,154485075001366),(843,216057927548972),(844,3318029),(846,3318031),(848,3481873),(849,3547409),(850,2064485),(851,227053312335894),(854,3449113),(856,3514649),(857,3547417),(858,3318043),(859,3350811),(861,3416349),(863,3320765255823988736044),(864,3547421),(865,1589888880256524296),(866,423372451913875478),(867,3547423),(874,3481897),(876,3547433),(877,213861052039244),(878,37480131907821365579317276),(879,217707194990636),(880,222657145061452),(881,222105241501740),(882,224854020571180),(883,3252549),(884,33852062992223840661471248),(885,277313379838514095941117673481),(887,167681563672652),(889,270245117116448776),(890,3449141),(892,3547445),(893,2548009),(894,122113314206227216470491165),(895,3449143),(898,3547447),(900,292766964819296278),(907,3547457),(908,3252551),(909,178671847522308),(910,3318085),(911,3318087),(913,14462706768234515324934),(914,3318109),(915,508966136084504593),(916,15053002578593220976646),(918,3023177),(919,3481929),(920,1616849446199934984),(922,557135889458790364289495687303),(923,192970331111500),(924,217709342736460),(925,537330359618613447502993694854),(926,8560329705973257527462),(927,1819630178901958709),(928,463918594536169494),(929,959367336615452819),(930,3416405),(931,47833118277663),(932,3449175),(933,1783618972995534877),(936,210560637919254),(938,307037240588872628475169177628),(939,96718234826094106380386308),(941,1441187618913329169),(942,7859159740101816459411),(948,4169401036213244305413),(950,3383655),(951,3449191),(955,14906410425564845817909),(956,210560839303228),(957,47833453879327),(958,33854018585804027250196524),(961,3481969),(962,9445818456959444779215),(965,10957874945921974403120),(966,139101174472878),(967,47833118335024),(968,4169401061503622676521),(970,3121473),(971,131957435981998),(975,14130714927699797540944),(976,71939646596699983966560264),(981,869283249304879120),(985,62870046294216368882516103),(988,9445872508949119623325),(990,131956831748201),(991,1153060609002479790),(993,125358554120276),(1006,47833453682696),(1010,1441187618913443871),(1011,188023401332823),(1012,139105000063037),(1014,2892057),(1015,436900847075622920),(1016,210013029589023),(1017,972894631594729629),(1018,423386198426435592),(1019,436896997308620808),(1020,108313439240333),(1021,194071185047614),(1022,3383639),(1023,72845455265533977341075592),(1024,3383607),(1025,279253416017051656),(1026,154485544902678),(1027,34088551628820),(1028,170980568129567),(1029,3416445),(1030,2629913),(1031,170427993677865),(1032,131401304367238),(1033,120411020501140),(1034,153937466810388),(1035,210014305050686),(1036,609138438753494290992357253159),(1038,65892360838755939798630540),(1039,292768064666525718),(1042,35737819070484),(1043,120411020501188),(1044,123710025072799),(1045,138003206545556),(1047,12101573076292473487368),(1048,3383679),(1049,423386197285658653),(1050,468418346275225608),(1051,140754468921580),(1052,106115691282591),(1053,88517129011230),(1054,2629929),(1055,1589822351347335190),(1056,563010433071169621),(1057,508963389252026448),(1058,21542715454),(1060,3514721),(1061,3579091739246523285552),(1062,176478126587984),(1063,1085498917339742412),(1064,53331683164191),(1066,210013029670967),(1067,12987016795678822875185),(1068,508963387104280624),(1069,60477502111792),(1070,292766964819157014),(1071,35737819283494),(1072,175926222970928),(1075,11807303351597028188180),(1077,1153060609002873020),(1079,1153060609606557877),(1080,123709488275604),(1081,1153060609606459549),(1082,1153060605445677230),(1083,436896997979619336),(1084,14093821435703147896863),(1085,3416373),(1086,1153060609002676412),(1087,414377899525832712),(1088,495447640419844144),(1089,13577871053491706593360),(1090,1139532766213980314),(1091,140754468921532),(1092,194070715285591),(1093,77380587593332633128935592),(1094,35738154885158),(1095,175926223011895),(1096,972894630655074437),(1097,170428664832038),(1098,77380587539281740146843854),(1099,9076816018191838306482),(1101,5839003679),(1102,62129319952471),(1103,175926222913567),(1104,227055460081734),(1105,3449161),(1106,3837359668177857445896),(1107,3837359667078345834504),(1108,3837359668177857462280),(1109,1153060604975890604),(1110,51681207705638),(1111,31131979875570177766735876),(1112,76171182117838041390874820),(1113,139100905971886),(1114,3449129),(1115,3023145),(1116,154488296685655),(1117,633901773380113489857359544488),(1118,139100905914525),(1119,23690199102),(1120,53331683188767),(1121,3514711),(1123,9335160511064878760114),(1124,53330005245983),(1125,1179657),(1126,194068164886588),(1127,3579091739246523301948),(1128,193521630584924),(1129,1441214007527940127),(1130,3514697),(1131,130307430326419),(1132,3726535066004918345736),(1133,508960090380992520),(1134,218254266122244),(1135,1477236207812902953),(1136,549700692145356836058130727057),(1137,153934379532305),(1139,508960088904769556),(1140,1477242806694625321),(1141,3837359667078345818120),(1142,12101573076292473503812),(1143,12101532543345400250409),(1144,103915996954781),(1145,34156213156237184156172336),(1146,227055661408311),(1147,71333560125763489279221905),(1148,22078980104),(1149,2398355979150169391121),(1150,154487894016080),(1151,436899746758688776),(1152,122609976574111),(1153,468418346409443336),(1154,19931512840),(1155,436895897662758920),(1156,154487222747158),(1157,153935319212039),(1158,74357461319989076585472166),(1159,292768063860949012),(1160,563003285842878534),(1161,77380587593330982787858601),(1162,1824111782659244038),(1163,8560320698775009263749),(1164,21542125576),(1166,18790817814),(1167,226505905635415),(1168,1130533811484336284),(1169,227072774250575),(1170,1333121018595975206),(1171,77380587534781988810170561),(1172,62870636653085369849487502),(1173,3579091736498750930966),(1174,9445872495206566756540),(1175,72845455256526777146785932),(1176,1031443076219117701),(1177,53330676514847),(1178,8191210140627843006487),(1179,9224480046622218576019),(1180,64381867651527906635710611),(1181,12987985065750416695304),(1182,77380144848951916751347888),(1183,176478126571600),(1184,125358553333813),(1185,594278926303732231058777817224),(1186,118761551200403),(1187,5838921759),(1188,8080520668986331078804),(1189,9076811516241478590614),(1190,633901773564598942792666185888),(1191,13614165527149926465544),(1192,1441220604597764125),(1194,19931496456),(1195,508933148923707412),(1196,1333122667527872550),(1197,1333127615330197542),(1198,12101573076290661130248),(1199,4787215711311954991283089710612648),(1200,210014305050718),(1201,3137895),(1202,105565935476894),(1203,74357239914028594649227462),(1204,972895730301067411),(1205,118209782145156),(1206,6936754985170774499476),(1207,4095641104608263618604),(1208,8781695141208258961583),(1209,9076766473643772076103),(1210,633901773564598933446817489085),(1211,210012559826975),(1212,1135039063399170237),(1213,13577312604388730921008),(1214,9445746396066469306528),(1215,9076870067985173766183),(1216,7859159740101682143365),(1217,75564874335441879278280861),(1218,76470978332270053733671060),(1219,9445872513900143747260),(1221,1477288986652835881),(1222,103371459584775843195052054),(1223,77380587521267341637157024),(1224,626473529050466816413817733289),(1225,1736829),(1226,500950148459636122885829694159596789506065),(1227,10603913271),(1228,463906499774046249),(1229,9298023808193663434908),(1230,4169428079253095849992),(1231,9076816013242291151026),(1232,6936718953624775065733),(1235,1130533264211607716),(1236,5192923327529778956380658074099893),(1237,106115355779217),(1238,218256749289476),(1239,9445872508951535780027),(1240,1867901),(1241,210013231210558),(1242,118208171532420),(1243,25635987503),(1244,9261373529272213880982),(1245,20804198431),(1246,153934379589637),(1247,74356907868128919067811990),(1248,153937466695711),(1249,1441214007528095785),(1250,1139531116677685405),(1251,7932901679850289528979),(1252,968373436358566035),(1253,1867861),(1254,4169428084750654341168),(1255,1788082989398564895),(1256,53332622934078),(1257,153937466613780),(1258,21543182344),(1259,53332421550142),(1260,170428463505427),(1261,12953493558),(1262,193520556793885),(1263,837764099362381959),(1264,1585320401255964703),(1265,153937332396051),(1266,292768063391170577),(1267,140754468757692),(1268,123709488275589),(1269,18791702536),(1270,153935319130120),(1271,170428664832022),(1272,7084396500551491420308),(1273,10920940888539839766533),(1274,1720435537305067551),(1275,227053513662486),(1277,77378373745322217581052063),(1278,222657614962764),(1279,1139542110049312935),(1280,1396146124343336982),(1281,108210667240147475707183151),(1282,153937332477957),(1284,307037240588845604124800106500),(1285,5192923324203904683272233825861782),(1286,9445872479811256221844),(1287,9445872482560035291284),(1288,217709812637772),(1289,118211795779732),(1291,596749970605233053198351302801),(1292,175930249584699),(1293,25389360799404313821626372),(1294,108312969494662),(1295,1477237858892283921),(1297,238048428613670),(1298,815249400095285269),(1299,118211795386437),(1300,10920940921525859852293),(1301,463922443028193327),(1302,31433842382078812067364872),(1303,3837138962656104972296),(1304,118211794739221),(1305,51681409089596),(1306,4422043195277604745055464609431692),(1307,968391031027835037),(1308,74356870862035935812698271),(1309,72845418376549429549342860),(1310,8892371093253319286929),(1311,76471568700152851159310493),(1312,23689609224),(1313,423374103261962269),(1314,1819489987478298665),(1315,8892375605650314944687),(1316,238052656554043),(1317,31434469665959508711882760),(1318,85770296107069),(1319,8191327264458147291268),(1320,626473226597592412882832957588),(1321,238048629997628),(1322,1026939476592181452),(1323,1736805),(1325,1585335794821480477),(1326,132504104681649),(1327,64987621585689412278812680),(1328,436900846270316552),(1329,29058588703),(1330,117110136283270),(1331,495449289687171103),(1332,8523395679932774531204),(1333,2941209),(1334,7564011834922329342097),(1335,72845455265533977341075596),(1336,53198639737299335484866695),(1338,963857187447693335),(1339,423374102791970842),(1340,9076798002144061571143),(1341,130307430326404),(1342,74355690216365974753632406),(1343,767553956336860882960239443972),(1344,1612345848116158543),(1345,7674638256168252850309),(1346,131407277514886),(1347,138555311210687),(1348,193520556818449),(1349,1139548160853377249),(1350,1153060609606951141),(1351,549711270910478344857154977934),(1352,34156213156237184021954608),(1353,1139548160047677613),(1354,120410819035284),(1355,8892375604550803300525),(1356,1085497268072390820),(1357,100615985488004),(1358,9076770979996407218326),(1359,508963939410231334),(1360,1540287703718486038),(1362,224855966539780),(1363,810733704968315012),(1364,1477242807164370961),(1365,227054990180374),(1366,3837386685927330594824),(1367,495453140528382039),(1368,7969961830873688367239),(1369,9224480049372071608498),(1370,118761551708293),(1371,1139548158437138620),(1372,1441187618577842207),(1373,391847256132935688),(1374,93695071785389584827121686),(1375,9335137992517187010705),(1376,68009715161149554038136982),(1377,67103020796430335752716433),(1378,8523368657784919343254),(1379,1153060608667033757),(1380,1153060609606557853),(1381,1130528865292820684),(1382,1031441426750275717),(1383,9335137996365679403184),(1384,9076770979996205965462),(1385,1441187619047546897),(1386,1842034374364053553),(1387,4169428067158266929193),(1388,9076798002144061571207),(1389,8191327264457945768071),(1390,74357461301979076927676551),(1391,9335137996365948010660),(1392,1139543212782297220),(1393,18790662161),(1394,238048629940246),(1395,140754468626620),(1396,77380587633824342945783954),(1398,1130525566757953671),(1400,8301904127413720400020),(1401,138554573168781),(1402,1139534415481462938),(1403,1139548159779283125),(1404,9445872495206566863053),(1405,170430141308983),(1406,2695489),(1407,111225344864159681416273961),(1408,210014103412791),(1409,170434436251703),(1410,495449291633590334),(1411,72845344589573134576918664),(1412,9335137994716411764893),(1413,128108541542441),(1414,9076798003793396162710),(1416,1139543212245655740),(1417,7932955736241568268438),(1418,75564874335441879278280851),(1419,8301958157414907936913),(1420,77380587557302185970278588),(1421,1867829),(1422,1837528577726980174),(1423,3320765255824324354092),(1424,77380587593330981445533873),(1426,1139543212715155613),(1427,959366236768223379),(1428,56630687752233),(1429,1441187617906696221),(1431,8449626711987856973988),(1432,193520556679197),(1433,170981642264638),(1434,175926222905385),(1435,463924093771915295),(1436,4169432588352093732872),(1437,188031454339094),(1438,60480052535383),(1439,153934379515921),(1440,9335097462319832539309),(1441,8560320698774942154901),(1442,210021687107687),(1443,193520556802065),(1444,9076798001593970114583),(1445,131406002446470),(1447,515044718533180521813973803150),(1448,138003005079700),(1449,1085469776657350801),(1450,1153045214162182304),(1451,175926223011871),(1452,13577312605488242499632),(1453,75564874335441879613825181),(1454,1474645),(1455,72846599139315178533879943),(1456,1139543210634780829),(1457,1153060607526084765),(1458,1153060606586691772),(1459,188023401275411),(1460,9335137992516180377759),(1461,51682885156884),(1462,2271751207637107473949635981131780),(1463,1396149423549374502),(1464,13208337187765825708079),(1465,1612350795985772631),(1466,1261055728110870548),(1468,188022797295635),(1469,188023401275414),(1470,6004316231099598000573751083728900),(1471,508963938336628744),(1472,68009715161141307633746065),(1473,170437120548886),(1474,9445818456959444689056),(1475,123709488275652),(1476,61147003104704681136616215439278194764),(1477,999917878961578119),(1479,3505273228957730586668),(1480,51682885140499),(1481,123709689569425),(1482,9445872513900076433581),(1483,124808865546388),(1484,14906410425564845801527),(1485,193520556818509),(1486,29319771904421380357472300),(1487,30829305680793252013326340),(1488,8412634140247971733645),(1489,1139537712271253591),(1490,307038449625345657357708869636),(1491,999917878961954963),(1492,27203708975713965157236780),(1493,1067448230181314708),(1494,512564606734553706001419346056),(1496,51682885230612),(1497,864795044384989340),(1498,8560329705974398263431),(1499,224855832305670),(1500,959382182505652357),(1501,1022421581635739802),(1502,508963387104223273),(1503,9076870067985174806567),(1504,4787215711311954991283090314657960),(1505,117661570228361),(1506,9076870068535266394247),(1507,227056735281214),(1508,14905478169996619653173),(1509,37783101318059662709833774),(1510,12101532543345400348740),(1511,116561924366485),(1512,1062977070778040357),(1513,9445746397715199418513),(1514,108312298430598),(1515,463924093772111927),(1516,1842007985816510510),(1517,2398351474450225078278),(1518,3837215535395447840806),(1519,37782252628212986168188974),(1520,74357461157846294518292615),(1521,1333122667527872548),(1522,34156250045217882449068076),(1523,62129319977047),(1524,495449291163705399),(1525,227056064061462),(1526,762648444787387580319506276372),(1527,12101532525199028715525),(1528,1612350795918647383),(1529,508963389251911711),(1532,292766964349476884),(1533,126457663250575),(1534,2140070035821533782020),(1535,6491064353745087077183190567403526),(1536,210019539492955),(1537,210013633912911),(1538,188023401308247),(1539,89464348029149190027550728),(1540,210014103412795),(1541,13577312602188096856112),(1542,1477237857751433257),(1543,1585320400853270605),(1544,30829748429675369062522886),(1545,222105711403052),(1547,1139540463197888669),(1548,13208620918393929523270),(1550,7268863929742976516229),(1551,10920981455571303825425),(1552,1153060609002528949),(1553,84626947402526366598578182),(1554,6004321182859828938078344638955526),(1555,8707894651364685815941),(1556,10847144912193042309126),(1557,57430876234641815261855886),(1558,111225344855152482161532945),(1559,210013029621815),(1560,141304224686144),(1561,9076820505846399418518),(1562,74357498236005667501957255),(1563,8523220018653901873302),(1564,59847953106111429574983815),(1566,9961593115210722435078),(1567,1085497268072390852),(1568,11806335077677747380245),(1570,1819489987813892140),(1571,111225344837137533896237097),(1572,59243416400319521383055493),(1573,1819489987679658030),(1574,53199193144132843315757192),(1576,783720903834050715),(1578,105015642783903),(1581,153933104447495),(1583,9335137992517187395744),(1584,1585320401323089951),(1585,12101532537847171039300),(1586,77380144655278989490208928),(1587,824246153117745284),(1589,10469679125),(1590,170435509936150),(1591,18790645777),(1592,12282306612),(1593,74357830281905344559308966),(1594,53332152950839),(1595,1153060609002422429),(1596,1139548160853319905),(1597,1153060608197116061),(1598,8560320698774942154884),(1599,3023169),(1600,797199263364472849),(1601,202864257908784),(1602,1071984267951915110),(1603,508942496181698577),(1604,1585329197751697425),(1605,9335083949870810767524),(1607,508942496047464465),(1608,1130507972356915350),(1609,9445818456959042035872),(1610,8080394567646874599564),(1611,1139541013222342862),(1612,9335178527112588542140),(1615,10603978839),(1616,118761551274131),(1621,596757225156310956348273844374),(1623,12101532540045590077457),(1624,15680241429891131383856),(1626,16107995241),(1627,12544200348018799616005),(1629,77380587377136757714043040),(1630,123152886456407),(1631,74357793388417197140197542),(1632,139104060399804),(1634,626473529050466816413817823404),(1635,77380587377136758519234705),(1637,3837138962656104972305),(1638,6456765792650860642348),(1639,1153060609606852813),(1640,436900846270488596),(1642,508960090515382292),(1647,23689609236),(1648,65289853518020263967604868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694931,get4 s2694931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55c06c84cd07c5 0x282a06cc4030012 0xdf406c81590626 0x190c20084af172a) (w 0x153c06a8abf0c8a 0x146c3378af502e6 0x12f40928ae881ab 0x190c57a864501aa)) (q (w 0x356337851b090a 0x36604f89ab1975 0x2a440885e91625 0x1241f180d908f2) (w 0xe0c09581a1097a 0x190c200840302aa 0x2b2406a40a9890a 0x153c57a86450152))) (q (q (w 0x2a626a851b0cde 0x35633786450321 0x2ab2054c0a90fad 0x11e406c8157926a) (w 0x145c2a787bb089a 0x16743f0889d09fa 0x1f7c1dc8a8d00d6 0x1004201839b0fa6)) (q (w 0x3ac32d833f01aa 0x19bc322886f0066 0x1f02054c20f0152 0x2a605480d585fa) (w 0xcc3e383b91281 0x55a06cc2fd05f2 0x153c3dd844d087a 0x227403584fd0a2e)))) (q (q (q (w 0xdf43de87df0fc2 0x196c32b834f192e 0xbe401980d5151a 0x19bc17e80a901b2) (w 0x182c4a685b081b3 0x19544af88bb0742 0x189417e80a9069e 0x55e313866f05f2)) (q (w 0x331c1d58c810f59 0x17343ef87e106fa 0xcc0ab865f1622 0x3643e9866f05f2) (w 0x36417c87c281b3 0x36417c80330772 0x2e8c3ef40d985fa 0x145c03387f5079e))) (q (q (w 0x14b41c7883b022a 0x36606c81b70f5a 0x1f140abc63b0fa9 0x12fc4f48ce082b3) (w 0x12fc49342fd88fe 0xbe43e181590cde 0x147c44a415981b2 0x11fc25f89e9149e)) (q (w 0x1f4c33780a90fae 0x185a054c0d902b2 0xbe45ae40d98882 0xbbc2c740a98152) (w 0x3ac3eb41598aaa 0x1012189c7d305df 0x18f43e9434f886e 0x5ce28d81728707))))) (q (q (q (q (w 0x195c1dcc61d1371 0x3bc65b813c87cf 0x1d843a2876b0d66 0x13562cc8bcc899b) (w 0x3e09d800f026d 0x16de1618a9b05ed 0x197a2e9c36d103d 0xcfc58a45e98cf2)) (q (w 0x8bc15e460d8c8e 0x182c24b46d3845a 0x1d362d589908e17 0xff23b3ca650931) (w 0x404438477189ba 0xb2c09280dc8f4b 0x18bc25942cb890e 0x118c4ca44b38c46))) (q (q (w 0x1ef619689328f5f 0x1aa23e1c4611151 0x3a409b87c597d6 0x1f562e08a988fa3) (w 0x14623f5c40f18c5 0x172c2b445198e6e 0x7c41e9857a8e6f 0x1cc623187309023)) (q (w 0xf8a40dc4fd14f1 0x320c5ac4821886e 0xa441c088e89047 0x211e4fe8c12905b) (w 0xa5a429cbc70e19 0xdcc33242978d0a 0x218e14a83988d0b 0xba2432c12b11c1)))) (q (q (q (w 0x1d4433346ff8dfe 0x15a4122896c8ccf 0x147c56c42459756 0x21a628d8ad88ea3) (w 0xf5c31884d70809 0x169c4bc486d8aaa 0x309c17c89f10ace 0x155417d83c303b2)) (q (w 0xb64490856885f7 0x189c2408c989133 0x1f4c16e82d9093a 0xc6a45dc0eb0066) (w 0x1f8a462cb270906 0x246e07588e58c6a 0x5642f8860b1175 0x190432386450462))) (q (q (w 0x162c2ae865c9177 0x22ec49b800b0416 0xb640eb81d90aaa 0x22ee0e983050c82) (w 0xb922dbcc550b6d 0x1f8403586af0522 0xb962c885a71382 0x16dc490c89b0f75)) (q (w 0x19040ec800b0416 0x250603587dc926b 0x226e3e7889b0fad 0xe6438886ad1239) (w 0x30a40e6494d8522 0x19ec34386c90d9e 0xdc00b811b021e 0x256410c813d0276)))))) (q (q (q (q (q (w 0x5e14885a500d6 0x19fa0e6c625156d 0x974501495381c6 0x194c3ca89c284bb) (w 0x245437e4795866a 0x241410c46fd821a 0x115c2748538920b 0x72e1eb81ca92bf)) (q (w 0x2f2448c02b1121 0x158a4b6c0c7087a 0x149458649898b86 0xa442d288229323) (w 0x118449f875a932b 0x1414227892a927f 0x7c434a813a9257 0x1ac34041f180b2))) (q (q (w 0x16401b813a8d03 0x18fc1eb8966806f 0x102620483ba92cf 0x2c32493c66f124d) (w 0x149430549a38a36 0x1a2420f856a934b 0x1fb448e49b9811e 0xef424f49f18a6e)) (q (w 0x280e63f85fe93f3 0x281e148837110b5 0x31ba505ca3b0bed 0x20d247ec46111fa) (w 0x26d45344a158212 0x28ee00281049443 0x1e5252cc7871105 0x4ac4a544ef89de)))) (q (q (q (w 0xd342bd47958c86 0x18121a6c59d11d2 0x192a2bdc5a50512 0x181618d863109ae) (w 0x29a6152878d1641 0x30fa0e5c63f0395 0x14e2539c60b0b86 0x27ac24e4a7999be)) (q (w 0x4ac32184bc93d7 0x18402c88dc9547 0x2c4009813c956f 0x1b9c008401380ba) (w 0x1974303865a80bb 0x143c1b886688163 0x29a63368a68957f 0xa8c0d5809f169d))) (q (q (w 0x2bae287853695d3 0x72a246c66d0919 0x69443241cb8b4e 0x142c227853090cb) (w 0x2bbe1bc8b048a63 0x2742562c3dd1589 0x22a257ac50f06f2 0x12e425b83c909fa)) (q (w 0x274628789d08973 0x143c29a4b0d86da 0x2c563388c92961f 0x1d2a51dc0091475) (w 0x54c4e34b219422 0x2c8e1e18a12938f 0x14322a5c1b30a95 0x9dc2fa450d889e))))) (q (q (q (q (w 0x9420e83c4965b 0x21e44b18592969b 0x21e607689528b27 0x6944d5837f1855) (w 0x85c2eb8bbe92a7 0x28e24b1c29115fe 0x12d431783c91832 0x108257fc12b096e)) (q (w 0x237203fc3bf00fe 0x13da5acc10b0222 0xe2a1fcc4fb07f2 0x75c63e42f585ea) (w 0x9dc17b44f78aaa 0x1904103897109f7 0x15545a5873c96bb 0x31f25a5c4870012))) (q (q (w 0x1c2aa80db05b2 0x36e24384830c4e 0x36c1788b4b0b0d 0xf8206dc5550c82) (w 0xbdc22082f1824a 0xc64004873d0b0e 0x155416180db0c62 0xb745a14b4b8c82)) (q (w 0xc6c5a582f501f6 0x36e2aa864101b6 0x1f3c3e084ef0fc1 0x13da17ac7d30f62) (w 0x159412682e101f6 0x1554103823103ae 0x13be06d80070586 0xb742b285c51659)))) (q (q (q (w 0x3445ae82f70462 0x1cf422080db0586 0x19042aa84ef0b0e 0x159412682e089ef) (w 0xbc45ae4b4b83ae 0x110427b8b4b0462 0x36c277873d0b0e 0xb0c2aa86410012)) (q (w 0x8c4244899e81b7 0x2d0c2e2840305c2 0x140ec856507c2 0x22cc66280b085e3) (w 0x1341ed8b5d0bea 0x1904105873d0b0e 0x2c2aa8b410586 0x141c42044ef81b6))) (q (q (w 0x13de3eb87d30fb2 0x25c42f883e10e79 0x2d0c17088b3040e 0x1554277800503b2) (w 0x13dc3f184ef8586 0x17541a1823089ef 0x2d0c1e08b4b05c2 0x76417885670aca)) (q (w 0x16144b8820b0016 0xb0c2aa86410b0e 0x2d0c5a542f181b6 0x2106161855503ae) (w 0x158c30386090a91 0x12242678401078a 0x130427b83190c62 0x1cf4026879705ee))))))) (q (q (q (q (q (q (w 0xb0c2aa86410416 0x2c17885d701b6 0x25c6420823101b6 0x18c420284cf0a91) (w 0xc542f586070c12 0xb8427b84c10baa 0x159c2b28b430782 0x1904118897103b2)) (q (w 0xbc42eb82c30aaa 0xf82260c84109de 0x17c45ae873d009a 0xb0c2aa84c1040e) (w 0x262420242f185e2 0xc6431884810c16 0x160c1f0804d05ee 0x291c54b82310586))) (q (q (w 0x17ac32082f10aaa 0x133e0ec800a8983 0x245c00544ef8416 0x13be10584ef09ef) (w 0x155406d84c10b16 0x13da260c64105e2 0x161a27bc00b03b2 0xbc406d855509de)) (q (w 0x2d743cb44ef8c82 0x13dc105873d009a 0xbc406d82c30aaa 0xbc627784c109de) (w 0x13062aa80db09ed 0x13be32083dd1869 0x10141a185eb0ba9 0x28741e082e10aca)))) (q (q (q (w 0x160e2aa800b0052 0x225c2c184cf0acd 0x161410388410462 0x36c16186410b16) (w 0x155417884ef0982 0x31cc32a85d4899f 0x12141188631040e 0xf041708405112e)) (q (w 0x7642b385651686 0xb0c32088410016 0x155427784c101b6 0x36e17884cf07ae) (w 0x1f82178c2dd0595 0x231a260c0db0b4e 0xf0439b44cf890a 0xfc2277c1d9080a))) (q (q (w 0x1f04148806b0702 0x2f8a1c0c3ad0f9e 0x1eec148889f107a 0x31542c1c7cf0f82) (w 0xe042b481bf03ae 0xbe458985cb06c2 0x13bc0058125080a 0xb0c2aa8641099e)) (q (w 0x16041e485a90b22 0x13041eb83dd01b6 0x2cfc51288628703 0x8640df82f90f9e) (w 0x1ccc38b86b30db2 0x232c149846307e6 0xb2267c2c30f82 0x133c3d6402d81fa))))) (q (q (q (q (w 0xf242d48591099f 0x53432544ef81b6 0x121c07b838b0c62 0xb0c2aa8641024a) (w 0x1f3c41687d8829b 0x31540af8b170f82 0x9ea0afc40106c2 0x28e440e80b90176)) (q (w 0xd4c478834102be 0xf0407e802d05c2 0x20c0a6800b03b2 0xb0c32082f909de) (w 0x16042be83c90b52 0x2e620083dd01b6 0x16d405dc2f50fc5 0x7641e08569029b))) (q (q (w 0xbdc17c81250016 0x16a416185550c82 0xf7406d85810b4e 0x57e26083810172) (w 0x36c2d385a90299 0x2e626083810172 0x5360ec83c10ad1 0x2c2438a870c61)) (q (w 0x155432080b9029a 0xe0420083dd0586 0x15a205cc2f902be 0xa445fc414d92f2) (w 0x1f043e78c6b02bf 0xe2e190835305eb 0xd740be81b3099d 0xbcc25b84c50716)))) (q (q (q (w 0x24644e1417d85f2 0x1f044a687ce85e7 0xc840be82f70212 0x18c417084d709a2) (w 0x225c2428b4d0052 0x19040ec84050ad2 0x16a42c882c30aaa 0xf5c06d85810792)) (q (w 0xe0405c82f90982 0x21b4178856882fb 0x5f400583c5090e 0xf7416185550c82) (w 0x3dc05d417d8172 0x2c07e80ba85e3 0x15744bc82e105e2 0x2e417c817d0b6a))) (q (q (w 0x36c2d385a90586 0x2e63e9838107ba 0x2ee3eb80eb0175 0x3f401485690b6a) (w 0xd5c325402983b2 0xb84190831505ea 0x100c00581d90052 0x5320bec04d07c2)) (q (w 0x1eea0a6c2d906ae 0x1f5c3e087cf05ca 0x53444c42e58b52 0xf1417281bf05c2) (w 0x5f4003812101a2 0xffc20180d70c62 0xb0c2aa804d07c2 0x190406d85a70b52)))))) (q (q (q (q (q (w 0x3463e982f90172 0x2ec07b814d05c1 0xffc1e285690b6a 0x1e003800907c2) (w 0xc841708029020d 0x6a405e400985ea 0x90c12787d90f5a 0x1eec2db882d0a7e)) (q (w 0x16443e0889b0f9e 0x36c2c083c90b52 0xbdc1b082f90c82 0x12402180df01a2) (w 0x1c00480fd0016 0x160405c87d305f2 0x155416185a90c82 0x192a014c0db0b4e))) (q (q (w 0x18c418c87d701d6 0x15a41e284010912 0x34417b80fd0052 0x1f4c17c80070012) (w 0x16a432085810172 0x155416180db0b4e 0x2ee44d87ba8053 0xa4170835318aa)) (q (w 0x16a42aa80070012 0x1f4c17c80b90b4e 0x36c2c080d105ee 0xb92003c2c30c82) (w 0x1c0df81d718aa 0xb0c17c80d105ee 0x2e432080db0b02 0x1e06d85a70fc2)))) (q (q (q (w 0x315417b804d18cd 0x2616181d903ae 0xe243e089410f75 0x2e617c80ba8053) (w 0x127c0cf81ad0985 0x2c1e1814d02ba 0x9ec03a80b90242 0xf841ff84030886)) (q (w 0xbdc16d84b1009a 0xb0c2aa822f0052 0xbe42be83c90b52 0x169c2c08641000e) (w 0x48405c402981b6 0xf841ff82fb0016 0xb0c17b82db009a 0x22cc2c08641000e))) (q (q (w 0xfc203ac0db0052 0x1f04035839315fa 0x34414887c081a3 0x75c1268569075a) (w 0x1d41b083110462 0x16442aa83210052 0x130406d83c90b52 0x6fc00482e48053)) (q (w 0x36c2c0864105f2 0x1d60fb813c8013 0x2ec06f81031536 0x1f04035800905c2) (w 0xbe42d482c30052 0x130406d8641000e 0x2617c87cf0fae 0x21b4014c3bd0939))))) (q (q (q (q (w 0x2c8c0058125164e 0x241ee847f14ca 0x1e1618641000e 0x17a2004c47f0051) (w 0x56c1ac85cd05f2 0x111429381590c96 0x135c25f8009080a 0x2c9c4628969097a)) (q (w 0x1c06d85a7024a 0x1554161847f0c62 0x111459640098c82 0x82c25e858f1626) (w 0x2c8a014c641025a 0x3ec00440bb8206 0x11fc01480bb0016 0x36c2d382c30aaa))) (q (q (w 0xd541704009800e 0x81c27d402983ae 0xb0c320823102b2 0xa432540bb800e) (w 0x2c9c46284d70176 0x190449b80fb0586 0x20344e040d18aaa 0x1f843e787bb1386)) (q (w 0x101206bc7d70f82 0xbe406b41079916 0x16a400480d10242 0x1272068c0db0b4e) (w 0x34419082e10abe 0x3ec06d84830586 0x192c20185f481a3 0x309c005820b0b1e)))) (q (q (q (w 0x8b40eb82e1049a 0xb0c2aa86410456 0x34400380db0b4e 0x322c2f884048243) (w 0xa445d81590462 0x155432086450c8e 0x243eb80070586 0x1eec17d85b6824b)) (q (w 0x15fc32587470802 0x1f5c003864102b2 0x169c3f082910012 0x53606d85a90f82) (w 0xb94005820b0b6d 0xc5417081bf03b2 0x1f3c0928121029a 0x18c4068800901b6))) (q (q (w 0x48632085550586 0x130c06b81930425 0x25e45798417093e 0x41c190835d0cea) (w 0x120430582d90ad2 0x2c09382e481af 0x35c17081bf03b2 0x56405d82310be2)) (q (w 0x16a416185550c82 0x2400380db0b4e 0x5a06bc12101a2 0x254438888b50d5a) (w 0x24d417083410f62 0xb0c167856d0aae 0x1f842d487c10522 0x322a00bc0db0b4e)))))))) (q (q (q (q (q (q (q (w 0x1f3c00b87e31176 0x2400385550fae 0x2f8200bc0d701a2 0x8bc2fa41078c82) (w 0x4960eb8b2e8243 0xef409282f9002d 0x24843e740178aaa 0x2ec09380b8829b)) (q (w 0x2c105858f0242 0x169c32080170206 0x344004800701b6 0x15541de812507fe) (w 0x1f84148885a802f 0xd8417c87cf0f82 0x163c2eb85a70b52 0x1c2aa86410416))) (q (q (w 0x145c44040b981b6 0x1f843dd829106e2 0x169c2eb87d70f82 0x1c2aa858f0b52) (w 0x2e408380db0012 0x1f3c16186410416 0xd0c06b400985f2 0xbec17c82e10b9a)) (q (w 0x2c08181d9184e 0xb0c2aa80170012 0x1814165400981a2 0xd4c05d4017890e) (w 0x190400b40b98682 0xe4a00bc2c30aaa 0x175c1b085ff0c9e 0x2a068c58f05ee)))) (q (q (q (w 0x117206bc0f701fa 0xb8406e81d70c4e 0x37616180b9028e 0x1f843e98a4d05e9) (w 0x6fc17241218f9e 0x48405c80dd05c2 0x1f8c00482c3002e 0x36c2d382f90b52)) (q (w 0x82c2db8582802f 0x6fc0ec81d70016 0x169c3f085910c82 0x37617c80db0b52) (w 0xb8419080b905e9 0x1f4c161801701ba 0x16a42d387e10012 0x227a00bc2f901b6))) (q (q (w 0xc8417940b99232 0x169c3f082c305c2 0x1f0403582f90f9e 0x5c08480db0b52) (w 0x4840df89048243 0xa442c880170212 0xbe43e785a70fc2 0x36c2d487c100d6)) (q (w 0x16d45a68568802f 0xfc02285ff017e 0x1f6406b85d70366 0x117c0df87b10b1e) (w 0x25443d681e3089a 0x1ebc4ac896317c6 0x1b5439787830e2a 0x42409c86af0d62))))) (q (q (q (q (w 0x1ac3f082910aaa 0x342022c0df0f82 0x1e0c38a895903c6 0x190435786b10daa) (w 0x4f43f082910586 0x1ac00b80df008a 0x19043e087cf0fc6 0x16a42d385910aaa)) (q (w 0xbe4004800701b6 0x37c0358074800f 0x16a43e082c30c82 0xbe43e785a70fc2) (w 0x121c06e401781b6 0xd0c32382e10c62 0x190400b80290176 0x3ac3eb82c30aaa))) (q (q (w 0x5e00380090fa6 0x42409580b90f75 0xa443eb806b002e 0x1f043f087cf01d6) (w 0x36c2d485a70fa6 0x1e00382f90012 0x1f8a004c60b0ac5 0xa3c4a840178c6e)) (q (w 0xaf41368a8e808b 0x3a409e40758da6 0x3462e885968177 0x35e4de805711b9) (w 0x2e72031c47500c5 0x2e6c29a853709ba 0x376290879481b7 0x1832090c1ad1701)))) (q (q (q (w 0x1214434415986fe 0x5763218a3882b7 0x1d320bec66d0f71 0x167447741938c3a) (w 0x7de2cc8b72833f 0x2382109c61d1989 0x19b44ba422d834a 0x936336888a845f)) (q (w 0x1a0215ec3cb1255 0x166455642cb8b3a 0xb961478cca85b3 0x197a178c28f11f5) (w 0x102c3aa42f39352 0x7c608b81f085eb 0x1eba17dc4030891 0xccc1454311841e))) (q (q (w 0xc56115899a8517 0x303a18cc50f15dd 0xd5c0c2435d88ae 0xcf404081808703) (w 0x197a19ec3851072 0x1de4580438b8cd6 0x14842a6439386da 0xf8655b86de8783)) (q (w 0x102e1b8884516ad 0xfc2224c8bd0cb9 0x1d02204c3f30812 0xa54430445d86da) (w 0x256c37d82ec890f 0x122638d840885db 0x25ea05cc1150171 0x1dac49144b18b36)))))) (q (q (q (q (q (w 0x292a25bc6a90d66 0x3c45d844c1851e 0xb04024827a899f 0x1ca2024c5a70412) (w 0x1ac3f744d1976e 0x13ee193881e89df 0x67a2a6c3bf093d 0xacc5a9457d875a)) (q (w 0x16061b889d08aff 0x1c3438a88491245 0x142441f8c608b07 0x113c1e588a88b2f) (w 0x16de3b48a1a8797 0x2eda2e8c081125d 0x2adc09e813b0222 0x17d64f183fd0e72))) (q (q (w 0x17d2302c44f0a6d 0xd764f0835d0a1a 0x12a2286c66d18c9 0x16f42bd45f5822a) (w 0x181e08b8c5a8b7b 0x17f43018239052d 0xa5e2218bfa8473 0x1f1a221c66b0c21)) (q (w 0x2d44564433b8676 0x10fc2c785ae8c13 0x9dc2348c5f0c32 0xa94138850d080a) (w 0x30842e3861d0c8a 0x2bdc43589e70f7e 0x143617f834b0cbe 0x1f1a17fc2ff0f8d)))) (q (q (q (w 0x1d44202434b8696 0x169c54b45af82b6 0x12fc4be460d8aaa 0x18c629182468c23) (w 0x312325c66b0a91 0x2342327c46b0e6a 0x171c2104681919a 0x1a8c39946d388e6)) (q (w 0x1c6e562800a8df7 0x1ca607f80f90015 0x26ea39ac9ad1421 0x20044dd47379012) (w 0x2dc4133473d8d52 0xddc12f85e503de 0x99e17c87c684bf 0xbe60ce84470331))) (q (q (w 0x28d232cc6590f8d 0x135c18e849d11ae 0x9ea0c1c1830c4e 0x2a18ec2050136) (w 0x1b7226bc47b1122 0x312c18047419736 0x1fec29a4301966a 0x1d362cf8b388e8f)) (q (w 0x1d464c0875d0015 0x307a3aac9fd0e7d 0x35a3c5c2930f16 0x5dc399479596f2) (w 0x2b120bbc069195e 0xccc37247978252 0x1e2e231878a8f5f 0x12f238dc96b0e35))))) (q (q (q (q (w 0x240a3dcc3d70a4e 0x12e408489f11036 0x213444f44b980d6 0x32c3e347ef8a1e) (w 0x1fee28784ee8197 0x20262f583d70581 0x206e16380fb05c1 0x13ea40ec3351299)) (q (w 0xcd434044fb86c6 0x19fc391482d89da 0x1c8e4188b008cff 0x197241fca350309) (w 0x19142408ab305ae 0x210645f885685af 0x247a422c11b14e9 0x124c2b0485791ea))) (q (q (w 0xa444a844938c5e 0x216e19085d28ac3 0x23a384c2910e11 0x23e06280bf0482) (w 0x218205fc80515c5 0x1a6c04b42419406 0x21a62ef8b04900b 0x200a436ca110e72)) (q (w 0x70c5f148039692 0x22dc2bd41c38512 0x7d20e1c5a50386 0x179c58241f5822e) (w 0xde445f8aea8af7 0x298c3d4488b8a1e 0xf060d783c09123 0x15e239ec73d026d)))) (q (q (q (w 0x37c5cb45798db6 0x226e2dd8b1e9133 0xf96242852507c9 0x2582242c3490f8d) (w 0xdfc4c1468b8d16 0x27d21a4c349058a 0x176418c437f9122 0x2f402188208633)) (q (w 0x224614b80811252 0x284c1df8c950809 0x1f1a45bc1a500fa 0x4043e347a58f4a) (w 0x192e237864a8203 0x22ee2e0860b187d 0x5c60d181710341 0x1f1a0cdc0990335))) (q (q (w 0x3a443342c7858e 0x24a40cb833c918b 0x1f1a0cbc839055e 0xb843e342af86a6) (w 0x416167810485c3 0x1f1a07ec0fd0f8d 0x3ec3e340f781ee 0xb6e16d87c681f7)) (q (w 0x1f1a081c1030f8d 0xb0c3e342dd85ba 0xcf6167835a8587 0x1f1a162c2c50f8d) (w 0xd0c3e343418682 0x74e0e987c68687 0x1f1a0ebc1d70f8d 0xb3c18141d983b2))))))) (q (q (q (q (q (q (w 0x76e16781da8607 0x1f1a0efc2cf03bd 0xd5c3e342df85be 0xd561aa87c686a7) (w 0x1f1a1abc8730f8d 0x22cc3e3435b91e2 0xd7e167835e90e7 0x1f1a459c9db0f8d)) (q (w 0x27243e347f38fe6 0x235e51b87c6918f 0x1f1a2fdc5fb0f8d 0x283c3e3447b88f6) (w 0x23be50687c691c3 0x1f1a478c9ff0f8d 0x21bc3e348f595e2 0x23ee58487c690df))) (q (q (w 0x1f1a48ccb630f8d 0x29943e3458d8b1a 0x24865dc87c6923f 0x1f1a491c2cf1765) (w 0xb3c01949299682 0xb2616782c88067 0x2f02455c8ab0f8d 0xbcc3e3492b859e)) (q (w 0xbee17d87c685e7 0x1f1a497cc270f8d 0x1d9c3e347bf8f7e 0x24d61678aa68ecf) (w 0x1f1a17ec2cf05f9 0x13dc3e3402d805a 0x49609287c689ef 0x28ea014c0290f8d)))) (q (q (q (w 0x1c3e342cf859e 0xe061c087c6800f 0x1f1a40dc81b0f8d 0x14343e344d789ae) (w 0x183630687c68a1b 0x1f1a16bc2d70f8d 0xd243e344938926 0x85c4bf83f28693)) (q (w 0x24de03380ba8f8f 0x20ba4a0c06b11b5 0x203c5fe48f991f2 0x704173837305d6) (w 0xa1442f41c1838a 0xecc47c41ef83de 0x29fc35f80ed00c2 0x200441889d90d0a))) (q (q (w 0x2c14280850b0b32 0x2c72407c5d908be 0xe5446885fd17b2 0x203c386875f0efe) (w 0x208c582828d0a16 0xdb42ec859903de 0x19bc4c741ef88be 0xb141a082e0901f)) (q (w 0x217e574833a8683 0xe5a3d7c3270f5d 0x1e52048c0b50122 0x1c3438887fd0d5a) (w 0xe545958c12816b 0x141c3708739016a 0x2e423cac4eb09be 0x1b7c02b88dd0b12))))) (q (q (q (q (w 0x2cd44de83671826 0x160c25b83951656 0x10c202bc5070f2a 0x20c43b589dd1736) (w 0x2cac35486b3096e 0x3845c84431966a 0x2d421880d6896f 0x132428c40b5896e)) (q (w 0x6a45c2443189e2 0xd2c336886a8a33 0x27a45708b868f2b 0x2e6c39c438b8716) (w 0x253607587e291f3 0x2e1c56889a30c15 0x17ea4b0c47f097e 0xd4c0808a510c4e))) (q (q (w 0x25a614a882292c7 0xe5459a8b2b1751 0x24861e1892092e3 0x177249cc2c71271) (w 0x21143e545dd8502 0x12042024425884a 0x136026804e8903 0x1f3a027c20918e5)) (q (w 0x7ac642420984ce 0x78c34a47cb83c6 0xa041944845826e 0x25ee2e5801692eb) (w 0xb4a4bec67918f5 0x1aec43d8169002a 0x986130877c802b 0x30424bfc1d705c1)))) (q (q (q (w 0x143c1ba498194fe 0xb5e16b87d486eb 0x205a4c1c45f1609 0x11d45e947798ef2) (w 0x1f407e81849313 0x266e22885fc931f 0x2bfa470c1d911c1 0x191c1a4499f8c86)) (q (w 0xa743e587c08693 0x200417581e304f6 0x4dc40386a906c2 0x2c642e686470462) (w 0xe8c4d1c65f0cb6 0x111c222843f084a 0x2d540d782e30a3e 0x19bc4d149a98cde))) (q (q (w 0x1e34422827a9347 0x10944d1839d074a 0x12d21cec1af05c6 0x10dc1ce89e9126a) (w 0x26a42a4843d0876 0x37c3378b55036a 0x6463138190873b 0x2d541ff839d14aa)) (q (w 0x3a43d8439d8cde 0xe740c88498874b 0x20ea0c8c66f16aa 0x10941d2880706f2) (w 0xe3c29681b5035e 0xe760c884bf05c6 0x2e4c2cc88cb0269 0x2da42a787e1089a)))))) (q (q (q (q (q (w 0xf3c08e87bb1052 0x1ec408d80330fbe 0x19bc20183ff0fae 0x4d61ce8191097e) (w 0x11345c988cb05b1 0x1eec0be826b0fc2 0x46c01989470fbe 0x100c1ff81350fae)) (q (w 0x4d60c884bf0cde 0x1c0c4618aa10fad 0x331c3ef836105d2 0x111421f8585084a) (w 0x153c2ad84fd0a46 0x1fe4012846b078e 0x2eac30e8625030a 0x18245638ac906a2))) (q (q (w 0xe7409a80df074a 0xffc1718191097e 0x1f0209ac3830cde 0x195c3f087df0326) (w 0x3442cf85950b46 0x225420287db14f6 0x2e1c4f484bf02e6 0x64609a83830cde)) (q (w 0x16640c9c0330fbd 0xe760c887e10fae 0x19bc18989130499 0x16540c9424d8b22) (w 0xe7412687d70fb6 0x1f4a0c8c1350322 0x182c49540eb81d6 0x31e431286270c8a)))) (q (q (q (w 0x3ac02d85c11622 0x2c6a075c1350fae 0x3ac33783131226 0x146c20240eb826a) (w 0x185c54283e68327 0x24d457c85c7159e 0xd441528405059e 0xe2c24681730932)) (q (w 0xe0c4f4847f097e 0x3ae07581350cde 0xaa43dd883b13f5 0x191c3eb805b128e) (w 0x14b432f865b0b96 0x34633780d1071e 0x153c09c8b931195 0x227455584fd0d52))) (q (q (w 0x1f841d287df079e 0x19bc08d83a30066 0x3441a8840101d6 0x11e42a740d18fae) (w 0x22743dd84fd013e 0xe6c2f9827b023a 0x1a3c0f187e10746 0x1f0415487df079e)) (q (w 0x6443d887df1652 0xcfc56487d70066 0x1014322865b0f1a 0x3ac337813501a2) (w 0x5cc44a892681a3 0x4d433780d1097e 0xbfc3e040d18706 0x16e02d87d681d7))))) (q (q (q (q (w 0x12fc17f865f0b9a 0x19141a581af101e 0x47633780d110de 0x148c20285cb00b5) (w 0x20e41d58cc700ea 0x163440784bf023a 0x21bc322834b0cbe 0x3440d782ff0cde)) (q (w 0x34433781af0a1a 0x1d606882fe80b7 0x1ac21283790a65 0x265c02d82e30f6e) (w 0x1f4c02d80750f82 0x11ec2d7800a80b7 0x2e1c4f484bf16ca 0x21bc30e862700b6))) (q (q (w 0x3441a5866f0fa6 0x1eb41bc80be80b7 0x206205fc1130f76 0x153c4ab843b086e) (w 0x22ac28f829304e2 0x17342e584050fc2 0x279c588861d0c8a 0xd2c337886f0cbe)) (q (w 0x272c06880750f82 0x23203ac05b0f5a 0x305c20f824f11c2 0x1d406f8c6b0702) (w 0x34402d89cb0cde 0x6bc05f883a80eb 0x1d61c7852d00ea 0xffc00e80a30461)))) (q (q (q (w 0x19bc28f8246817f 0x325a03ac075036e 0x1d4437865f0c8a 0x272c068834b0cde) (w 0xbbc02d407580b6 0x1645ed405b80ea 0x4ec1ca8861136e 0x1ac438687a9102a)) (q (w 0x46c38188010e0a 0xdb403ac2e906da 0x163408d87cf0f62 0x346189805b0fae) (w 0x6b44b180750f61 0x251c64387bb0f5a 0x1f3c3f0811b06da 0x34433583130fae))) (q (q (w 0x2ccc57d407580b6 0x2622068c7e106da 0x2b8c25487ad09fa 0x1eec38186a91186) (w 0xdb44a38afb0d4e 0x46c1e780d10cd6 0x1d40ab80330fbe 0x2b2a03ac05b0f9e)) (q (w 0x346496865b16ca 0x117208ec5c70c2d 0x2ed43e041358236 0x1cf209cc5910b46) (w 0x1a1c18041578226 0x1b4005419180be 0x2f40d7c7c100de 0x22da05ec27d0522))))))))) (q (q (q (q (q (q (q (q (w 0x119c02e424781fe 0xe24589405d8e72 0x1f02126c12d040a 0x1a4260424f98e2) (w 0x43408b867a84e3 0xaa601c811e854b 0xbbe03589550595 0x2cc403089ad1641)) (q (w 0x1ac4424813d026e 0x166c22f88f285ff 0x1aba180c5d90522 0x255c09e85731962) (w 0xa442cd806b11ce 0xe063cf8664867f 0x1f021cdc4631859 0x213455c41d383a6))) (q (q (w 0xe763f0829108be 0x1eec3d884ed15e9 0x171430b43a38f9a 0x46c6368586874b) (w 0xd9c14386e487cf 0x2cd45ec83950732 0x10964c187e08807 0x101221dc5990fbd)) (q (w 0xacc128443d87ae 0x3dc0bf443f8bd2 0x2640cc40f7828e 0x1176335887c8333) (w 0x56223cc9a70cb9 0x19241f24159859a 0xf962938ada859b 0x922254c3ff14e5)))) (q (q (q (w 0x6b43184249835a 0x1262f680488983 0x2aba286c59b0bb9 0x6943a845338b2a) (w 0xf2e28283ca8a93 0x52051c0a30c9d 0x121442f401581e6 0x70e2dc81c281e7)) (q (w 0x612282c5d9140d 0xa3c0bb41838306 0xaae15587c082ef 0x1f02156c2ad0f81) (w 0xad43e0429d853a 0xade15b87c0856b 0x1f022b9c5ad0f81 0x16ac3e045998b52))) (q (q (w 0xae615c87c08b3f 0x1f02150c2a10f81 0x8843e0429f853e 0x1be03787c08443) (w 0x1f02036c06d0f81 0x87c3e042238446 0x7e60fc87c0843f 0x1f020fdc1fb0f81)) (q (w 0x80c3e041fd83fa 0x80610087c08407 0x1f020e8c1d10f81 0x86c3e041d583aa) (w 0x87610e87c08437 0x1f020ffc1ff0f81 0x83c1064225844a 0x77610781dc841b))))) (q (q (q (q (w 0x77a0edc20f03b5 0x83c03941df841e 0xc16107830480e7 0x16c22d4c20f0b65) (w 0x83c03845ab841e 0xc1e107830680e3 0xc42107c20f0605 0x137428143038bf2)) (q (w 0x140e0e985668623 0x26dc37445ad8ae6 0x16ce241849c8b63 0x177615681d10449) (w 0x18522f9c64909b1 0x191456446098ae6 0x19262f185748c63 0x193e15682a10461))) (q (q (w 0x17d2347cc3110d5 0x64a2fac7d7079e 0x3fc24e41938a3e 0xefe3e9847f077e) (w 0x1b962e183bd0ad5 0x1cf615b86710c35 0x16942e5801703a5 0x15543f085630ace)) (q (w 0xef42c884010952 0x9e413b81a28ea3 0x186c2fb80d30a7a 0xae408289350c2a) (w 0x31bc3dd87ad0106 0xb4c37b86b113a6 0x11bc1ff87cf065e 0x1f8c39e80d381be)))) (q (q (q (w 0x243128b971516 0x10840df81d503a6 0x1f8423786e50b86 0x1d443ef843b0b3a) (w 0x10041ff85910fae 0x186a082c3bd170e 0x68e15b86710ae6 0x9de3128657002d)) (q (w 0x257229ec66f002d 0x9da337c7ad1196 0x10041ff80090a7a 0x232c398473d883e) (w 0x9da398c1f70f5a 0x87c2b44277883e 0x1cf420f83bd04ee 0x25ec210421f8a7a))) (q (q (w 0x1f3213bc3bd08e2 0x14f608d841f81aa 0x1cc216cc7df05b2 0x68a398c7df079e) (w 0x3aa0d1c46f0b86 0x87e1de8421043e 0x100410f8b930e61 0xef45c387d7020a)) (q (w 0xb6210fc1a30fc2 0xb663d688cb08c6 0x2c24180fb0939 0x9dc063806f00da) (w 0x2bcc16c81b7056a 0x1f8410f84170b96 0xef45c387d70346 0x1f7c59488b28347)))))) (q (q (q (q (q (w 0x1f344bd8266843f 0x1f5c3ef81a31652 0x307a13bc3bd170e 0x1ccc2b586d9037e) (w 0x1eb42fc866f0b56 0x8c0ed826685b3 0x5d45dd8c648047 0x8404581b502f6)) (q (w 0xdf40118569172e 0x29ac2ba40218ce2 0x1ec413385d7126e 0x8415880890c2e) (w 0x1f8423786710842 0xf3c08287ad05b2 0x1f7c0d18b290f9a 0x9dc1de8b870fae))) (q (q (w 0xbdc1af820c8043 0x99c49a83ab059e 0x18b45cb86710576 0x15ac2b485ab0c3e) (w 0x87a011c1b70152 0x2141be802303b6 0x11c403f84210106 0x2ca43e682770042)) (q (w 0xef45c387d70346 0x226451740218fbe 0x1f842d582910012 0x1ac1de840107fe) (w 0x1384540805c8047 0x1cbc19a816f07e6 0x1abc3f186bb0eda 0x4f422e86ab0d52)))) (q (q (q (w 0x14b420380df05be 0x2262fc806b079e 0xfcc270842700b9 0x1ff4397816f0fce) (w 0x1aac35486af0d76 0x29f2045c3cf027a 0x8543dd810903c6 0x1acc36c89c10276)) (q (w 0xc5c39084090e66 0xcd404580e701c2 0x120c00587e3005e 0x2d4424e8a8b0c42) (w 0xb0c01185f90112 0x14b420381bf03b6 0xf3c08285570916 0x1f3403580210f9e))) (q (q (w 0x2e1c3eb87df1652 0xcd40454023877a 0x2a2c2fc80df0fc6 0x15a44d385ab172e) (w 0x2143d880230ad6 0x1fc21080770106 0x155c245852d080e 0x2e1c3eb87df020a)) (q (w 0x1ac01087cf077a 0x1222011c4710156 0x256410c81ed0036 0xf3c3a488b516ce) (w 0x1f7a03fc19f00d6 0x1fa044c7e10962 0x1e04044407f9146 0x170c3f0829100fe))))) (q (q (q (q (w 0x155c24580230b6a 0x1f7c01087cf020a 0x8e1de8b870fae 0xf3c16c85b50735) (w 0x1eb43e787d70fbe 0x241408a80968113 0xb8400581bf005e 0x404043869d0b66)) (q (w 0xcbc3d886e30586 0x11743f180450516 0xe5c190830b04c6 0x2dc215828f0eb6) (w 0x170c2108077015e 0x1e0404487e108de 0xa3c03f87110d3e 0x2ca43e680230f5a))) (q (q (w 0x4142ab848b00d6 0xef45c387d70fbe 0x1f8a011c0210f9e 0x7540e98a8b01a6) (w 0x15ac3128b97037e 0x170c2b984210012 0x1f5c20083ff08de 0x8c01083bd170e)) (q (w 0xa141878c22810f 0xe641ca8119051a 0x1ec45b3813702d2 0x1ff435886910e1e) (w 0x1bc437b887b0106 0xf3c29f82d30f5a 0x2bf4431408980ee 0x20c045c7ad0cde)))) (q (q (q (w 0xcbc04480e90f62 0x2261e781bf03a6 0x46c04bc24f0f99 0x2bc4848136815f) (w 0x2e5c31b80df079e 0x1f7c08280890ad2 0x1f8401187cf0fae 0x841de8b87010e)) (q (w 0x2443dd40898fc6 0x42408a87170d46 0x19bc14a89030e66 0x14ec5c987ad1196) (w 0x5aa048c44d0a8a 0x4fc09e86ab0d76 0x1ec462a80e7033a 0x1eb40418085035a))) (q (q (w 0x43c5528ab7133a 0x1ce427e80770212 0x101c28a851107fa 0x21644e85170f76) (w 0x2aac386873f049d 0x1b6c3a984f3010a 0x145428887cd0dc2 0x2243268135113a)) (q (w 0x122c29684070842 0x21c3f080910046 0x1f7c1e780210f9e 0x4141de8b870fae) (w 0x28645c740858802 0x25441468285113a 0x1f3c3d8879d0e2e 0x18dc04b40898fc6))))))) (q (q (q (q (q (q (w 0x2be3f187cf06c6 0x1c742fe872d0021 0x1afc3718be508a2 0xe541468285015e) (w 0x1ec419a855712a2 0x266a057c7e30f9e 0x39c20440d38bb6 0x1ce43738ab7027a)) (q (w 0x1ab43c18b6701a6 0x1c4438987fd1146 0xf3c2ab80af0e1a 0x22432984e10f62) (w 0x1f8c3e787b1066a 0x1fd406088ca8113 0x2c26487bb014a 0x194c08d881f06d6))) (q (q (w 0x88419087cd005a 0x18bc170824f0446 0x12742d982310a06 0x74c0808341172e) (w 0xb65c387d70c6e 0x1f3427e81090459 0x1f9c5bd866f0f76 0x1ff4451851309fe)) (q (w 0xf3c01687930f32 0x1022016cb870fae 0x1b9c55b813d17de 0x1e0c5b380d30e72) (w 0x1e6c35987fd1146 0xf3c3ce87930f32 0x1c842288010815f 0x16455b83170e72)))) (q (q (q (w 0x4040c2413f80c2 0x5a632986370642 0x4fc1f9845109ea 0x122c296866f0366) (w 0x6cc0b4413f82c2 0xe6c06987ad09ea 0x34e0b0848b0a5a 0x1ff44518b67027d)) (q (w 0x2bc069877f0f02 0x155c2458089005a 0x1f3c5c387d7079e 0x172c57985cf0fc6) (w 0x101c04880850b6a 0x1f7c1e781050802 0x1f8401187cf0fae 0x841de8b87010e))) (q (q (w 0x244bd85028043 0x15541ff80238b32 0xb61de80210802 0xc12042c033002d) (w 0xe3c0168085000e 0x841de8b870fae 0x21e4bb87ba805b 0x163c2eb8685171d)) (q (w 0x188425384a50792 0x9cc2c7408983c6 0x30c3108bc304f2 0xcec1d0849d018e) (w 0x27c043409185b6 0x30a043c2a30186 0x153a01ec0c7007a 0x2c01e83a71676))))) (q (q (q (q (w 0x8c416282e10206 0x46c09d86a90ffa 0x244043881b036e 0x4941ff856915e6) (w 0x1aa4418805b0aaa 0x11c401687cf036e 0x1f843c183030f5a 0x41436a84010952)) (q (w 0x46c09d86af0e5e 0x1f5c01080070f9a 0xb603583bd170e 0x127414482810111) (w 0x6fc16e8905042a 0x15540828407005a 0x1ff420084a90fc2 0x1abc36a86a91062))) (q (q (w 0x1c3e6811b0276 0xef45c387d70042 0x2143eb402d80d6 0x841de8b87010f) (w 0xef41ff8023005a 0x8601085550802 0x16642aa81d5122d 0xb61e1849a8047)) (q (w 0x22625a82970341 0x24601f80431539 0x51c0a489df0015 0x16fa057c19d0342) (w 0x1674258860308b2 0x1b453840c38bb2 0xdbc2f2866481a7 0x36621b80d8820b)))) (q (q (q (w 0x284a092c93d0979 0x940c1413f8c16 0x5a621c84bc804b 0x31ca092c0d90249) (w 0x1e120b5c59f03fa 0x74c2b5416f8a3e 0x324c20241758ae6 0x60e25f83c082f7)) (q (w 0x12fc2a8861102f5 0x7442e28a9882f7 0x20415582508347 0x7442b241b383a2) (w 0x1a1c3bb41d58b9a 0x7b656a83fc83b7 0x99210acbd907f9 0x27640ed421f846e))) (q (q (w 0x20c04e840483b7 0x2765c9803d018a 0x6ca110c0a10809 0x105c23b41b38b9a) (w 0x204063896d04a2 0x1b40948c388447 0x25e2128c3dd0406 0x9cc10642658836)) (q (w 0x3f44d082e084e7 0x2c2628ad884ef 0xa36157897e84f3 0x23da151c2c5112d) (w 0xabe1a981d70b9a 0xa9409886c916f9 0x11c139413193e6 0x9ce4e786de808f)))))) (q (q (q (q (q (w 0x1baa152c12907b1 0x5c416742b180ce 0x2c04180d282e3 0x89216cc247080a) (w 0xb6216dc1d30ae6 0x3e450942dd834a 0xf74476800b075a 0x11fc4b584bd0792)) (q (w 0xc2e37e8bfe85bf 0x2a8a18bc0ff1645 0xcbe43281a51122 0x63c0c680cf0285) (w 0x2c1c11080c48287 0x11b420240c5834a 0x63615c8b07018a 0x311a0c7c71f07a9))) (q (q (w 0x149c1d7422188be 0x4ac23680a10ba2 0x100c1fe433b834a 0x1afa1afc50108ae) (w 0xbe21b1c96f06f6 0x21241ae436b8292 0xd7638887150d5a 0xdee28585df1305)) (q (w 0x219a1bec50b10d1 0x6321cdc7170df2 0xf0602983a7834a 0x22043d482551445) (w 0xdb428585e70cd2 0x4f41e087ac87b3 0x1b1c0a143c198de 0xd8c44087a904b2)))) (q (q (q (w 0x2c120a1c2270bca 0x89e285844f0bc6 0x9663b587750859 0x19741b2862503a9) (w 0xfce45e87db0b82 0x18942f784150809 0x2db2200c61b0c26 0xf04195840381da)) (q (w 0x1eec1ca83971512 0x43438b86b31092 0x199c3d487a714ee 0x14044d984cb1456) (w 0x7c41b685f9098e 0xcac06682b08813 0x24cc0ab87ef114a 0x18743f444158a1e))) (q (q (w 0x42438b84bd072a 0x232c50f88350e66 0x1824236834f0f5a 0x271448084050bde) (w 0x94c15084150f76 0x1f6c2b985c107e6 0xbd4203840f0c76 0x1f7c11384090dba)) (q (w 0x17e423f81610c9a 0x102631e87d306da 0x1d6429b8bd91199 0x13e4285844f07b2) (w 0x100a1ecc36d0dba 0xf04544832b04aa 0x21243dd8395072e 0x43408b87170d66))))) (q (q (q (q (w 0x22b43d487a714ee 0x14044d984cb0cce 0x100e1b685f9098e 0xf5c4658a150979) (w 0x27144808405147a 0x96c20a44178c7e 0x105c3dd837f0fde 0xf64203840f08ae)) (q (w 0x58432684090806 0x18f43e985f908fe 0x10561e686488813 0x304c09582331955) (w 0x108649983950f76 0xcac5ec8c130af5 0x167c210c2010842 0x1c5c3b684150fbe))) (q (q (w 0x1c9429b876b0ebe 0x13e4285844f0eb2 0xc8c37444158dba 0xe541cb8a890656) (w 0x1ea43d387171092 0xb72213c5011366 0xb763a182b90676 0x1eb4465846114bd)) (q (w 0x1c5c3b7825c8857 0x26cc21387a90f46 0xe34648425d8bf2 0x18544b586470bda) (w 0x171c23983bf0fd2 0x167c1008809080a 0xdc4499825d0fbe 0x10ac15c82dd0f76)))) (q (q (q (w 0x1f4c1c784c70a02 0x2ac2f286e884bb 0x10ac582832b0646 0x2ae28789330fde) (w 0x2c07f8b231635 0x1d0c4808405054a 0x1f4c321847f138a 0x1eec1b880aa871b)) (q (w 0x2ae3e985f9071a 0xc8c1c6c25b0ef9 0x24cc3f78b050656 0x10b63dd850f06e2) (w 0x115c05587df082e 0x10541fb8407081e 0x193420487cd04ba 0x1f4c2fc847f02c2))) (q (q (w 0x20c460140ab8c7a 0x113c28585370ebe 0x97421087de84bb 0x1c9429b876b0e2e) (w 0x1f34285844f0eb2 0x10261ec86dd09f2 0x15c438888a307dd 0x10561b6888d072a)) (q (w 0x2b7c2b1802b1369 0x1fa430e8625097a 0x11b41a788cb082a 0x170415085ef0c2a) (w 0x1f7c2ca87db07e6 0x1014480859108fe 0x78c401434f938a 0xf5c404863f1196)))))))) (q (q (q (q (q (q (w 0x2404202834f147a 0xdb442887bb138a 0x18521a7c59108fe 0x101425e85ef086e) (w 0x1eec4e2812b1202 0xfcc2e082a11182 0x164423f85950fb6 0x271421644158c86)) (q (w 0x1f7c1008809080a 0x115c1a787cd082a 0x17e41fb8407081e 0x18f43e980ab0b22) (w 0x241ff8414869f 0x5743d6862d08c2 0xd841b887bb05ba 0x170412981f9084e))) (q (q (w 0x17e42ca87db07e6 0x324220ac4c70b22 0x24cc3f4821312ca 0x1122109c38f030e) (w 0x2c11581390c4a 0x84c3dd87431956 0xefc254896b0fb6 0x80440484050b8e)) (q (w 0x100c3e684150fbe 0x16441a78409098e 0x1f4c0b0864d0156 0xcbc3dd40ab8c7a) (w 0x13f4287827d0f5a 0x17644c1882312d2 0x1c5c39f42138fbe 0x13e412c8725065f)))) (q (q (q (w 0x228c3f5434f8dba 0x17f455187810792 0xd3c20384131202 0x1f3410983710f76) (w 0x5843ef81ef0bb2 0x7be22f87d308fe 0x8c3d6832103c1 0x4244da8c87103e)) (q (w 0x101439483d7097a 0x1eec48089c515ba 0xdb41ec8851080e 0x19e423f81610c9a) (w 0x18f43e9852d071e 0x18fc05587e108be 0x228c0c78c4a83c3 0x1eec3b185e11266))) (q (q (w 0x13f44808b9b084a 0x101c3f0845f0942 0x1c7c45183d4831f 0x24cc5758bc90ec6) (w 0x2a8a109c45f0a1e 0x1eec4e28403887a 0x101c207818f0426 0x584250837b0dba)) (q (w 0x1f840f7856d08fe 0x10aa0c7c64d0fa6 0x1b74005850b04a2 0x5843268407077e) (w 0x240420142138fa6 0x1eec4e287430426 0x7843e6818f06e2 0x1f4c23f864d03de))))) (q (q (q (q (w 0x63e05587e10c7a 0xb7c02884470a55 0x4b41ee825100da 0xeb4509872901fe) (w 0x1c7c3e683d50402 0x228c31f873f10aa 0x1d8c3ef87171062 0x10ac421876b0ebe)) (q (w 0xfec26385010a6e 0x14b4250845f031e 0x2ac3f0863d0fa6 0x53c2568884825b) (w 0x1ca40058499027e 0x7f42c583d707ba 0x8c2aa897d0c7e 0x4b42c88cb50876))) (q (q (w 0x1f4c23f80ab0fc2 0x2ae31e852d071e 0x117c1a785011085 0x223c17f8714825b) (w 0x17dc49180b0831f 0x15cc00486090c4a 0x2c6a058c38f1636 0x11cc15c80b10952)) (q (w 0x1494293842b0b8e 0x1ef43dd84fd1202 0x6f41d740b18f62 0x18220f0c2b9055a) (w 0x20842208b1b0b82 0x1eec3e68aa307c6 0x1972109c7b10f7a 0x177432282cd067a)))) (q (q (q (w 0x2c6c2b985c1027e 0xb3c15281ff0086 0x14b414b81e10426 0x1f34551812b0c86) (w 0xcb41c780e9031e 0x1ec43de87bb08fe 0x32ac0d18b1a83c3 0x7842cf81a38402)) (q (w 0x63c3e680b10256 0x1ef43dd832d01d2 0x44c42e40b18f62 0x1ea109c32d03ff) (w 0x4dc48a8699019e 0x1acc360839b0e7e 0x1dac02c80610e2e 0x3a4647853714c2))) (q (q (w 0x4203dc45f065a 0x1c441e488a30c76 0x28443aa8aa30dce 0x117c3e6807b09fa) (w 0x11fc19680e9031e 0x1f843de87bb0fa6 0x1ee3e987b10162 0x18b462a821b02b9)) (q (w 0x1f6c372800903a2 0x149429385c70c76 0x782004c5911202 0x1f3409580090346) (w 0x164419680e9031e 0x263d887bd0f76 0x26d462a82010591 0x1ef40c787bb0f9a)))))) (q (q (q (q (q (w 0x8c2aa81d50cf2 0x3a421d8cb50c7e 0x1ec4196852d071e 0x1ec00487e10b22) (w 0x1ec427384eb0fa6 0xcb41c940098156 0x26004801680f7 0x1012055c5990ac9)) (q (w 0x68e0e580b18952 0x2c4928b230fb5 0x38c08f802f006e 0x17c48e813d01be) (w 0x1ac25088b50d5a 0x74629389a480bf 0x113c3928a450fdd 0xe320f0c6dd09f2))) (q (q (w 0x229458287ef0b4a 0xdc41fb840f08ae 0x16a44f385848403 0x9845ee421b8cf2) (w 0x3092130c37114ce 0x1ea436c86c7006a 0x2afc1bf80358d9a 0x98413f838d0d2e)) (q (w 0x168c0e3821b0bf2 0xe3c3ef852d0fb6 0xcac190837100d6 0x1f3210dc9330646) (w 0xe742c78c7b040e 0x86c0d185550cf2 0x1f7c31f852d071e 0x132c295844507ae)))) (q (q (q (w 0x8040f083fb098e 0x61c499832b0646 0x1f7c3d8848b0a5a 0x1ac31b87e309fa) (w 0x17c3b1421b8012 0x1f3422787430a6e 0x1ec424583d90dba 0xab63dd80090c6e)) (q (w 0x11cc06f8a6f0d05 0x10ac37981a50106 0x68c3ed85a3038e 0x271403587910fc2) (w 0x335436987e08593 0x20c53680df092a 0x68c3f042cd834a 0xb3e2d185a50fb6))) (q (q (w 0x60424b879717a9 0x69404182cd14da 0xb2419082cf0856 0x86c3dd89c51202) (w 0x13f43ef87b108fe 0x86e00486370fc6 0xb7e148845f0fdd 0x2afc1bf81c70069)) (q (w 0x9fc1c687db0d2e 0xb7c3f082610346 0xfec26384cb059e 0xcac191820103c2) (w 0x18dc287893306e2 0x243ef806b0916 0x303407a8732806b 0xa4422f8a13075a))))) (q (q (q (q (w 0x3d603587e10e52 0xb2451083210599 0x10ac51e8405048e 0x2b744e282cf01ea) (w 0x105a100c63f08fe 0x142c36e8407081e 0x3d410085010a5e 0x1eec4e28add059e)) (q (w 0x1f7c31f821b006a 0x1f8c23f848b0012 0x229201ac7b10c6e 0x3d60f082f5081e) (w 0x78638b86b30321 0x1b143d481110216 0x89c07a84cb1366 0x1ac49983710646))) (q (q (w 0x77c21f40f58b3a 0x29bc0e888bd06ca 0x1f842e384730da6 0x91c2038083025a) (w 0x1eec2938901034a 0xe3c27e842b01ea 0x18dc3f1848b0a5a 0xd4004859d0f62)) (q (w 0x3d628780f4825b 0x314225804300e1 0xa9c053846d0bde 0x2714341813f1646) (w 0x5c44188c00814f 0x26d400586a90132 0x37c07f80f9027a 0x29e0538b1a81f3)))) (q (q (w 0x3e466884570559 0xc043f080a701be 0x1ac3d887e30856 0x4b407a87bb0b3a) (w 0x2431b848b006a 0x5dc05387ac81f3 0x1ccc359813d01be 0x1b743f0840f181a)) (q (w 0x1404297850b03de 0x4b407a87bb01f2 0x1f8c004806b0b3a 0x15b43d8848b0c6e) (w 0x35806a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,25389360799403214108672004),(3,127008962437172),(4,7932536851990615334952),(7,18790662149),(8,812186592599971418776158175302),(9,10331401704357599756293),(10,15384854802590412783621),(11,2064437),(14,515044718053547161499015979150),(16,1031448024290336973),(17,1040457422299242536),(18,41709335863392841441161769506680504453),(20,9335083923479846879284),(22,8449581681490282053765),(25,139103723774005),(26,64987621554162013917585436),(27,18790801415),(29,129659876868988179732037639),(30,7674638256168252833927),(34,11806479192864413949969),(35,126455045546025),(36,72846304058972241673969799),(37,999917878961823879),(38,9076694405056833142919),(39,74357830281905344559308935),(43,29319882611901373199228957),(45,139103321989175),(46,446469076701830468691339401424440442535952),(47,1042410500700065008419439190046),(49,9445818456959444295825),(54,79723788034088),(55,79723788017704),(56,75325540171817),(57,9664798761),(58,1139536065151549495),(61,495431696830079005),(63,1042376948950079858804902985769),(66,15502860341),(67,15503900725),(68,569519521424225356599547650198),(69,5313171257165546528828),(71,515044717463179285298995593348),(72,9076770979996406718599),(75,3624304680),(78,557138910629564697202163515527),(81,557135586046667267725002342535),(84,139103321989303),(85,8707903660214080274472),(87,549702807765541161659186462852),(88,8892371100950639321294),(90,119989466688488443333648413),(92,391848904930615304),(93,153935184896008),(94,396184943713932991428850884657),(95,515045625116864774940935815313),(97,61147003104702565368812894653054812201),(98,596752993067360545410701729928),(101,1026874047126208553),(102,3468280650071825096723),(104,9445872501803837989052),(105,53198639737299335484858408),(106,12953509928),(107,14647975850252555231250),(108,9445818463005751959728),(109,106390084249006639556182060),(110,1013428127954034847),(117,12952436776),(121,62871669760841433184608308),(123,6936696435076882391092),(125,117107988783156),(126,86321663090740),(128,117108525670452),(129,117107988668468),(130,210013633650735),(131,8523251546600273862791),(142,77380587593335930254631088),(143,25993897505195122300600324),(144,8301967182756440096913),(145,8523409190731656716435),(146,42540285934638239735802494555430191254),(151,609133602681357536392912289938),(152,6003850764434240671009125978791957),(154,56630687834167),(156,8523413693776159121509),(159,8449590688689537269908),(160,42540427911501233245348448159417942161),(161,3144545284948243850082191461187554558469201948),(166,12886196311),(171,3691241492),(172,1139516821147476115),(173,9076811514592278274183),(174,7932955736241568268447),(175,508942496047636500),(177,227061969641527),(178,292768064666238984),(180,74356870952122223957688470),(181,9076883578784056729640),(183,9445818456959042117839),(185,9445872500154771898583),(186,8892393618947298459688),(189,9445818456958974992544),(190,1139543209829195933),(193,9445746393867244544159),(198,596752991296396552040602468392),(199,3578961117264472154132),(200,96724396038614726914228230),(201,123710025162956),(202,563003285842878486),(203,62871263923448669401227409),(204,57429880105955486069825671),(205,4503170355998412080672933300805767),(207,1477237308465381417),(209,8892371100950639337685),(215,80274080735272),(217,76473007546182902513541160),(224,11437229052819237290021),(225,508962288599146537),(229,1085494519158989007),(230,1139535514053419196),(231,468418346409426952),(232,8449613206687674048671),(233,125905154768936),(234,9335097462319832473640),(235,125905692565556),(236,125905155432500),(237,6491138630147444231529831319257092),(238,1026915284114505769),(240,15975173130948060528646),(244,14631419981),(246,34155475169369098644045873),(248,6912663559),(249,257522661590305910379017322536),(250,88859811125189552046923799),(251,196820165517399),(252,100617059360808),(253,96218475716648),(254,127005338427432),(255,35738154885151),(257,127004801294376),(260,12281446452),(262,1035923583015108649),(263,12214247465),(264,8449622215536330580174),(265,292764215905869853),(266,27203708975713965023076398),(270,11074084904),(271,13577312602188096708653),(272,111225344837137535037087785),(273,39881383598817348051967330852317307016),(274,8560081975006121230376),(275,56631359037502),(276,37478951172067865758367772),(278,67102135271649454511538321),(279,76473450484232698465886397),(284,61146779990769586458193985707245371408),(285,6308945927),(287,34156213174254879589802025),(288,34156213174255429009989680),(290,69219341984059482428383380),(292,1013428677306998929),(294,7932924208295196221575),(295,12281348136),(296,8523364123394603802664),(300,1945612220541706319),(302,6913007695),(303,128461577598984191853649967),(306,1135039063399112893),(307,12953509940),(309,9445746390018349588637),(312,3837215535394978054161),(313,84627943580750642961260575),(315,6936777500419930759220),(316,609134207365628273693404840068),(325,1441220604597739537),(326,8449410521610939695156),(331,15436669071),(334,106114751782952),(335,97318524297256),(336,132503030849576),(337,9076816018191838306356),(338,74357129229057803783757959),(340,25994524802583868108587012),(341,97318390079528),(343,76473007492139706985095220),(344,33851730937318615227187209),(346,106114751537192),(347,132504104607784),(348,132503030603816),(350,53332153065494),(351,131956429430928),(352,1071984270166769830),(353,12282388532),(354,12550823988),(355,12013690932),(357,1333122118241820708),(360,508960090515759159),(362,13577312605487772336169),(363,5132058769069689559795526331441204),(364,296761951278108389826778061775202835111976),(365,72846230033291969760231464),(366,4888600521324802939479015508025384),(368,846774597487591476),(370,3837215523849770270737),(374,34154442048102784706068502),(375,463901000940683284),(376,292768063391186961),(377,633901773380099970261310799924),(378,37480131907821365780660252),(380,7637807818416556556438),(381,421988520639291050457201501006548221460502),(382,8302003224197641420853),(383,1932097570147115028),(384,4169428084752600539177),(385,911223011752752159998190362641),(386,12886392873),(387,12885336105),(389,792366254119273324851463692294),(392,1585335794821455903),(393,16980295892),(394,1135012671898640540),(395,1031442526463303813),(396,4169428084751660933151),(397,1108009767241474203),(398,71938096854073946101915783),(404,1819487788119474205),(407,1950280747584069685),(411,125358352932996),(413,72845713664078841734471825),(415,4169428084750654185492),(416,842263300809064500),(417,139100906020916),(418,9335137992517187002513),(419,3210026233041032306696),(420,9334921798840124416052),(421,139101174472756),(422,34156213151733582917869606),(425,139100905775156),(426,139100905906228),(427,1153060609606262836),(429,103915527053364),(430,176478126514207),(431,792310945099015239152873938985),(433,7748135512656108416484088805163039),(434,1139540459775164573),(436,14906410425564845760541),(437,62568921770066171340759190),(442,210013230948383),(446,508960089576169534),(447,60479649538079),(448,4169459615997977296958),(449,1736757),(453,9335137992516717682876),(457,60477502095415),(461,1950094376336465940),(465,819742004070031457),(466,77380144857962414540718253),(467,72845824128356207287140392),(476,1130522268155822230),(480,84633699685539710710906900),(485,468427693399597064),(490,812187197062890234389511913540),(496,261234070107865097),(498,972895730904850567),(499,767597182076537211339758297143),(502,224853684822022),(505,76473450466199604902527016),(508,12839492374438441811996),(510,224306412503116),(512,5192918377281037429373716636500143),(517,51681409073183),(520,111225344864159681416372293),(524,9335052420825128099997),(527,12952453160),(529,77380144655278989489987729),(530,1080924390218776638),(533,7933059297587554426974),(535,188022595969046),(536,309514027546316075879368998941),(537,18790817812),(538,508963938336628784),(541,15435964521),(545,76473450493253093336817872),(553,210022156869694),(554,1585320401457242129),(558,1139543211977056444),(563,33853465129440271045066768),(572,9335115476716328812708),(573,118761551192116),(574,1837521980522930254),(576,117112150016204),(578,106115556941876),(579,1441214007528054801),(582,139104395731118),(585,71637304380335269904613428),(593,1819489987679600669),(597,423386198426435604),(601,999917878962077875),(602,999917878962077846),(603,51682885214227),(604,609131789255712050023773110313),(605,1540284404713701407),(608,1153045213557809297),(614,194069977014277),(615,423386199433322527),(616,30830781623002576042762246),(618,12101573075742046683204),(619,972894628574445620),(631,436900847075794964),(635,70126147164364874680680500),(637,562985691509088278),(641,8560320698773867495464),(642,508963387104108575),(646,13577312601638340780073),(652,77380144799411770892738717),(664,193520556802127),(665,495452590638350423),(670,106108710879255),(676,7859159739551926329478),(677,8302034751047790207121),(678,972894631258914949),(684,9445602263833278414911),(688,11806479219254303727645),(697,132506789388328),(699,495453140528119846),(700,30226466282644251840389124),(702,1477288986585784361),(703,132503634845841),(704,53332488495135),(705,21542740047),(708,222653050953734),(710,1153060607123234868),(713,34155954888307702462160927),(715,3579082729298824781846),(716,128108608659496),(720,125351909728297),(724,131957033566249),(725,131957033582633),(726,8892362092100639424552),(727,74357239914028594649202823),(728,115456548105105316499488784),(731,18777313042183135323468368027704270854),(734,13577366650331427348521),(744,72845455256526777952116878),(745,35738154885142),(756,9335133494965008072892),(761,999919527893885082),(762,1540348727217864735),(765,68916630976868549806759988),(768,15680241429891399680048),(770,193520556818511),(771,153935319040007),(773,1031444175731146949),(774,1085494519158644788),(775,77380144799409571802374301),(776,9445746396066402181280),(792,1153060607526183069),(796,1819630175680593964),(805,9335137992517187469517),(807,132503634845736),(812,77380587633869974691758132),(829,213856219611140),(830,170427993604127),(831,30830781591473526803578884),(832,4169401060404111065148),(833,9334836215053907296401),(834,210014103363639),(835,222652312633348),(836,108313439338637),(837,4169428084752600760400),(838,23019110462),(839,1139543212245352512),(841,11843318661460032880688),(842,154485075001366),(843,216057927548972),(846,3318031),(848,3481873),(849,3547409),(850,2064485),(851,227053312335894),(854,3449113),(856,3514649),(857,3547417),(858,3318043),(859,3350811),(861,3416349),(864,3547421),(865,1589888880256524296),(866,423372451913875478),(867,3547423),(873,9335137981520325779596),(874,3481897),(876,3547433),(878,37480131907821365579317276),(879,217707194990636),(880,222657145061452),(881,222105241501740),(882,8892375604549931081892),(883,3252549),(887,167681563672652),(889,270245117116448776),(890,3449141),(892,3547445),(893,2695441),(895,231451358846998),(898,3547447),(900,4169256927623177904150),(901,8449590689239293116622),(907,3547457),(908,3252551),(909,69823436044574058253271172),(913,227056533643319),(914,3318109),(915,508966136084504593),(916,117108525670534),(919,3481929),(922,3579096234049386242052),(923,6510010399),(924,217709342736460),(925,537330359618613447502993694854),(927,1819630178901958709),(928,7139715218935050295962471324303388),(929,959367336615452819),(930,3416405),(931,495449291633688638),(933,1783618972995534877),(934,4169419077553211621384),(939,96718234826094106380386308),(942,7859159740101816459411),(947,972894631594344500),(948,4169401036213244305413),(950,3383655),(951,3449191),(952,15053106167432971141196),(955,14906410425564845817909),(956,508963387104280636),(957,47833453879327),(961,3481969),(965,4169450606595471081489),(967,47833118335024),(970,1139543212245393460),(971,8523368657784919023751),(976,71939646596699983966560264),(978,1013428127953821748),(981,869283249304879120),(983,1842040971433844782),(985,62870046294216368882516103),(988,74357461270451130555687062),(990,436884901539864605),(991,1153060609002422324),(993,3837359668177185939464),(994,154488296628246),(995,446499651826177397732060170598082555486216),(997,8781695123054638997543),(1000,463918593931976726),(1002,1139543212379906212),(1006,47833453682696),(1010,1441187618913443871),(1012,139105000063037),(1014,2892057),(1015,436893148682518559),(1016,210013029589023),(1017,972894631594532916),(1018,423386198426435592),(1019,436896997308620808),(1021,436899744141533204),(1022,3383639),(1023,72845455265533977341075592),(1024,3383607),(1026,14462598659850004193286),(1029,3416445),(1030,2629913),(1032,13208364209916567019527),(1033,120411020501140),(1035,210014305050686),(1037,959370085729984564),(1038,4612194960922160373782),(1039,292768064666525718),(1040,126457864577158),(1042,35737819070484),(1043,120411020501188),(1044,123710025072799),(1045,138003206545556),(1046,4612194978515957301277),(1047,12101573076292473487368),(1048,3383679),(1049,423386197285658653),(1050,468418346275225608),(1051,140754468921580),(1052,106115691282591),(1053,88517129011230),(1054,2629929),(1055,539800194736035733280776142988),(1056,4169464113549619478577),(1057,508963389252026448),(1059,3579096234050057658412),(1060,3514721),(1061,3579091739246523285552),(1063,1085498917339742412),(1064,53331683164191),(1065,176479200403518),(1067,53332488675383),(1068,508963387104280624),(1069,103908211351574),(1072,175926222970928),(1073,1441214007528095761),(1074,67103315912816914783772817),(1077,1153060609002873020),(1078,119687825542907593902096446),(1080,123709488275604),(1081,139100905914420),(1082,1153060605445677230),(1083,436896997979619336),(1084,216057591799814),(1085,3416373),(1086,1153060609002676412),(1087,414377899525832712),(1089,13577871053491706593360),(1090,1139532766213980314),(1091,140754468921532),(1092,194070715285591),(1093,53331683106847),(1097,170428664832038),(1101,309519165997544756919293894700),(1102,62129319952471),(1103,175926222913567),(1104,227055460081734),(1105,3449161),(1107,3837359667078345834504),(1108,3837359668177857462280),(1111,31131979875570177766735876),(1112,76171182117838041390874820),(1114,3449129),(1116,154488296685655),(1117,76473450461726245939486926),(1118,139100905914525),(1119,23690199102),(1120,53331683188767),(1122,11807303351597028188189),(1123,968361341596360756),(1124,53330005245983),(1125,1179657),(1127,3579091739246523301948),(1128,193521630584924),(1129,1441214007527940127),(1130,3514697),(1131,968391031027638324),(1132,3726535066004918345736),(1133,508960090380992520),(1134,218254266122244),(1135,1477236207812902953),(1137,153934379532305),(1138,2064469),(1140,1477242806694625321),(1141,3837359667078345818120),(1143,9445872479810115239988),(1144,1139542110049198132),(1146,8301904114219379490868),(1148,14611406626779422212174),(1149,9335137994716411568180),(1150,53332488126481),(1151,436899746758688776),(1152,122609976574111),(1153,468418346409443336),(1154,3837138962656104988680),(1155,436895897662758920),(1157,153935319212039),(1158,74357461319989076585472166),(1159,292768063860949012),(1160,563003285842878534),(1162,1824111782659244038),(1163,8560320698775009263749),(1164,1153060607525888052),(1165,712789),(1166,18790817814),(1167,117107988676660),(1168,1031441426750152756),(1172,9335097462319832473652),(1175,8707894651364685422644),(1176,1031443076219117701),(1177,53330676514847),(1178,702644564997996597),(1179,153935184896017),(1180,64381166666242057993084980),(1181,12987985065750416695304),(1183,3579082717203525869585),(1184,508960090381164564),(1185,594278926303732231058777817224),(1186,118761551200403),(1187,5838921759),(1188,8080520668986331078804),(1189,9076811516241478590614),(1190,8322211925),(1191,13614165527149926465544),(1193,58337201659966613343051918),(1195,508933148923707412),(1196,1333122667527872550),(1197,1333127615330197542),(1199,193522435891277),(1200,9076829532289255514262),(1203,8523409190731657134287),(1205,118209782145156),(1208,792308828851619089900395372573),(1209,9076766473643772076103),(1210,122105677019986922620395549),(1216,51508761352609810463718154914070839300),(1218,76470978332270053733671060),(1219,9445872513900143747260),(1221,1477288986652835881),(1222,103371459584775843195052054),(1223,6936696433976565342260),(1224,9076784491345179041942),(1225,1736829),(1226,4169459609948045951017),(1228,463906499774046249),(1231,59487456041162079727955041471888687207),(1235,1130533264211607716),(1237,106115355779217),(1238,218256749289476),(1239,9445872508951535780027),(1240,1867901),(1241,210013231210558),(1242,118208171532420),(1243,25635987503),(1244,70126146921143557438939268),(1245,20804198431),(1246,153934379589637),(1247,74356907868128919067811990),(1249,1441214007528095785),(1250,1139531116677685405),(1251,8080642276071874658451),(1253,1867861),(1254,4169428084750654341168),(1255,1788082989398564895),(1258,21543182344),(1259,53332421550142),(1260,170428463505427),(1262,193520556793885),(1266,292768063391170577),(1267,140754468757692),(1268,123709488275589),(1269,1261125007746564104),(1270,153935319130120),(1271,170428664832022),(1272,436900846270488598),(1275,227053513662486),(1276,1031443076219510932),(1278,222657614962764),(1280,1396146124343336982),(1282,153937332477957),(1284,307037240588845604124800106500),(1285,4888652519338559649412119413268620),(1288,217709812637772),(1289,118211795779732),(1291,596749970605233053198351302801),(1292,175930249584699),(1293,25389360799404313821626372),(1294,108312969494662),(1295,1477237858892283921),(1296,8523395679932774604932),(1299,118211795386437),(1300,10920940921525859852293),(1302,31433842382078812067364872),(1303,3837138962656104972296),(1304,118211794739221),(1305,51681409089596),(1311,76471568700152851159310493),(1312,23689609224),(1313,423374103261962269),(1314,1819489987478298665),(1316,238052656554043),(1317,31434469665959508711882760),(1318,85770296107069),(1319,8191327264458147291268),(1320,626473226597592412882832957588),(1321,238048629997628),(1322,1026939476592181452),(1323,1736805),(1324,15791480342336852787280),(1325,1585335794821480477),(1326,132504104681649),(1328,436900846270316552),(1331,495449289687171103),(1332,1139543212245393585),(1334,7564011834922329342097),(1335,72845455265533977341075596),(1340,436899746758705172),(1341,130307430326404),(1344,1612345848116158543),(1345,7674638256168252850309),(1348,193520556818449),(1350,1153060609606951141),(1352,34156213156237184021954608),(1353,1139548160047677613),(1354,120410819035284),(1357,100615985488004),(1359,508963939410231334),(1361,8191322758108935544991),(1362,224855966539780),(1364,1477242807164370961),(1368,7969961830873688367239),(1369,9224480049372071608498),(1370,118761551708293),(1371,26642366473),(1373,391847256132935688),(1374,93695071785389584827121686),(1376,68009715161149554038136982),(1377,67103020796430335752716433),(1378,8523368657784918950023),(1379,1153060608667033757),(1380,1153060609606557853),(1382,1031441426750275717),(1383,9335137996365679403184),(1385,1441187619047546897),(1387,4169428067158266929193),(1388,9076798002144061571207),(1390,74357461301979076927676551),(1391,9335137996365948010660),(1393,18790662161),(1394,238048629940246),(1395,140754468626620),(1397,193520556703775),(1398,1130525566757953671),(1401,138554573168781),(1408,210014103412791),(1409,170434436251703),(1411,72845344589573134576918664),(1413,128108541542441),(1414,436899745752342559),(1415,193520556802079),(1416,1139543212245655740),(1417,7932955736241568268438),(1418,8892344072205176938656),(1421,1867829),(1423,3320765255824324354092),(1424,1783618972995387421),(1425,1031442526463230085),(1426,1139543212715155613),(1428,56630687752233),(1429,1441187617906696221),(1432,193520556679197),(1434,175926222905385),(1435,463924093771915295),(1436,4169432588352093732872),(1438,60480052535383),(1439,153934379515921),(1441,8560320698774942154901),(1442,210021687107687),(1443,193520556802065),(1447,515044718533180521813973803150),(1448,138003005079700),(1451,175926223011871),(1452,218255138676740),(1453,75564874335441879613825181),(1455,72846599139315178533879943),(1456,1139543210634780829),(1460,9335137992516180377759),(1461,51682885156884),(1463,1396149423549374502),(1464,13208337187765825708079),(1466,1261055728110870548),(1470,6004316231099598000573751083728900),(1471,508963938336628744),(1473,170437120548886),(1475,123709488275652),(1476,61147003104704681136616215439278194764),(1477,999917878961578119),(1479,3505273228957730586668),(1481,123709689569425),(1483,124808865546388),(1484,14906410425564845801527),(1485,193520556818509),(1487,30829305680793252013326340),(1488,8412634140247971733645),(1490,307038449625345657357708869636),(1491,999917878961954963),(1494,512564606734553706001419346056),(1499,224855832305670),(1502,508963387104223273),(1506,9076870068535266394247),(1507,227056735281214),(1508,14905478169996619653173),(1509,37783101318059662709833774),(1511,116561924366485),(1512,1062977070778040357),(1515,463924093772111927),(1517,2398351474450225078278),(1519,37782252628212986168188974),(1521,1333122667527872548),(1523,62129319977047),(1524,495449291163705399),(1526,762648444787387580319506276372),(1528,1612350795918647383),(1529,508963389251911711),(1532,292766964349476884),(1537,210013633912911),(1538,188023401308247),(1539,89464348029149190027550728),(1540,210014103412795),(1541,13577312602188096856112),(1542,1477237857751433257),(1545,222105711403052),(1550,7268863929742976516229),(1559,210013029621815),(1560,141304224686144),(1561,9076820505846399418518),(1563,8523220018653901873302),(1566,9961593115210722435078),(1568,11806335077677747380245),(1570,1819489987813892140),(1572,59243416400319521383055493),(1573,1819489987679658030),(1574,53199193144132843315757192),(1576,783720903834050715),(1578,105015642783903),(1589,10469679125),(1591,18790645777),(1594,53332152950839),(1595,1153060609002422429),(1596,1139548160853319905),(1597,1153060608197116061),(1603,508942496181698577),(1604,1585329197751697425),(1605,9335083949870810767524),(1607,508942496047464465),(1610,8080394567646874599564),(1612,9335178527112588542140),(1615,10603978839),(1616,118761551274131),(1623,12101532540045590077457),(1626,16107995241),(1630,123152886456407),(1631,74357793388417197140197542),(1632,139104060399804),(1635,77380587377136758519234705),(1638,6456765792650860642348),(1639,1153060609606852813),(1642,508960090515382292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5438a89c30fc1 0x4f40df87db0d62 0xcb403586f311b2 0x9644b840a781d2) (w 0x4f435886b30e2a 0x29c3ef806b0b3a 0x13ac26f832d01d2 0x18dc3f18009006a)) (q (w 0xdb45e340098706 0x29e1ac81b2806b 0x6bc00580270445 0x1a0c0c080d3028e) (w 0xaac1ac822b034a 0x5e40bd40278102 0x34e438838b0cd6 0x13f41b68bc9103d))) (q (q (w 0x2b1456c87cd0212 0x2c3f0871b0e4a 0x27a465080d307f2 0x12fc23f81610c9a) (w 0x18fc00487d90fa6 0xf242c987da81eb 0x2ac43dd896109fa 0x190c06e896b149e)) (q (w 0x1f844f484bf08fe 0xdb4386877681f3 0x1f7c07c87cd006a 0x2c3f0872501ea) (w 0x27a465080d307f2 0x1f4c25f81610c9a 0x3d600b80090fb2 0x3e61cb880d0865)))) (q (q (q (w 0x1eea07ac63d01e9 0xcb427e85210816 0x12fc1c140ff8f62 0x51e00487d9025b) (w 0x192c0b9816f0809 0x51c00b816f8cd6 0x243ec80f501fe 0x2e9c17e8382828f)) (q (w 0x5c63dd82130f9a 0x1f343ef85d900f5 0x1ec417e80dd0246 0x1ec40b8838300f7) (w 0x243ec80f501fe 0x1f6409681470fc2 0x170420040098012 0x143c66a40f5951a))) (q (q (w 0x48e14f8c4c81ff 0x149c0d084af0895 0x1014136826f057e 0xe142e583ab198e) (w 0x18c463d81a70cbe 0x17641c0412d86a2 0x1eec09684b8828f 0x117c2d2847f17e6)) (q (w 0x2432096c7d90fc2 0x4b43ef83d7040e 0x1a3c63d85cb080a 0x279c56386310c86) (w 0x2458d87cf06a2 0x3640b4822e825b 0x19141e1860b12d6 0x17045348a8d17da))))) (q (q (q (q (w 0x190c23f80090d1e 0x13f455187ba81b3 0x23a466a80ff0792 0x21ec39780d90fc2) (w 0x1ac09e86ab0d5e 0x2c6c23f80090f9e 0x1f6409687b101d2 0x1cbc49d40d9841e)) (q (w 0x142c35787630dba 0x335409e805f0a02 0x3fc2d2806b0916 0x193407f87bb0e86) (w 0x4b617181610fc2 0x74409f82a50015 0x2bac3dd89c50e86 0xeb4417872f0eca))) (q (q (w 0x4b406f8a131646 0x1694035864308fe 0x83c58d87e108be 0x2406c8c310fb2) (w 0x1cbc1e48010825b 0x28443578aa30dce 0x335409e87bb09fa 0x1ac2d2845f01fe)) (q (w 0x4623f848b0aae 0x28bc37989fd12e9 0x3fe074806b19aa 0x443ed85a1038e) (w 0xf52008c7b101d2 0x1c640f5872f0776 0x7140e086af0dce 0x4f4381850b1422)))) (q (q (q (w 0x117c17f8cd501fe 0x122c2ab806b0b4a 0x443e68b1b01d2 0x1f8409687b109d6) (w 0x2425080d91862 0xe141d540118fb2 0x222c3dd40d9834e 0x3543e680d901ff)) (q (w 0x1a3c14e87e108be 0x2c6c3e7835118f6 0x2c8c00540d98012 0x7a436e412d8e52) (w 0x13f4280850b054a 0x1f7a0b4c47f0916 0x298442188cb04a2 0x2eb416c417188be))) (q (q (w 0xad40d781779072 0x5e64e281a7014e 0x10ec50981d115b9 0x5a4530842b01be) (w 0x5a6465845f08fe 0x172c41c8901015d 0x5a430e865d1526 0x4b4002812902f2)) (q (w 0x19340d389c50eba 0x3fc3f0835102c2 0x117c3e780d50f9a 0x2406c8c310fc2) (w 0x9c0bb40d98fb2 0x1d744e282b5035e 0x284a096c1a706a2 0x5a6394800b183a)))))) (q (q (q (q (q (w 0x3d206cc0d91635 0xadc54685730c8a 0xeea07acc31091a 0x7d417441778036) (w 0x1b3c2ec866105ce 0x5e628589fd1712 0x142c0bc85e11711 0xddc2ef823882f3)) (q (w 0x4dc4d6886d0e72 0x1dac03080670d66 0x5e429b8a61185e 0x5dc1f7417988be) (w 0x1abc194872f05a6 0x2adc118813d04a6 0x2c1e480c902b2 0x284456e84bd0dce))) (q (q (w 0x11fc24584fd13fa 0x8c20bbc63f01d2 0x250c005809f02b2 0x6ac15a8251175a) (w 0x5dc53080531196 0x15544da81d51072 0x5e42c8843b0046 0x1c0c3c387a70dee)) (q (w 0x3a432687cf05fe 0x1f643f0845f0aae 0x137c27580d50f9a 0x3d43ec80d90f62) (w 0x107a06ac0090f9e 0x1f3c06a87bb02ae 0x3643d880e90012 0x5c1c180111636)))) (q (q (q (w 0x356011800a8023 0x36623f863f15ba 0x5de55b89ad0275 0x5e63d688cb0f85) (w 0x1f320c0c63f15b9 0x842054c05b0152 0x293a0d9c51b0a3e 0x70623f84bf062e)) (q (w 0x71636a872f0f8d 0x1f3c0e3c0a9002d 0x1e5a004c0110012 0x232c05d40118c4e) (w 0x1eb4644876b0d66 0x240ab87bb0356 0x2ee3d887e101d2 0x2eb4118809f1285))) (q (q (w 0x754005883902b2 0xad42cc85550046 0x14c08482511636 0x24dc09e81370f5a) (w 0x23443dd876b0d66 0x3a400487d302ae 0x1f643d880bb0fc2 0x2ee20f80170c7a)) (q (w 0x1acc34289370471 0x1e1c3d3877316e2 0x234417f8a910ed6 0x3a400485d908be) (w 0x1f7c3f0838f0876 0x2ec3ec87b1083e 0x322436188ea8177 0x4a409687ad1196))))) (q (q (q (q (w 0x69c22f875d02d2 0x10ec2ec837f0f76 0xd443f080090fbe 0x4fc65a412d8fb2) (w 0x149c0b8842b01be 0x5a456e825109fa 0x1eec0d389c50eba 0x23443b587051376)) (q (w 0x11fc1a887e10012 0x107c3ec812d0c7e 0x2ee00b80bb0706 0x3d61c780f51635) (w 0x4b61db8061120d 0x2ee05d80f5002d 0x1eb4465846111fd 0x1a1c622877681eb))) (q (q (w 0x4f4303810d00c2 0x1c5c22f8a790736 0x55e468876b0d66 0xdb44f7811703b5) (w 0x1dac38b870501da 0x1f3c3f0815711a2 0x55e05d80090fb2 0x95c18780cf07c1)) (q (w 0x5b41cc8a79027a 0xcb40748395118a 0xa7c45e887482b3 0x9c432852705b2) (w 0x1eec00b81a5138a 0x19e434380c90216 0x23443b587170e7e 0x243e787d90fc2)))) (q (q (q (w 0x29e409e803100c2 0x1b040ac87b101ea 0x1dac38b86b30df2 0x1f3c3f0845f11a2) (w 0x10ea013c0090fb2 0x2ce43a187db01aa 0x44401c87bb0e9a 0x1d5c01780590276)) (q (w 0x1f3401380ed01c6 0x1be436081590f62 0x23443b587170d66 0x1f643e787e108be) (w 0x2ec0ab83830012 0x1f3c196818e804f 0x211a01cc7b101d2 0x23141ca85351662))) (q (q (w 0x1acc43d87150ed6 0x32619686ab0d62 0xe541cc83670b61 0x20c437a870f118a) (w 0x5b435c86bd0d76 0xc4030811f019e 0x1ef40648137027a 0x128407488fd065a)) (q (w 0x1ec401c85f90012 0x9c3ec80bb0f9e 0x95422b82148063 0xe5443085390a62) (w 0x1c543b588931366 0x1ac435988011062 0x14e201cc36d0d52 0x1c54508884908ae))))))) (q (q (q (q (q (q (w 0x207c1ca88cf135a 0x333434140cf86da 0x14c43d6850108ae 0x3565a385350a72) (w 0x224c4db81171301 0x1c14418886113de 0x3543b5875f0e2e 0x38c067832b0646)) (q (w 0x27141e080df01da 0x1eec01c86370fc6 0x1f643e78009161a 0x5664e282dc82af) (w 0x4f412d810b0561 0x1c5c3598397026e 0x2c3c19587470ed6 0x42e49983710a1e))) (q (q (w 0x42c3dd8159002d 0x5a62fc800901ea 0x228c57182a907dd 0x11843b587630d66) (w 0x5643d688cb168e 0x5663e684a1030e 0xac436f8b590275 0x1c5c359889f04b6)) (q (w 0xcac19187470ed6 0x24cc1b8850f161e 0x5c513815882db 0x3b4071816d0f76) (w 0x1f3c004816901be 0x55c3e685f90fb2 0x21fc1d686d282b3 0x63420280530106)))) (q (q (q (w 0x4ac4c881a50676 0x3d43f1810b0f76 0x1f4c26280f10c6a 0x1f643e7800902b2) (w 0x55c3e686430bf2 0x9e05d80270062 0x1ac4a08a3111d5 0x1f6400485a508be)) (q (w 0xc61c187e1004e 0x6ac107812b0281 0x32461887bb0f9e 0x18dc3b587e3161e) (w 0x13bc09e84fd0d66 0x9c00480f500d6 0x1ec407487d90062 0x5f43fd87ba8177))) (q (q (w 0x9c01880bb002e 0x3263e780090fb2 0x3c629c844f06bd 0x1ac435987150ed6) (w 0x2403584ef027a 0x32601387d90192 0x284c5648025078d 0x30c41a8868f164a)) (q (w 0x1f3c06f801716c2 0x3d65208b0e804b 0xc8c38a884901a9 0x33c48581910656) (w 0x3c429a40398072 0x1d0c02f87110ec6 0x61c00480390f9a 0x4440f04039802e))))) (q (q (q (q (w 0x1eec58780f50ed6 0x94004806b0072 0x32406f80ed01c6 0xc401387d90176) (w 0xcec4c884048013 0x241c140258c86 0x9e1a8886a8013 0x154a018c1c70011)) (q (w 0x6dc25f86111726 0xc601887ce8073 0x2a8c31780471625 0x12fc03d4047852e) (w 0x7fc31e87bb0fa6 0xc43d8832d0012 0x27a449a896080bf 0x1f34321838310e2))) (q (q (w 0x2c6c3f0800900be 0x113444187e880bf 0x121c3d6854b072a 0x176401a870d0efe) (w 0x18fc1b687df0876 0x70456c8aed0f9a 0x12fc43881b30e52 0x1f8401887d308fe)) (q (w 0x2c6c02f863d0012 0x6cc0b74031802e 0x241c18035897e 0x2658d80170062) (w 0x17640f5894f05a9 0x11c0d040318b4a 0x1a4149803080bf 0x1ee2eb81c480d3)))) (q (q (q (w 0x253a05dc6850dc5 0x326286828103ce 0x85a02fc12b00bd 0x2a06ac1e7136e) (w 0x2d144cf40ed87ca 0x3c62ec876d1062 0x1f6207ac7370f69 0x246c3e9410b838e)) (q (w 0x2a465e87de8283 0x55e00487d70066 0x10120acc5a50f15 0x1f3a0b4c70b0042) (w 0x55e3f087e302ae 0x1f5c0fb832f0ee9 0x145437081570012 0xcc3ef87e1113a))) (q (q (w 0x55e00487d70fc6 0x23543bf841109a9 0x5b622c87730eda 0xf3c2ec81570aea) (w 0x1f8c01987df0876 0x55e00487d70fc2 0x1f7c0ab85111139 0x1f5c3f087e30066)) (q (w 0x79417641578012 0x5c6140811b06ee 0x27e20abc63702ad 0xfb45b5418d8042) (w 0x64611d82bd07fa 0xe62055c5550155 0x12ac3eb41ab8d26 0x1ec407485070012)))))) (q (q (q (q (q (w 0x1f5c054817d0fb2 0x7063e781570012 0x2c17c831d18a1 0x2842e88a831536) (w 0x70400b41c588da 0x243eb87df079e 0xffc234826a8383 0x2b8c3f68a88838f)) (q (w 0x21e004808683b7 0x1f5c3e7853d0382 0xeb45f641c18012 0x1f6c43d872f033e) (w 0x4f431d86ab0d5e 0x30c40be87b101d2 0x243eb87cf02ae 0x5c3ef81c100d6))) (q (q (w 0x5043eb4017810e 0x5c3bd87ba82fb 0x107c00487d7079e 0x1eec3ef8b370f9e) (w 0x21400487d7002e 0x1f3c08580090fae 0x2adc444874a802f 0x3a428388b9027a)) (q (w 0x243eb87d1021e 0x2b7c30f8c32810b 0x29413d8b5f043a 0x2a6c005838903f2) (w 0x155c2b9893107e6 0x209a085c3131942 0x3140638b071742 0x7cc0d2844d035e)))) (q (q (q (w 0x42c3ed859502f2 0xc4c65087d7079e 0xe1c5ad410b8f9a 0xa8432788bd0c8e) (w 0x2f5c28387cd0216 0x232a085c7e30fae 0x42a0e0c053074e 0x55c04287b10c6e)) (q (w 0x1f7c00b87d90986 0x98c04a410b8012 0x1b7426581890316 0x142415e85971736) (w 0x6545cd8190812b 0x1b1c3af869b012a 0x1d3c3fe806710f2 0x1fdc11d84cf0956))) (q (q (w 0x45428488330976 0x1f7c1e7810b0f76 0x21c3ec80090fae 0xff41f684ee80cf) (w 0x1d3a043c45705ea 0x43c0438c0503c2 0x141c11d87f51152 0x16741e583cf129a)) (q (w 0xcc3ef808500d6 0x2400b87d70fc6 0x19e31b80670fb2 0x1ad434381450029) (w 0x2314609851106ce 0x1aac358887b0e2a 0x24dc0b28119021e 0x1f7c19680e90fa2))))) (q (q (q (q (w 0x232c0c387d70066 0x2427e83450f5a 0x5600b815700ce 0x1ec420c85190c1d) (w 0x19ac0048313002a 0x327c27e815700ce 0x5600487d70fc6 0x20a2042c8a10d51)) (q (w 0xd143ff85f7023a 0x6b423a84c10572 0x24dc09e87ad00a6 0x19ac3d880e9010a) (w 0x1f7c1e7815700ce 0x243eb87e30066 0x10642024085802a 0x14cc3ed40879052))) (q (q (w 0x11bc30b85730bae 0xa8404385c7159e 0xc4c0428c77038e 0x1f7c0ab80670cd6) (w 0x243eb87e30066 0x312c5ab4085802a 0x31dc38b868704a6 0x1ec43a7806101c6)) (q (w 0x17d411d87f50956 0x2143dd81151066 0x55c033866b002e 0x1f8c01987df079e) (w 0xc1c00a80090fae 0x2631b8017071e 0x2ba00ac3891581 0xa3c3f740179072)))) (q (q (q (w 0x2a43e7403388c2 0x14d2033c7e300c3 0x115c45340858e82 0x262c24f408789d2) (w 0x323c38880df1146 0x1c4204ac46310c6 0x189456f40e380fe 0x11cc20240e9951a)) (q (w 0x20450586128217 0x47611582b30b8a 0x198a0a2c9450015 0x6020abc5df0a16) (w 0x604005418989fa 0x27a44b589608317 0xaa41f841918c86 0x12fc0b741958276))) (q (q (w 0xc444af836282df 0x10120e3cc030a1e 0x148402f41df96d2 0x27f430286e083c3) (w 0x17ca0f2cb3113ba 0x72c45d41e78636 0x7be62a815c83d3 0x9ca0f9c5271585)) (q (w 0x119405b41f5966a 0x1dc2032c0650526 0xdac11841f789d2 0x28423685d118aa) (w 0x2524536840483f3 0x31540cc800a83ff 0x52c64a808100fa 0x2e5c122414b8e86)))))))) (q (q (q (q (q (q (q (w 0x52c294860b045a 0x79425189708297 0x241a9865c8333 0x81e00482a28403) (w 0x16b4305820f8462 0x155430681cb02d6 0x3aa0b5c0090c7e 0x195455942118012)) (q (w 0x74406c82c71036 0x93a06cc0ab0ace 0x1b416d42138012 0x1b600482a103f6) (w 0xd4c3f9862f05c1 0x7a20fdc0090202 0x242e0863f05ae 0x8561c7830483d3))) (q (q (w 0x7440c5421b85c6 0x6f20c5c47f0786 0x231c13486890182 0x20840058071041a) (w 0x2a8c02f8047009a 0x190c23f83c303a2 0xb0c0f78c550256 0x13650980478012)) (q (w 0x11fc24a81d115b1 0x2407d81030016 0x6f6171830480bf 0x8020e8c0090f29) (w 0x5dc39c421d9056 0x1ab442489b31662 0x1c5407080e71062 0xe540c7870d0e22)))) (q (q (q (w 0x80432e87b10642 0x2b7c3ef8625044e 0xdb42e0857302d6 0x240e987cf0fc2) (w 0x2822111c2130f9a 0x174c07384eb022e 0x8b6190818f0d02 0x17642128501110e)) (q (w 0xdf42fc863f0fbe 0x16343d8845f06da 0x40c016422f8012 0x8e600488ee805b) (w 0x17c17f8a5908f1 0x8b422f823901be 0x10ec2ec84250a02 0x21443dd837d0fbe))) (q (q (w 0x16343d8845f06da 0x17e42968679045e 0x84c3e687cf0446 0x17e00487e303a6) (w 0x17c2aa859901b1 0x19e442887bb045e 0x1f340e9847f06da 0x1f3c2fc852d0426)) (q (w 0x243f1822308be 0x90202fc00901d6 0x16d42ad822504fa 0x1de206cc00903a6) (w 0x176406c865d0642 0xdb431f87df0876 0x1f843e785af15da 0x6cc5c5804b077a))))) (q (q (q (q (w 0xd402d80fb0016 0x21c44f484bf170e 0x84c3e6805f0fb2 0x12e00487e308fe) (w 0x15fc30a405f837a 0x143c460842b089a 0x11c1b285ef0f76 0xef42af8647080a)) (q (w 0x804660828d05c2 0x14b4080835311ae 0x1f7c2ce85c10f9e 0xb0c02587e303d2) (w 0x366004805f0f9a 0x10142bf844d017d 0x191432383bd1182 0x1eb42e0865d1426))) (q (q (w 0x12c3dd81bb0066 0xa406c87cf0a5a 0x1f8c02f87cd0586 0x11c24e40338012) (w 0x11fc0148033008f 0x1f8c0f4852d0096 0x2402f87cd0586 0x277459881988067)) (q (w 0x1c543b5825901aa 0x1ac435988310daa 0x2fe2ce86a90d5e 0x44446782271749) (w 0x1eea0ccc50f06e2 0xcc1908199008e 0x4f448e80df0052 0x3643d880bf137a)))) (q (q (q (w 0x1f7c02f87cd0586 0x1ac3f1847f03d2 0x243e7852d0096 0x59c38b89708067) (w 0x1404548878909d6 0xc042ec82210a16 0x117c2d28291067e 0x265403d8712808f)) (q (w 0x1f3402fc36d10c2 0x1f7c31f8555000e 0x19e42c687b1008e 0x1f3c148852d00d6) (w 0x243f0845f0b4a 0xce02587e30066 0xdb431f8ad70fbd 0x6cc3e687e115b2))) (q (q (w 0x64401a80fb0016 0x1f6443889e9097e 0x1f8c23f87cf0066 0x7fa019c0090096) (w 0x1eb43dd810903e6 0xeb40348319106a 0x235c3e683a9073e 0xd2c13381010b1a)) (q (w 0x1f6422f85a500d6 0x2ea01ac0090152 0xbbc36885891062 0x240425e40478596) (w 0x18b427b8c8b0252 0x1ee004847f0c46 0x140427587871711 0x37c66a88db05fe)))))) (q (q (q (q (q (w 0x6fc40d807b05c2 0xf241e683d3008e 0xc64144834d0f76 0xd2c2ab803103d6) (w 0x117c06485d90b56 0xd43d8806b0b4a 0x1f640e887e10fbe 0x1f8c02580330152)) (q (w 0x2413340358012 0x11c01a87cc808f 0x62c24e40358066 0x241a5847f1036) (w 0x2ee31f87b880f7 0x149444281530315 0x26d405d813f1426 0x2423f807b03b2))) (q (q (w 0x33540c4800a80f7 0x1ec06f80fb0206 0x1f3444587bb08fe 0x7443f0845f008e) (w 0xd400480a90fb2 0xce3f180330096 0xd60048bd7012d 0x1f543e682d10fc1)) (q (w 0x141c01a87df000e 0x3a201ac00903a6 0x240e9866b0ae6 0x1f7c09a80968097) (w 0x6bc051407b8012 0x1cec0bf81ff130a 0x6b41a981fb0eba 0x150c3d940a38012)))) (q (q (q (w 0x124c0d7800b0932 0x6b40e9881b11de 0x28c4dc885b0012 0x1f3401181d30156) (w 0x16644948503000e 0x2f2051c0090aaa 0x243c4dc800b0132 0x28c06f810101f6)) (q (w 0x1664494802303a6 0x321c3d681ad0aaa 0x1f8400387cd06da 0x251c3dd80090096) (w 0x1ec00387cd0236 0xcc3eb80350fb2 0x8e3e780090fc6 0xd600481010439))) (q (q (w 0x24545ed8c131465 0x1acc5958b35027a 0x12dc3a5876b0e2e 0x1ac283823b016a) (w 0x170401a87b100f7 0x8ec2db89f08147 0x1ac283807b10ee 0x1f84004845f0522)) (q (w 0x122c29684c30146 0x1f3c3f180330fae 0x38c1cc40a38046 0x16442d3827d0fbe) (w 0x11a42f784430c2e 0x189c32282f30c16 0x2c4463c87bf0642 0x122c2ab85c10cd6))))) (q (q (q (q (w 0x8c3e780330fae 0x243f180a30fb2 0x30c11e89c28147 0x144438887810bfe) (w 0x1f7c44e807f0bb2 0x2dfc1488557000e 0xc1400485a500d6 0x1f8401987d70916)) (q (w 0x8e3e780230146 0x1f7c08d80070f99 0x117c2838be713e2 0x2f63f080a38012) (w 0x2a43ec821103a2 0xcc3f187d70046 0x241a189ae8047 0x30e19a89988067))) (q (q (w 0x271a06cc0091271 0x147405840e9858e 0x12140ff40b18a46 0x9942b341898012) (w 0x8c32685990156 0x7da0ccc00903a6 0x76448b41b38f5e 0x1bc62441bb8012)) (q (w 0x8c4036800b0786 0x231c1a081a5023a 0x242b981d30202 0xb6004802c80db) (w 0x23ac399865114a5 0x31bc50d8019143e 0x1b43d688cb08c2 0x8c24581130f76)))) (q (q (q (w 0x1f7c0f887b106da 0x1eea037c00902d6 0x1b442487a9038e 0x232c38187050666) (w 0x4ec27d89ef103e 0x8c0b587df00de 0x2f7a037c7b106da 0x4764d9839512be)) (q (w 0x20c438a876b04be 0x1ac435988010eda 0xdb403786a90d5e 0x8c0b587df04ba) (w 0xa0c34b880480df 0x218450c828b0026 0x2c02009c7170d46 0x1ccc3d483ef0ade))) (q (q (w 0x31bc50d80190026 0x1b43d688cb08c2 0x122c08981170f76 0x8c0b587df04ba) (w 0x4e004806f0f62 0x232c1f5806d01fd 0x4c09d406d82d6 0x4e3d8806f00da)) (q (w 0x1c543b581050239 0x1aa435886b31062 0x39c067406d84ba 0x4c2768335031e) (w 0xe3c1b6867700da 0x8c0b587df0c9a 0x3ac3e740138fb2 0x1f84004801300db))))))) (q (q (q (q (q (q (w 0x1ea452481ec8027 0x210c40b85bb0a02 0x10ec3ef814710b2 0x140a037c45f06fa) (w 0x1bc2aa85990316 0x1eec41687b1118e 0x117c011888b06da 0x4e00487d90026)) (q (w 0x4c037c2110f9d 0x16d421886528027 0x44c4a5861f0aca 0x174c29680230212) (w 0x28cc2f1870f1016 0x64c1b68393072a 0xcd40e985730dca 0x1ec401182110f9e))) (q (q (w 0x5ac3ef80130f4a 0x33e00487d70fc2 0x166431f8bc50ecd 0x175c2ec87df0aaa) (w 0xcd425f847f0726 0x243d287b10046 0x4e06787d70026 0x20ec29089b50111)) (q (w 0x14b41b083790f76 0x4e009806e819f 0x2403687d918ea 0xc844a481c080df) (w 0x1c3435483950276 0xdb43dd86a70352 0x24080811b128e 0x414526881e820b)))) (q (q (q (w 0xdb400980230236 0x4d4009406f80de 0x175c30041058fbe 0xb043578463052a) (w 0x6bc021813b0f5a 0x13dc101822500a6 0x106c2ea881b0486 0x2ac0cc85030b6a)) (q (w 0x193408285550b32 0x4c08d81d30046 0x1b4004806f0fc2 0x13c00540138012) (w 0x5fc103814f0462 0x18340808485027e 0x72c2aa85a70376 0x8c2021c0090c7e))) (q (q (w 0xf6c040844b0be2 0x148c23580a10292 0x62447a8549030a 0x240db8101090a) (w 0x1b610d8012809f 0x11340c4819703e5 0x235465783f50f5a 0x4c450d86d70032)) (q (w 0x1e943ec806b0916 0x69c080859d03d6 0x2408b81090f62 0x2c7c28080da80df) (w 0x257c173823506e6 0x1b543b580d5042e 0x1abc35988011062 0x974177813d0d52))))) (q (q (q (q (w 0x1bc2ce81eb00d6 0x1f640f588c90f76 0x1be00487b10f4a 0x5a055c1eb0d29) (w 0x11b42e88a83136a 0x29b40c489010142 0x2ac57187ad0576 0x23243dd81a700de)) (q (w 0x12143d287d90202 0x5e00481eb0f62 0x1eb4089850f03b5 0x10c0d381b10f76) (w 0x1b43e780170fbe 0x1f6400980230aae 0x5e00487b10f4a 0x117c2d2806b00bd))) (q (q (w 0x1f7c2aa863f0522 0x5c3f08013177a 0x243d887a50fb2 0x1eac2ac85768087) (w 0x1a42ec867304fa 0x1ac32680311116 0x7ac242845f0b4a 0x1f6400980230012)) (q (w 0x1f3c00b87e10f4a 0xc600487b10086 0x1eec463818b11ad 0x5c3f0845f1116) (w 0x1f7c3d887a50fb2 0x296a00bc0090062 0x1b5c424895f1422 0x4f44de8131135a)))) (q (q (q (w 0x242ce81eb00d6 0x1184376829a8063 0x85c29c81e5046a 0x1b543b580d50596) (w 0x1aa435786b31062 0x10e2ce81eb00d6 0x1ac02180310275 0x8c2ab80c309da)) (q (w 0x2df2018c013002e 0x642c486d90d96 0x23fc475876b07a6 0xc422f88d11672) (w 0x1ac2ab81eb0b3a 0x5c01184ed0026 0x3a400540198012 0x6ec2928add123e))) (q (q (w 0x155423f85a70346 0x19fa018c0090c7e 0x1acc418890b02ae 0x1dac3af80e101ce) (w 0x16944688b3911b6 0xb8c1d180310fc2 0x13b40b0801300d6 0x643ef80170046)) (q (w 0xf4c01d40198fae 0x2df4364867b0126 0x1ac409980e101ce 0x19f438087030daa) (w 0xe43dd87ad0226 0x7ac03586710306 0x1f82018c0090b3a 0x1f3c0678031153e)))))) (q (q (q (q (q (w 0x7ac2b684bf0186 0x4c01185570b3a 0x1f6425f802d002e 0x247a00bc7d70032) (w 0x259c0b4849902b6 0x12fc00b87df0c7e 0x1f5c23f80190fb2 0xf6c16040178012)) (q (w 0x31200cc0710082 0x76c3d682bb08da 0x251c28387cf0f76 0x6ec00c811b18ea) (w 0x1f7c2aa85a70bd6 0x204c20280131652 0x128429684c313f2 0x2f40048101002e))) (q (q (w 0x1c8a00cc013002e 0x4ec3d086a90bae 0x213a016c36d0236 0x11d4031861909a6) (w 0x23d40c2808d0576 0x1f3c3388485036a 0x18342d381bb00da 0x5c59487df0aaa)) (q (w 0x643ec818d0026 0x2522018c0090202 0x1eb43848b930642 0xdb433a82f104d6) (w 0xe3c080811b0c9a 0xa441a387bb0352 0xe600487e100d6 0x1ff4174842f163d)))) (q (q (q (w 0x1ccc39585bb0e0a 0x9141d68c0d0e4e 0x1eb404684630466 0x251c5bf87bb009e) (w 0x1f842d2811b00d6 0x12140c28af3125e 0x63401c87cf036a 0xc400c87d90202)) (q (w 0x1f7c2aa80230c9a 0x2400980171652 0xc627688568033 0x2c1188a5d0091) (w 0x101426c815302aa 0x2c42aa85a70376 0x188430e860d1072 0xf6c3e540398012))) (q (q (w 0xc7c0a882eb0016 0x17ac30c83a114ba 0x1874311803908d2 0x19c42aa81bb0236) (w 0x1eec41c80310fb2 0xb43e7860d128e 0x1f7c00c87b10b4e 0x4c03580171652)) (q (w 0x2435488010046 0x12040f384048073 0xf9c2f685eb0462 0x155435488010072) (w 0x251c3dd80b10c1a 0x1ec42d380310fb2 0x4c59487df0032 0xe60048023002e))))) (q (q (q (q (w 0x1eb423a80f30845 0x19c408d803915c6 0x1eec41c80310fb2 0xb43e7860d128e) (w 0x1f7c00c87b10b4e 0x4c03580171652 0x2c5201cc0090046 0x251c41d80390042)) (q (w 0x1f64035802d0f9e 0x643d885a70062 0x5c0098b290fbe 0xde455d402d8046) (w 0x17545e889048063 0x10bc55e82330512 0x1aa422c88010ffa 0x2dfc08d813b106a))) (q (q (w 0x22c41d685a500d6 0x2ca43ef864d0aaa 0x8c05187d9031a 0x4c00b802d0fc2) (w 0x2c7c119801c8073 0x2c17489ab0132 0x157c170881b058a 0xe441d8b7f0786)) (q (w 0x1aa43fe842f1002 0x1eec22680f308b2 0x20743e7806b0062 0x1e0c18187ad0236) (w 0x1abc36a872f0b4a 0x8c05187d9031a 0x643d8802d0fc2 0xe60048013002e)))) (q (q (q (w 0x75c482827d0039 0x28417d82e1037e 0x3cc01c8a95080a 0x20d41f8844d0792) (w 0x1eec3e78b290fbe 0x63440e80311076 0x643d880a30fb2 0xc0c3d686a91002)) (q (w 0x1f842d280230f06 0x1abc36a872f005a 0x46c009806b0276 0x17f200ec009002e) (w 0x112c2eb86651136 0x169448185bd0792 0x1abc3c186a91062 0x28b201cc06b0276))) (q (q (w 0x39c00d8abd0512 0x28401c84590af2 0xeb454a8b93080a 0x10bc18187ad003a) (w 0x1ff436a872f0f06 0x4ec35486af1002 0x2dfc08d848b0aae 0x1eec0c688290b4a)) (q (w 0x28c3ec806b0062 0x1ec401687e10046 0x6e00980170032 0x7601084711319) (w 0x2f2c2fe86610949 0x2dfc0b882e906e6 0x46c21785a500d6 0xfc5c181a08043))))))))) (q (q (q (q (q (q (q (q (w 0x20a4010844d011e 0xc0c3d68099003a 0x1ff436a872f0f06 0x2c35486af1002) (w 0x37c07d810316ea 0x28c3ec883b0036 0x169403580310f76 0x8c01687e1103a)) (q (w 0x46c00c87b10026 0x142009c009002e 0x2941ef81ff00e6 0x5241188015040a) (w 0x49c0d4810102fe 0x4c04b40158012 0x50c3d740178012 0x13740fb83270d6e))) (q (q (w 0xdc42c0893309d2 0x1343dd40198a1e 0x1ec4080828d0032 0x9741c780170586) (w 0x1f6401180070fbe 0x2400987cd0322 0xe9409285f68033 0x8340f785c50566)) (q (w 0x2432182c3000e 0x18642ae86168037 0xa9c0f782e104ea 0x113400d822b062a) (w 0x42401783d3114e 0x1eb406f80e1023e 0x4f44de891d0f76 0x13b405f8933127e)))) (q (q (q (w 0x19dc00c8161066a 0x167403582c30c9a 0x11fc00387df002e 0x1f5c0c887d9071e) (w 0x2401180130f9a 0x6cc54840198fc2 0x117c2ec89cd04ba 0x64148845f0192)) (q (w 0x5c2ce806b0046 0x6443ec80070fbe 0x2400987cd0fae 0x2400987cd0412) (w 0x7e415381c48033 0xa3406c814b18aa 0x1ec408481a50202 0x1ec3fa81790bae))) (q (q (w 0x16741618507167a 0x1fdc3dd852d0942 0x1f3400387df079e 0x5c03580190026) (w 0x2a94481401b8012 0xa4419f845f0ed2 0x21c1fe801b0fc2 0x1ac01189110796)) (q (w 0x641e780170b3a 0x4c3e680070fbe 0x9dc005401b8012 0x6a43a182c3002a) (w 0x120449040158012 0x6340d48ac1015e 0x4ea00ec0090202 0xd6c00e81090f8a))))) (q (q (q (q (w 0x63462a8829002a 0x1f7c1618101051a 0x128400b806b000e 0x1f6400987cd0032) (w 0x101200ac0090036 0x38c022401d82aa 0x72010c59d051e 0x20a40d6819d0242)) (q (w 0x13c42068652803b 0x145428884671016 0x4ec3fa89030d56 0x315400e8230805b) (w 0x12045668070803b 0x92c04c80a1018e 0x75c15982e1169e 0xb0c0c68a17003a))) (q (q (w 0x6b423a80130f9a 0xecc0cf401d8012 0x1a1c6028a8100ba 0x29143fe876d0e5e) (w 0x73c35486af06ce 0x37c09e816517f2 0x4240878119003a 0xcd401087ad005a)) (q (w 0x1f743dd80150f62 0x1ac011848b0aae 0x641e780170b3a 0x4c3e680070fbe) (w 0x242fc801b0fb2 0x6fc08a89048037 0x40400a82e10f76 0x270c2b083210f62)))) (q (q (q (w 0x1f84148807f0e22 0x8c24585570036 0x5c2ce806b0586 0x4c3e680070fbe) (w 0x1f3410480090032 0x264c009c0090026 0x10142938278802b 0x23bc30e85cb01fa)) (q (w 0xd4c1ab85e915ce 0x2400988c7138a 0x28245088454802f 0x242c4718b3f135a) (w 0x7cc1dc8c988033 0x254c1578839098a 0x4c4e2812907ba 0x3dc4c7800b0132))) (q (q (w 0x6e004834b034e 0x6200ec0090691 0x6627184db140a 0x18b40e68bcf05c1) (w 0x17041a98adf02ea 0x74c2b980150fc6 0x85400487e10026 0x4c47287d28043)) (q (w 0x8c33680268047 0x863f080210f9e 0x26dc36f89ad13dd 0x1e9c198832510c2) (w 0xbfc0c787150e06 0x8e00987d3025a 0x1f3c3f081d111c9 0x4c3e98c6b0046)))))) (q (q (q (q (q (w 0x863e680210f62 0x1eec06f81131049 0x1f8c1a9801711de 0x1f5c296867909ca) (w 0x4c3e987cf18ea 0x1d9400c40178012 0x19434f86a10d5a 0x1f3200cc83f00ee)) (q (w 0x8e010845f01fe 0x48c4a1807d01d9 0xc2413e8231013e 0x87c6228339072e) (w 0x29c0d287071732 0xfa408689ad0d0e 0x181c24787ad00a6 0x17e447e88ff026e))) (q (q (w 0x1f8c22f852d098a 0x25343eb88c702c2 0x1c5c00987d3099a 0x1d843a2876b0d66) (w 0x2446887650f06 0x333c58189be804f 0x25343eb867906da 0x1f8c3e780130fa6)) (q (w 0xb8431186290c5e 0x1dac382802701be 0xd4c011801711a2 0x8426285f90f9a) (w 0x74c00987e30a5a 0xda200bc0090f9e 0x4343b586870e2e 0x23fc53c88d100b2)))) (q (q (q (w 0x1ec463584e7025a 0x4c3e987cf002e 0x3ac010845f0f9a 0x1f3c10a80178012) (w 0x12d413b89b48047 0x73c27e83c90966 0x1694035800914c2 0xd2c44587bb034e)) (q (w 0x222013c00908be 0x6c4da88391202 0x1eb403e80810106 0x231c00e8019030a) (w 0x222c3dd89c5034e 0x9c06f845f0696 0x1f8c3e9894d0fae 0x242968013098a))) (q (q (w 0x188c31784b88033 0x14b400984c505c2 0x1f7a00dc0090696 0x172c345865d0022) (w 0xf94057840509fa 0x76441c800b136a 0x37c00c801b03ae 0x231c0d389c5004e)) (q (w 0x222c3dd85a5098a 0x1f5c29687e30696 0x117c00987d3129a 0x139c46d40118012) (w 0x8c00887b118d6 0x4c3e9801700d6 0x4600a80210f9a 0x40200bc00905c1))))) (q (q (q (q (w 0x2407d40198012 0x7600481028037 0xb12010c0090585 0x240ec40238012) (w 0xb6004834a804f 0xd52017c00906a5 0x2443940318012 0xee00488c68073)) (q (w 0x196201fc0090bf5 0x2423d40418012 0x11600482288087 0x286a001c0090005) (w 0x2447840498012 0x13e00480ca809b 0x2462028c00911f5 0x242c640538012))) (q (q (w 0x17e00487be80bb 0x1a014c0090051 0x2446b40078012 0x19600484d680c7) (w 0x140a034c009131d 0x240e9406d8012 0x2600482ae80df 0x1f8a008c0110fb1)) (q (w 0x1bfa025c0110096 0x12a039c36d0226 0x2392025c215002a 0x1f4c02587cf00b6) (w 0x1f343f080110026 0x1f3c1b684530097 0x1de00887e300b6 0x6bc005819b0139)))) (q (q (q (w 0x271401d80691606 0x6b4290805b005e 0x1ec448a836880d3 0x1eb403987bb00d2) (w 0x1dbc24389d91022 0x1e8c38b87050d66 0x1f3c1b680770f52 0x1f7c2ec87e300b6)) (q (w 0x18d4008804b0876 0x5a034c0130fa6 0x1012011c2310046 0x161c1eb81fd041e) (w 0x8a039c63f0b0a 0x892011c04d03fa 0x1cc0118cbf04de 0x2d0c31f87e303aa))) (q (q (w 0x159420d83c5003e 0x12c2fc801300de 0x1a42aa859900da 0x1f3a00fc0131326) (w 0x7a011c7e300b6 0x1144605401f842a 0x4400f80228097 0x4c0be4011802a)) (q (w 0x84c008c7cd0022 0x8e00987d2803f 0x1ab442489cf11f1 0x299c38887150bc6) (w 0xdc44eb850f113e 0x93451f8230809b 0x16e010803b0016 0x1acc0888bb70865))))))) (q (q (q (q (q (q (w 0x16043d486c508fa 0xe542878375061a 0x112034c37106ba 0xa1c03481f5017e) (w 0x1341138b35072a 0x136035837106ba 0x11cc0418a6f06c9 0x170401281a50012)) (q (w 0x10ca004c0110256 0x1ac63587b1017e 0xa3c00487ac804b 0x7ba004c01f04fa) (w 0x3e40f180df0052 0x167403580211496 0x7c00880070fbe 0x5c013805a80d3))) (q (q (w 0x1ac421980df0052 0x5740f189590dae 0xbc004806906c2 0x167402687bb004a) (w 0x7c0108013098a 0x1f6400880070fbe 0x263f080230fc6 0x1992012cc5503c1)) (q (w 0x11d430b85d706e2 0x19ac13e828f0f5a 0x10cc35488310b82 0x7c011805118d6) (w 0x1365e789a6804f 0x6fc22e8987002e 0x9c1c88be30642 0x19ac010801306e2)))) (q (q (q (w 0x1c3ef859d0b82 0x1ac438a86af0daa 0x8c0288c6b0866 0x92013c01f0022) (w 0x2c443d68031035a 0x4400f8007051e 0x10422e804c804b 0x7bc11580310052)) (q (w 0x25645f181e3037e 0x1b5401387bb004a 0xcc219859d0d5e 0x14433585c118d6) (w 0x4c3f087df0fc6 0x8c00880070042 0x1dfa004c01f0012 0x1a416a836101e2))) (q (q (w 0x1f6453387bb098a 0x166c3f182910026 0x1c3ef85d9003e 0x255a009c0090022) (w 0x7840f181a918d6 0x1eec034836102ba 0x1f7c3f180130a0a 0x8c00880070042)) (q (w 0x5400f80090522 0x304236810a800f 0x1e00387d68013 0x1e003891b0045) (w 0x1c00880470f9d 0xa008c9b1000f 0x4dc0b380cd00b2 0x1f9458689ed001e))))) (q (q (q (q (w 0x143c4fb870d0d52 0xe3e687bb0226 0x1f6400180f50f91 0x18b450e80168007) (w 0x13f42eb85850302 0xfbc5448b010792 0x11fc399876b0f52 0x3e31f8461075a)) (q (w 0x4f41e3800d0091 0x1b7408b86b3080e 0x142c47588350e66 0x10ac2308a1f0a02) (w 0x7041d681a50f5a 0x5844e28063007e 0x4e00387e308fe 0x245409d80011359))) (q (q (w 0x26dc25182b10dbe 0x8dc38286b313b2 0xdb41ca832510c2 0x7944db84a28003) (w 0x2184000876b002b 0x280200fc36d072a 0x310425185350e6a 0xbfc0f28b3101ce)) (q (w 0x1e9c38280239092 0x4c3d8801f0f52 0xc8443080110fc2 0x4e200fc36d072a) (w 0x34202800b039a 0x42408b8b9f0176 0x1c1457289d916de 0x1eb41418045001e)))) (q (q (q (w 0x18c01f81c1034a 0x58400c803b138a 0xc8411b87e308fe 0x1f6c2ca87df0b22) (w 0x1e9a006c00706da 0x218438280010046 0x52000c36d072a 0x1ec4000876b0f52)) (q (w 0x21841ca801f001a 0x6008836d0fc2 0x363f1802f0025 0x2cc407381771641) (w 0xfba007c84905fe 0x18fc2308a8912e6 0x4ec3ef87ad0212 0x7041d68595034a))) (q (q (w 0x2714031800d007e 0x276400787b1005e 0x200445186ad1092 0x438687110e2a) (w 0x1f841b680110fc6 0x13c23f87cd0fb6 0x1f5c3e980070006 0xbc01f40018f9e)) (q (w 0x43ec4003800e 0x3602782128003 0x2e00d801d0015 0x6003800d0001) (w 0x1f62006cc370071 0x1fb40f240018002 0x3a009c3690616 0x1c5440086ad13b2)))))) (q (q (q (q (q (w 0x1bfa007c70d0e22 0x7940098763022e 0x3c4308369050a 0x174352400f86da) (w 0x1f343ed800f0f62 0x1c00085f90cf2 0x63e787d90fa6 0x4109804f0fb1)) (q (w 0x15461e4001800e 0x4ea007c0b70166 0x1aa429b8397015a 0xdb44fb88bf0e1a) (w 0x1c4e580008027 0xac0ee40018422 0xcdc20e803c802b 0x6e0038005078e))) (q (q (w 0x1c3ec804f0001 0x10bc21486ee8003 0x1a3429b82991736 0x4c11b825b117e) (w 0x1e3c5f4836d0ba6 0x408d85070f9e 0x7610987cc8027 0x172400a40138026)) (q (w 0x1c01a81fb093e 0x21406b8738802b 0x212a00fcb9b129a 0x141c143833100ae) (w 0xdbc1b386de8047 0x21244d9801e804b 0x1c542c188310d5a 0x1b7c59a870d0e22)))) (q (q (q (w 0x8c28384b71486 0x141c05a8023004a 0x642618014803f 0x12843f1801f0f62) (w 0x4c3e787e10002 0x44000894d0fa6 0x5602387cc8027 0x1eb435481630845)) (q (w 0x19b43dd81db123a 0x46c28387e3005a 0x8443f08015128e 0x1c4d880010026) (w 0x1e3c4208be88027 0xdb400980010a0e 0x1ec200cc01d0f9e 0x643f1805d003e))) (q (q (w 0x4c2fc86790f9e 0x44a687d30002 0x7610880198022 0x141c08d845f13e1) (w 0x54000801d0026 0x1fc2000c7d90032 0x1c3ed401389fa 0x11fc021812e802b)) (q (w 0x19ac02981de8033 0x148455a8a20803b 0x2200fc4bf08fe 0x20dc048809b054e) (w 0x29ec20e800b0372 0x21c40bd8a550072 0x11fc1c589e9170e 0x12fc003866b02e6))))) (q (q (q (q (w 0x8e0698a568013 0x24012ca570029 0xe3c3f180150046 0x5bc01240098002) (w 0x43f180090a42 0x1f5c00087e300c2 0x263f080150c66 0x19ac017887d0039)) (q (w 0x8e03a87cc803b 0x1f8a012c0070426 0x128401280278022 0x72012c0010012) (w 0x854012401d8352 0xae05486a48053 0x5400080290f9e 0x4015814c8053))) (q (q (w 0x1272015c009002a 0x30dc31087df0afa 0x37c08488a305ee 0x2794178871103c6) (w 0xe240108ad304e2 0x1c40838b0a805b 0x285c3ff8a83159e 0x11d40d682a7013e)) (q (w 0x1c1c4801d0042 0x16240e482e48063 0xd9c36f8c1311ba 0x301c41e8b2a8067) (w 0x12dc11d8032806b 0xee00a85a30012 0x1e460686fb001d 0x14545c7845b0762)))) (q (q (q (w 0xd4609869d0076 0x1eb4147802d06ce 0x7412987b10062 0x61c004866b00be) (w 0x401580470f9e 0x1ac00a85a30052 0x50400a86a5004a 0x2bb2004c7e10012)) (q (w 0x34400d865d0a82 0x2e1c25f800b14f6 0x295c003887113d2 0xe54430832104fa) (w 0x43f184870f5a 0x1f34004836d0fb6 0x24429800f800e 0x1eea00ac7cd06da))) (q (q (w 0x12fc00f80190026 0x295c31f87cd0002 0x1f7c007870d1062 0x4400387db002a) (w 0x1ac446a8194801f 0x255c36b80ef01ca 0x78c035895b076a 0xd8406e815d0fa6)) (q (w 0xa4446983970f76 0xb8c00482130b42 0x43ed800f0042 0x27a438d4013800e) (w 0x423f84bf0086 0xdc26888de802b 0x543e98433076a 0x5600387db0fbe)))))))) (q (q (w 0x37409e80e50fa5 0x141460487bb115e 0x12c60380150bb2 0xa44514806b12b6) (w 0x1ab43c182130b42 0x1c4c41888a3116a 0x1f6c009870d0e22 0x1c00780090002)) (w 0xf8fae 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224),(1,1139527817807265949),(3,229),(4,112),(5,14295408774),(6,76473081337668295946657942),(7,704577),(8,125),(11,103366039732372),(16,1499315),(17,1139536065151549622),(19,252),(22,35394407502057925760278839288794521617),(23,16980091037),(25,141574247461069803950238206437211037114374),(26,31435797845041965414195208),(28,16980091054),(50,118761551339654),(51,15100510272),(69,5313171257165546528828),(74,534854476440611328517734735889),(92,391848904930615304),(131,8523251546600273862791),(162,972894627433595012),(172,508966134272524305),(175,508942496047636500),(182,108505261770026767316869197),(213,34156139369251541522808880),(225,508962288599146537),(265,1499176),(287,34156213174254879589802025),(292,1013428677306998929),(538,508963938336628784),(576,117112150016204),(676,7859159739551926329478),(678,972894631258914949),(708,222653050953734),(720,125351909728297),(724,131957033566249),(796,1819630175680593964),(854,3449113),(857,3547417),(874,3481897),(880,222657145061452),(907,3547457),(915,508966136084504593),(1050,468418346275225608),(1102,62129319952471),(1154,3837138962656104988680),(1190,8322211925),(1240,1867901),(1249,1441214007528095785),(1258,21543182344),(1269,1261125007746564104),(1303,3837138962656104972296),(1320,626473226597592412882832957588),(1341,130307430326404),(1364,1477242807164370961),(1434,175926222905385),(1448,138003005079700),(1517,2398351474450225078278),(1528,1612350795918647383),(1563,8523220018653901873302),(1631,74357793388417197140197542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2694931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x4400780670001 0x3c2508022801f 0x4601380070002 0x16e431c40138426) (w 0x5b411f86e10e2e 0x2fc41e785110eea 0x10d43ed85d9113a 0x19c00982910b42)) (q (w 0x1c00780010012 0x6605c800e802b 0x19743568a7b13d5 0xe5c312862b0e22) (w 0x30dc1b08039197e 0x14093820b020e 0x190401080090bf2 0x1eb2002c0070022))) (q (q (w 0x12041908249012a 0x19424c854d002e 0x2c2d08021028a 0x4400c87bb000a) (w 0x16a403580150fbe 0x4c00482910bf2 0x1f4c00087e300ce 0x6e003800f129a)) (q (w 0x270c59a8bdb0279 0x4643d887170d66 0x2aa441a80030e66 0x168403383ad0922) (w 0x1f4c00087e300d6 0x6c009800f129a 0xe003800908c6 0x76003802f14a1)))) (q (q (q (w 0x19740df85b502b1 0x440108009002e 0x3841e88032803f 0x57c0458253005a) (w 0x1ec400f83210072 0x16840018b51003a 0x643dd80050016 0x1ac00a87df0022)) (q (w 0x19c14885f90b52 0x243d684630386 0x25343e987e30fb6 0x1c0008013001e) (w 0x424006865e8007 0x8439388350b6a 0x24231806b0022 0xc842da81aa801b))) (q (q (w 0xeb45a8865b0cae 0x118c0018547001a 0x1400585a10f5a 0x543ef80190f76) (w 0xa442fc85a900d6 0x1f8c03380130012 0x3c4a687d30002 0x30da001c0070036)) (q (w 0xc8401c89c313aa 0x3600880210012 0x1b542c487130c71 0x241410c8a2f0232) (w 0x5c3d881bf006a 0x2c001800d0a92 0x1f7c00c87bb000a 0x16842d4806b002a))))) (q (w 0x19c3e980130522 0x17e4000894d0fc6 0x44010800f0012 0x1c4d880070fb6) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h28 h36 h44 h58 h59 h60 h63 h64 h92 h110 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2694931 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z971,(R u101 Z1891 101),(R Z2883 u64 64)⟩,⟨Z287,Z1189,(R u121 Z2096 121),Z3321⟩,⟨Z504,(R (R u92 (R Z1443 u76 76) 92) u124 124),(R u63 Z2385 63),Z3577⟩,⟨(R Z721 u110 110),Z1584,Z2630,Z3828⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1033 92),(R Z1957 u110 110),(R u121 Z2937 121)⟩,⟨Z335,Z1215,Z2170,Z3395⟩,⟨Z550,Z1500,Z2415,Z3641⟩,⟨Z775,(R u92 Z1643 92),Z2660,Z3881⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1105 85),(R u101 Z1996 101),(R u121 Z3040 121)⟩,⟨Z402,Z1234,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3458⟩,⟨Z625,Z1532,Z2471,Z3680⟩,⟨Z894,Z1757,Z2790,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u21 Z1142 21),(R u36 Z2029 36),(R u63 Z3231 63)⟩,⟨(R u12 Z460 12),(R Z1339 u122 122),Z2339,Z3522⟩,⟨Z671,Z1553,Z2586,Z3759⟩,⟨(R Z934 u81 81),(R (R Z1813 u97 97) u100 100),(R u63 Z2815 63),(R (R Z4162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z981,(R u37 Z1906 37),Z2888⟩,⟨Z293,Z1195,(R Z2112 u97 97),Z3327⟩,⟨Z512,Z1447,Z2389,Z3602⟩,⟨(R Z746 u16 16),Z1596,Z2643,Z3832⟩⟩,⟨⟨(R u65 Z70 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨(R Z349 u69 69),Z1219,(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨Z556,Z1506,(R Z2429 u127 127),Z3651⟩,⟨Z807,(R u92 Z1651 92),Z2677,Z3886⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1109 85),(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨Z406,(R u121 Z1274 121),(R u37 Z2278 37),Z3488⟩,⟨Z647,Z1538,(R Z2482 u110 110),Z3719⟩,⟨Z899,Z1765,Z2794,Z4050⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1156 85),Z2045,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u12 Z471 12),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2343,Z3545⟩,⟨(R Z692 u16 16),Z1558,(R Z2592 u122 122),Z3763⟩,⟨Z944,(R u36 Z1834 36),(R Z2829 u53 53),Z944⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z995,(R u37 Z1911 37),Z2906⟩,⟨Z300,Z1200,Z2145,Z3337⟩,⟨(R u12 Z517 12),(R u85 Z1475 85),(R u63 Z2394 63),Z3616⟩,⟨Z751,(R (R Z1627 u16 16) u28 28),Z2647,Z3868⟩⟩,⟨⟨(R u1 Z90 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1971 37),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z375 u16 16),Z1223,Z2214,Z3437⟩,⟨(R u12 Z567 12),Z1514,(R (R Z2456 u44 44) u64 64),Z3658⟩,⟨Z817,(R u36 Z1724 36),(R (R Z2698 u100 100) u124 124),(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨Z139,Z1128,(R u36 Z2017 36),(R u58 Z3177 58)⟩,⟨(R u65 Z434 65),Z1305,(R u101 Z2316 101),Z3508⟩,⟨Z656,Z1542,Z2486,Z3733⟩,⟨Z922,(R u36 Z1774 36),Z2799,Z4116⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1166 85),Z2052,Z3310⟩,⟨(R u12 Z475 12),(R u92 Z1372 92),Z2349,Z3563⟩,⟨Z698,(R u63 Z1563 63),Z2604,Z3789⟩,⟨Z956,(R (R u36 Z1842 36) u44 44),Z2851,Z956⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1015 u28 28),(R u101 Z1935 101),Z2910⟩,⟨Z331,Z1205,(R (R Z2166 u110 110) u122 122),Z3378⟩,⟨(R u12 Z521 12),(R u85 Z1488 85),Z2404,Z3620⟩,⟨Z771,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u36 Z2653 36),Z3876⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1080 21),(R u101 Z1986 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨Z384,Z1227,Z2220,Z3451⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1525,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3665⟩,⟨(R Z824 u76 76),(R u36 Z1728 36),Z2766,Z3973⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u21 Z1132 21),(R u36 Z2023 36),(R Z3206 u122 122)⟩,⟨(R u65 Z449 65),(R u92 Z1325 92),(R Z2325 u110 110),Z3515⟩,⟨(R Z665 u69 69),Z1546,Z2560,Z3749⟩,⟨Z929,Z1809,(R u63 Z2811 63),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨Z262,(R u85 Z1171 85),(R Z2060 u100 100),(R (R Z3315 u124 124) u127 127)⟩,⟨Z492,(R u92 Z1421 92),Z2354,Z3570⟩,⟨Z709,(R u63 Z1572 63),(R (R Z2618 u49 49) u59 59),Z3821⟩,⟨Z967,(R u37 Z1875 37),Z2859,Z967⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z972,(R u101 Z1895 101),(R Z2884 u64 64)⟩,⟨Z288,Z1190,(R u121 Z2100 121),Z3322⟩,⟨Z505,(R (R u92 (R Z1444 u76 76) 92) u124 124),Z2386,Z3578⟩,⟨(R Z722 u110 110),Z1585,Z2639,Z3829⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1035 92),Z1958,(R u121 Z2938 121)⟩,⟨Z336,Z1216,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3399⟩,⟨Z551,Z1501,Z2417,Z3644⟩,⟨Z776,(R u92 Z1644 92),(R u36 Z2663 36),Z3883⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1106 85),(R u101 Z1997 101),(R u121 Z3041 121)⟩,⟨Z403,(R u121 Z1265 121),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3460⟩,⟨(R Z643 u5 5),Z1533,Z2478,Z3689⟩,⟨Z896,Z1758,Z2791,Z4039⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1143 21),(R u36 Z2030 36),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u12 Z462 12),Z1341,Z2340,Z3524⟩,⟨Z677,Z1554,(R Z2588 u122 122),Z3760⟩,⟨Z936,(R (R Z1814 u97 97) u100 100),(R u63 Z2823 63),(R (R Z4165 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z982,(R u37 Z1907 37),Z2897⟩,⟨(R Z294 u69 69),Z1196,Z2117,Z3328⟩,⟨(R u12 Z513 12),(R u21 Z1449 21),(R u63 Z2390 63),Z3613⟩,⟨(R Z747 u16 16),(R Z1601 u127 127),Z2644,Z3854⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1060 85),(R u37 Z1962 37),(R u121 Z2942 121)⟩,⟨Z353,Z1220,(R (R Z2196 u41 41) u59 59),Z3433⟩,⟨Z557,Z1511,(R Z2432 u127 127),Z3652⟩,⟨Z811,Z1656,Z2680,Z3897⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1110 85),Z2009,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u1 Z408 1),(R u121 Z1277 121),(R u37 Z2285 37),Z3495⟩,⟨Z648,Z1539,(R Z2483 u110 110),Z3721⟩,⟨Z901,(R u36 Z1770 36),Z2796,Z4055⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u85 Z1157 85),Z2046,Z3304⟩,⟨(R u12 Z472 12),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2344,Z3547⟩,⟨(R Z693 u16 16),Z1559,(R Z2593 u122 122),Z3764⟩,⟨Z945,(R u36 Z1837 36),Z2838,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1010 u28 28),(R u37 Z1913 37),Z2907⟩,⟨Z305,Z1201,Z2152,Z3339⟩,⟨(R u12 Z518 12),(R u85 Z1481 85),Z2395,Z3617⟩,⟨Z757,(R (R Z1628 u28 28) u64 64),Z2648,Z3873⟩⟩,⟨⟨(R u1 Z91 1),Z1076,(R u37 Z1972 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨(R Z377 u16 16),Z1224,Z2217,Z3439⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1515,(R (R Z2457 u16 16) u44 44),Z3660⟩,⟨Z818,(R u36 Z1725 36),(R (R Z2699 u100 100) u124 124),Z3965⟩⟩,⟨⟨Z141,Z1129,Z2019,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u65 Z437 65),(R (R Z1309 u25 25) u28 28),(R u101 Z2317 101),Z3510⟩,⟨Z657,Z1543,(R Z2487 u110 110),Z3742⟩,⟨Z924,(R u36 Z1775 36),(R Z2802 u117 117),(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u85 Z1167 85),Z2053,(R (R Z3311 u124 124) u127 127)⟩,⟨Z476,(R u92 Z1373 92),Z2350,Z3564⟩,⟨Z700,(R u63 Z1566 63),Z2613,Z3791⟩,⟨(R Z957 u17 17),(R (R u36 Z1843 36) u44 44),(R (R Z2853 u117 117) u127 127),(R Z957 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1017 92),(R u101 Z1937 101),Z2911⟩,⟨Z332,Z1206,(R Z2167 u122 122),Z3384⟩,⟨(R u12 Z522 12),(R u85 Z1490 85),Z2409,Z3632⟩,⟨Z772,(R u92 Z1633 92),Z2654,Z3877⟩⟩,⟨⟨Z113,(R u21 Z1081 21),(R u101 Z1987 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨Z396,Z1228,Z2221,Z3452⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1527,Z2466,Z3666⟩,⟨(R Z826 u76 76),(R Z1737 u33 33),Z2767,(R (R Z3978 u60 60) u124 124)⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1133 21),(R u36 Z2024 36),(R (R Z3207 u110 110) u122 122)⟩,⟨(R u65 Z450 65),(R u92 Z1326 92),Z2330,Z3517⟩,⟨(R Z668 u69 69),Z1547,Z2579,Z3752⟩,⟨(R Z930 u81 81),Z1810,Z2812,(R (R Z4145 u60 60) u124 124)⟩⟩,⟨⟨(R Z270 u5 5),Z1180,(R Z2062 u100 100),Z3317⟩,⟨Z495,(R u92 Z1422 92),Z2355,Z3572⟩,⟨Z714,(R u63 Z1573 63),(R Z2619 u59 59),Z3823⟩,⟨Z968,(R u37 Z1879 37),Z2869,Z968⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z979,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2885 u64 64)⟩,⟨Z289,Z1191,(R u121 Z2102 121),Z3323⟩,⟨(R Z506 u76 76),(R (R u92 (R Z1445 u76 76) 92) u124 124),Z2387,Z3579⟩,⟨(R Z723 u110 110),Z1587,Z2641,Z3830⟩⟩,⟨⟨(R u65 Z68 65),Z1038,(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨Z343,Z1217,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3417⟩,⟨Z554,Z1503,Z2421,Z3645⟩,⟨Z805,Z1646,(R u36 Z2666 36),Z3884⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1107 85),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨Z404,(R u121 Z1268 121),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3465⟩,⟨(R Z644 u5 5),Z1536,Z2479,Z3708⟩,⟨Z897,(R (R Z1760 u97 97) u100 100),Z2792,Z4040⟩⟩,⟨⟨(R u12 Z158 12),(R u21 Z1144 21),Z2031,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u12 Z463 12),Z1358,Z2341,Z3525⟩,⟨Z681,Z1556,(R Z2589 u122 122),Z3761⟩,⟨Z941,(R u36 Z1822 36),(R u63 Z2824 63),Z941⟩⟩⟩,⟨⟨⟨Z35,(R Z985 u81 81),(R u37 Z1908 37),Z2898⟩,⟨(R Z296 u69 69),Z1197,Z2135,Z3333⟩,⟨(R u12 Z515 12),(R u21 Z1455 21),Z2391,Z3614⟩,⟨(R Z748 u16 16),(R Z1603 u127 127),Z2645,Z3861⟩⟩,⟨⟨Z87,(R u85 Z1062 85),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨Z372,Z1221,Z2201,Z3434⟩,⟨Z558,Z1512,Z2435,Z3654⟩,⟨Z812,Z1712,Z2686,(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1111 85),Z2011,Z3158⟩,⟨(R u1 Z411 1),(R u121 Z1280 121),(R (R Z2299 u41 41) u61 61),Z3500⟩,⟨Z650,Z1540,(R Z2484 u110 110),Z3722⟩,⟨(R Z908 u17 17),(R u36 Z1771 36),Z2797,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z173,(R u85 Z1158 85),Z2047,Z3305⟩,⟨(R u12 Z473 12),(R (R Z1366 u28 28) u59 59),Z2345,Z3550⟩,⟨(R Z694 u16 16),(R u63 Z1560 63),Z2594,Z3784⟩,⟨Z946,(R (R u36 Z1839 36) u44 44),Z2839,Z946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1013 u28 28),(R u101 Z1932 101),Z2908⟩,⟨(R Z323 u5 5),Z1202,Z2158,Z3341⟩,⟨(R u12 Z519 12),(R u85 Z1482 85),(R u63 Z2399 63),Z3618⟩,⟨Z763,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u36 Z2650 36),Z3874⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1077 21),Z1983,(R u58 (R u57 Z2952 57) 58)⟩,⟨(R Z378 u16 16),Z1225,Z2218,Z3447⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1516,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3661⟩,⟨Z819,(R u36 Z1726 36),Z2753,Z3966⟩⟩,⟨⟨(R u12 Z146 12),(R u21 Z1130 21),Z2020,Z3193⟩,⟨(R u65 Z443 65),(R u92 Z1317 92),(R u101 Z2320 101),Z3512⟩,⟨Z660,Z1544,(R u121 Z2516 121),Z3746⟩,⟨Z925,(R Z1791 u33 33),(R Z2803 u117 117),Z4125⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u85 Z1168 85),Z2057,(R (R Z3312 u124 124) u127 127)⟩,⟨Z484,(R u92 Z1375 92),Z2351,Z3566⟩,⟨Z702,(R u63 Z1569 63),(R (R Z2615 u49 49) u59 59),Z3792⟩,⟨(R Z959 u17 17),(R (R u36 Z1844 36) u44 44),(R (R Z2856 u117 117) u127 127),(R Z959 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u92 Z1029 92),(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨Z333,Z1213,(R (R Z2168 u110 110) u122 122),Z3388⟩,⟨Z531,(R u85 Z1493 85),Z2412,Z3635⟩,⟨Z773,Z1635,(R u36 Z2657 36),Z3879⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1085 21),(R u101 Z1988 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨Z400,Z1231,Z2222,Z3454⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1529,Z2467,Z3668⟩,⟨(R Z829 u76 76),Z1755,Z2768,Z4027⟩⟩,⟨⟨(R u12 Z152 12),(R u21 Z1140 21),Z2025,(R (R Z3209 u110 110) u122 122)⟩,⟨Z455,(R u92 Z1328 92),Z2332,Z3519⟩,⟨(R Z669 u69 69),Z1550,Z2580,Z3756⟩,⟨(R Z932 u81 81),Z1811,Z2813,Z4150⟩⟩,⟨⟨Z284,Z1182,(R Z2063 u100 100),Z3318⟩,⟨Z502,(R u92 Z1425 92),Z2382,Z3574⟩,⟨(R Z719 u110 110),Z1580,Z2626,Z3825⟩,⟨Z969,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2880 u64 64),Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z980,Z1905,Z2887⟩,⟨Z291,Z1193,(R u121 Z2106 121),Z3325⟩,⟨(R Z507 u76 76),(R (R u92 (R Z1446 u76 76) 92) u124 124),(R u63 Z2388 63),Z3601⟩,⟨Z724,Z1591,Z2642,Z3831⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1044 21),(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨Z346,Z1218,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3427⟩,⟨Z555,Z1504,Z2426,Z3649⟩,⟨Z806,(R u92 Z1650 92),Z2674,Z3885⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1108 85),(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨Z405,(R u121 Z1271 121),Z2276,Z3467⟩,⟨Z645,Z1537,Z2480,Z3716⟩,⟨Z898,(R (R Z1761 u97 97) u100 100),Z2793,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1154,Z2035,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u12 Z470 12),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2342,Z3540⟩,⟨Z690,(R u63 Z1557 63),(R Z2591 u122 122),Z3762⟩,⟨Z943,(R u36 Z1825 36),(R u63 Z2826 63),Z943⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z989,(R u37 Z1910 37),Z2901⟩,⟨(R Z298 u69 69),Z1199,(R (R Z2139 u41 41) u44 44),Z3335⟩,⟨(R u12 Z516 12),(R u21 Z1461 21),(R u63 Z2392 63),Z3615⟩,⟨(R Z749 u16 16),Z1606,Z2646,Z3866⟩⟩,⟨⟨Z88,(R u85 Z1066 85),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨(R Z374 u16 16),Z1222,Z2205,Z3436⟩,⟨(R Z559 u76 76),Z1513,Z2437,Z3656⟩,⟨Z813,(R u36 Z1723 36),(R (R Z2697 u100 100) u124 124),Z3945⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1112 85),(R u36 Z2016 36),(R u58 Z3176 58)⟩,⟨(R u1 Z417 1),Z1288,(R u101 Z2313 101),Z3505⟩,⟨Z651,Z1541,(R Z2485 u110 110),Z3724⟩,⟨Z921,(R u36 Z1773 36),Z2798,(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z179,(R u85 Z1159 85),Z2051,Z3306⟩,⟨(R u12 Z474 12),(R u92 Z1370 92),Z2348,Z3551⟩,⟨(R Z697 u16 16),(R u63 Z1562 63),Z2600,Z3787⟩,⟨Z954,(R (R u36 Z1840 36) u44 44),Z2842,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1014 u28 28),(R u101 Z1934 101),Z2909⟩,⟨(R Z326 u5 5),Z1203,(R (R Z2164 u110 110) u122 122),Z3347⟩,⟨(R u12 Z520 12),(R u85 Z1487 85),(R u63 Z2401 63),Z3619⟩,⟨Z764,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2651,Z3875⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1078 21),(R u101 Z1985 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨(R Z379 u16 16),Z1226,Z2219,Z3449⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1517,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3663⟩,⟨Z823,(R u36 Z1727 36),Z2765,Z3971⟩⟩,⟨⟨(R u12 Z149 12),(R u21 Z1131 21),(R u36 Z2022 36),(R (R Z3205 u110 110) u122 122)⟩,⟨(R u65 Z447 65),Z1319,(R u101 Z2322 101),Z3514⟩,⟨Z663,Z1545,Z2541,Z3747⟩,⟨Z927,Z1808,Z2806,(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨Z247,(R u85 Z1170 85),(R Z2058 u100 100),(R (R Z3313 u124 124) u127 127)⟩,⟨Z491,Z1393,Z2352,Z3569⟩,⟨Z703,(R u63 Z1571 63),(R (R Z2616 u49 49) u59 59),Z3816⟩,⟨(R Z962 u17 17),(R u37 Z1873 37),(R (R Z2858 u117 117) u127 127),(R Z962 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 Z1030 92),(R u101 Z1941 101),(R u121 Z2936 121)⟩,⟨Z334,Z1214,(R (R Z2169 u110 110) u122 122),Z3394⟩,⟨Z538,Z1496,Z2413,Z3639⟩,⟨Z774,(R u92 Z1639 92),(R u36 Z2659 36),Z3880⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1103 85),(R u101 Z1995 101),(R u121 Z3039 121)⟩,⟨Z401,Z1233,Z2250,Z3456⟩,⟨Z618,Z1530,Z2469,Z3670⟩,⟨Z883,Z1756,(R Z2778 u53 53),Z4030⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1141 21),(R u36 Z2028 36),(R (R Z3210 u110 110) u122 122)⟩,⟨Z459,Z1331,Z2333,Z3521⟩,⟨(R Z670 u69 69),Z1551,Z2583,Z3758⟩,⟨(R Z933 u81 81),(R (R Z1812 u97 97) u100 100),(R u63 Z2814 63),(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z286,Z1187,(R u121 Z2093 121),Z3319⟩,⟨Z503,(R u92 Z1431 92),Z2383,Z3575⟩,⟨(R Z720 u110 110),Z1582,Z2627,Z3826⟩,⟨Z970,(R u101 Z1889 101),(R Z2881 u64 64),Z970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
