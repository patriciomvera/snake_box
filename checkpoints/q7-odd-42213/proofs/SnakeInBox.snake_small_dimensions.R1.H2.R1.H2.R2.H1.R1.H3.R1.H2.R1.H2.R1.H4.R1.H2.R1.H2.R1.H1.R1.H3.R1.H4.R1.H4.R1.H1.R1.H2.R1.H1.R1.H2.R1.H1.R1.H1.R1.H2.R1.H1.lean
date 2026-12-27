import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 12027664488512367419398) (lf 1843297)) (node (node (lf 95117487743109) (lf 92369446043676) (lf 95117487743109) (lf 95117487743109)) (lf 62125695688745) (lf 15906611405) (lf 132506789404841)) (node (lf 117110136348821) (lf 34088551759894) (lf 6107586579) (lf 62129789829168)) (node (lf 6509830173) (lf 69823216672815) (lf 14698569883) (lf 17114816703))) (node (node (node (lf 10000343173) (lf 3293515) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 1035945575865442438) (lf 123709622460577)) (node (node (lf 44531361898505) (lf 138550545711156) (lf 44531361898505) (lf 44531361898505)) (lf 132503030849705) (lf 16040730831) (lf 68727060930605)) (node (lf 100065692762246) (lf 105565532897448) (lf 121510599237843) (lf 2023651)) (node (lf 55528357437477) (lf 4362584096) (lf 68725718556749) (lf 16175079617))) (node (node (node (lf 4764917767) (lf 3178861) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 119310502109321) (lf 59380406452260)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 62128917192781) (lf 1080994217999302828)) (node (lf 51129237069845) (lf 106115557187765) (lf 51682885550102) (lf 2056315)) (node (lf 125906229436549) (lf 46734143692805) (lf 139103322218653) (lf 3227913))) (node (node (node (lf 40134926016521) (lf 123154966773776) (lf 40134926016521) (lf 40134926016521)) (lf 7449468943) (lf 1679437) (lf 56631426072614)) (node (node (lf 7748434236364146507923) (lf 125359358771296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447573) (lf 114912724066449) (lf 140203907735759)) (node (lf 4228128795) (lf 9298023808194401697964) (lf 123709622493385) (lf 68727732019293)) (node (lf 100617059377319) (lf 125907840311429) (lf 6376087639) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (lf 26391030824968) (lf 127007486189767) (lf 53332622934096)) (node (node (lf 112711552835717) (lf 126454307012636) (lf 112711552835717) (lf 112711552835717)) (lf 26941055115281) (lf 5436465223) (lf 128108474212521)) (node (lf 954862087519248530) (lf 101717107859607) (lf 14698602707) (lf 16175177961)) (node (lf 35736342732817) (lf 106115691405495) (lf 53332555817045) (lf 140204578824383))) (node (node (node (lf 11074117765) (lf 3293521) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 44535120453641) (lf 6913040483)) (node (node (lf 44533509398537) (lf 123157516910646) (lf 44533509398537) (lf 44533509398537)) (lf 97318390276241) (lf 13893165199) (lf 68726792233005)) (node (lf 3959660571) (lf 4228341787) (lf 990910679573217476) (lf 2056403)) (node (lf 55528894341157) (lf 106115691421873) (lf 105180088500219139439820828) (lf 138554573062336))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 8560226109437932765320) (lf 1062977070778040516)) (node (node (lf 5570207763) (lf 126457259802696) (lf 5570207763) (lf 5570207763)) (lf 12550840499) (lf 62128917192721) (lf 62129856897103)) (node (lf 414348759850500108) (lf 139100906021045) (lf 118211661586583) (lf 8523833435)) (node (lf 1368103) (lf 55531042021381) (lf 9298167940976811278492) (lf 3244303))) (node (node (node (lf 110510650499207) (lf 1474612) (lf 110510650499207) (lf 110510650499207)) (lf 11879702671) (lf 6241755205) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 139653010145376) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 132505178546321) (lf 131407143362735)) (node (lf 6375612439) (lf 4362592315) (lf 123159866671304) (lf 68727664902236)) (node (lf 127005875314855) (lf 1026937276964839556) (lf 8523604055) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (lf 101716168319113) (lf 127007083520135) (lf 53332488618016)) (node (node (lf 9961593105863934074886) (lf 100066832859176) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416572945) (lf 6375989319) (lf 1049465172316979368)) (node (lf 5838659603) (lf 9076653869361651925142) (lf 1744981) (lf 1007715)) (node (lf 10625756967207516209168) (lf 140200686117039) (lf 51133398294557) (lf 17114833121))) (node (node (node (lf 13221798021) (lf 3277149) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 43985364631560) (lf 1876069)) (node (node (lf 2951695242168969035784) (lf 138550679928886) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 132504104607913) (lf 8781650092566125265038) (lf 13429788191944442740780)) (node (lf 102814874558611) (lf 549473243359494170) (lf 990910679573102740) (lf 1728691)) (node (lf 99517413531813) (lf 12953526449) (lf 123709890977949) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 647245) (lf 1062977070777794724)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 837769598330101906) (lf 101553901350691461298487312) (lf 69826438291535)) (node (lf 121506572230797) (lf 139101174472885) (lf 8191327264458147414166) (lf 17114833147)) (node (lf 30239321546759) (lf 117111747322053) (lf 6510338139) (lf 3326229))) (node (node (node (lf 110512261111941) (lf 1736788) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 6241755149) (lf 8781695141208057757862)) (node (node (lf 46732801122309) (lf 139653278580836) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 8855446076609906933904) (lf 1080995317645164718)) (node (lf 4228046863) (lf 69823350956087) (lf 6241869851) (lf 139105067180221)) (node (lf 127005338427527) (lf 43435608825863) (lf 123710025162959) (lf 3195179)))) (node (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (lf 8560118005452542083208) (lf 127008023044231) (lf 123709890961569)) (node (node (lf 113261375783055) (lf 138549740404776) (lf 113261375783055) (lf 113261375783055)) (lf 91880723694654925561987088) (lf 7449731087) (lf 68727060930661)) (node (lf 5838921751) (lf 106115288719541) (lf 50583239802948) (lf 811059)) (node (lf 105563922071696) (lf 1581121) (lf 53332555767837) (lf 17114603713))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 7674638247921714299016) (lf 123158187999296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 62128917192783) (lf 139104396091565)) (node (lf 119857237680274) (lf 16845889723) (lf 52232641372183) (lf 17114783927)) (node (lf 125906229469349) (lf 46734412161093) (lf 123709890928845) (lf 3326211))) (node (node (node (lf 7305658333200028598407) (lf 3342715) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154436111) (lf 1695949) (lf 56631493189671)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (lf 3557179412) (lf 132506252353743) (lf 13503584176538181550126)) (node (lf 8117414157133615939732) (lf 103915996946589) (lf 9076798001593970114710) (lf 17114816699)) (node (lf 56628540137479) (lf 117111478853765) (lf 69825498701903) (lf 3326241))) (node (node (node (lf 900812294115631236) (lf 1884262) (lf 900812294115631236) (lf 900812294115631236)) (lf 8781505959783715618958) (lf 14027432077) (lf 132506789404901)) (node (node (lf 117108525670547) (lf 138554572243056) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 6107603027) (lf 62129856946225)) (node (lf 423372451980984334) (lf 4228341815) (lf 4501428942933745877018) (lf 69827176546398)) (node (lf 1384489) (lf 56630687948871) (lf 140202699579599) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 155653) (lf 155653)) (lf 26391030841380) (lf 12027736546106405347334) (lf 53332690051153)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622097) (lf 15906480269) (lf 128108608430249)) (node (lf 117110136283269) (lf 279253416822489110) (lf 14430150867) (lf 508967238280806448)) (node (lf 4362346513) (lf 8523341879) (lf 16846119067) (lf 17114718431))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 1646665) (lf 15101272225)) (node (node (lf 18143082815497) (lf 105565330604086) (lf 18143082815497) (lf 18143082815497)) (lf 106114751783057) (lf 14027448463) (lf 62129722466349)) (node (lf 117657878806662) (lf 105565532881064) (lf 119311307530389) (lf 2023635)) (node (lf 29139809902597) (lf 35738289045536) (lf 51132995575837) (lf 139654890127584))) (node (node (node (lf 4765048839) (lf 3309933) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 128107668906121) (lf 130307766132901)) (node (node (lf 1543675923) (lf 139650862661696) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 62128917192777) (lf 1135039063399170220)) (node (lf 51129505521685) (lf 106115557187741) (lf 423386199232135190) (lf 8523849851)) (node (lf 810742502202318980) (lf 55530236715013) (lf 139103053717709) (lf 3326217))) (node (node (node (lf 9740061023700435124228) (lf 131951059927056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4058562945784431820814) (lf 5436448837) (lf 60480052314150)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 123709085556881) (lf 140203907735727)) (node (lf 6375612443) (lf 9298023808194401632412) (lf 123159866687700) (lf 68727664902236)) (node (lf 96218610196615) (lf 125908377182341) (lf 8523604059) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 113812943986823) (lf 436900847076114464)) (node (node (lf 112711552966797) (lf 131951865233436) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672361) (lf 6376005711) (lf 132506789159081)) (node (lf 954862087519248516) (lf 105015642742935) (lf 14430134419) (lf 16175177937)) (node (lf 53328528777233) (lf 140200686117051) (lf 68725987057755) (lf 140203773386943))) (node (node (node (lf 13221601413) (lf 3342673) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 44535120437257) (lf 194620404039779)) (node (node (lf 2951623176328392572936) (lf 125356540198966) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 106114751766673) (lf 16040845519) (lf 13429788193594314358860)) (node (lf 6107144219) (lf 8254906427) (lf 990910679573217428) (lf 2056371)) (node (lf 55528894275589) (lf 12953575609) (lf 105181121531399715726917660) (lf 3162371))) (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 8560262138234951729288) (lf 1062977070778040484)) (node (node (lf 1812127763) (lf 131954818023496) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 101553901350691461298487368) (lf 62129856897071)) (node (lf 88521223397525) (lf 139100906021021) (lf 122609976533143) (lf 8523833403)) (node (lf 30239724216359) (lf 11953868503918762827780) (lf 1826911) (lf 3178773))) (node (node (node (lf 110512261111943) (lf 1490998) (lf 110512261111943) (lf 110512261111943)) (lf 16040468655) (lf 7315497029) (lf 131407143297191)) (node (node (lf 29139004465157) (lf 126459138850916) (lf 29139004465157) (lf 29139004465157)) (lf 828761849185206420) (lf 132506252353681) (lf 140203773255855)) (node (lf 6375858209) (lf 69823350956091) (lf 1794139) (lf 8389492828)) (node (lf 127004935774343) (lf 1630279) (lf 8523604047) (lf 3309863)))) (node (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 127008023109831) (lf 15101321433)) (node (node (lf 96216999387271) (lf 105564391079976) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446953) (lf 7449731143) (lf 1080992019110232232)) (node (lf 47832446984211) (lf 9076626847213796245654) (lf 51132995625029) (lf 1007699)) (node (lf 106113677893777) (lf 140200551866551) (lf 68725718605853) (lf 17114833089))) (node (node (node (lf 7231862348606289805445) (lf 3293533) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 43985364615176) (lf 59930162520133)) (node (node (lf 114910844559501) (lf 139650191573046) (lf 114910844559501) (lf 114910844559501)) (lf 132503030800529) (lf 1712209) (lf 139104396091621)) (node (lf 120407060603027) (lf 12819341499) (lf 1761367) (lf 1126035161941164210)) (node (lf 95119098552453) (lf 12953526433) (lf 139103053766869) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (lf 3288719375) (lf 745549) (lf 1892455)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 123709085573321) (lf 69826438291503)) (node (lf 121506572181645) (lf 106115557073053) (lf 9076798002144061571222) (lf 16980599003)) (node (lf 56628540153895) (lf 125907840344261) (lf 53332690001999) (lf 3244315))) (node (node (node (lf 110512261177481) (lf 1753174) (lf 110512261177481) (lf 110512261177481)) (lf 12819226767) (lf 14027432133) (lf 9076843046387410583718)) (node (node (lf 10182836931262867980292) (lf 131956831289446) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34638307680295) (lf 8855446076609772716176) (lf 1144046262788145326)) (node (lf 6375858199) (lf 4362592303) (lf 6376087635) (lf 1139548160517701820)) (node (lf 127005875298439) (lf 56630687899719) (lf 140202833862871) (lf 3244331)))) (node (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 963883583378350214) (lf 15101305041)) (node (node (lf 113261375774854) (lf 139649252048936) (lf 113261375774854) (lf 113261375774854)) (lf 91882494582086001678942224) (lf 4058707078566841466894) (lf 62129722662989)) (node (lf 47832446984199) (lf 101717107974313) (lf 50583239802900) (lf 679987)) (node (lf 123158188531868) (lf 35738356162593) (lf 68725987057741) (lf 16980517089))) (node (node (node (lf 4764803079) (lf 3228003) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 128107668906183) (lf 59380406698052)) (node (node (lf 7674638256168252850316) (lf 125357211287616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 53331750412305) (lf 139104127590605)) (node (lf 119859250954395) (lf 12550824091) (lf 51682885648454) (lf 16577781975)) (node (lf 125905424130181) (lf 55530505183301) (lf 139103322218709) (lf 3350935))) (node (node (node (lf 1122313) (lf 1179664) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 1794253) (lf 61029808136231)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (lf 29140413874196) (lf 123709085573265) (lf 140203907735783)) (node (lf 8117414157133615939724) (lf 139100905971885) (lf 123709622509781) (lf 16846119099)) (node (lf 10846928735012546469894) (lf 125907571875973) (lf 6510338127) (lf 3178789))) (node (node (node (lf 24740957888517) (lf 1966192) (lf 24740957888517) (lf 24740957888517)) (lf 1450033) (lf 14832738501) (lf 128108608659657)) (node (node (lf 117110136283283) (lf 139654083887216) (lf 117110136283283) (lf 117110136283283)) (lf 34088551858214) (lf 5704933395) (lf 62129856716849)) (node (lf 1318945) (lf 69823216705591) (lf 16846135515) (lf 69827176546366)) (node (lf 26940786663461) (lf 47834057990151) (lf 1144037465621479638) (lf 3211569))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (lf 22542538801160) (lf 12027736550504854511622) (lf 53332690051105)) (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 8707854109071898083468) (lf 132506789388489)) (node (lf 810733704834072708) (lf 105015777091751) (lf 14698586323) (lf 62129789599792)) (node (lf 6509830161) (lf 8523341871) (lf 9224371956933029675162) (lf 17114718399))) (node (node (node (lf 13221568645) (lf 3178833) (lf 13221568645) (lf 13221568645)) (lf 163831125229612) (lf 44535120453701) (lf 8302034753247350751392)) (node (node (lf 26940249612297) (lf 109963377180726) (lf 26940249612297) (lf 26940249612297)) (lf 132503030849681) (lf 14966972615) (lf 68726792429645)) (node (lf 1269787) (lf 1531963) (lf 117112149942421) (lf 2023603)) (node (lf 55528894308389) (lf 35738289045536) (lf 68725718556701) (lf 139654890127552))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 8560262142083443769540) (lf 128108474179749)) (node (node (lf 1812111379) (lf 123158724870216) (lf 1812111379) (lf 1812111379)) (lf 11289668611578937106450) (lf 53331750363153) (lf 1957999)) (node (lf 51129237020685) (lf 139101174472891) (lf 122610110881943) (lf 8389615707)) (node (lf 1026915284316102788) (lf 55531042086981) (lf 121510330736797) (lf 3244301))) (node (node (node (lf 9740205138888510980100) (lf 1277980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702695) (lf 6241787981) (lf 131407277777095)) (node (node (lf 29139004465171) (lf 131956428636256) (lf 29139004465171) (lf 29139004465171)) (lf 103915996881045) (lf 132506252353737) (lf 140203773452495)) (node (lf 2214780943) (lf 1564735) (lf 119311374647496) (lf 8389607532)) (node (lf 127005338443943) (lf 954875284611965060) (lf 69825364418639) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (lf 97318121824393) (lf 127008023060679) (lf 53332622934048)) (node (node (lf 918828892453707908) (lf 138548935098396) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605713) (lf 7449747535) (lf 1080992019110461640)) (node (lf 1237015) (lf 7010591510958326464662) (lf 14698569875) (lf 16175145137)) (node (lf 53330676293661) (lf 106115691372719) (lf 53332555816989) (lf 9408965512754617893054))) (node (node (node (lf 11074183301) (lf 3178845) (lf 11074183301) (lf 11074183301)) (lf 12483674284) (lf 43985364631620) (lf 15504023779)) (node (node (lf 2951695233922430500872) (lf 126456051843126) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132503030833297) (lf 14966972559) (lf 13429734148748914294828)) (node (lf 6107389979) (lf 3959840795) (lf 972894631594852500) (lf 1859795)) (node (lf 10773348923201055662084) (lf 12953575601) (lf 105181121517887267174711324) (lf 3187075))) (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 8560262142083443769480) (lf 1044961022799544484)) (node (node (lf 3422740499) (lf 138551887888456) (lf 3422740499) (lf 3422740499)) (lf 12550856883) (lf 101553310987325458780586000) (lf 69826572574799)) (node (lf 103914654638235) (lf 106115557138605) (lf 135804653068439) (lf 8255135803)) (node (lf 25841275035655) (lf 11953940561512800755716) (lf 53332690034775) (lf 3227925))) (node (node (node (lf 92918464454789) (lf 1572928) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 5167947789) (lf 9076870068535266394310)) (node (node (lf 46731190509573) (lf 131956697071716) (lf 46731190509573) (lf 46731190509573)) (lf 846776247694688404) (lf 8855446076609906966728) (lf 1144046262788341966)) (node (lf 1812127759) (lf 35738356211759) (lf 6376104027) (lf 16980599005)) (node (lf 100617059360903) (lf 47834058006599) (lf 123710025195735) (lf 3326247)))) (node (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123428) (lf 118211393151111) (lf 123709890961617)) (node (node (lf 113809185431687) (lf 116559507521576) (lf 113809185431687) (lf 113809185431687)) (lf 62125695639569) (lf 5302181903) (lf 1080992018976014504)) (node (lf 3691175943) (lf 9076653869361651826838) (lf 51132995624981) (lf 1007667)) (node (lf 123705863938193) (lf 140200551833775) (lf 53332555767885) (lf 17114734817))) (node (node (node (lf 1105927) (lf 3342685) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 6493974569610265067656) (lf 109964048269376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 53331750412361) (lf 132507057823949)) (node (lf 120409073885339) (lf 12685107355) (lf 52232641470487) (lf 17114783975)) (node (lf 125905692598437) (lf 7121298999747529801888) (lf 121510733455517) (lf 3260675))) (node (node (node (lf 13355901063) (lf 3277179) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 745551) (lf 61029808365639)) (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (lf 29140480991253) (lf 132505178595529) (lf 13503521126143398363182)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 9076770979996205891734) (lf 16980598971)) (node (lf 56627600613383) (lf 112713432342661) (lf 69825498701911) (lf 3326235))) (node (node (node (lf 900812293645844612) (lf 1835104) (lf 900812293645844612) (lf 900812293645844612)) (lf 16040583343) (lf 14832771277) (lf 9076870068535266164902)) (node (node (lf 10182981046450943836164) (lf 138553901154406) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 34638307680279) (lf 1728595) (lf 1974385)) (node (lf 6375858191) (lf 69823350956079) (lf 8255168603) (lf 2089087)) (node (lf 819750800968704134) (lf 47833655336967) (lf 140202833862863) (lf 3309867)))) (node (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 1035941177416278150) (lf 123709890896033)) (node (node (lf 1187857) (lf 100067638165556) (lf 1187857) (lf 1187857)) (lf 91882494649641645491191824) (lf 14027448519) (lf 62129722662957)) (node (lf 118209782145171) (lf 106115288719529) (lf 46734747664404) (lf 67076786634802)) (node (lf 1351717) (lf 35738289045536) (lf 53332555702301) (lf 16980517057))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 119310502125705) (lf 59380406698020)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 53331750395977) (lf 139104127590573)) (node (lf 119859250946194) (lf 16845856923) (lf 51682885648406) (lf 16577781943)) (node (lf 125906229502117) (lf 42336097181701) (lf 123709890928797) (lf 3178761))) (node (node (node (lf 40134925950983) (lf 85771570872336) (lf 40134925950983) (lf 40134925950983)) (lf 4228243471) (lf 1794255) (lf 60480052543558)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (lf 3557064724) (lf 123709085556937) (lf 132507192058063)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 119311441764553) (lf 1144052860663316666)) (node (lf 10847144907794660253702) (lf 125908377247941) (lf 8523620447) (lf 3227941))) (node (node (node (lf 9887797121271134789636) (lf 2064508) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416622121) (lf 15906480325) (lf 128108608659625)) (node (node (lf 99516339626117) (lf 139654889193596) (lf 99516339626117) (lf 99516339626117)) (lf 34088551858198) (lf 6107619411) (lf 62129722499121)) (node (lf 2214830097) (lf 8523341883) (lf 14832853147) (lf 69827176415294)) (node (lf 22542605918217) (lf 56630151012359) (lf 1144037465621479630) (lf 3244337))))) (node (node (node (node (node (lf 141838207991812) (lf 3178821) (lf 141838207991812) (lf 141838207991812)) (lf 26391030841352) (lf 118211393167559) (lf 53332555735073)) (node (node (lf 112710479093893) (lf 123155772080156) (lf 112710479093893) (lf 112710479093893)) (lf 35737416605737) (lf 1695823) (lf 132506789388457)) (node (lf 954848892909928580) (lf 105015777091735) (lf 14295916691) (lf 62129655382064)) (node (lf 6510092321) (lf 96114251527134608856891438) (lf 1810525) (lf 140204578824415))) (node (node (node (lf 10000375941) (lf 3211601) (lf 10000375941) (lf 10000375941)) (lf 1433773) (lf 40136939708425) (lf 1859683)) (node (node (lf 44532435656713) (lf 116560447045686) (lf 44532435656713) (lf 44532435656713)) (lf 106114751766697) (lf 16040714439) (lf 68726792429613)) (node (lf 1946378259) (lf 4228341811) (lf 121510330671253) (lf 2056419)) (node (lf 55528088969221) (lf 4362469408) (lf 68725718491165) (lf 139654084690112))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 7969930299079227113608) (lf 130307497435301)) (node (node (lf 3422724115) (lf 125357748158536) (lf 3422724115) (lf 3422724115)) (lf 12282405043) (lf 62127843385361) (lf 69826572574823)) (node (lf 144131132739452940) (lf 103916399665309) (lf 119311441649815) (lf 8389615675)) (node (lf 1026919682631049348) (lf 46734412128261) (lf 139103053717661) (lf 3326221))) (node (node (node (lf 92918464454791) (lf 1376296) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 7315529805) (lf 131407277777063)) (node (node (lf 46731190509587) (lf 138553498501216) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163571364) (lf 123709085524113) (lf 140203773452463)) (node (lf 4228128791) (lf 35738356244535) (lf 123159866687688) (lf 8389607516)) (node (lf 100616656707719) (lf 1026932878649892996) (lf 6376054863) (lf 3211559)))) (node (node (node (node (lf 9798992004) (lf 3162439) (lf 9798992004) (lf 9798992004)) (lf 101716168335497) (lf 118210990497927) (lf 53332622835744)) (node (node (lf 3154255887) (lf 139648446742556) (lf 3154255887) (lf 3154255887)) (lf 62126769446957) (lf 5436465167) (lf 1080992019110461608)) (node (lf 3691175955) (lf 9076653869361651925158) (lf 981902380739747986) (lf 8892402629997261095088)) (node (lf 53330676293649) (lf 140200686117047) (lf 68725718605909) (lf 17114833137))) (node (node (node (lf 13221666949) (lf 3244381) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 40136872591368) (lf 15436906723)) (node (node (lf 2951695242168969052172) (lf 131953610063926) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 106114751733905) (lf 16040714383) (lf 13429788193594314162220)) (node (lf 10404369013426366930962) (lf 8254873627) (lf 990909030104334484) (lf 1859763)) (node (lf 10773348927599370608644) (lf 12953575585) (lf 123709890978005) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 8560262142083443753096) (lf 1062975421309026468)) (node (node (lf 3025491222364862709779) (lf 139651399532616) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12282388627) (lf 101553901283135817486237712) (lf 69826572574767)) (node (lf 86322065875085) (lf 106115557138589) (lf 9076798002144061571270) (lf 13946306041455445753914)) (node (lf 56628003282983) (lf 11953940565911115702276) (lf 69825498701915) (lf 3277077))) (node (node (node (lf 110510650499205) (lf 1638472) (lf 110510650499205) (lf 110510650499205)) (lf 11745419407) (lf 7315628109) (lf 9076870068535266394278)) (node (node (lf 46732801187861) (lf 138553766936676) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 8855446076609906966672) (lf 1144046262788341934)) (node (lf 4228079639) (lf 4362592311) (lf 8255152219) (lf 139105067180253)) (node (lf 127005875364007) (lf 56630151028807) (lf 140202833862875) (lf 3162411)))) (node (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 127007486173319) (lf 15101305049)) (node (node (lf 113811198713999) (lf 117659019165736) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 7449862223) (lf 1941613)) (node (lf 5838659591) (lf 9076653868811560468630) (lf 51132995510293) (lf 811091)) (node (lf 123708011454621) (lf 1144019871287689390) (lf 68725987057749) (lf 17114734785))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (lf 486415151055273996) (lf 119310502125765) (lf 55531981545509)) (node (node (lf 7674566190327676371080) (lf 116561118134336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 62127843434569) (lf 132507057823917)) (node (lf 102265051635858) (lf 16845873339) (lf 47834326425623) (lf 17114783959)) (node (lf 99517145063557) (lf 1613893) (lf 139103053766813) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3309947) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 181425459019852) (lf 61029808365607)) (node (node (lf 14161191059) (lf 138552693194836) (lf 14161191059) (lf 14161191059)) (lf 3557179428) (lf 114912858284177) (lf 13503584177088541343790)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 9076798002144061472918) (lf 17114816731)) (node (lf 56628540203047) (lf 125908377215173) (lf 6510338135) (lf 3244321))) (node (node (node (lf 900812294115631238) (lf 1867876) (lf 900812294115631238) (lf 900812294115631238)) (lf 16040452239) (lf 15906513101) (lf 9076870067985174806694)) (node (node (lf 99516339626131) (lf 139653412798566) (lf 99516339626131) (lf 99516339626131)) (lf 30239992635415) (lf 5839167571) (lf 62129856946257)) (node (lf 279240770828025870) (lf 8523358271) (lf 8255135771) (lf 69826438225983)) (node (lf 1035923583082487942) (lf 56629748359175) (lf 140202699612375) (lf 3326251)))) (node (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 1035945575462789254) (lf 15101272273)) (node (node (lf 9346855575561) (lf 105565196386356) (lf 9346855575561) (lf 9346855575561)) (lf 106114751783081) (lf 14966989007) (lf 68727060930637)) (node (lf 118209782145159) (lf 106115288703145) (lf 50583239688212) (lf 2056439)) (node (lf 29140078370853) (lf 4362584112) (lf 68725987057693) (lf 16980385985))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 128107668906181) (lf 55531914428452)) (node (node (lf 7674638256168252833928) (lf 131954281152576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 62127843418185) (lf 130307497500845)) (node (lf 1286173) (lf 9224227824150620029082) (lf 47834259308566) (lf 16577650871)) (node (lf 125905692565637) (lf 55531042054213) (lf 123709890863261) (lf 3211529))) (node (node (node (lf 40134925950981) (lf 92368640737296) (lf 40134925950981) (lf 40134925950981)) (lf 7449600047) (lf 14631420108) (lf 60480052543526)) (node (node (lf 14161240211) (lf 139652339056726) (lf 14161240211) (lf 14161240211)) (lf 103916265447589) (lf 132505178579145) (lf 132507192058031)) (node (lf 2214813719) (lf 139100905906333) (lf 123709622509769) (lf 2072701)) (node (lf 10847144912193109417990) (lf 117111747289221) (lf 69825364451415) (lf 3260709))) (node (node (node (lf 86321394720901) (lf 2080894) (lf 86321394720901) (lf 86321394720901)) (lf 26941189333009) (lf 13758931085) (lf 132506789404873)) (node (lf 117108525670533) (lf 30239925518358) (lf 5839151123) (lf 62129789829200)) (node (lf 4362346525) (lf 4228309039) (lf 16846151899) (lf 69826371108926)) (node (lf 26940786663433) (lf 56630687883271) (lf 1144037465621446862) (lf 3326257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5fc47fc36f0741 0x240e1f9853a9203 0x24161fc85d30a75 0xc3618687250629) (w 0xbba18ac2c70621 0x1df2483c0fd036e 0x242e1c189098e86 0x552486c4f70a79)) (q (w 0x1462487c23f0482 0x8b2488c7630e26 0x1df21c5c38b0722 0x17e42a743918e26) (w 0x1c6417f49138e6e 0xfcc2a049158cc2 0x24662ee890a922f 0x246e392872f0cdd))) (q (q (w 0x1b0248ec6c70ef5 0x11f417681b90362 0x2e248fc7310a4a 0x248622f808d012a) (w 0x248e0a580d3026d 0x55c0ae83350279 0x249e38a82fc924b 0x1c6c29e49298efa)) (q (w 0x24b615c82fc9257 0x13dc28d492f8232 0x24ce3a187669263 0x15462a887230aad) (w 0x14b22abc5f1080e 0x24de081893587b2 0x206a49cc6290cb9 0x1e4c43f493b90a6)))) (q (q (q (w 0x21b449fc87d127b 0x250e34488769283 0x21ac433831d10d9 0x1cec0f48672928b) (w 0x10343394947881a 0x21bc4a388669293 0x1a0c435887910e6 0x251e43c886f10ce)) (q (w 0x1de24a5c40d0aa9 0xae416d494d8e86 0x25463898778929f 0xc7c43649538a76) (w 0xf44294495590ce 0x25663a1877a92af 0xcfa4adc3710ef9 0x1c94174495d8eaa))) (q (q (w 0x54009894e92bf 0x97412c82fa802b 0x25861e8853084bb 0x258e2c386970ee5) (w 0x20824b2c7410ef9 0x89422b87f5106e 0x25a60f3831292cf 0x3ec4b5c2cb05d1)) (q (w 0x125424c895292db 0x254e207800e8933 0x1fda4b7c1b105dd 0x14aa3fbc2250f76) (w 0x1ce418849718a06 0x25d627b851c92e7 0x18fa4bbc2cf0621 0x171c29549798e32))))) (q (q (q (q (w 0x112c239844c92f7 0x25fe11c822c92fb 0xf442e280f90a61 0x260e167800e9303) (w 0x26160f4873d0ce9 0xc324c3c35d05d1 0xe4c116498983c2 0x263634c88769317)) (q (w 0xc4a4c7c7490ef9 0x14724c8c7230e62 0x1fd411249938e36 0x2656363877e8feb) (w 0x4ce28681330b09 0x265e31486c70cb9 0xc4a4ccc3910a79 0xb1c4c3499b8e7e))) (q (q (w 0x1a2c158821a930f 0x267e34c876a933b 0x25824d0c57b0e65 0x1fc05a49a38b8a) (w 0x269e394878c934b 0x19324d4c37105f5 0x69443b89ab87ae 0x1d6c39949ad833a)) (q (w 0x115c49d8846935f 0xe924d8c6d51277 0x26d60c389b386ee 0x1ec24dbc06110b5) (w 0x1c3f989b9909e 0x193412186c29377 0xd6c11649bd8c92 0x27062c3852e937f)))) (q (q (q (w 0x20724dfc349137d 0x26e622b80071372 0x26f24e1c59b0c11 0xae416b49c587c6) (w 0x2726427881c938f 0x14ea4e5c7110c79 0x1aec32449cd8baa 0x274635d864a939f)) (q (w 0x8b24e9c2b905f5 0x1ee21a5c34b06be 0xb2c07047b98f76 0x275638b863a8f77) (w 0xb3439949d78a32 0x25ae07b896a93b3 0x80a4edc0f7130d 0xb3411649dd834a))) (q (q (w 0x278607e898693bf 0x274a4f1c7430ec5 0x1d4c39949e586e2 0x1664077851a93cf) (w 0x27ae0d2863e93d3 0x27b64558699115d 0x8b24f7c4f70a75 0x1a843b249f18eb2)) (q (w 0x27d6264860e93e7 0x1a4fbc3bf0a31 0x146a3d8c7b30f62 0x26ba3d9c2db0e36) (w 0x1fdc42649af8a12 0x22ac1df88a493f3 0x27f6235876293f7 0xc424ffc27b0749)))))) (q (q (q (q (q (w 0xb9a500c1ef13be 0x7941164a03858e 0x281e2618430940b 0x280a4ddc9bb0449) (w 0x1c5416c4a09837a 0x130c2164a0b8ece 0x1fce3f98224941b 0x1e32507c71905f5)) (q (w 0x1c4c3b14a1186ca 0x1c4431d4a138a36 0x207640e8456942b 0x8b250bc3410459) (w 0x1d9a50cc359068e 0x287628c8a1b8e26 0xbb250fc5cb0f19 0x8c03a4a218e56))) (q (q (w 0x289611f82e89447 0x192a06ec0dd05a1 0xedc28e42d18d7a 0x28a638a877c944f) (w 0x1eae3d687ab000d 0x15023d6c5990c19 0x1d0450f4a2b821a 0x28b6166833e943f)) (q (w 0x27e2517c36f0601 0x1df412f86d506d6 0xae417f4a318ef2 0x38c2c3852a9467) (w 0x28de1f1864c946b 0xd8a51cc71b0a7d 0x1d8a51dc247066e 0x20c05d4a3d8d32)))) (q (q (q (w 0x290638a8766947f 0x14ba521c3e30a61 0x1cca522c2d901c6 0x224a523c507059e) (w 0x13b2449c8a303d2 0x292605e80b508f2 0x1832525c36f13a5 0x140c2a94a4d8302)) (q (w 0xcf419d8732949f 0xd8619a8360867b 0x1d640fa83930f19 0xa441d34a518456) (w 0x285e1a68a1694a7 0x113a52ac3b70a61 0x140c2964a578046 0x17a41bb877c94b3))) (q (q (w 0xb6c38c863c94b7 0x297e137809a94bb 0x14fc530c7170cb9 0x2996363877894c7) (w 0x259a533c5a50a35 0x8b2094c1290256 0x48a095c389071a 0x8b2534c00b0012)) (q (w 0x17c42a74a6b8dce 0x14242f6854e94db 0x29c6285855494df 0x8b2539c73f023a) (w 0x193a1a1c34306a6 0x18a432f4a75876e 0x29e62d2876694ef 0x7141734a7b8e86))))) (q (q (q (q (w 0xc4a53ec2290592 0x1bca53fc05500ae 0x9040ae4a81894e 0x1b4436989669507) (w 0x2a1e38b8660950b 0x29da544c62d0cdd 0x17a44854a8b8d8e 0x2a3e38d8542951b)) (q (w 0x1da2548c7110cb9 0x1a643b24a938d4e 0x2a5e1f58676952b 0x1a643204a998d8a) (w 0x2a760f7830e9537 0x2a7e31483f30cc1 0x14fa550c6c50cb9 0x1b143bc4aa3950e))) (q (q (w 0x2a9e2f48908954b 0x2aa639c838f061d 0xbba527c55b149d 0x19b2555c0210046) (w 0x2a1c29d4aad8d8a 0x16944984aaf87e6 0xc2c02981f49563 0xfcc29f4ab384da)) (q (w 0x25fe133897e956b 0x253255bc04b0ce5 0x17a44864ab98d8e 0x2af639782e69577) (w 0xbaa55fc7350ce5 0x1ee40034ac18e5e 0x2b0e2f685508f73 0x10ca562c5f30aa1)))) (q (q (q (w 0x131c3834ac780c2 0x2b2e0f983129593 0xe5a566c38d142d 0xe544c54acf8666) (w 0x2b460e082ea9317 0xc4a569c271061d 0x2b56163831504da 0xc5254ec73d1539)) (q (w 0x2b545674ad78e7a 0x10442264acf862a 0x289651282ea95b3 0x2b6e0e483650619) (w 0x1b1c3804add8efe 0x2b86362878c95bf 0x218e149829110c5 0x1982571c02902b9))) (q (q (w 0x1d043b94ae58c52 0x1d0c52d4ae78d2e 0xb1c56782e895d3 0x216c14a887a959f) (w 0xe3c39c831495d7 0x2bbe1eb81c495db 0x2bc6272867f0899 0x2bce024804f0169)) (q (w 0x14aa57ac4c710b5 0xf4c3244af78b76 0xd141164af98d6a 0xfac556434586aa) (w 0x2bee0778a66955b 0x192a57ec62d0cd9 0x10445784aff847a 0x115c4e4880895e3))))))) (q (q (q (q (q (q (w 0x1a7c580c3cd1393 0x9040e24b038d32 0x13c52f4b058052 0x155e2af855694bf) (w 0x28ea06ec33b01b9 0xc64576433b8ee2 0x28be08c8a2e9477 0x1262500c73d1401)) (q (w 0x167c52644998bca 0x1ede3db800695db 0x1a3d7c7af000d 0x1fbc11240078f6a) (w 0x8963f882248f6b 0x115a162c8010589 0x206c22b47ef9032 0x200640f84568fe3))) (q (q (w 0x115a40cc82108ad 0x20ec31544579046 0x207e41f862a9037 0x18aa410c83d0c55) (w 0x21543a7462b9072 0x20e642c874e9047 0x1f923a7c8570e9d 0x214440747e590a2)) (q (w 0x1ed642887b4901f 0x18aa3f7c8510fdd 0x214c3d7462b90a2 0x89642982248f5f) (w 0x1f023f8c8530fe1 0x213c3e647c1909e 0x1f7642787dc8f9b 0x20223f4c84f0fd1)))) (q (q (q (w 0x213c4094809909e 0x206e427881a9027 0x1a3efc8490fbd 0x212440040079092) (w 0x202e41b880a9003 0x20a240ac8371029 0x20dc4194829906e 0x1ede41b87b69067)) (q (w 0x1f8a40cc8371031 0x20143ea47e3900a 0x1fb640287ec8fab 0x1f423e1c8050f85) (w 0x20143e347d1900a 0x1f6640287d88f8f 0xc323ffc8050ffd 0x2449048059402))) (q (q (w 0x20ee0d28a5c906f 0x190241ec36f125d 0x25e416b483f834a 0x17d422f4849834a) (w 0x21461ec800e909f 0x16ec29585310a0e 0xaf415d89ba90a7 0xb7416c81a310ab)) (q (w 0x1a141eb844e90af 0x46417e485989ca 0x19ca500c36f1243 0x2c1e0f48a5d8e7a) (w 0x29da427c5ef109d 0x24ba56ec6c715ba 0xd8c1744b098706 0x2c2e3958759144a))))) (q (q (q (q (w 0x25ca586c2b905b1 0xddc1d049739316 0x1394345844c961f 0x13fc1fa87b09623) (w 0x2062589c53d0a82 0xe9258ac5e70bc2 0x6dc1754b17852e 0x26440f3800e9633)) (q (w 0x2c760d282d69637 0x2c7258fc3b70a5d 0xb9a590ca950e2a 0x29f41648b23805a) (w 0x2c9640383ca94fb 0xbbc593cb0502b9 0x18f438887629653 0x13ec27c89b89657))) (q (q (w 0x2cbe2618432965b 0x18fa598c4c10c21 0x38c38b82ef033a 0x1b02599c51f0a32) (w 0x264c16c4b358486 0x73c0ea89ba966f 0x2cee36287009673 0x2cf60ce81c90405)) (q (w 0x29f61648a7d05d1 0x2cfe15582a30459 0x197a5a0c5dd0c19 0x2d0e31486c703a6) (w 0x115a5a2c5cf131d 0x3a5a3c4b90982 0x1a6c37f4b4981ee 0x2d3639485549697)))) (q (q (q (w 0x1c1a5a7c1d314ed 0x18324b1c61112c6 0x2d4e2c68b518ba2 0x1ac25aac293074d) (w 0x146a5abc8191086 0xb0417e4b5989f2 0x2d76319871c96b7 0x2d1c5a8c58916a1)) (q (w 0x2d862c4851896bf 0x16245b1c5cf0c19 0x2d9e0ef820296cb 0xc6450146378c6e) (w 0x2dae38d82fc96d3 0x2cc25b6c05b0411 0x16345b14b6f8b2a 0x2dc623f808c96c7))) (q (q (w 0x19825b9c36f0749 0x17743bf4b7583a6 0x102c2234b778706 0x171c080852a96f3) (w 0x2df6203891296f7 0x18f25bfc5c312ad 0x2b9c3bc4b818342 0x2e0e03f80be95cf)) (q (w 0xbfa5c2c71505f5 0x1bc05f4b8783a2 0xc641884b8980fe 0x2e361be877c9717) (w 0x27025c7c74b0bba 0x1b1c37f49c181c6 0x2e4e34c863a9723 0x18425cac7431529)))))) (q (q (q (q (q (w 0x176c3074b5f96be 0x2e663a28b46972f 0x14bc23f802b07cd 0x14aa5cdc10102ba) (w 0xafc38e4b9d8aba 0x2e861b983a4973f 0x1e325d1c7470ecd 0x73c32f4ba58e6e)) (q (w 0x9543bd4ba78d96 0x9543bf4ba984a2 0xb1c1904bab84a2 0x1aba5d6c2ef05da) (w 0x2ea25d7c7ef1082 0x2e16128824f170a 0xa745d8c7b50ff1 0x2ed600e86409767))) (q (q (w 0x133c5dbc7ef1049 0x1cec206854e9773 0x2ef611986ae9777 0x741e587b91019) (w 0xb1c18c82e8977f 0x140c2ae85529783 0x2f1638c86609787 0x2f1e08f811d001d)) (q (w 0x2f26128824f0601 0x275a5e5c6290e39 0x1d8a5e6c6a5078a 0x2f3e3528463142a) (w 0x29da5e8c0410cc1 0x18f25e9c255049e 0x125c32e4bd58c52 0x22325ecc49117af)))) (q (q (q (w 0x2f025edc351069e 0xfc5e84bdd86a2 0x2f7e23183ca97a3 0x18ea5f0c4671779) (w 0x4bc0bc4be38c52 0x2ed60d38bb497cb 0x280a5f3c4b51039 0x19025f4c31906a2)) (q (w 0x2e725f5c46908de 0x1fdc4224b9d8a06 0xdac3a5877c97db 0x1e3c3c988be97df) (w 0x230c3ce88fa97e3 0x1e5c47e4bf197e2 0x2fc65f888f91182 0x19b25f9c46f0c75))) (q (q (w 0x18a45e84bf5881a 0x2fe6281852e97ef 0x1de25fdc6a70c81 0x2ff62ec860f091a) (w 0xe825ffc6a70ec9 0x18d438e4c0186d6 0x28543b246358ec2 0x2e2e1638b8a9807)) (q (w 0x3a602c4b50861 0xda41d04c078062 0x2f961298be49813 0x302e128825302ed) (w 0x303635389cb17fd 0x1daa607c01b0409 0x1b6c3d44c118466 0x15744a54c138f1a))))) (q (q (q (q (w 0x17744844c158a06 0x2e2e39f8b8a982f 0x14ba60cc103001d 0x2eb260dc5030202) (w 0xd943be4b27964e 0x307e2e58550983b 0x275a610c1730c19 0x307a611c46308ce)) (q (w 0x30960868c1f87d6 0x1722613c74b0ef5 0x2442614c52d08f6 0x2d02615c46308ce) (w 0x210c3564b418b3e 0x213436a4c2d9032 0x30c6409881c985f 0x30ce3c68ab30ab1))) (q (q (w 0x1d9a61ac5970c19 0xa1c3fa4c378e8a 0x7bc3374c3984fa 0x1c9c3c64c3b8dbe) (w 0x103c08f8554987b 0x2fbc4b34c3f8e7e 0x310e3aa87729883 0x311617e871512b5)) (q (w 0x311e1a781011781 0x2eea624c84b0da9 0x11325ddc55d0a06 0x12345dc4c4b881a) (w 0x153c02a8120989b 0x14b41db842e989f 0x314e2cf860c98a3 0x31562ec85cf1031)))) (q (q (q (w 0x1c1a5b0c4f916c1 0x161c3064c578d32 0x316e253878c98b3 0x156262ec4c50c1d) (w 0x31860868c5f87d6 0x275a631c5971161 0x117a4ebc5970d32 0x2c140aa4c65880e)) (q (w 0xa9405d4c6785da 0x31a6231863a854b 0x24da635c0fb001d 0x1d143b14c6d8a06) (w 0x25f41f4844a98df 0x25f607d8c1887d3 0x113260cc3711889 0x1112622c06909d2))) (q (q (w 0x14b2638c44d004a 0x2c8c1744c7381f6 0x31d602384469647 0x31de2a8810d0601) (w 0x1bc1ea84e1088d 0x103c08f855087ab 0x31ee042815c98f3 0x31f60808a1905d1)) (q (w 0x31fe582873105d9 0x183a640c4a10de5 0x320e25a842d0922 0xe925d0c2831741) (w 0xfbc5eb4c8597a6 0xeec352863a97af 0x32263148bd6990f 0x183a645c4b5172d)))))))) (q (q (q (q (q (q (q (w 0x10c2004bd997b2 0x22264808888991b 0x1ab41e6880b1085 0xdb40eb82fa991f) (w 0x324e0ec82fe9923 0x325624684890cb9 0x211c36b4bd997b2 0x32661b98c84992f)) (q (w 0xc3a64dc6db0e1d 0x17dc2a74c9d83c2 0x1e34362865e993f 0x32863b387410e22) (w 0x16e4651c5af08bd 0x106a653c529194b 0x32a602a84a50a96 0x1d72655c0d90279))) (q (q (w 0x1eb2656c7810672 0x1c4c4814caf831a 0x32ce1b883a09963 0x26a65ac10d0619) (w 0x108265bc4ad009a 0x172c29d4cb9894a 0x32f62dd85309977 0x2b2a65fc3bf1439)) (q (w 0x1a646014acb8e7a 0x10ba661c3bf1983 0x12455b4cc5877e 0x331e34b863a956f) (w 0x183a664c5dd15d9 0x129420e4ccb8986 0xfbc32e4ccd8aa6 0x4644864ccf8d92)))) (q (q (q (w 0x334e1f9842c99a3 0xf32577c3d915dd 0x2fa66ac7ab100e 0x6143064cd78106) (w 0x17740c0860e99b3 0x337615583b499b7 0x60466fc5dd1995 0x338e1a983b499c3)) (q (w 0xc340e48a871205 0x2a1e48b8365021a 0x339635b81bd0c95 0x1822673c5971265) (w 0x175c3074ce98986 0x192a676c18719d7 0x9d45694cef8c5a 0x33c6281855495a7))) (q (q (w 0x7da577caef0a61 0x1b343bc4cf380a6 0x126624c849a99eb 0x14a224dc6cd07da) (w 0xf5c2944cf78a06 0x15845774cf98ac2 0x25c62ad897095df 0x7da67dc38912fd)) (q (w 0x33ec5014cfd84ca 0x28261ac8a0899f7 0x33c267fc0fd15a1 0x3f45a44d01823e) (w 0x162c2e6860c9693 0x341660883a69a07 0x15ce2b685730a35 0x14aa683c62d0e65))))) (q (q (q (q (w 0x301a684c529005e 0x14bc17782e90596 0x343615c871c9a17 0x27d2657c5d5195d) (w 0x3640904d0f830a 0x3fc1ec85309a23 0x34561b7892c9a27 0x1b9468bc4090cd9)) (q (w 0x21c4924d198e6a 0x17c42698624810f 0x347639d8bf49a37 0xb6268fc1831365) (w 0x348e15c8d2181de 0x70a692c73b0aa9 0x1cec4a54d278486 0x34a61eb852c9297))) (q (q (w 0x1942695c5c70ee5 0x12942aa4d2d87ae 0x11ec2964d2f8aa6 0x30a4295447b8a56) (w 0x34c60c3860c9853 0x256a699c2910749 0x1542a94d358e86 0x11f43604d378a9e)) (q (w 0x34ee0c383a49a73 0x1acc3254d3d86de 0x35062ea8d349a7f 0x350e281855d16fd) (w 0xe926a2c4d5089d 0x7ac55f4d478312 0x2dca6a4c4110c5a 0x18926a5c183052e)))) (q (q (q (w 0x1b1c4ac4d4d89ba 0x14aa6a8c3831a9f 0x6241d34d538a0e 0x355e12486c29aab) (w 0x19326acc5071a51 0xdc41cf4d5b8c5a 0x17bc3ab85849abb 0x358669b800e9abf)) (q (w 0x358e39d840d0ce9 0xae46b2c37105f9 0xa5c26387049acf 0x35ae12386c29ad3) (w 0x1c126b6c5091a6d 0xf5c2224d6f8526 0x35c620384d50d0a 0xe826b9c19d0ca1))) (q (q (w 0x127c2234d75831a 0x35e620e854e9aef 0xe826bdc1eb0431 0xf5c67b4d7d830e) (w 0x35fe1b2831699ef 0x19226c0c5090aa5 0x349c3244d838e5a 0x113a693c72d0c9a)) (q (w 0x175c29d4d8589ca 0x36260bf83a69b0f 0x1cfc18b4d8b8526 0x363e2dd85289b1b) (w 0x17f26c8c1e90625 0x5fc5874d9388b6 0x365e16382ea9b2b 0x70a6ccc7e903bd)))))) (q (q (q (q (q (w 0xc6c1744d9b8482 0xc6c0dc8d969b3b 0x368603784469b3f 0x55a6d1c92b05fd) (w 0x26ea6d2c5bf010a 0x324417f83670186 0x9ac37949bb85f6 0x6e416482e69b4f)) (q (w 0x36ae39e830e9b53 0x19b26d6c4f70a7d 0x15b422b4daf8e6a 0x1cec60a4db188de) (w 0x276639e89d8982b 0x36ce36d87350ce9 0x36d61bd838112cd 0x76a6dbc0310385))) (q (q (w 0x36e632e866104b6 0x310a6ddc62d160d 0x1ee2621c22d0696 0x28726dec0e901e2) (w 0x3ec3dd4dbf8b2e 0x137422f4dc18a0e 0x24ac17e44dd89a6 0x6c3dc8db09b87)) (q (w 0xb5c3b382d90eca 0x215642a82d89b8b 0x327e39b8509193d 0x371e26281850c1d) (w 0x36ea6e4c6bf0c9d 0x16e44ab4dbb8cfa 0x46c5c381ac92af 0x1fd43f987b70fba)))) (q (q (q (w 0x373611a876a9b97 0x373e13b84af0de1 0x14fa6e6cdcd05ad 0x374608d82ff0086) (w 0x26626e9c4890805 0x2c626eac5e906ee 0x47c4b44dd78206 0x37660bf83a092d3)) (q (w 0x314a636c55d18d9 0x8410c4ddb831a 0x7bc5444ddd836e 0x377e2cc8a4c9513) (w 0x37862cc85dd1499 0xbfa4a8c9510a79 0x6f41684de38232 0x24a61c189289bcb))) (q (q (w 0x379e281855d1a51 0x37a614b818f074d 0x10b25fac62d17e9 0x11f41f24deb88d6) (w 0x1e3439485589bdb 0x1d0c2ea87789bdf 0x37ce35687649be3 0x1bfa6fac4250c11)) (q (w 0xf5c2974df78d8a 0x37ee23b86489bf3 0x37f624182490d81 0x1c7252ac0e314a9) (w 0x11942d64dff8e92 0x122438989cc9c03 0x1cf45444e0397fa 0x150454c89509513))))) (q (q (q (q (w 0xc34187810d0e5e 0x2bda702c5d50e7a 0x3422703c5030ab6 0x38c4a74e098b0e) (w 0x120e2418d569c17 0x33da5f0c6fd17c1 0x158442c4cf78aba 0x346e2af8d1a90b3)) (q (w 0x25a2680c73f1a01 0x6546d249698e7e 0x35c62ae8d709aaf 0x2c2a429c56110a5) (w 0x16845e64b0b8ea2 0x2e860c18ba0979b 0x30ca606c2311819 0x179424d4c338e6e))) (q (q (w 0x304e39a8c128937 0x1de03b800900f1 0x1e6279845909e1 0x426084800b0215) (w 0x42e2fd845d0bfd 0x13c633887210ce9 0x2f3a279c4651845 0x168461545fb88ca)) (q (w 0x126e25b849a8bff 0x253a338c0d114e1 0x6c45f44675834a 0x16242ca845694e3) (w 0x27ae31489ea979f 0x5724dbc9b710dd 0x2f4c1014c239bfa 0x1ee440f871c9857)))) (q (q (q (w 0xfd41f9811305ea 0x369629d853d1212 0xbfa6fec1ab05b5 0x283c32f4e0d83a6) (w 0x383e12a8251141f 0x11ec018864507cd 0x384e1f9865c9c23 0x13d458f4e158c52)) (q (w 0x1cca58fc53b085a 0x38663a88e178e72 0x1d3409681710661 0xeec34d863a825b) (w 0x10dc2954e1b8e2e 0x387e4be852f1c3b 0x388639b85090ab1 0x388e22b858f0a31))) (q (q (w 0xbfa712c7b919aa 0x1462713c1130582 0x1b62714c5a113fa 0x1f2c0794e2b84b6) (w 0x122c2184e2d8f56 0x6ba4f7c3ed13de 0xa242684e2f8462 0x62c3084e318516)) (q (w 0x237a719c59f098a 0x332a46fc5dd0bae 0x1c5c29e4e358bae 0x1b9c2784e378c7a) (w 0x38ee34c8bd49c73 0x17a44ccc3831331 0x272c54a4e3d8232 0x390634c8b909c7f))))))) (q (q (q (q (q (q (w 0x390e36383830efd 0x21760c0818510b9 0x29ae39a8a6b0ced 0x38b2722c5970c11) (w 0x1562723c1130236 0x1c12724c7370be6 0x33d2725c24f04b6 0x156c6c74cf58e26)) (q (w 0x1c141198b569b1f 0xb1c6ce4e4d8dfe 0x14c02b85509b3b 0x11c02585509c9f) (w 0x11ac34e89669ca3 0x29ba729c63f0c7a 0x368272ac73b081a 0x177c3bc4da187b2))) (q (q (w 0x249c3bd4e578e92 0x396e40b84029cb3 0x39762ef85e512cd 0x138c72fc4db08bd) (w 0x398e396852e9cc3 0x399630784650c19 0x772733c4b512cd 0x20c2734c7b70fd6)) (q (w 0x38067008e6b9002 0x2fd2736c3771af9 0xfdc3304bf58cf6 0x2ee414689669cdf) (w 0x39ce04881789ce3 0x18b40f4867d0cdd 0x39de6de84569ceb 0x27ac31e846b0d5d)))) (q (q (q (w 0xc4a357c1a50c52 0x310c38f872b03c2 0x8e43874e798ee6 0x1eac3de42398486) (w 0x6b43db87e09cf7 0x1fd43e98be49cfb 0x76a5f2c7b70f62 0x1dfa0edc7f30fd2)) (q (w 0x130c3824e7f8bca 0x208c2ea877e9d03 0x12244dc48238e3a 0x2aac165800e9d07) (w 0x1c6432f4e8585ce 0x2192743c1d305fe 0x24bc4354a4d949a 0x154a744c365071e))) (q (q (w 0x3a2e285873f023a 0x161c2cb877310f9 0x3a3e23a84469d1b 0xf4423d8d090042) (w 0x21ec57a886e9d23 0x924123815c95eb 0x1fbc41685a88493 0xb6400d8e7c9d27)) (q (w 0x122c37f4e7d85ae 0x14ea74ac6cd0ef2 0x207a74bc5e507da 0x3a661f983f51b7a) (w 0x280a74dc1a905ad 0x10643394e9d8636 0x3a8639d81eb1d3f 0x2072751c0c31c59))))) (q (q (q (q (w 0x1b52752c5d30b9a 0x7844ef4ea784aa 0x282a4efc30d12e6 0x1e32754c5a501de) (w 0xee44dc4eab9316 0x364639e8d909d5b 0x111a757c5971a61 0xf642988eb18042)) (q (w 0x375e18d8dd69d67 0x19ba75ac1c9152d 0x1cf473a4eb78392 0x3ae62cb851a9ceb) (w 0x19ba75dc04b0835 0x204c2014ebd8cf2 0x195c17d4ebf903a 0x3b060e982fa8caf))) (q (q (w 0x3b02761c1d3040d 0x6143084ec18572 0x24242f18a849d8b 0x17743044ec78ef6) (w 0x3b2e35089669d93 0x33ce1878cf30621 0x28aa72dc7b91cb5 0x19dc515c31707d6)) (q (w 0x36dc3244ecd8e7a 0xae46f14db78c96 0x3b3e27f871c9bc7 0x14f2768c5cb1215) (w 0x5fc4d94ed38226 0x3b5e1bb839e9dab 0x3a60cc1191831 0xbea76cc02f01a6)))) (q (q (q (w 0x5a41804edb9452 0x363e2818d8e9dbb 0x3b7e2dd85031a11 0x1ee2770c1871995) (w 0xc3a771c4570222 0x14e41804ee5858e 0x3b9e12f89668a73 0x3ba615d82bd1671)) (q (w 0x2f160e98bc51351 0x822775c3bf13d5 0x39ec0324eed8346 0xffc08d8aa29cf7) (w 0x3bbe3ee87f29547 0x3bc63a2858f0ec5 0x32d2779c72505cd 0x14e476d4cb586ca))) (q (q (w 0x14e60e98371178a 0x7da5e2c183074d 0x1072106c049041a 0x1b2c4b34ef580ae) (w 0x1a640d28bd49def 0x3bee3a187649df3 0x2a1277ec7b70fd5 0x17543044eff8b16)) (q (w 0x259a781c4c31e03 0x1072782c69d0d36 0x156c2a84f0780a2 0x3c2e01681c29e13) (w 0xb5a786c597197d 0x1b443bc4f0f8576 0x196c1024f118bb2 0x3c5661c83a69e27)))))) (q (q (q (q (q (w 0x3c5e0d082870411 0x81a5dbcbb709a1 0xf2431f4f198cb6 0xffc5724f1b834e) (w 0x2fcc3084f1d83aa 0x309a78fc4bd0776 0x33d429d4f2186d6 0xb0438e4f238912)) (q (w 0x3c9e27386249e4b 0x1fcc794c1d10f61 0x3cb6149839e9e57 0x1d8a797c1d31b45) (w 0x1d92798c7450ada 0x18e416b4f338e8e 0x3cde36787f29e6b 0x2e4a79cc31b0629))) (q (q (w 0xe7a79dc629077e 0x8cc37f4f3d851e 0xaec1984f3f8e0a 0x3d0e2ca86109e83) (w 0x1c1a7a2c2250fcd 0x119437f4f4788ca 0x10b27a4c69f0ec6 0x7727a5c48b0922)) (q (w 0xdac3fa4f459e8a 0x2a4448e4f4d86ea 0x17a460c4f4f8d8e 0x3d4627b8e289833) (w 0x115a7a9c73d062d 0x3fc5214f558926 0x5cc0b483a09487 0x3d660c183a09eaf)))) (q (q (q (w 0x197a7adc3bf1091 0x1b1c5328f5d8e22 0x3d860e98e269ebf 0x38b27b1c58b12cd) (w 0x24ac5004f6583a2 0x1ec27b3c5d70232 0x4646d14f698236 0x3db60ec8aa29ed7)) (q (w 0x3dbe12b825f0cbd 0x3dc64e981fb05ad 0x259a7b9c2b9073e 0x271a7bacba10976) (w 0x63c6994f77834a 0x348438d89e89ef3 0x3df607887b09ef7 0x81a7bfc4930e09))) (q (q (w 0x3e06201803b0086 0x219440885910fe1 0x3e0e27b853b1f02 0x21fc43287771a8d) (w 0x15cc3f78825099a 0x1c04383848d1f06 0x146c28e84690526 0x12247bf4d4789ee)) (q (w 0x125c24587049f07 0x216c2738cd69f0b 0x335e0bd88750306 0x14ec7c3c0411d45) (w 0x39727c4c4f7121a 0x1c1438084f30d3a 0x13ce1b583750eee 0x4c7c5c1a70411))))) (q (q (q (q (w 0x1c7436786369f1b 0x1fb406687491cae 0x204440b87af0fe2 0x3dfa31bc0411f02) (w 0x18de29d86371e46 0x3e0440881110f5d 0x243429d8f830082 0x3c8e27b851d0792)) (q (w 0xa4c43f84f31e59 0x1dd45d086d889e7 0x1c0438384cd09e6 0x20b442585ab0d32) (w 0x3e143f78819104a 0x11a41498f230ae6 0x13ce27b851d0a36 0x3dfa791c01f0411))) (q (q (w 0x1ee440b8f811ba6 0x13dc486853b0082 0x17fc34f87069eff 0x81c01b8dac9f07) (w 0x14626d6c1d507fe 0x1b5a5f9c3c517e6 0x7ec53b8ae50926 0x21144268bbd17aa)) (q (w 0xf347114f8f97a6 0x6845424e23901a 0x25327c8ca770406 0x179429d8f938926) (w 0x3e5e161871c9f2b 0x3e6640088310b55 0x30da7cdc4550b55 0x162440e4f9d8b1e)))) (q (q (q (w 0x14ec732860d0912 0xb127cfc4f70c1e 0x93c0ef4327864e 0x1fba7d0c2050412) (w 0x10c1024fa38922 0x3e9e41685aa9f4b 0x3ea60d782210589 0x3eae3b987410ef1)) (q (w 0x3eb6474879b11f5 0x259c42087471be5 0x77a7d7c58f0fde 0x38bc0d78207043e) (w 0x1fb47d04fb19f42 0x3ebc7d34fb388ae 0x118c3084fa78fde 0x3ede6048c389f6b))) (q (q (w 0x3ec23a7c74f0e39 0x1ebc3db87e70fc2 0x3b0c71782049f73 0x1edc72d87e103a6) (w 0x3eb67d688fc9f77 0x3ef61028e2f040d 0x3efe00b842719a9 0x3c527e0c2970e0d)) (q (w 0x69416e4fc397de 0x3f1e32d877e9f8b 0x3f264a6849312cd 0x115a7e5c7b70589) (w 0x177c2f287431ea2 0x3f3e0d482dc9f9b 0x1df43bf856f1ea9 0x3f227aac7b71e9a))))))))) (q (q (q (q (q (q (q (q (w 0x3f264a6890904be 0x3f462b78a5b10d9 0x18dc7e9c79b10f5 0x1fbc61c811307f2) (w 0x16ac41688330f56 0x21d429d804108d2 0x3c5c7a6463790fa 0x3f0c0c48065073e)) (q (w 0x115c40c87c31872 0x351c43d482d97de 0x161c7d586970f36 0x13dc28e83bf0a36) (w 0x3d4a419c8750eea 0x26fc43581ef058e 0x21e41b2883306e2 0x20b424983f91cfe))) (q (q (w 0x43443e8637027e 0x14ec020851b08d2 0x14741df83c9121a 0x3f2231bcbef09ee) (w 0x2fbc31b874317fe 0x11a429d886910da 0x18de27b851b0a3a 0x204c0668bcb0805)) (q (w 0x124c22b881d0f72 0x20b6020894d0e86 0x13dc28d8fd10c6d 0x20ce3c8887c8c6f) (w 0x163c5e5c87510fe 0x3d4e668886a9a8f 0x21ea771c0411dc5 0xefc2798fd18f2a)))) (q (q (q (w 0xfe443a84f70a3a 0x1e4443e8ab11dc6 0x2434436887510fe 0x351c1e4853b08d2) (w 0x13dc28d851d0c6e 0x19fc272844489e7 0x351e3cf887c8c6f 0x28ec7a94ee390ea)) (q (w 0x20b44348f5390fe 0x4342798ee30b1e 0x146c234853b121a 0x13dc28e83bf0792) (w 0x100c32a871c89e7 0x20b622a856f1cae 0x3f0c7d8818900c9 0x20b458085ab07f2))) (q (q (w 0x203c3f187c3105e 0x203440588090fca 0x33541e680cd100e 0x20b629d804108d2) (w 0x3ec2417c56f14b5 0x1fbc40e87db0fd2 0x109c1f9882f1fab 0x104234882d07da)) (q (w 0x27bc40e482d8a76 0x1ec47df8cd50ade 0x11a4416811312b6 0x243427b853b0082) (w 0x8241498fd2905b 0x21f44168017003e 0x196c0ef482d90ea 0x115c11a87ed0406))))) (q (q (q (q (w 0x87c14384930eca 0x3f244a68d350e86 0x11a45f7882d0b1e 0x243427b853b0082) (w 0x3352417cbcb105b 0x3f2602089ef8222 0x1fb43dc81131f61 0x109c1f984570fc6)) (q (w 0x3f260208fc907da 0x7c10482931fa1 0x20bc2c78fc9002e 0x14ec486882d10fe) (w 0x13dc28d851d08d2 0x36947d8482d90ea 0x1d0c580842707e6 0x20be22b87ed0fc6))) (q (q (w 0x5c00f8f131d7d 0x2534249882f0782 0x11a43cf887d0b1e 0x243427b853b0082) (w 0x21d4416886d1ea6 0x1474486810d10d2 0x3ef2416c4f70a36 0x3ec217bc71d05ee)) (q (w 0x18ac40f87db0fda 0x1c742b78fd4905f 0x20be7dc80cd105e 0x207c3f0856f05ed) (w 0x36962c78fa685ef 0x74c66a801f0409 0x26e2789cfbf07e6 0x13327a9c3c107da)))) (q (q (q (w 0x1edc17b4fa7852a 0x13dc1e08f530f72 0x1040898f131f7e 0x4443d542f788d2) (w 0x19ec3168abe9f93 0x13ce279882c957f 0x1112416c7b91ea9 0x3a343d3870b0e12)) (q (w 0x1664432835d0c02 0x3e42384c59710fa 0x206475f8c390cb6 0x1c243a087790926) (w 0x16241f5877517de 0x1a3a385c86d10de 0x12242228ebf0ca6 0x1a5c14987070966))) (q (q (w 0x1d443c78e8d10f6 0x21bc1ae870b10fe 0x158c43e886510da 0xfac299851110d2) (w 0x243427b853b0082 0x16642cb85890c02 0xe6c73f470b8c62 0x259c24484930c1e)) (q (w 0x259a7aacbef04fa 0x1fca7c8c3f9039e 0xa1c7aa4d999b32 0x3f562448cec9eab) (w 0x11a41db83bf0e15 0x109c17b882e8e17 0x13dc48183c107da 0x26d217bc04108d2)))))) (q (q (q (q (q (w 0x21b42c484691eaa 0x3afc02d8f18905f 0x1c042598489088e 0x21ec34b82930e0e) (w 0x21fc3a8878f1d1a 0x21b41ae886f105e 0x21a42b1887d10ca 0x11a41db85330a22)) (q (w 0x1624300804107d6 0x14ec17b85990b2e 0x39fa417c90d09ee 0x7c249820505f2) (w 0x3c4c7df8cd51d7e 0x3c8a746c0410226 0x2afc4794f19802e 0x20ba55fc8ed1196))) (q (q (w 0x124c75f470b8e16 0x90c43d8fab15ba 0x2fa44f081c50f3a 0x1fd2417c6310632) (w 0xe0438886971702 0x39fc3bc8fab06f6 0x1ee43db8bcf0926 0x2f6c417886b0226)) (q (w 0x434434887d10ca 0x165c2c480410b0e 0x243427b853b0b32 0x11a41e483bf127e) (w 0xc32417c70b0b2e 0x5c10281c90256 0x2fa4504819d13de 0x21f4432886b0632)))) (q (q (q (w 0x3a34086886910ee 0xbdc49f853b0082 0x14ec486870b105e 0x165c2c4846909ee) (w 0x146c28e84f30b32 0x2b6c4ca42f789ee 0x7cc33944f39ebe 0x1d0460e83108e17)) (q (w 0x4ac188482f8e3e 0x16442d189b893df 0x4c607459181da 0x4c00d820895b7) (w 0xa1c4fc8ea695bb 0x16447c48add0526 0x1dfc76d849304b6 0x104061853906e2))) (q (q (w 0x2fbc48684f70a76 0x3e841bb8fc68a73 0x9f414387f30fd2 0x4c00d8add040a) (w 0x50c5874b818082 0x2fbc29c8b811d46 0x14ec02082f710da 0x21fa29cc90d09ee)) (q (w 0x303e43a8b819fa2 0x39fe7c48add0526 0x30e410380af00c9 0x5e41b9836903be) (w 0x122424a83ed07f2 0x1edc3df87e70b22 0x50c0a281410f5e 0x1040618e7f01da))))) (q (q (q (q (w 0x51648684f70a76 0x51273fc67f1b65 0xbdc29c886d19a2 0x21fc3c7887a8a73) (w 0x21d2746c87d0526 0xbe47d94f238f3e 0x253448484930cb6 0x10443e85a10b1e)) (q (w 0x3e24009801b040a 0x13dc29d82d305ee 0xb4c29c8f23121a 0x122424986fe9eab) (w 0x3d542d28ee29f67 0x3f0a29cc2d30a72 0x30c3db886d02fe 0x14e428c801d1d46))) (q (q (w 0x243427b853b0082 0x21aa7aac2d305ee 0x9fc3f94fc397ba 0x38c6688fc29f8f) (w 0x3d567aa82d305ee 0x263a7ebca7b10f9 0xee47de8f5305f2 0x1043db87e1077e)) (q (w 0x3f6648684f70a76 0x1047518f551fad 0x243428c853b003a 0x14e416982f709ee) (w 0x3d560cf82dc8a73 0xb72416c1111059 0x11a47aa882d003e 0x13dc29d80410a3a)))) (q (q (q (w 0x3b5a416c869121a 0x3c407487b71872 0x3f5c416851a9faf 0x243427b853b0082) (w 0x14e44368bef10d2 0x2e363a58b8c905b 0x1df4249874908ad 0x3d543f94fd78efe)) (q (w 0x3f6e5c68fd7070a 0x3f6a7eec2330411 0x1ec428d851d08d2 0x13dc29d80410f72) (w 0x124c7cc4fdb921a 0x3f7e3be877f0e92 0xee47a98e991bfd 0x37fe07484f7077e))) (q (q (w 0x3ee25f0cbe10411 0x3f627dcc01d077e 0x3f6627b853b084e 0x3f6a29cc53910d1) (w 0x1dfa7edc90d0222 0xfcc7d04fe18d9e 0x2bc73d4fe3884e 0x21d43cf882c9fcb)) (q (w 0x3f9e15e82d8905b 0x3f6e16e81a31fb5 0x15e27f4c1a305b9 0x5bc249881d0b1e) (w 0x1d0c484894d1c52 0x3c407487b110fa 0x13dc29d80411fb6 0x14e64168539121a))))))) (q (q (q (q (q (q (w 0x2062416cfc310d1 0x28a43bc83270926 0x1fa47d043278e2a 0x3f0e10287f31f22) (w 0x1dfc7f5c1670c1d 0x2414481865b1772 0x3f5c2448fea9fdb 0x1f9c3f687f11fd7)) (q (w 0xa2c1448fed1f42 0x2eac2ca8b8d1f86 0x2b74102851916c2 0x3e24009801d0036) (w 0x13dc29d80411bbe 0x2d0c2674fed921a 0x12242318cd51ba6 0x1464304818b1fb2))) (q (q (w 0x16643d688171056 0x14ec0208ea30f72 0x3fb448680c309ee 0xa2c4258ea68f5b) (w 0x124c3a587f71032 0x16543bf877d1fae 0x2d845d582f903a6 0x6c56e82050a32)) (q (w 0x3fb43d68013003a 0x13dc29d890d05ee 0x3fac5e747ad8a72 0x118c7eb4b438b2a) (w 0x1464306860902ce 0x1047ed8dbd1686 0x1eb448684f70a76 0x96c38145398a72)))) (q (q (q (w 0x36ba381c281040e 0x1eb633c86db0c5a 0x1fcc61c8373073d 0x20842b7871d0576) (w 0x1edc66a83f31ea6 0x13dc0d181a50f62 0x3d5416e804108d2 0x1fcc3818bf09fb3)) (q (w 0x163c38e86b10576 0x3d4c21288210ade 0x3efc66a884507e6 0x67c3dc87b10f6e) (w 0x11a427b81a3034a 0x146c28e8fd905ba 0x243427b853b0082 0x3f6640c88208e07))) (q (q (w 0x2ba7edc3ed07e6 0x81c38080650996 0x3f6c40c874e9fd7 0x444381474f87da) (w 0x1c0e29c82f7121a 0xdcc73d81830739 0x1ec461c87f3040e 0xda4198439d8f6e)) (q (w 0x3a644108659073a 0x13dc2b785710e3a 0x69407880e90f6e 0xe727edc2d5033e) (w 0x1ce418b439d9672 0xa2c14087f29fdb 0x3fc623786b09fdf 0x3fce2d0858f1039))))) (q (q (q (q (w 0x3f1a7fac98b1fd9 0x1a1432842898512 0x8dc1ce4fc78d66 0x3fde3db82bb1872) (w 0xc8a7fcc1911ce5 0x3fb41898ffb871e 0xb4c16b82b70e72 0x80c0e4890d021a)) (q (w 0x93c73d82049ffb 0x3ffe3d887f30512 0x1fca800ce7b1f41 0x5e2801c36906e6) (w 0x50c0a08591092a 0x401651d88688283 0x3ee61f984271f71 0x21aa803c7470ed1))) (q (q (w 0x402643688691476 0xe7c23282010865 0x67c7ed90030b56 0x145c6de883501de) (w 0xe7c1b981dea017 0xb5c15d8c390406 0x402e1f9900b201b 0x403e36b8f5d0661)) (q (w 0x9f461c815f1cb6 0xe7c1d0845103f6 0xb547ed90030b56 0x3c43db87b1033e) (w 0x36f441a884d0186 0x3e6a7edc0ef0082 0x2f1473d4f9b88a2 0x400c7a050118412)))) (q (q (q (w 0x15c480882871872 0x404e3db87b10ade 0x11bc7fbcff705ad 0x396c80985ab08e2) (w 0x400c79650139f36 0x402c809819f1fb6 0x20d43db87b101de 0x3c43d787e71b7a)) (q (w 0x30e27edc0c30082 0x1ab41cf900b9e66 0x67c8065013a006 0x124c1fc8d6f2026) (w 0x3e742d084570912 0x21143db87b11fb6 0x3c43d787e71b7a 0x145c42480c30082))) (q (q (w 0x1d3461c839e9fb7 0xb5438e8f532006 0x3a641dc8fe3033e 0x1f9c3db87b109ee) (w 0x403a806c0f10f5e 0x88c0fd829302be 0x400c1ce839f0742 0x30c3d8819f05aa)) (q (w 0x11ac2368e5b1fee 0x3c48068cd508a2 0x1046de884d0186 0xaec61c9010873b) (w 0xe740d289f705ae 0x1edc27b8fdb0a32 0xe76061804101e2 0x119421980611ff1)))))) (q (q (q (q (q (w 0xcbc2d582230656 0x3f6e41a856f1072 0x3fde12b825902f1 0x80c129825102f1) (w 0xe1c739500d9fee 0x15c40974e73a01a 0x3e8403081911ce6 0x3f6c38e82bb05aa)) (q (w 0xfb41f98e991fe6 0x200c6de84f70a76 0x1ec43eb87d30f92 0x3bc07887af0fce) (w 0x59c1314fdb8a2e 0x81c73d808f1fd6 0x5e2807c7af0f7e 0xa2412982510322))) (q (q (w 0x1f5c3f9900f04a7 0x403e3d887c500fa 0x404626580ab0539 0x8048088fa70dfd) (w 0x4b419881671fd6 0x196432a900f0446 0x1f42b785710e3a 0x1ff43e285ab0d62)) (q (w 0x396c3d787bf0f62 0x2ba096c0411f36 0x39ec047826302ce 0x1954129808f840e) (w 0x2ce43f9812f0e3a 0x1ec43eb87d31072 0x3f941034feb8082 0x19640b6815f1fcb)))) (q (q (q (w 0x403e020871d0662 0x2b60c881650159 0x2b40bc80b10121 0x1c44197865f03fa) (w 0x1ec43eb87c9201e 0x24611180411cb6 0x1c7473d8659040d 0x59c0b8832b015e)) (q (w 0x396c38386d70122 0x3fe2048c2230082 0xcbc19586d7052a 0x2c6111871d0cbe) (w 0x5960b3815f0661 0x2ac0b8816d0661 0x195437f829d02ca 0x7ec10080b10e22))) (q (q (w 0x2467f582230122 0x114c238846f08ca 0x20ac0cf82d5025a 0x1f5c3e4884d108a) (w 0x3e6c72d87b10ffa 0x2ae0618041106a 0x2c659c8fff0405 0x4b638286ab046d)) (q (w 0x4b2051c0a70146 0x28c0bc809f0142 0x8241018e7b0cb6 0xa240c88e72813f) (w 0x87c1c3809f0143 0x1f2440182bb0162 0xb5c72d87b10fae 0x27e7cd85ab0ae2))))) (q (q (q (q (w 0x4bc05880a1046d 0x1f4c3e488030576 0x28616b87b10fae 0x27c229847108de) (w 0x20d47cd8e5b0156 0x27e02080c3108a 0x7f4051c0ad1fed 0x23e3d887d7011e)) (q (w 0xa24128819117c9 0x1d1c09787f3011e 0x67c16a807d0e3a 0x1ec43eb87d30f8a) (w 0x36cc43c408f8186 0x72455f886f0d0a 0xfac14482031efe 0x39ec43f88770f62))) (q (q (w 0x1043d787e71f42 0x3c3c48684f70a76 0x124c1fc8821011e 0x16842c78ff30912) (w 0x1ec46de8fdb013e 0x10406180f10f6e 0x243427b853b073a 0x28c103408f81de)) (q (w 0x15dc3a687f304a6 0x67c16a807d0e3a 0x3a641dc8fe31ea6 0x3bc27b8427084a) (w 0x1f9c3d887d70f8a 0x30c02080f10f5e 0xb543b58090813f 0x1f5c3e4884d033e)))) (q (q (q (w 0x10472d87b10ffa 0x11b472d80a10186 0x1144229846308d6 0x23c28c809f19aa) (w 0x30c02080f11b7a 0x243427b853b073a 0x145c424408f81de 0x21ac1448ffc8123)) (q (w 0x21fc0d28fa11cf6 0x1ec43d787e71eb6 0x10429c808f01e2 0x1c0c48680c30a76) (w 0x3ff4435409f89ee 0x6945ea80b10466 0x23c0788f5b10fe 0x30c29d80410a72))) (q (q (w 0x27c27b8703121a 0x14e404781a51e1e 0x400c1d0408f8e06 0xe9a04fc17f0f62) (w 0x5fc04f80a1850e 0x14ec02080c31f12 0x146204fc90d09ee 0x14e404f801d028a)) (q (w 0x27e04784f70e06 0x21fa051c6ff0539 0x29e486810d2012 0xfcc22b87ed03bd) (w 0x14e405340ab87da 0x10ca047c09f011e 0x72c3f9409f83fa 0x97413140a78406)))))))) (q (q (q (q (q (q (q (w 0x14742348cd4815b 0x68c4a740b18a36 0x11ac3b5412d81e2 0xbec1948148828b) (w 0x39ec0528289057e 0x11b472d8fbb03a6 0x1ec428b8cd508a2 0x5b638a87628293)) (q (w 0x1462047ccd1011d 0x3f9c7a941719bea 0x16545e78dbd0a3a 0x5c41f684f70b12) (w 0x13dc486853b0082 0x33547df8eec82e3 0xaec1278fc28403 0x4b47aa82db040a))) (q (q (w 0x33547df82010346 0x14ec02085171fce 0x16240b8890d09ee 0x61c7cf42018b2a) (w 0x10406180f10f62 0x147448684f70a76 0x77a11bc4f70402 0xb540978203201a)) (q (w 0xcac0bc42538576 0x94c38e8839065e 0xb54111882284a7 0x39ec103820903be) (w 0x1c1298167030a 0x1ebc3f387b10fa6 0x125441081190186 0x30c3db89050926)))) (q (q (q (w 0x4002003c53b0082 0x1ec415d82d50512 0x28a129c7af0fce 0x88c0bc8ff1030a) (w 0x20e4197832b0442 0x1ff442282530e3a 0x30c3db88210f62 0x20e41958f708147)) (q (w 0x208405182b90e3a 0x12242498495000e 0x1edc11b8bcf120a 0x147406180f11b7a) (w 0x1044f485890402 0x5c448684f70a76 0x33542318608800f 0x146c28c80c301e2))) (q (q (w 0x13dc29d8041000e 0x14e40478171121a 0x12242318e22800f 0x146430480f11b7a) (w 0x5c400385970a36 0x13dc486853b0082 0x1e3c55f4007811e 0x6c74682088147)) (q (w 0x165c29c8f890026 0x1c17b808f0b32 0x14e404785971282 0x604231860a82e3) (w 0x740618fb919aa 0x62c73d41798082 0x11442318fbb0c16 0x3e240bc8df519aa))))) (q (q (q (q (w 0x146429d801d0082 0x23c27b890d0186 0x1e0b8800705ee 0x146429d801d1f0d) (w 0x377c0b8c4f7121a 0x2460488fc482f3 0x8061048f8f1f41 0xadc43f8ff510d5)) (q (w 0x277411781c905ae 0x182c6e980a90d5e 0x4341008e7b030a 0x1f9c4228817034a) (w 0x21e2054c0410f5e 0x46405442019cfe 0x3c40748dbd0a72 0x14ec48680411f8a))) (q (q (w 0x24428c83c513ee 0x2a600384f7011e 0x374c73d8be117a9 0x27dc05486090992) (w 0x3a407881a50122 0x3f146de8845102e 0x14ec020808f000e 0x115a048c90d09ee)) (q (w 0x2f3430484891f3a 0x3f146de80910b2e 0x13dc486853b0082 0x77a048c007011e) (w 0x2ef442087e50232 0x2502054c24f0082 0x81431480a90526 0x6c7c68f1b176a)))) (q (q (q (w 0x16542cc8f890026 0xbdc003808f0a72 0x13dc29d890d0122 0xf246ef8f888153) (w 0x1c04780a90a32 0x2a627b809105ee 0x18241e48f9d1d05 0x2a42cb8bcd0a32)) (q (w 0x2434061853b0082 0xbdc003808f09ee 0x1e3c47240078122 0x175c43e808f8f22) (w 0x1e6c2eb88e88123 0x24604888fd11f6 0x2a61dc83f51ea5 0x115c29f81171b79))) (q (q (w 0x3a427b83b90152 0x1a11bc5e70bc2 0xec7d240918122 0x36f4129c1170a7e) (w 0x13dc2f385e108ae 0xbde2f480068513 0x5ac1cf40918122 0xcbe149832b874e)) (q (w 0xe1e231846b0e0d 0xe767cc846f1e8d 0xe72014c0291b35 0x1a1cecf850ada) (w 0x14fa048c091065e 0x1e7c474432f822e 0x1e4c3c888b888a7 0x11c422988c288e3)))))) (q (q (q (q (q (w 0x1c2eb887d08a7 0x17421840918122 0x1c2f4809088e3 0x36c415e87b88123) (w 0x147441d82db0792 0x13dc2f381a50a36 0x14e6089853e892b 0x1ee42bbc5e708ad)) (q (w 0x146c2d082d9057a 0x1342305c4f70ae6 0x10c4103828104fe 0xfd402e8827039a) (w 0x73658087f112ce 0x20244218fef1be5 0x10c410383cd1016 0x122c29f8037007e))) (q (q (w 0x1c5415d81cd0922 0x182c16c8253033e 0x15cc28d85a10b2e 0x7367f484f70a3a) (w 0x145c3b4846b0511 0xa22305c2d50e2a 0x182c28c86ab8b42 0x182e0e684f705aa)) (q (w 0x1cd431686db1d79 0x8dc0a283cc8d5f 0x145c0788dbd101a 0x8dc5804703839a) (w 0x1ab43b5423781e2 0x210c38e87471fde 0x201c40588090c56 0x10c41038663079a)))) (q (q (q (w 0x125c29f8037007e 0x3c411b84910916 0x13dc129819f0a2e 0x145c3818f9d028a) (w 0x1c04881cd0c16 0x15de6de85768c57 0x1c0e1fa805d085d 0x168413e82931f5d)) (q (w 0x1da62f3874d8656 0x9fc128819102ed 0x1c743a38967025e 0xffc01e82071036) (w 0x45c29f803b0086 0x3fcc22b87d90faa 0x16842b6859709ee 0x67c2bb87690bce))) (q (q (w 0x14642b685a10d56 0x734074860b0c56 0x13dc0488afb000e 0x94c1448494807b) (w 0x13dc01e81a5179a 0x198a01ec091000e 0x179c7f9409183a6 0x3ec20e6c7b1025f)) (q (w 0x9fe29f8ab5084e 0xa261e687b9019a 0x5fc213c5e91281 0x200441885ab028e) (w 0x64162832d0bae 0x1fac40382890006 0x20643f784570fc2 0x146c28e84690ae6))))) (q (q (q (q (w 0x3ea2144c5e709ee 0x122c23842c58fc2 0x202c40c83cd0922 0x140008253058a) (w 0x14742b984690512 0xf400384f70a36 0x49c08880ce8513 0xa1c0948146824f)) (q (w 0x3e841028209039e 0x1ee400f80170032 0x3e643f5817f024e 0x179c234881908ae) (w 0x147400385730512 0xcba00cc4f70a36 0x4580812987ea 0xf3440587e08513))) (q (q (w 0xdc01f84311f7a 0x4248848b0a7e 0x3ef401f853e858b 0x2c043f083f500ba) (w 0xb1600082c51032 0x11a41628019084d 0xf428e85730a36 0x1c2eb84f7000e)) (q (w 0x14fc1ff8f808033 0x94c38181171c5e 0x204407380ed0b22 0x20643f88f990fc2) (w 0x3eb2196c51709ee 0x168c1ce432f811e 0x179c1978293065a 0xb144dc432f8ada)))) (q (q (q (w 0x9fa213c5e10bce 0x2c0406187e10fd6 0x742138b15058a 0x21fa13fc5e10bce) (w 0x9fa047c87d011e 0x14640478293070e 0x114c27b887d065e 0x39c2c8408f90fa)) (q (w 0x1c2f4808e865f 0x1c2eb8019007a 0x109c16081268033 0xf047898402811f) (w 0x1fc404788110006 0x179c29f82c51f32 0x147423485730232 0x1922001c4f70a36))) (q (q (w 0x44c5ad408f8cf2 0x7c00b8204824f 0x396a1c3ce270f72 0x10ca229c01d0152) (w 0x38b405184718026 0xcb419784651f5a 0x74c79684530a32 0x28bc09381c903a2)) (q (w 0x46429f83eb06de 0x179c2f0894109ee 0x23e2051c0030bd2 0x28c43e432d8d5e) (w 0xcbe35e81c28147 0xe82229c2930e0d 0x28c00c44958286 0x1646003803d0ae7))))))) (q (q (q (q (q (q (w 0x1642047c62d011d 0x3ca2d1c1f90ebe 0x168a2d5ce2715b6 0x168e0fc80070bae) (w 0x1ee40c68fb508ad 0x1a305c01d1c5a 0x3ef2315c1f90bae 0x1aae29f803f006e)) (q (w 0x9fa3b4c31910d5 0x13dc28b87c5828a 0x7e401e8019000e 0x1f7c24886aa8f93) (w 0x3cc3e587cf0fde 0x21fa355c0050002 0xa0438347d38f2a 0x303c3eac6ff0db2))) (q (q (w 0x1c7475f87610852 0x3a8c7d880c70a7e 0x1f5e40c884b1c5a 0x1f5c009801b1f41) (w 0x3fcc3ee87e91036 0x168435585e90bce 0x1f2428c85a50ada 0x1c01e84f70032)) (q (w 0x1c123e4c62b03f2 0x1abc45f87d78516 0x1f8645d88c3117a 0x238447186af11c9) (w 0x1f5c3f2c87f0f32 0x72c1bc87f50fc2 0x49c2128e2b0392 0x109c580884b1c4e)))) (q (q (q (w 0x179c2f4801d162a 0x1c01e862b0bc2 0x1f2408c853f03f2 0x18ac051814509ee) (w 0xf43e48517000e 0x38c438047d783f2 0xde43b087f50faa 0x212c06381270e3a)) (q (w 0x20063a38b9e8fc3 0x4c56e8e310865 0x1f843f2886c9007 0x20043fa880301e6) (w 0x7240e881cb1d7e 0x212c41285ab1c56 0x2c543f787cd1036 0x14fc2d285a11fe6))) (q (q (w 0x4642f485e70146 0x14642b6862b007a 0x1c27b87c90fae 0x1f7c71740a383f2) (w 0x38b43e782531b5a 0x7e401e84f701e6 0x21fc3cb887a8f93 0x1ec40d782528f9f)) (q (w 0x3e0c6088fef0fba 0x6be0fc803d09ee 0x6bc3e7c7cf10d9 0xf413f846b200e) (w 0x3b407381f9000e 0x17a427b85a50a32 0x2f020d7c1f9000e 0x21b44358865069e))))) (q (q (q (q (w 0x7e401e81af10d2 0x5247f241af81c6 0x118c236816b02ea 0x109c1808ab50a7e) (w 0x38b400384f70232 0x2a8c0fc803d15b6 0x169428c81d31c4e 0x389c5518adb1c5a)) (q (w 0xf427b81af03a6 0x18ac2b980a303f2 0x28e0fc803d000e 0x3afa0a4c5971261) (w 0x13dc16280a91e26 0x5d60fc803d000e 0x21d40d7c79910fd 0x109e051814910da))) (q (q (w 0x109c00c85d70005 0x28c0fc803d000e 0xe0fc80070bd2 0x182a051cf610f91) (w 0x109e093830103a2 0x13dc2d287c50a31 0x11b60fc803d000e 0x303a2b9c1171d45)) (q (w 0x9fc231846b08a6 0x1464315803d000e 0x9fe27b81f90006 0xcae3a682870655) (w 0x13dc751853f0922 0x7e40038003007a 0xa4c2f38da48e9b 0x1f1656e827d050e)))) (q (q (q (w 0x15b42d086ab0e9a 0xf400384f704fe 0x11b4315800303f2 0x9fc480800284ff) (w 0x28bc0938f6488db 0x13dc28c801d06de 0x9fc0fc8003007a 0x74451746ab88da)) (q (w 0x11b413f80030e9a 0x1aac2d087c50d56 0xc0fc800708da 0x9fe0fc82f70c56) (w 0x146c00385e70655 0x7e400184f704fe 0xbde1b687f484ff 0x118c07382c50c15))) (q (q (w 0x1664308851b0a32 0x174c01e84f7031a 0x9fc2c880070b9a 0x1d3a195c00303f2) (w 0x17545808175018e 0x391c21383670a7e 0x146c28c832b003a 0x1c2e685d309ee)) (q (w 0x9fc00c803d0b22 0x36ba0bac00303f2 0x233447c867b0db6 0x118c1dc846b08a6) (w 0x23d41f5862d02ea 0x7472380a30a7e 0xf427b851b0a32 0x175447e88ef0032)))))) (q (q (q (q (q (w 0x7e400380030b22 0xe195827f0b46 0x38ac47a8e4d0659 0x23f447781c903a6) (w 0xe1a051c8191096 0x28c2d5851d058a 0x180c2ca8bcf0fa2 0x17542e6832b0006)) (q (w 0x9fc00c85910ba6 0xf400384f70b46 0x3f2c38e400383f2 0x3cc431c863304a6) (w 0x18e43b540198aea 0x179c40e87b104a6 0x7e4003803d0032 0xc5e680ed01ce))) (q (q (w 0x665d184f70a32 0x28e7c88c2b12cd 0x3afa0bacf911855 0x3a8c29f84910146) (w 0x1d1c31c86a704a6 0x1c7ce87670ed6 0x27dc5e681f9007a 0xc27b85190792)) (q (w 0x6649880190147 0x80c12c825702ed 0xa745b341779816 0x3afc030819102ee) (w 0x1c7431a86291f42 0x3cc00280c7018a 0x1fa43ec87ff0a7e 0x207422b85730f9a)))) (q (q (q (w 0x1a6435387610ada 0x2c543f541778bce 0x6c78d86291f42 0x300c0bb80010026) (w 0x16942d0800709ee 0x7e401e80030b2e 0x25620bbc0190a2e 0x3e820c8c25b04ae)) (q (w 0x4c00d8f1b0c52 0x1fd212cc0f30002 0x1a9c38e82c302ea 0x5d6314863d0ec2) (w 0x132c0678163015d 0x19436582610e2a 0x73c1038a770eca 0x259a057c00517a6))) (q (q (w 0x1f405780cf9e66 0x3afc0ba81a10c72 0x1f043e388250a7e 0x115c40c87ef0222) (w 0x1f6002856d103a 0x1f2057c76116b9 0xf242d080070bce 0x13dc0bb851d077e)) (q (w 0x7e400c85970b4a 0x1e5c436407d8006 0x1f3c7d387d484c3 0x45c31c853f1f02) (w 0x212c4128f1d04a6 0x20643f788130f62 0xefc1e484f7103a 0x15b403e85e70006))))) (q (q (q (q (w 0x5dc28e85a1000e 0x7e400c859709ee 0x1d9431c817480fb 0x18a438e80cd0a7e) (w 0x334057876484ff 0x1413f8ebf0a7e 0x1d92057c8190e86 0x2bc3dc82530c72)) (q (w 0x1f42f287431f9a 0x5dc28e83c9077e 0x13dc00c856d0b42 0x6600181f9000e) (w 0x30e45d08065040d 0x207440c89670f82 0x24c203ecebf1f22 0x3ccc03e40a38146))) (q (q (w 0x3afc0ba81a10c72 0x15b440c81110a7e 0x1c27b85e7000a 0x6405181f9179a) (w 0x1f600183bf0792 0x14fc31c900b1f01 0x1ec408b8f1d04a6 0x179c40e88191026)) (q (w 0x13dc1e483bf00fa 0x28c2b68003179a 0x1f60fc80070032 0x18a40ba86350c75) (w 0xe7c12b80aa815f 0x5ac19840ab8406 0x1d840558fb71872 0x124475f88190c82)))) (q (q (q (w 0x18d460140ab8ada 0x124440c80af0156 0x30c06380c50a7e 0x962055c56d000a) (w 0x2ac09787cd0fd2 0xf427b807d0a3a 0x640518003179a 0x1fca03ec1f9000e)) (q (w 0x1ec41cf820304ae 0x18e435382531ffe 0x14643b580e701da 0x16945d18ab113ee) (w 0x6400184f700fa 0x1f61bc89668033 0xefc03e81a117f5 0x72c0e984911d7e))) (q (q (w 0x44c71381270a7e 0x645e684f7000a 0x7e4003856d0006 0x13dc12981cc8157) (w 0x28c05581f9000e 0x1a057c0030792 0x28c05581f9039a 0x1f2063c0030792)) (q (w 0x14fc180849106fe 0x684063811b03a2 0x645e684f7015e 0x1c051856d0006) (w 0x1f449040af83f2 0x179c0018019179a 0x1c647168adb0396 0x190431f82530d4e)))))))))) (q (q (w 0x7e4003856d007a 0x2bc28e80a30156 0x31e001801909ee 0x3cc29f8fa30f95) (w 0x1474063801b1c8e 0x28c2b680ab015e 0x7e401e800709ee 0xf60018019179a)) (w 0x1a9c4008fff014d 0x94c59587b10c66 0x147 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,54981420556329),(3,756656420283916329),(10,30240126607365),(12,562997787881816105),(20,98967322140813),(30,562997787881709596),(59,109962438246537),(60,1080987069898621072),(62,27203708975712865108738092),(67,544759511306622050728527675525),(71,1085497268072390852),(72,495452588557656105),(79,2951807851952473432101),(80,35737148137504),(81,1393934064272286729691201482556420734996070404),(84,27204041057644087159070738),(86,33247747683392912806502438),(88,247613700556333164107648778244),(103,37782916765043935490195500),(110,100067639189659),(132,116560313417877),(133,139653010940118),(147,47832917008403),(148,47834259333127),(149,106115691372716),(150,382836208453361669),(153,9224371956933029240979),(160,1906776785282857484290630801833990),(162,68725651382341),(164,563003285574426644),(178,549471593487933463),(182,68726725247027),(184,28413151353713248478396437),(188,29319919527919615060901909),(200,69827377356839),(215,15101075582),(237,17531416839961858464342022),(256,9408924955616275120230),(262,1035925232752582793),(274,216057927548972),(283,16617276999079299664230745996400173077),(284,8892402627796626940069),(292,8744747577974843482260),(297,391858250309730311),(302,30239925592079),(304,17114734656),(324,247615211898120191017216417799),(338,72845455265533976401526924),(360,9335097462319832473764),(379,14905261980171605827628),(390,855785096552431766),(394,9076653869361651949718),(403,2576098779594782961546606078746642),(407,76473302878739515617616004),(413,1130533811484336284),(414,1108009767241474203),(417,106115557081245),(418,139101174472878),(421,139100905914525),(432,9298023808193998979227),(453,140200686117036),(456,69825297276990),(462,37480869804611960045961244),(490,7969916788280344584325),(500,574473094970082794893887996036),(553,508966136890007593),(555,224306412503116),(568,360328106927628293),(573,972894631594926228),(577,138554573168781),(586,418870503634346005),(588,38387453479846891496267846),(589,572019280922140745),(622,123709689569481),(632,1071984270166769830),(633,55617339886213690410459230),(668,391858252256043027),(680,999917878962077846),(683,1013428127551529110),(699,235235811505279897966051762182),(765,68726255394893),(767,68725181653069),(789,53332153114665),(794,37782953708079925550268453),(795,72846304040972138493558980),(811,4095641109555126394930),(824,9076770979995400183955),(826,454893802491289620),(855,1148550411634647206),(897,391853304319385607),(900,345768427548039943633430438956105049284693),(901,74357498236005667501957255),(948,106115288703030),(981,213856219611140),(982,1148550411634647238),(983,216055242866692),(984,218254266122244),(985,414377898519330836),(986,213858904293420),(987,222652312633348),(988,224851335888900),(989,7748447747163028619411),(993,3350793),(998,3252501),(1000,3350805),(1001,16175079550),(1002,906210194089666827543739220009),(1006,3252517),(1009,3350821),(1012,3252519),(1014,3350823),(1015,213861052039244),(1016,216060075294796),(1017,217707194990636),(1018,222105241501740),(1019,224854020571180),(1024,563003834994483255),(1026,8523251547150365327510),(1028,3252549),(1029,3318085),(1031,3187015),(1033,3252551),(1034,3318087),(1036,222657145061452),(1037,218259904036963),(1038,217709342736460),(1039,224307217989731),(1040,222108194734179),(1044,3318097),(1046,1139516818529370164),(1047,75866884406893704238850142),(1049,17114603644),(1051,4422080338314117699579800034803847),(1052,15053110685878018850874),(1053,486444288650321940),(1054,47833118335029),(1055,486444289657053225),(1060,55529901039657),(1063,140202833862860),(1064,959377234770149510),(1065,9335065928324669931654),(1066,1955562061586669551620),(1067,1955562061588078952454),(1068,8892362091552025682056),(1070,85771571437601),(1073,1080943079768596521),(1092,1035913683047817271),(1097,8523260544995784310824),(1135,139652338819167),(1151,4362526752),(1152,4362526749),(1153,463922444504809545),(1154,463924093772251215),(1155,6936804533563372576901),(1156,69827377741886),(1157,69827377741879),(1158,51682885672982),(1159,6383316631413488566420),(1160,563009333223923780),(1161,9408812373322977894598),(1162,463909248217432086),(1163,463922444504735766),(1164,69827377766455),(1165,1071984270166614182),(1166,572024230469492798),(1167,594282855571058041966338416809),(1169,102265387180181),(1170,66498963579883003948712076),(1171,67624126308374),(1172,69825297047574),(1173,51682885394454),(1174,34088551882774),(1175,47832917008437),(1176,50583374045204),(1177,8523849820),(1178,7969952822025367224453),(1179,7969952822025367494789),(1180,60480052568134),(1181,201766424133708),(1182,16980123774),(1183,12953043068),(1184,8456732736),(1185,128106594902116),(1186,101709120978984),(1187,8338387735762541396008),(1188,74357498236005668642955430),(1189,8523368657784919367830),(1190,69827377872990),(1191,30240126828564),(1192,572017632124526614),(1193,968384434159108228),(1194,101716972797992),(1195,8302007727800893153481),(1196,69827377872958),(1197,572024229194113079),(1198,9334908288592877338778),(1199,1112492474403037332),(1200,8117540287063462060180),(1201,626473224678613065226743316512),(1202,137997232881726),(1203,3320765255823988736044),(1204,7932928714643804070023),(1205,846777897163399315),(1206,959370087072440467),(1207,6936804533563641110676),(1208,1013430876867567764),(1209,9408668240540568223894),(1210,47834460618772),(1211,9076653869361651695763),(1212,55529901023268),(1213,9335025395928627650708),(1214,117110136283270),(1215,105015844151461),(1216,7969952819276588228755),(1217,100617327526020),(1218,8781695141206178586793),(1219,9334881264245931221140),(1220,7010591510958125162646),(1221,140200551833772),(1222,125352715100269),(1223,69825297342526),(1224,950360688727212182),(1225,46733808001044),(1226,572019281996005438),(1227,572019281996062790),(1228,572008835561480214),(1229,7932928714643804045462),(1230,72845197092194933510815880),(1231,68727060865116),(1232,9076816019291618558130),(1233,7969952819276588228756),(1234,53198639728292136364343429),(1235,9408947493956988068030),(1236,571992890495352870),(1237,8560320698775009566884),(1238,70126036425347033955901477),(1239,9076816018191838306482),(1240,33854018585810625662386222),(1241,69823350833184),(1242,69825498456112),(1243,109960826789897),(1244,3320765255821304053764),(1245,2089249138005804045390101610545156),(1246,76171182117838041390874820),(1247,139100905971886),(1248,959382182504931349),(1249,563003286044147789),(1250,623994323909329235074650570885),(1251,3691421732),(1252,178676679950412),(1253,67627213692964),(1254,572010484829143110),(1255,9335097462319832735940),(1256,9335097462319832735908),(1257,34088551882790),(1258,59380406575172),(1259,4612194980717128228932),(1260,9224412492627606724791),(1261,9334881264245931221139),(1262,454892702644117542),(1263,77076031591943567811354774),(1264,9334881264245931221125),(1265,69827377856604),(1266,571992890495377446),(1267,9335160511064878760114),(1269,463926291520200745),(1270,8855464076159572877366),(1271,74356059178275094828253334),(1272,140204578291884),(1273,68727664943149),(1274,508960090515308561),(1275,454914145604223049),(1276,201764276387884),(1277,8412616117598292582454),(1278,563017029805252677),(1279,97311141642272),(1280,47833118335026),(1281,846777897297813668),(1282,1040433780048076967),(1283,508960089106333704),(1284,8449437548707872874653),(1285,68725651185684),(1286,508960089106333764),(1287,495452588020785190),(1288,9408965512754617892927),(1289,563009333223923732),(1290,67627213692996),(1291,106115557138606),(1292,103915996954781),(1293,8389361747),(1294,68725651447876),(1295,9408947493954839863391),(1296,1130506872711053460),(1297,900812295524917382),(1298,828761849185280148),(1299,108307600261140),(1300,69825297104947),(1301,609126650398519927660924878935),(1302,9224227824150620070042),(1303,47833118335014),(1304,314473646348514927369418973228),(1305,30240126844950),(1306,972894631594008597),(1307,8560320698775009263749),(1308,47833453846550),(1309,1148524020133961878),(1310,563017031214735452),(1311,62870636653085369849487502),(1312,8389361715),(1313,8449599696438547423365),(1314,8117526774614707314738),(1315,9224480046622218576019),(1316,4868332964281059952614886513688712),(1317,35737819324454),(1318,85768417296476),(1319,9076811516241478590614),(1320,631423777755100320911433457798),(1321,35736879628305),(1322,990910679572062229),(1323,70125667467947571225600133),(1324,972895731307806868),(1325,69827176357953),(1326,8560329705973257527462),(1327,13825794191),(1328,60480052420678),(1329,495452589698629654),(1330,572024230469492830),(1331,562996688168656916),(1332,14362534021),(1333,77077544414117043620905126),(1334,74357239914028594649227462),(1335,9076811514592278274246),(1336,9334921796642577686697),(1337,972895730301067411),(1338,1062975421308764229),(1339,60480052568102),(1340,68727664713757),(1341,69827377668125),(1342,8412562077158187901096),(1343,9076694401758298259591),(1344,1144046262788087982),(1345,66497856833789775383339156),(1346,38387490413869084560539692),(1347,455617246613719975830416310335),(1348,8781695141208258961583),(1349,572019281996062758),(1350,69827377684535),(1351,423386198426673174),(1352,67627347927110),(1353,563017030409355309),(1354,68727664943205),(1355,9076870067985174544455),(1356,9076838540034976899143),(1357,563012082606833700),(1358,8523251547150365376687),(1359,463926292795432998),(1360,131398552535110),(1362,131400163344478),(1363,69827377684542),(1364,9408708773487305965734),(1365,846777897163235461),(1366,9076843046387409870919),(1367,463922444504735782),(1369,105014636109975),(1370,463918595878494230),(1371,9076843046387410083975),(1372,572025879736934494),(1373,69824827531286),(1374,1022420481855627428),(1376,1022418282630906004),(1377,8302021240249378193558),(1378,9408852906269715513494),(1379,360328106927792145),(1380,508966136420106257),(1381,8523224525002509566087),(1382,869299744128032949),(1383,628947895979257966596365402260),(1384,8449437547608159715461),(1385,9076874545743393079471),(1386,9076626847213997645974),(1387,8523251547150365401238),(1388,70126220906302428157116551),(1389,22542538678277),(1390,26391030702085),(1391,572019282331623472),(1392,9408965512753543889007),(1393,66497856797758229383905413),(1394,56631627399206),(1395,76472675504764283819761758),(1396,69827377684545),(1397,131951059410985),(1398,68725987065885),(1399,557139516457718221803860828308),(1400,72846304040972138493051015),(1401,6494006103054195196039),(1402,131954818285649),(1403,9335065929974743187604),(1404,8892375604550803497161),(1405,562996688168853533),(1406,9076870068535266418886),(1407,8560320698772593418404),(1408,30226466255621554296102916),(1409,309519165997544756919897989124),(1410,125355601207437),(1411,8560329705973257527465),(1412,69824827285557),(1413,77078282130749907755303060),(1414,3691421716),(1415,8523358240),(1416,72846082639502610793832584),(1417,14647138180724011745284),(1419,508942496181780497),(1420,6789217068525546537093),(1421,63777626210742464689619076),(1422,55528894382121),(1423,544757998046121431976292982854),(1424,563012082606710825),(1425,846777897163571333),(1426,14315051745353585434628),(1427,4624934141285242556498746354671764),(1428,4624934140076169162931527503552660),(1430,3136320334185749331972),(1431,508960089106317320),(1432,508960090381459488),(1433,56826302738913760392159300),(1434,1080994217999302821),(1435,46733808017428),(1436,31131979875570177766735876),(1437,131399223705648),(1438,91820294275113),(1439,106115355779217),(1440,572025878662610973),(1441,1010197459030734808591603654679),(1442,69825498669118),(1443,1837530776884428881),(1444,99516339626118),(1445,508967237811044429),(1446,9261373529272213880982),(1447,495452590638030889),(1448,53332421550112),(1449,53332421115933),(1450,62126769381408),(1451,37480722248671019093557292),(1452,50583642480660),(1455,15053052124237375643680),(1456,53332421550148),(1457,572010485097168925),(1458,572010485097603104),(1460,869298094457921700),(1461,45633893752854),(1462,75319768064036),(1463,508960089911697440),(1464,887303695062114436),(1465,35737819283488),(1466,463924642386993193),(1467,69826371133495),(1468,65289669037080275546341511),(1469,9335025395928627847325),(1470,9408812373322977894601),(1471,9335025395928628043977),(1472,15100526704),(1473,62870636594536924620849285),(1474,69822679752751),(1475,247725470047715335),(1476,62871559003799854209179781),(1477,7932969250889076744342),(1478,8523595835),(1479,8523620411),(1480,572019282331623504),(1481,563012082607079492),(1482,69827377897573),(1483,53331683303456),(1484,15053106181727964635217),(1485,4624934147632914851794182187778205),(1486,990910129817329812),(1488,4362461201),(1489,8389361723),(1490,9408965508355497582782),(1491,508963389318750249),(1492,69827176046639),(1493,69825296998447),(1494,7084396500551491420308),(1495,37480832969667857997201452),(1496,167679415926828),(1497,33852284393686771224117264),(1499,33853465129440271045066768),(1500,33853243727977340482420752),(1501,1040453574143418569),(1503,25390246441303524251942918),(1504,869298094457921684),(1505,9076798001594171465878),(1506,4362469393),(1507,118209782145156),(1508,30239858483222),(1509,8456732768),(1510,68726255427661),(1511,1837521980522930254),(1512,56631425687559),(1513,56631627227183),(1514,59380540940324),(1515,463924644064911433),(1516,463924644199129120),(1517,869298644079050780),(1518,1139516820879220884),(1519,11953868506667541897220),(1521,59380540940356),(1523,14610258205025279508553),(1524,1139516820879220900),(1525,55531578957860),(1526,200664764760108),(1527,69825297129531),(1528,69277554966592),(1529,454917444139106381),(1530,9076870067985376272585),(1531,56631627014151),(1532,990910129817288852),(1534,572024229395554336),(1535,68727664844845),(1536,69823350923296),(1537,68726725320772),(1538,436892599463755784),(1539,108312969494662),(1540,4362559520),(1542,68726255132717),(1544,68725651152941),(1545,631425591586592153365460287678),(1546,1040449725718405270),(1547,69827377766462),(1548,69824827367479),(1549,8117535783463230546077),(1550,105011884277854),(1551,972895727079120967),(1552,436899745617936407),(1553,594282856124500891624589729940),(1554,972895723387936791),(1555,69826370846779),(1556,623989487689483388551901184148),(1558,33853944789827131569438764),(1559,15053047628335000698926),(1560,179776191578188),(1561,5172633490890096238072543470485671),(1562,563003286044188704),(1563,8389361755),(1564,1819489987478298665),(1565,74357830281905344559374511),(1566,9408947493957323702462),(1567,7969961829224622252167),(1568,314465183056012789434441646124),(1569,9335115471767049961629),(1570,72846340893919642727358599),(1571,959372835784401053),(1572,14905473675745324285998),(1573,70126220906306276918108296),(1574,33854018531762482197364752),(1575,609133602681357536392912232594),(1576,65289853518002666210902024),(1577,563003286043754525),(1578,1824027674583752780),(1579,563012082606932016),(1580,121502545199136),(1581,77078245480477032680317118),(1582,436900845800652817),(1583,9076798001593969721415),(1584,9076798001593969074199),(1585,9297978721614351212598),(1586,981902929958609095),(1587,4624854909797813294788254985568404),(1588,486444291670548557),(1589,959366236432547972),(1590,968391031363379333),(1591,68726725247067),(1592,8560262142083443769477),(1593,7969952822025031950483),(1594,65289669010057028514799751),(1595,67103352950434537419497510),(1596,8191327264457543311495),(1597,66498484090639526938181777),(1598,7859141737249454276765),(1599,68916557090809215412502669),(1600,1144046262788169902),(1601,436892599463739424),(1602,3800484178484821090336),(1603,563005485335814217),(1604,463926293332353097),(1605,53331616145440),(1606,12027664488512367419431),(1607,277331515718200808123054522372),(1608,463906499438460975),(1609,463901001544548359),(1610,56631426162767),(1611,14462814868921438027822),(1612,463926291318824992),(1613,77077913394053208803508400),(1614,74355948497810652570968233),(1615,1148538315999994054),(1616,631423777164660361275428798502),(1617,1013431426489106636),(1618,123709890928846),(1619,8302007727800893161668),(1620,122608969900183),(1621,119859250946199),(1622,138555311210687),(1623,4685909891720541642781),(1624,553999385324347465),(1625,69823350890528),(1626,828762947890700311),(1627,122607224676495),(1628,1035950524204638342),(1629,122601385640006),(1630,9335065929974743072916),(1631,563005484933226569),(1632,68727060865092),(1633,563012082606973001),(1634,454910296508121096),(1635,130298906689604),(1636,69827377766429),(1637,508960090515644448),(1638,4990042280206309504225034221305990),(1639,508963389319012425),(1640,51682885673015),(1641,463918595744276548),(1642,30225949719762040749342724),(1643,497705094912066503611370709025),(1644,53332622934033),(1645,69825498578973),(1646,58337681405931763935740049),(1647,572019281593180192),(1648,572019281593180189),(1649,58337681387912967379746973),(1650,8892375604550803300525),(1651,69827377766485),(1652,508960090515800137),(1653,53332153073696),(1654,53332153073729),(1655,1062977070912282788),(1656,9076770979996407218326),(1657,609136019573626447386241253544),(1658,572019281391935567),(1659,1031445275377049801),(1660,8449622216635707965641),(1661,58337718299419912026103985),(1662,1035925232349929606),(1663,8449437547608159789189),(1664,7969961830873688367239),(1665,563003285842878496),(1666,563000535318634528),(1667,9224480049372071608498),(1668,990910679573217413),(1669,544758000333941088814342766726),(1670,549493036112338997),(1671,62128917299217),(1672,100065961238662),(1673,8117540287063193264261),(1674,35737819324438),(1675,74357719601440902302261449),(1676,9408884439714182586569),(1677,8302025743298712903840),(1678,8781695141208057897161),(1679,69823350833169),(1680,46732801359901),(1681,46732935602205),(1682,8523368657784919343254),(1683,70126147096801536703266948),(1684,8449581680390569533588),(1685,9335178530960543547549),(1686,8707908163812835532964),(1687,9076770979996205965462),(1688,53332622934081),(1689,292768063391268881),(1690,572025878461554743),(1691,9076798002144061571207),(1692,1080994217999245484),(1693,53330676531248),(1694,53330676473904),(1695,9335137996365948010660),(1696,4686035998007800373303),(1697,1139528917520589001),(1698,72846340893922941463986312),(1699,15101075580),(1700,77077581330140232613699719),(1701,62126769496081),(1702,68010268698602297154412704),(1703,572025879736934462),(1704,572025879736934455),(1705,990910679572709523),(1706,35737349365777),(1707,8301958157414907936913),(1708,8449581680389965119635),(1709,1044962122512498852),(1710,69823350890544),(1711,9408852908469007302810),(1712,74357129233564152391417988),(1713,8781695141207319584934),(1714,571992890495352854),(1715,571992890495377430),(1716,508967235931873297),(1717,1135039063399170237),(1718,9076798003793396162695),(1719,508967236401635369),(1720,8892362086054467592393),(1721,1062977070777794597),(1722,53330676531229),(1723,67405584369311056089612424),(1724,4990042282019735149658621567631494),(1725,70126220762165797121491079),(1726,6510092350),(1727,9076622340864584368191),(1728,9076798003793396162710),(1729,1062977070777917636),(1730,72846340934460285912645768),(1731,53332153090118),(1732,4362469405),(1733,62126769381405),(1734,7932955736241568268438),(1735,1139534415213011140),(1736,8523224525002509721750),(1737,1144037465621381325),(1738,8523358237),(1739,828762948898160788),(1740,30829748465705265861550086),(1742,846777347407683732),(1743,1031424932129874068),(1744,65289853509024612403519621),(1745,423386197419933718),(1747,1144046262788145329),(1748,8449455565305607004329),(1749,8523251547150365376678),(1751,9408911461862038323398),(1752,1837528577726980174),(1753,9408924972660920205478),(1754,38386715538020300621275180),(1755,71335183677961894102401192),(1756,88859848212345678522023942),(1757,1040457421293019305),(1758,1842018980395655174),(1759,68725986992196),(1760,959366236768223379),(1761,423386197889835030),(1762,309521885564075998830773026822),(1763,53332622778385),(1764,8449626711987856973988),(1765,16617114660564635238629881849370001412),(1766,563000534513369133),(1767,131957436235919),(1768,391858251249369095),(1769,12027736547755672788998),(1770,69824827367446),(1771,7859137233649826865285),(1772,4362584093),(1773,563003286044024861),(1774,70124486754712069675851909),(1775,53332622876701),(1776,69825498619933),(1777,47832447229990),(1778,9335097462319832539309),(1779,1031442526463664276),(1780,62128917061649),(1781,490936345016475718),(1782,1067469673342738564),(1783,631423777755100336306609701014),(1784,572025879535558743),(1787,131399223705680),(1788,8449599694789079015572),(1789,8560320698774741164228),(1790,454892702778163205),(1791,21103259213192929372145870189560504326),(1792,307037240588872628475169177628),(1793,4685909891720273322016),(1794,571985728915503451014106456151),(1795,1139534415213011092),(1796,972894631594336349),(1797,81917307691044),(1798,463901001544704022),(1799,463901001477644326),(1800,576945348160505239364827390100),(1801,495452590436966473),(1802,495452590638293065),(1803,9408965501757622247602),(1804,9408979012556504359090),(1805,508962288800735305),(1806,66498779337646440900501652),(1807,66498779337646440900370566),(1808,9408839397120100843670),(1810,20771215885574268217015515326938398724),(1811,47832447107091),(1812,563017029335531597),(1814,1918587496001439842308),(1817,563003284634443793),(1818,508960090045882400),(1819,3984951635166512840726),(1820,9408884439712303276198),(1821,563012082741321764),(1822,8523538487),(1823,563012083076866084),(1824,4686036006804967432272),(1825,572019281996005431),(1826,563003286044188752),(1828,9408852905719624155286),(1829,62127776063527),(1830,307043285955912527111399260236),(1831,999917878961823879),(1832,999917878961578119),(1833,279804977871408416812245041188),(1834,8523409192380991725769),(1835,69826371084375),(1836,572017629976780822),(1837,30830486416546749686530052),(1838,38386900045993434027507756),(1839,1013429776953213073),(1840,123709689569425),(1841,1022438075987951764),(1842,53332622811168),(1843,240187571441019956135555612716),(1844,30829305680793252013326340),(1845,191870819483724),(1846,8523620417),(1847,463924642588180487),(1848,18611017558423014092934938014148599854),(1850,1071983720276615337),(1851,27203967239144242988359686),(1852,42041622560114869863118230785761714326),(1853,2656412220204165152772),(1854,30225101070441715888963590),(1855,9408924972109151125670),(1856,508967237542551600),(1858,6936804533563036868742),(1859,495452587550908438),(1860,1148524020670062645),(1861,999917878961954963),(1863,66801121450496542247518344),(1864,65289853518034010883276933),(1865,29017651170518961356374044),(1866,572024230469533775),(1867,572004986935435337),(1869,55528894382125),(1870,846777347407683748),(1871,74357498236005668642668679),(1872,8560329705974398263431),(1873,1918587497101152796676),(1874,1783478785128718412),(1875,13503521126143398363185),(1876,68725181423645),(1877,77078245480485829779841196),(1878,222854899623056136557652131844),(1879,563003286044188737),(1880,65289669010057028514783365),(1881,66498890031625530464845957),(1882,9076870067985173766183),(1883,9076870068535266394151),(1884,563003285440184340),(1885,963883583378350217),(1887,30830929165428868883472390),(1888,463904850171043881),(1889,463901001410486280),(1890,53332488618001),(1891,314474553411819013518439956524),(1892,69825498677328),(1893,309519165997544756920166334510),(1894,4827785482278566801817606686490711),(1895,549493036447842323),(1896,122604070346807),(1897,423386199232012307),(1898,69823350833181),(1899,8523358256),(1900,108312298430598),(1901,572008833883758630),(1902,427876053151957025),(1903,9335065929974877429893),(1904,508960090515644481),(1905,12953026656),(1906,9076653869361651949734),(1907,33551012259561783922475052),(1908,31131795439656287464644612),(1909,3800484189480675614761),(1911,161082346160172),(1912,68726725238869),(1913,1112492474403037348),(1914,1035941177416278183),(1915,279808000370424894123485380652),(1916,4612194981816908029993),(1917,8523849836),(1918,162179173105668),(1919,2576175538225075449395465706487852),(1920,572010485164728400),(1921,4685981954812607651913),(1922,34156176249234388490338350),(1923,1035941177416278159),(1924,8302034750498370273430),(1925,810742502202318997),(1926,563005485268770889),(1927,3959857188),(1928,572024229798355023),(1930,1819489987478233120),(1931,454899299512557576),(1932,37936372719621),(1933,454917444138770437),(1934,463926292795170823),(1935,3726683708984293662752),(1936,69826370871355),(1937,16980123744),(1938,549493036112338963),(1939,68010268698602296885641361),(1940,14646962515047495122948),(1941,143617668984422448746939432964),(1942,62126769553449),(1943,3800452665381587591190),(1944,68726725271643),(1945,8389492795),(1946,490947889351532594),(1947,14610393325660497461292),(1948,9076653868811761819798),(1949,4612194981816908292169),(1950,62126769553453),(1951,62129789599789),(1952,549473243359518746),(1953,436895898468458528),(1954,30829748429675369062522886),(1956,563017031214809165),(1957,52232104517700),(1958,1819524072808636460),(1959,572019281995808830),(1960,563017029469773901),(1962,29140078370836),(1963,6375874583),(1964,4362584081),(1966,67627347927078),(1967,572019281996005414),(1969,309514329703916443748513726508),(1971,53332152950839),(1972,14647106637931078631428),(1973,51682885427238),(1974,56630687752199),(1975,56631426015279),(1977,292768064330965033),(1978,240187571441019951737509085201),(1979,55529028624425),(1980,436884902143926289),(1981,53332018634781),(1982,14647097629632178044934),(1984,98531217785703672605704233),(1989,454889953395015685),(1993,572025878461669447),(1994,572025877991931983),(1995,549493036112371731),(1996,37480242601799905253621788),(1998,8389353557),(1999,14610258207224705490976),(2000,88859811120683203371794438),(2005,76473265944723366846775390),(2007,2535578529251835695787277539459116),(2009,62129655373895),(2014,88255274414892394825711620),(2016,508966136890007569),(2018,55528894308372),(2019,9335137994714801275044),(2020,1751948085346484228),(2021,17531416866987303042596868),(2023,55528894341140),(2024,17114603632),(2025,16980385904),(2026,436896997912928321),(2027,15053115172981817532478),(2028,3763586205431351590988),(2030,490917101146767368),(2031,2576173057811192995662985037332508),(2032,572019281391763503),(2035,3556933651),(2038,9408695262138332397718),(2039,1783487578738401321),(2040,13429788191944442880044),(2041,1783494178157273166),(2043,423364206113587226),(2045,9408699766837807055016),(2049,217707664891948),(2050,1148524020133707828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c31c85a50ed5 0x27dc53380e701da 0xf42d284f70a32 0x21fa001c0030032) (w 0xc5e540198f22 0x1b1c6b740038c56 0x1c2f48002807b 0x1e433800383f2)) (q (w 0x21d2051c75708bd 0x36ca053c86d0f32 0x175c05340ab8d02 0x3742063c87f015f) (w 0x5d66de812f8572 0x1a1c0da86b70c95 0x6d435b865082ef 0x14cc46f41cd8d0e))) (q (q (w 0x9fe01b843084b3 0x36e20bac4f702e9 0x18e40d6429d97a2 0xb163b588b08587) (w 0x1a195c71505ad 0x1d9c43e432d8636 0x49c48080f2870f 0x115c3e8886b06de)) (q (w 0xb4c28c801d0bce 0x178449884f7018e 0x3d4438a8a00884f 0x14640a2842688db) (w 0x19f46ad442789ee 0x109e213887c8997 0x194432e867d1159 0x8dc4558491092e)))) (q (q (q (w 0x1c4416b819d0c72 0x1a5c3b38f9d0e2a 0xc448889d058a 0x109c28c83b70a36) (w 0x18e473e457389ee 0xae43b58dcd05ae 0x146428d80e9025e 0xc2b9886909ee)) (q (w 0x11b41624573884e 0x31c28c857308d6 0x8c41cf42c589ee 0x772236c2d71cfa) (w 0x20f445045738cb2 0x31c21382c51162 0x21dc4cf8fd0818f 0x1c6cf887510fe))) (q (q (w 0x31c49880e30bae 0x1c5479a876a818f 0x1464162c38710d2 0x21e2213c4f7018e) (w 0x67432e86510cfa 0x1a5c16b8491092e 0x1c54388876b046e 0x24c41c3886910ee)) (q (w 0x31c27b8519076e 0x14640a28427000e 0x1d9a063c5e109ee 0x31c43e42378656) (w 0x109e3c88874818f 0x21a22bac3f50a7d 0x1b022c8c86501de 0x5743b98083010a))))) (q (q (q (q (w 0x15d608d85748b47 0x16ae30884c910b5 0x21fc06385d7084d 0x3c0f3830e818f) (w 0x278474e81b11316 0x1ce4163835d13b6 0x182e3cc886c884f 0xafc4b38bc9073d)) (q (w 0x182c1b78a011e7a 0x21ac08c88751702 0x31c2b685a10bce 0x175c5e5462b90fa) (w 0x18ae2eb862b0ebe 0x21d2319c1b90995 0x262c64e46418bae 0x36741ac8a190d57))) (q (q (w 0x21b23a6c739058e 0x84a0cbc641032e 0xd944c581b113fe 0x48c0f38047061e) (w 0xc4c3a7c2c70e72 0x3f40cb800f03ce 0x1ce4003874d01ee 0x14cc31582c7065a)) (q (w 0x28644b7419782f6 0x5623a6c3951316 0x7840918a1901b2 0x1d3479c830f03ce) (w 0x216a3b0c2c70e72 0xaa43a787c18306 0x11c4c581b10426 0x3c0f38313061e)))) (q (q (q (w 0x2bc3b080f701fa 0xb1c2998865032e 0x16940038739065a 0x2f2c06385870c56) (w 0x2c32057c8690bae 0x1ec207bc45702ea 0x65e28e83c91fce 0x6b2315cbd312cd)) (q (w 0x36ec43c474f8fb6 0x21dc29f83eb07fe 0x145c2bb8cc1022e 0x21ac003856d09ee) (w 0xa243d845778b42 0x1c5415e801f152a 0x15dc28e82d905ba 0x13dc2d08ff31702))) (q (q (w 0x19042f380c70ada 0xa263208833015e 0x21f42bbc79310d9 0x1f166af845e8ec3) (w 0x16842b685e701ed 0x3de0578289018e 0x20e43f385730e39 0x3c407481750f5e)) (q (w 0xdfc1bc84690a3a 0x24bc7cc82ff0a7e 0xc07b85e70232 0x190430080c70ada) (w 0xa2415c84f7025e 0xa2415c8d21015e 0x6e474e40af815e 0x2be057887e818f)))))) (q (q (q (q (q (w 0x3de196831f1145 0x25040bac1790291 0xc7444f41799a62 0x219207bc0f7113a) (w 0x21f4196886b084e 0x1664003886910d6 0x5e605781790b2e 0xe3c4ef82a719c5)) (q (w 0x21ac0bd810d128a 0x52461a890d0b22 0xa2616980070006 0xa24213c79310f9) (w 0xa26057817910da 0x21bc22281971285 0x36f44ba83b7084a 0x3e7c2598489179e))) (q (q (w 0x144429985630c1e 0x13dc29d83eb0c02 0x1040038d31030e 0xa2448684f70a76) (w 0x2bc66880af02f2 0x65e4c589de82f3 0x21b2144c18f13e9 0x21ac434810d1476)) (q (w 0x2bc66880af121a 0x5c60b889308ae7 0x21dc43c817f1909 0x8bc0b883650fe6) (w 0x65c6cf83151b22 0x2e8c4358739058e 0x1ec407180070ae6 0x74061853b0082)))) (q (q (q (w 0x43449884f70a32 0x21d441980af121a 0x2d24432417182f2 0x79c432874d032f) (w 0x1ce416383150626 0x43400385a510d6 0x5c443a8833121a 0x5c64348179015e)) (q (w 0x21aa2b9c7450af1 0x33440b88869065a 0x5e443a4171815e 0x1d9431c80b08c83) (w 0x1c5415e801f0152 0x13dc16c82dd0a3a 0x5e405340b19f3a 0xe1c38a8e7c814f))) (q (q (w 0x1d7c1698519058a 0x21bc0398cd6870f 0x216c1c38ff307da 0xe841cf818304f6) (w 0x1c001822f2006 0x1ec427b8afb10ca 0xf321c3c0b101e2 0xb143b580a908d6)) (q (w 0x1d7c16984f70a32 0x1cbc7f642c59f3a 0x21e40f48683160e 0x3fcc1f683f910de) (w 0x20341c3898b058a 0x30c0788dbd0f62 0x43400380b110d6 0x1902058c04107d6))))) (q (q (q (q (w 0x13dc29d80b11066 0x5c405380af121a 0x29e0578cd102f2 0xe9c1d0828d2005) (w 0x29c43f40af8306 0x2c63658704814f 0xe920b8c2c71b21 0xa361b68179850a)) (q (w 0x5d62ea859702e9 0x21f2162c5e9014d 0x5d41c3c86d105a 0x29c2ea80e319a2) (w 0x67434b863c82eb 0x2fa45388e790c52 0x21f4432887910ee 0x21ac5ed80c702e2))) (q (q (w 0x1754436890d021a 0x146c2cc85870292 0x3dc05384f702ea 0x17546688869000e) (w 0x1cbc18740f7814e 0x78450b895e8293 0xc7c435830d1e72 0x434484836501c6)) (q (w 0x5d666880a7121a 0x2aea1e6c0e3070d 0x29c0ba83cd0232 0x3afa0bac007058a) (w 0x2a6054871d0caa 0x124c0208111064e 0xf3627b853b0ef2 0xf3408982f50151)))) (q (q (q (w 0x14ec3bc80410926 0x24342d0858f0a3a 0x13dc3a189091262 0x3dc77140a9814e) (w 0x21b416281750152 0x26fc50140a990d2 0x5d61e08eac81ef 0x1b5428e84bf08e1)) (q (w 0x205442683c70806 0x1fac3f687f10f5e 0x196c12d81dd0fce 0x1dfc76d87490926) (w 0xc1b8895b0226 0x243427b853b0082 0x8c41d341dd814e 0x21ec5c8887885eb))) (q (q (w 0x1a243268fc70c5a 0x118c23588770372 0x1ee44378457078a 0xf1e1db801d02ea) (w 0xf3643c8dbb10ed 0x10ba238c6cf0ef5 0x19061fa853f006e 0x5c23e3cae9014d)) (q (w 0x1f264358879065a 0x14ec486810d07e6 0x1f3e162800709ee 0x3f7c3ebc62917e5) (w 0xddc0a0887910ee 0x21ac1968d9f02e2 0x14ec020810d000e 0x147406180e30a32))))))) (q (q (q (q (q (q (w 0x1f1c053890d09ee 0x261a0a0c0a9058a 0x21ac432887d065a 0x38c3e38141195e) (w 0x29c05484f70a3a 0x1f1e28b87668283 0x195438e80cd064d 0x1f1c498858f1d7e)) (q (w 0x1d0c4a68f510926 0x243427b853b0082 0xfe41e34327814e 0x296c43e87c90e92) (w 0x43400380c3014e 0x243427b853b0082 0x1f3c0a083270152 0x26547e943c7858a))) (q (q (w 0xddc43a887d0f92 0xc9c486810d000e 0x29c05482c50f9e 0xcb441743278282) (w 0x21ac43782c70e12 0x243408683990eea 0x158c27b853b07d6 0xc9c28885330c02)) (q (w 0x5041db83c71262 0x29c05482c50f9e 0x21a405482c503ba 0x50611a82d68153) (w 0x7763bd8ea7073d 0xb0a193cba9073d 0x1d9416e8235003e 0xcb636787008587)))) (q (q (q (w 0x3a407887b11fe5 0x21ea1e3c51d0a32 0x1f7416145638f42 0xf1c3a185171fe6) (w 0x14ec020894d0926 0xc486893309ee 0xb0e16280a9014e 0xf1e45e879f11e9)) (q (w 0x1c447eb8bf308d9 0x21b452d83770e2a 0x10443e87b90f3e 0x147429d80e901e2) (w 0x29c00184f7121a 0x195616182c50152 0x21f4384c79f10d9 0x1043dc8b428f8f))) (q (q (w 0x147429d80e901e2 0x2a405384f7121a 0x195443a47c9858a 0xddc7ef46558f92) (w 0x29c30084691b2a 0x1f1c16284f70a76 0x21e23e4c6550586 0x1f3e0e481e914ee)) (q (w 0xfe42348e6d1f31 0xfac1f983cc8fb3 0xf361df84f70a76 0x16243ec8fd51d7d) (w 0x1042348d9510ea 0x1f6648684f70a76 0x21f43edc79d10f5 0xf3416187d910da))))) (q (q (q (q (w 0xb1432a87c9014e 0xed41a287a28fbf 0x5ec1b2827b1312 0x124c307877f0e0a) (w 0xc742798ebf0912 0x16243ef86f510da 0xb0c3ba87d910ea 0x14ec020810d08d2)) (q (w 0x1f241e6890d09ee 0x21ac05382c50caa 0x1c540b78578879b 0x3a5c6ff81751fae) (w 0x36f407485190772 0x13dc28d853b0082 0x21dc34484488cab 0x216c1e284e700e6))) (q (q (w 0x1f1c1bb80af1fae 0x133a057c3eb076e 0x12242318dd309e6 0x18343048945030a) (w 0x21bc05788751a62 0x1ec440b882b0caa 0x146429d80411b7a 0x24c408680e901e2)) (q (w 0xb140538003121a 0x13dc05483cd0586 0x10b2001c00710d6 0x2c24053400788ca) (w 0x19ba001c0030152 0x120c01940a79502 0x11a47cc40338ca2 0x2be2e58ae08153)))) (q (q (q (w 0x19ba161c1b505a1 0x175c69842c58dbe 0xa840f1821a879b 0x13de233842c88cb) (w 0x8b232ac6c71521 0xb4411646df8d7a 0x1f263418d7a85a3 0x26fc6d48abd05a1)) (q (w 0xb4610c821d04ca 0x28f23ecc1930769 0x6e416847df942a 0x1f865d4832c85a3) (w 0x37b23f2c2310e01 0x1ffe326864b005e 0x8b23e4c06b0f91 0x6c41164803849a))) (q (q (w 0x205617482ef0592 0x208e36581d70cbd 0x117a412c69f1d95 0x394a415c5b10b7e) (w 0x1b1472648318e22 0x22467258e689073 0x2276383848d0e01 0xcb2193c375064d)) (q (w 0xfec29d432d850a 0xcb442a8e5d12ce 0x19ba1fdc2d90576 0x1b14278489f9676) (w 0x22fe372841a9143 0x23a60da8aff042d 0x1932486c01f166d 0x63c26749218e42)))))) (q (q (q (q (q (w 0x250e53f800e9263 0x25be21780390cc1 0x25d6259827b0e09 0x276e2d0858f12cd) (w 0x1ab24efcb470c11 0x129c75d49e197da 0x27d62d2886493d3 0x26e24fbc1a912cd)) (q (w 0x22821ffc3ff07f2 0x132438248a187d6 0x28563448d4893ff 0x6b2551c4bf08ad) (w 0x2a428d4ab19dde 0xd9c17b40a98a3a 0x2aee1bb899485ef 0x193255fc6e51ce9))) (q (q (w 0x4342794ae1833a 0x1c6432e4afb8a7a 0x273472b83fe95ff 0x8243f48fee87ff) (w 0x1b742784b159f42 0x1b3c36688309657 0x20c65c6877f0efa 0xcbe324832f0c99)) (q (w 0x2cee1ed81c10c99 0x21a25a1c6e70cdd 0x1b145bb4b5b86a2 0x19ca5b3c4f116bb) (w 0x4ac6d540a7814e 0xc7c16381e914e2 0x29c6538812a973f 0x2d0a595c4091655)))) (q (q (q (w 0x2d0e39a822d140a 0x345a4e7c3d3139d 0x16dc3b94bb58dba 0x72445045b78ea6) (w 0x1de41b58a849143 0x1d4c22f4bbd8efa 0x2f6e33c8cee9793 0x2fc05b82690569)) (q (w 0x2f8677e81de84d3 0x2f25f2c2bb12cd 0x8fc3274bed832a 0x302e02e8a0697f7) (w 0x3bda607c6e71511 0x67c16b4c2b8d92 0x37c2c0850e986b 0x160616689d9067e))) (q (q (w 0x2dc2642c05d040d 0x9941064b718056 0x32762af8e54841b 0x375a657c5f71c41) (w 0x1cec5fa4cd1858e 0x335e2ad8ede97eb 0x2caa0b8c31b02e1 0x1cf461d4b2b8cfe)) (q (w 0x2ed633f8bb49877 0x3aaa1d4c3a919f5 0x17746874ce38e72 0x1d3618d874c99df) (w 0x20ba67dc1d71c1d 0x2cb4712482f8e56 0x345e1ae896a9a1f 0x110421f84650d81))))) (q (q (q (q (w 0x8b4295847d07ce 0x2412181c50592 0x1cc429786471a16 0x171c174872b0ee6) (w 0x7161ae810105de 0x14721d4c3190751 0x17c4dc4465877e 0x17a455d4647897e)) (q (w 0x342e39387729373 0x191e2168647085d 0x1dfa36cc9f90db1 0x3c1431d49f9955a) (w 0xa3c14287f6955b 0x20564df88149a43 0xf92698cbb508bd 0x1dfa21ac43508e6))) (q (q (w 0x1cbc1884d4986ee 0x27e429d4d5b8e42 0x3a4fcc3770bd2 0xd943bf4d7b8822) (w 0x13c439786c5062e 0x14f41f5810d0ce6 0x36462ea873d139a 0x366e4328197130d)) (q (w 0x359a6c3c3eb1b0d 0x6ac42a4d67821a 0x77a6d2cfcf05ba 0x170c22f4da98072) (w 0x141c4bd4dad8b66 0x175449e4dd181f2 0xcbc0168ae29ba7 0x171c33d83d71356)))) (q (q (q (w 0xb42984ae38c5a 0x20ba6ebc3e3146e 0x1ee45a3482f8baa 0x12e472d89cd09fa) (w 0xc5a6f6c5d50c1e 0x69443b4df3856e 0x8fc16e8bdb1beb 0x310235cc6b90ee6)) (q (w 0x2d143bf827d091a 0x1ae44028365074a 0x183c73285870f4e 0x21fc2ea882f0c1a) (w 0x1ae64368f550c02 0x1e3c417cb5510f5 0x21b443386b91bff 0x3b9a35cc86d030e))) (q (q (w 0x254427e83910926 0x2fbc732853d0a82 0x37fc43f4e0f8baa 0x4340c388671c1e) (w 0x21b41918f550d72 0x37ca35cc86710d2 0xd1416c812b03de 0x8b21aac73d06aa)) (q (w 0x1bdc7d54df383de 0x94c6f64dff8d2e 0xb6c008871b057a 0xf5c33d89ad065e) (w 0x37fc41d88770c5a 0x1e7443d8ccb10de 0x183c2c3879310fe 0xd546e988710c1a)))))))) (q (q (q (q (q (q (q (w 0xc32988670d72 0x604432432f90d2 0xc43885c71077 0x1dfc54c89cc935b) (w 0x3c0f981670722 0x2b8c2b38a431ba2 0x14cc7e288770c5a 0x21c439e88670c02)) (q (w 0x4341aa8dd30006 0x20ec43f817b10d2 0x4341978793135a 0xb62197c86b0d72) (w 0x374c19783559256 0xcbe434886b0d72 0x57235cc1a31f41 0x26aa4d6c07f01fe))) (q (q (w 0x193a54cc62d0cf6 0xe7a707c6bb07ba 0x21ec14989b302ce 0x219c3c8879b10fe) (w 0x3886436832f10ea 0x388e3c88dd510fd 0xcbc43a886d1c42 0x8b2197c32f1e46)) (q (w 0x12fc37f426784ce 0x2c1c6848d7a9c43 0x35ee3978731059e 0x85a712c28f1e99) (w 0x28da715c243047a 0x28aa717c62d0376 0xd9436284f11236 0x364438983910ef2)))) (q (q (q (w 0xe9a515c73d0baa 0x38826c8c3a11c4a 0x388672b84570d36 0x6ac6fe83c312f1) (w 0x21543678e2092f3 0xb7415e81a90f72 0x5c31f4e2185b2 0x38c60bf88649c4b)) (q (w 0xfea711ce2310d9 0x14ec1dd86390bbe 0x388438d80410c82 0x25e424d82d905ba) (w 0x28a416c43fb9f9e 0x21da320c16702d2 0x1dfc4bc86c51cea 0x4441bb85e90f6e))) (q (q (w 0x190443d8d91022e 0xd941d0497990d6 0x1a0c2b08d7b062e 0x1cf4320897910de) (w 0x21a4197886b03d2 0x43400188710b76 0xb3418b46418f36 0x626bdc98b12f3)) (q (w 0x19064368e230c82 0x33b2710c2bb05b1 0x3a711c8750986 0x18b47178a15148e) (w 0xd5250ac6830e7a 0x21da1aac8750bae 0x19f443d886f07f6 0x7a451586810d06))))) (q (q (q (q (w 0x1e3c711887a87f7 0xdcc0bc4e2390fe 0x285443b81171b4a 0x21ec711886f030e) (w 0xfec43f87510f1e 0x21b4320887506aa 0xc438886b065e 0x1cbc6d5417990d2)) (q (w 0xfac36283650cee 0x14f42a089510722 0xfee2f483558e7a 0x1e4c43f831d03d2) (w 0x1b1454b853a8c83 0x1cbc2f4877f0722 0x434186831306ca 0xc743c9887f0c82))) (q (q (w 0x21ac0f4873d02f2 0x139c2274179865e 0x19064508950865f 0xb72450c0f9001d) (w 0x20f443642f585ea 0x21a26d2c86902f2 0x5e43c9887f1612 0x10c2a041799b4a)) (q (w 0x3b326d2c11b05fe 0x1c9c3958741154a 0xd52552c741183a 0xf7422f4355821a) (w 0x388e0f48a2a983b 0xedc7314e478d02 0x39561b28fd69ca7 0x388a72dc807079d)))) (q (q (q (w 0x7bc5524e238d06 0x20c61185a31886 0x168e0c9815d15c6 0xae40d2819f1b95) (w 0x2b8e099845e954b 0x3072621c1c91b55 0x38ac3604e738dca 0xf4471c834b1a56)) (q (w 0x14bc4bd8df9086e 0x110434185c70ea2 0x10de2e3852f12f6 0x10443c28123062d) (w 0x1cb42838b070cde 0x7a434184370e62 0x9405b44378e6a 0x13f429e4b078056))) (q (q (w 0x1eac3e580f49c57 0x3a0e6dd88669cf3 0x4c4188b1510ee 0x14ec1f58e790036) (w 0x1c4c3a480c3022e 0x296c6ca83771baa 0x21ac2f48b8d0ca6 0x3cda58ac8691612)) (q (w 0x12fc38387050d46 0x2c4a351c81d1fde 0x1c22746c7b1022e 0x21ec0018179162a) (w 0x39e400d82d69d2f 0x21d43cd8e969d33 0x4c73c4e9790fe 0xedc29e8b2f0186)))))) (q (q (q (q (q (w 0x14ac29883f509ea 0x3c0c2c38143163e 0x108c2618ccb0ace 0x180443880e30a66) (w 0x37d41024b1f8baa 0x13d4021803b1bf2 0x21da753c53d0a82 0x3aae0ce81a51532)) (q (w 0x168a756c4ff1da5 0x5e407185c706ae 0x3a9a2d1c00310e2 0x18346f68587022e) (w 0x219407580e50302 0x2c5442d886d0b46 0x194c711886719de 0xc438817901c6))) (q (q (w 0x21bc43d85d510d2 0x21fc74b887b163e 0x21aa2d1c00302f2 0x21fc2d18b159612) (w 0x395418b45a390d2 0x3e840e484bd0fda 0x6c0098adb0866 0x14f408680c31cf2)) (q (w 0x13d41db89cd0252 0x171c4bd85310e62 0xc43880e310ca 0x2f9a094c2f10baa) (w 0x3a34732860f16c6 0x4a407580e50302 0x194c29984230ace 0x4a639e85d50c02)))) (q (q (q (w 0x3de43bf8b451899 0x61c1bb8ced1cca 0x219c094879d10da 0x175443481791c8e) (w 0x3a5c2d18b150dea 0x274a094c86910fe 0x4a22d1c3810396 0x33b4436497b8f22)) (q (w 0x25ec43a84c30f26 0x14cc21b4b158252 0x11ac40583ca886f 0xaec31f863d0fea) (w 0x85c0ce82d70e32 0xe8413d8251051e 0x2194075818d074e 0x37a442d8073086e))) (q (q (w 0x1e4c0f4887710da 0x21c40718683142a 0x21bc43d87510006 0x14fc2e9840281d7) (w 0x13fc061880f0a7a 0xe40328e7b0f7a 0xa4c56e82030412 0x3ac4338eab1bd2)) (q (w 0x194c43d8b1510de 0x25ec43a886902f2 0x21c4094879310da 0x3ae094878f0006) (w 0xae43c98a0110d9 0x4a443480eb10d6 0x5e60868dd481d7 0x217a1fdc10d07f5))))) (q (q (q (q (w 0x162201c293052e 0x10de20b8677095e 0x117a407c2931da9 0x2e1a239c4730942) (w 0x295416e485f8236 0x30ba4bdc1a51092 0xa4c76b4a158fee 0x29d634b8a7494ab)) (q (w 0xf5c3428d831a51 0xaf45df4b158d66 0x14142944b1f85ba 0xdfc7a24b878b66) (w 0xae47064bbf9b4a 0x1c8c398830e97cf 0x313608c8f2e985f 0xcfa557c1d3155d))) (q (q (w 0x14143994d838272 0x37b638d89029b4b 0x14ba706c71b1399 0x2662711c64f1e16) (w 0xf0c31f49998232 0x38f44354e55834e 0x7c420b86769d2f 0x34408244178dd2)) (q (w 0x218c4db82089d4f 0x280438d8ab490c7 0x206461c4ebd8232 0x3b4e2ce86109d97) (w 0x206478a4edf897a 0x3b8e3078e0316c6 0x2662773c0eb10f1 0x18a45ec4eed8baa)))) (q (q (q (w 0x2f540fd8a769ddf 0x3bde0bf888683f7 0x80a77ec181111d 0x7ea781c2091b52) (w 0x24aa0fdcadf0d8e 0x3c2e58e8a2902ce 0x18f431d81a717bd 0x204c7c089cd0e2e)) (q (w 0x2d8c37d881d1012 0x17543078e651996 0x395c40c4bdf83f6 0x3c8e11d82b49e27) (w 0x3cbe532871315f5 0x1c1a658ccb114c9 0x36aa79ac4c9052a 0x105c22f4f3783e6))) (q (q (w 0x3ce60e98f5e882f 0x25427a3c6c71d0d 0x1b1c4cb8afb0a6e 0x2c145108d2a8a6f) (w 0x4041d9815d1846 0x13047694a21838a 0x2c4c0888e8c95f7 0x2e6c63f815c9627)) (q (w 0x16b673585ac9847 0x212263fc79d10d9 0x2c7e0d28b1d163e 0x2c7a71cc1ef1c71) (w 0x21e47328ccb1e3a 0xb4c094887b0302 0xa2c4b34e6b8006 0x1de4380874b0502))))))) (q (q (q (q (q (q (w 0x161c7018dff17be 0x3994306860f16c6 0x21a41a881810006 0x21ec3c98e6b127a) (w 0x21fa5efc87710da 0x39ae2ea8dff8aee 0xfe449c4bdf97be 0x183a769c6c91d1b)) (q (w 0x31fc43d4f1d9c06 0xd5c2e38a209ea3 0x1b1c57381fa9443 0xd5c510812910f2) (w 0x3d443c988650b8e 0x31fc4338bdf127a 0x7ee2eb887710da 0x3994510cbef1dc5))) (q (q (w 0x16b41e64bdf831a 0x3b8e0fd80030ebe 0x213410187ed1b51 0x28c436a81a11e2e) (w 0x69c7e54f1792b6 0x196c38e8203019a 0xe6c7858f170c52 0x256c29e853b0082)) (q (w 0x18a4518439b86ea 0x11a431d81a10e22 0x2d52785c46f17d6 0x2f7c43f4f178c0e) (w 0x219c299878f11be 0x6344174bdf83f6 0x2f7e43381fb17be 0x296c43f4ee39dc6)))) (q (q (q (w 0x7ec306856f0f1e 0xe6c72b4a5b9dc6 0x21fc5f78749168a 0x7ec77184fd14b6) (w 0xe6e3c786f510ce 0x296e3078e0310fd 0x2c9a701c39b0f1e 0x2c9e2e3810106ba)) (q (w 0x4a443c86d11d19 0x5ec43f8865164e 0x7ec1cc839b1c06 0x20fa1cdc78f17be) (w 0x1824434846708c6 0x21fc4328f0b164e 0xe6c2288e6502f6 0x2f7c43381fb0732))) (q (q (w 0x1e3c12c878f0dea 0x3c5c307425990f6 0x219c12c81870c1a 0x28820fdc5d703f6) (w 0x21da12cc18d0baa 0x97c36a41fb83f6 0x2b740a3439b8ef2 0xffc3fa828b00f6)) (q (w 0x1c4c3a5811102de 0x26545328951039e 0x12e440c86c71ebe 0x1ee306858d0c1e) (w 0x14ec29e80411d7d 0x80c17c886a828f 0x3ac171819d15ae 0x21bc43c8df91532))))) (q (q (q (q (w 0x1bec7c08541021a 0x13d41c8877906ca 0x1fc40a388110e26 0x130c25c8dff00f6) (w 0x183c43d85870b1a 0x21ea03dce6b0c1a 0x31fc0a3c60f0986 0x6745b6844882df)) (q (w 0x21e41eb8a990cf6 0x21ec53286fb10de 0x395c29d83eb02de 0x3c7470084fd0e92) (w 0x183430784b31bfe 0x31fc03d80030ebe 0x1ee2eb81fb10ce 0x1ee03d85d71cc9))) (q (q (w 0x193c328862d0d25 0xedc34b819d02df 0x18456387070412 0x25421ffc423052a) (w 0x21e4363899502ce 0x21944358c470252 0x1f6c3c9893d1332 0x1e4c46f807b0302)) (q (w 0x150203dc86d0a66 0x240c1f98717053a 0x17342c6860c853b 0x219c12c887e8b1b) (w 0x1ec732887b0f1e 0x2d5443342598bae 0x96603d82590dab 0x20fe33c81f309e1)))) (q (q (q (w 0xc3af8a5b0b59 0x20fc007493d9cca 0x290c43c86c510d6 0x240c72b895b1ba2) (w 0x13f4437887f10ca 0x161c30085330ace 0x13f429d83eb0ade 0x21a241fc60d127a)) (q (w 0x1dcc07182e505ba 0x19240ce87271cc6 0x20fc1eb86851f8e 0x18342c3878f0d66) (w 0x1ec12c81fb10f6 0x7ee2eb807b0daa 0x7ea12cc3911205 0x117a03dc07b030e))) (q (q (w 0xe143bf41fb8a0a 0x20fe00d8e788dab 0x207249ece991619 0x1c4c27e87e91e22) (w 0x39c24a8c903053a 0xddc4da8b451756 0x43429e4999971a 0x44e0898f68936b)) (q (w 0xbfc1b683671e89 0x96c64b4a21925a 0x296e70a8a9f0fe2 0x10c42168017079d) (w 0x2b1c4048ea4958f 0x1ebc27f853896db 0x10c400b80630f7e 0x14e61f98f6d085a)))))) (q (q (q (q (q (w 0x19da5efc0e51619 0x11bc2d64c978e4e 0x380e7b385769bff 0x21fa49ec2b91279) (w 0x21ea701ce031dda 0x4a443c879d1e5e 0x21fc4368dd305a6 0x1ec0fc89450aee)) (q (w 0x21ea094ce0310d6 0x245c29b886f133a 0x79c186810d008e 0x21e4063800f10ee) (w 0xd445388cd101f6 0x374c434882d173e 0x25142bb887f10da 0x380c435807b03f2))) (q (q (w 0xda43fa41298252 0x206414782850742 0x12e42c6882d874e 0x1a241eb84488b1b) (w 0x374e37d83a694e3 0x262c7fb822f03b5 0x374c3e7865f1fda 0x18a438e82b70576)) (q (w 0x1041f58a7110ee 0x15bc29e853b021a 0x163470084fd0ae2 0x12e442d886f00e6) (w 0x1e3c43d8de91996 0x1ec0fc80030ebe 0x3ac43c8e0310d6 0x183c2598e6505a6)))) (q (q (q (w 0x183a2b8c1290c1a 0x163678e8e651332 0x16346c886c71e25 0x15c443f8f1d12a2) (w 0xb4c07588791cca 0x4a4701807b03f2 0xb4634482d08ae3 0x386427a89b51635)) (q (w 0x1d4403d862f148e 0x1636701886b0e72 0xc6c1ad86ab137d 0x36aa355c739058e) (w 0x16340d881e91316 0xc6c35580c71d3a 0x21ac163807b19a2 0x1674306458d9c06))) (q (q (w 0x31ac40a459d92a2 0xc6c186898903ce 0xe8a0bcc17919a2 0x1b4c3078e651ce2) (w 0x2d141c8877f120a 0x2fbc2ce817906ca 0x714432812903f2 0x380c435807b0636)) (q (w 0x15c4434858d10fe 0x5e4723887882f3 0x380c435807b10f6 0x15c4434858d10fe) (w 0xb4429b887682f3 0x21bc144885b00e6 0xd52144c31b1962 0xa2443c817103d2))))) (q (q (q (q (w 0xc6c2c6887f02f2 0x21ac03d857110d2 0x61c2eb81291c06 0x1a244d5407b8252) (w 0xb2448f87328253 0x1d4439a8b430692 0x356c105831682f3 0x3aa144c72f0e42)) (q (w 0x21d2168ca990372 0x2fec711407b80f6 0xe8e3cd807a86ab 0x111229bc70900f5) (w 0x2ad22b8c44f0096 0x44c649458d96d6 0xd9c17b87f30f6e 0x167600c807a8227))) (q (q (w 0xe8c2ce89b910f5 0x137c22f46ab8a6e 0x65479347cf89aa 0x298c17c8662902b) (w 0x247e3888e12920b 0x254667c872d0251 0x28b2355c6ab10f1 0x3ac35549998712)) (q (w 0x26e61498d5c936b 0x28b63b98b3505d9 0x105e4298417137d 0x219258dce3d10fd) (w 0x188c5938b359daa 0x219c43d82930032 0xe641d1807b136a 0x203c43246238a6e)))) (q (q (q (w 0x64407c86710f6 0x27e25b5c101164f 0x2bdc39184f50e5a 0x6434a86230d56) (w 0x188e03d83a30a6e 0x643118101101d 0xe8c29b89b500f6 0xf4420b8a2c8c47)) (q (w 0x1ca4398872d0a0a 0x16ec57b8cbd0e46 0x40459a44178ac2 0x21ec1498019082e) (w 0x26d435583a310ce 0xe8e29b807b0c46 0x25044368b9f1d2d 0xe8c4da86ab0ebe))) (q (q (w 0x5c220bc59d1832 0x21ac18d81e907f6 0x16741d189b50d56 0x1cf477243a3882e) (w 0x39e220bc1e90636 0x5fc5b946238186 0x27e61f1864e901f 0x219c2ce89b910f5)) (q (w 0x167603d879b0a6e 0x2c9a4fcc1c113f1 0x14dc4da835d0f36 0x4446ea4a2d80f6) (w 0x9346d487e70f5e 0x190c44f4b278ca6 0x8b43aa87730d2e 0x17c02e81c9164e))))))))) (q (q (q (q (q (q (q (q (w 0xa4c39e82090406 0x18b443d801910d6 0x6742dd879b0d56 0x26d41d181bd10ce) (w 0x26d42ce8a2d175a 0x6603d85370732 0x26d400c879b16d5 0x66437807b0a6e)) (q (w 0x2adc48d826b042d 0x21fa2ceca05045a 0x3a44fc86b1832 0x1c9416582c90b3a) (w 0x14dc6cf889e8b3b 0x1ec3cd864b02f2 0xb0c4da81b90c66 0xe8c31680190cfa))) (q (q (w 0x1cf43994a058d56 0x16743258771113e 0x18b433e82c30372 0x216c03382168b3b) (w 0xe841cf818904f6 0x6e443f886506e2 0x31c43581eb0cfa 0x404292800f0b3a)) (q (w 0x1e6c0bc8a0501f6 0x192c31982c31c5e 0x26d433e862d0372 0x1aac1d1807b0032) (w 0x104422240198a6e 0x2e1c07d800f09ba 0x1ec2dd856115de 0xb4435e89b50382)))) (q (q (q (w 0x2a641eb867b0c92 0x1aac1d1862d0032 0x1ee0c78c5c8033 0x20c20bcc3651b55) (w 0x6ac16b42c3931e 0x49c17e811b1cd2 0x275a168c2b913a6 0x157c2a743a3877e)) (q (w 0xefc31f45378be6 0x18ce0818ad08b3b 0x153a31fc5970ecd 0x294a355c5030ab6) (w 0x1b7457e418f831e 0x227e24f8eb09063 0x1d924c7c1cb1e55 0x164c73c49b58d2e))) (q (q (w 0x164e3d8881d1fe6 0x1ab24ebc6270c95 0x1c5c29d4a0588d6 0x1c02516cc950916) (w 0x15c0fa4a538d32 0x4da577c66f0cda 0x53606c8335029a 0x2cda57ec00310e5)) (q (w 0x6443840ef81de 0x2cd602b8316964f 0x2f8a5b5c4070a9d 0x3d743bd4b73877e) (w 0x36da5f7c6c7173f 0x2daa5fdc64b0482 0x3a5b5c5f10abe 0x37cc33b4c1998e2))))) (q (q (q (q (w 0x2bd41ff4c5d8c5a 0x219c437885b10f6 0x31ae1c2847095eb 0x24b264ac72d0a9d) (w 0x1cdc29b4cbd8706 0x2d3638f8b4c8a6f 0x35762ec86cd0efd 0x36ba20fc547083d)) (q (w 0x39f26c8c6e50826 0x1fca6d7c6a10d32 0x1e2c3794db79746 0x1dcc3a887a69ba7) (w 0x1eb402b86ae9bab 0x3806398847a9be7 0x2b060e08ac1146d 0x115a701c6970ed5))) (q (q (w 0xa145dc4e238b16 0x4044b842838506 0xb3c08e80e092e3 0xdbc6be40e18a16) (w 0xffe26383fe9c8f 0x1ac63fb88450d61 0x32c25a5c4c11695 0x1d144124cb18baa)) (q (w 0x167c5d187671caf 0x395e3a38e569cd7 0x240a746c0d10245 0x194274bc4fd0bbe) (w 0xb640ce8715136a 0x644694e9985ba 0x17dc22f48d38006 0x204c3f94ea58bf2)))) (q (q (q (w 0x8cc1014eb18802 0x14ea76ac1a117aa 0x1a771c4fd0ada 0x1bf4563400788d2) (w 0x11bc7494ee58d32 0x39661b88e589ddb 0x1daa785c29314a5 0xedc31c85310b0e)) (q (w 0x3c5e0c68cb29e27 0x353235dc6bb0c9d 0x12444b34d4d8b7e 0x1ff63fe829a9e3b) (w 0x1cdc25484af1bdd 0x3cae0748f7c9e4f 0x3cbe0ec83f70cc5 0x18427a8c4fb0a35))) (q (q (w 0x15627a9c60902d6 0x127420e4f5b883a 0x353c65a8a629ec3 0x286c28d4cb58d8e) (w 0x3da62ed86089ecb 0x15625d8cbb10531 0xdec6134f718242 0xee434f89109ef3)) (q (w 0x3dfe3638b769efb 0x1972618cc310801 0x31ba646c65f191a 0x165c5094f818b16) (w 0x3e0e2f98a4e9427 0x299a7c2c3831d81 0x25c2533c5a51436 0x16847be49718b7a)))))) (q (q (q (q (q (w 0x3e1e3a18a3c9efb 0x3e2640e88131919 0x3e364f981a90655 0x2a0a70bc2c71c2d) (w 0x8fe124864f047e 0x19dc33681e90d29 0x13f4798853a9507 0x130c2e686089e63)) (q (w 0x3e462f88d369f1f 0x14fa7cdc5ed1a6d 0x160c22f4f9f8e26 0x3e8631684130e66) (w 0x2eb432686791ad5 0xf8c0e089f90632 0x18b46cf82c715a2 0xb7c19d864e9f47))) (q (q (w 0x3704283833c8677 0x36963ab8da49f4b 0x3e9e18d81e70425 0x26f27d4c4e10891) (w 0x3b5c4364dfb9bf6 0x3eb641287649daf 0xc6451d80531551 0x290458e4a3b858e)) (q (w 0x2f161488bc49483 0x3ec625e859b0c21 0x14b2418c4131061 0xf5c6934e119c22) (w 0x2fc25180b49f6b 0x3ede35a86488947 0x80a7dacfb51a51 0x1c5454a4fb98526)))) (q (q (q (w 0x19b4255854e9f77 0x16d422f4fbf8e76 0x104c5364fc38b8a 0x6043084a6d8e76) (w 0x36e43f68db09f97 0x36e611983a68fdb 0x5527e6c62d14b9 0x4f27e7c0d101b2)) (q (w 0x3f4e0ae857d8afa 0x1122639c50718e5 0x1daa7eac41100d2 0x122c2674fd78d42) (w 0x2dc2267c6110c1a 0xd840ae4b718482 0x118c1e7436182ae 0x3f6e2f68d8088c7))) (q (q (w 0x14aa31bc40d0c6d 0x3ec2954fdf8b6a 0xd446b54fe38a0e 0x3f9611882dc86a3) (w 0x3f9e01680d5001d 0x1722699c1831a65 0x13ba7f4c45908ba 0x16fc04344ef893e)) (q (w 0x11a4749408788b6 0x9de13b809a8b7f 0x2a2a7f5c6cd13b5 0x2f647c44a8b8392) (w 0x240824bd996de 0x3fd62f4894c9f13 0x32d633181c91969 0x1a7456f823117a9))))) (q (q (q (q (w 0x263e15f898e9fef 0x1cca7fcc28b0e0d 0x34406a85530afe 0x15fe39d883081ab) (w 0x1072418c6b5011d 0x9da6b6cc9f1ada 0x37cc20d4277895e 0xe0c4ac4ffd8f5a)) (q (w 0x400659f80b49fff 0x23a803c3710ef5 0x202456350098d6e 0x40363148b92a017) (w 0x35225e8cbd11925 0xfac32e4c938bba 0x19ec13886729a93 0x1bcc39d840d0c5a))) (q (q (w 0xafc19846ed8dda 0x2f665b28bd8a01f 0x20126c9c4591b25 0x19e42bf4cdd99ba) (w 0xe6e1cd877c8aff 0x1de4249c4930859 0x10ba808c5d9096a 0xec2025013880a)) (q (w 0x182280ac42d0866 0x2e0a80bc5d9096a 0x9140464b8380da 0x18b433e8ea0a033) (w 0x349620c8d249d43 0x1cfc167811d0625 0x1ac2058a70a037 0x141c07c852ea03b)))) (q (q (q (w 0x17444b3501f87ae 0x35266a48550a043 0x117a811c0ff1141 0x347c450258b72) (w 0x14a476c85849f13 0x17b42f8845e9db3 0x3d345d583a4a04f 0x40ae1f18bf8a053)) (q (w 0x1bca816c37117dd 0x2f1c60a502f84ea 0x11fc1f2503187b2 0x2754232402b8056) (w 0x3a4eac3bf0d32 0x1cac1875033808e 0x36ba81ac7390f1a 0x1d9c3b5871117a2))) (q (q (w 0x40de15c8b0d01ca 0x99a516c4891459 0x84c133c3330476 0x13f427f8646a073) (w 0x27cc38a8c34a077 0x219c1ff887aa07b 0x410634b8efaa07f 0x410e21783b7011e)) (q (w 0xa44822c7a110d9 0x3f34546886aa08f 0xfac82382070392 0x19e43ca887f2086) (w 0x216c43b903f136e 0x21cc00c887d10ce 0x26de2b0886f0ab6 0x129620d84a518b5))))))) (q (q (q (q (q (q (w 0x316e1b983690f69 0x40fe39e84110e15 0x19ba4d0c50d1341 0xba4182898b205e) (w 0x410e163873d0b02 0xb1c17483090f75 0x411e13a83168f77 0x2a2639e81ef1512)) (q (w 0x117c20d8af92085 0x297418b84a70666 0x34163862d0e7a 0x142c28387290452) (w 0x410e28680db01ae 0xb1c199830505d1 0x34c669886c28667 0x1934325847d07ca))) (q (q (w 0x160456b834905be 0x8a4005862d0e7a 0x36c28585070e52 0x410c337450d8a1a) (w 0x1cf406b850d0666 0x2be420d43338c5a 0x129c540811d08be 0x3452e866f062e)) (q (w 0x1ccc4f883390eb6 0x1cf431682c70666 0x34c2286c2290456 0x1ffc326864b08fa) (w 0x3ec0688ad705c6 0x1d6c19c850d0f76 0x1ccc19e8755066e 0x18b439e82290666)))) (q (q (q (w 0x34643ae4333858e 0x1d5c3d2450d88ba 0x1ccc286845f0b03 0x2da407d80d70ffe) (w 0x11f412386b705da 0x6f46f2864d0c96 0x18b439e81ef045a 0x40ba286c333058e)) (q (w 0xb8c3c4864b0d6e 0xc5c1898733045a 0xb1c06880d71512 0x19bc52e84a70666) (w 0x1eee39e862d0a1a 0x6f4325824705d9 0x1e944e78bc895f3 0x47406d841b0e66))) (q (q (w 0xb145698a890632 0x1eec57c822d181e 0x143452e866f094e 0x18b439e800d0666) (w 0xc4384333858e 0x21b23ddc8730a1b 0x40fc00749cf95d2 0x2be4326802f0ffe)) (q (w 0xccc163862d037a 0x30747db845e9793 0xc5c19c87330a0a 0xb1c335841b00aa) (w 0x18b461d8ce5045a 0xce636e873d0f76 0x7cc61dc1c1001d 0x34c651b800e9a33))))) (q (q (q (q (w 0x19cc68cc1f31a32 0x1eec31683330672 0x70469843398e7a 0x34643374d31801e) (w 0x1cf43dd83330c5a 0x2be4292864c9a33 0x1e244c58733037a 0x15454483171502)) (q (w 0x18b469881f314ba 0x1cf43dd8333058e 0x2cec00745259a32 0x34642928339207e) (w 0x34c219cc3330c5a 0x1c2a292c62d0666 0x1b0a385c73d0832 0x192c22f83490dba))) (q (q (w 0xbc60383e105da 0x193236ec62d001e 0x8b44d786dd1876 0x19cc33681ef1792) (w 0x149419982c70e7a 0x1b7631683390e16 0x7bc16287710d85 0x26bc284822d0e66)) (q (w 0x1ffc1f082ed08be 0x3c0e0864d0c96 0xccc163873d1792 0x1034316870b0a4a) (w 0xb1619c86dd0826 0xcce162867910f5 0x1aea19cc50913cd 0x14960e0845f07c2)))) (q (q (q (w 0x21b443f82931dad 0x2fb236ec8670d77 0x386436e477189c6 0x3c80d850b0632) (w 0x18b439e83390a4a 0xb14334867d058e 0x1b7619984130832 0x193c34b876510f9)) (q (w 0x1ccc0e083e10e82 0xc5c08e8549001e 0x19a4163862d0e7a 0x279e36e8419058a) (w 0x19e435f898b0f49 0x1e964f386dd058a 0xf860e083e10c9d 0x3c2858cad0e65))) (q (q (w 0x18b439e87a507c2 0x1b7422d8419058e 0x22412543e193ce 0x250c50b81bd0d7e) (w 0xe3409583a92036 0x279c1f082c70632 0x22616286690e7a 0x2c8c0178d6b0c9d)) (q (w 0x406c4a181c115a2 0x19e4163862d0e7a 0x21ba1d4c2c50cd2 0x160439943e1885a) (w 0x18b439e845f0a12 0x104c1628679058e 0x1b7404483a90632 0x29fc09183128113)))))) (q (q (q (q (q (w 0xea6163873d0632 0x226438808915f9 0xea44b68acd1b55 0x226a1d4c2c70632) (w 0xe7c1498899154e 0x89c1b2898b0032 0xe9c0b58ecc8b03 0x19a4332862d073e)) (q (w 0x9ec36ec2c7058a 0x15420d84a904f2 0x19ec1638581062e 0x1cf404486650cfa) (w 0x160619982c50cd2 0x8b420182450171 0x1d452383370dba 0x12a424e8fa3001e))) (q (q (w 0xb8402a841b08b2 0xb1c316830f062e 0xea479183330cf6 0x19f4334873d0112) (w 0xb1433c8581137e 0x160614988668807 0x100c1b28665873e 0x100e19982c50cfa)) (q (w 0xccc162867d0b01 0x23604682688b03 0x218c29785bd0c32 0x19140de8a230ace) (w 0xbb47088fa3033a 0x25f427a8459093a 0x43402a853f0836 0x641d483eb058e)))) (q (q (q (w 0x19a4044840310ce 0xb1433d867d0cf2 0xc5c1b2839e8807 0x160416384030dbb) (w 0x21cc162873d0cd2 0xb1433483a910da 0x120422f43a98112 0x100e81589f90af6)) (q (w 0xf7429785c50275 0x3e947d085830b03 0x100c007811d1b82 0x104c281897d0e66) (w 0x1cf404483a90832 0x1602044c2c70c5a 0x37521d4c5830a06 0xd7c35e8bdd0b8e))) (q (q (w 0x17e462e875d0276 0x156c1d4845f0956 0x3e9453985590b06 0xb1433c811d1b82) (w 0xb1c28187330112 0x35aa1afc73d0c5a 0x27e4176876f0902 0x40ba1d4d02b0382)) (q (w 0x19dc6c684ab0f0e 0x1cf408f81f30ab2 0xea608183a88807 0xea400780fb06bd) (w 0x1cf428187330806 0xb1433c82c70c5a 0xd6c176435f8112 0x7bc82343a9837a))))) (q (q (q (q (w 0xb1c39e822d18ba 0xd6409d44038112 0x160c20181bd05da 0x3ec1638dc11f4a) (w 0x4ee316873d148e 0x219c4368bc510b5 0x19a65698c5c8b03 0x2f045128341142e)) (q (w 0x224163873d0632 0xcdc334822c8edf 0xb1c4b68a250f0f 0x1cf452380fb0112) (w 0x1aec43d47a58c5a 0xc2453586bb90ce 0x4ec07d876f0112 0xcdc16286790cfa))) (q (q (w 0x1e94316873d148e 0x66c30e87c490c7 0x2d41ee8c810942 0x8ec122833b0172) (w 0x141c431822706b2 0x2c03a80d9148e 0x1e94184867704ee 0x34044862d0e7a)) (q (w 0x4ec07d876f0b02 0xb1433d86790cfa 0x16f430a808c8277 0x14bc2b386190b72) (w 0xbb432281bd1c22 0x19e416385810276 0x19f403a850706be 0x2c162867b001a)))) (q (q (q (w 0x29aa046c0fb0ede 0x1174379413b8eb2 0x1d5c739423b8eba 0x3c0f986770476) (w 0xd64123833b13f2 0x89c11481bd05da 0x19e4163862d0e7a 0x8ee0468089058a)) (q (w 0xb1433c867d0d75 0xb1c39980890276 0xbb2122c73d0c5a 0x7cc62e83371876) (w 0xb1411d82450cce 0xb1c399808d0112 0x14ba11dc73d0c5a 0x1ba460e845f0b86))) (q (q (w 0x1d541d48c5d045a 0x1ccc044823b0ea6 0x8ee39e862d058e 0x8ec512878705d1) (w 0xb1c316873d0e66 0x355c2c0423b8112 0x171429885671956 0x117a122c3631ad6)) (q (w 0xb7c32782451c1e 0x1dca122c505183a 0x256443e42df8b86 0xcee4368377066f) (w 0x190c43f845f05be 0x2b4c374824505da 0x100c11686c50dce 0xb1c316873d18ba)))))))) (q (q (q (q (q (q (q (w 0xb1433c867d0cf6 0x1414394835f0112 0x362c43242458476 0xbb41a3886710f6) (w 0x10a429f42df833a 0x1b1418b8d6f021a 0x72443f86771316 0x21f4104820315d2)) (q (w 0x21bc43d80190526 0xb7c39e887310ce 0x19f433d82c70c5a 0xd7c04482c50cf2) (w 0x21b4122823b09ea 0xb7e0de8dc88477 0x1dbc31683dd0476 0xd8e14987008477))) (q (q (w 0x262c18782e11b05 0x1cf411586f30eb2 0x21fa170c1f3058e 0xc641718e0f0676) (w 0xb84535822d15a6 0x3c0f986770d8a 0x1cf411d81030202 0x2241628679058e)) (q (w 0xb7c22d8459011a 0x40ba11dc62d07ba 0x6f45b442e19316 0x117a171c12b142e) (w 0x21f219dc6e51b4a 0x21cc43f80191fea 0x19dc19d86c506be 0xb1c11d808903e6)))) (q (q (q (w 0x91219dc73d0c5a 0x1dbc17686bd0692 0x40c0e089f91f46 0x18b411d833b001e) (w 0xb8a046c08d058e 0xb1c18c8f3715a6 0x18b439e81f30cee 0x2b54171423b8112)) (q (w 0x91618c873d15ae 0xd0450b834d0cd1 0x914068800f1646 0x1cf418c876f0476) (w 0x2b2a11dc089058e 0x39243ae4245823e 0x1ccc2b4833d0b06 0x21cc2858a7301c2))) (q (q (w 0x38600182c70e7a 0xc070811d10e5 0x224162867b0c5a 0x47c57e40e1811a) (w 0xcee1638ad1001e 0x2bd219ec11f10e5 0x2d540bd8277160e 0xcf400781c10c9e)) (q (w 0x35bc38084b30d2e 0xcec18486770d8a 0x22433d862d0e7a 0xccc33c82930006) (w 0xcee07082c50cfa 0x169450e8a750ed5 0x7bc50c887d10ca 0xbb41cf83651b1a))))) (q (q (q (q (w 0xcf614982c70c5a 0x10dc33b82e1062d 0x80c007805b0392 0x6740e081bd0412) (w 0x19e4163862d0e7a 0x2bf2170c089058a 0x38419d82e1067a 0x2b3a070c3330526)) (q (w 0xb861638a2512e6 0x7cc52885f30f51 0x100c4c58d8d0cce 0x19e433e82c70e7a) (w 0x219a19dc23b058a 0x21c4162867d01c2 0x7cc36e40e1811a 0x1cf443e8a67032e))) (q (q (w 0x21c414980e3058e 0xb7c27a8a26867b 0x1b943c4845f0e66 0x256444d8caf0676) (w 0x19dc18b86c506ca 0x299c4408b4903e6 0x225444c8003112e 0xb1c316873d067a)) (q (w 0x19f4199808d0112 0xb7e07080e3058a 0x21f408f8a67032d 0x21c4071800310e6) (w 0x21b404680e105be 0xc2407b40e18476 0x257411640f783de 0xc1c09c864f0d7a)))) (q (q (q (w 0xbb41738b49005e 0x3dc33b86e9137e 0x47c00781c10a4a 0xb1c316873d0672) (w 0x2343dd80e10112 0xbc08e87ba805f 0x184c2b4402f811a 0x1eec2858a730ab2)) (q (w 0x19ec044808d005e 0xc5a07bc73d058a 0x3c0f98677205e 0xbc3dd83390a4a) (w 0xb1433c8089011a 0x1cf431682c701c2 0xd8c47d42df81ee 0xd8c45b43339186))) (q (q (w 0x1dec3a480a911aa 0x185c3b943338666 0x2bd401380b88677 0xccc09f81070042) (w 0xbb415a80e310ce 0xcec34b86430d7a 0x128418b89bf06ca 0x1b1433386e9095e)) (q (w 0x121c07b875f058e 0x156427a87290c02 0xb7c2f885510e7a 0x8ec070802f0f76) (w 0x22433d8679011a 0x360a013c2c50cfa 0xbb418284031692 0xcec0e08b230d7a)))))) (q (q (q (q (q (w 0x7bc0f989bf001e 0x154439480270cee 0x1eec19c85f10ab2 0x384044808d005e) (w 0x3dc39e862d058e 0x19e411d87a705be 0x1e2c18b4027858a 0x149400781f30cee)) (q (w 0xbc3dd83390bf2 0xb1c0708089011a 0x9c07b873d0c5a 0x15443c8856881ef) (w 0xbc3dd802701ee 0x19ec044808d01c2 0x138c4db4027858a 0x16e43278029090a))) (q (q (w 0x47c2b28567183a 0x36ec22f80270c62 0x18b439e86730cf6 0x26402c402f83e6) (w 0x16e424284e300ee 0x140c3c1855880b3 0x19cc33d80590ace 0x7cc39e86770dce)) (q (w 0x9c316864f0052 0x1e2418b40299b76 0x307401440598e66 0xa6007802f08be) (w 0x1cc42b28e490ad1 0x392203bc38f062e 0x15942b483231322 0x9c017802900ee)))) (q (q (q (w 0x1cf4339867b1b76 0xa600781f30c5a 0x47c19187990acd 0x262c1668317061e) (w 0x1b9c01486bf045a 0x19cc6dd86770cf6 0x7cc013862d0e7a 0x1922014c00f08be)) (q (w 0x35ec116402f983a 0x19f42658c0f036a 0x188424240778e7a 0x3e241aa808b02b6) (w 0x262c297813d0d7e 0x29fc1868991059a 0x30742dc80770646 0x9c316873d0aca))) (q (q (w 0x106420880550f32 0x3c01481f308be 0xa420884190ace 0x184c3c64029801e) (w 0x3c20c87ba8113 0x14a42e28f888117 0x250a046c7311c02 0x307404683171ff6)) (q (w 0x7cc013873d0116 0x3c02a802908be 0x22e60e80768053 0xb3432581b51685) (w 0x1cf403b805908fa 0x143c73a867d0c5a 0x106402a80290116 0xa6007845f03e6))))) (q (q (q (q (w 0x14b429485b51f11 0x163c2b940598a0a 0x15b44d8407789f2 0x1dec12a86f9092e) (w 0x1d94237839f0efa 0x25fa045c9330e86 0xf5c804408d859a 0x38626f844e8133)) (q (w 0x1dac128846712cd 0x34145d183a70742 0x774237893a81ef 0x15b43a189330eca) (w 0x242424b87430ece 0x1c6c2ba410792b2 0x8ee39b8f8283bb 0x1834307858b1ccd))) (q (q (w 0x2a843c642c59cca 0x2a5a16fc7410e22 0xef427b43058c4e 0x1fd400387b713c6) (w 0x1d92199c6d3150a 0x200219dc39f0466 0xccc29a82bf0cae 0x2424093858d0bbe)) (q (w 0xcca19ecf6d07e6 0x1ddc756890309fa 0xfcc7b6833d06f6 0x1ab41e1842c8667) (w 0xcf640c849b091a 0x1c4f184671bd5 0x123413f87b08683 0x13f427f8967067a)))) (q (q (q (w 0x21144a685410a76 0x1fd43fb87f31cba 0x242412f894c84ff 0xd2633e8e2e867b) (w 0x107a13ac2751ba5 0x40c560435580aa 0xd8e2b0895686bf 0x3e6a1d4c4ad1e4d)) (q (w 0x157c31b43bd8a12 0xb8e1c682e28807 0x3efa043c00b010d 0x1c9c09d441f8826) (w 0x10de2eb8a4c8277 0x308a242c73d1505 0xa0c73844ad8202 0xffe0fc83fe8507))) (q (q (w 0x35ca257c0f912c1 0x145c3b582370d2e 0x9241b044cb876e 0x20f443542498906) (w 0xd0c09a89988907 0xf4c41844f78eb6 0x19bc1328aee8a1f 0x2a3443e45258e1e)) (q (w 0x15961ed84488a6b 0x1c9c4f882650cdd 0x136425845738e6a 0x15d60ce87b289b3) (w 0x271a2c0cfd90e39 0x3eb22c6cefb046a 0xf4c22f46158e86 0x100e201857f193a))))))) (q (q (w 0x185e3a2856d0ecd 0x338a30cc4bd1e85 0x8ae114822b0de2 0x1cfc006811d1eb5) (w 0xc64095830e8c3b 0x18b433d89488c43 0x17cc69b46378e76 0x3e46a946438e6e)) (q (w 0x6e421a85248c8b 0x18b439d866d0382 0x23e33c808f17b6 0x3e4a152c4eb0549) (w 0x4358922 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(3,51132458672198),(10,30240126607365),(12,16980287575),(19,127008962437301),(20,5172586446448372684998147017162884),(21,116561655931021),(23,71335183677961896652873934),(25,5111761501465224958596606862622853),(30,4685981958110337048617),(44,8080646798915438805127),(59,563001636575420442),(60,1080987069898621072),(61,436900845800923153),(62,27203708975712865108738092),(67,8301958159064376705157),(68,77078245480485829981446334),(69,572025878998425662),(70,860288146155643045),(71,4888650045273899197649841059971253),(72,495452588557656105),(76,8892371100950303678637),(79,2951807851952473432101),(80,35737148137504),(81,140204578554060),(83,628947897750361596845895303334),(84,307038147283241843596432998420),(85,9408924972108949561510),(86,33247747683392912806502438),(87,9408965512751395758175),(88,508963388110798895),(99,1031427681043259561),(103,37782916765043935490195500),(106,609134811717862121814629720211),(110,100067639189659),(112,72846340893921841952358536),(117,139103724535895),(119,46733808017437),(123,37782326469235226186358816),(131,4686036006255144214590),(132,116560313417877),(133,139653010940118),(137,17115575176317557277088818839498670084),(147,47832917008403),(148,8449626716386238996644),(149,106115691372716),(150,382836208453361669),(151,391858251249393671),(153,9224371956933029240979),(157,9408970008105223291046),(160,59926940893229),(162,68725651382341),(163,1080917243191697440),(164,9076820505846466666662),(166,103914654621847),(178,549471593487933463),(182,68726725247027),(183,72544257071514820376068260),(184,1040432131384615062),(186,27203967239142594794635270),(187,1085493419445690537),(188,8523224525002509697087),(199,53330676359185),(200,69827377356839),(203,99515802632220),(215,15101075582),(226,1139527816062607517),(230,1085493417432424617),(237,17531416839961858464342022),(238,391853303447052295),(253,117112150016204),(256,9408924955616275120230),(262,126455716831369),(274,216057927548972),(277,631424986754742959876469121207),(283,68725651185700),(284,8892402627796626940069),(285,1148541614467752086),(287,567044850418962585529831628948),(290,8523364137141049639047),(292,5111761502976050173715964948095124),(297,391858250309730311),(300,4685936917166730846270),(302,30239925592079),(304,17114734656),(307,12819341489),(308,4868293345967529398097962876371080),(314,1080995317175402687),(315,16040190086),(319,21104030004183221446174349064369717292),(321,2271852729299684337516471925555249),(324,8375677594009993519254),(326,508942495712141344),(334,88859848194340627136561192),(338,72846082454832482526281868),(353,4685981957011764920356),(354,309514329740787404001386004512),(360,252570296601175567708568535080),(367,77078097798420454123036742),(368,74356022284786947610296468),(369,1031430430359216309),(378,292763115857379348),(379,1819489987813892140),(386,9076870067981147463751),(390,855785096552431766),(394,9076653869361651949718),(403,69827176177711),(405,8254824484),(406,572019282331312175),(407,70125999545369695016329352),(409,314474553005990649944881946668),(411,138546988826686),(412,9335160511064878801074),(413,563017027993190445),(414,69827377741871),(416,572025877320769606),(417,106115557081245),(418,139101174472878),(420,1040457422299537541),(421,139100905914525),(424,8855504620655411175605),(426,1035947224730230935),(431,8560320691626237665413),(432,5111711971772587458231506138464396),(433,1013427028241260745),(451,666600918867165236),(453,140200686117036),(456,69825297276990),(461,110621398517234025747955790),(462,37480869804611960045961244),(465,4612194980717128228937),(468,9408807865323961368719),(478,9076811514592278274183),(483,1035951617675673664),(486,53332488675393),(490,7969916788280344584325),(496,109956532060228),(500,574473094970082794893887996036),(509,69822255308813961362661463),(511,8855468541822558871569),(513,8892371100951109099721),(523,1040435979809628329),(527,70126220951342823417462991),(531,17114341500),(538,69827377619015),(539,85768417280087),(553,508966136890007593),(555,224306412503116),(561,11953940565911451246596),(562,454910297112125460),(566,247607655189279776114624053254),(568,572024230469156911),(569,131406270963909),(573,972894631594926228),(577,100061397131317),(578,594283158466672309414565298359),(585,499943544405434436),(586,418870503634346005),(588,38387453479846891496267846),(589,572019280922140745),(593,7637744768020833730696),(594,631424986976031819071848169606),(598,4624934147632545862865663305187485),(599,66498890031623881197068435),(613,70126146709430938404036629),(615,831929559901807477600748306448),(620,72846562295392469364818062),(622,123709689569481),(631,8855446084306689687696),(632,1071984270166769830),(633,55617339886213690410459230),(635,8080543201829485658269),(646,1736791),(647,1085494519158907081),(666,138546988638263),(667,9408852905719624179910),(668,31133049948873632766033936),(680,999917878962077846),(683,1013428127551529110),(689,15101075568),(690,70126147083293487807922309),(696,8560262142083443753095),(697,77078282337941882249027756),(698,743144521755697172),(699,17114832960),(702,121508518387858),(703,1085494519158989007),(704,302088200883787143912926838834),(710,572025875844210733),(712,98966516178965),(713,309513120224685469469543284740),(718,454917444139032612),(721,571987392802971689),(725,648580475258634272),(726,37480131907821365579317276),(731,1139540462795194525),(735,29017651170518961356316700),(765,68726255394893),(767,68725181653069),(773,17114603584),(778,38388006967739144835907630),(779,8389386331),(780,436895898267099168),(782,569519521387309359252769267859),(784,74356059173770395689255078),(785,3099179117818564100100),(789,255046176790498861839869681708),(793,8449568153646822473861),(794,37782953708079925550268453),(795,1040457422434017446),(799,68727664812117),(800,574473998380395573308752715798),(801,9408852906269715611783),(802,990910679572783251),(803,2292135137996457148764911801876486),(810,572024780225306694),(818,92366560567358),(824,9076770979995400183955),(826,454893802491289620),(849,980486898678163469707078221865),(853,9076811516241478590662),(855,1148550411634647206),(856,37480722248663321169739820),(860,727939572700690847966047551493),(874,69826371108911),(876,38085258954455229361668140),(879,1139541013222080686),(886,76775645059170552631640265),(897,391853304319385607),(900,16980385856),(901,8560329705974398378119),(934,77076068480927015890034836),(935,14315123785353289572356),(944,17113776192),(948,106115288703030),(952,68009641311112967805321352),(981,213856219611140),(982,1148550411634647238),(983,216055242866692),(984,218254266122244),(986,213858904293420),(987,222652312633348),(988,224851335888900),(989,1753300),(992,9664208929),(993,3350793),(995,15100510272),(996,8523301086745326813319),(998,3252501),(999,132505782591689),(1000,3350805),(1001,16175079550),(1002,906210194089666827543739220009),(1003,463926292661289037),(1004,58337681405931764137042065),(1005,16980123760),(1006,3252517),(1007,4612194984565687418948),(1008,572024230469533743),(1009,3350821),(1010,508967238280519717),(1012,3252519),(1014,18112820773423618009964136053772451846),(1015,213861052039244),(1016,216060075294796),(1017,217707194990636),(1018,222105241501740),(1019,224854020571180),(1022,119687788433222472697184272),(1023,70126147164364328548991125),(1024,563003834994483255),(1025,12483657775),(1026,8523251547150365327510),(1028,3252549),(1029,3318085),(1031,35737819283485),(1033,3252551),(1034,68010268698602296885616785),(1036,222657145061452),(1037,218259904036963),(1038,217709342736460),(1039,224307217989731),(1040,222108194734179),(1041,508963389318815791),(1042,37783101318059662709833774),(1044,3318097),(1045,123709890871453),(1046,4169369527510876299296),(1047,131945757745184),(1049,17114603644),(1051,4422080338314117699579800034803847),(1052,591772819648234395010685583436),(1053,10469777441),(1055,3099219652963989602310),(1060,55529901039657),(1063,140202833862860),(1064,959377234770149510),(1065,9335065928324669931654),(1066,1955562061586669551620),(1067,1955562061588078952454),(1068,8892362091552025682056),(1070,85771571437601),(1071,391843407506776071),(1092,1035913683047817271),(1096,279805279438555332391464910852),(1097,8523260544995784310824),(1102,62129655373872),(1103,552186547153396171486105084037),(1104,959353042293014660),(1119,77077839584549018143350918),(1129,139103254085719),(1135,139652338819167),(1140,70126147164342885991891080),(1151,4362526752),(1152,4362526749),(1153,463922444504809545),(1154,4058747614811174461495),(1155,6936804533563372576901),(1156,69827377741886),(1157,69827377741879),(1158,382835107867820037),(1159,6383316631413488566420),(1160,563009333223923780),(1161,9408812373322977894598),(1162,463909248217432086),(1163,463922444504735766),(1164,69827377766455),(1165,1071984270166614182),(1166,572024230469492798),(1167,554003234219024457),(1168,1112516666678870180),(1169,102265387180181),(1170,66498963579883003948712076),(1171,67624126308374),(1172,69825297047574),(1173,51682885394454),(1174,34088551882774),(1175,47832917008437),(1176,6815166954715201037145109479039009),(1177,8523849820),(1178,7969952822025367224453),(1179,7969952822025367494789),(1180,60480052568134),(1182,3099300731501647380486),(1183,12953043068),(1184,8456732736),(1185,74356280539203979342659716),(1186,101709120978984),(1187,8338387735762541396008),(1189,8523368657784919367830),(1190,69827377872990),(1191,30240126828564),(1192,69219305198679719050289316),(1193,968384434159108228),(1194,101716972797992),(1196,69827377872958),(1197,572024229194113079),(1199,1112492474403037332),(1201,626473224678613065226743316512),(1202,137997232881726),(1203,3320765255823988736044),(1204,7932928714643804070023),(1205,846777897163399315),(1206,959370087072440467),(1207,3800470672084522532871),(1208,1013428127954018461),(1209,9408668240540568223894),(1210,114910844297326),(1211,9076653869361651695763),(1212,9076653871010919268502),(1213,8117540287056481525801),(1214,117110136283270),(1216,7969952819276588228755),(1217,100617327526020),(1218,8781695141206178586793),(1219,9334881264245931221140),(1220,7010591510958125162646),(1221,140200551833772),(1222,125352715100269),(1223,16624611785777595736539140),(1225,46733808001044),(1226,572019281996005438),(1227,572019281996062790),(1229,7932928714643804045462),(1230,72845197092194933510815880),(1231,68727060865116),(1232,9076816019291618295955),(1233,7969952819276588228756),(1234,53198639728292136364343429),(1235,9408947493956988068030),(1236,571992890495352870),(1237,8560320698775009566884),(1238,66498779238544706290983045),(1239,9076816018191838306482),(1240,33854018585810625662386222),(1241,69823350833184),(1242,15905824890),(1244,572019279445549097),(1245,2089249138005804045390101610545156),(1246,76171182117838041390874820),(1247,139100905971886),(1248,959382182504931349),(1249,563003286044147789),(1250,623994323909329235074650570885),(1251,3691421732),(1252,178676679950412),(1253,67627213692964),(1254,572010484829143110),(1255,105561640116311),(1256,9335097462319832735908),(1257,34088551882790),(1258,4612194980716322824212),(1259,1062977070777532515),(1260,9224412492627606724791),(1261,37782363340203724858834988),(1262,454892702644117542),(1263,15053052124237509918810),(1264,33853944789819433645621292),(1265,69827377856604),(1266,571992890495377446),(1268,1076477972109123721),(1269,463926291520200745),(1270,8855464076159572877366),(1271,74356059178275094828253334),(1272,140204578291884),(1273,68727664943149),(1274,85770296336469),(1275,250091091644622525645818544165),(1277,8412616117598292582454),(1278,563017029805252677),(1279,508967237542346769),(1280,47833118335026),(1281,846777897297813668),(1282,13429734148748914237484),(1283,508960089106333704),(1284,8449437548707872874653),(1285,68725651185684),(1286,508960089106333764),(1287,495452588020785190),(1288,9408965512754617892927),(1289,563009333559468052),(1290,33854018585804027250196524),(1291,106115557138606),(1292,103915996954781),(1293,8389361747),(1294,68725651447876),(1295,9408947493954839863391),(1296,2068966728402263082455494190874630),(1300,69825297104947),(1301,70126220757660545743331415),(1302,56630687965263),(1303,47833118335014),(1304,314473646348514927369418973228),(1305,30240126844950),(1306,972894631594008597),(1307,8560320698775009263749),(1308,47833453846550),(1309,1148524020133961863),(1310,563017031214735452),(1311,62870636653085369849487502),(1312,563005484932964393),(1313,8449599696438547423365),(1314,8117526774614707314738),(1315,9224480046622218576019),(1316,4868332964281059952614886513688712),(1317,35737819324454),(1319,9076811516241478590614),(1321,563012083211083824),(1322,69826572197929),(1323,70125667467947571225600133),(1324,972895731307806868),(1325,2555860939762476901350322098241609),(1327,13825794191),(1328,60480052420678),(1329,495452589698629654),(1330,572024230469492830),(1331,68725181227028),(1332,14362534021),(1333,77077544414117043620905126),(1334,8523409190731657134287),(1335,9076811514592278274246),(1336,69218862422772157221511304),(1337,972895730301067411),(1339,60480052568102),(1340,68727664713757),(1341,69827377668125),(1342,8412562077158187901096),(1343,9076694401758298259591),(1346,38387490413869084560539692),(1347,455617246613719975830416310335),(1349,752170964343382117),(1350,69827377684535),(1351,423386198426673174),(1352,67627347927110),(1353,563017030409355309),(1354,68727664943205),(1355,9076870067985174544455),(1356,1040457422299799716),(1357,563012082606833700),(1358,8523251547150365376687),(1359,463926292795432998),(1361,15053052120388346691657),(1362,1764713253186938012756388855562244),(1363,69827377684542),(1364,9408708773487305965734),(1365,846777897163235461),(1366,279804977871408416812916228142),(1367,3800452665382795665449),(1368,30225285519868054475153412),(1369,105014636109975),(1370,463918595878494230),(1371,9076843046387410083975),(1372,572025879736934494),(1373,572019281996005441),(1374,1022420481855627428),(1375,9408879935013768323241),(1377,8302021240249378193558),(1378,9408852906269715513494),(1379,97926681115946059326627910),(1380,508966136420106257),(1384,8449437547608159715461),(1386,9076626847213997645974),(1388,70126220906302428157116551),(1389,22542538678277),(1390,26391030702085),(1391,572019282331623472),(1392,1044961022799544357),(1393,75566055071188231870718099),(1394,56631627399206),(1395,76472675504764283819761758),(1396,69827377684545),(1397,131951059410985),(1398,68725987065885),(1400,72846304040972138493051015),(1401,6494006103054195196039),(1403,9335065929974743187604),(1405,508960089374457885),(1406,1753173),(1407,60480052314163),(1408,30226466255621554296102916),(1409,309519165997544756919897989124),(1410,125355601207437),(1412,69824827285557),(1413,77078282130749907755303060),(1414,3691421716),(1415,8523358240),(1416,72846082639502610793832584),(1417,1787980734951661572),(1418,76473450452711899523522708),(1419,508942496181780497),(1420,6789217068525546537093),(1421,17046364215),(1422,55528894382121),(1423,30528476340586927521865734),(1424,563012082606710825),(1425,846777897163571333),(1426,14315051745353585434628),(1427,16979255380),(1428,4624934140076169162931527503552660),(1429,1085494517682479270),(1430,3136320334185749331972),(1431,508960089106317320),(1432,508960090381459488),(1433,56826302738913760392159300),(1434,74356280566225577106915463),(1435,46733808017428),(1436,31131979875570177766735876),(1437,8560320698774204096645),(1438,91820294275113),(1439,106115355779217),(1440,572025878662610973),(1442,69825498669118),(1443,1837530776884428881),(1444,99516339626118),(1445,508967237811183693),(1446,1130522268155822230),(1447,495452590638030889),(1448,53332421550112),(1449,53332421115933),(1450,62126769381408),(1451,37480722248671019093557292),(1452,50583642480660),(1453,139101174472756),(1454,131400163139639),(1455,15053052124237375643680),(1456,53332421550148),(1457,572010485097168925),(1458,572010485097603104),(1459,70126220825214540153888823),(1461,9076811512392852299977),(1462,2028481149447986733830678185058374),(1463,508960089911697440),(1464,108312969576589),(1465,486445391383535689),(1466,463924642386993193),(1467,69826371133495),(1468,65289669037080275546341511),(1469,9335025395928627847325),(1470,9408812373322977894601),(1471,9335025395928628043977),(1472,15100526704),(1473,62870636635070971340005509),(1474,69822679752751),(1475,1139531116745236676),(1476,62871559003799854209179781),(1477,7932969250889076744342),(1478,8523595835),(1479,8523620411),(1480,572019282331623504),(1481,563012082607079492),(1482,69827377897573),(1483,53331683303456),(1484,15053106181727964635217),(1485,4624934147632914851794182187778205),(1486,990910129817329812),(1487,572017632728301606),(1488,4362461201),(1489,8389361723),(1490,9408965508355497582782),(1491,508963389318750249),(1492,69827176046639),(1493,69825296998447),(1494,7084396500551491420308),(1495,37480832969667857997201452),(1496,19344953156848290564997136),(1497,33852284393686771224117264),(1498,9076883578784056991945),(1499,33853465129440271045066768),(1500,33853243727977340482420752),(1501,1040453574143418569),(1502,314473646016437503046470606892),(1503,16949563708181030193928527322701692967),(1505,9076798001594171465878),(1506,4362412049),(1507,118209782145156),(1509,8456732768),(1510,68726255427661),(1511,1837521980522930254),(1512,463924641380319239),(1513,56631627227183),(1514,59380540940324),(1515,463924644064911433),(1516,21103786617748694219743315196033695776),(1519,30240126771219),(1520,30829600855720029130375172),(1521,59380540940356),(1522,27203708975707367282163756),(1523,463901001746030614),(1524,1139516820879220900),(1525,55531578957860),(1527,572019281995743270),(1528,69277554966592),(1529,454917444139106381),(1530,1071983720276877513),(1531,56631627014151),(1532,990910129817288852),(1533,71335183677961894102368397),(1534,572024229395554336),(1535,68727664844845),(1536,69823350923296),(1537,68726725320772),(1538,436892599463755784),(1540,4362559520),(1541,4169401049959085973511),(1542,68726255132717),(1543,9408884439714383716527),(1544,68725651152941),(1545,631425591586592153365460287678),(1546,1040449725718405270),(1547,69827377766462),(1548,70125667467947571359662214),(1549,8117535783463230546077),(1550,1031444175731146949),(1551,972895727079120967),(1552,436899745617936407),(1554,972895723387936791),(1555,69826370846779),(1556,623989487689483388551901184148),(1557,34156250045217882449068076),(1558,33853944789827131569438764),(1559,950363987329343654),(1560,27204004132632391682940934),(1561,5172633490890096238072543470485671),(1562,29140413947945),(1563,8389361755),(1564,1819489987478298665),(1566,9408947493957323702462),(1567,7969961829224622252167),(1568,314465183056012789434441646124),(1569,8523251547150365376551),(1570,72846340893919642727358599),(1571,959372835784401053),(1572,14905473675745324285998),(1573,70126220906306276918108296),(1574,463922444504588329),(1575,609133602681357536392912232594),(1576,65289853518002666210902024),(1577,563003286043754525),(1578,1824027674583752780),(1579,563012082606932016),(1580,121502545199136),(1581,213859374194732),(1583,9076798001593969721415),(1584,9076798001593969074199),(1585,9297978721614351212598),(1586,981902929958609095),(1587,4624854909797813294788254985568404),(1588,486444291670548557),(1589,69827176570927),(1590,968391031363379333),(1591,68726725247067),(1592,8560262142083443769477),(1593,972894630655205523),(1594,65289669010057028514799751),(1595,67103352950434537419497510),(1596,8191327264457543311495),(1597,66498484090639526938181777),(1598,7859141737249454276765),(1599,16980516928),(1601,436892599463739424),(1602,328789163828887559),(1603,563005485335814217),(1604,463926293332353097),(1605,53331616145440),(1606,98531513046213137300832328),(1607,277331515718200808123054522372),(1608,463906499438460975),(1609,69826371133505),(1610,9076820523440800456902),(1611,9261373541367915528358),(1612,463926291318824992),(1613,77077913394053208803508400),(1614,1040455223679312073),(1615,1148538315999994054),(1616,631423777164660361275428798502),(1617,1013431426489106636),(1618,123709890928846),(1619,8302007727800893161668),(1620,122608969900183),(1621,119859250946199),(1623,1148538315932745878),(1624,4685981958111478079561),(1625,69823350890528),(1626,3732416491514292774937048946237510),(1627,122607224676495),(1628,1035950524204638342),(1629,122601385640006),(1630,69822679785494),(1631,563005484933226569),(1632,68727060865092),(1633,563012082606973001),(1634,454910296508121096),(1635,130298906689604),(1636,69827377766429),(1637,508960090515644448),(1638,4990042280206309504225034221305990),(1639,508963389319012425),(1640,959367338091946117),(1641,463918595744276548),(1642,30225949719762040749342724),(1643,1139534415213011077),(1644,53332622934033),(1645,69825498578973),(1646,4685714520729613260947474187731089),(1647,572019281593180192),(1648,572019281593180189),(1649,9408965508355497320620),(1650,8892375604550803300525),(1651,69827377766485),(1652,508960090515800137),(1653,53332153073696),(1654,53332153073729),(1655,69826572460049),(1656,9076770979996407218326),(1657,609136019573626447386241253544),(1658,572019281391935567),(1659,1031445275377049801),(1660,8449622216635707965641),(1661,56628540219439),(1662,1035925232349929606),(1663,8449437547608159789189),(1664,7969961830873688367239),(1665,563003285842878496),(1666,563000535318634528),(1667,9224480049372071608498),(1668,990910679573217413),(1669,1139540463332327612),(1670,549493036112338997),(1671,2535548814156867580247910194921476),(1672,100065961238662),(1673,8117540287063193264261),(1674,35737819324438),(1675,1139511872942481555),(1677,8302025743298712903840),(1678,8781695141208057897161),(1679,69823350833169),(1680,1842034374364053553),(1681,46732935602205),(1682,8523368657784918950023),(1683,70126147096801536703266948),(1684,8449581680390569533588),(1685,9335178530960543547549),(1686,8707908163812835532964),(1687,9076770979996205965462),(1688,70126147164364877029589126),(1689,35738288988177),(1690,572025878461554743),(1691,9076798002144061571207),(1692,1080994217999245484),(1693,53330676531248),(1694,53330676473904),(1695,9335137996365948010660),(1696,4686035998007800373303),(1697,1139528917520589001),(1698,72846340893922941463986312),(1699,15101075580),(1700,67103352950408152362049634),(1701,62126769496081),(1702,68010268680581851062206621),(1703,572025879736934462),(1704,572025879736934455),(1706,35737349365777),(1707,8301958157414907936913),(1708,8449581680389965119635),(1709,1022421581367271574),(1710,572019281593229374),(1711,9408852908469007302810),(1712,74357129233564152391417988),(1713,8781695141207319584934),(1714,571992890495352854),(1715,680113367083835445),(1716,508967235931873297),(1717,1135039063399170237),(1718,5172623584951930333818784113606856),(1719,508967236401635369),(1720,8892362086054467592393),(1722,53330676531229),(1723,67405584369311056089612424),(1724,4990042282019735149658621567631494),(1726,6510092350),(1727,9076622340864584368191),(1728,9076798003793396162710),(1730,72846340934460285912645768),(1731,109407917236306),(1732,4362469405),(1734,7932955736241568268438),(1735,1139534415213011140),(1736,9408884439714182652111),(1737,139653010940109),(1738,8523358237),(1739,828762948898160788),(1740,30829748465705265861550086),(1741,9334881264245931032604),(1742,846777347407683732),(1743,1031424932129874068),(1744,65289853509024612403519621),(1745,423386197419933718),(1747,1144046262788145329),(1748,10847144912193109417993),(1749,8523251547150365376678),(1750,139103053717710),(1751,309519165997378108338374590470),(1752,1837528577726980174),(1753,9408924972660920205478),(1754,38386715538020300621275180),(1755,1783494178089844780),(1756,59927746158624),(1757,1040457421293019305),(1758,1842018980395655174),(1759,68725986992196),(1761,423386197889835030),(1762,309521885564075998830773026822),(1763,53332622778385),(1765,16617114660564635238629881849370001412),(1766,563000534513369133),(1767,131957436235919),(1768,1139529467276009619),(1771,70126147164368727669645445),(1772,4362584093),(1773,563003286044024861),(1774,70124486754712069675851909),(1775,53332622876701),(1776,69825498619933),(1777,47832447229990),(1779,1031442526463664276),(1780,62128917061649),(1782,463922444504735795),(1783,631423777755100336306609701014),(1784,572025879535558743),(1785,1148550411634647175),(1786,125347882672165),(1787,131399223705680),(1788,8449599694789079015572),(1789,76171182117838041390915780),(1790,454892702778163205),(1791,37480722217145822104633372),(1793,15905824860),(1794,571985728915503451014106456151),(1795,1139534415213011092),(1796,972894631594336349),(1797,81917307691044),(1798,572010484829044787),(1801,495452590436966473),(1802,495452590638293065),(1803,9408965501757622247605),(1805,508962288800735305),(1806,66498779337646440900501652),(1807,66498779337646440900370566),(1808,3959857172),(1809,15053106167432971141196),(1810,454917440850173957),(1811,47832447107091),(1812,563017029335531597),(1813,51683154124822),(1814,1918587496001439842308),(1816,10469515297),(1817,563003284634443793),(1818,508960090045882400),(1819,3984951635166512840726),(1820,9408884439712303341743),(1821,563012082741321764),(1822,8523538487),(1823,563012083076866084),(1824,4686036006804967432272),(1825,572019281996005431),(1826,563003286044188752),(1827,6510092343),(1829,62127776063527),(1830,307043285955912527111399260236),(1831,999917878961823879),(1832,999917878961578119),(1833,1022438075987558469),(1834,454917443333464069),(1835,4612240023311276949550),(1836,572017630178107414),(1837,14315123807345938309124),(1838,38386900045993434027507756),(1839,1013429776953213073),(1840,123709689569425),(1841,1022438075987951764),(1842,53332622811168),(1844,30829305680793252013326340),(1845,37783101318063511000432669),(1846,8523620417),(1847,463924642588180487),(1850,1071983720276615337),(1851,27203967239144242988359686),(1852,3099179116718851145732),(1853,2656412220204165152772),(1854,30225101070441715888963590),(1855,9408924972109151125670),(1856,508967237542551600),(1857,1040457421293019176),(1858,6936804533563036868742),(1859,495452587550908438),(1860,1148524020670062645),(1861,999917878961954963),(1862,117657878831238),(1863,66801121450496542247518344),(1864,65289853518034010883276933),(1865,29017651170518961356374044),(1866,572024230469533775),(1867,572013783632502857),(1868,8560320682276428357652),(1869,55528894382125),(1870,846777347407683748),(1871,74357498236005668642668679),(1872,1040457422433755271),(1873,1918587497101152796676),(1874,140202699579596),(1875,810733704968315012),(1876,68725181423645),(1877,8523355139278918459429),(1878,51682885427219),(1879,563003286044188737),(1880,212949263467218826628199448582),(1881,66498890031625530464845957),(1882,9076870067985173766183),(1883,9076870068535266394151),(1884,563003285440184340),(1885,963883583378350217),(1886,463918595274448951),(1887,30830929165428868883472390),(1888,463904850171043881),(1889,463901001410486280),(1890,53332488618001),(1891,314474553411819013518439956524),(1892,69825498677328),(1893,27203708975713964821717033),(1895,549493036447842323),(1896,122604070346807),(1897,508963389520404559),(1898,463926289976598566),(1900,5071152112789361040432389019574406),(1901,572008833883758630),(1902,427876053151957025),(1903,436891499951816733),(1904,508960090515644481),(1905,51133398310982),(1906,6571810230749138735093132105924657),(1907,139100301344855),(1908,31131795439656287464644612),(1909,3800484189480675614761),(1910,32946770778245046251143196),(1911,463926293466570784),(1912,68726725238869),(1913,1112492474403037348),(1914,1035941177416278183),(1915,1008892084880941089),(1916,4612194981816908029993),(1917,8523849836),(1918,1144000075715584033),(1919,2576175538225075449395465706487852),(1920,572010485164728400),(1921,88859811120687052333850660),(1922,34156176249234388490338350),(1923,1035941177416278159),(1924,8302034750498370273430),(1925,4612194985665198825513),(1926,563005485268770889),(1927,3959857188),(1928,572024229798355023),(1929,65289853238766846809251877),(1930,1819489987478233120),(1931,572010483352526877),(1932,37936372719621),(1933,454917444138770437),(1934,28715308972093318854197292),(1935,3726683708984293662752),(1936,69826370871355),(1938,549493036112338963),(1940,14646962515047495122948),(1941,1787975784867209222),(1942,62126769553449),(1943,495452588758982663),(1944,563009333156831302),(1945,8389492795),(1946,508966138030661649),(1948,4685981958111276490793),(1949,4612194981816908292169),(1950,62126769553453),(1951,62129789599789),(1952,549473243359518746),(1954,30829748429675369062522886),(1955,4685981958108659130390),(1956,563017031214809165),(1957,52232104517700),(1958,1819524072808636460),(1959,572019281995808830),(1960,50583239294995),(1961,53332488618047),(1962,29140078370836),(1963,6375874583),(1964,4362584081),(1966,67627347927078),(1967,572019281996005414),(1968,1035942826683719814),(1969,309514329703916443748513726508),(1970,68725651447828),(1971,53332152950839),(1972,53332488618063),(1973,51682885427238),(1974,56630687752199),(1975,56631426015279),(1976,609133602644441523650286469254),(1977,292768064330965033),(1978,240187571441019951737509085201),(1979,55529028624425),(1980,69826370822199),(1981,53332018634781),(1982,563012081533165641),(1983,572019281996030007),(1984,68726725288027),(1986,572013781216305193),(1987,572025879736918108),(1988,98966516703367),(1989,454889953395015685),(1990,563012082606710829),(1991,4169401060405856100425),(1992,74357239914028594649227399),(1994,572025877991931983),(1995,549493036112371731),(1996,37480242601799905253621788),(1998,8389353557),(1999,67625804152854),(2003,55315034761450421757214855),(2004,70125261608051102956265608),(2005,76473265944723366846775390),(2007,2535578529251835695787277539459116),(2008,563003284903239712),(2009,62129655373895),(2010,4706086069875033720009534223843460),(2012,508942494772543524),(2013,68727060865075),(2014,88255274414892394825711620),(2016,508966136890007569),(2017,121510330744989),(2018,55528894308372),(2019,9335137994714801275044),(2020,1751948085346484228),(2021,53332488618013),(2022,8560329707622524969126),(2023,6936696433976968110220),(2024,17114603632),(2025,465521675725580317569332691084),(2026,70126220870269782511984775),(2027,68727060791341),(2029,9076811514592278274198),(2030,490917101146767368),(2031,8080646798916378140820),(2032,572019281391763503),(2033,990910679572979859),(2034,29140346839060),(2035,98417364869254),(2036,1135030266232430748),(2037,2576175538829833489089161882615852),(2038,9408695262138332397718),(2039,1783487578738401321),(2040,13429788191944442880044),(2041,1783494178157273166),(2043,572019281996062765),(2044,508966136889843753),(2046,77077913371533560258347208),(2047,69827377872951),(2048,58337533705856942135672968),(2049,217707664891948),(2050,1148524020133707828),(2051,572024230267854903),(2053,119989577323913041765015622),(2054,563012082741321796),(2055,549473243359535130),(2056,4686022487208381456452),(2057,807167736395659413863899660294),(2058,98531217821736868141146180),(2059,572010485164662857),(2060,918838238302544004),(2061,968375087236694163),(2062,69218862422775455957721223),(2063,8449599694788474675347),(2064,29319956358351318570876972),(2065,117108525670534),(2066,1013431426824708302),(2067,123710025162956),(2068,122106193677446371126640672),(2069,8449599695888791535749),(2070,4685981958109330333734),(2072,8523364153085176357047),(2073,83022926913668),(2074,77077802650515278864507046),(2075,309519165776192822588979085341),(2076,57733181584613656612864136),(2077,2292127711867563191954186176897030),(2078,563012079385419817),(2080,15905841277),(2082,16175079488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25320a1c1431265 0x1932292c48d0916 0x5dc11646579cc6 0x34aa0bbcd5b1312) (w 0xb340bb434b8696 0x61467541778622 0x97c33146698992 0x118c217466d84ae)) (q (w 0x74c81644638862 0x1aee2de8d128cef 0x1afe163831b1631 0x319236ec1d31229) (w 0x16bc67c46f39a9a 0x3244089475b8a0a 0x1d761e98fa88227 0x31c23b7c1a30f71))) (q (q (w 0x2a1c12c477789ba 0x5d212cc3f30baa 0x147c28d84f909f6 0x1e26163899a8f0f) (w 0x11323c5c5c71835 0x3c6c59647a58816 0x163c2d08bb68f67 0x1c5c64387b28f8b)) (q (w 0x20c63538efa8f67 0x3b1241ec5d50679 0x2bc38248458992 0x2cf433740af8c12) (w 0x218e33d862d1532 0x3552440c41d14dd 0x1fbc5924895852e 0x226e7d9853a912f)))) (q (q (q (w 0x2d1a46ac3b71535 0x301249dc6991f02 0x28e417e494987da 0xf7e1ef853092af) (w 0x26aa4aec9db0ec5 0x25863968d270046 0x1e324bfc4b50c1d 0x259a4c4c6f113e2)) (q (w 0x13ec07949919e42 0x13d465d878c81e7 0x27c44ec49998e52 0x19ac3c6499b845a) (w 0x1d443d4466b8ab2 0x9547ae8762936f 0x32641d286ad049e 0x3024682896706e6))) (q (q (w 0x115a4ecc8191086 0x3dc30849e7945a 0x198a4fcc59f01ef 0x19b41d2824f04aa) (w 0x182423387628cc7 0x141c6fc4a238b36 0x13a40398a70944b 0x28e604280ba944f)) (q (w 0x1c5c17f8c610cc1 0x1ed2526c71b09ea 0x130c7644a5186da 0x1d2c1bd900e94bb) (w 0x29c63508ff886f7 0x182214cc0a50531 0x27e253ac4b90ba6 0x325468e49f9831a))))) (q (q (q (q (w 0x1bce2af86f29503 0x1bfc38282331761 0x12a62548f069507 0x21a246fc8df1211) (w 0x11a44fe4a17942e 0x2a1e00c887c93fb 0x2a261de8f9108bd 0x3392550c01d112d)) (q (w 0x217a560c62d0cf2 0x166446b41dd83ba 0x10342af8a8090bf 0x11c461648d78e76) (w 0x24243bd849712ce 0x259c1428c2c9503 0x2b362618e449597 0x2992567cd25001d))) (q (q (w 0x2c2c43446558caa 0x263e160898e95a7 0x382a49ac0ff1269 0x288c6da4ad7833a) (w 0x2bbe3a1858d1212 0x98a57acdb117c5 0x4cc4a94af9970a 0x2902099c7570bee)) (q (w 0x11ac6474b078b0e 0x373411b876b0c72 0x282c38980f10a32 0x11ae15c85970c7e) (w 0x32f231fcc970f19 0x17dc6c04b0b821a 0x102c2224b198e6e 0xe2c4f8833e964b)))) (q (q (q (w 0x167c21b4b3d845a 0xc6618c8868886f 0x111a5a1c2bd1d9d 0x111a02bc0570092) (w 0x17c42584b6980aa 0x3aa44384b85880e 0xc325d8c87d10ca 0x25625e0c049008e)) (q (w 0x3f6c6324bc98d8a 0x1cfc2af811d14e6 0x2f767e9815497b7 0xb725f6cc4710d1) (w 0x259a602cefb046a 0x21c2603c37d070a 0x21946238c2399ce 0x221261dccc910d2))) (q (q (w 0x21f2623c5970b3e 0x161c6fc4c3b9876 0x158c61d887498bb 0x31863cb887e9877) (w 0x21ec3ce887b1876 0x320663285589877 0x236a647c021001d 0x166c77f48d391a6)) (q (w 0x325625084ec91b7 0x1d9264bcc0f1335 0x11e464a4cad8e2a 0x344c322800e88f3) (w 0x32b665682d8992b 0x2a724bdcb0712f5 0x2f1c5674a9d872a 0x2c1e34c8e3e959f)))))) (q (q (q (q (q (w 0x57265dc57d02a9 0x1743d94ce59432 0x9fa3d9c3bf0866 0x3422518ca3107da) (w 0x17fc4b34cf99f86 0xb2c07d82ec9a0b 0x34962e68e2a9a33 0xf7a3efc6990fbd)) (q (w 0x15021efc45f1f86 0x11321fac11b07ea 0x11ce22584f108e6 0x1eda168c24f05a1) (w 0x3a6c17b811b0036 0xbfc71382d705b2 0x33a08dc2b913a6 0x263c18040cf93e6))) (q (q (w 0x2ccc43442f785fa 0x2cce2828fde931f 0x1a646018f13160d 0x35561b88f729aa7) (w 0x1d9256ccab715b1 0x14c23949cb9396 0x162c3b34473808e 0x35ee64f845e9ae7)) (q (w 0x1d926c1c7ef1cb5 0x145c3b541418282 0x19126c5cc0305b2 0x3eec6c54da58b7a) (w 0x13743d24d8b8d32 0x27b45f147a588be 0x29424f6c8ad1156 0x3b642954a5186ce)))) (q (q (q (w 0x21a23a9c7530b66 0x3074294434f869e 0x1a6434f8ac69b63 0x17142ae84ae9b83) (w 0x3d4c0b4892c895f 0x2c8c4344dc98c22 0x374e394852c9647 0x358a686c4fd1a19)) (q (w 0x25544344dd58cfe 0x1a743f2863c92ab 0x1b3c5d587048d3b 0x2d40258f608fcb) (w 0x12a62548083147e 0x11ec7488671001d 0x11c7474bab8a06 0x33c41e88bab0a52))) (q (q (w 0x15745be873708be 0x2eae2ae8c9f0a06 0x21a24b8c97110d1 0x17dc6b64de58202) (w 0xb2c4344d6d88ba 0xbd45f282d88597 0x2f961d083a704a2 0x5026f5c58b0c19)) (q (w 0x4046724e018e36 0x1b3c5d487048203 0x22160c0888499cb 0xcaa705c23515bd) (w 0x36e41d387650462 0x1604066853e8657 0x10ac3d8866d2076 0x1a8c7a48a530852))))) (q (q (q (q (w 0x1b3c5d4847119ca 0x17c02e849b0e86 0x1fca066c49b0c2a 0xcf42148a711626) (w 0x33427e85df0a76 0xd6443440cd80be 0x6c60d8886886b3 0x21a2173c2e710d1)) (q (w 0xc5443442eb85d6 0xba61748868862b 0x21a21a6c34d10d1 0xbbc43442ed85da) (w 0x10a6483886885df 0x21a2082c2d30209 0x3ec43440fd81fa 0x40e081886881f7))) (q (q (w 0x21a218fc31f10d1 0xc6c43441b7836e 0xb1e16388688637 0x21a2164c2c910d1) (w 0x6e44344347868e 0x6f60de88688373 0xc8a0e0c1c110d1 0xb4c0e1432385a6)) (q (w 0x71e16981c68387 0x21a2172c2e510d1 0xd6c434435d86ba 0x10ae4c3886886b7) (w 0x21a229fca0310d1 0xb4c06e45df9432 0x241e555886881bb 0x21a24c3c9bf10d1)))) (q (q (q (w 0x2b4443449bf95aa 0x286655e88689407 0x21a2529cb7b10d1 0x2e2c4344a7d94fa) (w 0x2af65f488689557 0x21a2568cc1b10d1 0x2e6c4344ad5975a 0x24de49b886896f7)) (q (w 0x21a25c5cc7d10d1 0x2ca4434497d92fa 0x2e6e63388689653 0x21a2504ca0910d1) (w 0x37744344bad99fe 0x306e1698d2697d3 0x21a2633cc6d10d1 0x365c4344c6d9b3e))) (q (q (w 0x33fe70f886898fb 0x422693cd9d10d1 0x3344434410985a6 0x365e742886899a3) (w 0x21a26cece9d10d1 0x1da44344d9f9de6 0x164616985908ed3 0x21a20cbc19710d1)) (q (w 0x31c434417182e2 0x1d363a68868818f 0x21a24afc95f10d1 0x714434496b92d6) (w 0x345e68b8868838b 0x21a259dcb3b10d1 0xb4c0754d9b9b36 0x105e20b886881d7))))))) (q (q (q (q (q (q (w 0x21a26dcc2d31dcd 0xd7c43444ad895a 0x2fee1698bfa86bf 0x21a26eec2d31d4d) (w 0xb4c1b04e0f9fc6 0x384670b886886c3 0x21a21a8c35110d1 0x31cc4344e179f4e)) (q (w 0x25b64b6886898e7 0x21a251dca3b10d1 0xb8443442e385c6 0x34c6698886885c3) (w 0x21a202cc2d300b1 0xb4c7c44b499692 0x18ce31988689c33 0x922013c02710d1))) (q (q (w 0x1884434424985a6 0x23e04788688c43 0x21a23c4c78910d1 0xb4c4b0478b8f16) (w 0x1afe35f886892c3 0x3ed268ccd1910d1 0x2b0443442d385a6 0x40608088689583)) (q (w 0xf261e489931bf9 0xe441618bf313ed 0x1b3c366877d0e22 0x1b1c64648698efe) (w 0x1f8406749938c52 0x1d0c34c8e951de2 0x17ac2f18c068fc3 0x301e78c8b0293ef)))) (q (q (q (w 0x1edc1bc837f0fe9 0x3c448682dc991b 0xffe37a83fe921b 0x37f61038eb50861) (w 0x185270fc7170cbd 0x178c2f5837d070a 0x1cd44db878c8c2b 0x1cb461984f0936f)) (q (w 0x364437289850e4e 0x21ea4c2c4130bf2 0x21da619c8771982 0x15846ac8e27972a) (w 0x21ec006885310fa 0xb24399485390fe 0xf143ef4e2b8eb2 0x1a6477889db12ce))) (q (q (w 0x38be3a684168fbf 0xbb2625c55f1895 0x2f21a3c2c9068e 0x177c0ca826504de) (w 0x156c2818db09c7f 0x34c43968d289b63 0x1114227804b12fa 0x1b7c1a54e4598e6)) (q (w 0x358236fc72b059a 0x140c66b8af701a2 0x156c11d85f30e6e 0x1e343338c7095ef) (w 0x15447278ab3001e 0x1cec2a7850b0e52 0x6a471d4667881a 0x140c2ae8b7c9567))))) (q (q (q (q (w 0x3586281836298e3 0x140c61f8d09001d 0x35845ed4e3b8abe 0x32cc45e4e3b9c76) (w 0x189447b87a102f6 0x17b42af84e50f2a 0x22f671d8c9d115a 0x1dac0d584690795)) (q (w 0x202c34c82d71982 0x3e3479982570fea 0x23cc34c892d05fe 0x43415c88f5117a) (w 0x29bc6c08cff0ea6 0x14442af84231512 0x17b467b88eb0a06 0x95e71d8c9d115a))) (q (q (w 0x11c431d85eb1e09 0x1c5438c82bf1452 0xe0c47588f305fa 0xc840828a7c8797) (w 0x1e840a58923029a 0xf2c2728b110c4a 0x39442078551021a 0x23dc1db8ed901a6)) (q (w 0x3424294852b0b0a 0x22b412b871f0e6e 0x157c2b58c9d0bda 0x34e71d8cf70a06) (w 0x1b1472c8959078d 0x3c0268b850706 0x3acc456852b01a2 0x29b420388f7021a)))) (q (q (q (w 0x157c638855709a6 0x117a0a5ce3b0a06 0x111a069c14b01a6 0xd8c069414ba066) (w 0x31d467840d38a06 0x293c0688120829b 0x155c76c845e84af 0x157c38f8d091bba)) (q (w 0xb9a1b1cd610a06 0x1c3405c901916e2 0x2c44622804d0642 0x103c72887250aa2) (w 0x1e84272855f1512 0x1e840cc800f0173 0x358471d84e50c4a 0x140c2948c670b96))) (q (q (w 0x264a1e3c55f1c1e 0x2f8c34d87f11022 0x134e2f585e30797 0x134c2b5d00d11f9) (w 0x23c46a888ee8c77 0x14cc3cf887b0c76 0x1b1c72c463b8846 0x1c3647888bb11da)) (q (w 0x17ac2f183cb10f5 0x14cc31d870d10fe 0x103c2a8810d0846 0xf2e2e5855f001e) (w 0x22ba31dc9ed1161 0xf2c45988ab09a6 0xedc1e3800f0c86 0x14cc63385291c1e)))))) (q (q (q (q (q (w 0x33dc281855f0846 0x95a1e3c0d31c76 0x172c1e38e1906c6 0x31942aa42579c76) (w 0x157c54481211fb6 0x155c561845e878f 0x6621e5c40f0abe 0x139431287a10172)) (q (w 0x14a46848d611c76 0x15aa05cc55f0a06 0x242c477470d9c86 0x194c31d870d11e2) (w 0x22c231dc3b710f6 0x1c3655c877f0706 0xcd469c87730c75 0x21fa09bc1370452))) (q (q (w 0x6643cf887b0e1a 0x1bbc113826b106e 0x137468d8b850d8a 0x2e409b858508be) (w 0xf2c2a68047009a 0x34242948105001e 0x157c1e3871f0e6e 0x194c71d8cf70a06)) (q (w 0x2e612b8d6101a6 0x117c2f683631b01 0x3470780d10aae 0x2e605c8d610abe) (w 0x4344358cbd10fd 0x1cdc6b083cb01a7 0x3c71d80b912e2 0x2e407c855f1a26)))) (q (q (q (w 0x140c05c80f9078e 0x157c2958d611c76 0x1d0c76340b98a06 0x666499887c826f) (w 0x66444789011185 0x161c2de8c710f42 0x16ec2dc85af08be 0x24cc45842578172)) (q (w 0x16ec2c382571166 0x16bc22f8c7117b6 0x23ca12bc0b90b72 0x23d447b88eb1f0e) (w 0xe0c2698994866b 0x15ac47d436391f2 0x403445843c791e2 0x214a1e5c8ab115e))) (q (q (w 0x31c42ab80d104ae 0x2e42dc85af08be 0x111c7288c8e84af 0x140c1eb8d2909a7) (w 0x134e29384d28a9b 0x21ea2b5cfff11dd 0x15ac1b18be30d32 0x108c29983cb078e)) (q (w 0x14b41db854d18e2 0x2e1436283350a06 0x14b41ec800f009a 0x2dac39f854d09a6) (w 0x31c42ab85f114da 0x157c22f84dd18ca 0x16bc2dd85870a06 0xcd612b80b90b72))))) (q (q (q (q (w 0x1345c283831791 0x134c29683d9001e 0x16ec47a88f7115a 0xcd427282570172) (w 0x17c4536855718e2 0x2dac39f855f080e 0x2d3c44c43638a06 0x19721e3c56b1ffe)) (q (w 0x2a4c1be83851d62 0x22c4314874312b2 0x108c43f83c71156 0x48401a80471622) (w 0x2e42dd85870a66 0x35c4638848704ae 0x157c2038557066a 0xd8c2818b6b0e7e))) (q (q (w 0x1364026812086c7 0x155c12b83630d8a 0x1cfc19a84070be2 0x16e422f850316d6) (w 0x150205cc0b90b5e 0x234212bcda30c82 0x1c645ba43359c7a 0x36d44ac436385f6)) (q (w 0x80c1198efa878f 0x3f6c60e43cb833e 0x140c2ad8d8f1a5e 0x134e3768bf4880f) (w 0x13661f5865b18ed 0x28fa1b1c1d306c5 0x156204dc4b30136 0xbf2296c5550c26)))) (q (q (q (w 0xbfa2a6c15f02c2 0x3f722abc1d1022a 0x17c7c5456b833e 0x1ad434286488b73) (w 0x11bc356461387a6 0x1a143e7844e8c77 0x1bbe528874e8c83 0x1c360788d7d138e)) (q (w 0x165c50584cb1b7d 0x96c12f89d28997 0x1d1c34c8ab084bf 0x1c7e3b38dcd0ed6) (w 0x18ea392c3cf165d 0x8847878f33034a 0x1d3e0e98de28c77 0x215223ac4750b91))) (q (q (w 0x67c0d18719174e 0x2c23e7c2dd05b2 0x167c50540b18502 0x214e26b8b78906f) (w 0x223e43a885d0c21 0x111425984e509d2 0x13962c3868507ae 0x253c45888371105)) (q (w 0x38c7f38d070e7a 0x1724282857b1a52 0x108454c850f033a 0x139429980191fd2) (w 0x38c41b44e58c02 0x350c5c3845e8a1f 0x143c43e8d7107ae 0x13944398de710ca)))))))) (q (q (q (q (q (q (q (w 0x143e2dd88d289cb 0x34a22bdc4e510e9 0xf5c038802112c2 0x22660718e989107) (w 0x220c0078d5910fa 0xf5c287857b10b2 0x21d2287c4e50d0a 0x1396272850f0172)) (q (w 0x1ac30988590b91 0x34a458a82d30e5a 0x13940048e1900b2 0x41202cc68507ae) (w 0x14c439685071bae 0x1a141eb80590a52 0x1ac6a2845e80b3 0x141460d800f0c26))) (q (q (w 0x14a452186450e5a 0xb4e02c868507ae 0x306c00784d52039 0x1a141eb850708be) (w 0x117c26a8b2489cb 0x13944508d2889ab 0xb4c2e285b509aa 0x143e1eb868500b2)) (q (w 0x16d428788830c81 0x1a141eb805905a6 0x135459d800e80b3 0x268c6948b330e5a) (w 0x16463986851bca 0x31cc00742d387ae 0x15c2287c3d700b2 0x24da26ac4d509be)))) (q (q (q (w 0x143a26fcb3b0e5a 0x16426f83d709aa 0x12cc44744d58d0a 0x13a42c3875b05a6) (w 0x1a1426f800f0ae2 0xf5c02c852918e6 0x216a02cc4d50a0a 0x135627482d3830a)) (q (w 0x12cc26a8ceb10e5 0x317226ac0590aba 0x3a6426fc23701c6 0x137c16e450f87ae) (w 0x158426a887489bf 0x11c18b44d580b2 0x2cd22b8c4490092 0xb2c399457b80aa))) (q (q (w 0x1adc0de86508c83 0x1642b08874837b 0x1642ae88728c8b 0x220e208844890b3) (w 0x30f2447ce3d10b1 0x3d9c43648ab8e42 0x22ce42c86450f2e 0x21fa45ec5871cc5)) (q (w 0x1392447c88f1166 0x380c32844e58a0a 0xf5c26f819d1167 0x21f429085870d0a) (w 0x1642ae88730032 0x1e141918cf289bf 0x223c43545218f2e 0x2346736887e9187))))) (q (q (q (q (w 0x19142c383cd10e5 0x30ec43680590aba 0x223c43586f509be 0x32e437088aa89bf) (w 0x1cbc2908238911f 0x26435b86490ca2 0x1a141eb8227039a 0x266461873909aa)) (q (w 0x11220e6c57b0ae1 0x784035827900a2 0x8b40e186e30542 0x73439782cd1356) (w 0x1ce426a868507ae 0x14646180991316 0x5dc1058fe7062d 0x2644c587390386))) (q (q (w 0x15740288e8d1186 0x223c210417780b2 0x83c3cb83228417 0x356c18b820b0892) (w 0x3a340bb89ab0e5e 0x157434283d700a2 0x262c39c84d500b2 0x1122028c8c30132)) (q (w 0xb401089ab0416 0x1a141eb80510012 0x262c26a80590aba 0x325a028c8c30132) (w 0x1a1404c80510c5a 0x14602c85231186 0x26643e8c5310c9 0xfac0bbce0d05b5)))) (q (q (q (w 0x217404c420b90e6 0x21cc2ea820b144e 0x1642ae80e301f2 0x14443f86b3033a) (w 0x192435b81c30c8a 0x1a144d5802d07ae 0x1a144d5802d001e 0x5dc28788dc8133)) (q (w 0x264035844907d6 0x21fc35986b70386 0x26ac324819d005a 0x191426a868507ae) (w 0x1574028852301c6 0xa240e1409980b2 0x1b141b2810d0472 0x17543bc877d1256))) (q (q (w 0x1a1416d871510b2 0x26407188c309aa 0x14443f802d033a 0xd940e6402d8c8a) (w 0x219407c877d001e 0x1cbc39080e3106e 0x230c26a86850e86 0xb47e3887d0132)) (q (w 0x157443985d507ae 0x14443f864500b2 0x26641b886480a3 0x191443e805101fe) (w 0xf5c0168fc701c6 0x273477d88dc805b 0x32e42538ce310fe 0x24011844907d6)))))) (q (q (q (q (q (w 0x1a5c35986b7176a 0x1ca427a81fb09ca 0x26ac32486130e46 0xf5c0168e631bf2) (w 0x135402c855d0d0a 0xb646184df0c8a 0x11425886c5066d 0x262c224887f0216)) (q (w 0x3c0e6840b06ca 0x1c8c28381fb0d66 0x37e432486131676 0x137c26a85611cc6) (w 0xb1c1eb8685037a 0x1642ae88c3005a 0x19241728d0a80a3 0x1a141eb86b31f8e))) (q (q (w 0x5de028802d09be 0xd944c588df10fd 0x1924820887e8417 0x25f2107c7210e72) (w 0x1354105820f039a 0xb1c1eb8685037a 0xb432280510aba 0x5dc43e80591186)) (q (w 0x1460348852805b 0xc3202cc5d51571 0x2aaa0bbc2e30632 0x3ec00741bd978e) (w 0x2a42105cde718ce 0x83e3b587670dee 0x1b241fc8a610a75 0xec3dc42398ba6)))) (q (q (q (w 0x12ec25c829a84f3 0x316c12887f912ce 0xe847328deb1812 0x61c676832b074e) (w 0x173c6f542898bae 0xb6e12f877a8543 0x376a172c5c518f5 0x1d1430889f90916)) (q (w 0x26b219bc59f0ece 0x102e2e383570326 0x103c63285f70ea5 0x1c02210cb7f1756) (w 0xa3e14782d7046a 0x30da25dc04303b5 0x3f8226ac96713b6 0x3f40ae44df86ea))) (q (q (w 0x137433344e580fe 0x143e64e85f30abe 0x1bfa290c4c30dfd 0x13ec7924523896e) (w 0x15c6408901489f7 0x1b1c6728e4b1eb9 0x278424b8f208c27 0xddc19d4645985a)) (q (w 0x178c2f584568ccf 0x2ea41278f5c8d6f 0x17440c389d8849f 0x1c8601a87868dc7) (w 0x1cfc285811d0ab1 0x274c01f892c8ea7 0xae46e6870c906f 0x3cac3c3470d9416))))) (q (q (q (q (w 0x36fc31c823690a7 0x2f6231cc5970ed6 0x3a543ef48598d8e 0x1d0c4f98f33065a) (w 0x1fc42b847df8d32 0x3d2c03d80628ae3 0x3cac3d7881d0f7e 0x1a6c5b08b3701d2)) (q (w 0x1ee261842d0076 0x1dca1e4c0f10791 0x1efe3a08711198e 0x13e428a8a1b175d) (w 0x1c742b78bae911f 0xb5444785190c6a 0x331216ac235166e 0x3d2c67a4405880a))) (q (q (w 0x223e00c87ba8adf 0x12c2461c59110e1 0x10c66248d38d8a 0x30c51040398072) (w 0x2ad246ec2b9000a 0x44e08982f909fe 0x24ba17cc2b908d9 0xe0416d48df86f2)) (q (w 0x23ae417886c85b7 0x2b4c283862f1c21 0x79c4be800f18da 0x1ce41638417061e) (w 0x1d3418748ed99a2 0xc3a477c2c70e72 0x11c0d88d9d2072 0x1ce447683131316)))) (q (q (q (w 0x3972476c1e7058e 0x2ae47a48f2106ea 0x1d0c4f986c71a9e 0x23d64e7887c91e7) (w 0x402a47ec6451779 0x1262491c81d176e 0x126629286d10bca 0x14cc44788f510fd)) (q (w 0x223e52a886c8a4b 0x90c149812b10d9 0x180c302877312c6 0x1ca427a851b0b0e) (w 0x23d639f85cb0ab2 0x23d42798fb91281 0x1cfc16383110ebe 0x14fc0ce87890392))) (q (q (w 0x3ee443644f390e2 0x72427988750f3e 0x13ce29f819d0f12 0x1ca46fc8ce110dd) (w 0xd143ce877310f6 0x21d42ee818118b2 0xebc0ac48f58f3e 0x21942e385b7027a)) (q (w 0xe3c43f838911ea 0x4ac35e838d068a 0x192c21f85549257 0x90423f8cab18ca) (w 0x8fc0ae81590056 0x1dcc1d787270e52 0x7da11fc6bd0b6e 0x92c39981b50c5a))))))) (q (q (q (q (q (q (w 0x34167850b2036 0x54639f813d02a2 0x5540418cd910b5 0xeac1d683af02a2) (w 0x1e7c43a85dd0eda 0x1af42db838f10fe 0x1eec39f823f0b0e 0xe24095838d068a)) (q (w 0x5446ef886482a3 0x1e7c43a85dd10e2 0x332a0a8c38f10fe 0x21ec0ae808305a6) (w 0x37e43ce83af10de 0x24ac43285070b8e 0xe341a2815111ea 0x21fc3cf88750bba))) (q (q (w 0x54609586bd071e 0x56c67b869317f5 0x1c9c4398969048a 0x1b7c00c800f027a) (w 0x3fc2e380f91a56 0x15d4125413d8b6e 0x25943b9858702a6 0xebc3ce813d10e2)) (q (w 0xe241b283ab075a 0x21d42ee838d068a 0xb8c1c7887f0f3e 0x544071812b0d7a) (w 0x153c44f8ddc827b 0x2e1c6d68c651a5e 0x15746a183d719ee 0x21cc437873f0a06)))) (q (q (q (w 0x1e7443d801919c2 0x54409e88650212 0x21d41c7887f05c6 0x8452c41098f3e) (w 0x127c1ec8447027b 0x3194697854f178e 0x2194670886f0aba 0x171c2e185b31b5a)) (q (w 0x21cc281873f10f6 0x2a2c43c41518032 0x342400790312036 0x140c2ae8c3f0a52) (w 0x16b41dd87be82a7 0x2d146ae877d0c12 0x54c43784c319c2 0x144400c887302a2))) (q (q (w 0x54643d85dd0ebe 0xb0c434819d1579 0x5444388b8f168a 0xd941d5879d10f6) (w 0x21d42ee838d068a 0x21dc1c7887f0f3e 0x305c43a41098212 0x1e846a7887a82a3)) (q (w 0x1e845ca887a82a7 0x21dc60b8875047f 0xe3c43f836510fa 0x305c43f42418212) (w 0x329c1f18bc6868b 0x140c2ad8a6d149e 0x24242e585e910e6 0xd1443a873d10fe))))) (q (q (q (q (w 0xd140a98878868b 0xd94084887d0482 0x21f20a9c38f10fe 0xd940a9887f02a2) (w 0x308c0a8c109071e 0xe3c43f810910fa 0x21c4566886e82a7 0x1b1c5fa88788483)) (q (w 0x1d0c43d877b0d8a 0x1bd42b1434590fa 0x21d21a2c7bb068a 0xe360a983898f42) (w 0x405438e85130ecd 0x1bdc41088130576 0x33c40c881d12ce 0x3df46a784710ef6))) (q (q (w 0x21ec48485eb0bc6 0x1d0c1178003071a 0x21bc318887d10e2 0xb8c0a98875068a) (w 0xe3c43f810902a2 0x1f82067c3650256 0x54e34c89e30b42 0x21d211fc23f10ed)) (q (w 0x21c4067823f19ce 0x21fc084887d02a2 0x19fc46b4109871e 0x21bc1df901482a3) (w 0x209c5d084d102a2 0x20743f889b11026 0x17ac2f186c50d4a 0x24244ac89e30b96)))) (q (q (q (w 0x39b443a800310e6 0x1a4211fc65310f6 0x1c3c31280bd0886 0x216c14d84eb03f2) (w 0x60c34b827b04e6 0x3ccc1cf839702f6 0x276c3fd83251802 0x1b4436988310fe2)) (q (w 0x24244ac85cb0d8a 0x1dd4436836510f2 0x16842c3863110f6 0x9ce2cb88750b1e) (w 0x2e841df87c52029 0x3fcc4d8886f1026 0x172c362849702a2 0x9cc329890912b2))) (q (q (w 0x163c43a800310e6 0xd9449985970b42 0x9ce43d810910da 0x2572192c6530115) (w 0x168461643459e66 0x1b4c1a289330c2e 0xcec3be877b0da2 0xc9619288790e86)) (q (w 0x424436836504e6 0x18140bf8e9284e7 0x15b41d08efb08de 0x24244ac86d11266) (w 0x9cc084886d06ca 0x9cc083886c84e7 0x22a139c10906ca 0xd9413989590d8e)))))) (q (q (q (q (q (w 0x21d2139c10910da 0x5ec0c381010b7a 0x219c5828293074a 0x37942ef8d2715aa) (w 0x20d42d4434590da 0x1d14234838d8fee 0x1d943b58f33050a 0x30cc1d08187073e)) (q (w 0x376437a898b045e 0x9cc43f88770d32 0xe5e1b2810910da 0x1d340b8811f1691) (w 0x209c66184cc8757 0x22742fd81870fe2 0xa4c6998453074a 0x3bc46c583ab10ce))) (q (q (w 0x21dc34c8dd910ca 0x424436827310fe 0xe5c001887306ca 0x3aa451f8864872f) (w 0xfac02d84310966 0x6d4750821704ee 0x7a433e8e751b76 0x3cb413d8867128e)) (q (w 0x5ec0c1885b073e 0xbc400188730742 0xe96013862d0ca6 0x9d41d5cbc7149d) (w 0x39d455f834910ea 0x3cb41d08867030e 0x9cc43f873906ca 0x9d6084886d0dea)))) (q (q (q (w 0x21c21a4ca350ecd 0x21fc4c583a504ea 0xd94084886d04e6 0x3aec4744275872e) (w 0x36ec0da8129157e 0x3cb443381e90cfa 0x18b41d2887104ea 0x4244368365072e)) (q (w 0x4a6139887f1316 0x16c033809b0861 0xedc30f85288137 0x12cc2718cd303f6) (w 0x16f4041809b017e 0x291a04dc87907e6 0x1e0421780f91ca6 0x2e0c022805b001e))) (q (q (w 0x26c26d8a3f017e 0x16f44a8886f07e6 0x216c0da88750106 0xa5c433828902f6) (w 0x3cb41d0886504f6 0x1ce41b28dd9073e 0x9cc43f898b072a 0x424436812910f2)) (q (w 0x25f204dc00310e2 0x31b418d835911da 0xd9404d8665018e 0x21b4139887f1316) (w 0x26e00188710212 0x1dac14487450b7d 0x21941a28b210eca 0x1a648068ed31bb2))))) (q (q (q (q (w 0xc438809b10ee 0x9cc43f839506ca 0x424436812910f2 0x11a40c3838c8137) (w 0x1dac1d082850e8a 0x4fc288839f0eca 0x21b443b86991e66 0x197414284ba81f3)) (q (w 0x30ac78587010cbe 0x3e44388ef1078a 0x18a434c900d1e66 0x3e643682f110ee) (w 0x17cc0fdc55f1029 0x12dc43a882b10de 0x1fdc4b38b47090e 0x1bfc14b828510b6))) (q (q (w 0x219a13acc2b0e02 0x16843b540c7818e 0xa267998ef104ea 0xf0438c81ad05ad) (w 0x1a241ac886f199e 0x20c3ee86510496 0x219c42d87f3036a 0x9ec14b82851596)) (q (w 0xedc31887051ade 0xd161178c2b0d2e 0xd94084839f10d9 0x2e8c28b8e20871b) (w 0xd1422a84d4872f 0x20c1258359072e 0x1bf4433885b036a 0x9ec1498297050a)))) (q (q (q (w 0xa2434b869f071a 0x3e404d887310da 0x262c117812910f2 0xd94084827310fe) (w 0x3cac021865c868b 0x282c3f987111eba 0xb5a1c6cba30ece 0x3cac0d683fd15fe)) (q (w 0x164a1d2c7dd01e2 0x21bc21683f707de 0x243459b80e903f6 0x21d42f9838d0b0e) (w 0xa1437c818710b6 0x21c41cf83a1052e 0xc6c332438d8d3e 0xeb6117838d1412))) (q (q (w 0x21b41d686fd073d 0x21e407c809b10e6 0x21fc4c5822f0252 0xd141b2810904e6) (w 0x21b4438828910e2 0x4a443c809b10e6 0x9cc43f898b045e 0x340400740f98212)) (q (w 0x12a44898da519f2 0x21d42de8e3b0ab6 0xa5c0bd818710b6 0x140c1cf83a104f6) (w 0x21fc4c5836501f2 0x424436812904e6 0x219204dc09b10e6 0xd9404d80f99bb2))))))))) (q (q (q (q (q (q (q (q (w 0x21d204dc10910da 0xe840c381298f2a 0xb1464590208513 0x21b41b28288852f) (w 0x21ec139887f0212 0x2ce473742738136 0xaec15e81a30f9e 0xa2616c82dd0e32)) (q (w 0x10cc216801304f1 0x4c01d8e2c84f3 0x2ba009c433085a 0x9ec15182ab13e2) (w 0xe3c3cc83b510ea 0x27fa057c19310f6 0xa8e43d885b15d6 0x21fa1a2c59910c9))) (q (q (w 0x1bbc43643ad9232 0x8bc1a9890d138e 0xebe2f9887486a7 0x34721e2cdb90a69) (w 0x22a217c41f0dda 0x15247f6443f86e2 0xfc24a8ea28887 0x1c4c4d4851d0a32)) (q (w 0xdc472c90070e2a 0x115663188a688a7 0x11a6623885f1119 0x19ca23fcf330fe9) (w 0x14da24fc66f117e 0x131c7e044a9881a 0x87610e8866898f 0x6f2266c34f05dd)))) (q (q (q (w 0x1cbc17442e385c6 0x4e609c8b3c89a3 0x1edc5d18fd70fe9 0x6e443340e781ce) (w 0x135616582ea8373 0x111a19fc2c9067d 0x13be2a58d9309de 0x2182283c72b05d1)) (q (w 0x5f642e888702fa 0x167c3b58a751cd5 0x1b1c1f98cb48a27 0xd261a48b0c8a6b) (w 0x219a2a4c59f0ed5 0x267443342198432 0x15d628a86348aab 0x272a168c2d113a5))) (q (q (w 0x125c50a4599834a 0x16a638a8a29200e 0x6944ee8da90411 0x16fe2618e408b6f) (w 0x188a2e1c69f1721 0x24b441b85fb8036 0x21f453381968c47 0x7842ef463581c6)) (q (w 0x199618d82c7061e 0x38fa33fc5610d75 0x16c56a87711cbe 0xa4c1018207033a) (w 0x338c3ab879510f6 0x16e0e488670732 0x17d422f84e31471 0x9c4137805b0bde))))) (q (q (q (q (w 0xc5c67e81f7044e 0x65c1398739058e 0x160c3c6405b90ca 0x1bc422f884f02b6) (w 0xab426d84e31056 0x1240418af3016e 0x397c05e415b809e 0x4d43ca82b50ee2)) (q (w 0x56c4f8822d067e 0x12402781ed0bbe 0xb1c02d8273062e 0x13e43283990e72) (w 0x136c22f861f1665 0x338a02dc771017a 0x213c113826b0b06 0x138c0808157124a))) (q (q (w 0x37942de800d0166 0x12c40518ce28167 0x213c3ca82b504d6 0x2cc05b8083010a) (w 0x21cc2868de500b6 0x47c0268055008e 0x216c02788650732 0x5fc3ba8bcb0306)) (q (w 0x16e0bd818710ea 0xd640418fcf17b9 0x17bc67140a38452 0x136c271845f0eae) (w 0x2ce05a80b704d6 0x2dc05984eb0569 0x1bac25840b3816a 0x117c1aa84db0bea)))) (q (q (q (w 0x5646af85610bbe 0xc43885bd1b4a 0x47443980d901b6 0x2cc042807f001e) (w 0x4062b08da481b7 0x3c03a811d0f76 0x5bc43b413590ea 0xa9443d86c31e76)) (q (w 0x21bc3af82ed0bbe 0x8c012897110e2 0x29a403f808700de 0x21e416380db026a) (w 0x117a06dc0a310ea 0x25e3ab89f1012e 0x21c2f9813599c6 0x213c671415b94d2))) (q (q (w 0x3646ab809702df 0x36c13b815b001e 0x13c02d81970146 0x2f2c43a839902f6) (w 0x5fc43281870eea 0xcfa027c18310b6 0x141c116800f01b2 0x19940f080a30852)) (q (w 0x65c3a688ef062a 0x16e18d88650e72 0x262c15481b11c2d 0x16c0f38067061e) (w 0x60c42d804f0636 0x1ce40bd82c702fe 0x2cc042816e809f 0x13402980a30276)))))) (q (q (q (q (q (w 0x1b143e0804700aa 0xc4388de51e16 0x21dc439887b1796 0x1dd40bd83990246) (w 0x219c300804f004e 0x2fa435f405b8f2a 0xb1c05586811286 0x25e0f4831b0e72)) (q (w 0x1f2450c87850909 0x3f45a481b11286 0x25c3a6898b0bbe 0x16c18d8417153a) (w 0x13c0138739058e 0x177c48782ee80b7 0x25e18383951316 0x177c7e78b0505dd))) (q (q (w 0x38bc01382c7153a 0x353422f40ab81a2 0x1e5434a843b0812 0x22ac3ab813b0cde) (w 0x355c3e040b38f1a 0x2cc2f785f508be 0x2e6c1ac85df0dce 0x38bc04b80ab0612)) (q (w 0xb1c02d80d101b2 0x13c013873902f6 0x186c134405b9c62 0x177c3ca8b29120e) (w 0x38bc01382c7153a 0x1d643c6409780fe 0x554415857d0dca 0x117a055c07f09ca)))) (q (q (q (w 0x1e343ab813b0826 0xc2405585df0dce 0x21c13980a3012e 0x3c5e5819710b6) (w 0x1dd40bd83990306 0x17cc300804f0e72 0x38c40bf811f023a 0x61c43a405b80b6)) (q (w 0x3bda02dc05b012f 0xe4c65d40b3830e 0x3c055807f09ca 0x3a055cb490e72) (w 0x16f425689ad0202 0x16e46428e2c81b7 0x2ac14989d50182 0x17cc0e4887710f6))) (q (q (w 0xc439850f10de 0x7bc2ef80db10e2 0x1ce4139831703e6 0x2f2c4338027058e) (w 0x5c4300813f0eea 0x5ec0c1885b0f2a 0x25c718804f00b6 0x9bc152887a809f)) (q (w 0x1bc2ef886f1986 0x38fa02dc07f120e 0x161c43d84e509d6 0x16c4378cbf0fbe) (w 0x54415a40ab90e2 0x9dc65b842919e6 0x2e2405b8e3f04ca 0x21dc02d80ab09ce))))) (q (q (q (q (w 0x47c0078a0300fe 0xc5418780a3023a 0xb1c215887d04e6 0x60c42d887f02f6) (w 0x21cc4b888710e7e 0x25c1cc804f0a4a 0x1e6c279887a80b7 0x219c13985df10fa)) (q (w 0x29fc43c8315137e 0x65c122811f12d2 0x1cfc4b8805b01c6 0xb1c04b852510e6) (w 0x16e09f804f0732 0x38c2051c52510e5 0x27f45f1405b80b6 0xc9443e40ab8d4a))) (q (q (w 0x21fc1bb86f50f36 0x13c051897110e2 0x18c404b8e310732 0x36c447887a81b7) (w 0x21fc1cc831b10ce 0x219a06dc05b009e 0x21fc1cc831b111e 0x21e207ec05b009e)) (q (w 0x2e8c11f86a5026e 0x1d0c5ff837713c6 0x4dc7cb80128247 0x1ecc80a84650c52) (w 0x7ec409886f077e 0x161c3e285a11fe6 0x2ffc2e585eb0246 0x1e6c43e87431212)))) (q (q (q (w 0x36c43b80fd10f6 0x25c40c1887110b6 0x21fc051852506ee 0xc6c433804f0732) (w 0x5fc7188097030e 0x185c6f5401380b6 0x2ff41508c40809f 0x28e39f8d7e80b7)) (q (w 0xf7a06dc68b10cd 0x1cdc6b640fd81fe 0x4ee16386208247 0x3520a8c50b0c39) (w 0x95412740d581ae 0x56e39a849e81af 0x1f120b7c7350cd5 0x1c8c4cc41718b2e))) (q (q (w 0x7de3a1832683db 0x2a92114c3f90931 0x1a7c772423f8346 0x8ce1198aca849f) (w 0x219a12ac2a710cd 0x6cc43342658552 0x6c60d888668367 0x219a134c29f10cd)) (q (w 0xac4433426b855e 0x9c6343886684df 0x219a14fc67d10cd 0x1a0443342a18d12) (w 0xa9e3418866854b 0x219a154c31d10cd 0xacc43342ad863e 0x1ce0398866855f))))))) (q (q (q (q (q (q (w 0x219a036c06d10cd 0x1ac433406780ce 0x6de0db886680d7 0x219a158c31b10cd) (w 0x78c43341e183c2 0x7960f2886683c7 0x219a0f5c1eb10cd 0x6d443341e983d2)) (q (w 0x6ee0dd8866836b 0x219a038c07110cd 0x79c43342118422 0x85610a886683cf) (w 0x219a109c21310cd 0x85c433421b8436 0x7d60fc81f4842f 0xc820e1c1f90385))) (q (q (w 0x7e434a42b383f2 0xc260fc8692856b 0x1d218dc1f90d1d 0x7e4191407583f2) (w 0x42e277810a83f3 0xde40b9837f0589 0x15ac77d431d82ce 0xc860dc864c863f)) (q (w 0x193432482430385 0xc8e137821a8387 0x1932192c1e90ce5 0x167c73c432795ae) (w 0xb72064c0c91436 0x291219fc2371382 0x1dac3b285870e2a 0xcfc0ce864f0d2e)))) (q (q (q (w 0x9b613681f4867f 0x1942192c73d0649 0xaa41864359a082 0x7841a1439383d2) (w 0x2c7c38d825287bf 0x96c2d4425385ae 0x96e17e8301057e 0x1844245861701ed)) (q (w 0x2ffc12d40f78c1a 0x96e3a18371200e 0xabc0f482a5042d 0x105e0da82168813) (w 0x8c108901b001d 0xc8e15483228423 0x8646d581b30255 0x1b405f44298552))) (q (q (w 0xca040c08104ca 0x2aa2019c1bb07b6 0x2012215c1e90552 0x4ac154841b00aa) (w 0x8432b412b864a 0x1b2429140238046 0x2fc02280ba8837 0x10ee6f284cc808b)) (q (w 0x21ac3cc8b1b10e5 0x127e731864e8933 0x7cc1168131001d 0x33435c413183de) (w 0xfec18640cd8002 0x2c4c06682a903d2 0x21b4435886f10f2 0x27cc1b287f30fd2))))) (q (q (q (q (w 0x2ba45538ab9067a 0x17a45c68b090e86 0xcf6593887c819b 0x1ae2066c003019a) (w 0x1fa4589800100be 0x12b60dd821487f7 0x21da258c1b30425 0xddc04544cd92f6)) (q (w 0x353c30a8ab889b7 0x172c3888d4889c7 0x24b44ca877b021a 0xc32272c6c70706) (w 0x39a2275c1e7023e 0x2b6460c44ef81e2 0x19ec31686ed0942 0x13ce206873b17ea))) (q (q (w 0x157461f88a10a61 0x3f0c689450f8a06 0x327c2da81328a47 0x23fa099cc710a46) (w 0xf74298452582f6 0x7ac27843dd8b8a 0x38c6a944118822 0x3334678456b961a)) (q (w 0x18b40dd8a368afb 0xe3c0de4583853e 0x16a616f8a3c837b 0x16d62c38cf711c1) (w 0x10a22dcc3e314b1 0x9a40e3822d059a 0x7a410d821904aa 0x1a140704429854e)))) (q (q (q (w 0x307c7a740e187a6 0x140c2be45df932a 0x4f6012813c8afb 0xc34189808d0435) (w 0xc340f0822c811b 0xb364b9898b059a 0x31f214ec5e90539 0xb4423645ef8372)) (q (w 0x20dc1cf81271922 0xb461b682b91ee6 0xdb60f482a50435 0x11b600f801d129d) (w 0x1a7c787876f08ad 0x20241e745f5904a 0x17d440e80010e06 0x1d8a2fac6990d3e))) (q (q (w 0x44a30ac69f000e 0x3d5c481411385e6 0x23410c42f3956a 0xc3c1338214811b) (w 0xdd436989588c37 0x25347b78f1c86eb 0x18a4542877b1272 0x6a431e461d8e86)) (q (w 0x2b6c4a746218d4e 0x3b0461a8c8d0346 0x43c08a82b903a6 0x285c0f0813a8caf) (w 0x10e4657413b869a 0xaa4275434d9632 0x1b6c2084439871e 0x175c7b5441181b6)))))) (q (q (q (q (q (w 0x19ae0e98a0e8ccb 0x13661c1836309b2 0x19ce13881b90ca1 0x1cdc2f986431af1) (w 0x307435a86728cfb 0x14ac23d8ca28ce7 0x1644533468192fa 0xef4440468390ca)) (q (w 0x2f423c80b4877b 0x1b146e7870504f6 0x172c50883a0816b 0x192a23cc1871996) (w 0x8720dac6bd036a 0x14fa121c23d0486 0x6dc17546858362 0x322c5a888388d0f))) (q (q (w 0x21ec261861908f2 0x2cba23cc18710de 0x21e41df8b7300f6 0x11e203dc86f10f6) (w 0x11e631887510ebe 0x11e443b83c900f5 0x1ea443a886d10e2 0x1e2203dc86b0e72)) (q (w 0x11e615881e7023e 0xd6e158835b0d09 0x2c8c17480d1001d 0xc3c0f0898703ce) (w 0xb1c1ad82cd1316 0x21ac39c807b0562 0x1c6416c407b8f52 0x259c3f98ccf074a)))) (q (q (q (w 0x348422b40d19856 0x3a428b8278859b 0x2f3c1d2cb0d05d3 0x1a1626186111916) (w 0x18e631c85970e19 0x165c2618dc91599 0x86c0dc868c8d13 0x391c03d468b8426)) (q (w 0x3da03dc87510da 0x1e3c03d40f78b2e 0x25c07b887c80f7 0x4c435407b80f6) (w 0x94460482968d1f 0x32244b346918742 0x13c1b386ef058a 0x32441d0832b1f62))) (q (q (w 0x2c344e3801b0572 0x1ee03d8870858b 0x1da1b3c4b51ed1 0x372430440778ba2) (w 0x1ee03d886c8d27 0x292c1b781d905f1 0x1ee03d887485f3 0x1a5658680e905f1)) (q (w 0x342353c83300f5 0xb6435087191ede 0x1ae67ce8e21195a 0x1dac20d83f70b25) (w 0x106e4f986a105be 0x36ba35dc36901a1 0x19b413a871907ee 0x106c35d82231ede))))) (q (q (q (q (w 0x1cdc7ce86b901d2 0x1bf41c642239efa 0xa140688f33072e 0x26c111839f1e7a) (w 0x243443d886b1efa 0xefc61942239f3a 0xbe2111c2230c62 0x2c34074887b1e76)) (q (w 0xa141cf42238446 0x3df411a86b901a2 0x388465689d505ba 0x3e7475485911116) (w 0x3442f9822281a3 0xc353887910e6 0x1972068c86d00f6 0x344437422387fa))) (q (q (w 0xac431a85ee81a3 0x53c022423588f2 0x53e2848d5f0c3e 0x2f4042809508bd) (w 0xef204ace61008a 0x19c04a845d029e 0xe7c42d817b04f6 0x1cdc1b78d4b0742)) (q (w 0x8b20a7cb4910f6 0x11405e80830126 0x25422e83bd0c3e 0x3dc2022c73700ce) (w 0x1d5c284841d15c6 0x24e39b845d08b6 0x3c06c80df0a59 0x117c20e80871aae)))) (q (q (q (w 0xafc0b282fc810f 0x21c24389db0e8e 0x9ec67d80450126 0xe841cf885b02f6) (w 0x17cc1b78d4b1e7a 0x21ac43c887b0e6e 0x161c7b240458b0e 0x333a043c0e3029e)) (q (w 0x1d9c5d182cd0e22 0x21e41b78045073e 0x3e74435887b1efa 0x21ac0dc8087068e) (w 0x1d7c79d8877046a 0x39a022c87b10f2 0x1c543888c9117a2 0x16945338a7901da))) (q (q (w 0x21ac0228865010f 0x21e479d8877046a 0x9d2022c75f10f6 0x11403d40939de2) (w 0xc43986a701a2 0x116438886f10da 0x13f43b28ccf1049 0xbcc1b487130e2e)) (q (w 0x384a04ac3f30cda 0x1c5c1cf87650df2 0x25617980950e26 0x11603d87950089) (w 0x245203dc5971089 0x3461fb811503b2 0x37343c380e91cf9 0x23942cb8f0d06ce)))))))) (q (q (q (q (q (q (q (w 0x109c02240df8572 0x1b40f0821281cf 0x2bc00783430376 0x172c42d8e8b04d6) (w 0x21dc12084c3108a 0x165c786887b10ca 0x3aa421c82a90e6e 0x21bc435856910ea)) (q (w 0x2d2412a8138815f 0x78434682ef043a 0x31c08e81b7120e 0x4ec80281bd1552) (w 0x10e41548737058e 0x48c022886b015e 0x37a057c0e70ad2 0x21bc43a80d10d12))) (q (q (w 0x38c3908b4881a3 0x604432834f05de 0x21dc26181b90c22 0x3c341b382ad10f6) (w 0x34443788750b2e 0x11407380af10f2 0x3463c7887c815f 0x37e435823510ed)) (q (w 0x1e640228797015d 0x1b145d24045808a 0x9a474089f1015f 0x39e1da827b04aa) (w 0x562368015165d 0x21c457e804510e1 0x3b625c8b96808b 0x48e5a88b6f105a)))) (q (q (q (w 0x21b404b813990f6 0x3dc068414f90ea 0x53c43a886d012e 0x4e60c3813881ef) (w 0x1c401983db1131 0x3a2c43b800f0542 0x21ac43e8d8b18f2 0x1e442af85f310f6)) (q (w 0x21f46c5869482cb 0x5943c8887910f6 0x21b402280f70f2a 0x61c09140f790e2) (w 0x21c407b8afc8247 0xce150803281ef 0xc3c59181e1130d 0xd6c4b9898b178e))) (q (q (w 0x59639b82c70562 0x76643e80f710d6 0x1bd40ec875f0f51 0x23e40b288ae83b3) (w 0x8d60ec80f701a2 0x183424585ff0dc5 0x21d42cb80130c22 0x76407b823510d6)) (q (w 0x21d4723886d10f2 0x14da0eccafd10da 0x29dc1f586c5134e 0x9cc18781c915ca) (w 0x21ac43c82c70562 0x21f42f9873701be 0x11342d886f281bf 0x139c0398815032a))))) (q (q (q (q (w 0x352c42d42358abe 0x2ba120c2a1046a 0x2ffc34e83650e82 0x18a479980931e7a) (w 0x90443b8bcd0d32 0x37c43c808710ca 0x1e44022887d0be6 0x1c1a043c0f703b2)) (q (w 0x24e778889d1a0a 0x7647e8808710d9 0x110412186c2810f 0xa84190864b07a6) (w 0x21c43940af8372 0x286c75c40878006 0xedc45940df8b2e 0x21c43840f7943a))) (q (q (w 0xc2c1338212810f 0x21f403d885a83b3 0x9066c5887680f7 0x3dec432424390fa) (w 0x9d6341887c84cf 0x1c4466a86c90445 0x1dac3b3869f1606 0x88e2cb8dbf1f3a)) (q (w 0x88a17cc26b0fb1 0x21f406f80e901e2 0x1e4c318887b10f2 0xbe41ef821a81bf) (w 0x88e154826b00e6 0x21c21180df10e9 0x1e4c12140df808a 0x1e64043887b01be)))) (q (q (q (w 0x2df46bd40df810e 0x2bc39883d312a6 0x25ac17383211676 0xa84156834f1432) (w 0x1cc10e40af8372 0x21742d5430b84d6 0xc2c43a8469068f 0xa840dc8793015e)) (q (w 0x37c156804510f6 0x165c4cf4045810e 0x24fc06fc877015f 0x21d4043887b0eea) (w 0x2bf40438799008a 0x2f7c3d8404590e2 0x3b457d8b53103a 0x166c598435b8302))) (q (q (w 0x21c3cb8044871b 0x92c23b84ec808b 0x21e04180bf0946 0x392c03184b70809) (w 0x1eac73488170f7a 0xe4496810f0f72 0xf24525836f1a96 0x4e609c88748073)) (q (w 0x262c4cd87310885 0x3f34607862d036a 0x39f2125c1e9053e 0x5741178353106e) (w 0x924328802b06c2 0x271c07180e9033a 0x1e444158525161a 0x21ac15c8d2310ca)))))) (q (q (q (q (q (w 0x11414f8631029e 0x114316829f1b22 0x21ac01c88768057 0xe6001865310de) (w 0x92660185751439 0x114015803910f5 0x202015cafd10da 0x266c2a9800f0c3e)) (q (w 0x1cd418b8731059e 0x1c2c60785f303d2 0x85a01cc62d053e 0x6ec036862512ea) (w 0x65401c8bc70a8e 0x21944158d6910b6 0x21bc43d8ea904e6 0x3f3412585f310fa))) (q (q (w 0xa7c33786c5130a 0x11439a862d03d2 0x20ca015c14f0056 0x53c015887b0482) (w 0xae001887310da 0x1ddc2858473001d 0x327420684a9158a 0xa9c43980398abe)) (q (w 0x53c00180450056 0x20652588b08057 0x20452584cb1151 0x1abc0f481c9054a) (w 0x206022802b0f1e 0x22a44fd84551439 0xefc12441958ebe 0x2c3431c88c511c2)))) (q (q (q (w 0x3632120c2b9138e 0x19bc48d88ab0a96 0x6540f482731b66 0x1cd404080d10482) (w 0x11401582a50db6 0x28cc18e82fa8103 0x230415c85971b9a 0x1abc3c781c91126)) (q (w 0x65645a80450056 0x3c3437a877517e1 0x22d445c81951176 0x22c2040c02b0102) (w 0x7a40e48a4b0f1e 0xac36d80811baa 0x11ac43a4195808a 0x108c37a819510d6))) (q (q (w 0x20436d8dd503d2 0x2bf443680450056 0x109c015c02b0f2a 0x21ec1d188768103) (w 0x8520cac29f10de 0x1b9c4cd82550366 0x1cbc00781951236 0x10ac21c901b185e)) (q (w 0x21ac1c782a903d2 0x21d4040802b008a 0x542618890832b 0x274c0b386848483) (w 0x21ea124c2b905fe 0x21bc04081950d12 0x1cbc192419590ea 0xa9c206886b0856))))) (q (q (q (q (w 0x308218ec0450056 0x72417f82fb02ce 0x90c15c85970c6e 0x21ec040875f063a) (w 0x2bf443a8045032a 0xac3cc802b0f2e 0xe615380388057 0x21ec4378cc310ed)) (q (w 0x21ac0b2887c8103 0x9cc6d541958056 0xb1c158831d83d2 0x654015804510d6) (w 0x1a5c1db8910832b 0x18b40dc864b0c9a 0x1dd4723894086a7 0x3a1b0c19510ea))) (q (q (w 0xd4a1cbc06b00e2 0x267c43b4353853e 0xd4c06f887a8747 0xd842cb802b008a) (w 0xa0c308436190ea 0x3abc5a88d3d0bb6 0x21bc7868876876b 0xed21dec59706a6)) (q (w 0x21dc5e68597012e 0xd4c5d183bd0846 0x21b406885970dea 0x1141b081950056) (w 0xbba1a9cafd10ea 0x19343ff847d06a2 0x18b414f81b90c96 0x1e5c1b043b5855a)))) (q (q (q (w 0x20cc1a9cafd06a6 0xd94086816e86c3 0x1cc40e482fb05fe 0xbb410b82b70e56) (w 0x8f412383e5004a 0x19343ff847d0d86 0x18b414f81b90c96 0xe4040416f808a)) (q (w 0x1e441b0819502de 0xac02285f30072 0xd4c3ca8afd06a6 0x3c7c36283048057) (w 0x21c201ccb4b000e 0x166c166402b8056 0xe9c1b4856d0bb6 0x130c6be8ccb0c22))) (q (q (w 0x29443e54045830e 0x237400d80f50c46 0xfd47568e6882df 0x24bc2eb8f6b06fe) (w 0x1540464195802a 0xa7c7e6815b0096 0x1560f487350c5a 0x3ccc389812f1e89)) (q (w 0x1a647c68a950236 0x46e23e8d6a811b 0x20641d083691e29 0x232c5a886191916) (w 0x302a097c123030e 0x4e42bb424787ee 0x1744429881c8273 0x2b347be824706ce))))))) (q (q (q (w 0x21bc015887d0b2e 0x10f405e43058272 0xd3658c834d195e 0xd345e3806f1349) (w 0x8ac3c68b3f1b9e 0x64c1c787370eae 0x297c1d890348457 0xe3c05b80bf1b9e)) (q (w 0x1d4c21e8e8a869b 0xd4e0378069001e 0x117c04284e10699 0x27ba115c1930456) (w 0x2f439880830762 0x1cdc1d48c81016e 0x117422c8193071e 0x373c09a40bd89ae))) (q (q (w 0x1fc5c480b70556 0x116426b80bd178e 0x2f60c983530456 0x2fc52f8979167d) (w 0x83405d40b7816e 0x3c1678fed14be 0x1cdc05b806f00d2 0x15141ea40b7871e)) (q (w 0x21405b8bc70a96 0x17dc304845f0966 0x64c05e85cb0bf2 0x165c4228bb110b6) (w 0x4e4182886b10fa 0x2de43c8afd029e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(3,51132458672198),(9,100609676443681),(10,4169401049958079438853),(12,16980287575),(17,70126147137343280271925381),(19,127008962437172),(20,5172586446448372684998147017162884),(21,17114497064),(22,132506520821961),(23,71335183677961896652873934),(25,623994323798522626956705439784),(28,40878446518034855551489566645005393952),(30,4685981958110337048617),(34,563012082338439233),(39,68725987041312),(40,7969925795479465107591),(42,631419243951199351076136869928),(43,7969930299079092658311),(44,4686036006804967399511),(45,21104030036372685446239567487525290016),(51,79723788034088),(53,110510113611816),(54,79723788017704),(56,110510113595432),(57,110510650499112),(58,900795251014271017),(59,563003285842862106),(60,1080987069898621072),(61,1134986278518661205),(62,27203708975712865108738092),(64,1080989268317282389),(67,326708294684930341953505692676495208751240),(68,77078245480485829981446334),(69,572025878998425662),(70,20771479598994819754068969863726350376),(71,4888650045273899197649841059971124),(72,495452588557656105),(73,309519165960628739777614954540),(74,4612194981815968669761),(75,15032918049),(76,702630267856527380),(77,105015642398833),(79,2951807851952473432101),(80,35737148137504),(81,7932924208294592167999),(83,628947897750361596845895303334),(84,307038147283241843596432998420),(85,563017030543646797),(86,33247747683392912806502438),(87,563012082607071317),(88,508963388110790697),(89,123155771826209),(90,39881687938962874232937166036769054800),(91,42374010713469195588812390416886710325),(92,123709488275657),(99,1031427681042202664),(100,37782510909655461203591172),(102,900789752046477365),(103,125907034955959),(104,17114734716),(105,139650191777845),(106,74357276821028091041325203),(107,69825900978223),(109,132506789158952),(110,100067571884085),(111,1026889442101305429),(112,8892362086603686486152),(115,2843647219281397606148519644184551294006534184),(117,139103723774005),(118,62128917176352),(119,46733808017437),(121,83419017873729301931794436),(123,8560320664684242632789),(124,10469515326),(125,117107988783156),(126,8043753310768690602117),(128,1013427027636887699),(129,117107988668468),(130,702643465285042229),(131,4686036006255144214590),(132,12953575607),(133,42207857199140498549790271365409013896),(137,2089303612808252278287980057387012),(141,1135039063399112893),(145,62128917225537),(147,47832917008403),(148,17114734688),(149,38552297673994586739378987887391768616),(150,382836208453361669),(151,8855337928638077607977),(152,69822218365786768201179268),(153,77077101647232625978974365),(155,38388006922695450907066412),(157,9076667382909312073768),(158,972895731307323525),(160,563017027187785773),(161,572025874367619093),(162,68725651382341),(163,1080917243191697440),(164,9076820505846466666662),(165,534852968530387177593239650436),(166,4990007617582904262690735348285575),(168,69521425950597087592112275),(169,572025879736918101),(173,631419546256495281921452195974),(178,9408979006507377393704),(182,68726725247027),(183,16949360829613213912511340665253363733),(184,37783064352511172675223568),(186,27203967239142594794635270),(187,8449478081103512387636),(188,8523224525002509697087),(190,123155772473377),(199,53330676359185),(200,69827377356839),(202,279805280065956318774257164328),(203,81922609283100),(204,16912474204),(215,15101075582),(216,95118829191208),(217,95118829854760),(218,9335097462319832473640),(219,90718635196456),(220,125905154768936),(221,125905155432488),(222,9408807857626910064692),(224,125905155432500),(225,70126147164355527891656745),(226,1139527816062410804),(227,1026915284114505781),(230,4990047229548098434626918186107015),(236,472950223541218124266982146088),(237,17531416839961858464342022),(238,391853303446970375),(240,100617059360808),(241,96218475716648),(242,127005338427432),(243,100616522227752),(244,127005875298344),(245,127004801294376),(246,9408911450314413629510),(250,819750800901324841),(251,69827377504303),(252,105565531840553),(253,68010268698601747129802897),(256,9408924955616275120230),(261,8449577176790337634356),(263,4612194981816304279622),(264,64986515060305552884154408),(265,6789194543930004275240),(266,8560118009300832780328),(267,8560081975006121230376),(268,8560118003803140194344),(269,8560118009300832550952),(270,8560118009300698333224),(273,574464933872151079666161164328),(274,216057927548972),(276,572025879065714767),(281,269901155030468521481835331633),(282,574472188497092523602652307496),(283,68725651185700),(284,508963389251969103),(285,1148541614467752086),(287,215419098289421144135301373970),(288,18777414486423941722101818540110790662),(289,1135032458006929461),(290,8523364137141049639047),(291,4169428084751191056391),(292,34155733455309678030790694),(293,77078356093391329354506280),(295,802222928558244474498472001585),(297,250090185171618751255033487396),(298,106114751766568),(299,70126220505419381507285014),(300,55617339782617703767531593),(301,314474553042879642188718202902),(302,30239925592079),(303,61026586763311),(304,17114734656),(306,97318390079528),(307,85768417222709),(308,106114751782952),(309,106114751537192),(310,860287595594170409),(311,132504104607784),(312,132506789388328),(313,12819292285),(314,138548934778933),(315,16040190086),(316,15089796980401340850194),(319,21104030004183221446174349064369717292),(321,2271852729299684337516471925555249),(324,34155954762184371162390548),(326,508942495712141344),(327,4169459592355054501933),(331,309514329076704617347842146336),(332,752686888506613150203798364169),(334,88860733678588561841373224),(335,128108608659496),(336,128108474212392),(337,1080943082788888617),(338,132506789404712),(339,128108608430120),(340,106115288719400),(342,106115287646248),(343,132503030603816),(344,101717106917416),(345,105565532897321),(346,1080992018976014377),(353,4685981957011764920356),(354,2535556245423696234383770617446432),(355,12282388532),(356,12550823988),(357,12013690932),(358,34155475169369098644045873),(360,391848905400557615),(361,9664471073),(362,18611402973729130007254698126282760229),(365,572024226576769071),(367,77078097798420454123036742),(368,74356022284786945529905204),(369,8449577165794013380660),(370,64382863906313925882445969),(371,846777896962129972),(372,123616096532843496781291541),(373,828760198978109492),(374,846774597487591476),(375,846777896022474804),(377,463918595878494273),(378,292763115857379348),(379,2287643987311497232388),(380,58337681405931762861875240),(388,1080992019110232105),(389,70125113998062017532010536),(390,855785096552431766),(394,9076653869361651695668),(396,106115288719412),(397,1080992019110461481),(398,8523224525002509361192),(399,4686035973815725793288),(400,8560320698773867495464),(401,72846340790326953545629736),(402,8560329705973257527336),(403,70126147164355529032523829),(405,562985691106353184),(406,572019282331312175),(407,70125999545369695016329352),(409,314474553005990649944881946668),(410,963886877013344311),(411,563003284097597469),(412,9335160511064878801074),(413,563017027993190445),(414,8322211924),(415,69219342060641019474452533),(416,572025877320769606),(417,106115557081245),(418,85768417288277),(419,702640714291093596),(420,65289853517990025115394101),(421,9335178530960543432861),(423,106115556941876),(424,8855504620655411175476),(425,8191322753160126275721),(426,1035947224730230935),(428,8560320682279046209661),(429,34155733320190692348182532),(430,139100905775156),(431,8560320691626237272116),(433,463909248687333417),(435,53332488609865),(438,72846303856306410151280680),(442,572025879065534511),(445,69822948237338),(451,666600918867165236),(452,16174817376),(453,140200686117036),(454,563012082338471968),(456,69825297276990),(457,8523265061247782141992),(459,110510717607976),(461,110621398517234025747955790),(462,37480869804611960045961244),(465,125352715100252),(466,123616096532843496781307957),(469,74357239941050192614580356),(470,139646366130231),(471,140202699579488),(474,594281042772628935630511308840),(482,572013233607991349),(483,314474552969038610054706028588),(484,55531041890309),(485,4686035973815725793318),(486,53332488675393),(494,8449581680390233628820),(496,109956532060228),(500,574473094970082794893887996036),(509,982955222269371850474635305001),(511,1031386441974095889),(513,8892371100951109099721),(515,76473634920157584555679894),(516,72846303851792363083071528),(517,9335011874131072393349),(520,9408924972109150609448),(523,70126146939162904421793832),(527,70126220951342823417462991),(528,77078356025829638228558025),(531,17114341500),(532,4685801179857093708947682840977448),(533,9408879915220948369448),(535,42207857218949957509723531928688804041),(538,69827377619015),(539,702630267856805917),(540,9408807857626910089256),(541,7859182271294428389428),(543,572025878998425655),(553,314470018574778765169786257412),(555,224306412503116),(561,97926681115942210632744964),(562,454910297112125460),(568,572024230469156911),(570,9298167940976811319452),(572,968374534258720808),(573,972894631594926228),(575,1819522976182550572),(577,100061397131317),(578,594283158466672309414565298359),(585,499943544405434436),(586,418870503634346005),(588,123709421002934),(589,572019280922140745),(591,71335072956957909446852756),(593,7637744768020833730696),(594,631424986976031819071848169606),(598,70126146975193350708174888),(599,7933059331129169125523),(600,55617081735400891926749224),(605,21460573363691889757585447),(611,508966136420245521),(614,8412688192237444964393),(615,831929559901807477600748306448),(616,1022420481855356980),(617,76775645023141755612676297),(618,828752501322965044),(620,67103352950395507508174889),(621,69827377807425),(622,123709689569481),(623,572019281391788079),(625,69827377897575),(626,65289926931160952537014325),(629,7932955736791659372584),(631,2069016245399113288403397306892294),(632,1071984270166769830),(633,628946084029577262529404018834),(635,8080543201829485658269),(637,549493036313665555),(643,1130506872912248884),(646,1736791),(647,544758604907589913963547304068),(649,4612194978517433565213),(656,508967238280945737),(657,7969952819826344042629),(666,455617247499303317252587839561),(668,31133049948873632766033936),(671,846777897297674292),(676,68726725287965),(678,30239925477403),(680,999917878962077846),(682,72845197092194933309243432),(683,30239925542919),(689,15101075568),(690,70126147083293487807922309),(693,65289853135177458309849141),(695,4685981947115153727556),(696,252566972018359216770139103300),(697,77078282337941882249027756),(701,9076694405056833142919),(702,609136020532996767301737037958),(703,1085494519158989007),(704,302088200883787143912926838834),(705,1040457422299242536),(710,572025875844210733),(713,309513120224685469469543284740),(716,563009333827641385),(718,454917444139032612),(721,571987392802971689),(724,42374132388109497791068659828170391622),(726,37480131907821365579317276),(730,67707778957748157150920797),(731,727939574434689301094127222825),(732,8449581681490282053765),(735,38388006967746293205311561),(737,4686036006804967260237),(751,65289927034751441219412030),(759,8449437548705657290792),(762,1393950400650569285392232411904550659040813074),(765,3099219652964123844614),(773,17114603584),(777,572019281995890735),(778,4612235519709502054470),(779,8389386331),(780,436895898267099168),(781,4990047223805073543605530114949160),(782,314474552710833739215743172652),(784,563005485335617581),(789,255046176790498861839869681708),(793,8449568153646620778548),(795,1040457422434017446),(797,110016861775403971802210345),(799,631423777755140872551546732710),(800,9224480046622016954420),(801,9408852906269715611783),(802,21103766332862303684425424588553699372),(803,2292135137996457148764911801876486),(810,572019281996005446),(811,463901001746030615),(817,463909248888594464),(818,53332152868902),(819,572025880340602925),(820,62128917241873),(821,495452588020785193),(822,56629546967087),(824,9076770979995400183955),(825,596756317982466026143079628840),(826,454893802491289620),(827,4685981958109330333737),(830,631418941572179510276503748808),(831,1013427027636887685),(832,68010047306144916779876404),(835,6789203541231573303336),(836,37783101264013718066749493),(837,4868347817747552351949180765634600),(839,35737752207393),(840,309514329076704621196334170144),(841,436899746758975541),(849,980486898678163469707078221865),(853,9076811516241478590662),(855,1148550411634647206),(856,37480722248663321169739820),(859,224308895670348),(874,69826371108911),(876,38085258954455229361668140),(878,463909248217456662),(900,16980385856),(901,8560329705974398378119),(911,2535581002712586730149090664161284),(914,6571780516258744250361220679401476),(935,463918594066391081),(937,999917328065290387),(941,1031448024424554697),(942,70126147069782688925884552),(944,17113776192),(948,106115287662644),(964,7932928714642998607924),(965,9335020892328060756020),(978,574472188349523076264823423111),(982,1148550411634647238),(983,216055242866692),(984,218254266122244),(986,213858904293420),(987,222652312633348),(988,224851335888900),(989,1753300),(991,9335043396577402855492),(993,3350793),(995,15100510272),(998,3252501),(1000,3350805),(1001,16175079550),(1002,906210194089666827543739220009),(1003,463926292661289037),(1005,16980123760),(1006,3252517),(1009,3350821),(1010,572019281391910959),(1012,3252519),(1014,18112820773423618009964136053772451846),(1015,213861052039244),(1016,216060075294796),(1017,217707194990636),(1018,222105241501740),(1019,224854020571180),(1022,119687788433222472697184272),(1023,70126147164364328548991125),(1024,563003834994483255),(1025,12483657775),(1028,3252549),(1029,3318085),(1031,35737819283485),(1033,3252551),(1036,222657145061452),(1037,218259904036963),(1038,217709342736460),(1039,224307217989731),(1041,508963389318815791),(1042,37783101318059662709833774),(1044,3318097),(1045,123709890871453),(1047,131945757745184),(1048,69827377799213),(1049,17114603644),(1051,34088551882759),(1053,10469777441),(1054,572025878663061551),(1055,3099219652963989602310),(1058,62128917282833),(1060,55529901039657),(1064,959377234770149510),(1065,119989282180510362326441990),(1066,1955562061586669551620),(1067,1955562061588078952454),(1068,2576145825246096493595024995975200),(1073,609138438938101369166222458921),(1076,2576145824641485978309372041183285),(1089,70126220870269782511911047),(1090,954848889419759649),(1092,1035913683047817271),(1095,105561640017961),(1098,62126769283089),(1099,27203930345656096844718084),(1101,4169450601101000327247),(1109,1148548762098712766),(1118,1022434226556010589),(1121,116558701961237),(1128,17046446145),(1129,8191291231262276173935),(1130,887277853652852772),(1133,314474553005990655443782287404),(1134,252559415088166876883751968787),(1135,47832715681845),(1141,131954280570912),(1145,4686036006804967317569),(1150,172883715394672237077536993272223106449452),(1152,4362526749),(1153,463922444504809545),(1154,4058747614811174461495),(1156,69827377741886),(1157,69827377741879),(1158,5704687621),(1163,463922444504735766),(1164,69827377766455),(1165,1071984270166614182),(1166,572024230469492798),(1167,554003234219024457),(1168,1112516666678870180),(1169,18611220419660878860834362446597111824),(1170,66498963579883003948712076),(1171,67624126308374),(1172,69825297047574),(1174,34088551882774),(1175,47832917008437),(1176,6815166954715201037145109479039009),(1177,8523849820),(1178,7969952822025367298181),(1181,15053106176229601189969),(1182,3099300731501647380486),(1183,12953043068),(1184,8456732736),(1186,101709120978984),(1187,8338387735762541396008),(1188,436896997912944648),(1189,8523368657784919367830),(1190,69827377872990),(1191,30240126828564),(1193,968384434159108228),(1194,101709120962600),(1195,391851654649405462),(1196,69827377872958),(1197,572024229194113079),(1199,1112492474402766900),(1202,137997232881726),(1203,3320765255823988736044),(1206,959370087072161844),(1207,3800470672084522532871),(1208,1013428127953821748),(1211,9076653869361651695763),(1213,7969952775289411379241),(1214,117107988676660),(1215,436900846203641888),(1216,7969952819276588228755),(1217,100617327526020),(1218,9408884439713444389047),(1219,139100905914420),(1220,5172623587974540044265836049186988),(1221,140200551833772),(1222,125352715100269),(1223,56826302378620841930293300),(1224,314470018759291247951140470828),(1226,572019281996005438),(1227,572019281996062790),(1229,77077544414123640489361580),(1232,9076816019291618295955),(1233,7969952819276588228756),(1236,571992890495352870),(1237,8560320698775009566884),(1238,66498779238544706290983045),(1239,9076816018191838306482),(1240,33854018585810625662386222),(1241,69823350833184),(1242,15905824890),(1243,631421964366411451708906930366),(1244,572019279445549097),(1245,2089249138005804045390101610545156),(1246,76171182117838041390874820),(1249,563003286044147789),(1250,623994323909329235074650570885),(1251,3691421732),(1252,178676679950412),(1254,572010484829143110),(1255,105561640116311),(1256,9335097462319832735908),(1257,34088551882790),(1259,1062977070777532515),(1262,454892702644117542),(1263,15053052124237509918810),(1264,33853944789819433645621292),(1265,69827377856604),(1266,571992890495377446),(1267,15053007084392475664460),(1268,1076477972109123721),(1269,463926291520200745),(1271,74356059178275094828253334),(1273,68727664943149),(1274,85770296336469),(1275,572009384579162156),(1278,68727664648261),(1280,47833118335026),(1282,13429734148748914237484),(1283,508960089106333704),(1285,68725651185684),(1286,508960089106333764),(1289,563009333559468052),(1290,33854018585804027250196524),(1292,1022420481855488052),(1293,8389361747),(1295,9408947493954839863391),(1297,563017030140936269),(1298,8449599694788474601619),(1300,69825297104947),(1301,70126220757660545743331415),(1302,56630687965263),(1303,47833118335014),(1304,95044101807844200755873942023685154646499299877568556),(1305,30240126844950),(1307,8560320698775009263749),(1309,1148524020133584948),(1310,563017031214735452),(1312,563005484932964393),(1315,9224480046622218576019),(1316,4868332964281059952614886513688712),(1318,74357129228998971589320742),(1319,9076811516241478590614),(1320,1751935993403334700),(1321,9335025395928627650612),(1323,70125667467947571225600133),(1324,972895731307806868),(1325,2555860939762476901350322098241609),(1326,572019281593335881),(1327,13825794191),(1329,495452589698629654),(1330,572024230469492830),(1333,77077544414117043620905126),(1334,8523409190731657134287),(1336,563012081197359145),(1337,972895730301067411),(1339,60480052568102),(1341,69827377668125),(1344,21104030036376312445122396702735024172),(1345,279807697290302658488111005712),(1346,38387490413869084560539692),(1347,14295203927),(1350,69827377684535),(1351,423386198426673174),(1352,67627347927110),(1354,68727664943205),(1355,9076870067985174544455),(1356,1040457422299799716),(1357,563012082606833700),(1359,463926292795432998),(1360,27203930345656096844718101),(1361,15053052120388346691657),(1363,69827377684542),(1364,9408708773487305965734),(1366,279804977871408416812916228142),(1367,3800452665382795665449),(1369,4612194981816908029997),(1370,463918595878494230),(1371,9076843046387410083975),(1372,572025879736934494),(1373,572019281996005441),(1374,1139516820879081524),(1376,1085494519158644788),(1379,97926681115946059326627910),(1380,508966136420106257),(1382,4612194978517903646793),(1383,69823436044574058253271172),(1384,8117535783463230349364),(1385,77078282130749906077515828),(1389,22542538678277),(1390,26391030702085),(1391,572019282331623472),(1392,1044961022799544357),(1394,56631627399206),(1395,76472675504764283819761758),(1396,69827377684545),(1398,68725987065885),(1399,314474552489441285133971152949),(1400,72846304040972138493051015),(1402,123314234084887155396165700),(1403,1148557008301646037),(1404,38387453335714109019439118),(1405,508960089374457885),(1406,1753173),(1408,30226466255621554296102916),(1411,68727060865060),(1413,83021651173429),(1414,3691421716),(1415,8523358240),(1419,508942496181780497),(1422,55528894382121),(1424,563012082606710825),(1425,846777896961876020),(1429,1085494517682479270),(1430,3136320334185749331972),(1431,508960089106317320),(1433,986407079945412756),(1436,31131979875570177766735876),(1437,8560320698774203703348),(1440,572025878662610973),(1441,549493036447866899),(1442,69825498669118),(1443,1837530776884428881),(1444,86321663098932),(1446,1130522268155822230),(1448,53332421550112),(1450,62126769381408),(1451,37480722248671019093557292),(1452,50583642480660),(1453,139101174472756),(1454,131400163139639),(1455,15053052124237375643680),(1456,53332421550148),(1457,572010485097168925),(1458,572010485097603104),(1459,70126220825214540153888823),(1460,65289669010055925983150215),(1461,9076811512392852299977),(1462,2028481149447986733830678185058374),(1463,508960089911697440),(1467,69826371133495),(1469,4624934147632914851794180778467380),(1472,15100526704),(1475,1139531116745236676),(1477,7859141735599918260276),(1478,8523595835),(1479,8523620411),(1481,563012082607079492),(1482,69827377897573),(1484,15053106181727964635217),(1486,990910129817329812),(1487,572017632728301606),(1488,4362461201),(1489,8389361723),(1490,9408965508355497582782),(1491,508963389318750249),(1492,69827176046639),(1494,8449437545957482864692),(1497,33852284393686771224117264),(1500,33853243727977340482420752),(1501,1040453574143418569),(1502,314473646016437503046470606892),(1503,16949563708181030193928527322701692967),(1504,855785096552194183),(1505,9076798001594171465878),(1506,4362412049),(1507,118209782145156),(1510,68726255427661),(1511,1837521980522930254),(1513,56631627227183),(1514,59380540940324),(1515,463924644064911433),(1520,30829600855720029130375172),(1522,27203708975713964486033428),(1523,463901001746030614),(1525,55531578957860),(1526,959372835784204340),(1527,572019281995743270),(1528,69277554966592),(1529,454917444139106381),(1530,1071983720276877513),(1531,56631627014151),(1532,990910129817288852),(1535,68727664844845),(1536,69823350923296),(1538,572025875709927444),(1539,2535581007851886648687804327264297),(1540,4362559520),(1542,68726255132717),(1543,9408884439714383716527),(1544,68725651152941),(1545,631425591586592153365460287678),(1546,1040449725718405270),(1547,69827377766462),(1550,1031444175731146949),(1553,116556756394081),(1554,972895723387936791),(1555,69826370846779),(1556,623989487689483388551901184148),(1557,34156250045217882449068076),(1558,33853944789827131569438764),(1559,950363987329343654),(1560,27204004132632391682940934),(1561,131956697178180),(1562,29140413947945),(1564,1819489987478298665),(1565,106115153920052),(1567,7969961829224622252167),(1568,314465183056012789434441646124),(1569,8523251547150365376551),(1572,14905473675745324285998),(1573,70126220946838673564442760),(1574,463922444504588329),(1575,609133602681357536392912232594),(1576,65289853518002666210902024),(1578,1824027674583752780),(1579,563012082606932016),(1581,213859374194732),(1583,9076798001593969721415),(1584,16174817406),(1586,981902929958609095),(1587,968391031362986036),(1588,486444291670548557),(1589,69827176570927),(1591,68726725247067),(1592,1148536116775346377),(1593,972894630654926900),(1599,16980516928),(1601,436892599463739424),(1603,563005485335814217),(1605,53331616145440),(1608,463906499438460975),(1609,69826371133505),(1610,8117540287063193264262),(1612,463926291318824992),(1613,77077913394053208803508400),(1614,1040455223679312073),(1616,631423777164660361275428798502),(1618,123709890928846),(1620,122608969900183),(1622,68726724927508),(1624,4685981958111478079561),(1625,69823350890528),(1632,68727060865092),(1633,563012082606973001),(1636,69827377766429),(1637,508960090515644448),(1639,508963389319012425),(1641,463918595744276548),(1643,1139534415213011077),(1645,69825498578973),(1646,4685714520729613260947474187731089),(1647,572019281593180192),(1648,572019281593180189),(1649,9408965508355497320620),(1651,69827377766485),(1652,508960090515800137),(1654,53332153073729),(1655,69826572460049),(1656,9076770979996407218326),(1658,572019281391935567),(1659,1031445275377049801),(1661,56628540219439),(1663,66498779337646440899985460),(1665,563003285842878496),(1667,9224480049372071608498),(1668,990910679573217413),(1670,4501446956782230888501),(1671,2535548814156867580247910194921476),(1672,100065961238662),(1674,35737819324438),(1675,1139511871331786804),(1676,959370085729984564),(1678,8781695141208057897161),(1679,69823350833169),(1682,53332421566486),(1684,8449581680390569533588),(1685,9335178530960543547549),(1686,8707908163812835532964),(1687,9076770979996205965462),(1688,70126147164364874680680500),(1689,35738288988177),(1690,572025878461554743),(1691,9076798002144061571207),(1693,53330676531248),(1694,53330676473904),(1695,9335137996365948010660),(1696,4686035998007800373303),(1697,1139528917520589001),(1699,15101075580),(1701,62126769496081),(1703,572025879736934462),(1705,7969952787935406202981),(1706,571992890495377449),(1708,8449581680389965119635),(1710,572019281593229374),(1713,8781695141207319584934),(1714,571992890495352854),(1715,680113367083835445),(1716,508967235931873297),(1717,1135039063399170237),(1719,508967236401635369),(1721,68727664812123),(1722,53330676531229),(1723,67405584369311056089612424),(1726,6510092350),(1729,30226466282644251840389124),(1730,72846340934460285912645768),(1731,109407917236306),(1732,4362469405),(1738,8523358237),(1739,6936804524215376068660),(1740,30829748465705265861550086),(1741,9334881264242776244252),(1743,1112492474402897972),(1744,65289853509024612403519621),(1745,423386197419933718),(1747,1144046262788145329),(1749,8523251547150365376678),(1750,139103053717710),(1752,69219305198682468769243342),(1753,9408924972660920205478),(1754,38386715538020300621275180),(1755,1783494178089844780),(1756,139095066730549),(1758,1842018980395655174),(1759,68725986992196),(1760,802222928558244474498941788230),(1761,423386197889835030),(1762,309521885564075998830773026822),(1763,53332622778385),(1765,16617114660564635238629881849370001412),(1768,1139529467276009619),(1769,1130522268021588116),(1774,702644564997996597),(1775,53332622876701),(1776,69825498619933),(1778,117108525670452),(1779,1031442526463664276),(1780,62128917061649),(1782,463922444504735795),(1783,631423777755100336306609701014),(1784,572025879535558743),(1785,1148550411634647175),(1786,125347882672165),(1787,131399223705680),(1789,76171182117838041390915780),(1790,4990062091780815136696132941717512),(1791,37480722217145822104633372),(1792,563017029201076269),(1794,571985728915503451014106456151),(1795,1139534415213011092),(1796,972894631594336349),(1797,4685981958108189401125),(1799,990910679572701236),(1802,495452590638293065),(1804,85771907293237),(1805,508962288800735305),(1806,66498779337646440900501652),(1807,60480052420646),(1808,3959857172),(1809,15053106167432971141196),(1810,454917440850173957),(1811,125352849416305),(1812,563017029335531597),(1813,9408947487359112798260),(1816,10469515297),(1817,563003284634443793),(1818,508960090045882400),(1819,3984951635166512840726),(1820,9408884439712303341743),(1822,8523538487),(1826,574473397201542205999301558324),(1827,6510092343),(1829,62127776063527),(1830,307043285955912527111399260236),(1834,454917443333464069),(1835,4612240023311276949550),(1836,572017630178107414),(1838,38386900045993434027507756),(1841,1022438075987951764),(1842,53332622811168),(1846,8523620417),(1851,27203967239144242988359686),(1852,3099179116718851145732),(1853,2656412220204165152772),(1854,30225101070441715888963590),(1855,9408924972109151125670),(1856,508967237542551600),(1857,1040457421293019176),(1859,495452587550908438),(1860,1148524020670062645),(1861,999917878961954963),(1862,117657878831238),(1865,29017651170518961356374044),(1867,572013783632502857),(1868,8560320682276428357652),(1869,55528894382125),(1871,74357498236005668642668679),(1874,140202699579596),(1876,68725181423645),(1877,8523355139278918459429),(1878,51682885427219),(1883,9076870068535266394151),(1884,563003285440184340),(1885,963883583378350217),(1886,463918595274448951),(1887,30830929165428868883472390),(1888,463904850171043881),(1889,463901001410486280),(1893,27203708975713964821717033),(1896,122604070346807),(1897,508963389520404559),(1898,463926289976598566),(1901,572008833883758630),(1902,427876053151957025),(1903,436891499951816733),(1904,508960090515644481),(1905,51133398310982),(1908,31131795439656287464644612),(1909,3800484189480675614761),(1910,32946770778245046251143196),(1911,463926293466570784),(1912,68726725238869),(1914,1035941177416278183),(1916,4612194981816908029993),(1917,8523849836),(1918,1144000075715584033),(1920,572010485164728400),(1921,88859811120687052333850660),(1924,8302034750498370273430),(1926,563005485268770889),(1927,3959857188),(1928,572024229798355023),(1930,1819489987478233120),(1931,572010483352526877),(1933,454917444138770437),(1936,69826370871355),(1940,14646962515047495122948),(1941,1787975784867209222),(1942,62126769553449),(1943,495452588758982663),(1944,563009333156831302),(1945,8389492795),(1946,508966138030661649),(1948,4685981958111276490793),(1950,62126769553453),(1951,62129789599789),(1952,549473243359518746),(1954,30829748429675369062522886),(1955,4685981958108659130390),(1956,563017031214809165),(1958,1819524072808636460),(1959,572019281995808830),(1960,50583239294995),(1961,53332488618047),(1962,29140078370836),(1964,4362584081),(1967,572019281996005414),(1969,309514329703916443748513726508),(1971,53332152950839),(1973,51682885427238),(1974,56630687752199),(1977,292768064330965033),(1978,240187571441019951737509085201),(1979,55529028624425),(1980,69826370822199),(1982,563012081533165641),(1983,572019281996030007),(1984,68726725288027),(1986,572013781216305193),(1987,572025879736918108),(1990,563012082606710829),(1991,4169401060405856100425),(1994,572025877991931983),(1996,37480242601799905253621788),(1998,8389353557),(1999,67625804152854),(2005,76473265944723366846775390),(2007,2535578529251835695787277539459116),(2008,563003284903239712),(2009,62129655373895),(2014,88255274414892394825711620),(2017,121510330744989),(2018,55528894308372),(2020,1751948085346484228),(2021,53332488618013),(2024,17114603632),(2026,70126220870269782511984775),(2029,9076811514592278274198),(2034,29140346839060),(2036,1135030266232430748),(2037,2576175538829833489089161882615852),(2038,9408695262138332397718),(2039,1783487578738401321),(2040,13429788191944442880044),(2043,572019281996062765),(2046,77077913371533560258347208),(2047,69827377872951),(2048,58337533705856942135672968),(2049,217707664891948),(2050,1148524020133707828),(2051,572024230267854903),(2054,563012082741321796),(2056,4686022487208381456452),(2057,807167736395659413863899660294),(2058,98531217821736868141146180),(2059,572010485164662857),(2061,968375087236694163),(2063,8449599694788474675347),(2065,117108525670534),(2066,1013431426824708302),(2067,123710025162956),(2068,122106193677446371126640672),(2069,8449599695888791535749),(2072,8523364153085176357047),(2074,77077802650515278864507046),(2075,309519165776192822588979085341),(2078,563012079385419817),(2082,16175079488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259c6de819f129d 0x2dbc5a8860d179e 0xdfc0b3817301da 0x155c7608be706f2) (w 0x2dc01588790572 0x2ee0748f50816f 0x2de43a80b710f5 0x7ec43740bd9066)) (q (w 0x121c6b7882b096e 0x216c34f88251856 0xda41b98e310126 0x3e745aa8293178a) (w 0x21b42f9903d1e5a 0x2f605b802b017a 0x2de05e8799016d 0x21ea05ec65717cd))) (q (q (w 0x2de57e8879016e 0xa044128e571e81 0x1745038043040e 0x207442588530faa) (w 0x3d4c2e881631032 0x18445668f7d06ce 0x215205fc5970986 0xfc421841359e56)) (q (w 0x27a09cc4b700ba 0xae458682d70a2e 0x130449d8d0e813f 0x1a2434987b90972) (w 0x2ec09682b90aae 0x207c400414f8b2e 0x4d46de85150fe6 0xdfc0564173961a)))) (q (q (q (w 0xae40e5825f0502 0x2ec3d88db6815b 0x69428b8a9a841b 0x2b410681730cea) (w 0xae461a812d0aae 0x92404f869282e7 0x48c3b0409f8986 0x8ae04b8cca841b)) (q (w 0x117c03f84f72001 0xd4c3a9875d001e 0x7cc52f87830326 0x18dc33d86e50dce) (w 0x21bc121840d17ea 0x2fc03d886d10ca 0x194c3ba812310d6 0xac754875f016e))) (q (q (w 0x83205bc875041a 0x21d401580b7029e 0x2fe1b78f72816f 0x1e4405bc0b710f5) (w 0x4e4437412390fa 0x2094243882b03f6 0x38c442d8093026a 0x3e741b983692006)) (q (w 0x24341cf8b55178a 0x2dc2f98293207a 0x2da049c1230056 0x2bf443d80930c16) (w 0xac04b8b548127 0xe643d440b78ec2 0x36fa091c0b70ebe 0x2bc0088b511602))))) (q (q (q (q (w 0x12e4261886b037a 0x4d62cb86110982 0x29dc76a87471855 0x39ea0a7cb01147a) (w 0x24476180c30082 0x3bc437b86fd1d0e 0x3ae428c8adb029e 0x130c2cb81d3149a)) (q (w 0x21e4106c4c90982 0x4d430686110916 0x4d62cb873710da 0x21dc0c08bad10c9) (w 0x1da416381bd015e 0x21b409a80af90d6 0xac04980b70246 0x18247a98edc8487))) (q (q (w 0x92425c820c8493 0x165c39b887903a6 0x24c01581350486 0x387a09ac123016e) (w 0x8365098eb90dee 0x53c3e880f30a31 0x5540928077168e 0x21410680e315b6)) (q (w 0x6040e98865069e 0x11843af807b015e 0x182425c859702f6 0x21b443c8597159a) (w 0x4d42e58ea50c1a 0x165c01580930246 0x9c06f4077816e 0x24c05b807710d6)))) (q (q (q (w 0x147c37e8c06815f 0x37e26185971426 0x2b6c01a80651f79 0x18dc37381c903ea) (w 0x37c1d1863117ea 0x17445af87e30f86 0x1324306848b05e2 0x165c30884c310de)) (q (w 0x24c05b8077015e 0x13e406f40f38056 0x5b206fc4b91d72 0x392c17e82bf104a) (w 0x3d4c2e885db02d2 0x1462091c6090492 0xd47ea8b2d076e 0x7243738adb03ea))) (q (q (w 0xbc431b8bf50cf6 0x130406f886f0746 0x48c25984c30972 0x2dc2cb875f00f6) (w 0x1dc07980af0056 0xdfc3f9407790ea 0xe9a03dc2f706f2 0x21b4149886b0026)) (q (w 0x1e64049802b015f 0x4c5aa409380ee 0x37e1b78f2c816f 0x1dc01580930c16) (w 0x24e16489ae80ef 0xa5456483ff1319 0x21cc03b887a81e7 0x3ec414b40778006)))))) (q (q (q (q (q (w 0x17ec0fe8a32824b 0x1b146fe8b0d138e 0x1c9209ac4c31d02 0x28cc03d81ff1012) (w 0x4d45868e79021e 0x541ad86310c5a 0x166c15c8c350aae 0x21c203dc4c30d26)) (q (w 0x8fc4e3407780ee 0x175c05688df1d5a 0x1b644128700815b 0x72c0e984910bc2) (w 0x3cf44ab8dc3057e 0xdbc08c8a01145e 0x395c38041358526 0x19641fc865b1686))) (q (q (w 0x1427f81df0a86 0xb640218a8e800b 0x215a0a7c0f50f62 0x53a0aac00115ba) (w 0x1da002c7e9000a 0x61c1d3414f81a2 0x1e5c03b416d90ea 0x5b60b681f590da)) (q (w 0x165c6df8a050ed5 0xb0406182fe841b 0x1dc3ca816c847f 0x90e3ca807682db) (w 0x37ba124cd3b10e9 0xc0436283eb021a 0x1cdc0e9866b06c6 0x1abc6f9826c852b)))) (q (q (q (w 0xaae15c8c3484db 0x2e8c3da88410419 0x61c267420d8b2e 0x2f347868c391052) (w 0xa442cb820d1746 0xb72106c28704fa 0x83443a42878a2e 0x1dc37a802b029e)) (q (w 0x2122015c1f502da 0x53e0d28a41050e 0x492015c2430055 0xda41d3832b04a2) (w 0x7d60c3816d9afa 0x492015c02b10e1 0x694129420d84fa 0x3024050820c8487))) (q (q (w 0x2c32106c1871a7a 0x391c43a425181c6 0x3a129c86b10da 0x2b1a143c06700da) (w 0x140c21042919016 0x1ac22342f78aba 0x3f0c23a8953001e 0x140c633852918e6)) (q (w 0xc1622f83d10aba 0x1a1a6c2f70f51 0x3fc2d68bc718be 0xd6e2818511027e) (w 0xd6c4328afb17c9 0x2bd21adc87b01c6 0x40ac03188770f86 0xfdc2ac8bc70022))))) (q (q (q (q (w 0xedc597842d07d6 0x15b4281835b17f2 0x130c30885871996 0x1d7c39b80ed10f6) (w 0x21ec6f4886f10f2 0x18e04b81650056 0x172c43d822b10dd 0x21bc022887c82cb)) (q (w 0x594129806310f6 0xac1a6886d10ea 0x59668a88b080c7 0x8ae77a80530ab1) (w 0x3ec464c8c0d052d 0x1d041a442979812 0x21ac4968365174a 0x8ec086855b0a06))) (q (q (w 0xac39b86ab094e 0x1e4411d810d02ca 0x38243b341658056 0x21f404d82df0693) (w 0x5945e3887910f6 0xfac2ad823b0a06 0x1cdc01586ab0f22 0x156c281867d10da)) (q (w 0x83c21641658056 0xd3645788ad114a 0x14ac2c3820f10f5 0x140c2ad864312fa) (w 0x25f452c83b707c2 0xac281855b0c86 0xd3401589711112 0xedc295858710fa)))) (q (q (q (w 0x140c321897d14b2 0x1a1a107c02b0ab6 0xd365e382c70562 0x25f41a6820f10d9) (w 0x1aac1f5879102ca 0x18c11d855b0c86 0x59601585030e6e 0x38c5fc420f884e)) (q (w 0xac50683b7161a 0x3cfc3fb435b8b0e 0x24b40eb865b06f2 0x156422b810d1466) (w 0x162c1ad83eb07de 0x140c39b86930b36 0x21d443c84c30056 0x83c435886f10f6))) (q (q (w 0x18aa107c1650f32 0x315c3108ccf1e66 0x40ac43b86290d32 0x162c2cf886501fe) (w 0xd6e26185870b36 0x2d41a181e12069 0x216c073886500da 0x1844422817b0302)) (q (w 0xe3c0a8800f06b6 0x1e4c43e84390552 0x21d4261887902ca 0xac107886f10f6) (w 0x374c07f85c8816b 0xc441aa8bc70a52 0x28345d283b70e56 0x140c39b83eb094e))))))) (q (q (q (q (q (q (w 0x128a073c45d08b2 0x2194135806d00fe 0x21140bd818110b6 0x1d4c007835b0c22) (w 0x21d426180b501ce 0x21bc21c82a9071e 0x5943c9887d10f6 0x1e64015820f10f2)) (q (w 0xe2c4c4407f82ca 0x1a2a05ac25504d2 0x12e20e8ef50096 0x156411580470d15) (w 0x2c1c43b40e78096 0xb2c175819d0372 0x39c4be812102a3 0x1cdc05a804b0ab2))) (q (q (w 0x1dd449f802b0a06 0x234a025c87b055a 0x9ec1358e8100f2 0x14c02680470d16) (w 0x140c39b84150ab2 0xe8a026c2ad0056 0x219481580798b3e 0x3c0db843b1fd2)) (q (w 0x12c026897d02a2 0xab43c9802b10ea 0x1fc49f887b10de 0x6f2025c77502ca) (w 0x12c163813b1646 0x59403f82ad0f32 0xbdc43e404b8e6e 0x1fe015804b009b)))) (q (q (q (w 0x4cc090898108bd 0x39e0158c710aba 0x21e4432859f206d 0x1fc073887b10d6) (w 0x2f0c281855d1a6e 0x1fe025802b0e6e 0x221c81b856b0b69 0x1fc47188a911ce)) (q (w 0x34dc5e182f701ce 0x21ec28187370aba 0x1fe025802b0172 0x72443b82a10435) (w 0x21942cf8ca10b52 0x2d417b887d10f2 0xe3c281854f07d6 0x21ec03888750552))) (q (q (w 0x2f1c29180b900c6 0x31c439b8bc300fe 0x18e015804b0aba 0x254c3ab862f0c81) (w 0x18c63383050416 0x31c417b8d370a9e 0x1cdc02580b90aba 0xd22025c02b0a06)) (q (w 0x21f41398ba50e82 0xcda031c02b0a06 0x3742c2407f831a 0xa7c3168d07005e) (w 0x2d634b869910ee 0x274c41b822f1e89 0x97c3c683650716 0x39e79986ff0d8a))))) (q (q (q (q (w 0x39c05a85870d25 0x130c32985030e6e 0x2d60158bbb10de 0xa7c60e832717f1) (w 0x332c14c843081cf 0x89424b8fb30ff6 0x3ccc37f825f0db2 0x486261869918ae)) (q (w 0xa7c017848101cd 0x27cc22f812110ee 0x2d439387410eae 0x21f41cc86530eea) (w 0x12c5dd886f0f26 0x18fa017c87b0056 0x24b451983650392 0x1b942098559021a))) (q (q (w 0xbc01585030e6e 0x21d4025825310d6 0x161406e8d06805f 0x140c39b80e70eae) (w 0x21da05ac62d0056 0x21ec65280b50ad6 0x156c536879110fa 0xac017804b0a06)) (q (w 0xe42d6402f90d6 0x3b466586110ada 0x144439b813f030e 0x92c43b84c303d2) (w 0x2eec437887b10fa 0xe6015802f0096 0x15647f684191305 0x2d60f48737178e)))) (q (q (q (w 0x1b40cd82771491 0x9ec4db80b50012 0x21946ba83a706ca 0x37a442d80390166) (w 0x12c5dd887b0a06 0xac017886d10ea 0x21b4022887a8073 0x12c45e3404590ea)) (q (w 0x216c1838265050e 0x26dc67187530ab2 0x1d4437284131bd2 0x21b4022887d0072) (w 0x1cdc43a886f10f6 0x12c0f48bbb0a06 0x21f201cc02b005e 0x2fe42c3887b0746))) (q (q (w 0x6cc1098021004a 0x160c373899b04aa 0x10ac05a90350e5e 0xe41c782a90f26) (w 0xbc02581e90a06 0x38c65640218056 0x30cc1db85310073 0x329443e88770d32)) (q (w 0x1e44015858310f6 0x156c536823b178e 0x140c025802f0042 0x235443b40218056) (w 0x3f0c0ce81b917f2 0x21ec156843b1bca 0x21942cf8fca805f 0x24fc036c87b0986)))))) (q (q (q (q (q (w 0x12c5dd886f0eea 0xe2c3c640b58056 0xbc0d885070dca 0x2d421d834f1bca) (w 0x94c156893f10ea 0xac02587370eea 0x40c1a640b58042 0x11e480d8789001e)) (q (w 0x1a0206ec1e90562 0x140c2ad864314da 0x4860f58e9e81cf 0x8406e80e70169) (w 0x3192010c02b0096 0x148c09989531302 0x94a025cc710aba 0x228a05ac0210f2e))) (q (q (w 0x2c3206ec8a503ea 0x21b44e3807f02de 0x4ce068802081cf 0x39a0a8c9a11851) (w 0x21ac4e383a70462 0x5be07f902a82cb 0x6361958691074d 0x4cc04b816d10dd)) (q (w 0x8846168f328267 0x84099826082db 0x167c432413390ea 0x21f443a84b30c22) (w 0x1c422784e902fa 0x3a2c007804b07b2 0x36c2ae8d370a9e 0x1e3c28187370266)))) (q (q (q (w 0x4ce05a802b0042 0xb8417581b7178d 0x11e415882c712fa 0xac05a81330f2e) (w 0x843ca80210e6e 0x21ac05e88788043 0x2fc43640b58042 0x2f6213886b0042)) (q (w 0x1ec099cb2110ed 0x8401587370a22 0x2eec43580bd10de 0x21d443d80b50056) (w 0x2e941b2824880f7 0x130c1498d6f0d8a 0x21f4437886d0ea2 0x2d643d84270042))) (q (q (w 0x21d2026c04d0055 0x21ba026c04d016a 0x2d60268045808a 0x32434b89d70e39) (w 0xaec799819d0346 0x2f67878e210e8e 0x144456382df0c29 0x37dc45540c98056)) (q (w 0x17142e889c5104a 0x60443280ff2056 0x1824261875f024a 0xfbc2ac8bc706b6) (w 0x1fdc40680c907d6 0x91c0588877017a 0x1cdc18488791df2 0x130c53885030a22))))) (q (q (q (q (w 0x326010802b10de 0x21dc07fc62d067d 0x40543ea83b70d32 0x20743f88813108e) (w 0x130c1c6804f01da 0x408c5fc40ed8ca6 0x104c5068fc3076e 0x1cdc2ac83eb0832)) (q (w 0x16e4266417d8a06 0x18b41f1833e8337 0x3f0c4d641b38a06 0xad471c89850686) (w 0x408c0cd85470366 0x216c0be811f178e 0x5ec0c0818510ca 0x14cc281877501da))) (q (q (w 0x324015886f0042 0x1ec02680b5071e 0x38c0cd40b590f6 0x12c432859f1416) (w 0x15745e1854f178e 0x842818737016a 0x136026807b0056 0x21d203dc80708c5)) (q (w 0x2d6068804d809a 0x30241d38fb11d95 0x25c064cc8b009e 0x8405a886d01db) (w 0x2d6026879710de 0x5f6436807f10c9 0x157401684cd10f9 0x1343c78021016a)))) (q (q (q (w 0x2d52026c8750056 0xacc4a081c50166 0x1343ba887d10f6 0x2ce06880210056) (w 0x1dd443d80b71281 0x13405980d10042 0xa52059c775127e 0xe2c05ac96706f2)) (q (w 0x5741db80831906 0xd3c6f2819315a2 0x15b42c3859f10ca 0xac1c68ccb0c22) (w 0x2c453880f310b6 0x2d205bc0210986 0x20c506838b07de 0x166c568815d076e))) (q (q (w 0x29c409185870b16 0x5ec01084c30162 0x216c0158de5069e 0x20ec05b802101e6) (w 0x320c2b840b5816e 0x167c4328ad1076e 0x332c308856d0b0e 0x2de2618533071a)) (q (w 0x156453581f11a21 0x283471583eb045a 0x5741db862d0106 0x161c0ac8ad116f6) (w 0x130c28187370246 0xd3c0158de502f6 0x2dc43c80f310b6 0xac010886b016a)))))))) (q (q (q (q (q (q (q (w 0x21ec05a80b71076 0x94c059802b10d6 0x21b205ac86f009a 0x84059886b041a) (w 0x2d643780b50f2e 0x33fc165862f02a1 0x254c105804b12fa 0x2eec6338d370a9e)) (q (w 0x2de28187370aba 0x8443680130191 0x1343af80b7016a 0x1b20a8c0b30056) (w 0x2d40a8879717da 0x134059875f016e 0x1d7c05b886f0056 0x21d4026802b0166))) (q (q (w 0x1ea036c833009b 0x271c52881a303fa 0x156c436851112f6 0xaac39b86ab07d6) (w 0x1b4435892d1466 0x134015823b021a 0x1b602687990042 0x43443586dd10f1)) (q (w 0x117c53683eb0476 0x25f429585af08f6 0x1cdc355864300da 0x13401585030ab6) (w 0x13405c886f0042 0x329468440218056 0x474007887914da 0x156c28186430476)))) (q (q (q (w 0x19f4253806280db 0x1aac05c806d0ca6 0x4740078af70e6e 0x156c28186430476) (w 0x860158021009a 0x21d44368ee110f5 0x18e60e8bf8809b 0x172c3c787930099)) (q (w 0x1b643e80210be6 0x59203dc0dd1151 0x21b443a8097058a 0x108c036807b0a22) (w 0x1ee01580210be6 0x3d479987cd0fe5 0x1a647c68b0d049a 0x249443b83430182))) (q (q (w 0xac288806305ca 0x17e42fb845f010a 0x5412888650042 0x6140c0858710b6) (w 0x130c665812302f6 0x172c435887510f6 0x1ec03680210be6 0x8203dc07b0f2e)) (q (w 0x17cc02240b3875e 0x78480d40458042 0x21417c89250686 0xaa40bd818510b6) (w 0x172c7e190231996 0x842fc85f708be 0x1141c7887b0872 0x108c015807b00da))))) (q (q (q (q (w 0x1ee5768864808b 0x1b401085cb008a 0x11601085f310ea 0x2165e38977001d) (w 0x17cc43680970319 0x17e42fb845f08c2 0x1e5c059806d0042 0x172c0264045808a)) (q (w 0x326a026c0210be6 0xa5c1d340b3854a 0xabc23e80b310f2 0x171442d84b317f2) (w 0x21946e3860f1bca 0x21b443b818700fe 0x134339806d0b96 0x17e42fb845f008a))) (q (q (w 0x17cc43a802b0042 0xbc43240b38042 0x172c43d8ccb0302 0x11401085f900da) (w 0x2cc3cb80b30056 0xbe01085f310ea 0x11601085cb028d 0xa22036c4270099)) (q (w 0x21e2059c4c314e2 0x18c07180b301fe 0x3f0c2fb8503183a 0x1b4022818110ca) (w 0xbc43d85f90056 0x1b443d81330042 0xd3c1724045805e 0x1b642d88651bca)))) (q (q (q (w 0x332c079817b0302 0x172c3ba893f10f6 0x117c022804d005e 0xac01085f90bee) (w 0x21b2026c0d1008b 0x2064420863b1e2a 0x11437a84610fde 0x12d42fc85f708be)) (q (w 0xbc306858b0c1e 0x1e5c02680210b96 0x25c436404d808a 0x1142f9804d0f2e) (w 0x324436404d8042 0x216c0c98b7a8167 0x37941a78dc700c6 0x18342c3859f10ca))) (q (q (w 0x108c2e585030166 0x1e3c026887d005e 0x842fc85f7008a 0x1b4436402f8056) (w 0x5ec04b81850302 0x17cc015804d005e 0x842fc85f708be 0xbe01085f310ea)) (q (w 0x11643e8d4310dd 0x1fdc3fc8b470535 0xe9c1d0837318b6 0x13c604832b1eea) (w 0xac307804510da 0x17dc22f84610b96 0x13601780210bf2 0x17dc22f80450055)))))) (q (q (q (q (q (w 0x18e01780210bf2 0x33dc1508475089d 0x1b603880790aba 0x143c0718b0d10d5) (w 0x15742e280fd1346 0x117c017886f07a2 0xac01085f90bee 0x38c694887680f3)) (q (w 0x212059cb0d0ad6 0x21ac21c838f00da 0x1e443280b3128a 0xe642f985030e6e) (w 0xf442ae887b0ebe 0xbc026806310de 0x842fc85f708be 0x13602687970056))) (q (q (w 0x379c2e280e30131 0x1344bd887719ee 0x17e42fb845f008a 0xbc437855d0042) (w 0x61c436404d8056 0x3f40a58cf080c7 0x2194270804b095e 0x6042ae83d110b6)) (q (w 0xac026886f030a 0x17e42fb845f0e6e 0x532025c02f0042 0x37944be895308ea) (w 0xf4423d8c730a52 0x21bc2ae8c671a86 0xac28187370096 0x17e42fb845f0be6)))) (q (q (q (w 0x36ca017c02f0042 0xbc43a404b83d2 0x21ea010c0210be6 0x21bc010887f19be) (w 0x136010887e805f 0x40a4620406d8bba 0xfdc4b740799032 0xb5c38a87190736)) (q (w 0xe9c6de85170462 0x115c306807905ea 0x183c25a88191096 0x21f203cc61916ca) (w 0x1e404cc86d0f3a 0x183426284b502e2 0xbc37a806d0c1e 0x30c16c402f809a))) (q (q (w 0xbc438406d8f62 0x1e60c3802f90de 0x2ce1c0825f0efd 0x20dc08784ef1619) (w 0x24a412f86d11db6 0xe945e78b770706 0x2d1441b8e76816b 0x12f405bc383161a)) (q (w 0xb4a060c5dd0c12 0x2514435810905f2 0xd5c05a80c990da 0x181c302859710fa) (w 0xd5c0cc40b590da 0x34406080c881a3 0x1e443680b5202e 0x1e6437802f009a))))) (q (q (q (q (w 0x90205acf3d1e89 0x1d2c1bd891d0196 0x35944f2803f06e2 0x1e443840cb8572) (w 0x17740108efc80f3 0x9d206ec02f00f2 0x182426180630fb6 0xbc03c80dd068a)) (q (w 0xbc03c888510de 0x18e736804c805f 0xe0c3628eb71db5 0x1e631685dd16ee) (w 0x115c28c82e90a39 0x11841f7805f165a 0xf945b0842d0866 0x130c01e40dd876e))) (q (q (w 0x192401880dc807b 0x16242bc40318c96 0x1d2c61383290b9e 0xf043588b57165a) (w 0x197c0ff84330772 0x1a5c0188627199e 0x2c474085211e7e 0x130c31882470d8e)) (q (w 0xc2443d802f10f2 0x339c437804d005e 0x3bac4784031809a 0x21da058c8cf11ee) (w 0xb5a06ec8791dd6 0x3fdc1e48a771dd2 0x232446386c7034a 0xc405880dd1196)))) (q (q (q (w 0x1482018c021005e 0x67c78140b195ce 0x1a8c4b387e90516 0x16242ca80b10d9a) (w 0x2e3c30487e50b0e 0x3761ab84c30bba 0x28e15b80a31451 0x374017812f10d9)) (q (w 0xbc02680310ca6 0x376673887c8063 0x21bc43d804d0062 0x3ce2ee82c28063) (w 0x822018c03104cd 0xfbc54840fd833e 0x26207fcf110da2 0xc40268e6d19ce))) (q (q (w 0x4be01780bf0063 0x23ec017809f0061 0x12d4249409f8042 0x2ddc58680b70a2e) (w 0xc404f81338b2a 0x4cc37a8bf0813f 0xc42cb812f013e 0x13480b80c0813f)) (q (w 0x2da04fc031013e 0x232c05bcb770d9a 0x1e7401088cf0b2a 0x165c46680bf116a) (w 0x1a4c26080b6817f 0x8446780bf1196 0x3b042468c48816f 0x2ddc1c186930f6e))))))) (q (q (q (q (q (q (w 0x1bd42d182b90aae 0x233c05f80bb016e 0xc40968021013e 0xa047404031805e) (w 0xf3c808409f8d9e 0x210c0d18c2d1016 0x3ccc31d8f0f163a 0x166c3a182210576)) (q (w 0x18bc06a40b78b16 0x34bc6a18cf708be 0x377470c81050afa 0xa7c32540bb8a06) (w 0xdc46b385de817f 0x342481880ba8183 0x140c2ae8b9d0a52 0x17c46d840bb8e7e))) (q (q (w 0x369c25640d58bda 0x406c3378413001e 0x18b40f483250e16 0x3faa082c29f0e7e) (w 0x27d4438412d8d9e 0x9747258af8825f 0x1c401941338702 0x45408787b08067)) (q (w 0x73c06b8206828f 0x17c481280d48297 0x546039832e829b 0x4aa0b2c8c31f89) (w 0x29c33782270dd2 0x18b414f873d03d2 0x7e00f88968257 0x10a202ac2a900a9)))) (q (q (q (w 0x10ac16782a9072e 0x63669289de82e3 0x1a5c05fc62d017d 0x7a414f866e8327) (w 0x52419241998c5a 0x1cf415481e9054a 0x2e3c5ff8a848293 0x12920cdc7431be2)) (q (w 0x19bc48d857b0e4e 0x24cc7768764833f 0x387473141a38e86 0x7a473f866f0e5a) (w 0x6ce06d87390db6 0x1c146e086c91391 0xfac74141bd8e0e 0x192c12a86c283e3))) (q (q (w 0x24146a741f5843a 0x14422f41fd8d8e 0x135c22f4051970e 0x8367748b1c8413) (w 0x2db2107ce551671 0x174c52d421b8c06 0xb443b42218b9a 0x2b8416b422790de)) (q (w 0x1822115c7190c4e 0xa7c03c42319262 0x21d443f88770e76 0x1e6211856710f2) (w 0x18b420f8dad0a55 0x21e443b887d053e 0x38c03c88730a06 0x3bea03cc2b905b2))))) (q (q (q (q (w 0x21fc43b81938326 0x67403c823b90f2 0x8ec19e4079938e 0x271c0ce851100f2) (w 0x3141bd8f4480f3 0xec16d8e79047e 0xedc5978a0d0f7e 0x21941ab85c70a5e)) (q (w 0x21f4439850319c2 0x1e40d48b95067a 0x21ec43a887f10da 0x271c16c801b01c6) (w 0x4ca01dc5110572 0x21ca03cc2b904be 0x21d443880030062 0x2d201dc4230076))) (q (q (w 0x32c4f28079106e 0x21d443f84c306e2 0x3a0201dc03b10f6 0x3eaa03cc25f19f6) (w 0x21f462a85c706ae 0x3945ca869b10ca 0xae44e382d9035a 0x1bfc00a886d0d2e)) (q (w 0x3cfc3f987dd0fea 0x359205acf790986 0x1fcc3d880b500da 0x3cfc7978f79005e) (w 0x54363807910e6 0x21d443f8cb10986 0x108c15c803b10f6 0x1b342ec87788077)))) (q (q (q (w 0x4ac154810480f3 0x219420587a2816b 0x2f1c6778ce110b6 0xe4c7028873005e) (w 0x21ec4a2886d0212 0x7a443f842310ea 0x21e4736803b10d6 0x2a0a017c87f10ea)) (q (w 0x39b43638cef171e 0x21fc261802f0c26 0x21c2017c87b10ea 0x51c35140318062) (w 0x2e3c4948b451aba 0x5401dc5dd0706 0x21c116401590d6 0x7bc0f9875500ea))) (q (q (w 0xadc051819d1a0e 0x140c39d82d905ba 0x1d616e8df5178e 0x28343168131152d) (w 0x5641db83e70106 0x38c5fc82e502ba 0x2c41d886c500ea 0x102c1ab8bc719ba)) (q (w 0x33a442d88650b0e 0x17746778ce10212 0x5ec00a818710da 0x21cc39d803119be) (w 0x21fc211887d1b72 0x21e443d802f10ea 0x1d648c886a802b 0x2e3c67489c31ec5)))))) (q (q (q (q (q (w 0x1d0c4f980790bba 0x21fc04f84c3002a 0x5643d802f10ea 0x299467487491bfd) (w 0x148407f85dd19c2 0x21cc01885110d8e 0x21ec43f80151962 0x1fd203cc42310ea)) (q (w 0x2ae443b8c55017a 0x144403c85bf0b86 0xc2479f88730062 0x194c12386c71962) (w 0x21fc261809f002a 0x108c017887b10ea 0x405413c8816802b 0x21cc71a887a805f))) (q (q (w 0x1e643a80150042 0x1b142428ca92069 0x21dc39786990dfe 0x7a402a842b0726) (w 0x3a240ca886b128a 0xcf443a887b0986 0x8443980770a22 0x21b443c8423002a)) (q (w 0x3e3a02ac079012e 0x3f2440340798b16 0x2524563854100be 0x166c40e83ed0272) (w 0x2b42eb8ce907f6 0x130c19e807912f6 0x154288802110e6 0x1dc43a887b0ace)))) (q (q (q (w 0x15621180150042 0x2f4c1278c0d08fd 0x20640de8d831012 0x5e2188017103a) (w 0xfc0ff853903b5 0x1b2c60880a50cc2 0x1bfc38387111f3e 0x1a7c1c686151746)) (q (w 0x334c21880170b36 0x1e402a823907e6 0x21d443984c3067a 0x1dc010851110f6) (w 0x58c1984015802a 0x1d0c15d8b8d06fa 0x3f9470582dc802f 0x197425d865e807f))) (q (q (w 0x1de0f0830e80ab 0x14144cd8265082d 0x1b9475d800d0052 0x664741815b181e) (w 0x1cd43168583053e 0x3744567402983d2 0x21e2ad850319ae 0x2a144b3866d12b1)) (q (w 0x8a474b8341180a 0x342204bce2107e6 0x3e1c43885870ab6 0x30bc43b8081178e) (w 0x9cc0f480b50726 0xe6443d886b128a 0x3712040c7751a8e 0xbf441b85eb021e))))) (q (q (q (q (w 0x20415c83831216 0x21cc010887f0e86 0x546a388790846 0x204066887a8103) (w 0x20600a81af0846 0x27e14681690165 0x3d141bd854d0741 0x359479e8837013e)) (q (w 0x27e15c89a906e2 0x274405386e908bd 0x18b414f81990672 0x2192051c1e90e76) (w 0x8443f80871b2a 0xadc0ce80a2810f 0x21f401082d905ba 0x15bc7cc40a390f2))) (q (q (w 0x386c27c80ef0a3e 0x28c43b8465077e 0x8443f887b0c02 0x21b443e808710e2) (w 0x28e00a88790102 0x259c25f83b90859 0x1dec3bf87490bd6 0x93479083771e7a)) (q (w 0x3a0c05386c507d6 0x21ec316829f0332 0x7a4010887f0e76 0x204436808710e2) (w 0x2642052c01510f2 0x17ac01784bf0df6 0x21a2017c2850bc6 0xddc5c6877d0e92)))) (q (q (q (w 0x29c017839e814f 0x21dc1df83771e7a 0x21c405180e9014a 0x21f404f886b010e) (w 0x2044368879002a 0x21cc010887f10f6 0x21cc010887f09b6 0x9fa017c08110da)) (q (w 0x21ac43b869f03e2 0x3bec0fb836b13e6 0x22c3a1843f172a 0x36e443e887b10f2) (w 0x21e040886d005e 0x1b0c11788dd1b95 0x193434b847d1e66 0x21dc316829f017e))) (q (q (w 0xb440ce801b011a 0x21ec15c8b0d138e 0x22e6dc887d10f2 0x1a640ce80bf10ed) (w 0x23665682dd0d2e 0xa43628d6910b5 0x1cd443d84230332 0x1c0425b82cc8053)) (q (w 0x1b14044409f8dfe 0x3ccc3a08745013e 0x1a6454a8d530776 0x38c01488771866) (w 0x22c4358273011a 0x21c4043887f0e6a 0x14cc6dc800310fa 0x21e4040886d005e))))))))) (q (q (q (q (q (q (q (q (w 0x2a2014c87b002a 0x21c40368d9501e2 0x156c38987490bd6 0x401c14787f3132a) (w 0xdc46b280c11e5e 0x3c8430082b91922 0x1b1c00a8d4710da 0x21ec439802110fe)) (q (w 0x2f1c203402f8052 0x152036c73f19ae 0x1b1c38a871918d6 0x21b4790803f05b2) (w 0x8443f86c71a8e 0x2a8c309408190f6 0x17ac02184bb0f72 0x3cf45f78f4f0bc6))) (q (q (w 0x3a407883771576 0x21ac03688710102 0x3c8443e8877005e 0x1b1c00a8d4710da) (w 0xa4439802110fe 0x1f5c438402f90f6 0x156c38987491032 0x324406090070fea)) (q (w 0x3fdc3638f210572 0x21c2021c02110fe 0x1a5c71885190696 0x36241ce87410e26) (w 0xcb426f8c99084a 0x93430980d718d6 0x265c667804300aa 0x3c840178ff70c52)))) (q (q (q (w 0x18046a3887d10da 0x8443f86c7002a 0xbe014887b10e6 0x353c7a489f313ed) (w 0x1b1c0178ab90e86 0x21ec439802110fe 0x251429a402f8052 0xfcc0fe88f310d6)) (q (w 0xa443d8003067a 0x1e6400a4043805e 0x21fc305801480ab 0xc19e80950086) (w 0xa6017802910f6 0x329458680e30a55 0x156c43c850314da 0x546a3888e805f))) (q (q (w 0x8443f802910f6 0xbc0b988708087 0xa44398043002a 0x34241d5402f90f6) (w 0x29b443b8ca501aa 0x1cec2ad850312f6 0x4b45ac89668103 0x1fdc35b894d0d9a)) (q (w 0xaec2c040879c42 0x1d0c4848a810bd6 0x27dc096894c8113 0x3e7428a808906fa) (w 0x1d0c4f989331df6 0x1d0c4f98c6b010e 0x2044388cc31efa 0x21fc021802f10d6))))) (q (q (q (q (w 0x21ec00a88730042 0x21b2017c8790052 0x5443581350932 0xa421180cd0a66) (w 0xbc6dc887d10f6 0x33402a887e8087 0x156017887b0846 0x3cb40b583fb2005)) (q (w 0x15443688eb207a 0x36e443e804305e2 0xbe014887b005e 0x3cf45f781cf0fed) (w 0x12fc55d83770d6e 0x21fc3638d6f1e42 0xa443d88730042 0x546a3886d005e))) (q (q (w 0x156001833c8087 0x138c43f40438086 0xbc43d88730042 0x30c2fa40818086) (w 0x353c77d8a630cda 0x126c74b80970d8e 0x182a043c3f30006 0x204043887f012a)) (q (w 0x21ec00a802f0086 0x1cbc12240158052 0xc8c10a82110e16 0x7a4152826f0552) (w 0xbe0f48a2a8053 0x1d0c5d48191040d 0x3ccc7768ba28087 0x12e0cf804a8103)))) (q (q (q (w 0x21e369838512b1 0x2e3430b85eb0101 0x31544bf88188103 0x52044cedf16c6) (w 0x21fc48c808b8132 0x21b4014886b0042 0xe2400a887910e6 0x5204ac01510da)) (q (w 0x18c43a40998f36 0x21fa04cc099013f 0x21f2051c02109b6 0x25405180a58132) (w 0x1e8400a409590e6 0x29e73688748147 0x246a054c79b10e9 0xdb46d5814913d2))) (q (q (w 0x21ac4a281e90212 0xf14436826f054a 0x108c00a88790a66 0x98400a40b3812a) (w 0x2d4059887e816b 0x1d0c72e8a308167 0x36e4574887c816b 0x12a05ec0950166)) (q (w 0x1cd415281e904e6 0x2f443f84830db6 0x14cc6dc887d0166 0x542118879012a) (w 0x21cc01083ac8097 0x28e0518874812b 0x256045886d012a 0x49446d80d10191)))))) (q (q (q (q (q (w 0x305c2ee8385129a 0x21fc6648865171e 0xe24025886d0042 0x22c04a886d002a) (w 0x294439409590e6 0x181460040a5812a 0x3c442c58c4112ce 0x20409b40b38e86)) (q (w 0x11bc28883771b2a 0x21fc3a187651266 0x2f5c16a40818042 0x191431483bf0b3a) (w 0x2044388f9d177a 0x24cc3b2846f0166 0x25405283750e86 0x21fc02580150dea))) (q (q (w 0x27ba04ac8730042 0x29639f811d059e 0xd6205ec6290c41 0x9c40dd821d004a) (w 0x29400780bd10ee 0x21ac4a2810909d6 0x21b4137808b0b1a 0x8443f804b002a)) (q (w 0x9604a822f10e6 0x9400a879b014d 0x29e439802110fe 0x29c43e87430ccd) (w 0x8443f8095004a 0xccc1e3402590e6 0x3a5c1f983410452 0x3a5c3f887e7053a)))) (q (q (q (w 0xcf41f982290682 0x318402580250006 0xe2204ac86d002a 0x1634435894504b2) (w 0xcf404a886d002a 0x3184012804b0006 0x1ff204ac01510da 0xe7c49e87b10312)) (q (w 0x26ec08981270742 0x324458689c70036 0x29e00182b91eda 0x2cc7a684950345) (w 0x24cc1ba80971032 0xfcc11483411d2e 0x1c10d40c18006 0xfcc48b8ab51436))) (q (q (w 0x86c6f640c58006 0xfcc50582d90197 0x32c11b40cd8006 0xc1f985fb1cfa) (w 0x30e06280cd0186 0x30c0f6803718a1 0xf74599845f0dc2 0x3141f980cd01c6)) (q (w 0x166c0a2842c806f 0xdc43b40c3897a 0x29c435827310e2 0x5437a80c110fe) (w 0x159c03f839902fa 0x30c29984230c02 0xfcc001833d012a 0xb6201bc04b004a))))) (q (q (q (q (w 0x13fc5fb82d7107e 0x88448189170e36 0xfcc03f80c3006e 0xc19e80950182) (w 0x5437a804b004a 0x54060887f0252 0x12c0128003067a 0x38044e64037812a)) (q (w 0x61c19540a78e86 0x94001833d006e 0x50c0d140c1812a 0xc1148e97012e) (w 0xcac06088750fa6 0xc19e8095006e 0x9600a804b004a 0xde43e80990115))) (q (q (w 0x25341db90111429 0x305c2ee81c3070a 0x19e47e1816f171e 0x5437a857f0c5a) (w 0x219421180310e86 0x9443c80371992 0x1ed2025c02110fe 0x3d402e87cb0086)) (q (w 0x212415e801d1cf2 0x69478782d705ba 0x2ea40c889dc803b 0x371c5d940438e86) (w 0x8943f385dd0b6e 0x69478789190086 0x5437a804b10ee 0xdc012802110fe)))) (q (q (q (w 0xdac2cd89e08087 0x1d9449981f7003a 0x33242888043020e 0x5437a84230062) (w 0x21fc01b8743004a 0x41a00ec0a30042 0x74436804386ee 0x21fc01b80150dea)) (q (w 0xdc439401d8042 0x12e05b8ba2806f 0x1c5c280820f13b9 0x236c4f1857913c2) (w 0x288c0b08bb31032 0x4946e387f5129a 0x12c0438c170bba 0x9400a86f501fe))) (q (q (w 0x21fc01b8743003a 0x144405188730042 0xc41c4408790da 0x54211886d010e) (w 0x3e7447e403190e6 0x2cc04088711dd6 0xdd43b2893308de 0x9400a86f50062)) (q (w 0x21fc01b8743003a 0x31fa00ec8730042 0x1b444a6403180c6 0x1fac35b859303be) (w 0x1d943db87b90d52 0x17402f82bd0ece 0xaac61a83cb0e86 0x87c01b8f55063e))))))) (q (q (q (q (q (q (w 0x21cc010887f003a 0xfec3f9401d804a 0x17a4546838506fa 0x74001833d154e) (w 0x1e5c00a4037804a 0x17402f8be080c7 0xc7c15583cb057a 0x1d0c01b8141043e)) (q (w 0xcf4436806310fe 0xde012801d0006 0x7dc1b5846f0169 0x1760838efb1266) (w 0xdc040c60101d9 0x740128003067a 0x310a043c0150252 0xd9443583cb056e))) (q (q (w 0x41c6aa805d0282 0x7e4043887f0e86 0x1bd443c80370732 0x74001833d002a) (w 0x12c3fa4037804a 0x259a025c003107a 0x248c0b680610296 0x3c3c30e405d8682)) (q (w 0x2064025805d034a 0xc74b82290682 0x3cc44f3404b87e6 0xfcc00189e1158e) (w 0xa4202ec7f7101a 0x18ec6168843145a 0x2e8c79980071dc6 0x248a043c3f30006)))) (q (q (q (w 0x2f418f80a700c2 0x3a5c11483410096 0xe7a025c3f30006 0x247a030c27d0cda) (w 0x1c42687670dae 0x21c02e87f708a2 0x3ba2003c04b07e6 0x27ac54f8b1d0786)) (q (w 0x1c6c1794007800e 0x21b40308007186a 0xfcc025887f00c6 0x74001833d006e) (w 0x1e00a86f5004a 0x358a00ac5dd0da9 0x31a437f401d854e 0x407c00740258d36))) (q (q (w 0x139c62540378b06 0x13ca025c2a700e6 0x408c0d9405d94e6 0x7a459584111f86) (w 0x18e270820880c3 0x24d461f8dd1001d 0x2e7a043c5030aba 0x22e36981cf070a)) (q (w 0x193a01fc03f10ad 0xac46c4095833a 0x2661508d2c812f 0x262051c59b1c45) (w 0x28b43074099833a 0x37ec0e640a78ba6 0x407c7318731001e 0x17205ac3d70a5e))))) (q (q (q (q (w 0x1a5c24f405d881a 0x3c3c7998587033a 0x295c0e140b79746 0x30654c862d0cf6) (w 0x30e2f28cf51f29 0x1664520846f0485 0x32e0978932818b 0x10e010804310fd)) (q (w 0x16842c780171509 0x18844998b0f12b2 0x2e443880430c52 0x21fc003886f06ee) (w 0x38481340438042 0x157c06d8073046a 0x3347ac885a819b 0x32c1bb804310ee))) (q (q (w 0x1c43780b910f6 0x21ec822802110fe 0x1d2065c09f0087 0x21d4010887f0052) (w 0xdf46b9861c8053 0x2f477d89090d4a 0x17743a1802910f2 0x89c010887f10ea)) (q (w 0x21b4021887b000e 0x8443f8c230196 0xa6439804310ea 0x27c021c79b10f9) (w 0x21ec014887d18fe 0x29ec43f402990e6 0x2e443888650042 0x27e003886f10e6)))) (q (q (q (w 0x27c6a38d9510d9 0x21cc432802110fe 0xa84316842e813f 0x2e54271887710f2) (w 0x21bc2ae80290dea 0x377c4388503000e 0x21fc04f88750bba 0x2f643988650042)) (q (w 0x111c2a780630215 0x1c41ec8c651a5e 0x30fc04285b31b5a 0x1cfc08482a90176) (w 0x39b443680290dea 0x21f4281886f0aba 0x377c43880bd008a 0x21fc04f88750bba))) (q (q (w 0x1c43988650042 0x1c6585886a808b 0x21e2042c02101a5 0x21ac0428c1509ca) (w 0x377c438855d008a 0x2194014800710de 0x21fc04f88750bba 0x252a022c8730042)) (q (w 0xe5c2858a7300e2 0x327420684dd1896 0x157c010887f054e 0x1c6439800710de) (w 0x12ec0fd8ba110b5 0x2aec7a78bef0b96 0x21b41bb8f211e7a 0x139443e8d470b82)))))) (q (q (q (q (q (w 0x1c443c86c709c6 0x21fc003886f0abe 0x11401488730042 0x1dfc4a2817880e3) (w 0x1cbc27886c51926 0x1774435894703d2 0x8443f807110ea 0x21cc20682a70ca6)) (q (w 0x2fd2042c00710de 0x7245b3409f96ba 0x103404283831db6 0x1774003886f054e) (w 0x8443f807110ea 0x196442c408590e6 0x21c32a80c910e2 0x21b44358f5f06ae))) (q (q (w 0x265443e83770706 0x1774042887909c6 0x1c437807110ea 0xa4439802110fe) (w 0x2bc44284029808a 0x158406d83971b0a 0x1cc0e38408808b 0x38c40ab885b0106)) (q (w 0x3a3406c817b0306 0xc5c1bb83a1194a 0x9cc167886d1656 0x21ac2b1873d03d2) (w 0x114005800d151a 0x21bc43a87bb005a 0x21f437a8533000e 0x95a005c02901d6)))) (q (q (q (w 0x1754017886b0232 0x1c43780db0016 0x1840be400b8052 0x21d4016887d02e2) (w 0x21bc075802b0f2a 0x39a006c029000e 0x21ac3cb82b91d36 0x89c3ca8875001a)) (q (w 0x2c43f802b0a22 0xa432980eb10fa 0x158c4e7400b800e 0x21d437a8003067a) (w 0x3601488750fa6 0x66a022c0b31265 0x88c42d8185009e 0x288c432804510da))) (q (q (w 0x20c4664883d04e6 0x1444113833d0e86 0x21e4003886f01b6 0x3401485d50016) (w 0x21ac6868aee808b 0x1143a182290c52 0xc438833d044e 0x2c43c80070baa)) (q (w 0xa0a022c029001a 0x13c1d38c090b36 0x61c1e68ced014e 0x3437a800710da) (w 0x144419e800b10f2 0xa4022887f0056 0x2e022887f0f2e 0x3634c80391aa5))))) (q (q (q (q (w 0x38c2278d59072d 0xf5c3ad8e9909ba 0x2c43d800d10ee 0x21bc29987bb0ac2) (w 0xa4001833d000e 0xa8400688768073 0x3401c8874801b 0x1eec0018561067a)) (q (w 0x14cc003886f10ea 0x36005887b0052 0x219401b806b1105 0x37ec34b84810a92) (w 0x18b41eb8649137a 0xa9c3af800d0016 0x226a01bc00710de 0x166c6098aa10b96))) (q (q (w 0x1dac66087410e26 0x21fc0b8808d0eca 0x1d7c300809b005e 0x1444003886f054e) (w 0x2c43d86991f02 0x3401b88770052 0x3dac5df892e805f 0xbc43582b90bae)) (q (w 0x21dc34c8f8d1e66 0x34005887b006e 0x21fa017c6530052 0xbc015887119ce) (w 0x1b1450f402f801a 0x130401289fd0c12 0x3e040d588970b36 0x18a434c900d0c7a)))) (q (q (q (w 0x9639c809b000e 0xde11b86970131 0xcc05a85870ed6 0x1d7c0be8e9901c6) (w 0xf5c15087390136 0x16443f802510ee 0xc438800d0472 0x21ec014802f10f2)) (q (w 0xce003886f0016 0xde2cf80370a91 0x2194111866910b5 0x21dc1508033006e) (w 0x1c437809b004a 0x21fc00188710472 0x34017887900b2 0x96014800b10f6))) (q (q (w 0xe342cd84c10245 0x208c7998f8112ce 0x8e43148ab30d32 0x22f438f403390f6) (w 0x67400d88231356 0x2c344e3822b01c6 0x21bc1eb82a10572 0x21ac0198877000e)) (q (w 0xc438800d004a 0x21ec014802f10f2 0x2e01480550016 0x11bc2c785eb0465) (w 0x24cc484839f002e 0x53c1bb8b0f1df6 0x21bc05c88710016 0x10c010887f000e)))))))) (q (q (q (w 0x3643d856310da 0x17400bc4e310f1 0x1c437815310ee 0x6e010887f0dea) (w 0xb0c42d85cb03f5 0x5942e083771a66 0x8443f800b034a 0x6c6a3886d10fa)) (q (w 0x157c05c8871001a 0x1ac2012c00710de 0x3c8423383771e7a 0x1b1c0458adf1ade) (w 0x9443b805d10f2 0x6c6a3886d0526 0x157c005800d0dea 0x21bc43a80b910e2))) (q (q (w 0x36010887f000e 0x6e0058f7710ed 0x100c012cf8510f1 0x2c003886f0036) (w 0x21b200dc02110fe 0x2c0a98d471aaa 0x13cc2858b6a8053 0xbe2af873b09a6)) (q (w 0x3ce45f38c250121 0x21dc01788790d8e 0x21ac00d887b0052 0x157c43f8871001a) (w 0x1c43780210172 0x6c8750016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,712789),(2,2433809458033647673338255327482699784019019557975640686596),(3,598069),(5,434216),(6,14429192245),(9,100609676443681),(10,69826371133487),(11,126452361044081),(12,16980287575),(14,8781690628810659381288),(15,27203930345656096844718117),(16,2089175),(17,70126147137343280271925381),(18,1035897736974999593),(19,127008962437172),(21,2089172),(22,132506520821961),(23,76775645023141756283838665),(24,139104395911265),(29,38387564173814434376261636),(30,38387564200849227488174121),(31,314470925933158698354500337670),(33,16175079548),(37,8523409190180961263656),(38,1761406),(39,68725987041312),(40,626462949731893429312716677255),(42,1015895),(43,7969930299079092658311),(45,21104030036372685446239567487525290016),(49,119860794826897),(51,79723788034088),(53,110510113611816),(54,9335083949321189236919),(58,100064081977441),(59,74355948497810652570968104),(60,4612194978517702336585),(61,85770296369246),(62,27203708975712865108738092),(63,68725986828317),(64,563003284634738729),(68,14942434710188626018333),(71,4888650045273899197649841059971124),(72,495452588557656105),(73,9076816018191838306356),(74,1062975421309026341),(75,14228111444),(79,69823915659915023140790327),(80,35737148137504),(81,1837537373954220110),(82,7932969247590541787283),(84,16980516960),(85,563017030543646797),(86,4169401057654660833321),(87,864753254486409257),(88,5131994380165357688429141170045001),(91,69218862368699819735081013),(92,123709488275657),(95,1062976521021718568),(96,4685803660271382081122331114512425),(97,572025879736803407),(98,37782658497119402940866601),(99,1031427681042202664),(103,125907034955959),(106,8449622218285445210325),(110,138546988720213),(111,62126769496105),(121,4685981957011966246948),(123,8560320664684242632789),(124,10469515326),(125,117107988783156),(126,238717171549937672),(128,1013427027636887699),(129,117107988668468),(131,4686036006255144214590),(132,12953575607),(141,1135039063399112893),(144,74357498236005668642414632),(154,38085775512833837402349609),(155,38388006922695450907066412),(157,9076667382909312073768),(158,972895731307323525),(163,218256749289476),(166,8449622218285310992597),(168,70125999545369695016329256),(170,1955571069887046819845),(186,27203967239142594794635270),(187,8449478081103512387636),(198,123314603001753681254866966),(199,53330676359185),(201,8523427176536958017576),(203,81922609283100),(215,15101075582),(216,95118829191208),(218,9335097462319832473640),(219,90718635196456),(220,125905154768936),(224,125905155432500),(225,70126147164355527891656745),(226,1139527816062410804),(236,472950223541218124266982146088),(238,391853303446970375),(240,100617059360808),(241,96218475716648),(242,127005338427432),(243,100616522227752),(244,127005875298344),(245,127004801294376),(250,343044507402265591544284910129212891922472),(256,9408924955616275120230),(261,8449577176790337634356),(262,31133566336094562836340740),(265,6789194543930004275240),(266,8560118009300832780328),(267,8560081975006121230376),(268,8560118003803140194344),(270,8560118009300698333224),(275,132505446154312),(276,572025879065714767),(280,55829847693030856421724327859720822817),(284,508963389251969103),(287,30239120072723),(298,106114751766568),(301,314474553042879642188718202902),(310,77077913371533558714646569),(311,132504104607784),(312,132506789388328),(313,12819292285),(335,128108608659496),(336,128108474212392),(337,1080943082788888617),(339,128108608430120),(342,106115287646248),(344,101717106917416),(345,105565532897321),(353,4685981957011764920356),(355,12282388532),(356,12550823988),(357,12013690932),(369,8449577165794013380660),(371,846777896962129972),(373,828760198978109492),(374,846774597487591476),(375,846777896022474804),(389,70125113998062017532010536),(390,855785096552431766),(394,9076653869361651695668),(396,106115288719412),(397,1080992019110461481),(398,8523224525002509361192),(400,8560320698773867495464),(410,963886877013344311),(413,563017027993190445),(416,572025877320769606),(419,702640714291093596),(423,106115556941876),(424,8855504620655411175476),(425,8191322753160126275721),(430,139100905775156),(431,8560320691626237272116),(433,463909248687333417),(451,666600918867165236),(456,69825297276990),(459,110510717607976),(474,594281042772628935630511308840),(484,55531041890309),(494,8449581680390233628820),(500,574473094970082794893887996036),(538,69827377619015),(539,702630267856805917),(541,7859182271294428389428),(553,314470018574778765169786257412),(568,572024230469156911),(572,968374534258720808),(594,631424986976031819071848169606),(611,508966136420245521),(616,1022420481855356980),(617,76775645023141755612676297),(618,828752501322965044),(620,67103352950395507508174889),(622,123709689569481),(625,69827377897575),(633,628946084029577262529404018834),(637,549493036313665555),(646,1736791),(649,4612194978517433565213),(668,31133049948873632766033936),(671,846777897297674292),(676,68726725287965),(680,999917878962077846),(682,72845197092194933309243432),(689,15101075568),(690,70126147083293487807922309),(697,77078282337941882249027756),(703,1085494519158989007),(705,1040457422299242536),(732,8449581681490282053765),(751,65289927034751441219412030),(759,8449437548705657290792),(773,17114603584),(777,572019281995890735),(781,4990047223805073543605530114949160),(793,8449568153646620778548),(795,1040457422434017446),(803,2292135137996457148764911801876486),(817,463909248888594464),(818,53332152868902),(824,9076770979995400183955),(827,4685981958109330333737),(831,1013427027636887685),(832,68010047306144916779876404),(839,35737752207393),(859,224308895670348),(900,16980385856),(935,463918594066391081),(937,999917328065290387),(941,1031448024424554697),(948,106115287662644),(965,9335020892328060756020),(978,574472188349523076264823423111),(982,1148550411634647238),(983,216055242866692),(984,218254266122244),(986,213858904293420),(987,222652312633348),(988,224851335888900),(989,1753300),(991,9335043396577402855492),(995,15100510272),(1005,16980123760),(1014,18112820773423618009964136053772451846),(1016,216060075294796),(1017,217707194990636),(1018,222105241501740),(1019,224854020571180),(1023,70126147164364328548991125),(1025,12483657775),(1031,35737819283485),(1033,3252551),(1036,222657145061452),(1037,218259904036963),(1038,217709342736460),(1044,3318097),(1047,131945757745184),(1048,69827377799213),(1054,572025878663061551),(1060,55529901039657),(1073,609138438938101369166222458921),(1098,62126769283089),(1128,17046446145),(1133,314474553005990655443782287404),(1141,131954280570912),(1152,4362526749),(1153,463922444504809545),(1156,69827377741886),(1157,69827377741879),(1163,463922444504735766),(1164,69827377766455),(1166,572024230469492798),(1168,1112516666678870180),(1169,18611220419660878860834362446597111824),(1171,67624126308374),(1172,69825297047574),(1190,69827377872990),(1193,968384434159108228),(1194,101709120962600),(1196,69827377872958),(1197,572024229194113079),(1199,1112492474402766900),(1202,137997232881726),(1203,3320765255823988736044),(1206,959370087072161844),(1208,1013428127953821748),(1213,7969952775289411379241),(1214,117107988676660),(1219,139100905914420),(1221,140200551833772),(1223,56826302378620841930293300),(1227,572019281996062790),(1229,77077544414123640489361580),(1233,7969952819276588228756),(1236,571992890495352870),(1240,33854018585810625662386222),(1241,69823350833184),(1242,15905824890),(1244,572019279445549097),(1246,76171182117838041390874820),(1256,9335097462319832735908),(1265,69827377856604),(1269,463926291520200745),(1275,572009384579162156),(1280,47833118335026),(1292,1022420481855488052),(1293,8389361747),(1297,563017030140936269),(1298,8449599694788474601619),(1300,69825297104947),(1307,8560320698775009263749),(1309,1148524020133584948),(1310,563017031214735452),(1315,9224480046622218576019),(1319,9076811516241478590614),(1321,9335025395928627650612),(1326,572019281593335881),(1329,495452589698629654),(1334,8523409190731657134287),(1336,563012081197359145),(1337,972895730301067411),(1345,279807697290302658488111005712),(1346,38387490413869084560539692),(1347,14295203927),(1350,69827377684535),(1356,1040457422299799716),(1364,9408708773487305965734),(1366,279804977871408416812916228142),(1367,3800452665382795665449),(1370,463918595878494230),(1371,9076843046387410083975),(1374,1139516820879081524),(1376,1085494519158644788),(1383,69823436044574058253271172),(1385,77078282130749906077515828),(1389,22542538678277),(1394,56631627399206),(1406,1753173),(1415,8523358240),(1419,508942496181780497),(1422,55528894382121),(1424,563012082606710825),(1431,508960089106317320),(1433,986407079945412756),(1436,31131979875570177766735876),(1437,8560320698774203703348),(1440,572025878662610973),(1442,69825498669118),(1444,86321663098932),(1446,1130522268155822230),(1450,62126769381408),(1453,139101174472756),(1460,65289669010055925983150215),(1467,69826371133495),(1469,4624934147632914851794180778467380),(1472,15100526704),(1475,1139531116745236676),(1477,7859141735599918260276),(1479,8523620411),(1481,563012082607079492),(1482,69827377897573),(1484,15053106181727964635217),(1491,508963389318750249),(1492,69827176046639),(1500,33853243727977340482420752),(1501,1040453574143418569),(1504,855785096552194183),(1506,4362412049),(1507,118209782145156),(1514,59380540940324),(1525,55531578957860),(1526,959372835784204340),(1527,572019281995743270),(1529,454917444139106381),(1530,1071983720276877513),(1535,68727664844845),(1536,69823350923296),(1540,4362559520),(1543,9408884439714383716527),(1546,1040449725718405270),(1553,116556756394081),(1560,27204004132632391682940934),(1561,131956697178180),(1565,106115153920052),(1567,7969961829224622252167),(1574,463922444504588329),(1575,609133602681357536392912232594),(1579,563012082606932016),(1581,213859374194732),(1586,981902929958609095),(1587,968391031362986036),(1591,68726725247067),(1593,972894630654926900),(1599,16980516928),(1603,563005485335814217),(1605,53331616145440),(1610,8117540287063193264262),(1614,1040455223679312073),(1618,123709890928846),(1625,69823350890528),(1636,69827377766429),(1637,508960090515644448),(1645,69825498578973),(1648,572019281593180189),(1651,69827377766485),(1652,508960090515800137),(1654,53332153073729),(1656,9076770979996407218326),(1665,563003285842878496),(1675,1139511871331786804),(1676,959370085729984564),(1678,8781695141208057897161),(1679,69823350833169),(1682,53332421566486),(1685,9335178530960543547549),(1688,70126147164364874680680500),(1690,572025878461554743),(1691,9076798002144061571207),(1695,9335137996365948010660),(1696,4686035998007800373303),(1697,1139528917520589001),(1699,15101075580),(1701,62126769496081),(1703,572025879736934462),(1710,572019281593229374),(1714,571992890495352854),(1717,1135039063399170237),(1723,67405584369311056089612424),(1731,109407917236306),(1732,4362469405),(1738,8523358237),(1739,6936804524215376068660),(1740,30829748465705265861550086),(1741,9334881264242776244252),(1743,1112492474402897972),(1744,65289853509024612403519621),(1745,423386197419933718),(1749,8523251547150365376678),(1750,139103053717710),(1754,38386715538020300621275180),(1761,423386197889835030),(1775,53332622876701),(1776,69825498619933),(1778,117108525670452),(1779,1031442526463664276),(1784,572025879535558743),(1785,1148550411634647175),(1789,76171182117838041390915780),(1795,1139534415213011092),(1799,990910679572701236),(1802,495452590638293065),(1808,3959857172),(1810,454917440850173957),(1811,125352849416305),(1812,563017029335531597),(1816,10469515297),(1817,563003284634443793),(1819,3984951635166512840726),(1822,8523538487),(1826,574473397201542205999301558324),(1830,307043285955912527111399260236),(1834,454917443333464069),(1835,4612240023311276949550),(1836,572017630178107414),(1842,53332622811168),(1846,8523620417),(1853,2656412220204165152772),(1865,29017651170518961356374044),(1867,572013783632502857),(1877,8523355139278918459429),(1878,51682885427219),(1886,463918595274448951),(1887,30830929165428868883472390),(1896,122604070346807),(1897,508963389520404559),(1901,572008833883758630),(1911,463926293466570784),(1912,68726725238869),(1916,4612194981816908029993),(1917,8523849836),(1920,572010485164728400),(1924,8302034750498370273430),(1927,3959857188),(1931,572010483352526877),(1933,454917444138770437),(1940,14646962515047495122948),(1941,1787975784867209222),(1942,62126769553449),(1945,8389492795),(1946,508966138030661649),(1948,4685981958111276490793),(1950,62126769553453),(1951,62129789599789),(1955,4685981958108659130390),(1956,563017031214809165),(1958,1819524072808636460),(1959,572019281995808830),(1961,53332488618047),(1967,572019281996005414),(1971,53332152950839),(1980,69826370822199),(1982,563012081533165641),(1983,572019281996030007),(1984,68726725288027),(1999,67625804152854),(2007,2535578529251835695787277539459116),(2008,563003284903239712),(2009,62129655373895),(2024,17114603632),(2026,70126220870269782511984775),(2029,9076811514592278274198),(2039,1783487578738401321),(2040,13429788191944442880044),(2043,572019281996062765),(2046,77077913371533560258347208),(2047,69827377872951),(2049,217707664891948),(2050,1148524020133707828),(2051,572024230267854903),(2054,563012082741321796),(2057,807167736395659413863899660294),(2058,98531217821736868141146180),(2072,8523364153085176357047),(2078,563012079385419817),(2082,16175079488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x154005897b044d 0x343dd856110e6 0x6e43a800710de 0x1d6c26e83d70181) (w 0x2c2b0897b10ee 0x343dd887300aa 0xa643a800710de 0x15400d84e310f5)) (q (w 0xa443c800d10e6 0x325401a80648067 0x1f2c00285bd040e 0x400c71881550f7a) (w 0x5ac0c1837318b6 0xa4c7968d8902ce 0x1584001886d11d6 0x1c43788750f76))) (q (q (w 0x15400d887b207a 0x16005800d10e6 0x21d40028033035d 0x21cc01488790e9e) (w 0x25ea002c00b001a 0x21dc003886f0aba 0x21fc0028c230016 0x21b2006c8730042)) (q (w 0xa63ed801b9cda 0x1443e802110fe 0x308a006c873001a 0x1c437800d005a) (w 0x8443f800510f6 0xa4002400d90e6 0x21f4439802110fe 0xc062400d801a)))) (q (q (q (w 0x3402a80070016 0xa4113850c8053 0x36003887b001a 0x1d4c1a98565001d) (w 0x12840f984ab0546 0x2fd431b84d30d8a 0x1c437840d0cf6 0x3401086f5000a)) (q (w 0x21dc00b80298016 0x21fc005800d1642 0x21fc00280750042 0x4f46bb402d8042) (w 0x29cc5678b870bfa 0x157428190311776 0x1bdc7a94033881a 0x1c6428b87790c7a))) (q (q (w 0x212458e82dd0e2a 0x69400285dd0586 0xcc438800b001a 0x14300800710de) (w 0xb443e802110fe 0x2e1c03184448067 0xf2410640378aba 0xfac151803710e2)) (q (w 0x265c363865f076e 0xc6c3148ff713d6 0x21bc43b803310f2 0x21fc37a8005000e) (w 0x21f4005800d0042 0x36840074033805a 0x144632867100c6 0x350c6f383d7170e))))) (q (q (q (q (w 0x3fbc07e40378aba 0x3c47958e7b1672 0x3d7c0ea803f01d2 0x21c42ee8b8f002a) (w 0x1b1c151809d006e 0x1cfc019802910f2 0x1bd4002800710de 0x2c006802110fe)) (q (w 0x56439802d10fa 0x140d2838301e5 0x34439802110fe 0xa600a886b0016) (w 0x21bc014809f10ed 0x8443f8005000e 0x9400a886b10e6 0x8443f801510d6))) (q (q (w 0x3c0200ac00b10e6 0x1b1405188630df6 0x20f46f888770fee 0x40f40028b210186) (w 0x1c4378eab1e1e 0x2c006800310e2 0x152012c01500aa 0x2c00680151642)) (q (w 0x112427a8d868053 0x6fc24080231336 0x26f432481c31bf6 0x18b41eb8a99181e) (w 0x21fc01488770cf6 0x1c437873d004a 0x21c43af80050dea 0x154005800d0006)))) (q (q (q (w 0x38c05b4023802a 0x21c41eb80551c42 0x1c43780150006 0x13f40af8578804b) (w 0x18343fb8967031a 0x28c63740298bae 0xa0426087f712ce 0x8e481e87010dfe)) (q (w 0x3be443b8025000a 0x2c00a8055001a 0x1d8c5cc8608805b 0xb436587f70146) (w 0x21dc0128239207a 0x3401188791df2 0x542eb800b00aa 0x28c014402d800a))) (q (q (w 0xa634f87f71cae 0x73c31380950405 0x1a5c0148281174e 0x21dc1eb8025005a) (w 0x8c43c8ef90472 0x21c4002800710de 0x154006903d0006 0x21aa003c00b002a)) (q (w 0x3400a8007015a 0x222002c00b000a 0x3a5c54240078316 0xd74695400b9c2a) (w 0x14049400d800a 0x8e26a800e802b 0x7d44b68ab7001d 0x160c190847d1ad6)))))) (q (q (q (q (q (w 0x1cec316829f017e 0x9600282ad0372 0xa84207806b0895 0x141eb820b0aba) (w 0x219478b8c7e8053 0x34fc43a8727001a 0x6e43cd86b304e2 0x64439802110fe)) (q (w 0x4342ef400d800a 0xb636383711cb2 0x6443980210f4d 0x34dc39d88788067) (w 0x156c4be80d5005a 0x21b40198e070b76 0x21cc010887f0a06 0xce002887b0032))) (q (q (w 0x3cfc3fa80071505 0x130c36386131ef2 0x21e414f8120800f 0x367c4be8865000e) (w 0x21d417781c51432 0xe646a38b5b055a 0x6e4006887b0066 0xa4437802110fe)) (q (w 0x1443e801910e6 0x11e44be85ee800f 0x1c435800d8562 0x1443e801910e6) (w 0x36002800c800f 0xf5c15089210c35 0x31c15882c70372 0x3dfc43c4029800a)))) (q (q (q (w 0x21d407d84f3006f 0x2e46f3855d10f6 0x18c443f886f044e 0x30fa01cc0050042) (w 0x21bc435820b0aba 0xb8a01fc0050a06 0xe401f40458206 0x2cbc02f803a8073)) (q (w 0x336c432403f876e 0x21ec261803f0f16 0x14010887f0062 0x21b40228386807f) (w 0x21e4018887b007a 0x21f401f886b004e 0x8443f80070072 0xcc4354007800a))) (q (q (w 0x21d46a3806d0f36 0x64439887d000e 0x40c2dc400790fa 0x2af40e082e28063) (w 0x25c407c4033800a 0x39b4002887310ea 0x1a01cc86d06e2 0x9400b403d9992)) (q (w 0xf443a87a110f6 0xe4156843b10ca 0x6e4003875f10e6 0x391200bce3d000a) (w 0xa843ad856109ba 0x365a012c00507ae 0xd440fa8d9f156e 0xa7c05f832108fa))))) (q (q (q (q (w 0x246400340398c5a 0x1c48c8874807b 0x15fc69b8680807f 0x172c26c88790e76) (w 0x1c01f855b1216 0xfe00288730a06 0x173c0868f0910e9 0x10d438c8db505fe)) (q (w 0x197c2e586a107d6 0x3ce477d80911e92 0x1d0c0e98d4f0d8e 0x383c6278a4e808b) (w 0x156c5368ca501aa 0x21e439d803d10ea 0x140c01f887b008a 0x14178800710e6))) (q (q (w 0x5e0038017151a 0xa7c05f811b0c99 0x140dc80070ebe 0x1244be8022807b) (w 0x9bc1af8215043a 0x8e00281b904e2 0x6e4003875f0071 0x1c3a01cc0050046)) (q (w 0x12943a08573136a 0x9b439a86db093a 0x2b047fe87ad1be6 0x2aba01fc0050cf2) (w 0xfb403e40458bae 0x15046e181cb0b36 0x4642eb8da319d2 0x1262618a7100f2)))) (q (q (q (w 0x14600281c1146d 0xc2c432859f068d 0x3d9c43689550876 0x21bc11382a110f6) (w 0x140dc80070c62 0x21cc7b3887480b3 0x17600b887f0042 0x21942618e330a71)) (q (w 0xe421d887b10f2 0x17443689550046 0x21cc003887500b2 0x6e400b887f0042) (w 0x944374023800a 0x8475e8872804b 0x19c10b403990fe 0x8f4698885b03d6))) (q (q (w 0x11f43618d19098e 0x2fc01e83210d2e 0xe443c862d053e 0x6e43af879510f6) (w 0x14003887f004a 0x5c43f80230c16 0x21cc0e986648047 0x3afa012c87f0042)) (q (w 0x34942a081d11f66 0xe608c85d70cca 0x3f544be8a25001d 0x1a5c2408f3510b6) (w 0x1446fd8649137a 0x9443c862d0cf6 0x21bc11383d710f6 0x21d4011875f0c62))))))) (q (q (q (q (q (q (w 0x960028007002e 0xbc4022803f10f1 0x108c43f802110e6 0xf4024887a807b) (w 0x21cc0038875004a 0x8c00b887f0042 0x8409a8872804b 0x1e5443d860b10fe)) (q (w 0x1c43f8023004a 0x10dc4394017802e 0xbaa011c8650042 0x10ea012c2cb01f6) (w 0xc201ec005055a 0x140124031800a 0x293c7ed814c804b 0x34435403f8ab6))) (q (q (w 0x25f40f38028801b 0x21ac15885ef10de 0x79c4be4029800a 0xac42f78273061a) (w 0x116002800710d6 0x286c24b87ed0ec9 0xd45318f9f0e2e 0x25f448b83f3156a)) (q (w 0xac42f7810d10f2 0x1c4358045004e 0x1400688730052 0x6e00d8874801b) (w 0x21cc010876910fe 0x2f1c18a4029800a 0x1cfc014863304e6 0x21cc003886b058e)))) (q (q (q (w 0x2f1c01f4029800a 0x156c018886b0e7e 0xa600b88730052 0x5da018c01710d5) (w 0x3c02b8bc116d2 0xd605787690c66 0x140068bed015d 0x11621b8864807f)) (q (w 0x18c4113887b007e 0x2d54356403f800e 0x20644b388431e66 0x3ec405086631a06) (w 0x21b422f868f090e 0x2fb46f283dd1666 0x21e41f980070c62 0x1401f8027001a))) (q (q (w 0xfc2118567008a 0x5c018853310ea 0xd201fc0070052 0x158443d8c7309ba) (w 0x89c13983d70eb6 0x34003863110de 0x259a01ac005058e 0x8a474b83411802)) (q (w 0x20ba022c3f30cc6 0x284022887f0f2a 0x240a024c0050026 0x72433087170bd2) (w 0x21b4802817710fe 0x9c43c83f30092 0x1145c04049800a 0x4c1db80a10c8e))))) (q (q (q (q (w 0x37942de886d0a5e 0x11600283f317da 0x2f143b385a71245 0x14432886d015e) (w 0x2aa42f4887e80a3 0x75402280510ed2 0x13f427f86610392 0x3e7c24b84f50e2e)) (q (w 0x43448b8ab514c6 0xd443c83f30092 0x9c163803f0c02 0x1c28886310062) (w 0x140148017001a 0x1c01588d0800f 0x5e611887c801b 0xa6003802b10fe))) (q (q (w 0x246443e403198fe 0x8b40f18218806b 0x6d459d8397001e 0xb9c50c82cb0592) (w 0x6e4150803516b6 0xed401b403f800a 0x21fc4358955007e 0x21b4018887b0056)) (q (w 0xde0028007001a 0x3ce42ec86031c99 0x27c43c403f8d8e 0x16242ca803f008b) (w 0x21ec00388710c62 0x8fc3d740498ebe 0x100428d881115b6 0x197c2ec80410e2e)))) (q (q (q (w 0x74c79c8f470122 0xa402480450d8e 0xc443d887f0846 0x21c4015886b10e6) (w 0x1c00b4029800e 0x40541e0803a802f 0x162426187f11022 0x1b34058403b8b2a)) (q (w 0x165401f803b0bb2 0x21fc31885870b12 0x1d7c00388710056 0x2974002886d16b6) (w 0xdc014886f002e 0xac43f803110f6 0x36006886b000e 0x3400bc0070a19))) (q (q (w 0x1a4037800e801b 0xc600388708053 0xb9a01bc00d0151 0x14175403b800a) (w 0x1060028318807f 0xbba022c00505d9 0x146f24049800a 0x15e002810280a3)) (q (w 0x2d6a02cc005058d 0x141ae405d800a 0x18e002853e80c3 0x294a032c005130d) (w 0x144c74067800a 0x1ae0028ad280d3 0x2dea036c0051579 0x145c5406f800a)))))) (q (q (q (q (q (w 0x1ce0028c6680e3 0x1da203ac0051b3d 0x141c34079800a 0x20e002819680fb) (w 0x345a042c00512bd 0x146cd4087800a 0x22e00289708113 0x28ea046c00512d9)) (q (w 0x144be4091800a 0x9e00280268127 0x30ea047c005011d 0x145604095800a) (w 0x26e0028bec8133 0xd3a04ec0050389 0x145a4409f800a 0x29e00283208147))) (q (q (w 0xab2054c0050371 0x1422940ad800a 0x2ce00284d08163 0x4a05ac005036d) (w 0x141584013800a 0x2ee00281b0816f 0x4ea05ec00508f1 0x1434740bf800a)) (q (w 0x1600280ae8183 0xde43e803710f5 0xcec07b85a11f5d 0x18c44ac86d30da2) (w 0x1c015887f0e86 0xac43f80a906e2 0xc401b800704e2 0x2be0068875208a)))) (q (q (q (w 0xac43f8ed109b1 0x2b6c28e40c3800e 0x178c35b81750f72 0xfdc38d82c11c52) (w 0xd8c48482fb086a 0x21bc1c1874303a6 0xac43f80c30abe 0x21d40188037000e)) (q (w 0xc457e80af001a 0x54401403790f6 0x360068874802b 0x117c2d0801512cd) (w 0x125c4f18ef11e66 0xcec69a86970d6a 0xdc44ac86c5011e 0x1d0c04c862d000e))) (q (q (w 0x21cc822873b0afe 0x21e43ca800310fe 0x3401b80310086 0x21e200ac86b10f6) (w 0x54436855f005a 0x146201bc00d0f3e 0xee442086ff1fe2 0x75c4b387b5097e)) (q (w 0x2fbc389874907de 0xdc479e891d1e9e 0x21bc43686c71ef2 0xdc006879f0c62) (w 0x21e4018801510fa 0x19415b8044806f 0x19bc0e481e51352 0x21b400880b10d8a))))) (q (q (q (q (w 0x1ffc4e883b707ca 0x1cec017829f014e 0x1bd400380370c5a 0x1e7c0548775002a) (w 0x46018800d10fa 0x5443c86c71ffe 0x4605480110326 0x52017c02f10dd)) (q (w 0x3ca201bc0111372 0x51c493830109f6 0x1f1c00640459036 0x353c43c4037806e) (w 0x19601b80150706 0x1bd40068775005e 0xf04809400d802a 0x204c022800100be))) (q (q (w 0x242c2f585e3103a 0x340188f7d0706 0x14cc31880650ca6 0x600a80370022) (w 0x457e80070669 0x36015887e8003 0x21ac0008011800e 0xac587887e8003)) (q (w 0x1e0008013000e 0x37200ac04310f5 0x21b443d88750f3a 0x21b2017c031000e) (w 0xbe003802f0ac6 0x21b443a803301b9 0xc60008031000e 0x3d2435089f71ebd)))) (q (q (q (w 0x353c3a18efb0392 0x1046a386c7061e 0xc44368879019e 0x164439873f005e) (w 0x440038001004e 0x2d401f4001802e 0xd4435400780ae 0x46056809b013a)) (q (w 0x1743b9879d0d81 0x35dc6d640178002 0x1d405d80170a4e 0x33c42a88b4d010a) (w 0x1740468953072e 0x1552013c073015a 0x2ec109402f815a 0x5a018c0ad04aa))) (q (q (w 0xc42ee858712ca 0x3c01380530c1a 0x1cc2ae8d43072e 0x1774056805d011a) (w 0x21940c0886b0706 0x332c3ed40178022 0x17740c0801710de 0x12200bc01110ca)) (q (w 0x24c013c00f016a 0x2f400b4031811a 0x2b443e805d0062 0x21c400888651992) (w 0x5e05180268023 0x2ec05a80a5001d 0x6a013c0bd015a 0x1ba008c8750022)))))))) (q (q (q (q (q (q (w 0x19c2e383b30aba 0x404f8503013a 0x26c2019c865006a 0x21bc7328ce11916) (w 0x74c0e58879182a 0x24a45a28edb021a 0x17740c0838316ee 0x1f2019c01b0066)) (q (w 0x60408f80931682 0x42404d831110ca 0x21ac03c80590e7e 0x6c1cc88710066) (w 0x21e2008c8750022 0xbc43d86c7003a 0x30c4572401d8d8a 0x20c059402f8da2))) (q (q (w 0x21e40f582a71a3a 0x7241818115005e 0x1b143888bf3003a 0x2d143be8a290722) (w 0x177443b80ad16ee 0x219404f84230706 0x2b404383970002 0x17746ef80dd10ca)) (q (w 0x1a42c387be803b 0xefc43e805d0efa 0xe0c00e886f19ce 0x443b80ad0bba) (w 0x37200ec01b0022 0x74435802700da 0x7643a801b0022 0x20743ce8d5d10f5)))) (q (q (q (w 0x1c4478d8bf3028e 0x24a45a283910efa 0x443b85dd0706 0x3784044402781ba) (w 0xc44673811f10fa 0x21ac02c873f0212 0x7443a802700f2 0x46439801b0022)) (q (w 0x154008401b9c7a 0x20a4118860c803b 0x288c7a688db0016 0x25341b586d11062) (w 0x21dc3a185d51212 0x9cc187400b8002 0x7a439e8059016e 0x21b4005887910d6))) (q (q (w 0x2e00d8011003a 0x22da013ca870021 0x4400180271cda 0xbe6a0886a804f) (w 0x288c41e80a100b5 0xba019c5d50e86 0x21b400880330026 0x21aa005c0270016)) (q (w 0x2e005801b012a 0x2e54008c00110ed 0x21d400e800b0037 0x6845f587668017) (w 0x2a00ec7f3103a 0x2ac4b34015802a 0x2ea424b85e3020e 0xddc4d989591212))))) (q (q (q (q (w 0x443a18bff1802 0x4da017c013004f 0x96c17e80ab057e 0x1d0c5ff802702d2) (w 0x540088d3506e2 0x9c017886a804f 0x1e840054015802a 0x5600a886d10f6)) (q (w 0x812009c013161d 0x1edc6cc81a71c4a 0x2e443940278fea 0x12c43c402f8016) (w 0x352c019c02d10b6 0x2c439886b0abe 0xd61cc82b3002a 0xfa401682a710f1))) (q (q (w 0x21ac004840f0abe 0x2c00b839710e6 0x21f40438061002a 0x19dc00a40098002) (w 0x256c1db87be802f 0x189401485cb088e 0x26cc26e885b02f6 0x157c2068c9d1a3e)) (q (w 0x5c43c887310ee 0x21c004829310d6 0x2c03085c1006a 0x443e802f002a) (w 0x2c5c019400990ca 0x2c439886b0abe 0x203c4354017802a 0xddc00a80170526)))) (q (q (q (w 0x2ab2004c00902fe 0x5a46b28719057e 0x256c36685e31966 0xefc3df8471200e) (w 0x22c03085c110e2 0x21dc435886510de 0x21f400a800b10e6 0x3654000800906ee)) (q (w 0x4c00080151c4e 0x21f4384800a8013 0x6c00a40098012 0x2602a80090017) (w 0x4e436809b10c9 0x21c2004c00b0011 0x2fc018400b8026 0x2402688728027))) (q (q (w 0x5e43e8019002b 0x3200dc00910fd 0x21ea006c009002e 0x21fc1db87951726) (w 0x21d42b085bd0a62 0x14400686291ece 0x540088003012e 0x5475e886f0012)) (q (w 0x441b780f88023 0x1ac523401190d6 0x1c400bc093001e 0x1ce418781e103ce) (w 0x2dc003827310fe 0x25a014c00900b2 0x3400a80290006 0x44329862f0732)))))) (q (q (q (q (q (w 0x1da001c0090002 0x1ce405b8059072a 0x5e39c80168023 0x262c05d81d900c5) (w 0x79c189830f008e 0x1640038071002e 0x460088739016e 0x19fc1cb87a5001d)) (q (w 0x1440808b331346 0x158443c8865054e 0xac0018f6710ea 0x54444a885a802f) (w 0x1e5443d8c33076e 0xa9c03f88750ac2 0x21f400b800310f2 0x21ac000802b0032))) (q (q (w 0x3f4200bc01b002a 0x17846438e93147a 0x370c49387190bce 0x144408c836f1402) (w 0xac43b801910fa 0x21bc7b388750002 0x21ac00b801b002a 0xaa00bc86b1202)) (q (w 0x2431788f70052 0x164006831d0002 0x5c1cc8003016e 0x3c02381d88007) (w 0x2dc02c80250076 0x3b4c00f8bd4801b 0x21b2007c699201a 0x6c3cb80038006)))) (q (q (q (w 0x175c71b401790f6 0x8c01e8119033a 0x21f443b886b0d32 0xc00a80010032) (w 0x2400b80970036 0x6c001879910ea 0x262c05d800c8007 0x1ce40f48dab0626)) (q (w 0x1e05b8059000e 0x18bc00880910025 0xc05b8739000e 0x24000801b012e) (w 0xc288802a8007 0xfac10040038036 0x19942a08c4d0392 0xc00a81190bae))) (q (q (w 0x21d400d887b10de 0x360c78002800f 0x33b40278e651771 0x1e003886a8023) (w 0x362eb800d0021 0x72413e837304c5 0x44438b8317004e 0x150429d810d022e)) (q (w 0x3bbc247848d0912 0x175c6048ced001a 0x284001805905e2 0x254139886d0182) (w 0x21d400a887700aa 0x6c003873905e2 0x6a003c0010006 0x21f2003c0071fa2))))) (q (q (q (q (w 0xc43a878f0102 0x1ec2006c01b000e 0x1c4c38b801d1caa 0x14f4756837907da) (w 0x72c6928dc30a82 0x77433281190bae 0x4600c887d0006 0x21ac010887510e6)) (q (w 0x6c003800110ee 0x1ec09f800a800f 0x21cc00c887d0bae 0x1c00d802110ea) (w 0x21ec0048097001a 0x1c3ca801a800f 0x37c435400790f6 0xbc4002400d8006))) (q (q (w 0xc1cc8007001a 0x3e040078038800b 0x6443e869910ea 0x25c00d802110e6) (w 0xc4358877000e 0x1daa006c0090002 0x21f434c800d0b36 0x1c43a80970032)) (q (w 0x6c010887310ee 0x2a006c0090002 0x342a4800b800a 0x25c00c887d0d32) (w 0x21cc43b800710ea 0x24000801b0042 0x21dc0088096801b 0x6c010887310ea)))) (q (q (w 0x3e0008009001a 0x3c43585130015 0x342618c570502 0x21cc00c887d10ea) (w 0x1c04b801b0042 0x4004800310ee 0x1444002801b0c16 0x4015801a8003)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  intro h12 h15 h28 h30 h44 h52 h58 h59 h60 h64 h76 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1001,(R Z1787 u33 33),Z2435⟩,⟨⟨Z285,Z3943,Z285,Z285⟩,Z1189,(R u101 Z1939 101),Z2680⟩,⟨Z504,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2083 57),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z781 15),Z1571,(R u101 Z2320 101),(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),(R Z1817 u97 97),Z2479⟩,⟨⟨Z360,Z4048,Z360,Z360⟩,Z1215,(R u101 Z1987 101),Z2768⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1445 u76 76) u124 124),Z2144,(R u121 Z2936 121)⟩,⟨Z896,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2346,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),Z1859,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,(R u57 Z1251 57),Z2025,(R Z2802 u117 117)⟩,⟨Z678,Z1527,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105⟩,⟨Z929,Z1727,Z2371,Z3353⟩⟩,⟨⟨⟨Z160,Z3909,Z160,Z160⟩,(R u21 Z1145 21),Z1905,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z455,Z4133,Z455,Z455⟩,Z1326,Z2050,Z2840⟩,⟨(R u15 Z727 15),Z1548,Z2260,Z3166⟩,⟨Z967,Z1757,(R u15 Z2395 15),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1797,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z292,Z3954,Z292,Z292⟩,Z1194,(R u37 Z1959 37),Z2689⟩,⟨(R Z508 u76 76),Z1375,(R u121 Z2102 121),(R u128 Z2896 128)⟩,⟨Z791,Z1580,Z2330,Z3252⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),Z1825,(R u57 Z2490 57)⟩,⟨⟨Z372,Z4056,Z372,Z372⟩,Z1220,(R u101 Z1997 101),Z2773⟩,⟨(R u15 Z621 15),(R u21 Z1461 21),(R Z2164 u122 122),(R u121 Z2940 121)⟩,⟨Z901,Z1634,Z2351,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),Z1867,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z415 1),Z4107,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1268 121),Z2031,Z2812⟩,⟨(R (R Z695 u30 30) u142 142),Z1533,Z2211,(R u57 Z3117 57)⟩,⟨Z936,Z1732,Z2379,Z3385⟩⟩,⟨⟨⟨Z174,(R (R Z3923 u12 12) u76 76),Z174,Z174⟩,(R u85 Z1158 85),(R u37 Z1910 37),Z2630⟩,⟨⟨Z469,Z4140,Z469,Z469⟩,(R Z1337 u122 122),Z2056,Z2851⟩,⟨(R u15 Z731 15),(R u15 Z1556 15),(R (R Z2275 u76 76) u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z971,(R Z1763 u97 97),(R u15 Z2401 15),Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3644,Z35,Z35⟩,Z1029,Z1801,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z323 u5 5),Z4018,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1199,(R u37 Z1969 37),(R Z2697 u124 124)⟩,⟨(R u15 Z525 15),Z1390,Z2117,(R u57 Z2923 57)⟩,⟨(R Z803 u12 12),Z1588,Z2336,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3746,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2541⟩,⟨⟨(R Z379 u136 136),Z4063,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1226,Z2009,(R Z2778 u53 53)⟩,⟨Z650,(R (R Z1470 u30 30) u157 157),(R Z2169 u122 122),(R u121 Z2944 121)⟩,⟨Z920,(R u128 Z1650 128),Z2359,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R u37 Z1873 37),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z434 65),Z4114,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1282 u81 81),Z2035,Z2823⟩,⟨Z706,Z1539,Z2218,(R u121 Z3132 121)⟩,⟨Z944,Z1749,(R u15 Z2386 15),Z3420⟩⟩,⟨⟨⟨Z183,(R (R Z3929 u12 12) u76 76),Z183,Z183⟩,(R u85 Z1168 85),(R u37 Z1914 37),Z2643⟩,⟨⟨Z479,Z4147,Z479,Z479⟩,Z1341,Z2062,(R Z2855 u117 117)⟩,⟨(R u15 Z741 15),Z1560,(R u37 Z2285 37),Z3193⟩,⟨Z981,Z1772,Z2413,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1039,Z1811,Z2474⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4032,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1203,(R u37 Z1974 37),Z2764⟩,⟨(R u15 Z531 15),Z1421,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R (R Z824 u76 76) u79 79),Z1606,Z2342,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),Z1849,Z2560⟩,⟨⟨Z402,Z4070,Z402,Z402⟩,(R u57 Z1239 57),Z2019,Z2794⟩,⟨(R (R Z666 u69 69) u79 79),(R u85 Z1488 85),Z2188,(R u121 Z3038 121)⟩,⟨Z924,Z1723,Z2366,Z3327⟩⟩,⟨⟨⟨Z139,Z3872,Z139,Z139⟩,(R u21 Z1141 21),(R u101 Z1889 101),Z2610⟩,⟨⟨(R u65 Z443 65),Z4123,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2045,(R Z2832 u53 53)⟩,⟨Z720,Z1543,Z2222,(R u121 Z3144 121)⟩,⟨Z956,Z1753,Z2390,Z3475⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z3933 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,Z1180,(R u101 Z1935 101),Z2674⟩,⟨⟨Z492,Z4163,Z492,Z492⟩,Z1358,(R u57 Z2070 57),Z2863⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1565 15),(R Z2299 u173 173),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z989,Z1782,Z2425,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1788 u33 33),Z2437⟩,⟨⟨Z287,Z3945,Z287,Z287⟩,Z1190,(R u101 Z1941 101),Z2683⟩,⟨Z505,(R (R Z1367 u59 59) u155 155),(R u121 Z2093 121),(R (R Z2882 u52 52) u184 184)⟩,⟨(R u15 Z785 15),(R u15 Z1572 15),(R u101 Z2322 101),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),Z1818,(R u128 Z2480 128)⟩,⟨⟨Z364,Z4050,Z364,Z364⟩,Z1216,(R u101 Z1988 101),Z2769⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1446 u76 76) u124 124),Z2147,(R u121 Z2937 121)⟩,⟨Z897,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2347,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),Z1864,Z2580⟩,⟨⟨(R u1 Z408 1),Z4078,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1254 57),Z2028,(R Z2803 u117 117)⟩,⟨Z684,Z1529,(R (R Z2196 u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R Z930 u81 81),Z1728,Z2372,Z3359⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3914,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1154 u151 151),(R u37 Z1906 37),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,Z1328,Z2052,Z2841⟩,⟨(R u15 Z728 15),Z1550,(R (R Z2272 u76 76) u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z968,Z1758,(R u15 Z2398 15),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1017,Z1798,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z293,Z3957,Z293,Z293⟩,Z1195,(R u37 Z1960 37),Z2692⟩,⟨(R Z511 u76 76),Z1384,(R u121 Z2106 121),(R u128 Z2899 128)⟩,⟨Z792,Z1583,Z2332,Z3257⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),Z1831,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R Z375 u136 136),Z4057,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1222,(R u101 Z1998 101),(R Z2774 u53 53)⟩,⟨(R u15 Z622 15),(R u21 Z1462 21),(R Z2166 u122 122),(R u121 Z2941 121)⟩,⟨Z903,(R u128 Z1639 128),Z2353,Z3317⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,Z1868,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z417 1),Z4110,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1271 121),Z2032,Z2813⟩,⟨Z698,Z1536,Z2214,(R u57 Z3118 57)⟩,⟨Z941,(R Z1734 u33 33),Z2382,Z3412⟩⟩,⟨⟨⟨Z177,(R (R Z3924 u12 12) u76 76),Z177,Z177⟩,(R u85 Z1159 85),(R u37 Z1911 37),Z2639⟩,⟨⟨Z476,Z4141,Z476,Z476⟩,(R Z1338 u122 122),Z2057,Z2852⟩,⟨(R u15 Z734 15),Z1557,Z2276,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z972,Z1765,(R u15 Z2402 15),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,Z1808,(R u128 Z2467 128)⟩,⟨⟨Z332,Z4019,Z332,Z332⟩,Z1200,(R u37 Z1970 37),(R Z2698 u124 124)⟩,⟨Z528,Z1391,Z2122,(R u57 Z2924 57)⟩,⟨Z817,Z1592,Z2339,(R u128 Z3294 128)⟩⟩,⟨⟨⟨Z87,Z3747,Z87,Z87⟩,(R u21 Z1080 21),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2547⟩,⟨⟨Z395,Z4064,Z395,Z395⟩,Z1227,Z2011,Z2790⟩,⟨Z651,(R u85 Z1475 85),Z2170,(R (R u121 Z2945 121) u122 122)⟩,⟨Z921,(R u128 Z1651 128),Z2361,Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1132 21),(R u37 Z1875 37),Z2594⟩,⟨⟨(R u65 Z437 65),Z4115,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,Z2042,Z2824⟩,⟨Z715,Z1540,Z2219,(R u121 Z3137 121)⟩,⟨Z945,Z1750,Z2387,Z3445⟩⟩,⟨⟨⟨Z186,(R (R Z3930 u12 12) u76 76),Z186,Z186⟩,(R u85 Z1169 85),(R u101 Z1932 101),Z2644⟩,⟨⟨(R Z480 u12 12),Z4150,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1352,Z2063,(R Z2856 u117 117)⟩,⟨(R u15 Z743 15),(R u15 Z1561 15),(R u37 Z2287 37),(R Z3209 u122 122)⟩,⟨Z982,Z1773,Z2414,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,(R Z1813 u97 97),(R u128 Z2475 128)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4033,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1205,(R Z1983 u167 167),Z2765⟩,⟨Z532,Z1422,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨(R (R Z826 u76 76) u79 79),Z1614,Z2343,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),Z1852,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z403,Z4071,Z403,Z403⟩,(R u57 Z1242 57),Z2020,Z2796⟩,⟨(R (R Z668 u69 69) u79 79),(R u85 Z1490 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨Z925,Z1724,Z2367,Z3328⟩⟩,⟨⟨⟨Z141,(R (R Z3895 u12 12) u76 76),Z141,Z141⟩,(R u21 Z1142 21),(R u101 Z1891 101),Z2613⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2046,Z2837⟩,⟨Z721,Z1544,Z2250,(R u121 Z3150 121)⟩,⟨(R Z957 u17 17),Z1754,(R u15 Z2391 15),Z3488⟩⟩,⟨⟨⟨Z264,(R (R Z3936 u12 12) u76 76),Z264,Z264⟩,Z1182,(R u101 Z1936 101),Z2676⟩,⟨⟨Z495,Z4164,Z495,Z495⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2074 57),Z2869⟩,⟨Z777,Z1566,(R u101 Z2310 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z990,Z1783,(R Z2431 u79 79),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1791 u33 33),Z2439⟩,⟨⟨Z288,Z3950,Z288,Z288⟩,Z1191,Z1957,Z2685⟩,⟨(R Z506 u76 76),Z1372,(R u121 Z2096 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z786 15),(R u15 Z1573 15),Z2325,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1819,Z2483⟩,⟨⟨Z370,Z4053,Z370,Z370⟩,Z1218,(R u101 Z1995 101),Z2770⟩,⟨Z618,Z1447,Z2152,(R u121 Z2938 121)⟩,⟨Z898,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2348,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1110 85),Z1865,Z2583⟩,⟨⟨(R u1 Z411 1),Z4105,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1256 u17 17),Z2029,Z2806⟩,⟨Z689,Z1530,Z2203,(R u57 Z3111 57)⟩,⟨(R Z932 u81 81),Z1729,Z2373,Z3375⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3918 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1156 85),(R u37 Z1907 37),Z2626⟩,⟨⟨Z465,Z4137,Z465,Z465⟩,Z1331,Z2054,Z2849⟩,⟨(R u15 Z729 15),Z1553,(R (R Z2273 u76 76) u124 124),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z969,(R Z1760 u97 97),Z2399,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z1799,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z298 u69 69),Z3959,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1196,(R u37 Z1961 37),(R Z2694 u124 124)⟩,⟨Z512,Z1388,(R u121 Z2109 121),(R u128 Z2903 128)⟩,⟨Z793,Z1584,Z2333,Z3263⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2516 121)⟩,⟨⟨(R Z376 u136 136),Z4058,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1224,(R u101 Z1999 101),(R Z2776 u53 53)⟩,⟨(R u15 Z634 15),(R u21 Z1464 21),(R Z2167 u122 122),(R u121 Z2942 121)⟩,⟨(R Z906 u17 17),(R u128 Z1641 128),Z2354,Z3318⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,Z1869,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z420 1),Z4112,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1274 121),Z2033,Z2814⟩,⟨Z700,Z1537,Z2215,(R u57 Z3124 57)⟩,⟨Z942,(R Z1735 u33 33),Z2383,Z3415⟩⟩,⟨⟨⟨Z179,(R (R Z3925 u12 12) u76 76),Z179,Z179⟩,(R u85 Z1166 85),(R u37 Z1912 37),Z2641⟩,⟨⟨Z477,Z4144,Z477,Z477⟩,(R Z1339 u122 122),Z2058,(R Z2853 u117 117)⟩,⟨(R u15 Z735 15),Z1558,(R u37 Z2278 37),(R u128 Z3187 128)⟩,⟨Z979,Z1770,Z2409,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1037,Z1809,Z2472⟩,⟨⟨Z333,Z4023,Z333,Z333⟩,Z1201,(R u37 Z1971 37),(R Z2699 u124 124)⟩,⟨(R u15 Z529 15),Z1392,Z2124,(R u57 Z2925 57)⟩,⟨Z818,Z1597,Z2340,(R u128 Z3298 128)⟩⟩,⟨⟨⟨Z88,Z3749,Z88,Z88⟩,(R u21 Z1083 21),Z1845,Z2548⟩,⟨⟨Z400,Z4067,Z400,Z400⟩,Z1230,Z2016,Z2791⟩,⟨Z654,(R u85 Z1481 85),Z2183,(R u121 Z3036 121)⟩,⟨Z922,Z1653,Z2362,Z3323⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3870,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u37 Z1879 37),Z2606⟩,⟨⟨(R u65 Z440 65),Z4120,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1296,Z2043,(R Z2829 u53 53)⟩,⟨Z718,Z1541,Z2220,(R u121 Z3138 121)⟩,⟨Z946,Z1751,Z2388,Z3449⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z3931 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1170 85),(R u101 Z1933 101),Z2645⟩,⟨⟨(R Z481 u12 12),Z4152,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1353,Z2064,Z2859⟩,⟨(R u15 Z744 15),Z1562,(R u37 Z2290 37),Z3211⟩,⟨(R Z983 u81 81),Z1774,Z2416,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,(R Z1814 u97 97),Z2476⟩,⟨⟨Z353,Z4034,Z353,Z353⟩,Z1206,(R u101 Z1985 101),Z2766⟩,⟨Z554,Z1425,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z883,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2344,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1106 85),Z1853,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,(R u57 Z1245 57),Z2022,Z2797⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1493 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨Z927,Z1725,Z2368,Z3351⟩⟩,⟨⟨⟨Z151,Z3896,Z151,Z151⟩,(R u21 Z1143 21),(R u101 Z1895 101),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z449 65),Z4131,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2048,Z2838⟩,⟨Z723,Z1545,Z2251,(R Z3155 u117 117)⟩,⟨(R Z959 u17 17),Z1755,(R u15 Z2392 15),Z3491⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z3938 u12 12) u76 76),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1187,(R u101 Z1937 101),Z2677⟩,⟨⟨Z502,Z4167,Z502,Z502⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2076 57),Z2875⟩,⟨(R u15 Z779 15),(R u15 Z1569 15),(R u101 Z2311 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z992,Z1784,(R Z2432 u79 79),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3632,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1796,Z2450⟩,⟨⟨Z291,Z3952,Z291,Z291⟩,Z1193,Z1958,Z2686⟩,⟨(R Z507 u76 76),Z1373,(R u121 Z2100 121),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z787 15),Z1575,Z2329,Z3251⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1060 85),Z1822,Z2488⟩,⟨⟨Z371,Z4054,Z371,Z371⟩,Z1219,(R u101 Z1996 101),Z2771⟩,⟨(R u15 Z619 15),(R u21 Z1458 21),Z2161,(R u121 Z2939 121)⟩,⟨Z899,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2349,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),Z1866,Z2586⟩,⟨⟨(R u1 Z414 1),Z4106,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1265 121),Z2030,Z2811⟩,⟨(R (R Z692 u30 30) u142 142),Z1532,Z2205,(R u57 Z3112 57)⟩,⟨(R Z934 u81 81),Z1730,Z2374,Z3380⟩⟩,⟨⟨⟨Z173,(R (R Z3922 u12 12) u76 76),Z173,Z173⟩,(R u85 Z1157 85),(R u37 Z1908 37),Z2627⟩,⟨⟨Z466,Z4139,Z466,Z466⟩,(R Z1336 u122 122),Z2055,Z2850⟩,⟨(R u15 Z730 15),Z1554,(R (R Z2274 u76 76) u124 124),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z970,(R Z1761 u97 97),(R u15 Z2400 15),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3642,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1023,Z1800,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u15 Z308 15),Z3960,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1197,(R u37 Z1962 37),(R Z2695 u124 124)⟩,⟨(R u15 Z524 15),Z1389,(R Z2112 u97 97),Z2908⟩,⟨Z797,Z1586,Z2335,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3745,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R Z377 u136 136),Z4061,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1225,(R u101 Z2000 101),(R Z2777 u53 53)⟩,⟨(R Z643 u5 5),(R u21 Z1467 21),(R Z2168 u122 122),(R u121 Z2943 121)⟩,⟨(R Z908 u17 17),(R u128 Z1642 128),Z2356,Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),Z1870,(R Z2592 u122 122)⟩,⟨⟨(R Z429 u137 137),Z4113,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u121 Z1277 121),Z2034,Z2815⟩,⟨Z702,Z1538,Z2217,(R Z3129 u53 53)⟩,⟨Z943,(R Z1737 u33 33),Z2385,Z3417⟩⟩,⟨⟨⟨Z180,(R (R Z3928 u12 12) u76 76),Z180,Z180⟩,(R u85 Z1167 85),(R u37 Z1913 37),Z2642⟩,⟨⟨Z478,Z4146,Z478,Z478⟩,(R Z1340 u122 122),Z2061,(R Z2854 u117 117)⟩,⟨(R u15 Z736 15),(R u15 Z1559 15),(R u37 Z2284 37),Z3192⟩,⟨Z980,Z1771,Z2411,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,Z1810,(R u128 Z2473 128)⟩,⟨⟨Z336,Z4024,Z336,Z336⟩,Z1202,(R u37 Z1972 37),Z2753⟩,⟨(R u15 Z530 15),Z1393,Z2135,(R u57 Z2926 57)⟩,⟨Z819,(R Z1603 u79 79),Z2341,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1102 u30 30) u150 150),Z1846,Z2551⟩,⟨⟨Z401,Z4068,Z401,Z401⟩,Z1235,Z2017,Z2792⟩,⟨(R (R Z665 u69 69) u79 79),(R u85 Z1482 85),Z2185,(R u121 Z3037 121)⟩,⟨Z923,Z1712,Z2365,Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3871,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2607⟩,⟨⟨(R u65 Z441 65),Z4122,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2044,(R Z2830 u53 53)⟩,⟨Z719,Z1542,Z2221,(R u121 Z3143 121)⟩,⟨Z954,Z1752,(R u15 Z2389 15),Z3471⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z3932 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,(R u85 Z1171 85),(R u101 Z1934 101),Z2646⟩,⟨⟨Z491,Z4153,Z491,Z491⟩,Z1355,(R u57 Z2067 57),Z2862⟩,⟨(R (R u15 Z745 15) u143 143),(R u15 Z1563 15),(R u37 Z2296 37),Z3231⟩,⟨(R Z985 u81 81),Z1775,Z2420,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R Z1815 u97 97),(R u128 Z2478 128)⟩,⟨⟨Z354,Z4035,Z354,Z354⟩,Z1213,(R u101 Z1986 101),Z2767⟩,⟨Z558,Z1431,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨Z894,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2345,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),Z1858,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z405,Z4075,Z405,Z405⟩,(R u57 Z1248 57),Z2023,Z2798⟩,⟨Z671,Z1496,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨Z928,Z1726,Z2370,Z3352⟩⟩,⟨⟨⟨Z157,Z3900,Z157,Z157⟩,(R u21 Z1144 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1325,Z2049,Z2839⟩,⟨(R u15 Z725 15),Z1546,Z2254,Z3158⟩,⟨(R Z962 u17 17),Z1756,Z2394,Z3493⟩⟩,⟨⟨⟨Z284,(R (R Z3939 u12 12) u76 76),Z284,Z284⟩,Z1188,(R u101 Z1938 101),Z2679⟩,⟨Z503,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2080 57),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z780 15),(R u15 Z1570 15),(R u101 Z2316 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z995,Z1785,(R Z2433 u79 79),Z3551⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
