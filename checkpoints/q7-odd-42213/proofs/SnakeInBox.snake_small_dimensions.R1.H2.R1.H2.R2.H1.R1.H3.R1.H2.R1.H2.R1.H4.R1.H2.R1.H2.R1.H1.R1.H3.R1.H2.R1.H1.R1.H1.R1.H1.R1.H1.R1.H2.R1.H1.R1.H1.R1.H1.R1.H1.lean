import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080021539) (lf 57349) (lf 57349)) (lf 1925293) (lf 7315529805) (lf 16980476092)) (node (node (lf 110511187435657) (lf 12885778496) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607889) (lf 6376087579) (lf 3326247)) (node (lf 32437673631771) (lf 106115557187741) (lf 66527500738601) (lf 3490133)) (node (lf 811043) (lf 869298094524989600) (lf 140203773452495) (lf 85771570872336))) (node (node (node (lf 4630814725) (lf 16107044899) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 100949364644900102929432590) (lf 1148553160883421374)) (node (node (lf 113811198828687) (lf 16644595832) (lf 113811198828687) (lf 113811198828687)) (lf 169328817643570) (lf 17114587343) (lf 3473717)) (node (lf 846764701413228692) (lf 9298023808194401632412) (lf 136904835915945) (lf 3318163)) (node (lf 125905692598437) (lf 97926681079912863791333380) (lf 132507192107217) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 11275165736) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 14027448521) (lf 3416479)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711974) (lf 1876069) (lf 3522881)) (node (lf 1318945) (lf 96114251527134608856825886) (lf 909419) (lf 3375473)) (node (lf 127005338427527) (lf 57729259987013) (lf 2056403) (lf 136349643374616))) (node (node (node (lf 40134925950981) (lf 139650057355316) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446953) (lf 22817767492) (lf 3522841)) (node (node (lf 18790744089) (lf 136355548954736) (lf 18790744089) (lf 18790744089)) (lf 8254890043) (lf 1062975421309026468) (lf 3490121)) (node (lf 10805829785) (lf 35738356162593) (lf 132507057627309) (lf 3506553)) (node (lf 101716168335497) (lf 8560262142083443769480) (lf 1121531562716496056) (lf 10940039198)))) (node (node (node (node (lf 1204357) (lf 12885426211) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 15906513101) (lf 69827243663455)) (node (node (lf 24740957921293) (lf 16913006656) (lf 24740957921293) (lf 24740957921293)) (lf 3959857203) (lf 6241869853) (lf 3506473)) (node (lf 120407194837147) (lf 139100906021021) (lf 62129453998121) (lf 3424599)) (node (lf 1859747) (lf 1614019) (lf 9372026984762366017742) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 2064419) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 14966972615) (lf 70927023743041)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 103916265447589) (lf 140202699514015) (lf 3408183)) (node (lf 1302559) (lf 35738356211759) (lf 132506789388457) (lf 3309923)) (node (lf 125906229502117) (lf 1026932878448541828) (lf 8892402629997261095088) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 139649252048936) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 14027432137) (lf 3383707)) (node (node (lf 86321931657349) (lf 16108011632) (lf 86321931657349) (lf 86321931657349)) (lf 101716973658265) (lf 57731139018789) (lf 3260741)) (node (lf 35736342749209) (lf 140200686117039) (lf 1958123) (lf 3482023)) (node (lf 26940786663461) (lf 57729259970569) (lf 1126035161941164210) (lf 92369446043676))) (node (node (node (lf 40134926082057) (lf 15301640246) (lf 40134926082057) (lf 40134926082057)) (lf 97318524493969) (lf 22952001606) (lf 3522847)) (node (node (lf 101715631349911) (lf 139654620758136) (lf 101715631349911) (lf 101715631349911)) (lf 12819325107) (lf 131407143297191) (lf 3244363)) (node (lf 106113677893785) (lf 11806492703664705601584) (lf 9298240007368015970476) (lf 3277179)) (node (lf 6789194545579406164104) (lf 745551) (lf 8523833403) (lf 105563719991326)))) (node (node (node (node (lf 1597575) (lf 13422362659) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 1062963875027648652) (lf 14093889002893577404478)) (node (node (lf 112710479126669) (lf 15301640259) (lf 112710479126669) (lf 112710479126669)) (lf 92484965266054652776169490) (lf 8523604059) (lf 3244331)) (node (lf 120409073901723) (lf 106115557073053) (lf 132506789404901) (lf 3178845)) (node (lf 29139809902597) (lf 1613893) (lf 1974385) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 16040714383) (lf 3187075)) (node (node (lf 7674566190327676371080) (lf 131954818023496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 846777897163571348) (lf 122060287901856) (lf 3277117)) (node (lf 87421577519247) (lf 69823350956079) (lf 136905372803273) (lf 3457381)) (node (lf 1368103) (lf 12027628456416746422278) (lf 1007667) (lf 105563317338136))) (node (node (node (lf 13745036271623) (lf 13087703092) (lf 13745036271623) (lf 13745036271623)) (lf 35737416622121) (lf 16174948553) (lf 3522833)) (node (node (lf 702645114753925252) (lf 16107044971) (lf 702645114753925252) (lf 702645114753925252)) (lf 136902151184553) (lf 13134550210374361710628) (lf 3211591)) (node (lf 35736342732817) (lf 864796144299262110) (lf 62129722662957) (lf 3506547)) (node (lf 57727112241161) (lf 12101532530700077006856) (lf 2039929) (lf 109961632350236))) (node (node (node (lf 92919001325703) (lf 16643981366) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849681) (lf 16711885001) (lf 3195173)) (node (lf 119309428007061) (lf 35738222026781) (lf 9076843046387410583718) (lf 3359055)) (node (lf 10805780625) (lf 11806492703664571285536) (lf 69826572574767) (lf 3359103)) (node (lf 8560118009301034123400) (lf 1695949) (lf 16980598971) (lf 15436333086)))) (node (node (node (node (lf 1089541) (lf 1884195) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 6375989319) (lf 1148555360443678942)) (node (node (lf 918828892453707908) (lf 876611) (lf 918828892453707908) (lf 918828892453707908)) (lf 837768498751226002) (lf 8523603999) (lf 3309875)) (node (lf 51131384602653) (lf 139100905971885) (lf 136905372803303) (lf 3342685)) (node (lf 55528894275589) (lf 55530236715013) (lf 111225344864161882050265136) (lf 9664552976))) (node (node (node (lf 4764803079) (lf 13087604776) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 62127843418185) (lf 3260675)) (node (node (lf 1204243) (lf 15436906596) (lf 1204243) (lf 1204243)) (lf 1396149973036711974) (lf 14497218720) (lf 3408193)) (node (lf 8191210140627843104918) (lf 69823216705567) (lf 9150666052579048063176) (lf 3309933)) (node (lf 10846928735012479320070) (lf 927851487757353094) (lf 2023651) (lf 15436283928))) (node (node (node (lf 40134925950983) (lf 12080472116) (lf 40134925950983) (lf 40134925950983)) (lf 35737416605737) (lf 8855378520966094717072) (lf 3408153)) (node (node (lf 87421443301511) (lf 2064491) (lf 87421443301511) (lf 87421443301511)) (lf 1116998273120764072) (lf 130307766132901) (lf 3375433)) (node (lf 88521357631633) (lf 1144019321196232862) (lf 132507057823949) (lf 3408249)) (node (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 25233924200) (lf 131951865233436))) (node (node (node (lf 92919001325701) (lf 13087801408) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766673) (lf 136354006106264) (lf 3162407)) (node (lf 7969822186296669536392) (lf 35738221912093) (lf 66528037642341) (lf 3375445)) (node (lf 1335331) (lf 869299194305118384) (lf 132507192058031) (lf 3506559)) (node (lf 10994736881380318609442) (lf 1053962173398220994) (lf 16980590828) (lf 16912728094))))) (node (node (node (node (node (lf 155655) (lf 12080930868) (lf 155655) (lf 155655)) (lf 1433763) (lf 6241755205) (lf 2089087)) (node (node (lf 110512261177481) (lf 15772155968) (lf 110512261177481) (lf 110512261177481)) (lf 8855301943827497320616) (lf 14967070875) (lf 3375401)) (node (lf 50029859676187) (lf 139101174472891) (lf 57731139051561) (lf 3539285)) (node (lf 1351843) (lf 565315) (lf 140203773452463) (lf 86871082516496))) (node (node (node (lf 9463472261) (lf 16107462768) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 14027448519) (lf 9408965512754617893054)) (node (node (lf 783713206245908614) (lf 2064451) (lf 783713206245908614) (lf 783713206245908614)) (lf 169328347856932) (lf 14966972575) (lf 3506485)) (node (lf 846764701413228684) (lf 1564735) (lf 128108608430249) (lf 3514795)) (node (lf 99517145063557) (lf 125907840344261) (lf 132507192107185) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 131952670539816) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 132505178595529) (lf 3449251)) (node (node (lf 86321931657363) (lf 16913301604) (lf 86321931657363) (lf 86321931657363)) (lf 106115288703145) (lf 57731139264581) (lf 3547567)) (node (lf 18144022470681) (lf 106115691405471) (lf 876643) (lf 3408241)) (node (lf 783718705347707014) (lf 40136939708425) (lf 2056371) (lf 16912678936))) (node (node (node (lf 22541666230281) (lf 12885426230) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 2785372) (lf 3293467)) (node (node (lf 18790686728) (lf 16913399920) (lf 18790686728) (lf 18790686728)) (lf 4228341787) (lf 1062977070777794724) (lf 3539273)) (node (lf 106113677910161) (lf 35738221944865) (lf 139104127590605) (lf 3539321)) (node (lf 101716705222821) (lf 8560262142083443753096) (lf 136904768684216) (lf 92369580261406)))) (node (node (node (node (lf 1335429) (lf 12886237248) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 15906480325) (lf 69827243532351)) (node (node (lf 42333143965709) (lf 139650862661696) (lf 42333143965709) (lf 42333143965709)) (lf 3557187603) (lf 6241755165) (lf 3522857)) (node (lf 120407060603027) (lf 106115557138605) (lf 66527500509225) (lf 3473751)) (node (lf 1351717) (lf 1630403) (lf 8855513644349823500462) (lf 98965710602256))) (node (node (node (lf 13221601413) (lf 2064547) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 16040714439) (lf 70926621089857)) (node (node (lf 82209907429036952849072140) (lf 125357748158536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 101716973625493) (lf 1144036915530023070) (lf 3473719)) (node (lf 52231030448159) (lf 35738356211743) (lf 136904835899593) (lf 3342691)) (node (lf 125906229436549) (lf 1630279) (lf 1085498367650955440) (lf 92369177608216))) (node (node (node (lf 13355901063) (lf 12080037940) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 132505178579145) (lf 3178761)) (node (node (lf 99516339658901) (lf 16644882552) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280873) (lf 59930162274341) (lf 3293509)) (node (lf 35736342749201) (lf 140200686117023) (lf 2056427) (lf 3539313)) (node (lf 22542605918217) (lf 12101532530700077023300) (lf 17114800375) (lf 98966515908636))) (node (node (node (lf 79791760533807327459983364) (lf 1884214) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030849705) (lf 22952001606) (lf 3178785)) (node (node (lf 101715094462601) (lf 17047715966) (lf 101715094462601) (lf 101715094462601)) (lf 12819325083) (lf 9076870068535266394310) (lf 3260747)) (node (lf 10805813401) (lf 11806492703664705601568) (lf 9298226494919463764140) (lf 3309947)) (node (lf 8560118009301034123428) (lf 876623) (lf 13946306040904549089338) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 13423108168) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 1695823) (lf 14093889002893577273406)) (node (node (lf 112710479093893) (lf 15302418532) (lf 112710479093893) (lf 112710479093893)) (lf 12550840499) (lf 6376087583) (lf 3260715)) (node (lf 981886983818403986) (lf 139101174472877) (lf 136904835916005) (lf 3244381)) (node (lf 55528894308389) (lf 5167980613) (lf 62129856913457) (lf 109960827043856))) (node (node (node (lf 7231862348606289805445) (lf 11274731560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 8781650092566125265038) (lf 3195139)) (node (node (lf 7674638256168252850316) (lf 136352864600136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 828761849185206420) (lf 14899937440) (lf 3277119)) (node (lf 122606218076311) (lf 69823350956063) (lf 136905372803241) (lf 3178857)) (node (lf 30239724216359) (lf 127007486189767) (lf 811059) (lf 13087473688))) (node (node (node (lf 22541129293831) (lf 109963242962996) (lf 22541129293831) (lf 22541129293831)) (lf 26941189333009) (lf 14027399313) (lf 3490067)) (node (node (lf 810731505810817156) (lf 16108052592) (lf 810731505810817156) (lf 810731505810817156)) (lf 136902151184537) (lf 13134568224772871192612) (lf 3227975)) (node (lf 35736342700049) (lf 1144019871287689390) (lf 13429734148749316948012) (lf 3539315)) (node (lf 10920940892388331929636) (lf 114912455614661) (lf 206716776947816) (lf 125354795368476))) (node (node (node (lf 110511187370119) (lf 2064438) (lf 110511187370119) (lf 110511187370119)) (lf 106114751766697) (lf 14564270233) (lf 3227941)) (node (lf 6789122479188201341064) (lf 33539064504349) (lf 9076870068535266164902) (lf 3178833)) (node (lf 12953329817) (lf 106115691421881) (lf 13503521126143666798638) (lf 3383707)) (node (lf 8560118009301034107016) (lf 1794253) (lf 17114816731) (lf 10604077086)))) (node (node (node (node (lf 2483101701) (lf 1884323) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 5302181903) (lf 1148555360443678910)) (node (node (lf 43432789811215) (lf 16107044931) (lf 43432789811215) (lf 43432789811215)) (lf 1482805) (lf 12913288357382577569822) (lf 3375413)) (node (lf 51131384569869) (lf 139100905971869) (lf 132506789404873) (lf 3162463)) (node (lf 88255274378863047984037892) (lf 6778626117) (lf 111225898279995991998988336) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 109962437656616) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 62127843385361) (lf 3293443)) (node (node (lf 150636448661523) (lf 15301697636) (lf 150636448661523) (lf 150636448661523)) (lf 170428463505458) (lf 1859683) (lf 3440961)) (node (lf 8191210140627843104910) (lf 34638307647519) (lf 8855486620552901755048) (lf 3285391)) (node (lf 96218610196615) (lf 1035937878814244998) (lf 2023635) (lf 10201423896))) (node (node (node (lf 13745036271621) (lf 131953475846196) (lf 13745036271621) (lf 13745036271621)) (lf 26941055115281) (lf 14698569875) (lf 3424537)) (node (node (lf 86871553228934) (lf 2064619) (lf 86871553228934) (lf 86871553228934)) (lf 1116994424494424216) (lf 1062977070778040516) (lf 3408201)) (node (lf 10805829789) (lf 1581121) (lf 132507057823917) (lf 3424633)) (node (lf 97318121824421) (lf 7969930299079227113608) (lf 136905708339416) (lf 136349911810076))) (node (node (node (lf 110511187370117) (lf 109964048269376) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607917) (lf 1794139) (lf 3211559)) (node (lf 7969822190145161576584) (lf 33538661785629) (lf 62129454227529) (lf 3391829)) (node (lf 303139) (lf 869299194305118368) (lf 140203907735759) (lf 3211649)) (node (lf 1433773) (lf 1679437) (lf 139105000063164) (lf 139648580960286))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 442403) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 7315628109) (lf 70927023824991)) (node (node (lf 110512261243017) (lf 131954281152576) (lf 110512261243017) (lf 110512261243017)) (lf 1466419) (lf 16846119067) (lf 3408169)) (node (lf 10404369013426501156891) (lf 103916399665309) (lf 66528037642313) (lf 3359063)) (node (lf 1368227) (lf 581699) (lf 131407143362735) (lf 9663963152))) (node (node (node (lf 10000343173) (lf 16643981347) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 14966989007) (lf 70927023808625)) (node (node (lf 927837190414786694) (lf 2064579) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387141674136125476) (lf 17114587295) (lf 3522869)) (node (lf 846763051944411276) (lf 35738356244535) (lf 136905372803301) (lf 3195235)) (node (lf 125906229469349) (lf 125907571875973) (lf 1085498367919587536) (lf 86871619387416))) (node (node (node (lf 11208351879) (lf 136350717116456) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 16174948559) (lf 3514795)) (node (node (lf 99516071190675) (lf 139653278580836) (lf 99516071190675) (lf 99516071190675)) (lf 106115288703129) (lf 57731139264549) (lf 3178821)) (node (lf 35736342749213) (lf 140200686117051) (lf 1007723) (lf 3441009)) (node (lf 1035923583015338118) (lf 57729259986953) (lf 1859795) (lf 139648178307096))) (node (node (node (lf 40133852274697) (lf 1597494) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 2785348) (lf 3326235)) (node (node (lf 153933775577096) (lf 139654083887216) (lf 153933775577096) (lf 153933775577096)) (lf 12819341499) (lf 128108608413863) (lf 3162443)) (node (lf 10805829777) (lf 70922862567457) (lf 139104127590573) (lf 3187075)) (node (lf 128104984289445) (lf 647245) (lf 2056315) (lf 98966650126366)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 13758931085) (lf 69826438225983)) (node (node (lf 86321394720901) (lf 13422362691) (lf 86321394720901) (lf 86321394720901)) (lf 3959873587) (lf 1567303803656044572) (lf 3162411)) (node (lf 120409073885339) (lf 106115557138589) (lf 13282160193960214593576) (lf 3490135)) (node (lf 29140078370853) (lf 1728707) (lf 9372026984762365821102) (lf 9664118800))) (node (node (node (lf 11074183301) (lf 17046683683) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 13893165199) (lf 1729453183866896448)) (node (node (lf 82209907429036952849055752) (lf 15436677192) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103915996881045) (lf 14967054545) (lf 3506487)) (node (lf 10551960982613844549658) (lf 69823350956087) (lf 136904835899561) (lf 3375461)) (node (lf 6641602578041397330052) (lf 5302198343) (lf 1085497268139327664) (lf 98966247473176))) (node (node (node (lf 13356032135) (lf 105565196386356) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 16174948557) (lf 3326217)) (node (node (lf 99516071190661) (lf 2064614) (lf 99516071190661) (lf 99516071190661)) (lf 136901614280857) (lf 13134568226422340206660) (lf 3342661)) (node (lf 18143888220177) (lf 140200551866527) (lf 1941613) (lf 3359091)) (node (lf 57727112241189) (lf 12101532526851584983048) (lf 16712130791) (lf 10469425180))) (node (node (node (lf 79791760605864921497911300) (lf 876598) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751783057) (lf 2801758) (lf 3293473)) (node (lf 119309428007063) (lf 1548349) (lf 9076870068535266394278) (lf 3293515)) (node (lf 10805813393) (lf 96718788228421268288176160) (lf 1957999) (lf 3342715)) (node (lf 8560081976655523119240) (lf 876635) (lf 17114833147) (lf 109961766567966)))) (node (node (node (node (lf 1597587) (lf 15301640227) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 5436465223) (lf 14093889002892771967038)) (node (node (lf 918828891648401540) (lf 1884227) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170899) (lf 8523604047) (lf 3309867)) (node (lf 1286173) (lf 139101174472861) (lf 128108608659657) (lf 3277149)) (node (lf 55528088969221) (lf 6778593349) (lf 111225898279995991999184976) (lf 125353990062096))) (node (node (node (lf 1105927) (lf 105564391079976) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 1712209) (lf 3227907)) (node (node (lf 7674638256168252850312) (lf 16913072200) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846776247694688404) (lf 14899871904) (lf 3350935)) (node (lf 7010483411371519295630) (lf 34638576148511) (lf 132506789159081) (lf 3211625)) (node (lf 30239321546759) (lf 127007083520135) (lf 203417839222834) (lf 109961363914776))) (node (node (node (lf 22541666164743) (lf 125356405981236) (lf 22541666164743) (lf 22541666164743)) (lf 35737416622097) (lf 132505178546321) (lf 3522835)) (node (node (lf 810733704834072708) (lf 16643981419) (lf 810733704834072708) (lf 810733704834072708)) (lf 136901614182553) (lf 13134568226422339960868) (lf 3293511)) (node (lf 10625473221738958618640) (lf 1144019871287689374) (lf 13429720636300764741676) (lf 3252619)) (node (lf 10920940888539839889416) (lf 119310502125765) (lf 206716776947816) (lf 15436316700))) (node (node (node (lf 110512261111943) (lf 17046683702) (lf 110512261111943) (lf 110512261111943)) (lf 97318390276241) (lf 16711884953) (lf 3309861)) (node (lf 7969714099905612644488) (lf 35738221977645) (lf 9076870067985174806694) (lf 3211601)) (node (lf 12953329809) (lf 106115691389105) (lf 140203907735783) (lf 3408255)) (node (lf 385069) (lf 1794255) (lf 17114816699) (lf 131951999451166)))) (node (node (node (node (lf 4630585349) (lf 1925155) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 7449862223) (lf 1148555360443547838)) (node (node (lf 87420906365063) (lf 16107724912) (lf 87420906365063) (lf 87420906365063)) (lf 33538661834789) (lf 17114587355) (lf 3391797)) (node (lf 10478164998020239958028) (lf 139100905906333) (lf 132506789404841) (lf 3211615)) (node (lf 88255274414894044026257412) (lf 5167947781) (lf 111225898279995991730552880) (lf 136349106503696))) (node (node (node (lf 10134560903) (lf 125355600674856) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 12396716465226540220488) (lf 3326211)) (node (node (lf 10134659219) (lf 15772450916) (lf 10134659219) (lf 10134659219)) (lf 170427993702438) (lf 13060772240729089523746) (lf 3473729)) (node (lf 8191210140627843072142) (lf 69823216672815) (lf 9150666052578913616040) (lf 3309935)) (node (lf 127005338443943) (lf 1646665) (lf 2023603) (lf 15771828248))) (node (node (node (lf 22541666164741) (lf 136351522422836) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446957) (lf 119860928987282) (lf 3473689)) (node (node (lf 1253401) (lf 17046683755) (lf 1253401) (lf 1253401)) (lf 1116998273120665752) (lf 1062977070778040484) (lf 3424585)) (node (lf 88521357598865) (lf 35738356260897) (lf 139104396091597) (lf 3449251)) (node (lf 101716168335525) (lf 8560226109437932765320) (lf 136905708339384) (lf 16912711708))) (node (node (node (lf 110512261111941) (lf 125357211287616) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607913) (lf 6376104027) (lf 3227943)) (node (lf 7969822190145161560200) (lf 11658630518499585654812) (lf 62129454227497) (lf 3424597)) (node (lf 319523) (lf 869299194305052832) (lf 140203907735727) (lf 3309953)) (node (lf 1417379) (lf 5436448837) (lf 16980590780) (lf 11274616867))))) (node (node (node (node (node (lf 1106053) (lf 1335350) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 14027432133) (lf 70927023595583)) (node (node (lf 6198790635083801870468) (lf 136352327729216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3691421747) (lf 1126021967331868826) (lf 3457321)) (node (lf 87421711769747) (lf 139100906021045) (lf 66528037642281) (lf 3408215)) (node (lf 1466531) (lf 811075) (lf 140203773255855) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 16644333688) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 16040730831) (lf 70927023808577)) (node (node (lf 927837191354310790) (lf 17046683715) (lf 927837191354310790) (lf 927837191354310790)) (lf 169328817643556) (lf 140202699612319) (lf 3359031)) (node (lf 846764701413179532) (lf 69823350956091) (lf 132506789388489) (lf 3228003)) (node (lf 125905424130181) (lf 918844288368394372) (lf 1085498367919587504) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 16912810024) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 14027448465) (lf 3547567)) (node (node (lf 99516339626131) (lf 1884267) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184565) (lf 55531981545509) (lf 3227973)) (node (lf 18144022437905) (lf 106115691307167) (lf 1941739) (lf 3457393)) (node (lf 1384489) (lf 44535120437257) (lf 1859763) (lf 10469269532))) (node (node (node (lf 40134926016521) (lf 13422362678) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783081) (lf 22817767492) (lf 3440925)) (node (node (lf 153933775577096) (lf 16913465464) (lf 153933775577096) (lf 153933775577096)) (lf 12685107355) (lf 135805726941383) (lf 3195211)) (node (lf 12953329823) (lf 11806208975238779502624) (lf 8855504637150434525356) (lf 3219847)) (node (lf 128104447385737) (lf 876621) (lf 8523833435) (lf 10603642910)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 15906480269) (lf 14093889002893577404510)) (node (node (lf 95118293082253) (lf 13423370312) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 1826911) (lf 3195179)) (node (lf 120407194820755) (lf 139101174472885) (lf 13282196222757233557544) (lf 3539287)) (node (lf 55528357437477) (lf 1859779) (lf 9372022478413690945710) (lf 105562780467216))) (node (node (node (lf 13221666949) (lf 17046986878) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 16040845519) (lf 3162371)) (node (node (lf 6493974569610265067656) (lf 13422649416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 846777897163571364) (lf 14899937488) (lf 3522871)) (node (lf 10551960982613844549646) (lf 35738356146207) (lf 128108474212521) (lf 3391845)) (node (lf 8412490009117514285188) (lf 4899528711) (lf 1007715) (lf 10200989720))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 14027432081) (lf 3457297)) (node (node (lf 99516339626117) (lf 17047535742) (lf 99516339626117) (lf 99516339626117)) (lf 106115288604825) (lf 13134568226422340206628) (lf 3162439)) (node (lf 35736342732825) (lf 140200551768223) (lf 62129722662989) (lf 3391859)) (node (lf 57727649128487) (lf 12101532530700077023240) (lf 17114783975) (lf 105563585773596))) (node (node (node (lf 110510650499207) (lf 16107044918) (lf 110510650499207) (lf 110510650499207)) (lf 132504104607919) (lf 2801734) (lf 3178789)) (node (lf 119307817394325) (lf 35738222026805) (lf 8781695141208057757862) (lf 3342667)) (node (lf 12953329821) (lf 11806492703664705503264) (lf 69826572574799) (lf 3416479)) (node (lf 8560118005452542083208) (lf 12175328519692063703106) (lf 16980599003) (lf 125354929586206)))) (node (node (node (node (lf 873787397950718084) (lf 15302156388) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 6376005711) (lf 14093884496544365527102)) (node (node (lf 918828892453732493) (lf 1884355) (lf 918828892453732493) (lf 918828892453732493)) (lf 12550824083) (lf 6375989279) (lf 3326251)) (node (lf 51131384569883) (lf 103915996946589) (lf 128108608659625) (lf 3293533)) (node (lf 55528894341157) (lf 4899512325) (lf 111225898279995991999184944) (lf 15436218384))) (node (node (node (lf 2617319431) (lf 11274838056) (lf 2617319431) (lf 2617319431)) (lf 7449468943) (lf 62127843434569) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846777897163456660) (lf 122060287901856) (lf 3375425)) (node (lf 8191075032088930599054) (lf 69823216705591) (lf 136904835670185) (lf 3244397)) (node (lf 10846892702916925472774) (lf 127007486173319) (lf 2056439) (lf 125354526933016))) (node (node (node (lf 40133852209159) (lf 15436513332) (lf 40133852209159) (lf 40133852209159)) (lf 62126769446959) (lf 16174948497) (lf 3375385)) (node (node (lf 87421443301523) (lf 16644923512) (lf 87421443301523) (lf 87421443301523)) (lf 864792845361676440) (lf 130307766132963) (lf 3342663)) (node (lf 88521357631641) (lf 1144019871287591070) (lf 139104396091621) (lf 3375481)) (node (lf 10920940892388331929608) (lf 119311039013061) (lf 25233981561) (lf 10469859356))) (node (node (node (lf 110510650499205) (lf 12885450816) (lf 110510650499205) (lf 110510650499205)) (lf 132503030833321) (lf 136903761928345) (lf 3326245)) (node (lf 7969822190145161576596) (lf 35738221977629) (lf 1908841) (lf 3293521)) (node (lf 7084274890716363292816) (lf 106115557171361) (lf 132507192058063) (lf 3441023)) (node (lf 483373) (lf 1794243) (lf 16846119099) (lf 136350046027806)))) (node (node (node (node (lf 4630618117) (lf 1335403) (lf 4630618117) (lf 4630618117)) (lf 11611185293) (lf 7449731087) (lf 1148555359906676926)) (node (node (lf 96217938927759) (lf 16643981379) (lf 96217938927759) (lf 96217938927759)) (lf 1387141674136125476) (lf 14967070879) (lf 3424565)) (node (lf 720662262378037388) (lf 7084401006900703232156) (lf 136904835915977) (lf 3277151)) (node (lf 99517413531813) (lf 6778560517) (lf 111225898279994892218925104) (lf 16912613392))) (node (node (node (lf 11208302727) (lf 15436415016) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 12396576851988690042896) (lf 3350935)) (node (node (lf 10403094675) (lf 131956697071716) (lf 10403094675) (lf 10403094675)) (lf 170428463505446) (lf 15504023779) (lf 3506497)) (node (lf 8191210140077751713934) (lf 69823216672799) (lf 893035) (lf 3342703)) (node (lf 127004935774343) (lf 44535120453701) (lf 2056419) (lf 131951596797976))) (node (node (node (lf 40133852209157) (lf 16912908340) (lf 40133852209157) (lf 40133852209157)) (lf 35737416572945) (lf 22817767492) (lf 3490073)) (node (node (lf 153933775577096) (lf 17047576702) (lf 153933775577096) (lf 153933775577096)) (lf 4228358203) (lf 1044961022799544484) (lf 3457353)) (node (lf 106113677910169) (lf 70922862583869) (lf 139104396091565) (lf 3473785)) (node (lf 101716705222823) (lf 8560262138234951729288) (lf 136905708208312) (lf 139648446742556))) (node (node (node (lf 92919001391241) (lf 15436611648) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 8255152219) (lf 3309863)) (node (lf 17044376608787) (lf 106115557187765) (lf 66527500738633) (lf 3473749)) (node (lf 417827) (lf 869299194036617376) (lf 132507191861423) (lf 83572547584016)) (node (lf 1532077) (lf 6241787981) (lf 139105000063164) (lf 11275624488))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdaa2f5c5450bd5 0xada476c1450656 0x822477c0cf0346 0xf721a2c3450692) (w 0x1dbc39743498a46 0x23c614382a08e5f 0x1b64479c7730e09 0x1a9e3b986a691eb)) (q (w 0x38415d88f78cae 0x6cc15c48f9850e 0x1a440cd81f9067a 0x18d431886370cde) (w 0x13b247dc0050c5e 0x186247ec5bd0b8e 0x195a2e0c5bb0b82 0x240623688ff91e6))) (q (q (w 0xaea481c06501ca 0x1ddc35686130b62 0x1c2438686430c8a 0x128c24f83f88c87) (w 0x241614382ba8c8b 0x1dc2483c5ed0bf1 0x190c23649098ee6 0x20d2485c4990c87)) (q (w 0x2182486c88705aa 0x2152483c85f120e 0x243e42d885f0aae 0x1fe2488c5b70bf1) (w 0x3ea489c88902ce 0xb1441a491582c2 0xd1c10449178592 0x11cc45943438686)))) (q (q (q (w 0x11c43da491988ea 0x17f248dc9190f82 0x14dc2f1491d8bda 0x1c143b986f8923f) (w 0x1fdc0b388869243 0x24963b786b89247 0x2112493c2d31219 0x24364868927059e)) (q (w 0x1192493c30f1239 0x24ae23489299242 0x1d36324874d0b69 0x24b616482cd1089) (w 0x24be2f683190bf9 0x1a7a498c34f0411 0x5843f4469f8eba 0x1c2a499c0fb02e6))) (q (q (w 0x1a9c34d49358e92 0x24e63b786fa926f 0x24ee43182cf1065 0x192434d493d8f5e) (w 0x2496492869c927f 0x1eac3d882d10f81 0x1d7437e490d921a 0x47608e84670cce)) (q (w 0x245c3d582c30f61 0x199e239887a88cf 0x1fb237ec473116d 0xb5442e494188e6) (w 0x17ea4a1c92d1062 0xcb430949458bda 0x1aec34f82a6928f 0x14c42f1469f86ce))))) (q (q (q (q (w 0x252e13982089293 0x25363f482cf0fc5 0x4da4a7c27d0701 0x103c2ff495182ae) (w 0x255622884b892a7 0x18024abc2870545 0xb3c41849598aae 0xaba48bc917109a)) (q (w 0x1c84376495b834a 0x25760fc83ef0d2a 0x11a24afc2950561 0x9f41bc441b8836) (w 0x258e2be85a692c3 0x1a5a4b2c30f0bf9 0x1d6234bc1f90c7e 0x255c2eb869d0ede))) (q (q (w 0x25a62d984d092cf 0x8224b5c31b0bf9 0xb24419496d8be2 0x101c1f0496f9096) (w 0x854104497187be 0x25d63b7869c92e7 0x228641388a1002d 0x1a8a4bbc55d0c01)) (q (w 0xa8c4bcc7010e46 0x25f6143897b88ca 0x25fe39887490dfd 0x1eda4c0c4d108ca) (w 0xdc24c1c7bf09f2 0x1c8c3804985924a 0x261e2e585dc8e03 0x21324c4c2cb0bb9)))) (q (q (q (w 0x6140f7498b82e6 0x1534300498d8306 0x1aec3ae875a931f 0xdbc4c8c5d50eb7) (w 0x265649c87589327 0x26662eb899788ca 0x7e24cdc62911c1 0x172c2ef46958d2a)) (q (w 0x58425284b6933b 0x148c0df81f0933f 0x268e20585a49343 0x42e22d810b090d) (w 0x26962af82770b59 0x1926324870508d9 0x1a7415d86410d51 0x26a64ab89a7850e))) (q (q (w 0x1f863f087eb002d 0x5a60b483150701 0xa9a3f5c32d057d 0x26160c98261130a) (w 0x212a4d5c08101e9 0xae24d6c7af059a 0x1d7438449af865a 0x17b430c47098eee)) (q (w 0x26c6033877e8eef 0x1434887550c69 0x137c11085689367 0x8840f949b589b6) (w 0x8222b4c5690436 0x1ba24dbc3070632 0x1dbc36d49b98eaa 0x158c26d49bb8df6)))))) (q (q (q (q (q (w 0x26fe2b184dc937b 0x82215cc2870571 0xd4a4e0c309063a 0xd4e09e813705d6) (w 0x117a31ec63f0c79 0x82231fc6410df6 0x1c8c3864641843a 0x257a386c6ad0df7)) (q (w 0x64c0e9495f818e 0xcb415c49c389fa 0x21f41ca887a8573 0x271e176837c938b) (w 0x169c211856107f1 0x16924e4c38b0b56 0x15ac4e5c5ab0436 0x77c0e149cd8b4a))) (q (q (w 0x17d410449cf8472 0x1c3638682bc93a3 0x1b82235c28708d6 0x191c33046e18e46) (w 0x274e1ca845e8cc3 0x18d631b86350009 0x18de120823906f9 0x169c2d584090ad5)) (q (w 0x214c1ca885493ab 0x21a41ca886693af 0x1a2e323868a93b3 0x822357c6470d5d) (w 0x191c35249db837a 0x1a964d981f88c8f 0x26ce0c5839109bd 0x22fa348c69103f1)))) (q (q (q (w 0x1ba41f749dd8a06 0x277e17f82088dd3 0xc1618b83050411 0xf2a18bc7490e8d) (w 0x121a3a3c39509f6 0x27862f984a70212 0x1a7634e876f0cb1 0x270a36dc72f0db5)) (q (w 0xcfc47c49c384c2 0x27963a486de93c7 0x13724f3c6bb06dd 0x24e432c49e98aca) (w 0x39c4f6c46513d7 0x18c4317800493df 0x18c619f82be8c5f 0x1974343c7490d0d))) (q (q (w 0x38447f846e93e3 0x27ce386846e91ff 0x152c4e849f5850e 0x118c4f580e093a3) (w 0x27e622d85c893ef 0x196a4fdc10907f1 0x27f635d865b8eba 0x186a4ffc32b057d)) (q (w 0x6144e74a018bda 0x1c16382846e939f 0x1d1a311c34d0c45 0x1fc05a46d98db2) (w 0x280e19f890a8e8f 0x3f2311c5f50c45 0x9941b64a05810a 0x282616685e0940f))))) (q (q (q (q (w 0x1d1a4efc30b13bd 0x11d42ed474784fe 0x176c23883b89417 0x9043108a0d8852) (w 0x1341c581850386 0x28460a084b4941f 0x17b442f89f510e5 0xa82509c3ab0362)) (q (w 0x11c42ed4937926e 0x284c5068618942b 0x17342728a0f1312 0x2836026838b09d2) (w 0x176a507c5cd1429 0xeac4fa4a138b9a 0x98428481d693eb 0x1dcc4728683142f))) (q (q (w 0xee421187050b56 0x8e403482c71116 0x26240e188490bba 0xeac0c289f510c2) (w 0x21d450788b70716 0x28340d8804d0f8a 0x173427284e91416 0x4e421689fa89cb)) (q (w 0x10b61c58645027a 0x184a274c4751411 0x133a322c4990666 0x39a382c2a30b66) (w 0x1a428481d713e2 0x142403481d693eb 0x17ec26c82ae93f7 0x177c2db85bd1413)))) (q (q (q (w 0x8541574a0d8bc6 0x283e10d85fb0b86 0x257250cc09f0169 0x1772080c1010206) (w 0x13c2081c5cd0a32 0x286e2e68513097e 0x27ba4ddc9bb07a1 0xe5423249ef8286)) (q (w 0x287e24c88e8943b 0x2886236892108c5 0x288e03480630f25 0x277e18788db13bd) (w 0x289618083110411 0x1192513c4a50c39 0x6bc1574a29938a 0x11ba515c1ff0526))) (q (q (w 0x163236fc6df126a 0x1b7c1e649358856 0xf3647a83cc945b 0x16723a2c75d0e89) (w 0x127c089475d8e82 0x112425c4135826a 0x25fe4bf84cc91eb 0xd0a3b8c93f0ee1)) (q (w 0x24fe1bd838104f6 0xef4517c9d708c9 0x28ce2d886169463 0x1fe2490c92108bd) (w 0x1cc251ac8eb0932 0x1d1436e47318e92 0x19c21d83d10b3e 0xe0413c83428dbb))))))) (q (q (q (q (q (q (w 0x23cc3ab474586f6 0x28e62e9846d146f 0x118a384c70908d9 0x22b24cac5d3132a) (w 0x155c2fd4a3b8a16 0x25ce11d8972947b 0x25ca51fc04109e1 0xe0415882b70526)) (q (w 0x290e2e382ae9483 0xf42522c5cf09e1 0x171c1594a478876 0x292620484b88b8f) (w 0x149c525c4510b55 0x18f631e8004949b 0xf42527c5cf09d9 0x140445f4a5180ce))) (q (q (w 0x27405a4a538a0e 0x295e0d582b294ab 0xe54494c92908d9 0x2400380da94b3) (w 0x296e2db85fc8013 0x1b0c3604a5d8bbe 0x126438486448d83 0x29864e8861a94bf)) (q (w 0x298e3cf826311c5 0x2996228851b07c1 0x299e0b3834306fd 0x822534c48f0965) (w 0x19a2535c3130606 0x11c44a446698d86 0x29961da8a649293 0x29b62eb875b06dd)))) (q (q (q (w 0x188430e857d13a1 0xaec191861c94df 0x1b1a538c5b10bca 0x1b1e1d083ef1372) (w 0x26e6313862b11c9 0x22c2539c62b11c5 0x29ba53ac50b0a0e 0x173c2ba86231262)) (q (w 0xc2c13d83808c47 0x17e42df84e09263 0x8241a6861c94ef 0x151c2fd4a7993a2) (w 0xdec1588a410b86 0x18944754a41861e 0x187c2db862094f7 0x22d41ca88c28c3f))) (q (q (w 0x36e14a80da8c43 0x60c014821f035d 0xa660c3829894fb 0x16222c7c5490b1d) (w 0x15242c545898a92 0xee61c583b88b17 0xea21c6c38d08b9 0xe241d343a98712)) (q (w 0x70e0c281c2874f 0xeea0e2c1850389 0x15242c643bb8716 0x159e2a3856688bb) (w 0x6ba2b5c5470ad5 0x60c0d641af8306 0x16360c18972835b 0x155249ac5491269))))) (q (q (q (q (w 0x14fc2a945558a7e 0x6e60be81b88aa7 0xa420dbc17d036d 0xe0c1d0429182fe) (w 0xec61c283b08743 0x12f22b9c5410ae5 0x5ec0cd44bd8a86 0x6760bd819c8337)) (q (w 0x283a4b9c0751341 0x8044e449a18632 0x15a62a385688403 0x28aa216c15b0859) (w 0x58c3a24207840e 0x106e24a841a8e8b 0x23ea36ec2630db9 0x18ec00248fb82f6))) (q (q (w 0x18ce31980048c77 0x2ea002c6390009 0x195405d46398ca6 0x194e34681f88177) (w 0x7e232ac68f03f1 0x1a6414841f98d26 0x1a3637283ee8523 0xfba347c6e707dd)) (q (w 0x1bb41f746938dd6 0xfbe37783ee8d33 0x12f2210c6f10841 0x1cac25e46e58e4e) (w 0x1bae39284bc8dcf 0x16d225ec7290979 0x1d4c2da46ed8e9e 0x16d63a885b48ddf)))) (q (q (q (w 0x17aa378c7690bd5 0x1dac2f547258eda 0x10863b984208bd7 0x193a376c76f0dd9) (w 0x1c8c32f464f8e92 0x18e639186388cbf 0x2ea328c6c30ca1 0x1d9433c40bb8d86)) (q (w 0x1b0e3b286ce8cf3 0x194a367c7650e35 0x1d9434646538eca 0x19c63b386708d1b) (w 0x1952319c7670c65 0x1d9c34746558ece 0x1bae3b386ea8d1f 0x19f2339c7550ce5))) (q (q (w 0x1d54369467d8eaa 0x1b963aa86e48da7 0x12364c73b0d91 0x1cec0fc40058e76) (w 0x1a4e39d869283f3 0x19b2331c7210cc5 0x1c84365466d8e42 0x1b5639086d48d97)) (q (w 0x1c5a37bc7210ded 0x1c8431d47178e42 0x1a6639086988c77 0x199233bc6b50ced) (w 0x1ad434046658d6a 0x193635a864c8d03 0x5a1c4c389002d 0xe2c00b46b5901a)))))) (q (q (q (q (q (w 0xe3e1c780168717 0x5a1fbc3f7002d 0x224c00b471b9072 0x1c8e44780168e43) (w 0x5a393c879002d 0x22a400b4729914a 0x1cee44e80168e57 0x5a3a4c865002d)) (q (w 0x1ecc00b474f912e 0x1d4e42880168ea3 0xfe200bc791002d 0x341fc4015802a) (w 0x4600883f8801b 0xe3a1fcc1790d69 0x604373438f8312 0x12f60c084bc8d6b))) (q (q (w 0x1b92373c1810dd5 0x1ffc38d41818302 0x1bae40b87208dcb 0x1c9a38dc8130e45) (w 0x20ac39447219016 0x1c9e417872a8e47 0x1d22394c8230e75 0x206c3a7472b900e)) (q (w 0x1d263d487508e77 0x5a3a7c8030ea5 0x142436e40178f0e 0x1c160c987048dbb) (w 0xa7a3a8c99106e1 0x29923a9c19312d2 0xbdc3ee475580e6 0x142c28088aa8ecb)))) (q (q (q (w 0xa2c14486a48ecf 0x25d439787528d4b 0x4400a88a08ea7 0xf8a3b4c8d7001a) (w 0x1dae2938451074a 0xaea3b6c32b0575 0x9dc18f476f8d5e 0x18042fc85ad0be2)) (q (w 0xc823b9c5290aae 0xacc26e82930ab6 0x14a40d285c7056e 0x156422685a48643) (w 0x127425080108f0f 0x159c11285fc8f23 0x20363ad836a8f67 0x176241cc2f70ea1))) (q (q (w 0x20342ea4851932e 0x114429a83e08bab 0x21962ba85a6901b 0x1ddc30e824906a1) (w 0x124c34c43518bda 0xe5445b4879892e 0xcac43a488f918a 0xa1c3b648938666)) (q (w 0x227642d886f112f 0x229631582651325 0x2152454c99111d9 0x2392476c85b09f2) (w 0x21ba4b4c8c509f2 0x23124c8c86909f2 0x1fb24c9c8b709fe 0x22aa4e4c7ef09fe))))) (q (q (q (q (w 0x219a507c4f90a0a 0x23aa515c86909fe 0x13e44714a658c4e 0x2322540c8c314ff) (w 0x1ecc2fc4a8389f2 0x128422284ae8f67 0x1fb41958866950b 0x214c27f8854950f)) (q (w 0x230c27f88b49513 0xa1c49b89049517 0x1d6c2eb49378656 0x13d42b686108eb7) (w 0x2da27ac5bf0bca 0xb41574a8d844e 0x824103c2070526 0xe041bd89a10476))) (q (q (w 0x29f40934a419482 0x2a3e4f5846094fb 0x25b2548c93908c9 0x25b630085fd0436) (w 0x165a549c5ed0c39 0x290254ac54d0ada 0x8840d74a41861e 0x170c15782b1005a)) (q (w 0xac20d7c6010bfa 0x822103c293040e 0x165a13cc27904da 0x74a54bc53f0a82) (w 0x1e720e9c17d02f6 0x9e641388d704f2 0x155634c87390aa9 0x230239cc28f0575)))) (q (q (q (w 0x1f9a46bc50709fa 0x17f254cc8750696 0x543904a9b8be2 0x167a54ec00d0022) (w 0xe541e844cb8996 0x6d415e4a9f80d2 0x3400887269543 0x1dc05b472791be)) (q (w 0x1bc52a4077811a 0x29561a5837c80df 0x1aca19cc3390c25 0xd0616f834103f2) (w 0x2282359c32306f9 0x1842037c07700de 0x184203bc22d045e 0x133a116c5450a82))) (q (q (w 0x9144db4aa38a86 0x1d8a2a4c1850a92 0x15d42d54aa58cc2 0x100c20284d4954f) (w 0x2aae2af83429553 0x2ab615a85c30bf9 0x249c46e4aaf861e 0x1332558c8d91102)) (q (w 0x10142664ab38b66 0x2ade2a685f8956b 0xe22551c53f1545 0x443754ab98062) (w 0xaf2375c00d002a 0x27c40ec4abb8396 0x20ac4ef49f181ce 0x60c55c4abd861e)))))))) (q (q (q (q (q (q (q (w 0x2a764418a9c9573 0x18fa55fc18b09a9 0xa0447243fd87fa 0x150c266463f8f42) (w 0x17a43084ac18a7e 0x2b162bd87769587 0x2b1e18c855f1289 0x2aae1be8aab0b59)) (q (w 0x94612882590d29 0xdaa037c15900dd 0x39a0acc65b0d76 0x17c42ff46bb93fa) (w 0x9bc1a28a6093fb 0x17bc3b44a6184f6 0xa040b1837c9593 0x11540b18aaa9597))) (q (q (w 0x91410441638502 0x16fc2f884f109d6 0x2aae30085fd0abe 0x2b362d8856d0c2d) (w 0x2b3e221844b0ed1 0x13ca568c9770ed1 0x1aec1b74ad38af2 0x26dc2af85fa8d77)) (q (w 0x4455c4ad58412 0x2b66008872a95af 0x23de07288f7057d 0x1c9e46f80150e4d) (w 0x277246fc31b12ed 0x9bc10449dd8a12 0x60c1574adb84f6 0x2b1c1a24add830e)))) (q (q (q (w 0x540088728958f 0x1a9c15d472991a6 0xa4c15a4adf8d6e 0x25c41d483de95c3) (w 0x13ac12281c292e3 0x196c4f34ae389e2 0xf8401383d88cb7 0x2b96124858a93cf)) (q (w 0x176a573c3a907b5 0x109c22e4ae98b96 0x2bb60e281ec95d7 0x13b2577c7590bad) (w 0x172c30184eb09ca 0x2d4011809889cb 0x32c15840b38166 0x2bce22084b695e3))) (q (q (w 0x91c0524af58946 0xfd424f8139026e 0xd541028356826f 0x1ec06680fc86ab) (w 0x2bde2ab85f886af 0x11a257cc38d0b91 0xc5c2ca4afb891e 0x108c1dc4afd8e16)) (q (w 0x173c2ba8a6095ff 0x28fe01f8a3e94c3 0x2672580c5590b59 0x191c1524b0388ea) (w 0x13e44214b058316 0x36407d4b07907a 0xd5c06b86e49613 0x3dc01e80fc9617))))) (q (q (q (q (w 0x18bc36283a0807b 0x156c0d484dc961b 0x2c462828842961f 0x1372589c5cd0bb9) (w 0x14942ee4b15897e 0x144c25f84da962f 0x173428985dc9633 0xeb420d84209637)) (q (w 0x2c5a20dc8f30ade 0x2a4a210c5571222 0x249c42349118b96 0x2c7622885ac962f) (w 0x119258fc1170259 0x9942ce497f92fe 0x2c8e22884b69643 0x175a592c47d08c5))) (q (q (w 0x2c9e2378a37946e 0x1d5a4a7c2c3129d 0x2ca615d85d70d4e 0x382595c4bf0b91) (w 0x5cc2594a8f951e 0xac414a8ab8965b 0x10d425a4ab9856e 0x24e41c18464965f)) (q (w 0x2cc61c2846f0e0e 0x12ca599c1410965 0x53c0704b3582c2 0x2ce64bc82a0966f) (w 0x4f259dc57d0c3d 0x11ba59ec61f0496 0x176259fc75711e6 0x2d0e4798b418eae)))) (q (q (q (w 0x13aa5a2c4570969 0x173c2c08b478766 0xb240d282b69693 0x173c2ba86189697) (w 0x2d3e0fd8098969b 0x1802110c2210359 0xc542fe4b51862a 0x2d56535891c96a7)) (q (w 0x2d5e0d282c3056d 0x17625accb4308dd 0xc4c2fd4b5b8eb2 0x25aa5aec5650bda) (w 0x1dbc3874b5f8bda 0xcac0a488f896c3 0x49c01180f496c7 0xd3c5134b658192))) (q (q (w 0x25aa5b3c5cb0bda 0x5744d54b698b86 0x2dae2988ae89357 0x5760ae807f01e5) (w 0x178a5b6c51f1425 0x176a5b7c47505a6 0x284a5b8c5cd0a32 0x5bc25a4b738a26)) (q (w 0x2dde2ab84dc96eb 0x26fc5bcc3a709bd 0x2df60b584b296f7 0x12ca5bfc2ed0bf9) (w 0xaa426e4b8182b6 0x1864572861c9707 0xc3c52e4ae58b96 0x120c2594a5d858e)))))) (q (q (q (q (q (w 0x2e1613f85aa8907 0x2e1e03882cf03e1 0x44a5c4c5b11651 0x12ca242c5f1090a) (w 0x6fc5224afb95f6 0x1802522c3b5097e 0xa1c3764a499492 0xcac0a4836a9717)) (q (w 0x2e3e0b084b4971b 0x16925c8c38516b1 0x27b40704b93847e 0x2e562f68af693db) (w 0xdfa5cbc5010bb1 0xdc25ccc1eb0482 0x155c4fe475b8eb6 0x1ee03d876a9737))) (q (q (w 0x2d6a3b5c4bf09bd 0x2ce42324b5b9272 0x2e7619683689673 0x2e7e24e85f3090d) (w 0x2e8621284270c3d 0xaea5d1c1610955 0x2e9e1438ba5865a 0x16725d4c2ed11e1)) (q (w 0x27ac0714bab84c2 0x2eb616385dc93d7 0x3d25d7c31b12b1 0x72c15f4bb180e6) (w 0x2ed60df81ee9767 0x171426f822109b5 0x2ede22883e28443 0x13325dcc54d0b3d)))) (q (q (q (w 0xbc07c4ab7956e 0x9241044bbb804e 0x13b421583b8977b 0x3141594bbf89e2) (w 0x21407d4bc1834a 0x2b125e2c4731787 0x87c0d64ac58942 0x279c20583a8843f)) (q (w 0x8fc22e43d987b2 0x69414982ae93cf 0x252e133894a978f 0x27042bc826b0b4d) (w 0x9ac0f84bc98c02 0x173c2754bcb837a 0x101423e83ee979b 0x15d42e784f2979f))) (q (q (w 0xcdc19e895c97a3 0x25642f8864097a7 0x13ac26e82450bf2 0x173425f8a1b0aae) (w 0xc40d64bd58a32 0x2f5e26d821d035b 0x25642fc85bf09ba 0x8e40f74bd98aae)) (q (w 0x2f6e4db82ad03e6 0x27f252ac16714a9 0x1d224fec2091382 0x1ef40068011002a) (w 0x110422480108e93 0x2f7628288c88f7b 0x8945efc2e50411 0x1ca25f0c5fd0bf2))))) (q (q (q (q (w 0x382394c8d3001a 0x8c0f448d38286 0x940f440238052 0x1a941504025805a) (w 0x1a9651b846c805b 0x28de12584310b15 0x23cc15e803b08dd 0x2f8e3b187570d5e)) (q (w 0xaf220ac4150761 0x74c5f2c6830d4e 0x13dc298882104c2 0x20625f3c17f02fa) (w 0x2fae2ed8be98b9a 0x241435686fb08d9 0x2fbe24c86a497db 0x2fc60708aa50bb1))) (q (q (w 0x3825f9c5211031 0x97c35d415982b2 0x1d7c2ec4bf580c6 0x3341fc4bf78d0e) (w 0x189c5f743f9818a 0x2fe624c846c97df 0x2fee22b81710169 0x74a5adcb5b08c5)) (q (w 0x2c525fec50704c2 0x20640d28bff8aae 0x300627b84ff102a 0xaf2601cbe90bbd) (w 0x5f42ec87630d5e 0x301e4028c0582fe 0x13dc604cc03104a 0x26dc1fc8ab89817)))) (q (q (q (w 0x2f2c3aa83e3181b 0x20644108451010a 0x5e427f84f91022 0x302c6018825103a) (w 0x2145ed4c0f9812 0x137440885c71486 0x20740bc85571802 0x6fc6064bdb834a)) (q (w 0x12fc0f784df037a 0x14144088819010a 0x20540d28bdb1042 0x209440e8179181e) (w 0x2f6e6048c0b1806 0x136c2bc89b71571 0x1d542ab85a507f2 0x20544108451097e))) (q (q (w 0x140428388111032 0x30245ed87fd0a16 0x209440e81791816 0x115c25c43f99806) (w 0x208412f878502e2 0x74e5fb8bfd03a6 0x6a42bc8b9b0411 0x155c26e85a50552)) (q (w 0x206440a8451097e 0x142c28088211022 0x20240e984f70a0e 0xb2416288250ffa) (w 0x20740bc83f9059a 0x20142858c0483a7 0x1414600882087f3 0xfe43fe8c051573))))))) (q (q (q (q (q (q (w 0x204423a8825100a 0xaf20e9c1d308e6 0x1f1a1fcc17f02fa 0x20b42f6896b166e) (w 0x1ab432f85d70c4e 0x1e9c1fc86a70eae 0x1ff25edc80503a6 0x256a55ccab90a16)) (q (w 0x16aa4adc7fd0586 0x11442af8379177a 0x1ff441082c31296 0x20740bc850109f2) (w 0x301c55c881109ee 0x25942f8830f0c02 0x256a0bccbdb1012 0x20542ab88210a0e))) (q (q (w 0x259430085c302f2 0x301c5ed8809061e 0x20945f48bac82f3 0x2fa42ee481d82f2) (w 0x20844ac881492b7 0x1ff440885090a06 0x209427b895b0596 0x11c45f54ab982f2)) (q (w 0x209427b8ab9177b 0x13dc5de4ab982f2 0x20525dec179104a 0x140c40c882117fe) (w 0xaa45de88110a12 0x256c16587fd1572 0x20560bc882509ee 0x25ac3e3814f01cd)))) (q (q (q (w 0x197c4d7882d0bda 0x75434186890d4e 0x20540bd817f02fa 0x1e9c4ad82cb0ffa) (w 0x201440e880903a6 0x23fa344c179104a 0xf841d584b90282 0x20443c2847108a6)) (q (w 0x1a24027806900c6 0x1e9c4ad82cb0ffa 0xf860bc882503a6 0x11c452e8be71011) (w 0x20141f08179104a 0x1a45f281d48d13 0x5fc0be86891022 0x74c3d3880502f6))) (q (q (w 0x2fcc3fe417d902a 0x5e441283e102fa 0x5f6386846c82f3 0x177a0d4c1a913d1) (w 0x57c1bd41d388ea 0x1a262e78a0087c3 0x8fc47e470d8aea 0x1e9e29985dc8f0b)) (q (w 0x5723e3c40b074d 0x173c30e47fd8592 0x20460de8ad29013 0x205616182ff178d) (w 0x13920bcc1791051 0x11d42f148198aea 0x208623885e2903b 0xfe635383f91009))))) (q (q (q (q (w 0x159a402c47312a9 0x2812412c40f044e 0x1b441d8482988e6 0xfe434d82a2905b) (w 0x5e4400817b02fe 0x5ee16783e082f3 0x5840bfc4a50965 0xfe61348a1887c3)) (q (w 0x12e207ac08501e9 0x179c3764425884a 0x206628c88189003 0xe9a4adc3ab07bd) (w 0x11342d64a058062 0x115c25b4a198aba 0xc544bb4a5d82e2 0x12f61c384bc9573))) (q (q (w 0x1ad20c0c3870301 0xe1c37346b5870e 0x1b9e2398754870f 0x1ea3aac5cd1655) (w 0x14745e5407b88e6 0x2cae29f8bce95a7 0x20425dec2c91781 0x140c54f48118a3a)) (q (w 0x155629f8554953f 0x2fd25ccc2671731 0x16dc27a4bc182a6 0x106e24a841a89eb) (w 0x13ca5e4c51d1791 0x2ef2277c4ef0b72 0xffc1fe44f3852a 0x2ef62928bd887fb)))) (q (q (q (w 0x25c220dc4370835 0x22e25e5c3df005e 0x20c3ce4bcf8a02 0x1d44504bd9908a) (w 0x5456b4bdb908a 0x28ee51d883e95af 0x26c651189b10f69 0x1804412c825024d)) (q (w 0x2f9e35a874c97cb 0x117a5f4c1990545 0x5e458649bb9376 0x2fae2f7896a961b) (w 0x18025f9c51910fd 0x173443f440b8816 0x2fde5f9898917eb 0x2f525fec4530971))) (q (q (w 0x23cc514846f0756 0x38c32c86571272 0x176c238887b00d2 0x220c405887f0b9a) (w 0x2fcc5fb88350f62 0x220c166881c9107 0x114423c488397e6 0x3825eac4b3096a)) (q (w 0x29ec4714bf39202 0x2fde2f6880894f7 0x1802375c8bd0dd5 0x29ba5ffc55f0632) (w 0x1ddc2be822517c2 0x17e42ae86eb093a 0x205c45e8ac5123a 0x1a6425e48bd8bda)))))) (q (q (q (q (q (w 0x2bc61648af09803 0x2122601c4090acd 0x1c06a4c058a02 0x1c7424d4c07801e) (w 0x229c46e8c098d1e 0x30362a784cc9817 0x4f409f81570225 0x55e14782bc8227)) (q (w 0x11b2105c20b0339 0x13fc4584b439686 0x7a2507ca0f117e 0x10942594c0f8376) (w 0x30461a58a26884b 0x1d64323872f0e09 0x1552609c5d90ec6 0x8362ca859d041a))) (q (q (w 0xcb41438adf06d1 0x91c1118bde95bf 0x4e44a8811f0242 0x88e5c486108273) (w 0x25724a8c6d70761 0x2e260bc8491092a 0x3925efc2890541 0x5e40804c158292)) (q (w 0x18be0bc862e8203 0x18ca002c1790009 0x5e431e463382f2 0x18d60bc86348c7b) (w 0x1a5231dc1790c75 0x5e434b469582f2 0x1a460bc86908d2f 0x1952329c1790ca5)))) (q (q (q (w 0x5e40fc465582f2 0x25760bc895c83f3 0xd02128c17904a1 0x5e45e9434182f2) (w 0xb60bc802c97a7 0x5e62f085cd10d5 0x178631d867f036d 0x305e29985211191)) (q (w 0x1b4325c62f0c95 0x17742e588749833 0x307624a86149837 0x307e2e585cd119d) (w 0x30862ae844b0b49 0x1d22611c63d07dd 0x155c2d64c258942 0xa8a614c451184f))) (q (q (w 0x170c2fc4c2b8326 0x278e0a189e2985b 0x13bc4edc18513b5 0x89410d837c985f) (w 0x30c616283568437 0x13fc4cbc9970ba5 0xeb42344c33872a 0x5245f94c35892a)) (q (w 0x7ec102831e986f 0x8be11785729873 0x222261dc2f70541 0xe4c6114c3d8c56) (w 0x10602083b8987f 0xec2620c51109d9 0x3f2621c6e90da6 0x392622c0fb017a))))) (q (q (q (q (w 0xa642e44c47828e 0x312633080e28533 0x18d2410c52b1041 0x11f44ae4c4b8076) (w 0x313e1d584ee989b 0x2d0a4a8c63d12a1 0xeac2374c51891e 0x31560c584dc98a7)) (q (w 0x236c2a3854b0bf1 0x152e16981d28a8f 0x236e26e81ad09b5 0x11b262bc3ab164d) (w 0xeac2344c598922 0x317622b85a498b7 0x11e025804706a5 0xaba5cec6271739))) (q (q (w 0x83c32a4c5f850a 0x24941b44c618cf6 0x1b5e31e86d6924b 0x1a42035c64b00d5) (w 0x9744ae464b8ce6 0x318e0c582a68ce7 0x1b6e26686db0795 0x1544632c54f12b9)) (q (w 0x31a62e685de98cf 0x2a42635c2ed0541 0xe7c2684c6d872a 0x1b041b34c6f832a) (w 0x153c1fe859e98e3 0x31d603483d098e7 0x266263bc4530961 0xe42374c798722)))) (q (q (q (w 0x12cc229847898f7 0xec31e4c7d896a 0xb8e171810498ff 0x167a640c6550cf5) (w 0xc9c34a4c8387fe 0x19ec0db4c858662 0x32260d882be990f 0x1232594c2871651)) (q (w 0x1a52645c68d0e22 0x1540714c8d831e 0xe401d81d6991f 0x1a3c368846f0762) (w 0x107420b859c9923 0x32565928c911927 0x1d463a882f91909 0x165c1fe85511711))) (q (q (w 0xc9c198860d0b3a 0x32542364327952e 0x118c23284030706 0x5245f84551952e) (w 0x325e1f4848c992b 0x307220ac6d70829 0x136415a46d7990a 0x233a26cc31b0bfe)) (q (w 0x30763ea88cd16be 0x2ad61cd8ab508bd 0x1f644dc8b5f14e5 0x32660a9806c96bf) (w 0x1dda64dc45107b9 0x326a64ec5750b9e 0xe443ab88f318a6 0x17643ac893908ca))))))))) (q (q (q (q (q (q (q (q (w 0x13c0714c9f8a36 0x1d8c3308c9f1943 0x18ac5af4c9f8bb2 0x2c9420c8c9096bf) (w 0x2d7c2a888d108da 0x23cc3b1868b167e 0xe0c3af83170eae 0x24e423184650806)) (q (w 0x21ba648c5d90eb2 0x53c5f84ca38c56 0x11941ca8c9f1922 0x32462ec87591272) (w 0x32861d58ca11935 0x21ba652cc490ec5 0x21ac6488261193e 0x115c0b284b89923))) (q (q (w 0x174423c8ca51446 0xe5464a87ed01ba 0x17643ac893908ca 0x22c413085509447) (w 0x1a2c6488a231946 0xc5c3ab88f30ec6 0x24e423283950ebe 0x1b22a8c5d90eb2)) (q (w 0x20ca511c3ef0c9a 0x8bc56145518aa2 0x8be3138c85092a 0x1b440e58aa30d1d) (w 0x31ec4a883b102ae 0x2c942018395073e 0x1abc231846501c6 0x1cbc49c87630cc2)))) (q (q (q (w 0x11bc20c8b310eb2 0x17643ab88f308da 0x54c63d8a229547 0x2c942018395073e) (w 0x118c23280e101c6 0x11b423784191662 0x24e43ab88f31082 0x17643b186610eb2)) (q (w 0x21d22a8c5511546 0x2b0e1878a23923a 0x8ac0dc4c9190c6 0x1f3264fc1d503b2) (w 0x114c25a4ca392d6 0x1c4420c868c994b 0x100c592848d167e 0x1d6449c846308ca))) (q (q (w 0x32a6647863c994f 0x32ae23780030761 0xfbc3478ca90da2 0x32b624a8c909953) (w 0x1d8c330886d1952 0x100c592875711e6 0x11941cf839508c6 0x21cc2ec87591272)) (q (w 0x32be01d81d49953 0x2a8c2a88ca91685 0xc3c0d745519662 0x32a62a88832835f) (w 0x51c171c2e30c71 0x1b439c828f029a 0xfbc332864d0c7a 0x100c1ca839f18f6))))) (q (q (q (q (w 0x119407080e3164a 0x11b4237841908c6 0x5bc5ea8be49963 0xd2e1a58bf69967) (w 0x24e44798cb11951 0x1d5c3b086af0cc2 0x21042ec87630eb2 0xa422a8c551106e)) (q (w 0x8320fbc19d03ee 0x149c61342918c4a 0x23145d788e497ef 0x75c0fa81b8975f) (w 0x67664f820b033a 0x1e620fac681193d 0x50436388af194a 0x1064034805d00c6))) (q (q (w 0x100c23780e317e2 0x118c2328b250706 0x24e43b186610aa2 0x17643ab88f30eb2) (w 0x2542105cb43091e 0xcb430847998832 0x17ae2f5874c984f 0x6d41f7839312a1)) (q (w 0xcb411182bf0a82 0x1d8c35784910c4e 0x11bc20c8b911212 0x2e462ec875711e6) (w 0x2c32561cac310e5 0x1b1a652c01d0786 0x38c20c801d0786 0x32d65928ca988de)))) (q (q (q (w 0x210441b85511686 0x1d5c47987630cc2 0x24e423184650806 0x82e10585d90eb2) (w 0x11942018cb508d9 0x2e8422c455188c6 0x32d61c289509743 0x1ac23a8c75114d9)) (q (w 0x21ca17ec2fd03f2 0xa9c2a682ed0c02 0x32a2358cc130326 0x304e1c188f310b2) (w 0x15142a1828b0e99 0x11bc0718551194a 0x2c9464788f31826 0x118c23284030706))) (q (q (w 0x304c551884a9827 0x1d8c33087591272 0x191c35885d90eae 0x1d6449c8c131546) (w 0x17643ab87630cc2 0x32ca105cb430416 0x3404a46b1862a 0x17bc23c844108a6)) (q (w 0x49c25982270ac6 0x2d4418a85fd096a 0xfba113c54702de 0x2a8e1c281f583ea) (w 0x304e17a8197054d 0x3262647c51b1935 0x38c5f88c998072 0x20ca652c64d08de)))))) (q (q (q (q (q (w 0x198435787611962 0x20dc3ab88f30ec6 0x17643ac89391082 0x1d8c33085510416) (w 0x210441b875711e6 0x17643ac89390416 0x1b40a68ca69953 0x11bc0718bf10072)) (q (w 0x198424a83ef0c9a 0x100c3ab88f30ec6 0xe541cf8b2508c6 0x17643ac893908ca) (w 0x329e5988c4280db 0x17b46514cb38806 0x26e45d588e49947 0x223c3fd8161100a))) (q (q (w 0x15d42528776996f 0x18ac5d54cb98b9e 0x1c8a65ec85b1977 0x3dc07d80c500e6) (w 0x6bc31084731862 0x1d22039c2c502e6 0x2e5442d4cbf893a 0x330642f886110aa)) (q (w 0x330e1cb83ad1845 0x32464398c911095 0x2a5a662c30f0701 0x1632663c62b04c2) (w 0x1636157837b0be2 0x1f4a170c2e10e99 0x33262f68b9512d6 0x1eb43e189270f89)))) (q (q (q (w 0x2ab42a68abe9997 0xf443334aad8c02 0xf4625a84b3086a 0x1f7c5d7831b1559) (w 0x15142a1874c955b 0x5840b88782957f 0x94e1298690975f 0x333616281731989)) (q (w 0x333e0c682f5054d 0xfba19cc5e90671 0x84c2a94cd18bce 0x84e0c98705054e) (w 0x64c143818d11f5 0x23ee31388888aa7 0x2764669cb9510dd 0x12fc5e64cd590ea))) (q (q (w 0x21ca66bc5110aea 0x234266cc2ed1446 0xeb41d04cdb972a 0x1c4438a868d0d92) (w 0x1a42364c403091a 0xeb460047118302 0x300434c85ea9803 0x12f43a645eb875a)) (q (w 0x337e0b5880499bb 0x33863e6831510c5 0x752129c25b04a5 0x1a44129822b00d6) (w 0x325a035cb310c6a 0x100c58641d587ca 0x1f0a115c46308ca 0x94e2a387a916aa))))) (q (q (q (q (w 0x188a12dc19112ad 0x22fc45c87ef094a 0x188e2a388c5102e 0x215c2f685cf1821) (w 0x2ac65588858961b 0xa2c2f582e10541 0x9422f5cc011986 0xebc2f54b558512)) (q (w 0xbb46318a768bd7 0x330a64bc55712b2 0x11bc671c393075e 0x339e2398b2299cb) (w 0x32be2378039195d 0xbdc61d8b5506d1 0x1a4c6428715091a 0x56c5ea47158d32))) (q (q (w 0x21bc64b886896ab 0x33a6232839110e6 0xa2c10986350e6d 0x11941518aa9073e) (w 0x64c657819308c6 0x1d5c3458ce911e6 0x191c3ac89390e5e 0x84e59885d90ec6)) (q (w 0x20e424d812b06d1 0x1c74645871505ee 0x2c9466784030d1e 0x324c663846308ca) (w 0x320a38ac62b04c2 0x87a39bcc8b080a 0x11f439b40298052 0x2cc438a421f9926)))) (q (q (q (w 0x1d8c32386c11686 0x1d7c18b87591272 0x11ba38ac2130bb2 0xa9c0c886c70bd6) (w 0x2cc424b8cd911e6 0x173c43545eb8806 0x2a6443a8a930e6f 0x17ac439848f10c6)) (q (w 0xa7614e874c8bd7 0x118c2328b250bd5 0x191c3ab8b4310da 0x17643ac89390ec6) (w 0x1641e745eb8e2a 0xa2c31e8ce300b3 0x83430481810e9a 0x199c21a83cf872e))) (q (q (w 0x1ba40b084b3096a 0x1ec444087e907de 0x124424c848f1662 0x5cc5974a99892a) (w 0x14fc2a087bb0b2a 0x10d41e78866965f 0x5cc59684b508e6 0x2cbc1f786e90f5e)) (q (w 0x12442478b311532 0xbec15343cf892a 0x100c1e74a99831a 0x1d5c654846308ca) (w 0x1d8437087591272 0x1c542ec875f062e 0x84c2f586251686 0xf3e2398b2c8427))))))) (q (q (q (q (q (q (w 0x2cac2f5c28b0c79 0x119438282a3073e 0x11ba38ac19308c6 0x2cc438a8b2b8832) (w 0x2cbe23e848c8e2b 0x84c0c98caf0e29 0x1d8c323868b1686 0x23cc3ac872f1272)) (q (w 0x11ba109c5d90eae 0x1bc466e47158d92 0x18e4002863b0aa6 0x1abc3b082f3022e) (w 0x2f8c3ab8abf04b6 0x118c14382a1164a 0x191c4ab87591272 0x2c9438a85d90ec6))) (q (q (w 0x1d6449c846308ca 0x1d8c323825b11e6 0x17641438757157e 0xaec3058be6800b) (w 0x84c0028b4284b7 0x64c4ab40059662 0x191c10980050de3 0x3102002c5d90ec6)) (q (w 0x84e2e784bf0aea 0xe8423783c30339 0x7459881f48787 0x19fc36283c30042) (w 0x2cc434c868d0cea 0x2c943b1868b11e6 0x24e423184650806 0x23cc59585d90eb2)))) (q (q (q (w 0x7de33a81f683eb 0xe8420c841700b1 0x32bc0fb86cb0d32 0x100c0fa80030002) (w 0x1b842318465164a 0x1d643b0868b1272 0x23cc59885d90ec6 0x21b45a080051686)) (q (w 0x7d607f863880b3 0x7de010801d193d 0x1c7424d81f50c7a 0x1a3c1f78c8b0cfe) (w 0x21d21e1c4030d32 0x1b16315868d99a6 0x21a43628bab0d19 0xf0c20b841d10e6))) (q (q (w 0x60c32043c39662 0x17e453b8c390be2 0x151c42a890f0c02 0x11342228ad88c83) (w 0x29dc2f784b50356 0x1f9c2ab8af702c2 0x151c1c887af10de 0xd6c1c8864110d2)) (q (w 0x5443a84641822a 0x1902346c62704be 0x322c1f7863d0172 0x7da05ccb310806) (w 0x123c05c41f78cfe 0x126434c81f7000a 0x12542ec87630d16 0x100c6548b311686))))) (q (q (q (q (w 0x18263048cdc8173 0xf1c2aa821103b1 0x9843048bab0b2e 0x21ca108cabf0d32) (w 0x7dc36382110172 0xf0c24a86270d32 0x1d8c34587611662 0xc5c02c8757157e)) (q (w 0x100c5a18b250ebe 0x1d6449c846308ca 0xebc23740b98bb2 0x459586c703ef) (w 0x218c18789588423 0xf0e425886910de 0x182414883c70339 0x1d7c18b86c70786))) (q (q (w 0x324434c867f0cea 0x23cc55f84030422 0x2c942318b310eae 0x1a2c3ac893908ca) (w 0x11ba0cec5d90ec6 0x674010801d1546 0x23cc55f84030422 0x2c942318b310eae)) (q (w 0x1a2c3ac893908ca 0x2e443985d90ec6 0x2c9423184030422 0x2afc3ac893908ca) (w 0x17643ab88f300b2 0x6765988b43000a 0x6744258cad10e5 0x2c9420182110172)))) (q (q (q (w 0x23cc55f846308ca 0x17643ac87571272 0x1640028b431662 0x125c1088c2280b3) (w 0x58467340b98926 0xf0e2df84da833b 0x310a320c3b108dd 0x11bc14786759986)) (q (w 0x2ee2362c4970eda 0x18ac25a85f9086a 0x218466085ed04c2 0x1d4608c8a6c8e3b) (w 0x2d1442d8261173a 0x322c34c868d0f16 0x1c7424a832d0c4e 0x123c36287e502c2))) (q (q (w 0x1d7c18b86af0d82 0x100c59288590422 0x1d6449c846308ca 0x17643b1875711e6) (w 0x2e414781f48e3b 0x29de305874c8173 0xa3c23782bb1802 0x218424a83ef0c7a)) (q (w 0x1c5405c87e5161a 0x2cb42398853072e 0x2164108871d109a 0x1abc2478b310f5a) (w 0x1d843ab88f30ec6 0x118c2328403164a 0x1c562ec87591272 0x2374663821311a1)))))) (q (q (q (q (q (w 0x6d436288c71176 0x1d8c35789ff0362 0x1d7c18b875711e6 0x118c2328403164a) (w 0x12642ec87591272 0x1b441cb83b08e3b 0x844645868f0172 0x125c237871d1562)) (q (w 0x1d843ab88f30932 0x118c2328403164a 0x2e62ec87591272 0x1c762e785830eed) (w 0x208c4648aa3936e 0x17e4112862315ee 0x188e2a385ed0bfa 0x155c56cc51109b5))) (q (q (w 0x231446788e5097e 0x18ac64946238c46 0x2c36247862304c2 0x302445d8cc719b5) (w 0x942586cb0d1816 0x76412c8261045e 0x1cf431e8021003a 0x1254108869907de)) (q (w 0xcb43138739045a 0x1d8c34586af161a 0xc5c3ab890911e6 0x21fa116c3910ebe) (w 0x249c48e880b1546 0x158c22c422f8a8e 0x12d4300874508e6 0x5841878b2d058a)))) (q (q (q (w 0x20bc46287fb1116 0x16442a3822f0f8a 0x2ac460484130c46 0x1ce2128c48f1662) (w 0x1902311c28f14ee 0x12f4311863d072e 0xfbc368849511e6 0x84425ec6990d1e)) (q (w 0x190624a88f31662 0x259466682c50b19 0x22041428161061e 0x19043dd8abf0fe6) (w 0x1abc38a822d04a2 0xe4459287570ec6 0x24e423184650806 0x2cc405c85d90eb2))) (q (q (w 0x2cac604422d8a8e 0x94646c875711e6 0x84412884950979 0x100c05c822d11b2) (w 0x2cc42318465164a 0x1d6449c87630d5e 0x1642ec875711e6 0x1666548b43000a)) (q (w 0x2e4415f81b50c79 0x1d8c357832d0e72 0x12fc56c40b98bb2 0x215c487885b0423) (w 0x151c1a2422d90aa 0x8262a38208868b 0x27521a1c5470685 0x151c4e044bd8a8e))))) (q (q (q (q (w 0xc162a383048b1b 0x2892320c5471369 0x151c21646d18a8e 0x1c562a389cc885b) (w 0x1d1239ec547127d 0x151c53347458a8e 0x26d62a38a6a927f 0x29e24dbc547136d)) (q (w 0x151c00649c18a8e 0x27362a38a40801b 0x424b6c54712d9 0x151c00a40118a8e) (w 0x1e462a38790802b 0x2aaa0b1c54702c5 0x151c56a49d58a8e 0x29062a38ada944b))) (q (q (w 0x2982533c547158d 0x151c5f04a618a8e 0x252e2a3894a94d7 0x1ef253bc5471791) (w 0x151c4fe47bd8a8e 0x4e62a3813893fb 0x30ba53cc54715ad 0x151c4ed4aa38a8e)) (q (w 0x21841a588568a8f 0x23421a5c7e5109a 0x237466388c7193a 0xb8614682e093b7) (w 0x20bc41182131035 0x1eba555c185102e 0x59c3d24ac7858a 0x343a74ad582e6)))) (q (q (q (w 0x1660e3805895af 0x1a5256cc2610b3d 0x339c4374adb8652 0x3022586c7af10ce) (w 0x2d065e9895d066a 0x217a5c8c93908c5 0x2b744e6434b8696 0x1c8c2398c309773)) (q (w 0x2b1c0d788729793 0x1410588631096 0x2b1e02c84c1038e 0x12cc239862108c9) (w 0x130424782c5035e 0x2e5c3ac89391686 0x82c665817300b2 0x28ba5f0c1c7000a))) (q (q (w 0x2f84517cb2d08e6 0x2d0c247820b1996 0x2e5c3ac89390982 0x2f860e3800500b2) (w 0x2134444822f1115 0x2d0c247800517c2 0x3645e44be1838e 0x1194039862101ae)) (q (w 0x24e426087c3146a 0x180c02c8b970eb2 0x2d0c5f0849915aa 0x1d22039c1c70416) (w 0x17bc20484790882 0xb1425a84b30c02 0x1cc18781af12ca 0x164260848f0ba2)))))))) (q (q (q (q (q (q (q (w 0x2d0c5f0849915aa 0x1eb2039c1c70416 0x82c0028073145e 0x1d6449c84c1091e) (w 0x71c5a18059172e 0x14c0da81d680e7 0x32ac3c7863d04c6 0x12dc369888508a6)) (q (w 0x199c37483ef100a 0xe7c1ca839b138a 0x11f4260848f1662 0x23cc3b1868b16b6) (w 0x1645638b970eae 0x12643f48161092a 0x82c3d88b4317c2 0x24e42328073038e))) (q (q (w 0x14e02c8b970eb2 0x17e422884490acd 0x1ce2f6892f095e 0x98e00680150e55) (w 0x32ec58683950795 0x106420b841d02c2 0x123c5988c090fce 0x1cde39b83508da7)) (q (w 0x122c18386d30252 0x123c43a8ca3123a 0x3022369c47d06b6 0x1b4c4394a2f8916) (w 0xc5c3b086e100b2 0x1ebc02985d90ebe 0x71c1058b4316b6 0x1b4e0e380051096)))) (q (q (q (w 0x322c563c39b08c9 0xda25cbcb31161b 0xc9e13083270ea2 0x1dfc0b28b450f7e) (w 0x2e5c24586990d1a 0x123c1058b310f4a 0x24e43b186c100b2 0x17643af83170eb2)) (q (w 0x125424c8b5b08fa 0x1b4c31381c71686 0x24e4586475180a6 0x2cc41938b42961b) (w 0x1d8c360875900b2 0x189c2ec875f062e 0x1e345a2886e864f 0x1a345d78327172f))) (q (q (w 0x1d44586848b0d32 0x1d6402c848f1662 0x12645ad847d0bb2 0x14c3698b43092a) (w 0x310c0da89fe864f 0x1d8c3578b311812 0x117c1cd89d3064e 0x14c2ec87591272)) (q (w 0x1a365a1841900b2 0x34369c0150e45 0x1d4622484410f7a 0x11ec24987f9133e) (w 0x11cc4758b430d1a 0x1d6449c89d3116a 0x82c3e180590bb2 0x1d5c479846f038e))))) (q (q (q (q (w 0x7e438f468d8bb2 0xaec24d8329064a 0x2ad40c785b30eda 0x1645988c8b1552) (w 0x1cbc49c87630d5e 0xc9c02985d90eb2 0x9420c7cb4308fa 0x18d20fcc3e5092e)) (q (w 0x1ce40da85b318de 0x1ba419589ff0eda 0x7e40c7848b04a2 0x2cc45a1868d08fa) (w 0x1cbc3b186af00b2 0xc9c02985d90eb2 0x2a4c2e787b883f3 0xf9631d8c8c84a3))) (q (q (w 0x3400a80110e75 0x22dc0ce88e48d1b 0x1b14232419d8ff6 0x27fc0c781b50916) (w 0x1d8c3578b31092e 0x1d5c47987591272 0x11f419380530bb2 0x2702362cb4316b6)) (q (w 0x24bc2e78251069e 0x1eb43e287b90f4a 0x206c4db42518f52 0x1ddc30f85cf069e) (w 0x12d420487b30b42 0x17b42fc891d02c2 0x1fc42e783508e77 0x1cee48e83070e76)))) (q (q (q (w 0x32c65d8cb71559 0x63c3ef8417083a 0x94439d87590e5e 0x142ec875f062e) (w 0x7e45ad86c50416 0x164260805306b6 0x63e0e38b43091e 0x32ec65b83cb0339)) (q (w 0x302420c8417083a 0x2cc439d818f0916 0x9443b086e106b6 0x1b14260875f062e) (w 0x17640fc8b5b08fa 0x2d0c247805900a6 0x63e0e3820b000a 0x10d42b685751979))) (q (q (w 0x5842e784b50eee 0x63c43087e510ae 0x82c0fc86c504a2 0xc5c5a1848f000a) (w 0x71c02985d90ebe 0x2cc41cf80b8831f 0x14c0c78b4300b2 0x1d6449c8465064e)) (q (w 0x5cc4e640538bb2 0x276a05cc81f058a 0x22042ec875f062e 0x13045a1848f0172) (w 0x216410587bb00b2 0x14c46c81c7000a 0x23446638880800b 0x22bc2398805165a)))))) (q (q (q (q (q (w 0x1cbc18b8ac1072a 0x5842ec87590ebe 0x1eec00284990fe6 0x2d0c247805900a6) (w 0x1eaa002c1c70416 0x253a029c0051952 0x2f8a02cc30d02de 0x105c1e540b9850e)) (q (w 0x24c449f418f8832 0xc2c1a241f984fa 0xdea105c37f0702 0x99c13989df068a) (w 0x14d45db420b8416 0x4456b4251810a 0x9cc1a24327802a 0xaca362c37b0702))) (q (q (w 0x138a370c1870306 0x1cee29481a10ab6 0x1862498c6af1209 0xc142de85c30afa) (w 0x6945a583210566 0xe9c03c81f293b7 0x258653389609553 0x299e00680150dc9)) (q (w 0x2ab61a2894b06fd 0x2b5e36283130606 0x25861878add12c1 0xc3c56e81730d89) (w 0x262c56b4b0d859e 0x2b5a5d7c2cf1006 0x99c4b64bb782e6 0x2f861878cc51793)))) (q (q (q (w 0x2cee4db834f1675 0xd425f1c34f0411 0x11ba5f3c5bd0526 0xcac4ff873918fe) (w 0x2332605cc0907de 0x6942e384df0a2e 0x145c3b54c2f8c42 0x3400886d29883)) (q (w 0x3d623980f48da7 0x31fe17782f50d29 0x2032641c16b1051 0x3236239880d810a) (w 0x1ddc549858314d5 0x17b43d485cf1923 0x32760ad84b49927 0x327e294855709c5))) (q (q (w 0x328e24b84931815 0x17643ab88f31655 0x94623982509953 0x2a4a39bc3070e6d) (w 0x16f45f38cab869e 0x1b845a582b3136e 0x6ec0f74be7834a 0x187c51b813c995b)) (q (w 0x270410485cf069a 0x2cf61a78b3c946f 0x26dc51b85650bf5 0x28de2f68161167a) (w 0x23c048c0910acd 0x11ba047c1270bfe 0x256e076856792b6 0x29ac2ca856d0c3d))))) (q (q (q (q (w 0x17e461c84350a9a 0x32de2f6891d096a 0x247265dc58d1239 0x32c42a84b3b9676) (w 0x198449c88f31963 0x1d643ab87610d5e 0x33062ec8cbd8ec6 0x100c5484cc7800a)) (q (w 0x334e2ec8c8b0eb2 0x2d6c23e8b590832 0x302266dcb3119b3 0x2d645f884190286) (w 0x11f466d848b0f86 0x302266ecb3116b6 0x11f466c848b1952 0x218a654cb3116b6))) (q (q (w 0x337449387af192a 0x2d6c23e8cd299b3 0xe7c2324ce7892e 0x1efc6518b950f6e) (w 0x18ac357893911e6 0x17543b187590eae 0xcac0a282ed0bb2 0x122c66387b1123a)) (q (w 0x249c6548cd919ce 0x17565988b5b19ba 0x310258bcb171069 0xe444e28cd9834a) (w 0x4a439b891c99bb 0x32a44398ac3091e 0x2e541cf883c8e6f 0x18ac651884308ca)))) (q (q (q (w 0xbb43e488a90916 0x25ac357893911e6 0x1d8c3ac8757123a 0x211c58b85d90bda) (w 0x1db2454cb5b000a 0x24e43978ab50b66 0x1d8c3ac8cc90d5e 0xcac45285d90fb2)) (q (w 0x322c3e787dd0f02 0x8be11788888f03 0x19d423247cf82e6 0x27fc39c846f0076) (w 0x1d5c357893911e6 0xcac2ec87630eb2 0x1e0424587cf0ceb 0x5040b9816b02e2))) (q (q (w 0x125c5ad847d091e 0x2cc466947819662 0x249c415820a8f9f 0x122c33a82c9045e) (w 0x1cdc45487810f9e 0x2cc42ea8ca9092e 0x8be5ad847d091e 0x3e6042847301f1)) (q (w 0x1eb22eac14101c1 0x213c33ac0051982 0xc445564737845e 0x2ba180c6c50602) (w 0x49c098858d04d2 0x215a046c08d023e 0xcac452885b169a 0x5c44c587e50f16))))))) (q (q (q (q (q (q (w 0x213208fc14102c2 0x1c7442b4131975e 0x302c1cb84648d8b 0x2cac3c0c48b08fa) (w 0x1d8c357884f0f96 0x1d5c47987591272 0x1441881310bb2 0x47c259847310a6)) (q (w 0x2d6c247885f0bda 0x1b1465d822f0e6e 0x8bc401848f10be 0x82208fc22f1096) (w 0x1ce2098c26b04ee 0x1194010863505c6 0x1d8405c82870546 0x24e43b186470d5e))) (q (q (w 0x1192117c6650eb2 0x11f460482e38806 0x1c6411787128ccb 0x24e423e866503aa) (w 0x59c3f341d58eb2 0x1ebc0a18bf0845f 0x21ea362ccdb1952 0x21aa389c6671786)) (q (w 0x201c4398cbb0e3a 0x11cc63b4737891e 0xa841cb85ea8f9f 0x125c1f781f708ca) (w 0x1cdc3e645eb9662 0x1b140b988628e6f 0x2ab60b087e69153 0xcbc1b382550f19)))) (q (q (q (w 0x17ac3638c1312ba 0xa240108aad092e 0x24e44798c3b054e 0x1d643ab86c10c8e) (w 0xbdc42885d90ec6 0x11f40a081711152 0x122c08f86c51662 0x21ca144cb5b0e6e)) (q (w 0x20cc403886315ae 0xa2436280051276 0x33543158cb6865f 0x201c43984b308e6) (w 0x17643af831706b6 0x454144832f10a2 0xa6c24786c50e6e 0xb8c6454289823e))) (q (q (w 0x2d6c23e81d5092e 0x17643ac89391662 0x66a171c11f0512 0x1c94337874d098e) (w 0xbec31c863d0c5e 0x119401082f3022e 0x24e417189570542 0x1d643ab87610c8e)) (q (w 0x2e41438b310ec6 0x1408f82890bb2 0x12ca08fcb5b08fa 0x47c43a42898dfa) (w 0x170c0d2808e85c7 0x23e18d82b1056e 0x229c0028cc10f89 0x2032179c2e3023e))))) (q (q (q (q (w 0x11bc37e88b70756 0x1abc49c88f30f02 0x1d8c3ac875711ca 0x125c44985d9114a) (w 0x222c3fd87df0f42 0x5cc0b0816b02e2 0x144248b5b0282 0x47c17982e3114e)) (q (w 0xc6c5b48af0865f 0x20bc5f0888a8bd7 0x123c3c082888c73 0x2d6c2f587df114e) (w 0x1d6449c87630d5e 0x18e42ec875711e6 0x23ac19782f30592 0xb8c08f80051092))) (q (q (w 0x17643ab88f31656 0xb3c635837a8513 0x24143b683231116 0x102422c4639850e) (w 0x1d14300873d08e6 0xbb41678b2d096a 0x30ec20982a11116 0x18e43fd81d50cca)) (q (w 0x1d6435786471272 0x21842ec82870ec6 0xb8c179832f0512 0x2124453882f11d6) (w 0x142478b5b023e 0x75666587b0823f 0xa2642582c310c5 0x17ec2d6823f136d)))) (q (q (q (w 0xb8e2ae844b1842 0xbce2f6855d0bf1 0x21fa08fc11f1685 0x41c09c432f99ba) (w 0x104e4db85fc8273 0x13cc00b44598bda 0x1c403f80790f2a 0x18e62398914802f)) (q (w 0x21ac2e3851709bd 0x30ba332c9d9034a 0x14d42d546c58722 0x12943f3472588a2) (w 0x122466184648e6f 0x14bc601473d8916 0x21423983df07b6 0x1d16010822a87b7))) (q (q (w 0x32ea3a6c43b1641 0x159404b4781967a 0x552019c0330ac6 0x4453340978e9a) (w 0x1fe2406c8f50f2b 0x441314893894a 0x20e6132883884c7 0xf3e62883cf00a5)) (q (w 0x1ce4452c231036d 0x7dc31e88a982ae 0x1a641f7867f1066 0xe5c5a188370922) (w 0x30d423284630806 0x24e447983cf1076 0x1d8c3ac87570d5e 0x47c00288350bb2)))))) (q (q (q (q (q (w 0x2542e18952879f 0x49c158808f033e 0x2b52047c8ef056e 0x1f0a4a9c14117e2) (w 0x3302533c7a917c2 0x2f844394aad9662 0x12644a98ac3900e 0x299c55683cf023e)) (q (w 0xf3c24c800512a6 0x331c4314953823e 0x254e4a988770f62 0x213c3d68cc71095) (w 0xcf40db495392a6 0x4f2533c2bb057a 0x331c2334aad8646 0x2cc433a8b31000a))) (q (q (w 0x2d0c1e789530512 0x7e453d89968513 0x20a45f08a350c42 0x180c15b8b570306) (w 0x119233ac11f02e6 0x174c3ac89390d8a 0x28d441481f914f6 0x180c33a830f1056)) (q (w 0x7ca33ac11f02e6 0x69440a852f1296 0x18241df82908d8b 0xe5431e828f08de) (w 0x1a641f78465072e 0x22d449c88f3062e 0x1d643ab875f0916 0x24cc2e9899508e6)))) (q (q (q (w 0x1c406c88e314f6 0x1f7439181f9006a 0x2cc43018be1146a 0x12640b984950922) (w 0x33406280cb023e 0x2af456e42918cea 0x5cc56182910406 0x141448917079e)) (q (w 0x1c406c80f28407 0x4e606b81388523 0xac40d182950e41 0xcbc2324609856e) (w 0x20a4197c7591272 0x1e4569887e8ceb 0x1bfc4f283d092a7 0x3cc4e28a29009e))) (q (q (w 0x254c39080d709e6 0x19d42e98625110a 0x20a41488609136e 0x1fa40b0880b091e) (w 0xf46444811f0932 0xcbe1de832f0ba5 0xe444e281a5193d 0x17ec2f882088c13)) (q (w 0x135443f854d15a6 0x62c0cf81a510fa 0x4c460746759016 0xabc2e18293144a) (w 0x7a233ac80b0cea 0x26dc15681bb04d6 0x119437f87310cea 0xcbc31288850c12))))) (q (q (q (q (w 0x1c406c8713077a 0xf4406280cd0e42 0x202c3f481611112 0x1448b83cf0406) (w 0x6ee08f84990512 0xe04101c2730685 0x252c49f417b82f6 0x5ec139c3130606)) (q (w 0x21343f2885f065f 0x12640dd88031316 0x1448b83cf023e 0x2b745f041bb8512) (w 0xf3e32486f88513 0x2c2a0ddc1bb1685 0x58423980f7007a 0xf4611981b6807b))) (q (q (w 0xebc0db87eb1065 0x1826114868108de 0x19d61428ba51065 0x1f241f7848b1329) (w 0xac44db831b0c12 0x23cc3b186af0cea 0x20dc31385d30eae 0x20ec24a84910ffe)) (q (w 0x47c24c87e3007a 0xf6002884700a6 0xcb411183d1057d 0x19fc01a88330c4e) (w 0x1f24372848b0d32 0x32c06280cd132a 0x24243b186af007a 0x20dc31385d30eae)))) (q (q (q (w 0x47c02984950922 0x97410f403d800a 0xec42b9845f0e7a 0x195436a873f073a) (w 0x19fc340868f0c66 0xa3401d81b70cf6 0x88c15d82bf0466 0x1d6449c823388de)) (q (w 0xc5c3ab890911e6 0x125424888370ebe 0x1d8c357832d0e72 0x1408f86270ba6) (w 0x18262398bb087a3 0x30fa09cc1610271 0xf444b74633872e 0x14c00281bb007a))) (q (q (w 0x47c3138a38807b 0xf60dd803d00a7 0xf46002839f1949 0x19d623283950aa1) (w 0x154420183d107dd 0x1d8c330899508ca 0x125424887591272 0x1d5c479846f070a)) (q (w 0x1ebc08f86270ba6 0x1d8c33087af0cea 0x11bc1c287591272 0x189c2e9875711e6) (w 0x8ca1e8c1bb023e 0x23cc3ac8939000a 0x1d7c18b87571212 0x1ce459884950922)))))))))) (w 0x174c3b186af065a 0xf44119c11f0c4e 0x20a443343d18376 0x1b963f381610cf7))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8121024553),(4,10604437637),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,6678482547141717557264),(17,6789194545579405975685),(18,6789194545579406041221),(20,98967322140813),(22,6247244621162532862840330510188548),(25,42041642864809811335573355605408153733),(30,6678478025947823800372),(32,113263121064073),(35,628940642682630719701058314375),(41,544993836008194113),(44,1085473625216458909),(53,27038962371686654977368224277283319955580394717188),(54,2576165633193640803338624814088217),(55,5030552625516973389041000359534712),(57,77078356079876682248954037),(59,14093889002893576904751),(61,1085493417767805061),(70,344393838551547226037486413458092099436677),(71,5132043897769032338741754506485908),(72,72544293960483972387577997),(75,4103729143086267696374591982544906635639488536),(89,515044718053547161499015979150),(92,207261633257479),(93,238047623069715),(109,815249949449183366),(122,7416352313939464470676),(124,7416419872881677353108),(128,2150128559605231334346751075393563),(129,136905372786872),(133,1126021967331434643),(137,4503234731298638596562915014361230),(142,3394507187324715245580),(143,69277353590888),(152,1085469776657326242),(154,4523447815050205235386655110742158),(155,66194592298161547586437254),(156,67101360449850463774474387),(171,170427993604115),(172,4722659250934311551001),(174,55616823417926319323906193),(177,5132046386947922168615372374401169),(180,9334921797191997825177),(188,1121523865061097526),(189,477901681466841690215594320025),(190,51680737902630),(191,140202229366943),(192,26643038307),(199,12101532538946816909380),(205,10773348923201055662084),(206,76774980589017699371778078),(212,9335097462319832539309),(214,887308094182588581),(215,9335079428127295185064),(219,1324083581899038726),(220,1324087980348203014),(221,544993836007948340),(225,95668787273862),(226,126455515504774),(233,136905707946137),(234,684616416888258584),(250,1932071730013249555),(251,22951829511),(252,596745436395566761936331997343),(256,72846562326915467196104877),(257,7121303497298836471967),(259,8412562077158187901096),(260,102266259734690),(261,77076142272406910355652768),(262,500916914047738640329096488782097111679042),(264,1085497268072390852),(265,1148550411634647206),(269,1067459227310989472),(271,61147084234341886817455780249299451932),(272,70126147096801536703266948),(273,115457138711703636341669943),(275,626472621728827217097448947860),(277,102762384340353680022749188),(278,882804490528129076),(279,106113677049886),(281,4464589504579193282615),(296,1085478024269602969),(297,1148524019529744408),(301,1022661794320878137077051875378),(305,119860593524790),(313,76471679385119243172593823),(316,9150454357554480742416),(324,76471679380615644350587040),(328,55616823422433217687486599),(332,75566940541927565508903058),(334,15237560097918792671269),(348,11437553318590417379366),(368,1860040526267899959),(369,626473226634503924777362038946),(377,140204713058509),(382,32038895677780574146494492),(384,77076142272400312816107677),(386,851279847053607069),(395,3481969),(400,5111763976437244051550882002862228),(403,981897982156111924),(407,626455997338361841489957609625),(412,14093889002891697938463),(416,311992928795602618697247981598),(417,869299742987010207),(418,1148524020670759074),(420,69823140833611887920095368),(421,8191165085933495549982),(424,77078356160941473930887326),(425,628940642424295230179183345806),(426,139650863194270),(427,65289410679069454651039877),(451,26374602851),(452,887298196832829572),(453,896305396087570564),(454,14631461010),(455,124804368744580),(464,11953940561512800755716),(467,112163609419908),(468,125358017388676),(472,1468216364308684806),(476,113263121064070),(477,126457260597382),(481,1130533264413204676),(486,12654934849062871531528),(487,2793566),(488,5608355192243711893556),(492,71637415128356456089854150),(493,594282855128277636851323707545),(496,140202229358745),(498,17614319630945720442027993338986151940),(503,15053020595190753755202),(507,986377388634980484),(508,62870599741582824055120008),(510,27985059917),(517,139101979844796),(521,1139548156826337442),(522,24483404498134713598263300),(525,1860056472676327497),(528,1139547611097505976),(530,14497210528),(534,7527167902863620022422),(556,1148557005348520098),(558,1144046262788145326),(563,833265441161150488),(565,423376851571220518),(577,120411020066971),(578,1139548704904274066),(606,76171219038349435975631020),(613,7464243680949863555151115881676837),(620,626473226339342495603443867796),(626,9408961004756541432034),(628,1121531562716209305),(631,1071984270166769830),(633,1031423831812808851),(634,945862058632498914051732004926),(675,1040433780048076967),(676,1139542110049312935),(677,136905708019865),(680,103375702624087093423915033),(681,3456788386828252150479121295447848218536230916),(682,32946918338680239438708780),(691,12618617900291629547656),(692,623994324093810174514053849224),(693,1135037413527748780),(697,1648379043718479918),(708,1144046262788341966),(709,1080995317645164718),(710,1139514621251829917),(711,1144045712428351662),(730,235303676428338),(736,140203706269907),(739,1022418282630906004),(746,18791800857),(752,19948973304261589440970756),(757,1139510222869733529),(772,7416311777694326096007),(783,140203706269886),(784,138553767559237),(785,124833028428547197332021267),(791,1751936540138848260),(792,1396185707164516383),(793,262470492037462823644113813510),(794,1787965337157812228),(795,869298093920936096),(796,7416419867384119214216),(797,1823994134176776196),(798,1842008532686258180),(799,9371815281487770419216),(800,76171182117838041390874820),(801,576530577600528439),(802,14093889002893577035807),(803,3547445),(804,3383390),(805,1319612968828518444),(806,3350793),(807,3481873),(808,3547409),(809,1751958533056086060),(810,1769972931565568044),(813,10367646665915360477216),(815,3514649),(816,3547417),(817,3318043),(818,495235259868530290365544570934),(819,977386682523910208),(820,3547423),(822,3318049),(824,3219749),(825,18777495598732707710884520403124232238),(826,103375702624087091611975705),(827,3350821),(828,3186983),(829,55616823422429918816436278),(830,3252519),(832,3350823),(835,3481897),(836,1148557009174192318),(837,3547433),(838,126458468614348),(839,14499618272979467206722),(840,1783483730447679532),(841,14794766178158820032578),(842,1819512527466643500),(843,1842030525603495980),(844,14942340130748496445506),(846,2531609),(847,19647332235247981995261984),(850,8590925918),(851,3383607),(855,3547447),(856,626472621691933728950029844628),(857,869298093987987519),(858,27381235811),(861,38688024583647283156033544),(864,3547457),(865,3187015),(866,567037293636411775320296013960),(867,2150183033198643116711202311913476),(868,2150183034105780180760295616249860),(869,3318085),(871,3187039),(872,869298643609600157),(873,138553096519884),(874,3318087),(875,8195039304755601077921806696325164),(876,15200626079025269907526),(877,267426484283635819374929559620),(878,38689795678257688443428881),(879,2695238),(880,101167217795220),(882,55616823390901967545352222),(883,1085494517279432839),(884,14610298737421724516418),(885,1026940575633997924),(886,229256362475570),(887,237502699683890),(888,1387164214258737193),(891,3318097),(893,3514711),(894,1144033612632408136),(896,3514709),(898,107605761626497342771732521),(900,3137630),(902,1148557009375518910),(904,3911160158018880258092),(906,76171219038349435975893196),(907,3318109),(909,900800198816596040),(910,1148557008704356527),(912,864771401797632064),(913,138548264091780),(914,1085498365570318505),(915,1144034165945630846),(916,1080983771162443888),(917,80273342496822),(919,3416421),(920,3481957),(923,140202698260510),(924,170428463505427),(925,1085493417432424617),(930,841829452516190883935603015686),(931,72845455238512379174199438),(932,981897982155882520),(934,911162558709727164256219570193),(935,810728206269186100),(936,138553096544457),(937,126034354072493372836585513),(938,9224493560170953719986),(941,4722911454162711871520),(942,124524082295756912652320816),(946,1134992872366907445),(947,1026930674324283433),(948,1117012568181407864),(949,1044962122512498852),(950,1396151622304153631),(951,238048428613682),(952,3137845),(953,626470506108579840553397854364),(955,1148557009711120606),(960,631425892784718605332130275478),(962,8560329680133324923046),(963,1085498367651127501),(968,140202699489415),(970,981897982156013608),(972,28714644866785915709734916),(979,1121531563320213673),(985,1139548160786202828),(990,119860794826887),(995,130305551278212),(999,999909628933513361),(1008,711649014467035166),(1022,54710129053215347442876561),(1024,1878070870179274802),(1026,132504641339545),(1028,1148555359436914878),(1030,65894427090289167980298280),(1032,9076883578782177681577),(1034,1031430430090764457),(1036,1148554810352263394),(1038,136904768422041),(1040,136904567234744),(1042,72544293960492768682025108),(1044,7416419872882147139732),(1046,1765453939715137542),(1052,2596448044912912495935494509797393),(1064,8121024580),(1074,9408924974860010840240),(1084,14942340133497141215263),(1089,9335174030108285902912),(1095,1144039663100477509),(1097,140204645802014),(1099,1396151622304178207),(1102,11438062288574054146079),(1104,1116972980930379896),(1106,1324092927747874822),(1108,11438305414229623201798),(1118,9408979023553701380196),(1129,153933708501017),(1131,1117018059497611305),(1133,71335183677961894102401192),(1135,1139543210634682525),(1142,8855464075059792781364),(1143,6936804533563372576901),(1144,169328817659957),(1145,3383639),(1146,118761014763680),(1147,2287643984012358393864),(1148,279253417023766553),(1149,1135012667871715449),(1150,1071984270166614182),(1151,4697882649),(1152,2302046),(1153,423378499294928913),(1154,170428463505461),(1155,129754452705332),(1156,3383679),(1157,576530575452987423),(1158,833231906056503320),(1159,1067452075250319412),(1160,1148557009912316094),(1161,138549270151198),(1162,7969822189595405762696),(1163,833250047998459944),(1164,119307280253000),(1165,119305065267224),(1166,17114833084),(1167,1121515067961442473),(1168,23019094084),(1169,1116981226327506974),(1170,11400664334043095466032),(1171,140204712665269),(1172,770116),(1173,6308806724),(1174,833265447134494760),(1175,140204712566957),(1176,238048428613685),(1177,65288783350142316036227102),(1178,1144046262788087982),(1179,292766964819337247),(1180,3416405),(1181,833250047998476328),(1182,833201119059836952),(1183,7121271971551890391199),(1184,977367990826237982),(1185,833250051756556328),(1186,140204713017532),(1187,115457138711704185023766583),(1188,136905372541112),(1189,869296994543542434),(1190,6826006960130593456158),(1191,8892199941622327484576),(1192,23576710133423741717233668),(1194,132505648308384),(1195,169328482099236),(1196,139104396026044),(1197,846821111985211681396432756872),(1198,262470492037476332793191841836),(1199,846777897163399315),(1200,77078356138407532338520233),(1201,9408924974860010389679),(1202,139104999710901),(1203,576527276448325668),(1204,9372026978707803414633),(1205,139104999612573),(1206,1139514071697440930),(1207,833250047327371304),(1208,70126110225834137407783044),(1209,8523301086745796616327),(1210,3416373),(1211,139104395829436),(1212,2793781),(1213,37386952523812),(1214,37387086766116),(1215,486445941139456068),(1216,468429893160960036),(1217,8855464059666629992472),(1218,316946805937996533502375698464),(1219,140204444549304),(1220,1121531562716209321),(1221,810736453880905780),(1222,1044936279962443912),(1223,16980082797),(1224,1080989263015518262),(1225,9371972920119112179817),(1226,70376865202268),(1228,8590925892),(1229,9150665995397530320961),(1230,140204444418232),(1231,1148536666195222681),(1232,1139511872942645421),(1233,8892402627796627202245),(1234,9335137996364538290345),(1235,169878707691573),(1236,34088551882788),(1237,65289410566464070132859025),(1238,1121498015665127448),(1239,11437553318590417354790),(1240,900803498021822473),(1241,1044961022798503973),(1242,1139516821281816738),(1243,1139514621721690274),(1244,1144046255405473857),(1245,3837337142482669436936),(1246,9335097462319832735940),(1247,9335097462319832735908),(1248,77078097798411661318832287),(1249,89464680070542517336350758),(1251,869299193499615293),(1252,8412616104406569263134),(1253,1085498367650955437),(1254,626466575771392427262316134560),(1255,101716705206406),(1256,1148555905367113890),(1257,186923755470921),(1258,626472017708684324441637224610),(1259,1026930678283411508),(1260,125357747904566),(1261,2843688057486149351040214736388636758731071636),(1262,1080989261941514281),(1263,869298644079460514),(1264,1148538315596882077),(1265,4685720721840870236185),(1266,3481929),(1267,1144046262788145329),(1268,9335097462319832473764),(1269,22884327432),(1270,4563664921),(1271,306261819037786120),(1272,31433842382078812738494472),(1273,38486598369318),(1274,34154847844943360432537625),(1275,6174277657),(1276,9224480046622621188243),(1277,89464679944432381115809817),(1278,9335115446478148223133),(1279,1396151622304055327),(1280,1148557009711120574),(1281,70377267453983),(1282,112163609419941),(1283,792320314938127972792055103505),(1284,626473226339342499452137414834),(1285,136905708339353),(1286,76473745600617077198487733),(1287,1080989268317249641),(1288,14899871777),(1289,136904768807128),(1290,136905708339401),(1291,89464679944441726964645896),(1292,1139543212446818480),(1293,1121523316177813670),(1294,22817841225),(1295,1144050652847792159),(1296,770140),(1297,139100838412342),(1298,76473782548131927001776290),(1299,1148555360443285663),(1300,1531349231054880832),(1301,1026930674324283446),(1302,468414498119122952),(1303,2555846082063858689647636998504477),(1304,1531349229711728692),(1305,14093884489946221756467),(1307,42374274409554355372751187503551291542),(1308,70376865202270),(1309,1035937876733272169),(1310,1139548160853319868),(1311,9076843046387410083975),(1312,1085473625552068770),(1313,1022420481855627428),(1314,77077581330140232613699719),(1315,99136086640974748669059080),(1316,1139529466739392672),(1317,1085498367650898096),(1318,1085498367449571504),(1319,9408911461862038323366),(1320,99135754491495030840434705),(1321,1080989263015518249),(1322,1148524020469465247),(1323,8449437547608159715461),(1324,6778765385),(1325,16980566204),(1326,1085489570483740817),(1327,576530579479601183),(1328,9408924972108614082722),(1329,1135039057156775977),(1330,1144052852475240513),(1331,93702598277636494857666566),(1332,14496825439),(1333,1139548157497426082),(1334,4722911454162846089248),(1335,77078097884006443725979810),(1336,11438129878859730870327),(1337,1135039056150732865),(1338,1080973869852729385),(1339,76473450484245340299215005),(1340,981897982156251301),(1341,1144052859924390009),(1342,68915708450501035595899028),(1343,1135039055613730917),(1344,1135039062794510441),(1345,1080990362527146085),(1346,140203907547343),(1347,900806791725064255),(1348,8412616116501197168692),(1349,1135032463845695593),(1350,71636529450430094686429320),(1351,50582098542617),(1352,3416132),(1353,1148557009710989502),(1354,111229994015636605253779504),(1355,13577380161132121882672),(1356,1387137825308483613),(1357,16980082875),(1358,981897982156210240),(1359,12101519019901194674201),(1360,1396146124410396679),(1361,71939646596761015184359593),(1362,3088665),(1363,9408924972660920287408),(1364,4706024168036775800163521241841817),(1365,89618654298212),(1366,8191075032088662097983),(1367,1139516820744863892),(1368,69276413722676),(1369,13134568226422339960883),(1370,13135613061535890161741),(1371,107603733124160381808033860),(1372,1139543210634780829),(1373,11437229051169969840137),(1375,27716837426),(1376,1603340298196131908),(1378,1148557009711145167),(1379,22817841229),(1380,9335183041156771053688),(1381,8892199942722308792465),(1382,14094388902450336088115),(1383,9150670547930928717944),(1384,76473708761173226027450488),(1385,8892371076208741654664),(1386,106113676853272),(1387,77078355922229801415622816),(1388,911162558709718157057434591273),(1389,122105418783589787358388268),(1390,103366442524835),(1391,38690311993429820636045360),(1392,846779546430898324),(1393,74357498236005667501834374),(1394,77078245493997728710770894),(1395,564565947583156974830799093892),(1396,140204444549336),(1397,1144046262788169902),(1398,574473697957081921931403395206),(1399,27918336121),(1401,999917878425231520),(1402,972891332455694495),(1403,139105000104165),(1404,9224480046622554079378),(1405,188030985175110),(1406,103670111907404559657271376),(1407,114912388505734),(1408,8892375604549595537584),(1409,140204444156057),(1410,1950149352387682354),(1411,8855464068462723014696),(1412,65288783381672462371586183),(1414,9408978994412616229017),(1415,8892375604550803300525),(1416,8855193826645483528232),(1417,136904768807096),(1418,1062977070912282788),(1420,1121526065091354820),(1421,136904701681848),(1422,1085497268139270320),(1423,708130115659372115452030607389),(1425,1085489570484134048),(1426,22817792091),(1427,8590925894),(1428,576527276918104117),(1430,122060287778969),(1431,1567304903368998940),(1432,67),(1433,14899937313),(1434,122060287500441),(1435,153935990202393),(1436,37387422310450),(1437,77078356138423475055640735),(1438,9408839372927153725590),(1439,3088454),(1440,17614197995915266153719024705901805612),(1441,8121024606),(1442,132506050625681),(1443,74357719601440902302261449),(1444,9408884439714182586569),(1445,8449455562006065258644),(1446,1148555360108077278),(1447,918830541721149572),(1448,139104060186781),(1449,139104999710877),(1450,9150670550126596169880),(1451,8449478083853298245780),(1452,8121024582),(1454,1148557008569901229),(1455,8855252377839759532060),(1456,188570405363762),(1457,292764215905869849),(1458,65288930955623952536486021),(1459,1148557009911931039),(1461,1148554810352140489),(1462,136904701575369),(1463,136904768495769),(1464,136905372786904),(1465,136904701681880),(1466,122059750908061),(1467,9335137996365948010660),(1468,70126147164359930502480004),(1469,76473118411324069437014148),(1470,122060287484057),(1471,16980590653),(1472,122060287500445),(1473,71335183677961894706487477),(1474,8892402627796626907281),(1475,70124818773587398310961287),(1476,314468810017930061361778638892),(1477,1878068121399910453),(1478,96718788228420168440864793),(1479,122059750629529),(1480,3416156),(1481,8892393620597372231855),(1482,140204713058533),(1483,999887085723107344),(1484,70124818809619494066225312),(1485,1139543212245352635),(1486,96718751587136349269319728),(1487,140202431103130),(1488,77077876378952476202090640),(1489,9371950412021949014169),(1491,1396185707835744309),(1492,169337474703413),(1493,911162558709727164256689332265),(1494,1121531562716307637),(1497,11437260579116140503049),(1498,70126220762165797121491079),(1499,77078355922229801415622809),(1500,626466575771410443310965522592),(1501,7969880750134456926341),(1502,9335174030110768922792),(1503,74357498236005667636035718),(1504,4722659250933036425233),(1506,7416419872882147139734),(1507,8449455565305607004329),(1508,9334921799391088287906),(1509,70126110225834137407889544),(1510,9408911461862038323398),(1511,1035953266741813289),(1512,9408924972660920205478),(1513,2576128490155799620174094440783916),(1514,1117025213638508696),(1515,584377824689863841435209760933),(1516,9150490359409638965264),(1517,74960817064825511073480744),(1518,1080990362527146057),(1519,169328817692725),(1520,76471679362599595768299680),(1521,9408699767386824523935),(1522,76473413554704755757129876),(1523,42374274382317557781497372677055389844),(1524,1387164214124494853),(1525,139102919237789),(1526,51681207705653),(1527,69827109068831),(1528,66527433064473),(1529,6308495385),(1530,136905775120448),(1531,9335137994715271078064),(1532,22952271903),(1533,8892123361184792559752),(1534,118760745992337),(1535,139104395632813),(1536,262473515126851676355277938754),(1538,9371702663459204046949),(1539,98966516703367),(1540,311992929939422357805041467422),(1541,3813849400021209625163525657633951564037545988),(1542,107598567378292548068548676),(1544,1148555360443310239),(1545,1387164214929825837),(1546,1261043631872221192),(1547,136904835407984),(1548,178283314408939000453610389508),(1549,1121523862913138742),(1550,126455984930844),(1551,16712130686),(1552,9335137999664684048585),(1553,262470492037476332790507159556),(1554,9408843900169233825816),(1555,115457138711704186097508407),(1556,9335137996365947805872),(1557,1387164214124494889),(1558,16980476083),(1560,65289410719601851297374341),(1561,70376865177673),(1562,188025011822665),(1563,51681408835609),(1564,864795044384989340),(1565,1387144422915194909),(1566,1135012667871666289),(1568,1040457421158686884),(1569,262470492037476336092599304198),(1570,7969822190145161552008),(1571,1261024939771830280),(1572,29058342920),(1573,14647034586385428398084),(1574,2150170654704944627616125928456236),(1575,1071984270166507591),(1577,2801863),(1578,1062977070778040357),(1579,13355712633),(1580,22952271963),(1581,22952861790),(1582,1085498367919587473),(1583,846777897163456563),(1584,10884056418588134064165),(1585,169335864131637),(1586,18777556485582551763053622968556306476),(1587,2292182188181463838263381710028846),(1588,136904701575352),(1589,169337474687026),(1590,27985223753),(1591,13134550210374361489413),(1592,15975173135897138167840),(1593,1032553218662287141958863921200),(1594,99135754491495030840434713),(1595,999917878022242449),(1596,13221494905),(1597,22951305223),(1598,1117014764117229713),(1599,14905446628856040955950),(1600,1328620168083259436),(1601,7416419872881945813140),(1602,14905541226988472623148),(1603,1765436345381347334),(1604,170435509993527),(1605,32039965719552235623956508),(1606,1085478024403820697),(1607,8892371085556134215816),(1608,77078356178969069197443234),(1609,9408979015306088480792),(1610,544992733878804505),(1611,11364333892617329213493),(1612,5354734420190529641733038620614660),(1613,8892375589155761586312),(1614,122059750629533),(1615,9335137994714465509540),(1616,84633699748613197855776793),(1619,32039854985043498058178566),(1621,9408979023552425877663),(1622,70124486727690471777304711),(1623,12618906069084391374855),(1624,71286788699943491351484463385342705689),(1625,262471399174571912032764338182),(1626,2878016373705731522564),(1628,1148557009375518879),(1629,1148557004878659741),(1630,13909322449425078222873),(1631,9408843893572164059160),(1634,9334921797192333525152),(1638,1139516820744962201),(1639,1387144422915153961),(1640,123315119627687931564097602),(1643,1148550411634647238),(1644,1040457421158785193),(1647,132504641314969),(1648,1139514613868970012),(1649,32039854962522750940889106),(1650,103367068692158524131131410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4416483bd0cc9 0x1d6449c84650dca 0x12640dd86270ba6 0xf41e882c9023e) (w 0x6fc28b81ee8ccb 0x694038886b0dcb 0xb241de89d90e56 0x24e423280cd018a)) (q (w 0x1c4e31385d30eb2 0x2c2231cc0850c71 0x1cac0b0808508e6 0x33438987e710ce) (w 0x12640dd8665018a 0xf4401e82c9023e 0x189c51c81bb0466 0x200201ec11f0376))) (q (q (w 0x6943b543d18d6a 0x127c25183268ccb 0xf601e884a8e27 0x6ec01e823300a5) (w 0x24ec1978862807b 0x6ee0b0832e80a7 0x3392119c4450969 0x191c4798c3b0516)) (q (w 0x189c2e987630eae 0xe0c08f8491007a 0x1de03b83688e57 0x1cf60c18c9f1055) (w 0x21bc3c681511071 0x1cac43382510f9e 0xe44247803d0c4e 0x322c24c87e702c2)))) (q (q (q (w 0xe0c2488403092a 0x14a395c11f10a2 0x2652029c161100e 0x21cc02986270e56) (w 0x47c24c80050fce 0x1cae2b8859680a7 0x47c002806d0aa1 0x24e43b186610706)) (q (w 0x17643ab88f30eb2 0x1dae2018c8a80db 0x2144029806d0f5d 0xf0a029c0051066) (w 0x1b657b85290aae 0x2d0a39ec73d1045 0x83c0cd405380a6 0x1bb461986b48fd7))) (q (q (w 0x299c15d86810c16 0x1d6405c8005050e 0x14c2ec87630d5e 0xec2305c11f007a) (w 0x1254533867f0daa 0x1d8c357860b08de 0x1408f82870172 0xf42ec875711e6)) (q (w 0x18f41e8460b80a6 0xe5e1cb83950c66 0x1ac21e8c60b1685 0x181c15d4227844e) (w 0x17643b186af050e 0x47c1e88053007a 0x14e520837c807b 0x236201ec03d1685))))) (q (q (q (q (w 0x2204161816717c2 0x2fe430887f3065a 0x174c3ab88f31212 0x47e2a08545103e) (w 0x59c3f984991685 0x220446c82c317c2 0x210440f811f0c4e 0x21644368005007a)) (q (w 0x21b401e411f807a 0xe5466c88ba87a3 0x1401e8841118e 0x32c641460b8722) (w 0x126c36786f28d63 0x2a5c2ca8265087e 0x14fc3f98b3b11a2 0xfb41f383eb103e))) (q (q (w 0xf9e24788dd0a82 0x94449783db0bf1 0x17b41f38c950f76 0x237423783ab11b2) (w 0x1d7c18b88f3023e 0x119430588af0722 0x1442087591272 0xf442c85d30eae)) (q (w 0xf6e01e811f1562 0x18ac4688b4d118d 0x236408f88dd0bda 0x2fc43dd43e7807a) (w 0x22041058b0d0282 0x207c1ed88d907ce 0x237442c80051082 0x47e247803d023e)))) (q (q (q (w 0x182c63d801d0f31 0x23cc147846501c6 0x2d6433089390dda 0x1eec3b187590eae) (w 0x151408f82c90bb2 0x1442088990a86 0x2d0c1e8803d10b2 0x176455f8756800b)) (q (w 0xf4002886d050e 0xf62908bbe800b 0x261a08fc471123d 0xe441ee43d18a5a) (w 0xf9e488885e87b7 0x122c1cd808b0239 0x4760cf82ae8117 0x27a21f5c5211625))) (q (q (w 0x90409d43ed8342 0x36445045958486 0x62c4c040d981ae 0x2f640f845d3855e) (w 0x17660e3824f04ca 0x1192305c57909d9 0x23cc62946cf93d6 0x1d7e18b870a8de7)) (q (w 0x105c20e8afd08dd 0x1ba20bcc090832 0x36213ac45304ea 0x1f0448d816106ae) (w 0x16cc2e943579166 0x1c0c35782bb050a 0x14459839508ca 0x128c568441d8636)))))) (q (q (q (q (q (w 0x25ac5a285d38bde 0x27f23ccc8e70636 0x27413480b10122 0x31c450827500de) (w 0x2f642298799011e 0x54c196879d083a 0x23bc48e87c111d2 0x209c0e3831b0bd6)) (q (w 0x50400288e70982 0x1da44db8976811f 0x1d1c251849f013e 0x2464138b4508ae) (w 0x2bc011844f0131 0x27c13481bd016a 0x151a011c9b70632 0x17c427a82af033e))) (q (q (w 0x15c40db40998b86 0x16cc2d782c10c22 0x2642ff854d099a 0x1ba4196867d0046) (w 0x63c1d588cb1812 0x1cc40fb846f08da 0x1abc479890913ca 0x119438186f90dfe)) (q (w 0x4a441381c7072a 0xd5c31c4099800a 0x2641abc8b304eb 0x1f0403f809111c2) (w 0x12240a8814f0f3a 0x50404787db0916 0x2f5220ec00511ce 0x239c18d896b0ba6)))) (q (q (q (w 0xe6c64544cd82b6 0x27b424884950ba7 0x24743e088e917e6 0x239c08a831b0bd6) (w 0x1d1e56988ca8cfb 0x15e45518aff0b55 0x31415981e71196 0x1e403888a1052a)) (q (w 0x26dc183826b0e8e 0x128c11941e7904e 0x17bc2ae87690467 0x2ffc0f385fd0c02) (w 0x1ae23a3c161100a 0x8c46547999522 0xdb241cc8271003 0x12d2428c32d0f32))) (q (q (w 0x12943d985f90812 0x8dc3a648998bda 0x106c18b80ab12ba 0x1c0c37c86ff0ca2) (w 0xbe4178811b08ca 0x122c21d826510a2 0x68c06c40ab8912 0x2620aec15d056e)) (q (w 0xe54055879d00fe 0x1f6c244848b1166 0x1d1c44c88e911c2 0x26600284c102c2) (w 0x37404c83bd04e9 0x312c15f4099800a 0x1ba4353832d0e72 0x10641cf86571812))))) (q (q (q (q (w 0x23fc5f989ed01c2 0x122c24480990f82 0x239c20e867d0fb6 0x7ca04cc129000a) (w 0x8c15682690a72 0x9a44b64023936e 0x113c5a78352846f 0x8dc05a80af095a)) (q (w 0x334450809d0046 0x1ff448a8899018a 0x17ac413807f0122 0x262011c63902c2) (w 0x24600288711662 0x364066883902b9 0x17ac260807f0046 0x15c4632402382c2))) (q (q (w 0x167c17c82f10922 0xc5c1b6846d0e9a 0x1bfc36088f30836 0x274c21d87030df2) (w 0xd5a03fc26502a2 0xcb403f409981ba 0x8c3ed88e90f3a 0x21c459885eb1132)) (q (w 0x2640b0835b0982 0x239c002874711c2 0x27da011c091000a 0x1fe3e087db029e) (w 0x1f0403f808f13ed 0x1443880910046 0x23e25387688047 0x14d4392854903e1)))) (q (q (q (w 0x26dc0f3826b010a 0x179452f4091904e 0x24448e85fd11d2 0x562057c00517fe) (w 0x23a20aec7c105da 0x57448581e7923a 0x1405787c10292 0x107c08040af8656)) (q (w 0x4bc096861504ba 0x1b04334877906da 0x1264236870f0df6 0x1c744654237828a) (w 0x5c4132879c84eb 0x246436088f506da 0x11b452c870f1166 0x17b43d98275091e))) (q (q (w 0x2cc4245823711d2 0x2384438832b0982 0x209c4db822905da 0x1fdc18d87db028a) (w 0x11b41cd8920855b 0x28821abc499046e 0xd5c4748275091e 0xc6c11487db055a)) (q (w 0x209c59882ed136e 0x1fdc05788e10656 0x8da156c00510e2 0x2ad44ae8c8b05f2) (w 0x16bc23f856f0ae2 0x1de432283390c2a 0x1c1c37d89390e5e 0x2474474849908da))))))) (q (q (q (q (q (q (w 0x288219cc00511ce 0x2cc419c81e70932 0x21c43fb832b11ce 0x56219cc00511c2) (w 0xab43ed87c1029e 0x2bc19c82ed0636 0x8c3fb832b11ce 0x184a011c00510e2)) (q (w 0x23a419f84990e12 0x248c4b289270bca 0x8c443882717c2 0x8e002887111ce) (w 0x1e7400b826903d1 0x281a00bc8c1034a 0xb040d880170296 0x1c3c36086af0656))) (q (q (w 0x197c37d8550802f 0x2be35486ad1272 0x22820f4c387190d 0x3ce14880f300f2) (w 0x221c19680af0575 0x170c47487c112ca 0xabc48e80cb050a 0x1e72148c31b056e)) (q (w 0xab60b088271002 0x2ac1c8803309c1 0x1e415680a902a2 0x58404c80f301b2) (w 0xadc27982910fb6 0x170c57b88e10b8e 0x1446081a50566 0xcc11b87f68067)))) (q (q (q (w 0x170c1148af711c2 0xadc15982ed136e 0x1f6c245832d104e 0x1446081a50522) (w 0x1c437288ca8067 0xcc054c0cd1142 0x230427988e7034a 0x14a426e4033800a)) (q (w 0x2e4435c40ab8aae 0xab40a8826506da 0x58407980d900f2 0xcb427982910fb6) (w 0x2ac47082b705da 0x3ce46081a50b8e 0x1fdc24c801708d9 0xa1405588e101e6))) (q (q (w 0xacc2e382ed136e 0x23040d28827056e 0x239c0d280330152 0x5e00288c109e6) (w 0x12743b485631859 0x6941598be70942 0x5c47480338152 0x6944388b3106b6)) (q (w 0x1446084f311ce 0x20544a58ccc802f 0x23044138017110e 0xaea00bc00511ce) (w 0x126a054c15d18be 0x1c7c054832d0656 0x106424584890d26 0x23fc03f80af17e6))))) (q (q (q (q (w 0x2a63e087db029e 0x159401282410411 0x170c14a85fb01a2 0x252c15b82af06f2) (w 0x2a4443830f102a 0x21c45988291002e 0x239c46081a5104e 0x15941044017800a)) (q (w 0x2a64f48208804b 0x232a00bc023002d 0x36c02481ef0a46 0x8e04280f90566) (w 0x2f82079c5231769 0xfcc255423782e6 0x114425783a90852 0x25c2148c251191a))) (q (q (w 0x1adc29188f318b6 0x2b9a156c36d1196 0x9342c4842707e2 0x10c4b881e50a46) (w 0x36c10480490096 0xab417682b10526 0x20a40b8879d04ca 0x514042882701f2)) (q (w 0x68c0cf86b10fb6 0x23843fb84990c06 0x148c1da8bca8087 0x94417983a881b7) (w 0x2f1c52180a881f3 0x7bc0f98239136e 0x694042852f0153 0x53c19681588347)))) (q (q (q (w 0xc3c18d88870fb6 0x32aa0f2c7c105da 0xadc15989b70b7a 0x4fe125813e849b) (w 0xe241048bdb1959 0x137c4f48295005e 0x2f1c15b8a43055e 0x14bc0d28827038e)) (q (w 0xab629985e28497 0x5c157c3eb1199 0x14842c184e48583 0xd5e3e384dc8673) (w 0x14dc1b6c4770bc5 0x1b841268350870f 0x16f415b8307061e 0x2e8c257424d8566))) (q (q (w 0xfc41f984090972 0x16dc20ec7b30bf2 0xab4214c1d3084f 0x1d2a21dc4751606) (w 0x10ec160447f8d82 0x2634054443b802e 0x26fc1d340a9834a 0x1c41c78b7a8937)) (q (w 0x69427980a900f2 0xb0400b843b0a5a 0xaea21dc017070e 0x8fc27744a79566) (w 0x37c032879689c3 0x1ee4105814102ea 0x16cc3b7420b9036 0x1aa415d45398e06)))))) (q (q (q (q (q (w 0x38c64c846e8b13 0x170e32f86fb01c2 0x184402f85710bc1 0x23cc48480e303ee) (w 0x171e38186f90cc2 0x21aa2f5cc490e1d 0x53c4f6461587d6 0xc3c0b382888c73)) (q (w 0x1fc431c864590fe 0x119437c88f317f2 0x16dc60f896b0faa 0x16c42e3465187d6) (w 0xcb439c82bb057e 0x19142e3c7030d5e 0x23cc0e38bf90fe2 0x18e443f46458df2))) (q (q (w 0x19144678c1d0416 0x232423287030cc2 0xe543dc86510f4e 0x10ec00b8b3107d6) (w 0x82e16080170c2a 0x82c160c3eb1159 0xfac45c420b802e 0x1f1a105c0170416)) (q (w 0xbe26f84dd005e 0x10ee2dc85bd0566 0x191629681a51312 0x382105c0170416) (w 0x16c430846518cb6 0x82a32dc9090576 0x3ca00bc017023e 0xea41a440f380ea)))) (q (q (q (w 0x8fc4f38aeb07e2 0x6fc4b983b509de 0x172c4c4420b80ea 0xa4c0cf82088693) (w 0x1ce20cfc2b1056e 0xade31e85c30d5a 0xea61cd840512fd 0x9942cf847f06dd)) (q (w 0x10d4229878b02a6 0x19f61f5885688ff 0x1400b869390ba 0x1da42bf8724802f) (w 0x17bc2ae81310412 0x209c2fe86010be2 0x15fe29a8451134a 0xe5431c8b810fb5))) (q (q (w 0x242c3fb88b308f2 0x1f041968643091e 0x7942bf46b1800a 0x221c43886b111ce) (w 0x144a182cb0586 0x1fa358c017038e 0x171c23246e1899a 0x1c2645983950dd3)) (q (w 0x221c35888e11662 0x250c3e082c31182 0x5c1658871038e 0x14e41d4471f800a) (w 0x230431c8c8b08ca 0x1ab415f4539800a 0x23fc2e182b70076 0xfbc645864d029e))))) (q (q (q (q (w 0x14e42e1c39b073e 0x1254598871f077a 0x221c19686430922 0x250c3e088710586) (w 0xb2c00288c1038e 0x1c243e04539802e 0x30346214709800a 0xaec23785b30076)) (q (w 0x1abc4798731057e 0x117c38186f90dfe 0x1c7e63d80e288bf 0x1c0c37c866111e6) (w 0xfbc3268463056e 0x23040e3839b073e 0x14e438483bd08be 0x125424886b111c2))) (q (q (w 0x221c598832d0c86 0x71c4a187c10586 0x5c16588c110e2 0xdc60c42b7800a) (w 0x1abc07182bf0e72 0x2fcc387865702a6 0x2e3222fc46d0c92 0x197c60482ed0d7e)) (q (w 0x2fcc0708419123a 0x53c244848b11fe 0x17b44b587db00fe 0x2cc415b88e911ce) (w 0x250c3e082c3110e 0xb2c0028871038e 0xec15f42b7802e 0xeb436f818e8a73)))) (q (q (q (w 0x19364f08768831f 0x1ac64f68ce311fd 0x54c1278bd903d9 0x1b7e0e3836b06d2) (w 0x117c071801d08c9 0x24e43878661038e 0x1aea22fc46d0e0e 0x2cca35dc06504ca)) (q (w 0x2bc39c86b1091e 0xef423c84c10f82 0xc6c3ed46b188fa 0x2fcc474814f123a) (w 0x239c3e086b10c86 0xbc15a4709800a 0x232c1428517097e 0x2bc03f82bb0636))) (q (q (w 0xef40d284c10f82 0x1c2600288e70e12 0x129430e85cf1195 0xcac47487f70bda) (w 0x239c3848323065a 0xd8c10f4709800a 0x6c436083170dbe 0x27b415f87030dfe)) (q (w 0x100c00280af08ca 0x238447484951916 0x45418d8959123a 0x1447381a50982) (w 0xdba36fc47d0a5e 0x1afc34b88e104ae 0x197c17882f912b2 0x5640ae841907de)))))))) (q (q (q (q (q (q (q (w 0x53c47f848b01c2 0x1f0423e86df0fb6 0x1447387091166 0x15b462788ca82b3) (w 0x23cc484861108de 0xaec37c81b10b62 0x23a40578463057e 0x576260831b123a)) (q (w 0x1f0422f815900fe 0x1c24459852f11ce 0x122c20b4159800a 0x15345f98a8f08fa) (w 0x13740a788e10722 0x16e43ed80ab09be 0x17b4252861d12d6 0xcb419588e90fee))) (q (q (w 0x22cc29781590646 0x239c0d287c10e12 0x221c43882b7000a 0x250c59882c30596) (w 0x5660e38005002e 0xade0fb83af0799 0x1cb4357854d094d 0x190c324870f120e)) (q (w 0x11243d943cd88da 0xaec2d983a8882f 0x11f40c786af1916 0x28c431c83cd0e06) (w 0x215a0c7c855072a 0xea623885db0b9a 0x2cc40c788530a6e 0x212c0e389430f5a)))) (q (q (q (w 0x217400b82d1109a 0x214a0c7c00502b2 0x226422988610b8e 0x1f945a284b510b6) (w 0x54c0a4848f0f16 0x27dc51084630282 0x1eb4598885f031e 0x213442581c71286)) (q (w 0x5c002885d05a2 0x12941f3418f82b2 0xcb419588610fca 0x212c0c783cd8646) (w 0x1442e82d1109a 0x216a0c7c159002e 0x54c3c58b450dd2 0x144a187ad0282))) (q (q (w 0x250c3d689ed091e 0x1ce467143e7800a 0x322c057814f11fe 0x130424a83e70726) (w 0x11f400289430f5a 0x117e1248a6a87cf 0x17b4253c9110eee 0x123c1f388610b96)) (q (w 0x1442e885f1006 0x12945b389c087cf 0x241c3f285cb0aca 0xf9c3218c3710c2) (w 0x21340c7885f1006 0x212c4a187ad05a2 0x21740e38b31002e 0x12ba1f3c00502b2))))) (q (q (q (q (w 0x123c42d854d08fe 0x16dc3218af70bf2 0x11c457485db10c2 0x14b442f83e710a6) (w 0x1eb4168884d031e 0x71c00b884b1286 0xf9e002815910ba 0x1f942e585ed144d)) (q (w 0xc8c196832b10c2 0x2134425885f07ce 0x56442e801705a2 0x286c42b43e7800a) (w 0xafc23781b10756 0x1c0c37c86af11e6 0x1aee0a986ba88ff 0x1442e847f08c5))) (q (q (w 0xf9c0c781591096 0xb44426884b079a 0x56400b800510ba 0x5660028870802f) (w 0x23220c7c4750559 0xb2c30a42ad8c52 0x5cc4aa43cd82b2 0x24618c809087cf)) (q (w 0x1d1c3fb84991251 0x1447383950633 0x1e4038838e8dbf 0x13cc29480a90156) (w 0x2d344654071834a 0x230452c838f891e 0x23a4374c5ed00e2 0x239c03888c10dbe)))) (q (q (q (w 0x5044f646df800a 0x25dc3b484250e13 0x18e43ed831b17d6 0x2bda3a3c005072a) (w 0x1dbe055874d8b7e 0x1ff646087c7834a 0x1b7c3e084790e8e 0x1b7e00288e71166)) (q (w 0x24600280910afd 0x18e424484950b85 0x13343ed814f17e6 0x1b8419687c11662) (w 0x239c18d857e8dc3 0x170c3038c0a8aff 0x18e4244848b073e 0x23fc20c8b3100fe))) (q (q (w 0x195c47986a717e6 0x1f043ed814f01c2 0xc1c0988b1c8e8f 0x1d1c460824b0aae) (w 0xef429a80910afe 0x239c41381c70dbe 0x245dd4091800a 0x20060b088988dbf)) (q (w 0x209c48e8275136d 0x296441cc48f04eb 0x13cc01948519182 0xd6c0028851034a) (w 0x1c3c1328c708067 0x123c0b8846d0f3a 0x1ecc13a82ed11ea 0xcac48c88e1123a)))))) (q (q (q (q (q (w 0x1f6c04c87f7028a 0x22cc0d185ed12d6 0x239c41388e90066 0x2444708629000a) (w 0xe5431c4033800a 0x9d63e087db0e8e 0x232c25f8517005d 0x187c09f87f68e8f)) (q (w 0x2fc1b383230656 0x1f45ed8265017a 0x2a417689b717b2 0x9343a3852f0496) (w 0x1afc13a88c1034a 0x2fcc070848f0cbe 0x71c01987c1029e 0x17b44b587db104e))) (q (q (w 0x244470862911d2 0x23a2019c00511ce 0x26c6114091924e 0x4bc02d805101fe) (w 0x198433480df025a 0x288438784890916 0x2cc419f849908da 0x1f6c3ce809100a3)) (q (w 0x504491816f02ea 0x221c11b8be10f82 0xf3400b88e70066 0x2932019c005104e) (w 0x138a02dc57d04d6 0x1e7204dc5590746 0x5040b684991206 0x1da426684250fee)))) (q (q (q (w 0x1f0418d8beb12ee 0x2f623c88b311ce 0x238405e82750ff9 0x2f647381c70c52) (w 0x27a415a82930411 0x1c7425f8517136e 0x123c0d288cb0e8e 0x9d40a78bf31182)) (q (w 0x23a42f6896b0fb6 0x1f0441381c7017a 0xe4431c40bd91ce 0x9d446081a5193e) (w 0x18a4470857f0fb6 0x2f447387c1038e 0x16c4db8a3c817f 0xa34339405b8bda))) (q (q (w 0xcac3b6822906ce 0x247460482ed136e 0x238403f84890916 0x197c35386bf00b6) (w 0x38446084190cae 0x9d40a78bf311fe 0x23a42f6896b0fb6 0x221c47380bd017e)) (q (w 0xcc4a182c30f82 0xf345988017038e 0x23a019c005104e 0x90430f408f8952) (w 0x26dc098857d03e2 0x2f6164891d060e 0x2fe5ab8a43005d 0x63a06fc2cb055d))))) (q (q (q (q (w 0xfac46480330596 0x5c31480330596 0x1ee431c87d481ff 0x25ac1f582c1072a) (w 0x22e416587a70b6e 0x170a09fc2cb07d6 0x47c09f42298922 0x694055413f8596)) (q (w 0xb2c3d385b9027e 0xfac31480ff1192 0x5c01980df0596 0xfac58188ce81ff) (w 0x18e460e413f8596 0x22e2126c3950f72 0x1912132c8cf07a2 0x93413242758596))) (q (q (w 0x22b4165813f07d6 0xb2c08f80ff07d6 0x37c01940ff8066 0x1fc424c8a5881bf) (w 0x21fc40d8be102ce 0x47c13a88ad1172 0x3fc01982cb07d6 0x1944f7424d81be)) (q (w 0x223c3ef87fb0f42 0x5bc0b38175124e 0xfac43f830f0512 0x22da132c2750596) (w 0x47c132887b124e 0x37c126813f03aa 0x37e01982cb01fe 0x1434940ff90be)))) (q (q (q (w 0x10d425d86da827f 0x20442d5860b0756 0x163409885470af2 0x7562e685330612) (w 0x17c410485470c15 0x157c0ea85fd0b7e 0x215c2e68a770a9a 0x21544eb86390f96)) (q (w 0x1442e85331006 0xe9a0eac8530f5a 0x2ac0f181a71432 0x130442b822d097e) (w 0x250c299859103aa 0x1442e81c7027e 0x217407f85330752 0x19f20eac0df000a))) (q (q (w 0x7540f1c84d05a2 0x75606f800510ba 0x9a405b804f1829 0x19243c5865702da) (w 0xd440a4848f1206 0x2d9c204840f0fca 0xc242c687b30bf2 0x1eb431c87cb0bfa)) (q (w 0x214c4eb813f1286 0x172c1ad8803038e 0x21842f6800510ba 0x14dc2388ae8816f) (w 0x18a443080b7045b 0x2de42d800510ba 0x1442e82d1027d 0x2fca05bc0b7109a))))))) (q (q (q (q (q (q (w 0x2a4c3e5848f029e 0xce448e8a6b0b1a 0x250c3d68857097e 0x21842e585ed07a2) (w 0x217440181c70c52 0x15941a1413f800a 0x59c13985fb06f6 0x2dc09f81e2849b)) (q (w 0x217407f81d510b6 0x5e002801701be 0x310a05bc19912f9 0x11b423784950072) (w 0xe632c870701c6 0x664016833100ed 0x1c0c32382a71826 0x119454886b90eea))) (q (q (w 0x37e49b887080ef 0x1caa07fc00511cd 0x15c071413f84ae 0xe5463680770cb2) (w 0x260414e86f880af 0xb543e141d588ca 0x69c1d284e283c7 0x41c45042658a5e)) (q (w 0x197c380855084d3 0xa2634d86a311e6 0x16e426f429d91e2 0x148429b88ac8583) (w 0xadc01b89f28753 0x6c415e42b7875e 0xf361958bec875f 0xf9a020c4450081)))) (q (q (q (w 0xf4645987c11236 0x24c21f3c1470f39 0x28844fb87030256 0x12743b4440f88c6) (w 0x63e16a818e8953 0x23c459c83950511 0x145e2388b2289c7 0x382271c28709c5)) (q (w 0xe5459c457f8292 0x19ce34e88f08c8b 0x188402783ab07b9 0x38c23784570722) (w 0x1bec260879f08ca 0x2bc0a989390cbe 0x241447c86a90d5a 0x14cc4758873065a))) (q (q (w 0x3fc0c787c31146 0x2d143cf467d802e 0xeb4626469382a6 0x2fcc4fb83290726) (w 0x1a4c47c89ed11fe 0x22d427182f505de 0x30ea349c8a30a2e 0x3843ee865912ea)) (q (w 0xa1c349814102b6 0x63c3e184a510e6 0x1a9c44b88728d27 0x1fe40a480e10cae) (w 0x22243e1867d0d26 0x19f607f8017031e 0x178c349c5211199 0x3fc3e182d508ea))))) (q (q (q (q (w 0x1dd62528b808e8f 0x15e59c85b100ad 0x27b4381835d1261 0x1e861ca84e308ca) (w 0x54c2478c770f3d 0xcb447c86430282 0x2ba447547a78c52 0x1e9e29b84710f4e)) (q (w 0x2fcc38c8403165d 0xd7434b89f713da 0xbbc05789050652 0x138c3d082f705ea) (w 0x238c43987a7116a 0x19f43a388a31112 0xe1a33ec0ff002e 0x14b42ee438785aa))) (q (q (w 0xc060b783008e33 0x1d1e0c1818503d5 0x22aa01ec5cd0079 0x5041bd47a7823e) (w 0x2dba3fec2ed0646 0x3fc33e87c30d26 0x3843fe88f08d27 0x19843238873120a)) (q (w 0x1ff616887030d5e 0xa1c0c582890545 0x14b42ee88730582 0x11941c88621072a) (w 0xb4408f88b50ffa 0x1a4c45180ff0cfa 0x83c1a040ff802e 0xdba33ec2bd0462)))) (q (q (q (w 0x95c2b8866b012e 0x1ce40fb85e10c5e 0x1abc47983170572 0x1be437f82f70d82) (w 0x119459c81990e06 0xcb4143839512fa 0xe4449540979406 0x8423241998756)) (q (w 0x25d449c82a30456 0x17862978a4484af 0x118a317c32d0c85 0x24e461d84650ba6) (w 0x227c2c4c58912ea 0x124424a832d050e 0x11bc01086c88ba7 0x30ec151846508c6))) (q (q (w 0x1ab44ba89390df6 0x19ae14382bb0d52 0x11b205bc39f016d 0x192c0cd469396c2) (w 0x16c40ea80768d93 0x1c1c38f40778b66 0x1dac23141d58cb2 0x1c5c36b471f88ca)) (q (w 0x12363b5848d0ade 0x1bdc153843f0995 0x184c642835d06c2 0xe6c24683e90bce) (w 0x1de46098465072a 0x54c3238939062e 0x1c1c38586fb029e 0x11b45108bf30e1e)))))) (q (q (q (q (q (w 0xcb42c44361802e 0xfa614384950922 0x2ce4265c2ed1239 0x5ac259891b072a) (w 0x246c2594589850e 0x1fdc1ca85e782c2 0x1f6c17b89371672 0xa1c1f488e90b12)) (q (w 0x227c07f801710e2 0x1b5e002848f0f82 0xcbc56b8a1f0fed 0x71c443890d02e6) (w 0x1b5c385c7c1104e 0x21c236bc00501fe 0x11b438786af174e 0x1c5e002801711d2))) (q (q (w 0x1ff6459891b11e9 0x12942c4c5890fb5 0xcac32387f71876 0xa1c23686930e1e) (w 0x3fc00b871710e2 0x1c5e00286d70f82 0x10943b485ef0839 0xe541e8891b0ffa)) (q (w 0x11b4383893908ca 0x221c486817315ae 0x209c07f81c70e2e 0x1436b84c10f82) (w 0x1c5e314862e8daf 0x214657a849f0ed1 0x2d342ba8c21011d 0xc9456d49038bda)))) (q (q (q (w 0x160c1a78a009217 0xcb433549158b9e 0xd3c5d0491f8922 0x32ec04684730ac6) (w 0x2e0425a8b950bf2 0x1e603c85ed0192 0x2c942318419145d 0x1a8c479870108de)) (q (w 0x2363ed8c3b0d36 0x227c09480d900f2 0x21c4143848f104e 0xcac335492191d2) (w 0x584490466b8926 0x21c448f866b0fee 0x232490c8c1113e 0x1fdc0b08b3d1976))) (q (q (w 0xa1c48f866b11d2 0x227c00b892102b2 0x3fc36b87c1104e 0x2b22046c48f000a) (w 0x24861198af7089a 0x1f6a2f3c5e70f81 0x58425280d900f2 0x191c47487f71876)) (q (w 0x1a4c387832d0656 0x1e6143882708da 0x58425287810fb5 0x191c47487f71876) (w 0x1a4c387832d0656 0x1e06143882708da 0x2bdc2d685f10261 0x209c29485571242))))) (q (q (q (q (w 0x179c3fe88509243 0x1f040b088b31236 0x1ff61c88b388bcf 0x2340ac80790f01) (w 0x1b5c46087c1002e 0x2f2203cc00501fe 0x2c7a046c169062a 0x310446541698232)) (q (w 0xe440b482a50316 0x2343ed8a2108ca 0x5c14386d71182 0x191c33488e9067e) (w 0x11b438389390e1e 0x2b5c19787f710e2 0x243441387c102e6 0x1e43858887038e))) (q (q (w 0x193203cc00501fe 0x187430f85bb0b0e 0x17f42b1858d069e 0xcbe2f688270bf2) (w 0x23a2c3c5651289 0x17b419785f90ac6 0xcbe3148360811f 0x1daa1b0c499186d)) (q (w 0xd9a326c493092e 0x2f7c642869704aa 0x197c4ba86bf1826 0x3840a782f70cb2) (w 0xbdc04583ef0d32 0x22e2488495029e 0x22c3ce816518f9 0x1f6c06e889f091e)))) (q (q (q (w 0x95664283668117 0x17bc222844d14f1 0x2bdc3b7877300da 0x2a443a282a680db) (w 0x17e236bc9751272 0x1d162b183a30786 0x11ec3b7c4190ed5 0x1da44f688ff13ee)) (q (w 0x1e74224844102a6 0x2e0463e84b508f2 0x45406e889f091e 0x191c478478182b6) (w 0x11b4349835d0e1e 0x382428c28717e6 0xa1c0a78c3b0d3a 0x2d8c3c087f69253))) (q (q (w 0x1e0649487db10a2 0x5c03c800502b2 0x24be2f78b5282b3 0x2f4c17dc2fb11e1) (w 0x100c20c89751812 0x23fc47c89f70cb2 0x1f6c0a680e113da 0x11043b4847b125e)) (q (w 0x12d423c879d0892 0x37444f84b318fa 0x11ee0b38129091e 0x27b2497c323138d) (w 0x5bc3268c7d07ce 0x123c06e889f022a 0x25d417d869487cf 0x196443c83350676))))))))) (q (q (q (q (q (q (q (q (w 0x50c469848b11f2 0x1fdc20783e70fb6 0xbf217dc89f08f6 0x8c408c82df041e) (w 0x191c15e88f112ae 0x2884349870f0d5e 0xa1c17d8bf308da 0x5c03c80ff10e2)) (q (w 0x1e60028159110e 0x27dc32c876b1521 0xfa448f42fd81c2 0x62c1c88c40866b) (w 0x1ebc0c7886e8677 0xfa616a881c87cf 0x185223dc475096d 0xcb434944b785aa))) (q (q (w 0x17343dc464d850e 0x5a40ec5db0d2b 0xfa2469cb31066a 0xf9a498c079182e) (w 0x2e5a4a1c07911a6 0x38c07080650282 0xe4464b89d892a7 0x25764ba893908ca)) (q (w 0x21bc4ae865912a5 0x250c1de848f01fe 0x2cc400b8335002e 0x1ad631e86b49287) (w 0x1e41f3864d002d 0x1c1c23643e79286 0xef4428895d12a7 0xf9c4b8c85110de)))) (q (q (q (w 0xf9e07f80171286 0x1efc48d85331039 0xf9c4988079000a 0x173450a8866903b) (w 0x250e60b893190d6 0x20744a1833510a1 0x1e4598801707ce 0x207616a83ea87cf)) (q (w 0xe1e3dc83871159 0x167a25bc4b70f5d 0x153421a80e106c6 0xc5c0ad8601096a) (w 0x1c0c37f87cd0cc2 0x15c23282ed05ee 0x12dc2478629072a 0x5c07f807907ce))) (q (q (w 0xd8e24c87e71662 0x50457580b50f19 0x6f422e843100ca 0x38c07081e103be) (w 0x17341d58a1b09d6 0x23cc23784bf0a42 0x164438186f90cc2 0xa9a0f0c07907d6)) (q (w 0x137c17b818b0512 0x119423183910ed6 0xd8c43484bf03c2 0x180c598886b0a42) (w 0xf9c25b8491092a 0x17f20f0c01700f2 0x81421685ef063e 0x24d4124804b0022))))) (q (q (q (q (w 0x286c276803d076e 0x137c2b2856303ba 0x173423283911632 0x77625f83eb0a42) (w 0x21ac1978869079e 0x12dc1b08b310fce 0x3fc00b829b03c2 0x1644301835b00f2)) (q (w 0x24c20f0c3bd07ce 0x78403c832f8752 0xa1c469869283c3 0x7860f08017065a) (w 0x2ada1b1ca13070d 0xb540e943878e5e 0x32421dbc5cb0753 0x21d4403886b0bda))) (q (q (w 0xf9e24783cf983e 0x10b607f807903c2 0xf3e43a8737079d 0x1e425b842d186e) (w 0x219a216c1e101fe 0x1f12116c875045a 0xbb449b43a98752 0x324c25285fd0f4a)) (q (w 0xea42f683b70f72 0x14dc3da43a9983e 0x246c2ef85db05aa 0x1f1440e88ce88bb) (w 0x1e41d480fe896f 0x167e00b842d03c2 0x137c39bc39113d9 0x17f40c5835d0b7e)))) (q (q (q (w 0xbb42968957120a 0x138c4628289015e 0x2e0423888b70f42 0x1f7c428848f1662) (w 0xd765b187fb1252 0x118c592876f08dd 0x1ab449c86fb08ca 0x2a4c19189050d52)) (q (w 0x24a4247835d0b96 0x10b4598859f10a2 0x1e407f801703c2 0x60c055882281ff) (w 0x10b61a1837a83c3 0x71c48683eb0f71 0x14b4213459f8ba2 0xfa40e9818f08ea))) (q (q (w 0x17440e3890d0c06 0xedc467418f8b3e 0x24341f5859f031e 0x28a20c7c1c70ba2) (w 0x7bc1bd852d0a6e 0x6c402782ed0316 0xaf407188f112ae 0x1abc33086471272)) (q (w 0x50438787070646 0xa1c5f9846d0d26 0x80e101837a83df 0x1c3c2fe86471751) (w 0x80c1c043b788da 0x2474467420382ce 0x80c3f88499084f 0x47c45684e305da)))))) (q (q (q (q (q (w 0x7bc598887f1036 0x18541f58017031e 0xbb433980e083df 0x123c25985fd0282) (w 0x11c42ed85b7076e 0x31840db459f8a6e 0xaf44ab8337067a 0x1c0c3578647120a)) (q (w 0x13041ca8a29056e 0x21dc43d84e3050e 0xf400383a68c2b 0x62c0d88c41137e) (w 0x12fc4ab82bd0ce7 0x21f43b5c289015e 0x167c43f85210c2a 0xa1c0e38877031e))) (q (q (w 0x5c0f782d110c6 0x186422f861c831f 0x172c1db845f891e 0x218c0c7888b0bda) (w 0x5c0f782d11016 0x63e0c88552802f 0x25b42ef84750f51 0xdec2fe823b0b6e)) (q (w 0x7be15082ed0702 0x1eac290c5cd03a5 0xe544bd4553907e 0x29a4236459f8326) (w 0x1dbe34d88f30c2b 0xa1c0b9847503de 0x1edc58d87b883df 0x154c143859f03de)))) (q (q (q (w 0x1abc170818e83df 0x7ba0c7c7030df2 0x20843d941ef802e 0x22b40b988f51292) (w 0x177c2db85cd0f72 0x63a170c5d11236 0xa8415181910d6a 0x63e14387030c8e)) (q (w 0x176a0c8c1ef05c1 0x17443da851f1236 0x64416987b90b9a 0x6c41d589f283df) (w 0x1d22170c4ed09d6 0x15942b182090b0a 0x17f430085ef0be2 0x144c25f82e10f52))) (q (q (w 0x1ee42e6859f0f6e 0x1bcc50d46b5850e 0x26d415082450d36 0x1ea417086b505da) (w 0x1edc25f85130b9a 0x7bc3dc82870b3e 0x64416985d1121a 0x147c23b85da8323)) (q (w 0x144c50541ef8b9a 0x1734143859f10fa 0x20d443f81ef10f6 0x6460c887b1002e) (w 0x1ad6435851310d1 0x22e2033c067148d 0x21aa379c5190a4a 0x1ebc16987a18a42))))) (q (q (q (q (w 0x6460c888630322 0x94a40ecb5d0689 0x153438242538b06 0x26042d9859e91a7) (w 0x2a4a4a1c1931263 0x186e2f6861b085e 0x1ee24bbc30f10ad 0xb1c2ee81af0a26)) (q (w 0x282234ac7ad0d2a 0x268410485f10526 0x296c2a5497b95ba 0x1a542a585cd12ee) (w 0x74a34ac191002e 0x21345fa8977859a 0x6460c886950f62 0xdf434ac26d12d9))) (q (q (w 0x72c263883c92fb 0x24e4071895708ca 0x1bec2da86610c8e 0x5f42f2870f0e0e) (w 0x131e14383b708da 0x219a4cac34306f9 0x250e43489d91286 0x11c45de8997898e)) (q (w 0x2b1c01c49a18536 0x255c35189750e02 0x2bc4ba86f0938b 0x271e48286f18d52) (w 0xa1c0c9859f1389 0x195c34b825a938b 0x1a44ab80e3031a 0x271445580af0512)))) (q (q (q (w 0xa1c4e38337067a 0x250e59889430922 0xa6c4d08471177a 0x6dc0cb8c809343) (w 0xaf44ab8337067a 0x1c0c3578647120a 0xa1c1ca8465056e 0x155c62a8956832f)) (q (w 0x65c41e8289097e 0x268441984711076 0x6de59885190bb6 0x38a15bc471132d) (w 0x1c3c4ab86610396 0xa1c236828902fa 0x17ae2f5846c9343 0x275e1d581b11435))) (q (q (w 0x219c4f0c0690bd5 0xadc26084711342 0x250a15bc5db1662 0x96c32b49e788e2) (w 0x6340e5869701c6 0xcdc19e82bd12ae 0xa1c4e380af0512 0x13ac1228aea84b7)) (q (w 0x11bc1d584b51436 0x180c071865711e6 0x8bc0348697897e 0x1304238825b10ce) (w 0xadc247849913ce 0xade0db8b310bb6 0x147c2898943132d 0x7a42da42b7856e))))))) (q (q (q (q (q (q (w 0x179437d8037067a 0x17ac0be86930982 0xa1c26383b708da 0x147e28f8a1483d3) (w 0xcdc19e820f0d91 0x1a5c482895700be 0x20f405782890a26 0x147c41d84e3032e)) (q (w 0x123c24c87e302ce 0x2cc415b883303d2 0xe544984197836e 0x96c4d041b78326) (w 0x14ac263886a856f 0x1b2611784b28d2f 0x124436489c504b5 0x176c34b848f0932))) (q (q (w 0x96e0cb8b3108e2 0x21aa34bc1b71159 0x96c34b86c9856e 0x65c41f8b31032e) (w 0x96e24c85ea832f 0x215a319c3830c65 0x147c23885df058e 0x27ac5184697832e)) (q (w 0x24c6260885300d2 0x24c44a1c2c7035d 0x2ab415f49978982 0x2b8c0d88049008a) (w 0x23cc23783ab1436 0x123c32b81670d4e 0x96c2f580e30fca 0x21540348513097e)))) (q (q (q (w 0x6ba4f3c84b10a6 0x279c1638bad0a26 0x9b44bd49e7932e 0x9b61878175198a) (w 0x33141bd834712f5 0x96c3f8830f02ce 0x2eb40d7826d1362 0x1a5c4f38857058e)) (q (w 0x20fa136c19701ba 0xb1c5d681af0a26 0x5c0cb826d1062 0x12444e241978322) (w 0x9b615b84c7035f 0x2fca1a3cb3110d6 0x25ee24c86978286 0x17341a384c10d91))) (q (q (w 0x5c0c881971662 0x65c2e68017107e 0x1b261878a5a868f 0x215a389c7130965) (w 0x1a4a364c5cd0d92 0x65a4e2c499067e 0x1c120cbc3470d92 0x1c0c37f86470e62)) (q (w 0x22dc28f88ce868f 0x123c54988c5036e 0xeac47f44c7898e 0x233c1a08a1b0256) (w 0x2a4c0c681b10366 0x2bc2478957057a 0x130414e89a10512 0x2cc44e38323098e))))) (q (q (q (q (w 0x5c0c88197050e 0x219c238876e831b 0x21a40c981b7054e 0x219a1a0c2ed06ee) (w 0x177c4348471036e 0xd0643a891d0682 0x1f9a1bbc513119d 0x2a4c608848f0d2e)) (q (w 0xdce2f6837319c2 0x24741b986b50bb9 0x6341a084c110ea 0x215a0c6c1970322) (w 0x250c42a89970a3e 0x21841bb8bac8683 0x131e2478bf286ef 0x1f943e58a930286))) (q (q (w 0x200c6088b53068a 0x2d7449386978bda 0x64400b834106ee 0xaf20c6c18d032e) (w 0x6321bbc2870de2 0x20ca0c6c197183e 0x25d448e82ed11e2 0x1f240a180e10cb2)) (q (w 0x172c60887e316a6 0x249c41841438bda 0x65c0c688490286 0x234a0c6c191002e) (w 0x1c1c30086470e5e 0xa9a0cbc46d0e1e 0x11b4176870f0c8e 0x21fa0cbc193032e)))) (q (q (q (w 0x6dc43d86b58a3e 0x1b260c68017106a 0x21ec22984710971 0x18c03481410f1e) (w 0x2852378c5eb17e6 0xadc43148d38a56 0x5c3648877106a 0x21ea4a1c191031a)) (q (w 0x1b2443e88d313c2 0x63400b8191106a 0x222c2f6880b08be 0x27aa22fc18d1286) (w 0x1b2643d8a2900d2 0x188c43146b58d6a 0x11bc1c98ce31802 0x195c49c88f308ca))) (q (q (w 0x21ec03480e30cb2 0x1ad426088d3015e 0x64443b86f10922 0x1ad60c68017106a) (w 0xd3c4db85871381 0x5045f945879526 0x1cc47a848f0de3 0x20d436484710f66)) (q (w 0x1162364c5ed1106 0x12fc28984e50b06 0x202c364887f1287 0x117c42680170322) (w 0x5e0c686b51116 0x64624f8483090d 0x5e0c68bf5002d 0x22ec0c6c39512fd)))))) (q (q (q (q (q (w 0x38c55d895688bf 0x1bb432b869b0d52 0x21044368287157e 0x121e2a1854505a2) (w 0x63445d8513118d 0x177435ac471115e 0x150c29f84870bbe 0x177a2a5c54b0f76)) (q (w 0x14fc1638bad0d6a 0x152c42c46b58a86 0x152e00b88810d6a 0x231a216c1670859) (w 0x5e00b854b0b9a 0x7a22a5c57709dd 0x157c1a241e9856e 0x255c26484648d6b))) (q (q (w 0x1c3c38386471272 0x2ef43df46c988da 0x243428185090f6e 0x1b224bfc5d11236) (w 0x11c443341af835e 0x2cc428181af132f 0x38c1e2846e9343 0x1c0c37c866111e6)) (q (w 0x27be1ca84651383 0x26864d084711076 0x20c442b847113cd 0x14245de886e93cf) (w 0xadc434847110ce 0x24d24f9c9a11662 0x286c26e823f0aae 0x6c40c5816706fa)))) (q (q (q (w 0xaf44ab87e30646 0xb8424c82ed120a 0xa7425f80af0512 0x20cc41e828703d2) (w 0x279c4d089f3107e 0xb445d685db12fe 0x13dc2ee8b3105a6 0x38a0f4c603002e)) (q (w 0x64c0e889570d3a 0x140c4cb834106ee 0x177459882d10bb6 0xb86260801709ee) (w 0x50e42481431061 0xddc14481cd12ad 0x21d41b9891c8683 0x50c1708b310682))) (q (q (w 0xb44169897f03d2 0x13dc2ee85db175a 0x2d7434b4373802e 0xb841b9886110aa) (w 0x2eb42ed897f0286 0x13dc2ee82d305a2 0x28a20a1c1e9002e 0x7a643d84c11382)) (q (w 0x142444288831779 0x1daa170c87b038e 0x26244268863050e 0x21f443b82e1106a) (w 0x11c423a87b103d2 0x50c00b84f70bb6 0x1ee20a1c14310fe 0x173400b84f716de))))) (q (q (q (q (w 0x6bc41f41e98286 0x6be16382d110ae 0x178c23889ef1159 0x13dc60f886b035e) (w 0x50c59885cd002e 0xadc41f41af83d2 0xb8616382d110ae 0x9d43f889e310ad)) (q (w 0x2324284883f049a 0xb8441088ad0842 0x206c45c8b530faa 0x17342db8c1f10d6) (w 0x5c0f481af1662 0x50c2e6887f0286 0xb4c58988c68287 0x121c42c41af89ee))) (q (q (w 0x231c2e68b13175a 0x50c44081af0f76 0x16aa00bc01709ee 0x2b3c52081438aee) (w 0x209c2f785f10ed2 0x7a60b98804835f 0x246c126c76f0545 0x21740c98871050e)) (q (w 0x5cc03c8845058a 0x21140db80050f82 0x1f04162885d00f2 0x2472170c017000a) (w 0xd143448583136a 0x102a1b9c82716ba 0xc40d683a70626 0x155c28884db09ba)))) (q (q (q (w 0x4e40894377897e 0x109425180ed01e2 0x8243b4837d047a 0x15942f785f10686) (w 0xc545a885fd0ac6 0x2e2a078c173104e 0x2a642f286910302 0xcdc19e86470bfa)) (q (w 0x11b4349870f0e0e 0x8f41be4113850e 0x3b41a18209027a 0x17f459685650be2) (w 0x5cc089848f0c02 0x1fdc07887db104e 0x23044388287138a 0x832089c2c510ba))) (q (q (w 0x18343038495077e 0xe4c15d846d08de 0xc5c38084630912 0x1a8435186a711e6) (w 0x4e659c82a10d36 0x3c43ed811305da 0x179c1de837711c2 0xdcc47489c50fee)) (q (w 0x232c59882e11182 0x21741438079108a 0x143e08871058a 0x6d40be40f1802e) (w 0x5cc143824c8227 0x143e0891b10e2 0x273442e81b70326 0x209c3e084c102e6)))))))) (q (q (q (q (q (w 0x5c0028079108a 0xa1c4e2417d81e2 0x83611d896c8303 0xc3c126cccd06f6) (w 0x21c40c082e190ba 0x23a441385e70fee 0xefe3e0817306e6 0x209c1bd820d0701)) (q (w 0xc5409c87da841b 0x14143820d05da 0xa6c1bb88e110e2 0x1e4460837311d2) (w 0xb841de8173000a 0x5f44608173077e 0x232c41387c11662 0x3c60788017000a))) (q (q (w 0x21c209cc23909dd 0x8363fb817d8302 0xefc46b42e18bce 0x23406a43bf908a) (w 0x2f14004cc450012 0xb82243c8290843 0x1ad42d342e1802e 0x159653085750e1a)) (q (w 0x235c422890d176d 0x23a41b9856511c2 0x1f0407884f705c2 0xb8600b88cb104e) (w 0x1424460837711c1 0x1f04167890d0a06 0x140c4604697877a 0x1a761de884506ee)))) (q (q (q (w 0x11b45cc8b050e1d 0x9f41c082ed136a 0x21c4143869d0e16 0xa6c34b882709ee) (w 0x1a7600b87c102e6 0xe44152818b1881 0x1f6c510846502d2 0x19a43238939011a)) (q (w 0xa1c236870f0e0e 0x1c2c3fb8871067e 0x13ec42288c10376 0x1a5c34e88e10a12) (w 0xa6c00b88270f82 0x230427d88e0811b 0x23447483730aca 0x209c07884f705c2))) (q (q (w 0xefa046c0171196 0x209c1e888e1046e 0x137a152c7c1058a 0x13c2170c3a50356) (w 0x82c45040498092 0xefe06680c50417 0x217446582a501e1 0xe9a152c017011a)) (q (w 0x1a5e0d583d18816 0x1424460895911c1 0x8dc422469d8a06 0xb1418788270d3a) (w 0x2d5c0d2802e8d3b 0x13ec42288c1097e 0x1ad61de84f70a12 0x23442e869d0549))))) (q (q (q (w 0x23607880170f82 0x169c2f7857714f1 0x6b4189827b147a 0x155c26e84db0746) (w 0x141c3db87bf097e 0x6b627b87ab0a02 0x15e41a189b506f9 0x2b542288725134a)) (q (w 0x1ea449e81810f4a 0x1e9213dc27d038e 0xc4c3d783430302 0xa963d4838106fe) (w 0x2b5434ec1810f5d 0x9ee13e827b054a 0x31ac152cbc906f9 0x1e94323834315aa))) (q (q (w 0x175c14381810ec6 0x18940e387a9127a 0x13e43db84bf07da 0xa6c0d6827b0f7e) (w 0x23427b87b90f6a 0x1a743d2427b81e2 0x1c2e3d482030d3b 0x9ec38582730d39)) (q (w 0x1ee43da81ad0f52 0x6b6078808d0536 0x2d741a282530d11 0x15943df84f90f6e) (w 0x1ea43dc81ad0f8a 0x6b604680f109ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,991336),(4,23112403383504906859514800491680154763417252700296),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,16980582464),(17,41210145089279370631868909523637010552),(18,9335119980315284979874),(20,98967322140813),(22,6247244621162532862840330510188548),(23,8560320698774136848533),(25,9150400305008338599988),(28,1030004499991324262571530797081),(30,75264155684696198229573766),(32,1085482422584795273),(33,835857088405866897913234491914799883763062358325855268207857527955518),(35,628940642682630719701058314375),(36,74357498236005667501695111),(40,314468808541992357838010392593),(41,72844901930781155439952032),(43,174245675508139082773148121130406032875545),(44,1085473625216458909),(45,631425893485996643849591922850),(51,99136086640974748669255697),(53,27038962371686654977368224277283319955580394717188),(54,76473450452698703169134748),(55,5030552625516973389041000359534712),(56,76473450452694305189732505),(57,77078356079876682248954037),(59,174245675508146518875864570714459180785670),(60,136350784110696),(61,1085493417767805061),(63,9150287705672744927297),(69,337586529556357552169966399561527911161881),(70,9334921762002927353880),(71,77078356169952519261495416),(72,9335169500119640817784),(75,1427420574925810778944395109358200172856016920),(76,614073876751733439733328445512),(77,8892375604549394178212),(84,76473118411300978417803400),(85,9335137994716478775460),(87,1400677764939923481),(89,515044718053547161499015979150),(91,55529028624389),(92,207261633257479),(93,238047623069715),(94,42374274412031142145686662873722593416),(95,4706086065038592513243473882980516),(108,9150301217023463555192),(109,571997214891462477152714293383),(111,9150125528253376929823),(120,9334921754306211741720),(121,8523301086745326813319),(122,7416352313939464470676),(124,631425893485992140249159114884),(127,92915846938689),(128,2150128559605231334346751075393563),(129,136905372786872),(133,1126021967331434643),(137,423368604898369543),(142,6936804533563976687785),(143,136902688047273),(152,1085469776657326242),(154,4523447815050205235386655110742158),(155,66194592298161547586437254),(156,8781695141206178537647),(159,911162559226249511320072757295),(161,8892375605649107181744),(171,170427993604115),(172,1116985623434821697),(174,189339731955872641162284599546735989863667766116409369),(177,5132046386947922168615372374401169),(180,86441664509200697687007261),(188,1121523865061097526),(189,477901681466841690215594320025),(190,1116962534629744671),(191,140202229366943),(192,69822679785503),(198,486445941139456073),(199,56660919448825216753877546102320939014),(200,9224358443934519918751),(203,9334520931189925519401),(204,13356277854),(205,10773348923201055662084),(206,76774980589017699371778078),(207,56826302738953897734586516),(209,626466878297995236099029745817),(212,9335097462319832539309),(214,626455996157486444511555395608),(215,42041926865599586876369400678011379832),(219,468429891483115561),(220,1324087980348203014),(221,76471679362592998228746393),(225,95668787273862),(226,126455515504774),(233,136905707946137),(234,27917492231),(238,3791472452676883888510267414044721315520520351),(240,9335083949867857633392),(241,1135044007711547416),(242,5132063705111781548638436531830839),(243,1139547057784078456),(244,132504641609881),(247,136904701452441),(250,1932071730013249555),(251,22951829511),(252,596745436395566761936331997343),(256,72846562326915467196104877),(257,7121289990348245057695),(259,8412562077158187901096),(260,102266259734690),(261,2832532240202920674503529600873075543595057272),(262,1116979577530286133),(264,1085497268072390852),(265,1148550411634647206),(269,1067459227310989472),(271,61147084234341886817455780249299451932),(272,70126147096801536703266948),(273,115457138711703636341669943),(275,76473708675591085923434644),(276,95042366040468903864193584471184103110601600288489497),(277,102762384340353680022749188),(278,1121489224404107318),(279,106113677049886),(281,132505043992735),(283,76471679362599595768299673),(293,5132063717201777776708053196152952),(294,626455997486003358519539269785),(296,1085478024269602969),(298,8194885799887723269925692030418976),(299,1032472218566125928325232869382),(301,69821068943368),(305,119860593524790),(306,1062975419631083653),(308,74959267587872811111186552),(310,42041460172073837567107106539020034073),(314,1121522214719889577),(316,9150454357554480742416),(324,1391670565685182489),(328,5152328795343201457765253127544964),(332,75566940541927565508903058),(334,32040223865872979486744601),(338,76471679389625041823219872),(342,1080990363064197185),(343,138555176714409),(347,314468810202352460054950912025),(348,11437553318590417379366),(352,1112516666678870180),(368,8560320698774204096645),(369,626473226634503924777362038946),(377,140204713058509),(381,5132063706318456658292343507951641),(382,32039854985037997815332889),(384,9408708773486366310557),(386,851279847053607069),(395,3481969),(396,42041866001022386296586149784145821764),(400,5111763976437244051550882002862228),(403,981897982156111924),(407,136900539646006),(410,38387305910386355568304181),(412,9408961000907847622825),(413,1040457419345928229),(416,262475026320911584851894018073),(417,869299742987010207),(418,1148524020670759074),(419,12581165904211053289513),(420,1148554809747873961),(421,8191165085933495549982),(424,77078356160941473930887326),(425,628940642424295230179183345806),(426,139650863194270),(427,70126147164357731277897860),(430,42208120932346024166368151673999106073),(432,69823350693913),(433,9187523502579504447512),(438,1121523864054464665),(441,77078356169953623471038584),(443,626470506182461396839329857704),(451,126039851873283476722303044),(452,887298196832829572),(453,896305396087570564),(454,14631461010),(455,9408965513854330011743),(459,69288585408775268712773307288669798406),(464,11953940561512800755716),(467,112163609419908),(468,626472921746240415969778769944),(471,170435509936178),(472,1468216364308684806),(475,1139548150986891317),(476,113263121064070),(477,126457260597382),(479,23204104111742326165532914490352288908972030861432),(481,1130533264413204676),(486,423374102792151071),(487,1139547603378552862),(488,1139520670109499524),(492,71637415128356456089854150),(493,8560226109437932273733),(496,140202229358745),(498,17614319630945720442027993338986151940),(499,1139547603378888758),(500,136904768299161),(501,136904701313193),(502,9335097462319832473769),(503,15053020595190753755202),(507,986377388634980484),(508,62870599741582824055120008),(510,27985059917),(517,139101979844796),(519,414361405844873241),(521,1139548156826337442),(522,24483404498134713598263300),(523,9335178533160573608137),(525,1860056472676327497),(526,76776124724062113167507609),(528,23112403394395438063636964564030099357857498701960),(530,14497210528),(531,139103657492606),(532,628950013702623342920803483801),(534,7121289990348446384287),(541,74659729681887830950191268),(556,1148557005348520098),(558,9187586527132476047384),(559,8412201745202163761225),(563,833265441161150488),(565,423376851571220518),(573,1121518366965891225),(575,103070113632119119375949876),(577,120411020066971),(578,1139548704904274066),(579,2821338304979911873002559150882580488019714184),(582,34894779011850233023436937081189076322049174372380),(589,626467786025566776830234755204),(595,77078356178970719471517858),(596,9408956492908831801464),(603,1144051205892194328),(606,76171219038349435975631020),(611,14965538841),(613,17114832957),(614,74962292961989491101466744),(620,626473226339342495603443867796),(624,8560329690578685386918),(625,32039227741692999170957337),(626,9408961004756541432034),(628,1121531562716209305),(631,1071984270166769830),(633,1031423831812808851),(634,945862058632498914051732004926),(651,1121528813266215072),(655,136905708331209),(656,136904701313177),(668,1396154921308839943),(675,1040433780048076967),(676,1139542110049312935),(677,8892375605649039999142),(680,103375702624087093423915033),(681,1121497473559625752),(682,32946918338680239438708780),(690,77078356138428975969476770),(691,12618617900291629547656),(692,623994324093810174514053849224),(693,1135037413527748780),(697,1648379043718479918),(703,153935990218777),(707,631425893670464096131559473311),(708,347130056125311204026019930190717187751960),(709,1080995317645164718),(710,1139514621251829917),(711,1144045712428351662),(714,8191142590481790394522),(719,454903698096013353),(730,235303676428338),(736,140203706269907),(737,9683574661549753521315981589356704707140863197209),(739,56660939783232231322751652365997506585),(745,5030352054747278504827037891878965),(746,18791800857),(748,41210773886067951863728678512726908977),(752,9408879935013365555335),(755,1116980126815944728),(757,6308438024),(772,7416311777694326096007),(773,74357830281905344559308966),(778,22953001120),(781,1148557009710866622),(783,140203706269886),(784,138553767559237),(785,124833028428547197332021267),(791,576530577600553015),(792,1396185707164516383),(793,32039854985041848588976134),(794,1787965337157812228),(795,869298093920936096),(796,37387757658137),(797,1823994134176776196),(798,1842008532686258180),(799,9371815281487770419216),(800,76171182117838041390874820),(801,576530577600528439),(802,454903698565799986),(803,3547445),(804,3383390),(805,1319612968828518444),(806,572008834085085237),(807,3481873),(808,4722659250933506244633),(809,1751958533056086060),(810,1769972931565568044),(813,124833028433066740884684855),(815,3514649),(816,3547417),(817,3318043),(818,8560329707622390735017),(819,977386682523910208),(820,3547423),(821,262473514979169631326022574111),(822,3318049),(824,3219749),(825,42041886261163275890644362772233904165),(826,103375702624087091611975705),(827,3350821),(828,3186983),(829,55616823422429918816436278),(830,51510140682738183651674896389533638686),(832,3350823),(835,3481897),(836,1148557009174192318),(837,3547433),(838,126458468614348),(839,14499618272979467206722),(840,1783483730447679532),(841,51681207705650),(842,9334921799391088230545),(843,76473007600239294262190245),(844,14942340130748496445506),(846,711652312531509272),(847,19647332235247981995261984),(850,8590925918),(851,3383607),(855,3547447),(856,337598160220173696377051397791952469999671),(857,869298093987987519),(858,5030609568341371698221005021192265),(861,38689795520627303036166161),(864,3547457),(865,3187015),(866,567037293636411775320296013960),(867,2150183033198643116711202311913476),(868,472933492519788597),(869,3318085),(871,4563607560),(872,869298643609600157),(873,138553096519884),(874,3318087),(875,1032472218566125932173724893190),(876,15200626079025269907526),(877,267426484283635819374929559620),(878,38689795678257688443428881),(879,7969880750134792495237),(880,22655962864816273312662075508329563993609066700840),(882,69823915520285844989608071),(883,1085494517279432839),(884,42374274429365021376823570035423248457),(885,1026940575633997924),(886,229256362475570),(887,237502699683890),(888,10805297177),(889,136905372803172),(891,3318097),(893,3514711),(894,1144033612632408136),(896,3514709),(898,107605761626497342771732521),(900,10805084185),(902,1148557009375518910),(904,3911160158018880258092),(905,7969912273133295099956),(906,76171219038349435975893196),(907,572019281391788087),(908,1121531562514907305),(909,900800198816596040),(910,1148557008704356527),(911,12544263401166254653468),(912,864771401797632064),(913,138548264091780),(914,1085498365570318505),(915,1144034165945630846),(916,1080983771162443888),(917,911162559226249511320072618031),(919,3416421),(920,3481957),(923,13220708377),(924,170428463505427),(925,1085493417432424617),(926,1031432078150099056),(930,1139538264443166921),(931,1044936280432255139),(932,981897982155882520),(934,139104396026083),(935,810728206269186100),(936,138553096544457),(937,126034354072493372836585513),(938,9224493560170953719986),(941,4722911454162711871520),(942,124524082295756912652320816),(943,3023191),(946,1134992872366907445),(947,1026930674324283433),(948,1117012568181407864),(950,1396151622304153631),(951,20738408608),(952,3137845),(953,626470506108579840553397854364),(954,140202229358749),(955,1148557009711120606),(960,74957828512101997444767769),(962,8560329680133324923046),(963,1085498367651127501),(968,140202699489415),(970,981897982156013608),(972,2629700),(976,136901546942518),(979,9187505470588809150536),(985,1139548160786202828),(990,119860794826887),(995,1139543212245295273),(999,999909628933513361),(1008,711649014467035166),(1013,10773348932546904498180),(1022,108305922302002),(1024,9408979020254293516441),(1026,132504641339545),(1028,1148555359436914878),(1030,65894427090289167980298280),(1032,9076883578782177681577),(1034,1031430430090764457),(1036,1148554810352263394),(1038,9408979014204631015586),(1040,136904567234744),(1042,72544293960492768682025108),(1044,7416419872882147139732),(1046,1765453939715137542),(1052,9408979024649185591391),(1064,423374102792151065),(1074,9408924974860010840240),(1084,14942340133497141215263),(1095,1144039663100477509),(1097,140204645802014),(1099,1396151622304178207),(1100,9408979020254293524639),(1102,11438062288574054146079),(1104,1116972980930379896),(1106,1324092927747874822),(1108,11438305414229623201798),(1118,9408979023553701380196),(1129,136905708314825),(1131,1117018059497611305),(1133,71335183677961894102401192),(1135,1139543210634682525),(1142,8855464075059792781364),(1143,6936804533563372576901),(1144,169328817659957),(1145,3383639),(1146,118761014763680),(1147,2287643984012358393864),(1148,279253417023766553),(1149,1135012667871715449),(1150,1071984270166614182),(1151,4697882649),(1152,2302046),(1153,5172640921553347552238305503600760),(1154,170428463505461),(1155,129754452705332),(1156,3383679),(1157,14905446628856175190060),(1159,1067452075250319412),(1160,1148557009912316094),(1161,138549270151198),(1162,1148557008703971487),(1163,833250047998459944),(1164,119307280253000),(1165,119305065267224),(1166,17114833084),(1167,314468810202483070492264030261),(1168,626472622171580586869931630712),(1169,1116981226327506974),(1170,11400664334043095466032),(1171,140204712665269),(1172,292764215905853465),(1173,6308806724),(1174,833265447134494760),(1175,869291495843684413),(1176,7379508332945574535193),(1177,65288783350142316036227102),(1179,292766964819337247),(1180,3416405),(1181,833250047998476328),(1183,7121271971551890391199),(1184,977367990826237982),(1185,77078356174457223098310818),(1186,140204713017532),(1187,115457138711704185023766583),(1188,136905372541112),(1189,869296994543542434),(1190,6826006960130593456158),(1191,8892199941622327484576),(1192,23576710133423741717233668),(1193,3407966),(1194,132505648308384),(1195,169328482099236),(1196,139104396026044),(1197,846821111985211681396432756872),(1198,15385724100684064145461),(1199,846777897163399315),(1200,77078356138407532338520233),(1201,9408924974860010389679),(1202,139104999710901),(1203,576527276448325668),(1204,9372026978707803414633),(1205,139104999612573),(1206,1139514071697440930),(1207,833250047327371304),(1208,76468690584676307749478425),(1209,8523301086745796616327),(1210,3416373),(1211,136905707921561),(1212,2793781),(1213,69821068976153),(1214,76471679389625041353441425),(1216,468429893160960036),(1217,8855464059666629992472),(1218,316946805937996533502375698464),(1219,140204444549304),(1220,1121531562716209321),(1221,810736453880905780),(1222,1044936279962443912),(1223,16980082797),(1224,1080989263015518262),(1225,9371972920119112179817),(1226,58337607564905675761123487),(1228,8590925892),(1229,9150665995397530320961),(1230,140204444418232),(1231,1148536666195222681),(1233,8892402627796627202245),(1234,9335137996364538290345),(1235,169878707691573),(1236,34088551882788),(1237,65289410566464070132859025),(1238,1121498015665127448),(1239,11437553318590417354790),(1240,900803498021822473),(1241,1044961022798503973),(1242,1139516821281816738),(1243,1139514621721690274),(1244,1144046255405473857),(1245,3837337142482669436936),(1246,9335097462319832735940),(1247,9335097462319832735908),(1249,89464680070542517336350758),(1250,69822679760927),(1251,32038969469258819814367257),(1252,8412616104406569263134),(1253,1085498367650955437),(1255,101716705206406),(1256,1148555905367113890),(1257,186923755470921),(1258,626472017708684324441637224610),(1259,1121523316176773159),(1260,125357747904566),(1261,2843688057486149351040214736388636758731071636),(1262,1080989261941514281),(1263,869298644079460514),(1264,51681945788441),(1266,3481929),(1268,9335097462319832473764),(1269,22884327432),(1270,4563664921),(1272,31433842382078812738494472),(1274,34154847844943360432537625),(1275,6174277657),(1276,9224480046622621188243),(1277,89464679944432381115809817),(1279,1396151622304055327),(1280,1148557009711120574),(1281,70377267453983),(1282,112163609419941),(1286,76473745600617077198487733),(1287,1080989268317249641),(1288,14899871777),(1289,136904768807128),(1291,89464679944441726964645896),(1293,1121523316177813670),(1294,22817841225),(1296,770140),(1297,139100838412342),(1298,76473782548131927001776290),(1299,1148555360443285663),(1301,1026930674324283446),(1302,468414498119122952),(1304,1531349229711728692),(1305,14093884489946221756467),(1307,42374274409554355372751187503551291542),(1309,1035937876733272169),(1310,1139548160853319868),(1311,9076843046387410083975),(1312,1085473625552068770),(1316,1139529466739392672),(1317,1085498367650898096),(1318,1085498367449571504),(1319,9408911461862038323366),(1320,99135754491495030840434705),(1321,1080989263015518249),(1322,1148524020469465247),(1323,8449437547608159715461),(1324,6778765385),(1325,16980566204),(1326,1085489570483740817),(1329,1135039057156775977),(1330,1144052852475240513),(1333,1139548157497426082),(1334,4722911454162846089248),(1335,77078097884006443725979810),(1336,11438129878859730870327),(1337,1135039056150732865),(1338,1080973869852729385),(1339,76473450484245340299215005),(1340,981897982156251301),(1341,1144052859924390009),(1342,68915708450501035595899028),(1343,1135039055613730917),(1344,1135039062794510441),(1345,1080990362527146085),(1346,140203907547343),(1347,900806791725064255),(1348,8412616116501197168692),(1349,1135032463845695593),(1350,71636529450430094686429320),(1352,3416132),(1353,1148557009710989502),(1354,111229994015636605253779504),(1357,16980082875),(1358,981897982156210240),(1359,12101519019901194674201),(1360,1396146124410396679),(1361,71939646596761015184359593),(1362,3088665),(1363,9408924972660920287408),(1364,4706024168036775800163521241841817),(1365,89618654298212),(1367,1139516820744863892),(1372,1139543210634780829),(1375,27716837426),(1376,1603340298196131908),(1378,1148557009711145167),(1381,8892199942722308792465),(1382,14094388902450336088115),(1385,8892371076208741654664),(1388,911162558709718157057434591273),(1390,103366442524835),(1391,38690311993429820636045360),(1392,846779546430898324),(1393,74357498236005667501834374),(1394,77078245493997728710770894),(1396,140204444549336),(1397,1144046262788169902),(1398,574473697957081921931403395206),(1399,27918336121),(1401,999917878425231520),(1402,972891332455694495),(1403,139105000104165),(1404,9224480046622554079378),(1405,188030985175110),(1408,8892375604549595537584),(1409,140204444156057),(1411,8855464068462723014696),(1415,8892375604550803300525),(1416,8855193826645483528232),(1417,136904768807096),(1418,1062977070912282788),(1420,1121526065091354820),(1421,136904701681848),(1422,1085497268139270320),(1426,22817792091),(1427,8590925894),(1428,576527276918104117),(1432,67),(1434,122060287500441),(1435,153935990202393),(1437,77078356138423475055640735),(1439,3088454),(1440,17614197995915266153719024705901805612),(1442,132506050625681),(1443,74357719601440902302261449),(1444,9408884439714182586569),(1445,8449455562006065258644),(1446,1148555360108077278),(1448,139104060186781),(1450,9150670550126596169880),(1455,8855252377839759532060),(1457,292764215905869849),(1458,65288930955623952536486021),(1459,1148557009911931039),(1461,1148554810352140489),(1462,136904701575369),(1464,136905372786904),(1465,136904701681880),(1466,122059750908061),(1467,9335137996365948010660),(1468,70126147164359930502480004),(1470,122060287484057),(1471,16980590653),(1472,122060287500445),(1473,71335183677961894706487477),(1474,8892402627796626907281),(1475,70124818773587398310961287),(1476,314468810017930061361778638892),(1477,1878068121399910453),(1479,122059750629529),(1481,8892393620597372231855),(1482,140204713058533),(1485,1139543212245352635),(1486,96718751587136349269319728),(1487,140202431103130),(1491,1396185707835744309),(1493,911162558709727164256689332265),(1497,11437260579116140503049),(1499,77078355922229801415622809),(1500,626466575771410443310965522592),(1502,9335174030110768922792),(1504,4722659250933036425233),(1507,8449455565305607004329),(1510,9408911461862038323398),(1511,1035953266741813289),(1512,9408924972660920205478),(1514,1117025213638508696),(1515,584377824689863841435209760933),(1516,9150490359409638965264),(1518,1080990362527146057),(1520,76471679362599595768299680),(1521,9408699767386824523935),(1522,76473413554704755757129876),(1524,1387164214124494853),(1525,139102919237789),(1526,51681207705653),(1527,69827109068831),(1529,6308495385),(1531,9335137994715271078064),(1533,8892123361184792559752),(1534,118760745992337),(1535,139104395632813),(1538,9371702663459204046949),(1539,98966516703367),(1540,311992929939422357805041467422),(1544,1148555360443310239),(1546,1261043631872221192),(1549,1121523862913138742),(1550,126455984930844),(1551,16712130686),(1552,9335137999664684048585),(1554,9408843900169233825816),(1555,115457138711704186097508407),(1556,9335137996365947805872),(1557,1387164214124494889),(1560,65289410719601851297374341),(1562,188025011822665),(1563,51681408835609),(1564,864795044384989340),(1565,1387144422915194909),(1566,1135012667871666289),(1568,1040457421158686884),(1569,262470492037476336092599304198),(1570,7969822190145161552008),(1571,1261024939771830280),(1577,2801863),(1579,13355712633),(1580,22952271963),(1582,1085498367919587473),(1585,169335864131637),(1587,2292182188181463838263381710028846),(1588,136904701575352),(1591,13134550210374361489413),(1593,1032553218662287141958863921200),(1594,99135754491495030840434713),(1596,13221494905),(1598,1117014764117229713),(1599,14905446628856040955950),(1604,170435509993527),(1605,32039965719552235623956508),(1606,1085478024403820697),(1607,8892371085556134215816),(1608,77078356178969069197443234),(1609,9408979015306088480792),(1613,8892375589155761586312),(1614,122059750629533),(1615,9335137994714465509540),(1616,84633699748613197855776793),(1619,32039854985043498058178566),(1623,12618906069084391374855),(1624,71286788699943491351484463385342705689),(1625,262471399174571912032764338182),(1626,2878016373705731522564),(1628,1148557009375518879),(1629,1148557004878659741),(1630,13909322449425078222873),(1631,9408843893572164059160),(1638,1139516820744962201),(1639,1387144422915153961),(1640,123315119627687931564097602),(1643,1148550411634647238),(1644,1040457421158785193),(1647,132504641314969),(1649,32039854962522750940889106),(1650,103367068692158524131131410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc1a1855f1639 0x29e422185ac84a7 0x136c2f78a410746 0xddc3b3427389ba) (w 0x7a40d6427b9076 0x3c4046829b04f6 0x1dae27b8a4a8e17 0x21de43481810fdd)) (q (w 0x205a440c1730701 0x6243ff850116ee 0x1daa441c4f70306 0x2c1a3b5ca410af2) (w 0x17bc2fe490d94a6 0x23d457a8729126b 0x21bc0c084730fea 0x2bd449a8794927b))) (q (q (w 0x604239894d11ea 0x24d649e85071276 0x24d249dca751075 0x5cc49e493582e6) (w 0xc8c4828832927b 0x1d8c0b986af06f6 0x24f431285070bae 0x1c2c49d81ad126a)) (q (w 0x1f6249ac0f1011a 0xa8249ec7c90a0e 0x21bc23982870ede 0x137a4a6c1730edf) (w 0x1d8c1c8864718c6 0x18942eb899912ff 0x24ec49a82ed129a 0x13dc385890d097e)))) (q (q (q (w 0x1c2e0d6808d01e2 0x24d6167827d1101 0x250449980091051 0x13dc042898d0376) (w 0x11cc2104009859e 0xa6c00481810cf6 0x13dc042898d0376 0x219a004c173059e)) (q (w 0x204c0dd87ed0302 0x6b438582cf0012 0x252c0f8442181e2 0x16fc13941f1931a) (w 0x9ce2ab8a3d1736 0x9cc1818a411639 0x2f3c28388c90aae 0x19ee40d84f7107e))) (q (q (w 0x1fc4385c18110d5 0x22b433d82cf0376 0x23407884211036 0x30144624421835a) (w 0x220c13985651267 0x23924a0c4f704f6 0x2474424494d923a 0x23924a6c94d0a0e)) (q (w 0x2aaa4cbc8490a0e 0x25324d0c7ff0a0e 0x155c46249419282 0x21242bc85010b4e) (w 0x220c5208565136a 0x1a224a6c30309ee 0x20744da86898b06 0x24344cb84c11342))))) (q (q (q (q (w 0x23924a0c941129a 0x121a4a6c2cf176e 0xb3c0dd86fd02e6 0xb3c5db46fd810a) (w 0x268437e88b69343 0x2144c646fd8536 0x160c276498d9026 0xb3c4c686fc9383)) (q (w 0x1bf614d84f71282 0xc0c4da8a4112c5 0x141c4648557147a 0x17b440d84f7179e) (w 0x258c4d0883e92c7 0x108437e88cf1036 0x6b604680f1035a 0x1eac13985010f6d))) (q (q (w 0x108644184f70f6a 0xb1448b850110a9 0x215428088308dfb 0x245c0b98bb8922f) (w 0x1a5c42946fd8dfa 0x155c13984dd09b6 0x220c21086fd097e 0x6b404680f109ee)) (q (w 0x1eac28387be8843 0x216c28388308dfb 0xb140b9824c939b 0x1bf44e682c515ba) (w 0x6b404680f10842 0x29042bc85a6849b 0x27344da84218aae 0xc0c1878803122e)))) (q (q (q (w 0x23407884f7049a 0x262c1c0424d835a 0x278e13e87ad059e 0x15e410485f112c9) (w 0x279e2288725134a 0x278c666827d0f6a 0x9f40d680f109ee 0xb3c3a349e3849a)) (q (w 0x9f44f189ef8f52 0x278e12680f109ee 0x2144c58473090d 0x1eb442982cf0376) (w 0x252c2a381ea890f 0x12fc40a81a507da 0x262c11b89829317 0x71c27b848708ce))) (q (q (w 0x1ea4167898c88cf 0x2344f18466890f 0x13dc1268487035a 0x2140f8446781e2) (w 0x151c3d68853059e 0x119c1898303061e 0x6b407884f7049a 0x141c13988c8849b)) (q (w 0x119e40d84f7179e 0xc3c2338237107d 0x206c4568857058a 0x234078824d0f72) (w 0x140446241ad835a 0x159445b884904e6 0x258c41f424d89ee 0xc3c34b4487919e)))))) (q (q (q (q (q (w 0x155c1bb84dd09b6 0x28ec421883d097e 0xf4426d437789ee 0x12fc0558557034e) (w 0x1edc167888087a3 0x1a5e27b827d07a2 0x6ec3fa818110dd 0x1a5c3df8823059e)) (q (w 0x1edc16182368d2f 0x9f41e889ef10aa 0x208c161898a846f 0x1a5c11b885b141e) (w 0xf444c9423789ee 0x1efa34bc4f70aca 0x8dc5558697129a 0x2f7449a87b8846f))) (q (q (w 0x141427f8377046e 0xee211bc3bd0a16 0x155c21187b7170e 0x15e42d585a71546) (w 0x151c13e89ef136a 0x2532440c3030626 0x6ec3fa886f0302 0x1efc411885b059e)) (q (w 0x233a440c30f1102 0x1fc42d3857d0e16 0xb3c0dd89b50aae 0x206c45c885704fa) (w 0xc3c4408bdd0f72 0x141427f8377046e 0x13dc0d683bd0a16 0x2322046c08d01e2)))) (q (q (q (w 0x3102078c83f0a0e 0x7c20d6c3a5034e 0x9cc46841bb8a8e 0x207c28085071176) (w 0x2442c423789ee 0x22ec4d0898b11ba 0xb3c49a88d109f2 0x1eec40f82371082)) (q (w 0x235400284f7118e 0x2604688af002e 0x234452085791499 0x210428085071176) (w 0x2140dd470b903e 0x108446841bb859e 0x210428085071176 0xc4c18189b50376))) (q (q (w 0x1eec40f88af0012 0x235400284f7118e 0xf42004c017011a 0x210446888bb1102) (w 0xef4285850509fe 0x231c00284f70012 0x2600b808d11aa 0x1ffc42182731079)) (q (w 0x9cc3f7408d9076 0x30a441e41bb8fda 0x25ec49144219076 0x1c12440c16f0fb6) (w 0x1c164ba872f131e 0xa6c16dc1c705b5 0x24d600480dd002e 0xdec19189c710e1))))) (q (q (q (q (w 0x253644f88d51102 0xdea4b1c51b0ac9 0x241443845d58baa 0x1aa432c85d50646) (w 0x258c47088d70e0a 0x253447483731182 0x22cc4138009126a 0xbea2eac0171196)) (q (w 0xc8c152493591aa 0x25365f986930282 0x209c4388287126a 0x21140048017131f) (w 0x25aa2eac0170baa 0x6be28d8ab9035e 0x18c2f5848f17a9 0x1fdc49181630f3a))) (q (q (w 0x146c0d787db12f6 0x5c004882701ba 0x26860da8c4282c7 0x119423781d70736) (w 0x197449c88f30d0e 0x125424886590cae 0x1e7403185eb01c6 0x23541be897d049e)) (q (w 0x248a4bec827113e 0x278e0a08bf30932 0x16cc3578bb3099d 0x1924349870f0e5a) (w 0x12d4247846d0bd6 0x33c06388a10f7a 0x2fac5a8854d17ca 0x2a32067c4c110e2)))) (q (q (q (w 0x13c3ce860108a6 0x1cb65f985eb029a 0x3740318c7d0f39 0x11bc24589a08f7b) (w 0x1a9c4798463057e 0x38c32c86571272 0x123c24a84910f7a 0x25ec3fb83430e5a)) (q (w 0xc8c1ba80cf0fb6 0x23540b189e312fa 0x232c4598827113e 0x5c2ea885d10e2) (w 0xecc27740cf8012 0x25b43b48637047e 0x209c5f58b510ac6 0x1a543ce43758a2a))) (q (q (w 0x1f6c4138bf3029a 0x17bc22087688c6f 0x123c4b28745096a 0x14541be83750c6e) (w 0x15437c822a8c6f 0x96c324828f00ba 0xd0c3fb8499138a 0x12fc0d489e30c6e)) (q (w 0x227c00488c10a2a 0x5c43888b3104e 0x33c46b88e084b7 0x22cc12d84c102c6) (w 0x5c2ea885d1196 0x5c4f18bb8819f 0x278c1bd41638012 0x1f6a12dc009002e))))))) (q (q (q (q (q (q (w 0x278c4bd838106ea 0x6a412d83430fee 0x240b18515097e 0x22cc0678017104e) (w 0x5c2ea885d1196 0x175442e8091038e 0x6bc10540cf802e 0x92c291895f11de)) (q (w 0x1443ce41638586 0x2f840ba81411246 0x5c41388d50012 0x58c3ed81af8586) (w 0x24400b88710c06 0x175442e80cf108a 0x24600b88cb1166 0x33e06e830f05b5))) (q (q (w 0x19644ba88f110e1 0x9e4031814d01ce 0x1fdc1a180cf06fe 0xc4c176888112f6) (w 0xc543ed88270606 0x5c048830f10ba 0xd1434440cf8012 0xa720a6c9b50626)) (q (w 0x227c43889350d92 0x21140b1c8d500f2 0x21740a688e9019e 0x2404882ed061e) (w 0x24600b88cb104e 0xeda067c52704e5 0x2fda105c8d505f6 0xbb40b1425b88a2)))) (q (q (q (w 0x5c187885d0012 0x82e105887082c7 0x219c43780cf10d1 0x9ec53a4273900e) (w 0x24aa13cc1c7115a 0x208a13dc3850706 0xa3e28381c71106 0x214c42d80cf122d)) (q (w 0xb6e1478507038e 0x1f4c557816f14f9 0x9ca17dc501038e 0x1abc49c822b02ae) (w 0x1c1c02e805503a2 0x140423685eb0e1e 0x15613d80050a0e 0xbec3e880cf1279))) (q (q (w 0x17614781c7044e 0x746598834104e5 0x6ec113c16717a9 0x9ee27b80dd0457) (w 0xa6c13c823703a1 0x74600285070a02 0x15424c848f04f5 0x8de0028501051e)) (q (w 0xaac25a83d709bd 0x59c3ec805d1702 0x12fc27b81a9085a 0x14042838467117e) (w 0x8f44b6405d851e 0x3042428964847b 0x45411e813b027a 0x59c1a1837d00ba))))) (q (q (q (q (w 0x22fc3fa84bf0352 0x13dc06e8467046e 0x12640e882db091e 0x1404283828f00aa) (w 0xd0c029405d800a 0x12fc0d48b9b02ce 0x22b43b38a750fda 0x126402e828f09ee)) (q (w 0x140e882db00aa 0x173c40e8a9280a7 0x93447288bf00bb 0x1542478053090e) (w 0xa3c2838501038e 0x1dac42d4053800a 0x2504243405590ae 0x226c14e886e8183))) (q (q (w 0xbb433d870b0ed6 0x15400289b50606 0xc0c18789b504f2 0x1404283828f00a6) (w 0x1e52029c005038e 0x1b2441940558aba 0x14c00284f7011a 0xa8c566872483a3)) (q (w 0xdf423283230992 0x50432389390ef2 0x2fcc38787070df6 0x8de002827d08da) (w 0xdf422889a50685 0x8f613e822f0fce 0x130436482371455 0x5041be4237800a)))) (q (q (q (w 0x9cc0c08bf304a6 0x9f400284f7019e 0x22b41e888aa84a7 0x1427b823704a6) (w 0x34008871a846f 0x8dc0e84253802a 0x21bc143894c83a3 0x74602981d11086)) (q (w 0xdf41918a330d25 0x1bec3bc8bf30282 0x1c942b6884b08da 0x20c4429885b04fa) (w 0x1520e8c05303a2 0x259430083b30bde 0x11940278391191e 0x1c1c330893901c6))) (q (q (w 0x20ec41f846d0e1e 0x253a02ac05303a2 0x74402a82378de2 0x1f64028886e80ab) (w 0x5bc0a087f50f36 0xb0c5f0820302ea 0x74402a88d11086 0x13c2f5405180a6)) (q (w 0x1ffc411827d03da 0x13dc0288183030a 0x1a92028c053000a 0x262c4c840558c4a) (w 0x20cc16184f710d6 0x14602a805082eb 0x1563ff824d090d 0x74642b856510c1)))))) (q (q (q (q (q (w 0x21d4433896310d5 0x13dc0e886c9049b 0x33c45b41d1800a 0x50435940cf918a) (w 0x21541438bf30d26 0x33c2f68a3d04e6 0x74611b827d03a2 0x200c40386c9102d)) (q (w 0x1d1c2f682c3147a 0x15413e81d1105e 0x216a0e8c00509ee 0x17b443783b7124e) (w 0x23c20e8c1d111ca 0x218211bc9570fd6 0x1b3433b8237123a 0x119400e84030742))) (q (q (w 0x191c49c85eb1442 0x13e4236870f0e0e 0x9ce511800503a2 0x233a13cc9271091) (w 0xb0c27b89691316 0x164413c827b924e 0x7460e88273000a 0x744139c91d105d)) (q (w 0x1bb2028c05300a2 0x24144d486a9098a 0x74614386070c0a 0x9e64b384c91331) (w 0x1f920e8c00503a2 0x126406e81d1044e 0x219a113c051091e 0x89c11ec833047a)))) (q (q (q (w 0x1264029800509ee 0x59c25a422780a2 0xaae41d87e308a2 0x1a9c311853912a1) (w 0xc8c32b84c3073e 0xde407089ed11fe 0x9f44a782c30282 0x12642478b310556)) (q (w 0x89c11e8005092a 0x1427b80dd0456 0x14424c848f00a6 0xe743378236844f) (w 0x181c5a086531332 0x2414107833d066e 0xa7414480af12ae 0x21bc161885b03a2))) (q (q (w 0x210c44d87f50406 0x1264029822711a2 0x80e0288491092a 0x150c113cb8b10b1) (w 0x24e44798cb10a8a 0x1d5c3b086af0cc2 0x2cc42eb87630eb2 0xfb41a182a48457)) (q (w 0x26443f3822f097e 0x8ac41984f710d6 0x1644028849900a6 0x8be1018625000a) (w 0x22ea11bc8410aa1 0xb0c65888c71316 0x198449c88f3046e 0x1d643ab87610d5e))))) (q (q (q (q (w 0x13dc59885d70ec6 0x18941178175000a 0x14101859109f2 0x744403417580a6) (w 0xe4431289988407 0x80c40b84df03c2 0x60c00284f71006 0xb0c56e42038312)) (q (w 0x5d43ff8203045f 0x120bac05100a6 0x2404881750182 0x26944ca40c1802e) (w 0x22dc3fd845102ce 0x29543f8423784fa 0x8de13e82370aca 0x21e45ea839b0e11))) (q (q (w 0x2cc424780dd11ba 0x1e6a11bc237123a 0x23e40a0814718fa 0x2a4c60883230fea) (w 0x2a0c47685ed0b9e 0x18b43be823711ca 0x14c27b80dd0456 0x240ba8051091e)) (q (w 0x13e426080c1002e 0x264211bc091000a 0x142608237049a 0x5c004809102ea) (w 0x100c09589ec846f 0x103c057868f120a 0x22ec42a84970926 0x29543bd8a3d0376)))) (q (q (q (w 0x33c13e862d0bda 0x5d400284f70b22 0x8ac59882370182 0x24400b805300a2) (w 0x19f448241bb8012 0xa24057829d12ae 0x237211ec2871662 0x17646388bb00ba)) (q (w 0x310211ec23d0695 0x24140c5812b0e6e 0x21844b488cf12ae 0x2bc11e891d000a) (w 0x24247805d0512 0x1440dd805d9662 0x5c004809102ea 0x5d451182370182))) (q (q (w 0x9cc00b80090122 0x5c004809102ea 0x130402a890c8183 0x22dc4f388ce80ab) (w 0x4ae161827d12c2 0x13dc095892711c9 0x1427c8055000a 0x207440480f080ab)) (q (w 0x23441e85ed0b22 0x33a046c4f71092 0x23413d82c312c2 0x156247800500aa) (w 0x30402a822f0ffd 0x244029805102ea 0x20fa028c0170012 0x130441d890d0ed6)))))))) (q (q (q (q (q (q (q (w 0x2362bc872480ab 0x1b24060c85310ae 0x23443540cf800a 0x1304067808d9456) (w 0x1b244c840cf800a 0x130427c80cf10b6 0x74406040cf800a 0x23600284c1011a)) (q (w 0x23442d81d11321 0x13e402a894b019e 0x108202ac0050982 0x191c631408d9482) (w 0x175c25f897e8183 0x210c312883f1332 0x13dc418883d011a 0x96c433408d800a))) (q (q (w 0x22ec14e8854819f 0x96c456412b9662 0x4ac2ab85a70af2 0x21a20bac00509ee) (w 0xa72067c175019e 0x5d6312885b11a2 0xe443b180c11881 0x18944cc85d70183)) (q (w 0x21a4425886b10de 0x8ac59881748377 0x2344a580cf0376 0xc0c17689b500aa) (w 0x1b244034055861e 0xa74403408d800a 0x1ffc4018203011a 0x14c02a880f103e)))) (q (q (q (w 0x32c202ac30f05da 0x23cc55f865f0e02 0x23c434d86a30d4e 0x53442b408d850e) (w 0xc3c598808d10c2 0x96c45b40cf85da 0x21d40a6886a82eb 0x14402a8053019e)) (q (w 0x15600b80090122 0x203c401808d100d 0x144176830f00aa 0x244004801700a6) (w 0x14e28181b680a3 0x14c02ac2b710e1 0x217444f88d500a2 0x263a048c009002e))) (q (q (w 0x2114004801702c6 0x24600b885d0122 0x17ac1e483c51255 0x150c37640cf800a) (w 0x181448286a9015e 0xa1c11580cf0c0e 0x2cc400284ff0a16 0x169c2bc89b4829b)) (q (w 0x243c13e816387a2 0x200c544885b10ae 0x155c0b141b789ee 0x58e13e886910d6) (w 0x1cf20ddc00509ee 0x60c0c488170936 0x6ec43741838016 0x13dc28583770306))))) (q (q (q (q (w 0xef4002850509fe 0x58e0b1886e8307 0xddc0db814d0305 0x14285850509fe) (w 0x1441de80090122 0x1a41ca86ce8123 0x126449184b2829b 0xef423c89e1091e)) (q (w 0x24028801701ba 0xb0c0d280be8307 0x6bc02c87da817f 0x2fc46084fb11c2) (w 0xef4048830f09ee 0x60c422807900a2 0x5c438801711aa 0x60e35a88ca80b3))) (q (q (w 0x5044f683c111fd 0xddc05f88bf129e 0x1414285830f077a 0x16400284f709fe) (w 0x16602880090122 0x24646083731195 0x6be2f6820b10b9 0x2382048c14d0121)) (q (w 0x1e4161818312c2 0x6bc1878091108a 0x2400b88d511d2 0x109a03cc05900a2) (w 0x2aac067805d0d2e 0x141427f850b06ee 0xef402c8079000a 0x164511800900a2)))) (q (q (q (w 0x236598808c80bb 0x6dc02e82ed02c6 0xddc55584f70012 0x1414285805909fe) (w 0x1e40028051077a 0x23144b088be8013 0x2418782c3017e 0x141427f84f706ee)) (q (w 0x16403c80050a16 0x2a72004c051077a 0x28f42d385ef0aee 0x136c10e82150816) (w 0x155c25f84dd11b6 0x141c43e888510fe 0x14627b81c70a02 0x255202cc2790009))) (q (q (w 0x1ec443d866702c2 0x2442681810fd2 0x266419d896680bb 0x189443e887f00f3) (w 0x213402e888509f2 0x221c0028051106a 0x96a02ec009002e 0x24643e8b9b0262)) (q (w 0x176004805d10c5 0x2fe00281d10d91 0x218a067c3b30a95 0x5c443884d017e) (w 0x202c04880bf8012 0x21ec0028051106a 0x2460048017110e 0x2214312822b10c5)))))) (q (q (q (q (q (w 0x14028805d0122 0x1760048017110e 0x221443e83d110fd 0x1741de850509fe) (w 0x14028883509ee 0x1760048017110e 0x2a44048c4c9054d 0x58e38787070c8e)) (q (w 0x2bda0c1c27f0b59 0x202c12d81310be2 0x30443f41af8012 0x221431285d71332) (w 0x21ec05f887d035e 0x140288835109a 0xbb40048017110e 0x29dc3b9405d80ba))) (q (q (w 0x136c0d383a7080e 0x21fc2ab84bf0156 0x141427f888510fa 0x20d427b880b077a) (w 0x2fb443140ab80a2 0x2d34386848f0646 0x17444585ed109a 0x5c44380050156)) (q (w 0x2fe004887f0012 0x173c10485471381 0x6be1d189bc8183 0xa5c2e4845b153a) (w 0x1c841f68b490182 0x17842e784bf035a 0x221427c887d10fe 0x17444585ed017e)))) (q (q (q (w 0x14441a80ab10f6 0x221c00284f71016 0x50a028c0170012 0x15742d6405d8886) (w 0x4c402e8a9d0896 0x17f440585ef0be2 0x13dc280883510fe 0x221c00284ff10f6)) (q (w 0x1c92055c009002e 0x26dc05fc57904d6 0x20d4028880b0156 0x21fc27f887b0a02) (w 0x2400b8887000a 0x15e422185a48157 0x2e6c2f78209153a 0x50e2ab880b147a))) (q (q (w 0x16942d383d30271 0xe8c0a189b70af2 0x21fc25f81a909b6 0x13dc405850b10f6) (w 0x12fc43f41398aae 0x4e441a81a509ba 0x13dc055887d0aae 0x5c0048887000a)) (q (w 0x161427640ab80a2 0x17c454e82090a8e 0x17f440585b70bde 0x12fc0d289bf13d2) (w 0x24e43128aee8273 0xc1c06084651116 0x19944f483910272 0x21f443f81a5097e))))) (q (q (q (q (w 0x221428384f9106a 0x13dc40580510156 0x5c0048887000a 0x5e03a80da8013) (w 0x7bc028c2d71625 0x11a41d583d88157 0x1c1412787070b5a 0x51419982f70d3e)) (q (w 0x11443fb87db0932 0x1f042f3819319be 0x2448d8a1310ba 0x2ae05581e681b7) (w 0x36e004835b01b6 0x16b209cc5cd0a3d 0x11a412783ab07b2 0xccc17b81630d3e))) (q (q (w 0x1fdc3ed8499028a 0x246c2f3845119be 0x4e442e87c10326 0xd6c05580db0012) (w 0x1e0443840ab8012 0x4e446a885d01b7 0x15dc39341438012 0x50c05541638aea)) (q (w 0xd6c06e82d68157 0x2c4c509891b0012 0x22ca055c0ab1166 0x23020a1c5190a36) (w 0x50c05581b78272 0x123c5aa808a8157 0x240c4748ca108d2 0x15fc23287f70722)))) (q (q (q (w 0x1a8c479865f0e02 0x50c06e82a70d36 0x22e0c9800911aa 0x6ee2af82170b4d) (w 0x123c1918bed10e1 0x7462f68b4d0e1a 0x1e74053808117f5 0x1a7c127825f00ba)) (q (w 0x1f6c61c8333028a 0x179c66f86e70fee 0x2174176814306b6 0x22c0e888e90f82) (w 0x2409c885d0326 0x22e05581b705da 0x2c4c509891905ad 0x241ad808b1166))) (q (q (w 0x15dc5a3408b8286 0x2ae11c85a6814f 0xb5a0a1c5311159 0x11c445641b788ea) (w 0x79e23b82d683a3 0x2ba2055c2450155 0x22b4467898703ce 0x50e0a1800906b6)) (q (w 0x1ee40f3c1611009 0xcb40c089c70fe2 0x2cc400488c710d6 0x215c0458143115a) (w 0x22e04588cb0116 0x85426e4143977a 0x1d3446d420391b6 0x149c2ab8959063a))))))) (q (q (q (q (q (q (w 0x179c49b87f68417 0x82c3ed892905ee 0x22cc045800910e2 0x17fa045c14310ba) (w 0x79c3f141438bde 0x212441982d70302 0xd6c4a4847115d2 0x20ec29888310012)) (q (w 0x2f8a045c08b108a 0x6c4277420b869a 0x15341d586da842b 0x16ac2d38bd1086a) (w 0xb94104823b0482 0x15d438684bb0376 0x233a0ddc5191032 0x22a117cae91426))) (q (q (w 0x172c45e423780a6 0x1bcc50988b8847b 0x231415b87b708ea 0x8dc45d8869047a) (w 0x6dc50942379662 0x215c11ec5190206 0x8de004835b046e 0x136c26e840b1409)) (q (w 0x14942ab8a3d0b7e 0x8de5de8236848b 0x241ad823d107d 0x14444654237846e) (w 0x14c4ac88c0847b 0x16fc11e88da849b 0x23042ab831d15ee 0x2174422824d00a6)))) (q (q (q (w 0x2c5211ec08b046e 0x87446582738a22 0xd6c57b85f1063e 0x14c46085570012) (w 0x211411e885d049a 0x1c6a045c08b046e 0x54008874903de 0x64c43441ef801a)) (q (w 0xbb415082a7050e 0x61c0c48af8843b 0x15341a340138026 0x1f643ef84fd128a) (w 0x64c15382ed05ee 0x241211bc7030c8e 0x1a6c54388670d4e 0x247465d821d16ce))) (q (q (w 0x173428f8813116e 0x8f600488cf043b 0x2b9434d848f0c91 0x1ecc17683f1054e) (w 0x87411e85ed123a 0x1eda11ec1930012 0x2b940b5848f186e 0x1ecc3f783f111ea)) (q (w 0x231423885ed0eea 0x2410e823d1156 0x19fc37b843e843b 0x118c1ff80630ade) (w 0x270c0ec85970372 0x7541a3872b15b2 0x1c142a686850e86 0x18a427e82610c02))))) (q (q (q (q (w 0x65a0dcc1930012 0xc5c3808463043e 0xbb415386a10d46 0x13f4130826d0372) (w 0x65e0c980090c52 0xa1c4a387710545 0x12cc43385e5091e 0x246c3da816b083a)) (q (w 0x22ac3148193032e 0x147c457888d1162 0x180c08a80090b9a 0x22540cb41b9843a) (w 0x17bc3464197918e 0x5ac20e88f5084a 0x22b40e881970f72 0x87430181151192))) (q (q (w 0x23d424f86ea832f 0x21dc0ad8b8115ea 0x6e40cb88ab08e2 0x10520cbc08b043a) (w 0x16cc234859903ea 0x123c2b687ed006e 0x289c4e181d9099e 0x1cc418b89111402)) (q (w 0x1a8c53588f30d0e 0x30e42a6869b0d42 0x17f42fc82a7073e 0x8dc2f682f708ca) (w 0x1f4413084fd0326 0x223445888ab116e 0xd6c2e6851f1026 0x162c50040378012)))) (q (q (q (w 0x29ac51387f08373 0x233c43585ed126e 0xbb461c8c1f1036 0x2401b835b084e) (w 0x113c24f81ee806f 0x1e4c21284b30972 0x5140a8891b0fda 0xbdc4c28141029e)) (q (w 0x22c445587d10c52 0x1e5a0f7c5cd0a3e 0x5040a884b908a6 0x22b40e882f7130a) (w 0x2446486290faa 0x65c01b81ef1172 0x20fa01bc0090116 0xdc0cbc83b0272))) (q (q (w 0x6cc31d8c7e806f 0xae439c8caf06d2 0x1a9c47986870d72 0xa8c34d86a112ea) (w 0x64c14380b7065a 0x7be324869a816f 0x920fac5cb11a5 0xd3c65d40258be2)) (q (w 0x22dc3f687d11222 0x123c5b188211026 0xd6c428892905ae 0x21d210ec0dd0012) (w 0x7d610e886703ea 0x22b210ec52b045d 0x87445b8ae90a26 0x7d601b81f51236)))))) (q (q (q (q (q (w 0x208210ec5630bf1 0x241ad821f85ae 0xadc433422f81ba 0x130411788af111a) (w 0x8de2db8b7e845f 0x44a11ec6d712a5 0xa82089c86b050e 0x44c11e828b03de)) (q (w 0x14ac2ed8a13046e 0x1fd2089c4c11662 0x1f9a0f7c76f02c2 0x9843148adf166a) (w 0x44c247849903de 0x176c2f182d7046e 0x44e004835b0a56 0x219c48f862f0011))) (q (q (w 0x44c45788b10c52 0x241178b311236 0x22c01b81f50982 0x2bd40c887948227) (w 0x20cc0c087e302c2 0x87c2db85bb0e8a 0x20ec295847111a6 0xdc004835b0226)) (q (w 0x127c394403783ea 0x10042aa41138966 0x7be5d585970323 0x2b8a0fac9390e3d) (w 0x4e442b421f8756 0xde01b822f90a6 0x2dcc289847500a1 0xd6c02988c5046f)))) (q (q (q (w 0x24dc434423d8012 0x17f45b382ed0fde 0x93640b85ed1976 0x1fbc5138b6714d5) (w 0x1f4c17b8869126e 0x17340048817049a 0x882126c0530bda 0x61c0058755074e)) (q (w 0x17b410e8cbb0a26 0x144c25f84e50b06 0xd6c11b824c8017 0x29aa110c23d0012) (w 0x94300423d902e 0x233a012c58d0bfa 0x123c61b424d8442 0x2d9c57287b70fde))) (q (q (w 0x2ba465d83f108ea 0x2429d88170f66 0x2144403426d8bda 0x1fc213cc0090f52) (w 0x32ec5b387b9186e 0xa6213cc00904f2 0x135c24e8015071a 0x2ba43ba842506a2)) (q (w 0x17e42e5847502d6 0x17b410e85fd0612 0xfd40098cba84f7 0x1ddc4888ae50492) (w 0x9b413d8279091e 0x172c2f683bd06b6 0x21aa009c00900a6 0x186c0dc426d90a2))))) (q (q (q (q (w 0x6e440d8a6a8373 0x21aa0dcc5cb0bda 0x1f543f882f7126e 0x4c00481b916ce) (w 0x20ca009c221049a 0x2d9c17687e3126e 0x17b43ff8cbb0bfa 0x1f2449488328373)) (q (w 0x93600481b90443 0x20cc41e82870c89 0x9343d5847516e6 0x240dc87c905ee) (w 0x4e0098849107e 0x191c18b8ccf03dd 0x6e613087030dfe 0x22443db82b710d1))) (q (q (w 0x1420f7c0531176 0xd6c0f780518a26 0x190a0f7c0090026 0x123c38b424d8c52) (w 0x2dcc2598869117e 0x4c0f7847502d6 0x30ea0f7c00900a6 0x21a4143832d124a)) (q (w 0x22fc17b82610c52 0xd6c0f782370fa6 0x7be00480530026 0x125424881b90e3d) (w 0x8de13680088373 0x28b2136c9eb0e3d 0x124413683850706 0x4540348237092a)))) (q (q (q (w 0x23243dc8509118e 0x18a4317886a846f 0x5ac259848f1192 0x8de004823708ea) (w 0x1f5443582871875 0xbdc196892484f3 0x18a43ea886b04f2 0x7bc11b88c904c2)) (q (w 0x1b620f7c0130012 0x8de1d684370836 0x2ec23684810209 0x4fc63f86630c76) (w 0x180403b854d17d2 0x191c479831703aa 0x1bfc49c82ed05de 0x119402b87030df2))) (q (q (w 0xd8431484fb072a 0x14441e40578012 0x21041ad811500ae 0x7bc42187ab106e) (w 0x1eac11080090026 0x20f2028c00903de 0x2dcc41984f7012e 0x14406e84751426)) (q (w 0x7bc4218629106e 0x7bc41f80090026 0xcb424786928027 0x15bc3ae4051850e) (w 0x28c202bc4370836 0x125c63340778982 0xa340d98493031a 0x1db44ff846d0b66))))))))) (q (q (q (q (q (q (q (q (w 0x5c44d688990fca 0x19c3d6878b1606 0x1abc47989e51262 0x1dc38186f90dfe) (w 0xef400484c1072a 0x216c284884f10b2 0x1e441dc409790c2 0x6c42b189111436)) (q (w 0x53c4fa890714d6 0x13943d685810b06 0x144c25f87cb08ea 0x25c42a800b16e6) (w 0x98440183bd10ae 0x17b4418800910b6 0x22c01b801310c2 0x25e4808c148017))) (q (q (w 0x1a4c38385b3070d 0x1b3a05dc39508da 0x2924389410580d2 0xcb43f2836905da) (w 0x11d40b8884b1406 0x19c3c5814d0f5a 0x1c0c37f86c113ca 0x984284839500ee)) (q (w 0x177203bc0090c52 0x21542898b73036e 0x216c004835b00ee 0x1de2e680131062) (w 0x215a08ac499012d 0xdc009800b00ee 0xbb406f400b8116 0x179a009c5ed0bfa)))) (q (q (q (w 0xde46a800901b6 0xdc3fb80130011 0x4e005885d11d2 0x52c48d8bfd0f39) (w 0x1de45981410292 0x98427e80b710e1 0x18a442288d5113e 0x217404588e10026)) (q (w 0x179a05bc00b0012 0x1543e040db81ba 0x4c05b889f11aa 0x36c005885d108a) (w 0x2174009820d0016 0x18a40dc40138016 0x2b7c43840558012 0x2c26588e8816f))) (q (q (w 0x127449b826281b7 0x23c38e87f70942 0x17b44138cbb043a 0x187430d84a881bf) (w 0x17e461c856314d6 0x4fe2f68827123a 0xd6c2e780db01be 0x217442280531182)) (q (w 0x2c47480130012 0x55206dc00b1196 0x10e41b78a5118ea 0x1b044f2866d0726) (w 0x1c0c37f8c7f1712 0x15438f85710c1a 0x18a402b84990922 0x14c17782f505ee))))) (q (q (q (q (w 0x14e00482610a12 0x14c314862f10e1 0x2384004801301b6 0x227c42e88450116) (w 0x18a405b800b11aa 0x24130885d01b6 0x22c00588e1108a 0x14e293809a8027)) (q (w 0x1f3a02ac51b019d 0x6240f0408b82e2 0x29e28d80a68137 0x68a05bc2c30d89) (w 0x142403340cf8592 0x1c6164807080cf 0x1b1a06dcadd033d 0xe1467140df8706))) (q (q (w 0x26616480988297 0x5ea0aac2c303f1 0x174422e415f82be 0x5ee29f8c6682e3) (w 0x28da001c0031151 0x3ac4ad419f894a 0x68e16489da81d7 0xe5a0dbc4730521)) (q (w 0x18a42e341b98706 0x5560b3815483c3 0x68a0afc2cf02bd 0x1a44f8407180e2) (w 0x4e445b41a3829e 0x2fcc2478c9083df 0x7e62f68009029e 0x1ed4106c2cd1605)))) (q (q (q (w 0x25ac40987d103f2 0x17340f785ed0272 0x17b4555841283df 0x88603480e2843b) (w 0x198411089770f89 0x173444784650e06 0x27ea13cc1ef077a 0x152412288e504c2)) (q (w 0xeac50d84eb0362 0x1974479868708de 0xef42e682210cae 0x1f1213dc4bf0a26) (w 0x9e4289827b09d2 0x9e60f785cd0012 0x2d3441181f90fb1 0x17b403485eb091e))) (q (q (w 0x140c0dd891c84f7 0x1ea43db87bf072a 0x17b42e6896b04f6 0x4143d741bb841a) (w 0x8f2082c3bd13b2 0x24e4549871d143a 0x8842f58659091e 0x8f62f685cd00d2)) (q (w 0x12943d2832b0175 0x8f464987b7091e 0x14242f68009020a 0x27ea05dc20d0376) (w 0x23cc343846f13ae 0x41611086570cba 0x98408287a908b1 0x13941668583043a)))))) (q (q (q (q (q (w 0x130428984bf130e 0x7bc00482790176 0x18e44b587c88177 0xb342a941058012) (w 0xe5408281bb8f56 0x250c41e41058bda 0x2ec42487ff020a 0x1ca05dc00b03de)) (q (w 0x53c5f98105891e 0x7444568c1d11a6 0x233c3dc85cb0012 0x28920e8c00b0176) (w 0x8340e841ef869a 0x74600580bb119e 0x17ac40d848f094d 0x8762f685cb00d2))) (q (q (w 0x161a106c20d0f71 0x874106423d894a 0x2ec0e8883f119e 0x4e443340bb8016) (w 0x155c5c18a3c83a3 0x7460e8886a841b 0x12443538539194d 0x2fcc20c839b0cae)) (q (w 0x53c47f863901c2 0x11f4645421d865a 0x22e410e87d484f3 0x16dc4b5827b918e) (w 0x11c400485310bb6 0x18a424786428513 0xcb43f888c91702 0x9ec00483610012)))) (q (q (q (w 0x9ee00484710512 0x53c13086290ca1 0x83419687d51192 0x20842db85b912d6) (w 0x4e413d852b11a6 0x94a106c1d10012 0x56c5f588df0466 0x1024223825284f7)) (q (w 0x190c3c9848f096a 0x9ec45886291782 0xc6c5f5815b0c02 0xd843f6832d0fa2) (w 0x6d4659427b8012 0xafc31c89f70513 0x106432b84910d4e 0x53c47f80e117e6))) (q (q (w 0xcb410688af04f6 0xdb20e8c00903a2 0x127c257420d859a 0x83610687b884f7) (w 0x2ec0e881390a62 0x58457a428b8016 0x180c23884288523 0x83214bc7b9059a)) (q (w 0x4e414582970a56 0x83600580bb03a2 0x1ed445682cd0a41 0x83400580bb03a2) (w 0x836353865a83a3 0x27520cbc1d1032d 0x39c0a787cd0636 0x28b438183ab0cc2))))) (q (q (q (q (w 0x21a44ec8503143a 0x7464038069077a 0x155c12282a904e5 0x40c28c81d10517) (w 0x2443583bd0b9a 0x12d421184ea83a3 0x158c13184a30b0a 0x2fac012815b0c02)) (q (w 0xa5e25f88070636 0x137418b8a9509d9 0x27d40c5865d0362 0x1f340a781a301ce) (w 0x173428984bf052e 0x21ac130850900d2 0x21bc314814d10d2 0x241b081d10fce))) (q (q (w 0x22ec50d88c68347 0x6c423283ab0296 0x287415f873908de 0x124449c86a711e6) (w 0x8842f586590cae 0x2403481a3065a 0x26b43d087ae8347 0x6320e8c1a30536)) (q (w 0x32bc319417b82f6 0x1abc34588f30e72 0x18ca14bc74b0e82 0x1a9c479873903ee) (w 0x2b641e381d90d06 0x137c2a6818b052e 0x984284839109b6 0x165c0c8859c83b3)))) (q (q (q (w 0x46423086ff062e 0x1e641b4836f05f2 0x26040d983e48323 0x16bc2f489af18de) (w 0x31744d842978b62 0x6c40c681d70a9a 0x15b427584ef0976 0xef423486170756)) (q (w 0x23cc381868b0a06 0xa6650e86f91212 0x13542d981cb135d 0x18f41f78401031a) (w 0xe5451683cb00c2 0x279438186af0a06 0x72e50e86ff0e62 0x16fc2a689b70bf5))) (q (q (w 0x13bc278818d0af2 0xafc15d81b10b66 0x124424a81cb0756 0x1c0c35787390a06) (w 0x23cc0fb8009065a 0x1dfa0c6ca1d0df2 0x93c12f85ab08ae 0x63430b82990ada)) (q (w 0x1cc439c81f7052e 0x1bfc35788f31212 0x140c50e87030df2 0x241968b31072a) (w 0x173427487bb0f52 0xa2c3db418d8a32 0x40c28c84e9031a 0x18520c6c3bd0b9a))))))) (q (q (q (q (q (q (w 0xa6600483670282 0x11b42478a5d0f2d 0x1b04479829904be 0xcb450e87030df2) (w 0x178c37982ed0012 0xb340e9847514b6 0x68c0e8818d0f72 0x16cc146817a831b)) (q (w 0x251c2b884910576 0x1ce40fb82970c22 0x1abc47989090e62 0x287438186f90dfe) (w 0x9843148057072a 0x2cc43dd87bf0f6e 0x178a0bdc9dd065a 0x74c23a85cd0a76))) (q (q (w 0xef4004817b059a 0x5ee0c681d10346 0x1dfa0e9c7170011 0x158c36e8749088e) (w 0x56c30084b50a9a 0x26c214cc31b17d6 0xdbc0eb81410166 0x2ca0ebc6c10d16)) (q (w 0x1b8c033877f02ca 0xfc421180a103ae 0x1341dc89cf0386 0x15b427684eb0362) (w 0x76414c87a30322 0x1e940e9848f0922 0x98431480571406 0x6a43dd87bf0a12)))) (q (q (q (w 0x144c25f8b1309d2 0x68c59883bd0b9a 0x63400481d1065a 0x2322033c17b0982) (w 0x1192050c32d049a 0x7dc46381918c66 0x1a9c47989390e72 0xab41b486b70d72)) (q (w 0xcb40508491092a 0x28413088c88143 0xb3423a8a0d05da 0x6340bd80670f72) (w 0x19e0d1800903a2 0x8cc3ca40a19066 0x5043e488df17d6 0x241ca89ed0c72))) (q (q (w 0x5ec145883c82f7 0xb343d583610fc6 0x19c1de80090206 0x158c22387948207) (w 0xc6c5f58601096a 0x286c3538c8882f7 0x23fc07083ab0cae 0x5940bd87c9029e)) (q (w 0x1aec41e848f0f12 0x20dc0f08a1d0c86 0x18a450187e3065a 0x28400481031086) (w 0x20fc03381bb00ce 0x2c05d819700ce 0x19e2998c1a8017 0x2a050c8af01fd))))) (q (q (q (q (w 0xd7443040bb845a 0x14dc050410391ba 0x40c00440a189ee 0x5ee5b38cba8207) (w 0x24a45b187d10fda 0x2ba423888531026 0x63600480a10206 0x6343e285cb02e1)) (q (w 0x2ee05d800b05aa 0x261c0b8c11f116d 0x2400580a10176 0x636197800a8177) (w 0x1abc2a285430ddd 0xa1c4288905066a 0x8bc0cbcb31065a 0x246c1b141a38012))) (q (q (w 0x6340d180090142 0x5c205dc00b0176 0x28405d83490596 0x8a20b8c00b0012) (w 0x23fc5f989f70832 0x47a0d1c14f0c72 0x68c3e8411f8596 0x9d43d385b712d6)) (q (w 0x71c08f88af1312 0xcb459882cb0142 0x246c2f1411f8012 0xb2c0c68171023e) (w 0x2c00480a10176 0xf3c1f38c368143 0x150c22f40bb8012 0x3fa08fc0ff0a7e)))) (q (q (q (w 0x11bc1e281719582 0x1be437f88f30e62 0x6361ca8a1d0d9e 0x4ae46284cb0255) (w 0x68e5988b7f09c5 0x29ac0a784c71221 0x12fc19c8cbb0f96 0x17b40d1880310ae)) (q (w 0x240c6812b0206 0x5ec3eb412b8176 0x21645b189290fe6 0x2ec081812b103e) (w 0xb543d740bb8012 0x239427d80fe8207 0x13dc0b8412b91ba 0x1cc4095898702e3))) (q (q (w 0x241ca8a1d0dfe 0x5ee45d80fe8257 0x172c4c3871909ee 0x40c033812b10ea) (w 0xea43d640678012 0x261c25b412b8012 0x2ec033812b05aa 0x5c4033c00b0142)) (q (w 0xe5450e86ff0e62 0x2ee050800b0012 0x19c27b852d02f5 0x19e00580090176) (w 0x1960a9806501cd 0x1943c681651689 0x21bc3f38971091e 0x3fc27d83611096)))))) (q (q (q (q (q (w 0x287438186610012 0x1e3422b81828177 0x25742ab865900ca 0x12b409e412b877a) (w 0x28fc025824907f2 0x27c01e8a1b09da 0x59425f85cd037a 0xcc412e802c807b)) (q (w 0x39c1b5837100be 0x943e6814f05ee 0x754032878d007a 0x24e436086610c8e) (w 0x21ac50981dd0e06 0x1f9c095886f0c52 0x2cc4425880710d2 0x180c1de835b06c2))) (q (q (w 0xb643680bb0012 0xf627b852d023d 0x216c4018a7700d9 0x77202fc855121e) (w 0x11fc42b805f0b22 0xcb41b088550fca 0xd6c0168197031a 0x180c004803d077a)) (q (w 0x5e423a87ae805b 0xb40818009007a 0x1abc5d387ac80bf 0xf450e870307d2) (w 0x19602f802d0012 0x91458c82ed0ff9 0x19cc15140bb8aae 0x1c0c35786470572)))) (q (q (q (w 0x12fc3d280bb03ba 0x1edc3dc82870302 0x241ad83e90f5a 0xb402f80650c06) (w 0x28401e83bd00ce 0x1ee2016c0090016 0xfac45c8009031a 0xb4165827507d2)) (q (w 0x2c05083bd007a 0x2bd4406400b8012 0xf60b0827b005b 0x1e02016c1610059) (w 0x21c4004800b11aa 0x17e005885d0f82 0xa1c46a85d30d25 0x21c4004832d10ba))) (q (q (w 0x2d3447040658016 0xdc25284fb1196 0x217403288e90bda 0x2354004801302b2) (w 0xcd432140378016 0x227c4748629065a 0x230449088e111aa 0x21744388009006e)) (q (w 0x2c009805f02c2 0x232c2e7813e8027 0xdc4608013011e 0x4e005800906b6) (w 0xde646819904a1 0x1fdc42e817d11d1 0x19aa032c00b0026 0xf3417b848f0b12))))) (q (q (q (q (w 0x1fdc0328871126e 0x217402f801301ba 0x24005889f11aa 0xe441e185fe8027) (w 0x1fdc26687da80bf 0x1963e08149029e 0x2b408d808904a9 0x197432f864f0d7e)) (q (w 0x10f4031825f01ce 0x1a640b286f50f3a 0x235424584b50d1e 0x2c4384067913e) (w 0x190c032899a8113 0x23a4196801317e6 0x2c04480090f82 0xbf403389f6811f))) (q (q (w 0x238422880650dc2 0xef4009889f11aa 0x243e083610fee 0x124424a848f0112) (w 0x19e00588e9011e 0x16cc65a801b09a5 0x38c237854f0736 0x75401c87390576)) (q (w 0x1abc33088f30e62 0x1c0c37c86ff1272 0x2354033821d0e3e 0x1f041de832d113e) (w 0x124424a80890012 0x6e00588e9011e 0x169411f89b712b1 0x114412d85270aae)))) (q (q (q (w 0x230400988270073 0x1382033c00b0036 0x228414183b50382 0x12fc28a82e10352) (w 0x1f6c4af806f1196 0x19443ce814f08a6 0x211416e82611782 0xd843fb832d06b6)) (q (w 0x18a40f2801b1182 0x23a4004806711c2 0x22400587c10026 0x195c2c9820c8143) (w 0x18a419680e10ca2 0x11bc3af859a8177 0xd427783b10ada 0x1bc450824f03be))) (q (q (w 0x82414982b5018e 0x1ccc0d483d50d86 0x143c25f81ad19b2 0x71c1de88271196) (w 0x230412581a50a5e 0x12c464583ff080a 0x2f640ae845307f2 0x53c0a987db0f3a)) (q (w 0x56429780bb0282 0x18a40f280a1038e 0x6c460806711c2 0x23c24784950922) (w 0x23543e083610fee 0x2241968013113e 0x6e00588e90012 0xd9c20f82590201)))))))) (q (q (q (q (q (w 0x4bc0b486170366 0x19a43bc8631025a 0x1bec24586c10d5e 0x11b451085b10e1e) (w 0x1fdc24c8145138a 0x211466f87db0bce 0x224196889f11aa 0x3741de88e90012)) (q (w 0xd600588e10036 0xdc04c84990fed 0x238401a83bd11d2 0xd600d800b0026) (w 0x24243988297128d 0x9a409040678d5e 0x32c18d8b650c12 0x4d2037c16108e6))) (q (q (w 0xa0c04582050476 0x27405a80b10432 0x114c06280cd1142 0x58423980811356) (w 0x31cc0da8ca68103 0x23cc18b82bf08de 0x1adc35c86bd0d4e 0x190c248849509fa)) (q (w 0x1124220800c8143 0x209425880d90286 0x58423980cb00de 0x11bc0da8cb48163) (w 0x23cc00c82bf0e72 0x1c0c37c80d90d5e 0x4643ce84630102 0xbb405887db02a2)))) (q (q (q (w 0x1254050836f06d2 0x280c3fb8643091e 0xd6c46a884504c2 0xef4044832d0026) (w 0x18a42c884c10036 0x2c4748009006a 0xd5402180228033 0x232c1df89190132)) (q (w 0x640ac82c909ee 0x130401a85910c52 0xcb4009835b11aa 0x2c47480090112) (w 0x25b200cc01b077a 0x96c2d2823f136e 0xe4460402388a2 0x2c41380130032))) (q (q (w 0x24c579800c806b 0x48406c81330212 0x32c18d806f024e 0x238201cc16108e6) (w 0xa2423140438e2e 0x24e415f846f08ca 0x1adc35c86a711e6 0x2043ce815106de)) (q (w 0x12fc28a82e101b2 0xd6c1de88d51196 0x1f6c42288e104c2 0xcb402184950922) (w 0x18a450187f71182 0x280c3fb803911c2 0x33c01a88e10c52 0x209c00d80191182))))) (w 0x23a400480890026 0x19c37f40198016 0x287428187030df2 0x1b872a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1396277516385452051),(2,991336),(4,2072640),(5,16980582520),(6,119860593524869),(8,119860593524871),(9,16980017272),(10,119860593524883),(11,69823878770930478168055943),(12,139654956916856),(13,1427420573762675418072622215560773303963631622),(17,626470506366942364318762967202),(18,1139536611484385437),(20,98967322140813),(22,65894427067753027297550376),(23,8560320698774136848533),(25,9150400305008338599988),(27,1085478022457532510),(30,65289669010040533357371432),(32,1085482422584795273),(35,628940642682630719701058314375),(36,74357498236005667501695111),(40,1004372540254511157),(41,1085493418036633764),(42,1085494517682479270),(43,38690312209626793616416816),(44,576527279535349813),(45,631425893485996643849591922850),(46,8892375605649040023728),(47,9335115478367810846789),(50,74962292961985640327028769),(53,27038962371686654977368224277283319955580394717188),(54,76473450452698703169134748),(56,42374030993402313961438767913618317460),(57,77078356079876682248954037),(59,9150125532102003007519),(60,69823915452709307704336437),(61,1085493417767805061),(63,9150287705672744927297),(68,16979525686),(69,122059280818321),(70,270246217769091097),(71,1144053403774550110),(72,11363667282895925903413),(75,423374101181308936),(77,1139536611148849264),(83,9076883578784056991945),(84,76473118411300978417803400),(85,1085497268139057319),(87,1400677764939923481),(89,515044718053547161499015979150),(91,69218419633349396719222920),(92,207261633257479),(94,42374274412031142145686662873722593416),(95,1085494517279613097),(96,631419546256495266526410383522),(103,76473007604734096521314457),(108,9150301217023463555192),(109,6936804533563708219540),(111,262473514794756239832910438404),(117,103371717771632285326712983),(120,1080990365681393769),(121,8523301086745326813319),(122,7416352313939464470676),(124,631425893485992140249159114884),(127,92915846938689),(130,77078356079873382707273823),(133,1126021967331434643),(137,72543519098171277171744880),(138,571992888884535304),(142,6936804533563976687785),(152,1085469776657326242),(155,66194592298161547586437254),(156,16711999689),(165,3911115107729827995666),(166,55530236485657),(170,8892199937773231423647),(171,170427993604115),(172,1116985623434821697),(175,7121289982101438062745),(177,8892407130847169839230),(180,86441664509200697687007261),(186,76776124683523665716822088),(191,140202229366943),(192,69822679785503),(199,56660919448825216753877546102320939014),(200,102762605782353958590889990),(205,10773348923201055662084),(206,76774980589017699371778078),(207,5172640919135052961429761159274646),(212,9335097462319832539309),(214,1040457421494231173),(215,9335097462319832735945),(219,628946386150225575112525160580),(220,8458079273532137294039709288382470),(225,95668787273862),(226,126455515504774),(229,11601851323298595669488678784730520889517483900934),(240,6916616145770046027177186071740441),(241,1135044007711547416),(243,132504641331353),(244,132504641609881),(247,5172640922157810277370545766154399),(248,70124818818631641123307656),(250,15385061988517525602332),(251,22951829511),(252,77078356160946419718660121),(256,72846562326915467196104877),(257,71335183677961894102442152),(259,8412562077158187901096),(260,102266259734690),(261,1148522919883980959),(264,1085497268072390852),(265,1148550411634647206),(266,1071984270166769703),(269,1067459227310989472),(271,74357498236005665488289863),(272,153936527171609),(273,115457138711703636341669943),(275,15385395272484083482679),(277,6641404393811886800921),(283,572019281861664841),(286,77078356160945321483190431),(296,1085478024269602969),(297,981897982156275784),(299,1032472218566125928325232869382),(301,1139543212245459120),(305,119860593524790),(306,1062975419631083653),(310,32039854985037997546872840),(313,1085497268072390820),(316,32040039520039329344274460),(317,120411020460191),(327,1139500324043431977),(328,972891332455686297),(331,266419144450066379596462474267395506705039588958814214),(334,32040223865872979486744601),(343,138555176714409),(352,1112516666678870180),(368,8560320698774204096645),(369,626473226634503924777362038946),(377,140204713058509),(382,32039854985037997815332889),(384,9408708773486366310557),(386,851279847053607069),(396,42041866001022386296586149784145821764),(400,5111763976437244051550882002862228),(403,981897982156111924),(417,869299742987010207),(418,1148524020670759074),(425,628940642424295230179183345806),(427,70126147164357731277897860),(452,887298196832829572),(453,896305396087570564),(455,9408965513854330011743),(464,11953940561512800755716),(467,112163609419908),(471,170435509936178),(472,1468216364308684806),(476,113263121064070),(477,126457260597382),(486,423374102792151071),(493,8560226109437932273733),(496,140202229358745),(502,9335097462319832473769),(503,15053020595190753755202),(507,986377388634980484),(510,27985059917),(517,139101979844796),(523,9335178533160573608137),(541,74659729681887830950191268),(556,1148557005348520098),(565,423376851571220518),(573,1121518366965891225),(577,120411020066971),(582,34894779011850233023436937081189076322049174372380),(606,76171219038349435975631020),(613,17114832957),(620,626473226339342495603443867796),(626,9408961004756541432034),(631,1071984270166769830),(633,1031423831812808851),(634,945862058632498914051732004926),(651,1121528813266215072),(675,1040433780048076967),(680,103375702624087093423915033),(691,12618617900291629547656),(692,623994324093810174514053849224),(693,1135037413527748780),(697,1648379043718479918),(703,153935990218777),(711,1144045712428351662),(714,8191142590481790394522),(719,454903698096013353),(730,235303676428338),(736,140203706269907),(737,9683574661549753521315981589356704707140863197209),(748,41210773886067951863728678512726908977),(755,1116980126815944728),(772,7416311777694326096007),(773,74357830281905344559308966),(783,140203706269886),(784,138553767559237),(793,32039854985041848588976134),(794,1787965337157812228),(796,37387757658137),(798,1842008532686258180),(799,9371815281487770419216),(800,76171182117838041390874820),(803,3547445),(804,3383390),(805,1319612968828518444),(806,572008834085085237),(807,3481873),(808,4722659250933506244633),(810,1769972931565568044),(815,3514649),(816,3547417),(820,3547423),(821,262473514979169631326022574111),(824,3219749),(826,103375702624087091611975705),(828,3186983),(832,3350823),(835,3481897),(837,3547433),(838,126458468614348),(840,1783483730447679532),(846,711652312531509272),(847,19647332235247981995261984),(851,3383607),(855,3547447),(856,337598160220173696377051397791952469999671),(864,3547457),(868,472933492519788597),(869,3318085),(872,869298643609600157),(873,138553096519884),(874,3318087),(879,7969880750134792495237),(882,69823915520285844989608071),(883,1085494517279432839),(884,42374274429365021376823570035423248457),(885,1026940575633997924),(893,3514711),(894,8855193843688987762712),(896,3514709),(902,1148557009375518910),(904,3911160158018880258092),(906,76171219038349435975893196),(907,572019281391788087),(910,1148557008704356527),(911,12544263401166254653468),(913,138548264091780),(914,1085498365570318505),(915,1144034165945630846),(916,1080983771162443888),(919,3416421),(920,3481957),(924,170428463505427),(925,1085493417432424617),(930,1139538264443166921),(935,810728206269186100),(936,138553096544457),(937,126034354072493372836585513),(941,4722911454162711871520),(946,1134992872366907445),(947,1026930674324283433),(950,1396151622304153631),(962,8560329680133324923046),(963,1085498367651127501),(968,140202699489415),(970,981897982156013608),(995,1139543212245295273),(1008,711649014467035166),(1024,9408979020254293516441),(1032,9076883578782177681577),(1034,1031430430090764457),(1044,7416419872882147139732),(1046,1765453939715137542),(1052,9408979024649185591391),(1074,9408924974860010840240),(1097,140204645802014),(1099,1396151622304178207),(1102,11438062288574054146079),(1106,1324092927747874822),(1118,9408979023553701380196),(1129,136905708314825),(1142,8855464075059792781364),(1144,169328817659957),(1145,3383639),(1146,118761014763680),(1147,2287643984012358393864),(1148,279253417023766553),(1149,1135012667871715449),(1150,1071984270166614182),(1151,4697882649),(1153,5172640921553347552238305503600760),(1154,170428463505461),(1156,3383679),(1157,14905446628856175190060),(1158,1080989266169765993),(1161,138549270151198),(1162,1148557008703971487),(1163,8412526037911579992116),(1164,119307280253000),(1166,17114833084),(1172,292764215905853465),(1174,833265447134494760),(1175,869291495843684413),(1177,9371972902526926135401),(1179,292766964819337247),(1180,3416405),(1181,8855337967673156640840),(1182,8855193845888011018268),(1183,7121271971551890391199),(1189,869296994543542434),(1195,169328482099236),(1196,139104396026044),(1203,576527276448325668),(1204,9372026978707803414633),(1205,139104999612573),(1207,833250047327371304),(1209,8523301086745796616327),(1210,3416373),(1212,2793781),(1213,69821068976153),(1217,8855464059666629992472),(1222,8560118005452340666440),(1224,1080989263015518262),(1225,9371972920119112179817),(1227,9372026945722454581353),(1228,8590925892),(1230,140204444418232),(1231,1148536666195222681),(1233,8892402627796627202245),(1234,9335137996364538290345),(1235,169878707691573),(1236,34088551882788),(1237,65289410566464070132859025),(1241,1044961022798503973),(1243,1139514621721690274),(1244,1144046255405473857),(1245,3837337142482669436936),(1247,9335097462319832735908),(1250,69822679760927),(1252,8412616104406569263134),(1253,1085498367650955437),(1254,8855247895680609230900),(1255,101716705206406),(1256,1148555905367113890),(1257,186923755470921),(1263,869298644079460514),(1264,51681945788441),(1266,3481929),(1268,9335097462319832473764),(1270,4563664921),(1276,9224480046622621188243),(1279,1396151622304055327),(1281,70377267453983),(1287,1080989268317249641),(1288,14899871777),(1291,89464679944441726964645896),(1293,1121523316177813670),(1294,22817841225),(1296,770140),(1299,1148555360443285663),(1301,1026930674324283446),(1302,468414498119122952),(1309,1035937876733272169),(1310,1139548160853319868),(1311,9076843046387410083975),(1318,1085498367449571504),(1319,9408911461862038323366),(1320,99135754491495030840434705),(1323,8449437547608159715461),(1324,6778765385),(1329,1135039057156775977),(1330,1144052852475240513),(1333,1139548157497426082),(1334,4722911454162846089248),(1335,77078097884006443725979810),(1336,11438129878859730870327),(1337,1135039056150732865),(1338,1080973869852729385),(1339,76473450484245340299215005),(1341,1144052859924390009),(1343,1135039055613730917),(1344,1135039062794510441),(1345,1080990362527146085),(1346,140203907547343),(1348,8412616116501197168692),(1349,1135032463845695593),(1357,16980082875),(1359,12101519019901194674201),(1360,1396146124410396679),(1361,71939646596761015184359593),(1362,3088665),(1363,9408924972660920287408),(1364,4706024168036775800163521241841817),(1375,27716837426),(1378,1148557009711145167),(1381,8892199942722308792465),(1385,8892371076208741654664),(1392,846779546430898324),(1393,74357498236005667501834374),(1397,1144046262788169902),(1398,574473697957081921931403395206),(1402,972891332455694495),(1403,139105000104165),(1405,188030985175110),(1408,8892375604549595537584),(1409,140204444156057),(1415,8892375604550803300525),(1416,8855193826645483528232),(1421,136904701681848),(1426,22817792091),(1427,8590925894),(1428,576527276918104117),(1432,67),(1434,122060287500441),(1435,153935990202393),(1437,77078356138423475055640735),(1439,3088454),(1442,132506050625681),(1444,9408884439714182586569),(1445,8449455562006065258644),(1446,1148555360108077278),(1455,8855252377839759532060),(1457,292764215905869849),(1461,1148554810352140489),(1462,136904701575369),(1464,136905372786904),(1465,136904701681880),(1466,122059750908061),(1468,70126147164359930502480004),(1470,122060287484057),(1474,8892402627796626907281),(1476,314468810017930061361778638892),(1479,122059750629529),(1481,8892393620597372231855),(1482,140204713058533),(1486,96718751587136349269319728),(1487,140202431103130),(1491,1396185707835744309),(1504,4722659250933036425233),(1507,8449455565305607004329),(1510,9408911461862038323398),(1511,1035953266741813289),(1512,9408924972660920205478),(1514,1117025213638508696),(1515,584377824689863841435209760933),(1518,1080990362527146057),(1526,51681207705653),(1527,69827109068831),(1529,6308495385),(1535,139104395632813),(1539,98966516703367),(1540,311992929939422357805041467422),(1550,126455984930844),(1552,9335137999664684048585),(1554,9408843900169233825816),(1555,115457138711704186097508407),(1557,1387164214124494889),(1560,65289410719601851297374341),(1562,188025011822665),(1563,51681408835609),(1565,1387144422915194909),(1566,1135012667871666289),(1568,1040457421158686884),(1570,7969822190145161552008),(1571,1261024939771830280),(1577,2801863),(1579,13355712633),(1580,22952271963),(1588,136904701575352),(1596,13221494905),(1604,170435509993527),(1606,1085478024403820697),(1608,77078356178969069197443234),(1613,8892375589155761586312),(1614,122059750629533),(1615,9335137994714465509540),(1616,84633699748613197855776793),(1625,262471399174571912032764338182),(1628,1148557009375518879),(1629,1148557004878659741),(1630,13909322449425078222873),(1631,9408843893572164059160),(1640,123315119627687931564097602),(1643,1148550411634647238),(1644,1040457421158785193),(1647,132504641314969),(1650,103367068692158524131131410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23cc39c8ce513d9 0x124407086570d4e 0x23543e0808f00ca 0x2241968013113e) (w 0x6445988e90012 0x15e44db40358016 0xe9c226840b0b4a 0x12fc13984db0356)) (q (w 0x1e7201cc5570a22 0x10e21a845714a2 0x2c00c8a591165 0x12645c787f680cb) (w 0x23a401a8065091e 0x1bfc4f285030086 0x22cc4708395143a 0xc62021c00b0032))) (q (q (w 0xe540218845125a 0x6445988e90026 0xd600588e1006a 0xd446080391195) (w 0x238400c8013104e 0x322427740358016 0x18440e5856d0756 0x6c14b88cb0922)) (q (w 0x2424398873903ee 0x211429e86af11e6 0xcc38186f90dfe 0x13ec1ca8237143a) (w 0xa6c44f88d50982 0x18a42c888b3065a 0x12440a7826c8037 0x1f0404780690ca2)))) (q (q (q (w 0x224196889f11aa 0x24314826100ae 0x6445980350a12 0x1362019c00b11d2) (w 0x1844dd40438196 0xd2030c4390c6a 0x2447480890e2e 0x4641b440658016)) (q (w 0x1adc231871f06de 0x19e35486a71272 0xbe434880611711 0x13d402187db0232) (w 0x18441d5856d09de 0x24241b7836908de 0x1c0c37c86c111e6 0x6d40d9863308ca))) (q (q (w 0xa142d8828d0362 0x19c39c82bb057e 0x235446580650922 0x6c460832d113e) (w 0x98402b80130112 0xd428480090c52 0x2c47480191166 0x78423040338066)) (q (w 0x24b43e0808f0d62 0xe441d380270152 0x232c25f8cd9137e 0x21140ac81a509ee) (w 0xd400d88c10066 0xcb4009889f11aa 0x22cc47480090112 0x232a00cc00b0032))))) (q (q (q (q (w 0xd9a00dc4f71206 0xafc3ed8169039e 0x1abc334896b1442 0x11b403b870f0d82) (w 0x1fdc004832b0bda 0x6443888b30036 0x17b41c7800b0026 0x2cea00dc00b0032)) (q (w 0x7240354033894a 0x1ce40da828d04b2 0x1dc4ff876d06ce 0xcc3fb8c370656) (w 0x2bdc17688c1073e 0x209c46a8465123a 0x1b0400d85ed0012 0x24e4387868b0d5e))) (q (q (w 0x64438846d0e0e 0x2c470800b0026 0x6447085ed071e 0x7bc386401b8016) (w 0x232c019c5ed122a 0x28744604035904e 0x1c1c46589390072 0x2c009882708da)) (q (w 0x17b400d838f077a 0x6e005801911c2 0x4c00c803511c1 0xdc3e040438016) (w 0x22cc02187f7186e 0x24470801b108a 0x21405e40578016 0x1fc2e1863880c3)))) (q (q (q (w 0x1f6c46080610f82 0x125c195896b00b6 0x123c02187f70926 0x209c44f88b300ae) (w 0x6447088710bda 0x21140ac84f70026 0x2c46a80090036 0x1f0449686e88087)) (q (w 0x10c01a87f7186e 0x238400d88450012 0xe3c00580130032 0x642f6800b11c2) (w 0xd9c0b48a208037 0x1fdc1958077006b 0x19843348b370bce 0x984236870f0d82))) (q (q (w 0x22400d8009108a 0x642f6896b0fb6 0x3022021c00b0026 0x27b403f8b250806) (w 0x106406e889f11aa 0x196449c814f11fe 0x4a42f387db166e 0x17b44b586030012)) (q (w 0x10c00580130032 0x27b4659807e80af 0x195c35389ff036a 0x23543e0857f11fe) (w 0x4c260807280b7 0x195441640618032 0xbc417c81b50366 0x23cc1b389ff08de)))))) (q (q (q (q (q (w 0x1c0c37c86c10d5e 0x193c35e40658656 0x7c00e8367015a 0x37c17684350f3a) (w 0x122c48e84af0116 0x22cc030846308ca 0x16c48c832b091e 0x125c03b80650926)) (q (w 0x1f6c02b87f70086 0x4c00c85ed12d6 0x211400d82610112 0x7600588d50012) (w 0x288408b85d906cd 0x1dc4ff812d0362 0x179c49687f70656 0x19843348b370f82))) (q (q (w 0x11b438786c10d5e 0x21c427b81c71166 0x7446a800902b2 0x17b44b587db0036) (w 0x20e400580130032 0x7600c80130016 0x1fdc19581450069 0x173c50e88c1047a)) (q (w 0x232c36086691272 0x209c236870f0e0e 0x6c0048261003a 0x25ac3ed8089108a) (w 0x2c00980190bda 0x232c2e781f8803f 0x17b44b587db104e 0xd600580130032)))) (q (q (q (w 0x33452b80ed0965 0x8f40cf85bd01b2 0x10e41381611002 0x24e439c81f70321) (w 0x1adc35c86a711e6 0x15c265836680af 0xcac0a28493092e 0xd43e080430fee)) (q (w 0x25ac3ed801f091e 0x235442282610112 0x17b400980090016 0x7400d85910032) (w 0x3041838ae0803f 0x69425f89e9005e 0x13dc27d88c11196 0x741de801f02b2))) (q (q (w 0x2c41388d50036 0x2e00c80130012 0x4e07c86df04a1 0x15402e82390385) (w 0x6e37380198a36 0x7612886df036d 0x4e16480cf0025 0x84a00fc307040d)) (q (w 0x160427240358482 0x72021c4bf0a26 0x1d9c41d40138026 0x1f8c28087ee803b) (w 0x16e5e7883e80af 0x1427b805f1331 0x13fc41e405f8016 0x1f8a030c767003a))))) (q (q (q (q (w 0x24ea032c7f50a0e 0x1ffa033ca751622 0x174416e406b851e 0x1be005800906b6) (w 0x1ce27f850b1079 0x1402d85cf1179 0x12743ca40778016 0x1abc4ff81b100aa)) (q (w 0x14044b7846d0e1e 0xb8c02b848f00ee 0x13dc2f68033169a 0x7402d806f00d6) (w 0xb6414d800500e6 0x2c004835b0ba2 0x23d413d86ea80ef 0x1144239801b02c2))) (q (q (w 0x16c4348a030fde 0x189c0028073003a 0xf200dc00b0012 0x280c02b845108e6) (w 0x189c00d850112de 0xb6414d80771266 0x142e88073003a 0x1bc005800906b6)) (q (w 0x212428581748037 0x2c00284f70406 0x1c9a01ec557097e 0x15e2db85ef014e) (w 0x16a41e98407074d 0x182c27581c1139e 0x16dc2f882090af2 0xb640d482a9147a)))) (q (q (q (w 0x12fc13984db0062 0x241ad84f70ba2 0x155c005800500d6 0x15f42d240318036) (w 0x17b451e8451136e 0x8c16c40778aae 0x6c2ab80311476 0x241ad84f70ba2)) (q (w 0x6e005800500d6 0xbdc4cc89b3054d 0x1d8c323800509ee 0x141c46840238bae) (w 0x141c43740319082 0x6c44ff407f9066 0x1d8c1d586af09e2 0x1427b85d7164e))) (q (q (w 0x127438e84588103 0x194040862b0e52 0x173c5a48089847a 0x12fc0d7806b132e) (w 0x243427b806701e2 0x241ad85d105b2 0x2c002801b00fe 0x23e24f84b28117)) (q (w 0x23c01685070e51 0x3c425f81af0522 0x11cc0b0890d09ee 0x280c032802d80ce) (w 0x6c03f808b0c4e 0x2c004800500de 0x1bac28087948037 0x173c6108ac5093a))))))) (q (q (q (q (q (q (w 0x13dc2f68575169a 0x14039801d00b6 0x1404434401d8016 0xcb4594406f9066) (w 0x24cc004862700de 0x1ce0058005003a 0xafc1d585790429 0x13dc5ff8b3f0412)) (q (w 0x1d8c357805b00d6 0x1bc19686270bae 0x7c00e89330012 0x2c0028073122e) (w 0x219401e401b8036 0x2c00284f70406 0x7600d84bf0aae 0x2ac57b85b70c15))) (q (q (w 0x155c25f8959136e 0xf65ca88ce803f 0xe8c03b80570bf1 0x12fc00e84db0072) (w 0x1403584f7007a 0x7600d85570016 0xe625f8bd704e5 0x504173813b0fcd)) (q (w 0x82421783230666 0x10c41b4875b173a 0x93c10b823f0b1e 0x28ec228825b0b4a) (w 0x155c03584f70072 0x175c3b186c10c06 0x96a01cc2ed0c4e 0x26dc51d84511726)))) (q (q (q (w 0x744ac8039003e 0x2427b801b0aae 0x6e005800500d6 0x24f403289151975) (w 0x1ac00480230102 0x3c42e7890d097e 0x76005801b000a 0x18ac394849d1921)) (q (w 0x173c5a4807f003a 0x6bc03580090bda 0x13dc03380f1097e 0x6c00289cd121a) (w 0xb437e401d8016 0x1abc5d3807e803f 0x26e44cb85d70ec6 0x1400489cd003a))) (q (q (w 0x1fa00ec00b0036 0x265c2e78b490112 0x12fc0d7806b0012 0x243427b806701e2) (w 0x7400580050036 0x1d8c3308550803b 0x1d5c47987591272 0x280c032801f0bae)) (q (w 0x743138b3100fe 0x6c48680310982 0x6e00580050012 0x7609882010181) (w 0x2314430805910e9 0x1f1200fccb90016 0x26642bf839104a2 0x2400289930ff6))))) (q (q (q (q (w 0x175c3b186610036 0x614535402d8016 0x11a41d58bd11022 0x1c345a685cf091e) (w 0x23cc00f802d0bda 0x1427b85d70eae 0x23e200fc01b0016 0xb6046835f06ca)) (q (w 0x1b24247819d0f8a 0x71c004812910ea 0x1427f85910036 0x30dc3e240318016) (w 0x2442324037806e 0xbf44ba893905ee 0xe62bf81490cb2 0xe43e28473095d))) (q (q (w 0xdc24784970926 0x218422880310ff6 0x231446e88a71326 0x2400d801f000a) (w 0x2fb43a7401f8016 0x98c3c8800d002a 0x1692018c49d091e 0xc8c018844d0aba)) (q (w 0x15d45a685cf158a 0x13dc00f85ed0e1a 0x1f5200fc00b000a 0x5840ad87b91252) (w 0x21ac4568451096a 0x2c002800909fe 0xd7c15d4031894a 0xc445c4037815e)))) (q (q (q (w 0xc600f8857119e 0x337c4ba8c3b0fa9 0x2d8c48287b90d52 0x22b43f8832b050e) (w 0x2400284ff10d6 0x215c01888b90016 0x3284593401f803e 0x1427b89990722)) (q (w 0x189c2eb87630cc2 0x189c02c87ae8063 0xc40f3800b0012 0x28aa01cc00b0012) (w 0x189c002803900b2 0xe60058009003e 0x212c0f3822b0f59 0x71c00280391512))) (q (q (w 0x2400f86270036 0x2e9c43440398016 0x21542eb87630d5e 0x2400f86270072) (w 0x123c25740398016 0x11cc64683ab08d2 0xc622880310d3a 0xc451581811391)) (q (w 0x280c3f24031800a 0x1d5c47980311096 0x7c313801b0bae 0x7e01c800b0012) (w 0x164404d855714ed 0x6c004835b00da 0x62c64f4031803e 0x11941768391054e)))))) (q (q (q (q (q (w 0x191c2ab801b00be 0x175c3ac89390ec6 0xf400f40398016 0x189c01c403d8062) (w 0x7c0058009007a 0x82200fc03110ae 0x22b2018c9b71536 0xc201cc8b909fe)) (q (w 0x264c22889a5017e 0x6c005800509ee 0x543f0403d803e 0x12843c8800d186e) (w 0xbcc019848f093a 0x2401e85ed169a 0x15d45274033803e 0xf60c28189105e))) (q (q (w 0x2d34179849d1849 0xf401987c50bda 0xce005800509ee 0x8142bc8c531545) (w 0x32f4403403d89ee 0x1401e8031103e 0x23cc598801b038e 0x7c0058bff0eae)) (q (w 0xc405f87b4807b 0xf43db87a909fe 0xcc31385d717fe 0x2400f801b000a) (w 0x20c0bb40338016 0xeac5ea8c9b1676 0x2fcc47f8391091e 0x25ac60e814f0c72)))) (q (q (q (w 0x13dc2e888cf0bda 0x2400f801b06b6 0xcc3dc80391036 0x88a01ec00b000a) (w 0x1d5c65e89090a82 0x189c02bc32d0bae 0x2cc400d81c7007a 0xcc3dc886b0012)) (q (w 0x13fc4c640338016 0x10201ec4f7102e 0x2b4c55185ab0e4a 0xc4102826b0af2) (w 0xb2401e84f717fe 0x1400d8033003e 0x79c00940318016 0xe2009c2c908e6))) (q (q (w 0xb2401e80130062 0x6c00580050066 0x6c00f87c7003e 0x7e54188b88027) (w 0x14476802d0455 0x198459b87d6805b 0x7e2018c763197a 0x175c3158b5f1046)) (q (w 0x17b42e7896b0062 0x24009801b038e 0x15c4b440318016 0x264401680311372) (w 0x260c00d81c71662 0x14009801f0012 0x23cc2b3402d8016 0x175c4cc87570722))))) (q (q (q (q (w 0xf82018c00509ee 0xbdc0fa403388e6 0x24dc24b84930d52 0xcc3fa889d079a) (w 0xc44dc862b11a2 0x283c04288ed08e6 0x26440168b310036 0x2c00480050026)) (q (w 0xe4420b83e28067 0x414236403d88ca 0x17b401e86f911e6 0xcc23980311372) (w 0xb404284f70012 0x2c0098005141e 0x3164246402d8036 0xbb417a891d10ea))) (q (q (w 0x100c620818b054e 0x118c1c8886f10da 0x4c00d899900f2 0x24e43b186471662) (w 0x1d5c48488f30eb2 0xb425f80230bae 0xc2011c00b0012 0x1eb4018c473010a)) (q (w 0x21642eb81c7197a 0x216c425850510a6 0x4c00d80050046 0x242a011c00b1662) (w 0x100c39c83a10d96 0x118c12b802105ea 0x1abc4cc896711e2 0x1d6449c87630c8e)))) (q (q (q (w 0x1d5c1438abf0172 0x2f7442b886b0bae 0x130400980050046 0x2c0048b31005a) (w 0x1fd41a68a268047 0x943ec82f7126e 0x173c1f680c1040a 0x6c00284f7097e)) (q (w 0x208c4dc85ed005a 0x8c315886f10b6 0x96009800b0012 0xce14380370539) (w 0x11cc0b082910225 0x1fd433583cc806f 0x1d1401987bf006e 0x2cc401684c109ee))) (q (q (w 0x22c4437885b11a2 0x18ac002802517ba 0x4c00580090046 0x2c63c8cd88047) (w 0x9600d802d0046 0x22b465e80cf0f71 0xe4426f8189118e 0x2cc443585d71332)) (q (w 0x8c0d281c709ee 0x945ee801b005a 0x960058013000a 0xc1c5e382c90f7d) (w 0xfb41c880c10c72 0x1427b84bf19b2 0x2d7c4dc802d0036 0x9431588230046)))))))) (q (q (q (q (q (q (q (w 0x2324009800b0012 0x2400980250c56 0x8ec10440098016 0x4e24f8bd48017) (w 0x47200dc10b0029 0xebc27840238586 0xb624e8b4c804b 0x140c0ca839909a1)) (q (w 0x7ec13880b28067 0xf628d805c806f 0x15ca01bc09f006d 0x92020c60f046a) (w 0x1b5433f40258756 0x23f411f81ec80af 0xe242a38209147e 0x1662de82950526))) (q (q (w 0x197c38086fb0ce9 0x17655285d680b7 0x17e0a981490f05 0x17c3f481470f1d) (w 0x18e0318c4680bf 0x69c26f802703d9 0x335c026821280cb 0x1ae004882a80cf)) (q (w 0x64c50e897912ad 0x1be004872280db 0x17cc2fa801d1799 0x2d342ba851d0b7e) (w 0xac43c280da803b 0x1de00488ea80e7 0x7aa024c04915c5 0x15a203cc2c304fa)))) (q (q (q (w 0xe9413283e30892 0x156429485ac80ff 0x20e004885e8103 0x16ac11282490411) (w 0x12f2044c2e50b5a 0x22e36883110af2 0x842047c44b1601 0x19c1dc40918ab2)) (q (w 0x174072406799ae 0x115429a8b8480bb 0x10602086128127 0xe9a04cc2eb0015) (w 0x211a015c02b081a 0x17d4098409b83c6 0x2a04fc5ab0c32 0x1b4a005c2e5042e))) (q (q (w 0x2c9a050caf5093e 0x29e47388eb11f6 0x239c61e8a731109 0xa7c3b288888153) (w 0xa601484108157 0x15e1d880571149 0xc8427681bd0609 0x694017843b1696)) (q (w 0x2b628e82c9097e 0x2d12058c06b0689 0x229415e40b382da 0x90c0e140b58576) (w 0x2e62778433008a 0x23a011c30b0045 0x2c044408f8a4e 0xee01d80568017))))) (q (q (q (q (w 0x1fa02bc18700b1 0x6b4037405980fa 0x2aa439d407f81e6 0x31e41ef40898342) (w 0x1bc180804b14f6 0x1427b800901aa 0x164540404b80d6 0x3ec62280fd0096)) (q (w 0x13dc0048085059e 0x12e0b98473000a 0x166423850711c5 0x12e00280090096) (w 0x2ee002800900b1 0x311400f801700dd 0x2ec0428829016e 0x5cc02582c51862))) (q (q (w 0x5e035800508e6 0x29ec57583db1331 0x13dc00480d10602 0x1d400b806b000a) (w 0x99c17f807300de 0x6fc4b981f109de 0x1d405b801f076a 0x1ac00284f700de)) (q (w 0x24540401f8586 0x6f4466404b800a 0x8c4a5820903d6 0xa5402581a5102a) (w 0x1427b8009003e 0x12a00fc2c300d6 0x1ac00f807d016e 0x150c113886c803f)))) (q (q (q (w 0x32f443940238a8a 0x8c416f864a8097 0xaec01082bd0336 0xa1c4ab80af041e) (w 0x119442f8873011a 0x244ba89390046 0x106401d40219662 0x241415e846f08da)) (q (w 0x2442f8873050e 0x82011c7070d52 0x2400287c314fe 0x2402587c28043) (w 0x5c010403b9662 0x233200bc01f038e 0x5c01140218012 0x1641de81c7003e))) (q (q (w 0x3aa00bc0050012 0x13dc41480f518f2 0x175c3ab88f3000a 0x174400480170152) (w 0xed4466401f8176 0x2664037839107be 0x13dc00f80c30192 0x174400b80a9000a)) (q (w 0x2ec04284730012 0xb84372806e803f 0x217c16481a509e6 0x21400284f70012) (w 0x8e01084bf0176 0x22243b288f110e5 0x1d8c32380230097 0x2400b80a90bae)))))) (q (q (q (q (q (w 0x14540801f0ba2 0x13cc03f401f8012 0x12c42f82c9034a 0x7c0b58a81119a) (w 0x175c3b18647000a 0x174400480170152 0x236401d401f8176 0x2405485d70047)) (q (w 0x2ec00f81c70ba2 0xeac66b4017802e 0x1e200fc88b08de 0x2c3c0d288150a8e) (w 0x224c00e404b897e 0x1ac00f8a650afe 0x1be433088f311f6 0x244cc84650e06))) (q (q (w 0x5c0258cd90722 0x1b4a00fc00509ee 0x299400e8b49093a 0x266406287b100b3) (w 0x2415980f30712 0xe4400b800509ee 0xb243e1407380d6 0x15c025801f00e6)) (q (w 0x336458782e100a6 0x1427b8009034a 0x315a00fc4bf002e 0x240f48c8d11f6) (w 0x243e18057802e 0x745a48cbe80e7 0x7203ac06b0f8a 0x1644cc4079893a)))) (q (q (q (w 0xe4400a80791116 0x1ec373806f0766 0x1d40f48c8d04a2 0x12fc004805300e6) (w 0x1427b806b002e 0x2402b88ea80b3 0x84a02bc0090f86 0x15c037caa703b6)) (q (w 0x5c22884f700b2 0x181c3244057800a 0x255c4b389a90d36 0x24041887300b3) (w 0x62c03788eb00e7 0x114400284f70012 0xc9a037c01f002e 0x6c4247826308d6))) (q (q (w 0x745a480790756 0x1ac03b8cd70426 0x7c25f800509ee 0x1be00b806f00a6) (w 0x236400080af0169 0x234143820f0336 0x20c03988730012 0x1cd433880091662)) (q (w 0x71c28687330cf2 0x1426080170b22 0x1bc02b801f077a 0x156401480528003) (w 0x244c00987f8803f 0xa605084b08027 0x255c0c781cd02ad 0x1c0c3578aa10c8e))))) (q (q (q (q (w 0x141c88465050e 0x2442f88d90982 0x2bc0e682bc80a7 0x15e143800500b2) (w 0x1f0c23981610051 0x1fe4029801f00ae 0x2364439885f0302 0x5c2288009108e)) (q (w 0x7e59880010982 0x1f7417681070241 0x29b4360815106d2 0x175c196825f0ec6) (w 0xb143cf88fb1112 0x58406b80f71356 0x23ea014c0c508e6 0x1fe4501805383d2))) (q (q (w 0x2437387230052 0xa045264029802e 0x18c30b879f0ada 0x192437d86570ef2) (w 0xcfc444846d0b62 0x245f78499138a 0xc3401b4057802e 0xa04565808f13be)) (q (w 0x128c1d980b8806f 0x24202cc4510aee 0x5942ca406f8746 0x1c8c04381c3021e) (w 0x127c27783dd007e 0xdc13780a4807f 0x59c1a1813b149a 0xed41c580a7021e)))) (q (q (q (w 0x11442e8803f0756 0x1b4c24f882b0c06 0x15c3fc805900de 0x2c3c17080290f86) (w 0x1427b8017097e 0x44238873003e 0x139c4fc40378012 0x17201fc3b50716)) (q (w 0x12d4009814114ca 0x17dc01f83dd009e 0xdc2bc82090526 0x20ac30184510ba2) (w 0x16403786d3093e 0xa43e180570ff2 0x5c25f8b0f05c2 0x21cc00f800509ee))) (q (q (w 0xde0048001108e 0x4c0ad86390fb9 0x1fe424f87c3096a 0x5c22885d10012) (w 0x16436980370722 0xa43e180570ff2 0x4004884710e6 0x1427b84bf05c2)) (q (w 0x7e00b801f00de 0x44006838b19ad 0x1f12006c727002a 0x6431f86e700c6) (w 0x19844ff888b149a 0x1fec236870f0d5e 0x212443a81b1091e 0x2d2402a80b900b2))))))) (q (q (q (q (q (q (w 0x13dc0b1800d0766 0x5c2288591000a 0x7c0358001097e 0xb2000c01700de) (w 0x447580158be6 0x6004801f002e 0x8200cc49f1939 0x2401140018002)) (q (w 0x2401887c2803f 0x230c28088468047 0x1400480230053 0x268c38a40238002) (w 0xc6532888a805b 0x7a4128802d0aea 0x14c22884f70052 0x1400480230f86))) (q (q (w 0x8e0108001002e 0x640b783590435 0x2a9c475401983fe 0x1427b800904fa) (w 0xb6010801708a2 0x123c252805f17e5 0xc42ba801d0126 0x240358029005a)) (q (w 0x840008017000a 0xd0c255402d8046 0x5bc0458b7506fa 0xc62d6856107e6) (w 0x217c1be82ed0119 0x1fe448981550686 0x158401887dd12f6 0x230c280882b0c06)))) (q (q (q (w 0xf422884f70b5a 0x21cc01088fb04fa 0x401480230c4e 0x240168017000a) (w 0x1f744bd80128063 0xc4369856b0032 0x16b4392803d0af2 0x23ec313802904fa)) (q (w 0x1744004802d0c06 0x5c228800509ee 0x8c06e80210002 0x8c06e801e8027) (w 0xa40e380130bae 0x60008009000a 0x94c00684ff0dd5 0x544e58445089a))) (q (q (w 0x7f430184f70aea 0x1c0138aec801b 0x6842d6844d074e 0xe413b855b0e76) (w 0x13dc0fd800d1476 0x840338a8a801b 0x1400080090942 0x18401a89d08027)) (q (w 0x15d400e8b4d0c3e 0x1114219401580d6 0x15640ed8b78802f 0x4200cc5a50b56) (w 0x5c00c844d173e 0x11417586190b72 0x8244e88007009a 0x187c2e08241038a))))) (q (q (q (q (w 0x664d380aa802f 0x62c0d289a910ad 0xe9c2f986190582 0x13dc222844d0022) (w 0x5443580391476 0x34009861f0646 0x7e00380050002 0x12d423c816b0031)) (q (w 0xa1c5cf8011150a 0x137c0c581a510ae 0x156404c85b9074e 0x7c2d285ab013e) (w 0x13dc2e88009000e 0x5443580391476 0x187c05883230b82 0x4006806b0026))) (q (q (w 0x9fc0514011800a 0x111421985ab048e 0xa1c0048018803f 0x69c42b83f70036) (w 0xe451d818b034a 0x14000868d10d6 0x19404c8b9e8033 0x16e400c84df074e)) (q (w 0x7c34685f30c32 0x5c00883bb0f0e 0x170419180b10416 0x28ec03584f70c3e) (w 0x3400980150072 0x1fe2008c0050002 0x22240048765126e 0xac09240178012)))) (q (q (q (w 0x2e7c2e2802f09be 0x2e7a00dc2e505d6 0x215c15a802f0b8a 0xe427b801b002e) (w 0x542bd868d10d6 0xbac10580b10026 0x15f410482e905ca 0x4035800d0022)) (q (w 0x5ac069401b800a 0x2cc04a8123024a 0x6442b800f002e 0xb9400d81a5034e) (w 0xc8c058820b05d6 0x82443580391476 0x15ec035857d13a2 0x3400980150022))) (q (q (w 0x11e2007c0050002 0x12d4257801702e6 0x42e88111021a 0xe9c26d85a1173e) (w 0x13dc0d281a710ae 0x82443580391476 0x442bd868d0afa 0x29bc2dd85b9002a)) (q (w 0x1ac009800d001e 0x2bb200cc0050002 0xe9c01385a3000e 0x16e400c82c109ba) (w 0x1ac27b800f14de 0x4c00a80391476 0x15f40008005001a 0x5c42b400f8022)))))) (q (q (q (q (q (w 0x3bc038816b02c2 0x174425a84af08f2 0x20413e886b00d6 0x28ec0078039089a) (w 0x140068013002a 0x1414471400d8002 0x24006800f916a 0xd5a006c001000a)) (q (w 0x4625f8cd9034a 0x3e0028009001d 0x1a0400181b91331 0x1d8c3578759050e) (w 0x175c3ab88f3186a 0x2bc49789048007 0x142c4234013811a 0x12440204015916a))) (q (q (w 0x1200bc73f07de 0x6600080091516 0x137401385a303e5 0x33640d28011015a) (w 0x46164804b097e 0x266200bccd1002d 0x217c00180170726 0x20ac00785910022)) (q (w 0x242428588a311b2 0x7dc00688eb186a 0x21cc2eb875711e6 0x1427b8019002a) (w 0xec0008009116a 0x22d428588d90bae 0xe00480050002 0x24fc005844d0111)))) (q (q (q (w 0x1f0c0af82cf06fe 0x6043fc89130026 0x23ec025827d10be 0x142c439800314ca) (w 0x228c45a88eb002a 0x64260882b11b2 0x3c00284f70012 0x244668001001a)) (q (w 0xcb40bf88ea8003 0x177a001c16108ea 0x4da002c083059a 0x2e3a884530906) (w 0x1194244814b15f5 0x3646c88b508c6 0x340058c070c11 0x1a9c47987010e72))) (q (q (w 0x58461d869b0d46 0x2e3ee82870536 0x11ba006c05110bd 0x23aa007c8f3004a) (w 0x211a006c517001a 0x13240574011855e 0x24e44ab846501fe 0x23645d386a912ea)) (q (w 0x217c16888891146 0x44439809b0596 0xbd43884013908e 0x23c419283290b6a) (w 0x1ab4351890514e2 0x11c445a805b09f6 0x13dc3fc85db094a 0x228c46c80ff16c6))))) (q (q (q (q (w 0x217c14382d11112 0x44439809b0596 0x4c47585cb108e 0x11c45b5800c8027) (w 0x1fe40ad801311c6 0x26c49487dd16c6 0xb4444482cb10be 0x36423801110e6)) (q (w 0x2e9c47584a50039 0x22d402d88cd0d5a 0x238c5b187f9001a 0x222442f88730026) (w 0x4404d82d10596 0x20ac45188d9108e 0x460348096801b 0x1f0c23a8bed0009))) (q (q (w 0x12943fc832b0022 0x46247800d0b96 0x11d446685cd0009 0x23ac247864d0027) (w 0x27843e140118022 0x46006848f0022 0x238c3cf86291781 0x9e200ac44d089e)) (q (w 0x230c31089d30c72 0x5e1de88a311b2 0x286c47181b1142d 0xeac1d6801719ae) (w 0x2334034846d08de 0x195c47986591272 0x230a00cc65d0d0e 0x18f41d580331436)))) (q (q (q (w 0x12542d983ef08de 0x192439c82bb0922 0x6d439786a711e6 0x23dc32c86570362) (w 0x1a445188d901ca 0xcb400a8a11119a 0x1f0c00683fb0022 0x12d4227879e802b)) (q (w 0x39200dc14102a6 0x54475801b0032 0x4400687c300d2 0x5614d801307f6) (w 0x230a009c29b0025 0x1c10f4019829a 0x19041c883a7145a 0x6425f8513000f))) (q (q (w 0x545b888e30a12 0x1a41de81c70106 0x6e00688cd0b9a 0x6c03680af1209) (w 0xcb400688a311b2 0x765b988cc8037 0x217c143859f1186 0x3400d87c30026)) (q (w 0x2740e083528027 0x1e7c57180491436 0x11bc0a081530756 0xd6c32f86fb01ca) (w 0x6e28984bf0b9a 0x3943058141008d 0x1c3c314866111c6 0x10ac2378c270772))))))))) (q (q (q (q (w 0x286c27683ab0ada 0xaec15f85b10362 0x144c00d86ad0ef2 0xcb4301835b097e) (w 0x6408a87f90b9a 0x11d43e18069119a 0xef400681c70026 0xff400b40138022)) (q (w 0x28b454f846d075a 0xe5428184c100d2 0x1aac4f286a91272 0x1d9200bc6ad0df6) (w 0x14259875302d6 0x1aa400b87c308ea 0x4c47585cb0022 0x5e1ca800d0a06))) (q (q (w 0x1444b8b350ff1 0x23ac2e5801108ea 0x1f0a008c0170026 0x460068011029a) (w 0x238c00a8509000d 0x144c58d806705ae 0x1a44668043097e 0xd6c00681c701ba)) (q (w 0x4c47585cb077a 0x72003c0111186 0x230c00387c308ea 0x2df400540078022) (w 0x12942e580050006 0x12e2001c475133e 0x222400388b50ea2 0x11d416980e910e6)))) (q (q (q (w 0x2e23a899d093a 0x1d9419181510d3d 0x298c0c9861d0fba 0x230c2f98b7d0f3e) (w 0x145c469875108a6 0x222423d8007116a 0x2c0c16980e910e6 0x11d42e58005001a)) (q (w 0x30ac461400b8016 0x1aa445a897511a6 0x22241438897000e 0x3458182d310e6) (w 0x1623a85cb000a 0xb4c43980031111 0x2c00287f91606 0x11d45b688cc8007))) (q (q (w 0x21cc0098888800b 0x31a4466400b85a6 0x1400588b48023 0x11d4008800311d6) (w 0x1609c88cc8007 0x1e00280071169 0x195c28984bf001d 0x1b411088c3015e)) (q (w 0x173445188d9050e 0xb1c58d80188017 0x1445a800b0106 0x340038889119a) (w 0xe43980030f86 0x24001800111cd 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h11 h28 h42 h43 h44 h51 h58 h59 h62 h91 h110 h112 h122 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z185,Z4073,Z185,Z185⟩,Z1228,(R u37 Z2291 37),Z3506⟩,⟨Z621,Z1529,Z2662,Z3713⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1658 u128 128),Z2849,Z3896⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4009,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),Z1983,(R Z3262 u128 128)⟩,⟨⟨Z346,Z4098,Z346,Z346⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u112 Z2416 112),Z3568⟩,⟨(R Z720 u110 110),Z1550,Z2682,Z3756⟩,⟨Z922,Z1735,Z2888,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u112 Z2042 112),Z3331⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1367 u11 11) u59 59),Z2541,Z3619⟩,⟨Z777,Z1577,(R u37 (R u21 Z2716 21) 37),Z3826⟩,⟨Z981,Z1821,(R u121 Z2940 121),Z3937⟩⟩,⟨⟨⟨Z157,Z4049,Z157,Z157⟩,Z1200,(R (R u42 (R (R Z2139 u10 10) u41 41) 42) u44 44),Z3439⟩,⟨⟨(R (R (R (R Z588 u10 10) u11 11) u28 28) u44 44),Z4162,(R (R (R (R Z588 u10 10) u11 11) u28 28) u44 44),(R (R (R (R Z588 u10 10) u11 11) u28 28) u44 44)⟩,(R u21 Z1456 21),(R Z2592 u122 122),Z3658⟩,⟨(R u112 Z810 112),Z1614,Z2795,Z3863⟩,⟨Z1023,Z1869,(R Z3102 u122 122),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3987,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z3225⟩,⟨⟨Z261,(R Z4077 u62 62),Z261,Z261⟩,(R u57 Z1242 57),(R u42 Z2336 42),Z3514⟩,⟨Z648,Z1536,Z2666,Z3719⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2853,Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4013 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u101 Z1995 101),Z3273⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,Z1325,Z2428,Z3574⟩,⟨Z724,Z1558,Z2686,Z3773⟩,⟨Z927,(R Z1763 u106 106),Z2908,Z3921⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4033,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),(R u112 Z2048 112),Z3341⟩,⟨⟨Z496,(R Z4150 u51 51),Z496,Z496⟩,Z1434,Z2557,Z3637⟩,⟨Z783,Z1588,(R u101 (R u85 Z2742 85) 101),Z3830⟩,⟨Z990,Z1834,(R (R u121 Z2945 121) u122 122),Z3943⟩⟩,⟨⟨⟨Z161,(R Z4057 u91 91),Z161,Z161⟩,Z1214,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3467⟩,⟨⟨Z597,Z4166,Z597,Z597⟩,(R u85 Z1484 85),Z2639,Z3665⟩,⟨Z815,(R Z1628 u28 28),Z2803,Z3870⟩,⟨Z1036,(R u37 Z1879 37),(R u57 Z3118 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3993,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),(R Z1957 u110 110),(R Z3233 u59 59)⟩,⟨⟨Z288,Z4087,Z288,Z288⟩,Z1256,(R u43 Z2394 43),Z3521⟩,⟨Z660,Z1540,Z2674,Z3742⟩,⟨Z897,Z1712,Z2859,Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z3318⟩,⟨⟨Z401,Z4110,Z401,Z401⟩,(R Z1337 u122 122),(R u112 (R Z2483 u110 110) 112),Z3602⟩,⟨Z761,Z1562,Z2690,Z3780⟩,⟨Z936,(R Z1788 u51 51),(R u57 Z2925 57),Z3925⟩⟩,⟨⟨⟨Z146,Z4037,Z146,Z146⟩,Z1187,(R u112 Z2054 112),Z3399⟩,⟨⟨(R Z507 u106 106),Z4154,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1438,(R Z2565 u58 58),Z3644⟩,⟨Z791,(R Z1600 u91 91),Z2766,Z3840⟩,⟨Z999,(R Z1844 u44 44),Z3052,Z3949⟩⟩,⟨⟨⟨Z175,(R Z4062 u91 91),Z175,Z175⟩,Z1218,(R u112 Z2266 112),Z3489⟩,⟨Z607,Z1503,Z2644,Z3680⟩,⟨(R u112 Z821 112),(R Z1632 u28 28),Z2815,Z3880⟩,⟨Z1040,(R u101 Z1889 101),(R u121 Z3138 121),(R Z3974 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4003 u51 51),Z35,Z35⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R Z3258 u128 128)⟩,⟨⟨(R Z298 u69 69),Z4091,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1282 u91 91),(R u43 Z2401 43),Z3560⟩,⟨Z687,Z1544,Z2678,Z3749⟩,⟨Z903,Z1728,Z2882,Z3912⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4021,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),Z2023,Z3323⟩,⟨⟨Z406,(R Z4141 u51 51),Z406,Z406⟩,(R (R Z1363 u28 28) u59 59),(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3615⟩,⟨Z773,Z1569,Z2694,Z3816⟩,⟨(R Z962 u51 51),(R Z1813 u107 107),(R u121 Z2936 121),(R Z3933 u51 51)⟩⟩,⟨⟨⟨Z151,Z4044,Z151,Z151⟩,Z1193,Z2060,Z3433⟩,⟨⟨Z543,(R Z4158 u62 62),Z543,Z543⟩,(R Z1442 u91 91),Z2580,Z3652⟩,⟨Z805,(R Z1605 u91 91),Z2791,Z3859⟩,⟨(R Z1015 u28 28),Z1865,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3957⟩⟩,⟨⟨⟨Z181,Z4066,Z181,Z181⟩,Z1222,(R (R Z2273 u106 106) u107 107),Z3498⟩,⟨Z615,Z1514,Z2658,Z3707⟩,⟨Z830,(R Z1654 u128 128),Z2839,Z3885⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3205 u110 110) u122 122) u128 128),(R Z3979 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3984,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1065 85),(R u37 Z1910 37),Z3211⟩,⟨⟨Z186,Z4074,Z186,Z186⟩,Z1230,(R u101 Z2317 101),Z3508⟩,⟨Z622,Z1530,Z2663,Z3715⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1666 1) 37),Z2850,Z3897⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4010,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),(R u101 Z1985 101),Z3263⟩,⟨⟨(R Z347 u69 69),(R Z4099 u62 62),(R Z347 u69 69),(R Z347 u69 69)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u112 Z2417 112),Z3569⟩,⟨(R Z721 u110 110),Z1553,Z2683,Z3763⟩,⟨Z923,Z1750,Z2889,Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1167 85),Z2043,Z3333⟩,⟨⟨Z486,(R Z4146 u62 62),Z486,Z486⟩,Z1431,Z2544,Z3620⟩,⟨Z778,Z1582,(R u37 (R u21 Z2719 21) 37),Z3827⟩,⟨(R Z983 u91 91),Z1822,(R u121 Z2941 121),(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z158,(R Z4050 u91 91),Z158,Z158⟩,Z1201,(R (R (R u42 (R (R Z2140 u10 10) u41 41) 42) u44 44) u58 58),Z3447⟩,⟨⟨(R (R (R (R Z589 u10 10) u11 11) u28 28) u44 44),(R Z4163 u62 62),(R (R (R (R Z589 u10 10) u11 11) u28 28) u44 44),(R (R (R (R Z589 u10 10) u11 11) u28 28) u44 44)⟩,(R u21 Z1461 21),(R Z2593 u122 122),Z3660⟩,⟨Z811,Z1620,Z2796,Z3864⟩,⟨Z1026,Z1870,(R (R Z3104 u122 122) u128 128),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3988,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),(R u101 Z1937 101),Z3227⟩,⟨⟨Z262,Z4078,Z262,Z262⟩,(R u57 Z1245 57),(R u42 Z2347 42),Z3515⟩,⟨Z651,Z1537,Z2667,Z3721⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2855,Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4014 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R u101 Z1996 101),Z3282⟩,⟨⟨Z377,Z4106,Z377,Z377⟩,Z1328,(R Z2434 u107 107),Z3577⟩,⟨Z734,Z1559,Z2687,Z3774⟩,⟨Z929,Z1765,(R Z2910 u128 128),Z3922⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),Z2049,Z3351⟩,⟨⟨Z497,(R Z4151 u51 51),Z497,Z497⟩,Z1435,Z2560,Z3639⟩,⟨Z785,Z1589,(R u101 (R u85 Z2746 85) 101),Z3832⟩,⟨Z992,(R Z1839 u44 44),(R u121 Z3026 121),Z3944⟩⟩,⟨⟨⟨Z163,(R (R Z4058 u51 51) u91 91),Z163,Z163⟩,Z1215,(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3469⟩,⟨⟨Z599,(R Z4167 u62 62),Z599,Z599⟩,(R u85 Z1487 85),Z2641,Z3666⟩,⟨(R u112 Z816 112),(R Z1629 u28 28),Z2804,Z3871⟩,⟨Z1037,(R u37 Z1880 37),(R Z3129 u62 62),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1085 21),Z1958,(R Z3234 u59 59)⟩,⟨⟨Z291,Z4088,Z291,Z291⟩,(R u121 Z1268 121),(R u43 Z2395 43),Z3522⟩,⟨(R Z669 u69 69),Z1541,Z2675,Z3745⟩,⟨Z898,(R u42 Z1723 42),Z2866,Z3906⟩⟩,⟨⟨⟨Z87,(R Z4018 u91 91),Z87,Z87⟩,(R u21 Z1142 21),Z2009,Z3319⟩,⟨⟨Z403,Z4111,Z403,Z403⟩,(R Z1338 u122 122),(R (R u112 (R Z2484 u110 110) 112) u128 128),Z3610⟩,⟨Z763,Z1563,Z2691,Z3793⟩,⟨Z941,Z1797,(R u57 Z2927 57),Z3927⟩⟩,⟨⟨⟨Z147,Z4038,Z147,Z147⟩,Z1188,(R u112 Z2055 112),Z3408⟩,⟨⟨(R Z509 u106 106),Z4155,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1439,(R Z2566 u58 58),Z3645⟩,⟨Z794,(R Z1601 u91 91),(R Z2777 u62 62),Z3841⟩,⟨(R Z1011 u28 28),Z1845,(R (R (R Z3073 u44 44) u58 58) u59 59),Z3953⟩⟩,⟨⟨⟨Z176,(R (R Z4063 u62 62) u91 91),Z176,Z176⟩,Z1219,(R u112 Z2267 112),Z3491⟩,⟨Z612,Z1506,Z2645,Z3689⟩,⟨(R u112 Z822 112),Z1633,(R Z2829 u51 51),Z3881⟩,⟨Z1041,(R u101 Z1891 101),(R u121 Z3143 121),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4004 u51 51),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),(R u37 Z1971 37),(R Z3259 u128 128)⟩,⟨⟨Z309,Z4095,Z309,Z309⟩,Z1288,(R Z2406 u48 48),Z3563⟩,⟨Z691,Z1545,Z2679,Z3750⟩,⟨Z906,(R u42 Z1729 42),Z2883,Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4022,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),Z2030,Z3325⟩,⟨⟨(R (R (R Z429 u10 10) u11 11) u41 41),Z4142,(R (R (R Z429 u10 10) u11 11) u41 41),(R (R (R Z429 u10 10) u11 11) u41 41)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2488,Z3616⟩,⟨Z774,Z1570,Z2696,Z3823⟩,⟨Z968,(R Z1815 u107 107),(R u121 Z2937 121),Z3934⟩⟩,⟨⟨⟨Z152,Z4046,Z152,Z152⟩,Z1194,(R u121 Z2109 121),Z3434⟩,⟨⟨(R (R Z564 u91 91) u107 107),(R Z4159 u62 62),(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R Z1444 u91 91),(R Z2588 u122 122),Z3653⟩,⟨(R u112 Z807 112),Z1606,Z2792,Z3860⟩,⟨Z1016,Z1866,(R (R Z3099 u122 122) u128 128),Z3958⟩⟩,⟨⟨⟨Z182,Z4067,Z182,Z182⟩,Z1223,Z2276,Z3500⟩,⟨Z616,Z1517,Z2659,Z3708⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1655 u128 128),Z2840,Z3888⟩,⟨(R u85 Z1060 85),Z1905,(R (R Z3206 u122 122) u128 128),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3985 u91 91),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z3214⟩,⟨⟨Z187,Z4075,Z187,Z187⟩,Z1235,(R u101 Z2322 101),Z3509⟩,⟨(R Z642 u5 5),Z1532,Z2664,Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1672 1) 37),Z2851,Z3898⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u101 Z1986 101),Z3269⟩,⟨⟨(R Z349 u69 69),(R Z4100 u62 62),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1313 u10 10) u58 58),(R u112 Z2418 112),Z3570⟩,⟨(R Z722 u110 110),Z1554,Z2684,Z3767⟩,⟨Z924,Z1754,(R Z2906 u128 128),Z3919⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4031,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R u112 Z2045 112),Z3337⟩,⟨⟨Z488,Z4147,Z488,Z488⟩,Z1432,Z2545,Z3632⟩,⟨Z780,Z1583,(R u37 (R u21 Z2720 21) 37),Z3828⟩,⟨(R Z988 u91 91),Z1828,(R u121 Z2942 121),Z3939⟩⟩,⟨⟨⟨Z159,(R Z4052 u91 91),Z159,Z159⟩,Z1202,(R (R (R u42 (R (R Z2141 u10 10) u41 41) 42) u44 44) u58 58),Z3449⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4164,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R u85 Z1475 85),Z2630,Z3661⟩,⟨(R u112 Z812 112),Z1622,Z2797,Z3866⟩,⟨Z1028,(R u37 Z1873 37),Z3105,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),(R u101 Z1938 101),Z3231⟩,⟨⟨Z284,Z4079,Z284,Z284⟩,(R u57 Z1248 57),(R (R Z2353 u48 48) u62 62),Z3517⟩,⟨Z654,Z1538,(R Z2670 u51 51),Z3722⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2856,(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R (R Z3288 u48 48) u62 62)⟩,⟨⟨Z379,(R Z4107 u51 51),Z379,Z379⟩,Z1331,(R u112 Z2466 112),Z3578⟩,⟨(R Z747 u11 11),Z1560,Z2688,Z3775⟩,⟨Z930,(R u43 Z1770 43),(R Z2911 u128 128),Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4035,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,(R u112 Z2051 112),Z3359⟩,⟨⟨Z499,(R (R Z4152 u51 51) u62 62),Z499,Z499⟩,Z1436,(R Z2562 u58 58),Z3641⟩,⟨Z788,Z1595,Z2753,Z3833⟩,⟨Z993,(R Z1842 u44 44),(R u121 Z3027 121),(R Z3945 u91 91)⟩⟩,⟨⟨⟨Z164,(R Z4059 u91 91),Z164,Z164⟩,Z1216,(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3473⟩,⟨Z601,Z1500,Z2642,Z3668⟩,⟨(R u112 Z818 112),Z1630,Z2806,Z3872⟩,⟨Z1038,(R u37 Z1885 37),(R u121 Z3132 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R Z3236 u59 59)⟩,⟨⟨(R Z296 u69 69),(R Z4089 u51 51),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1271 121),(R u43 Z2399 43),Z3524⟩,⟨Z671,Z1542,Z2676,Z3746⟩,⟨Z899,(R u42 Z1726 42),Z2880,Z3910⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,(R u21 Z1144 21),Z2011,Z3321⟩,⟨⟨Z404,(R Z4112 u62 62),Z404,Z404⟩,(R Z1339 u122 122),(R (R u112 (R Z2485 u110 110) 112) u128 128),Z3613⟩,⟨Z771,Z1565,Z2692,Z3794⟩,⟨Z944,Z1801,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3928⟩⟩,⟨⟨⟨Z149,Z4042,Z149,Z149⟩,Z1190,Z2056,Z3410⟩,⟨⟨(R Z510 u106 106),Z4156,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1440,(R Z2567 u58 58),Z3649⟩,⟨(R Z799 u48 48),(R Z1602 u91 91),(R Z2778 u62 62),Z3854⟩,⟨(R Z1013 u28 28),Z1846,(R (R (R Z3074 u28 28) u58 58) u59 59),(R Z3954 u51 51)⟩⟩,⟨⟨⟨Z177,(R Z4064 u91 91),Z177,Z177⟩,Z1220,(R u112 Z2268 112),Z3495⟩,⟨Z613,Z1511,Z2646,Z3690⟩,⟨(R u112 Z823 112),Z1637,Z2837,Z3882⟩,⟨(R u21 Z1044 21),(R u101 Z1895 101),(R u121 Z3144 121),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R Z3260 u128 128)⟩,⟨⟨Z331,Z4096,Z331,Z331⟩,Z1293,(R u112 Z2411 112),Z3564⟩,⟨(R Z697 u10 10),Z1546,Z2680,Z3752⟩,⟨Z908,(R u42 Z1730 42),Z2884,Z3915⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),(R Z2032 u48 48),Z3327⟩,⟨⟨(R u65 Z434 65),Z4143,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R Z2511 u51 51),Z3617⟩,⟨Z775,Z1571,Z2699,Z3824⟩,⟨Z969,Z1818,(R u121 Z2938 121),Z3935⟩⟩,⟨⟨⟨Z155,Z4047,Z155,Z155⟩,Z1197,(R (R Z2112 u106 106) u107 107),Z3436⟩,⟨⟨Z565,Z4160,Z565,Z565⟩,(R Z1445 u91 91),(R Z2589 u122 122),Z3654⟩,⟨Z808,Z1609,Z2793,Z3861⟩,⟨Z1017,Z1867,(R (R Z3100 u122 122) u128 128),(R Z3959 u62 62)⟩⟩,⟨⟨⟨Z183,Z4071,Z183,Z183⟩,Z1226,(R u37 Z2278 37),Z3501⟩,⟨Z617,(R Z1524 u62 62),Z2660,Z3710⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1656 u128 128),Z2841,Z3891⟩,⟨(R u85 Z1061 85),(R u37 Z1906 37),(R (R (R Z3207 u110 110) u122 122) u128 128),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u101 Z1932 101),Z3221⟩,⟨⟨Z188,Z4076,Z188,Z188⟩,(R u57 Z1239 57),(R Z2325 u110 110),Z3512⟩,⟨Z645,Z1533,Z2665,Z3718⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),Z2852,Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),(R u101 Z1987 101),Z3271⟩,⟨⟨(R Z352 u69 69),Z4101,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2424,Z3572⟩,⟨(R Z723 u110 110),Z1557,Z2685,Z3769⟩,⟨Z925,(R Z1760 u106 106),(R Z2907 u128 128),Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1169 85),(R u112 Z2046 112),Z3339⟩,⟨⟨Z491,(R Z4148 u51 51),Z491,Z491⟩,Z1433,Z2551,Z3635⟩,⟨Z782,Z1587,(R u101 (R u85 Z2736 85) 101),Z3829⟩,⟨Z989,Z1831,(R u121 Z2943 121),Z3941⟩⟩,⟨⟨⟨Z160,(R Z4053 u91 91),Z160,Z160⟩,Z1213,(R (R u42 (R (R Z2142 u10 10) u41 41) 42) u58 58),Z3454⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R Z4165 u62 62),(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,(R u85 Z1481 85),Z2637,Z3663⟩,⟨(R u112 Z813 112),(R Z1627 u28 28),Z2802,Z3868⟩,⟨Z1031,(R u37 Z1876 37),(R u57 Z3117 57),(R Z3965 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R Z3232 u59 59)⟩,⟨⟨Z287,Z4080,Z287,Z287⟩,(R u57 Z1251 57),Z2382,Z3519⟩,⟨Z657,Z1539,(R Z2671 u51 51),Z3724⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),Z2858,Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R u101 Z1998 101),Z3317⟩,⟨⟨Z400,Z4108,Z400,Z400⟩,(R Z1336 u122 122),(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3579⟩,⟨(R Z749 u11 11),Z1561,Z2689,Z3776⟩,⟨Z932,(R u43 Z1774 43),(R u57 Z2923 57),(R Z3924 u91 91)⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,Z1182,(R u112 Z2052 112),Z3395⟩,⟨⟨Z502,(R Z4153 u51 51),Z502,Z502⟩,Z1437,(R Z2563 u58 58),Z3642⟩,⟨Z789,Z1599,Z2765,Z3835⟩,⟨Z996,(R Z1843 u44 44),(R u121 Z3036 121),Z3946⟩⟩,⟨⟨⟨Z174,(R Z4061 u91 91),Z174,Z174⟩,Z1217,(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3488⟩,⟨Z604,Z1501,Z2643,Z3670⟩,⟨(R u112 Z819 112),(R Z1631 u28 28),Z2814,Z3875⟩,⟨Z1039,(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4002,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R Z3237 u59 59)⟩,⟨⟨(R Z297 u69 69),(R Z4090 u51 51),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u121 Z1280 121),(R u43 Z2400 43),Z3525⟩,⟨Z681,Z1543,Z2677,Z3747⟩,⟨Z901,(R u42 Z1727 42),Z2881,(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1145 21),Z2017,Z3322⟩,⟨⟨Z405,Z4113,Z405,Z405⟩,(R Z1340 u122 122),(R (R u112 Z2486 112) u128 128),Z3614⟩,⟨Z772,Z1566,Z2693,Z3813⟩,⟨(R Z959 u51 51),Z1810,(R u121 Z2935 121),Z3932⟩⟩,⟨⟨⟨Z150,(R Z4043 u51 51),Z150,Z150⟩,Z1191,(R u112 Z2057 112),Z3432⟩,⟨⟨Z539,Z4157,Z539,Z539⟩,(R Z1441 u91 91),Z2568,Z3651⟩,⟨Z804,(R Z1604 u91 91),Z2790,Z3858⟩,⟨(R Z1014 u28 28),Z1855,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z3955⟩⟩,⟨⟨⟨Z180,Z4065,Z180,Z180⟩,Z1221,Z2269,Z3496⟩,⟨Z614,Z1512,Z2647,Z3694⟩,⟨Z824,Z1644,Z2838,Z3883⟩,⟨(R u21 Z1046 21),(R u101 Z1898 101),(R u121 Z3150 121),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4007,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R Z3261 u128 128)⟩,⟨⟨Z334,Z4097,Z334,Z334⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2412 112),Z3566⟩,⟨(R Z719 u110 110),Z1547,Z2681,Z3754⟩,⟨Z920,(R u42 Z1732 42),Z2885,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4027 u51 51),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R Z2033 u48 48),Z3328⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u121 Z2516 121),Z3618⟩,⟨Z776,Z1572,(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨Z972,Z1819,(R u121 Z2939 121),Z3936⟩⟩,⟨⟨⟨Z156,(R Z4048 u62 62),Z156,Z156⟩,Z1199,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3437⟩,⟨⟨(R (R (R Z587 u10 10) u11 11) u44 44),Z4161,(R (R (R Z587 u10 10) u11 11) u44 44),(R (R (R Z587 u10 10) u11 11) u44 44)⟩,(R u21 Z1449 21),(R Z2591 u122 122),Z3656⟩,⟨Z809,Z1610,Z2794,Z3862⟩,⟨Z1020,Z1868,(R (R Z3101 u122 122) u128 128),Z3960⟩⟩,⟨⟨⟨Z184,(R Z4072 u51 51),Z184,Z184⟩,Z1227,(R u37 Z2284 37),Z3505⟩,⟨Z619,Z1527,Z2661,Z3712⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1657 u128 128),Z2842,Z3895⟩,⟨(R u85 Z1062 85),(R u37 Z1907 37),(R (R Z3209 u110 110) u122 122),Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
