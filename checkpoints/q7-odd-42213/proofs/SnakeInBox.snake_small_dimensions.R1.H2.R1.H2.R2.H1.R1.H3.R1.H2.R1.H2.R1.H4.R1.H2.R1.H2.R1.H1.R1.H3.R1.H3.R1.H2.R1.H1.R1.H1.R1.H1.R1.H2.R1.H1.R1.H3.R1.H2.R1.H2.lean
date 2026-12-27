import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2612643 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107044899) (lf 286725) (lf 286725)) (lf 1368103) (lf 13356277897) (lf 13577312605488242360368)) (node (node (lf 95118293082253) (lf 1925315) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 132506252353681) (lf 3187075)) (node (lf 47832446984211) (lf 103366241058964) (lf 1135030266031079580) (lf 3293515)) (node (lf 86441664369572614550798358) (lf 106115691372703) (lf 1908841) (lf 16912613392))) (node (node (node (lf 13221568645) (lf 139649252048936) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 1794255) (lf 2056371)) (node (node (lf 927837191354310790) (lf 126458199326806) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226767) (lf 52232641372183) (lf 3178765)) (node (lf 100615985488007) (lf 12819341499) (lf 123710025162911) (lf 3359079)) (node (lf 18144022437905) (lf 35738356260913) (lf 893035) (lf 15771828248))) (node (node (node (lf 10134610055) (lf 13087719478) (lf 10134610055) (lf 10134610055)) (lf 792726454291169416) (lf 6376005711) (lf 141304224653501)) (node (node (lf 12013756563) (lf 16107044971) (lf 12013756563) (lf 12013756563)) (lf 91882494582086001678942224) (lf 15101272277) (lf 3375401)) (node (lf 119307280507029) (lf 103916399665309) (lf 193520556818464) (lf 3482023)) (node (lf 88521357631641) (lf 1597507) (lf 1957999) (lf 10469859356))) (node (node (node (lf 9731907719) (lf 12885778496) (lf 9731907719) (lf 9731907719)) (lf 1417261) (lf 62128917192781) (lf 1148555359906676926)) (node (lf 99516071190661) (lf 7084346957107568115856) (lf 16980386011) (lf 3277117)) (node (lf 120409073901723) (lf 35738356244535) (lf 1892455) (lf 85771570872336)) (node (lf 123708011454609) (lf 56630687883271) (lf 140203773452463) (lf 10604077086)))) (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (lf 56627600613383) (lf 972891882010476680) (lf 132507192107185)) (node (node (lf 918828892453732493) (lf 2064579) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228259887) (lf 14295916691) (lf 3260675)) (node (lf 87421443301523) (lf 170428463505446) (lf 69825498701915) (lf 3424599)) (node (lf 122606218043535) (lf 140200686117023) (lf 7584161833) (lf 10200834072))) (node (node (node (lf 13221666949) (lf 1597620) (lf 13221666949) (lf 13221666949)) (lf 1035923583082487942) (lf 1053962173398220994) (lf 137454121795762)) (node (node (lf 6493974569610265067656) (lf 16913186902) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 1540282755446259734) (lf 3375385)) (node (lf 6715326495144419672198) (lf 12819325083) (lf 140202699612375) (lf 3178861)) (node (lf 53328528793617) (lf 1441187618913386528) (lf 1925347) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 1044931881915957384) (lf 7449862223) (lf 2089087)) (node (node (lf 15944596496403) (lf 17046683755) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783057) (lf 1008925627905638552) (lf 3162411)) (node (lf 119307817394325) (lf 139101174472885) (lf 17248821409) (lf 3449251)) (node (lf 88521357598865) (lf 1728707) (lf 69826572574799) (lf 139648446742556))) (node (node (node (lf 84122371432581) (lf 139650862661696) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 15101206735) (lf 141304358904033)) (node (lf 117110136348821) (lf 12550840499) (lf 16980336797) (lf 3350935)) (node (lf 981886983818403986) (lf 69823350956087) (lf 1612349146718330950) (lf 12080775184)) (node (lf 319523) (lf 15503843527) (lf 9372026984762366017710) (lf 139648580960286)))) (node (node (node (node (lf 1597587) (lf 14228455464) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 1044953874766004360) (lf 9445818464107210014928)) (node (node (lf 113809185431687) (lf 15034122336) (lf 113809185431687) (lf 113809185431687)) (lf 7449600047) (lf 14564368595) (lf 3449251)) (node (lf 100615985504407) (lf 105015642742935) (lf 53332690001951) (lf 3440987)) (node (lf 8191210140627843104910) (lf 105015642808479) (lf 16175145191) (lf 105563317338136))) (node (node (node (lf 2617319431) (lf 15436513382) (lf 2617319431) (lf 2617319431)) (lf 57727649128487) (lf 1712333) (lf 16980598971)) (node (node (lf 7674638256168252850312) (lf 15772418144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 999917878962077846) (lf 3522841)) (node (lf 1253401) (lf 9224227824150620029082) (lf 122609976598687) (lf 3211631)) (node (lf 53328528777241) (lf 106115557105825) (lf 16980517101) (lf 100066027552796))) (node (node (node (lf 22541666164743) (lf 16912924726) (lf 22541666164743) (lf 22541666164743)) (lf 10994736881380318609442) (lf 14966972615) (lf 210015244501054)) (node (node (lf 99516071190675) (lf 17047715966) (lf 99516071190675) (lf 99516071190675)) (lf 97318390276241) (lf 1827035) (lf 3326251)) (node (lf 972861642219094152) (lf 103915996946589) (lf 15906660517) (lf 3187075)) (node (lf 123708011454623) (lf 1745093) (lf 110621361574202983892762670) (lf 100066161770526))) (node (node (node (lf 11342520453) (lf 14362894422) (lf 11342520453) (lf 11342520453)) (lf 12685025453) (lf 123709085573265) (lf 141304224686273)) (node (lf 1237015) (lf 12550824083) (lf 16980385997) (lf 3522881)) (node (lf 10477894764999764770828) (lf 69823216705591) (lf 1612349146650951718) (lf 13087408144)) (node (lf 11611218085) (lf 15503777927) (lf 1974385) (lf 12885426211)))) (node (node (node (node (lf 2483101701) (lf 11275165736) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 1679555) (lf 9445818464106941382832)) (node (node (lf 113810124955783) (lf 16107864176) (lf 113810124955783) (lf 113810124955783)) (lf 16040468655) (lf 119311307415701) (lf 3383707)) (node (lf 118209782161559) (lf 104465886920854) (lf 69825364418591) (lf 3473761)) (node (lf 18144022470681) (lf 7084410014100092207262) (lf 16175145129) (lf 117657945423896))) (node (node (node (lf 9597689991) (lf 2064564) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929608) (lf 1679501) (lf 9372081034554964132026)) (node (node (lf 10403094675) (lf 15772467302) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 119311441764505) (lf 3227941)) (node (lf 1261021641035644936) (lf 1423171021246398492) (lf 8265145767599913156766) (lf 3342703)) (node (lf 35736342700049) (lf 1153027620231151776) (lf 139104396091565) (lf 14228357148))) (node (node (node (lf 9739988966106397196292) (lf 14228652096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532079) (lf 16040714383) (lf 1153061709118554334)) (node (lf 117110136283283) (lf 132503030833297) (lf 14967070931) (lf 3424567)) (node (lf 87421711769747) (lf 7084401006900703232156) (lf 129757943185572) (lf 3441023)) (node (lf 123708011454621) (lf 13758931077) (lf 140203907735759) (lf 14228373534))) (node (node (node (lf 11342651529) (lf 15436636262) (lf 11342651529) (lf 11342651529)) (lf 11611185293) (lf 14027432081) (lf 1157564759124213952)) (node (lf 47830836387863) (lf 103366241173668) (lf 14295867549) (lf 3342663)) (node (lf 12684894365) (lf 106115691405495) (lf 1071984270166999206) (lf 126453501706256)) (node (lf 99517413499013) (lf 127008023044231) (lf 62129856716849) (lf 14362001443))))) (node (node (node (node (node (lf 286727) (lf 2064419) (lf 286727) (lf 286727)) (lf 56628003282983) (lf 14564253833) (lf 13577312604388730732592)) (node (node (lf 112710479126669) (lf 16107044931) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 8855446076609906966672) (lf 3195139)) (node (lf 47832447049751) (lf 1499191) (lf 1135026967093543068) (lf 3342667)) (node (lf 88521357615255) (lf 140200686117047) (lf 7584161895) (lf 139647641436176))) (node (node (node (lf 10000375941) (lf 12215287862) (lf 10000375941) (lf 10000375941)) (lf 127005338427527) (lf 1925327) (lf 1859795)) (node (node (lf 88520417992845) (lf 14362173526) (lf 88520417992845) (lf 88520417992845)) (lf 16040583343) (lf 188022797295686) (lf 3211535)) (node (lf 118208171532423) (lf 12685107379) (lf 140202833862863) (lf 3424615)) (node (lf 35736342749209) (lf 1441187619047702576) (lf 909419) (lf 131951596797976))) (node (node (node (lf 11208351879) (lf 14228570166) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957412) (lf 7449747535) (lf 17249050813)) (node (node (lf 14161240211) (lf 16108052592) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 123709622493337) (lf 3424553)) (node (lf 88520954929289) (lf 139100906021045) (lf 1585320401457250336) (lf 3252619)) (node (lf 88521357631633) (lf 581699) (lf 69826572574823) (lf 15771861020))) (node (node (node (lf 92919001325703) (lf 15772155968) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 53331750395921) (lf 141304359002353)) (node (lf 117108257235077) (lf 8855301943827497320616) (lf 15101288605) (lf 3326269)) (node (lf 837756402579759250) (lf 69823350956091) (lf 61029942616103) (lf 86871082516496)) (node (lf 8264866511433774596240) (lf 12027664488512300269574) (lf 131407143362735) (lf 15771877406)))) (node (node (node (node (lf 1597573) (lf 105564391079976) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 1044949476048404616) (lf 141303419347153)) (node (node (lf 918828892453707908) (lf 17046683715) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 14698602707) (lf 3293443)) (node (lf 100615582834835) (lf 170428463505430) (lf 53332690034719) (lf 3473751)) (node (lf 7010483411371519295630) (lf 105015911309471) (lf 16175145191) (lf 92369177608216))) (node (node (node (lf 13221798021) (lf 1736884) (lf 13221798021) (lf 13221798021)) (lf 1035927981531652230) (lf 1679437) (lf 3080296)) (node (node (lf 7674566190327676371080) (lf 139652339056726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622121) (lf 999917878962176198) (lf 3424537)) (node (lf 7895918115861830975622) (lf 16845889723) (lf 122610245099679) (lf 3260781)) (node (lf 53330676293663) (lf 106115691421873) (lf 2056427) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 12214689846) (lf 13356032135) (lf 13356032135)) (lf 1044931881915941000) (lf 14027448519) (lf 69826438225983)) (node (node (lf 15944596496389) (lf 17047576702) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607919) (lf 1794139) (lf 3244331)) (node (lf 720660063086346376) (lf 106115557073053) (lf 9445746397715736690848) (lf 3473785)) (node (lf 106113677910169) (lf 1859779) (lf 69826438291535) (lf 10603487262))) (node (node (node (lf 9731907717) (lf 1736771) (lf 9731907717) (lf 9731907717)) (lf 7315365933) (lf 16174948559) (lf 141304358904001)) (node (lf 117110136283269) (lf 12148170899) (lf 15101239501) (lf 3375425)) (node (lf 981886983952621714) (lf 35738356146207) (lf 1612349146718330918) (lf 100065222246416)) (node (lf 1351717) (lf 13893165191) (lf 8855513644349823500462) (lf 11274616867)))) (node (node (node (node (lf 106662426886276) (lf 117659019165736) (lf 106662426886276) (lf 106662426886276)) (lf 100617059377319) (lf 647235) (lf 9445818464107210014896)) (node (node (lf 96217938927759) (lf 15436775526) (lf 96217938927759) (lf 96217938927759)) (lf 91277957943850287122137102) (lf 14295916693) (lf 3482023)) (node (lf 118208171548823) (lf 104465887019174) (lf 69825498701903) (lf 3318163)) (node (lf 8191210140627843072142) (lf 140200551833775) (lf 132506789404841) (lf 10201096216))) (node (node (node (lf 2617434119) (lf 1474667) (lf 2617434119) (lf 2617434119)) (lf 57727112241161) (lf 15906513101) (lf 17114816731)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695672361) (lf 999917328870719638) (lf 3522845)) (node (lf 13745439023113) (lf 1548349) (lf 140202699579551) (lf 3244399)) (node (lf 35736342732817) (lf 141300197728433) (lf 16175177933) (lf 105563585773596))) (node (node (node (lf 13745036271621) (lf 139650191573046) (lf 13745036271621) (lf 13745036271621)) (lf 1433773) (lf 16040714439) (lf 1720444884026638398)) (node (lf 117108257235091) (lf 132503030833321) (lf 1794259) (lf 3522863)) (node (lf 972865490711134344) (lf 139100905971885) (lf 15906709701) (lf 3219847)) (node (lf 88521223381137) (lf 14295801989) (lf 140203907735783) (lf 105563719991326))) (node (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 132505178595473) (lf 141304224555201)) (node (lf 30238247673875) (lf 837769598330101906) (lf 15101173917) (lf 3547567)) (node (lf 10478020867438799962124) (lf 69823216672815) (lf 131407277777063) (lf 14228258832)) (node (lf 99517145063557) (lf 127008023109831) (lf 62129856946257) (lf 548899)))) (node (node (node (node (lf 9463472261) (lf 15771959336) (lf 9463472261) (lf 9463472261)) (lf 127005875314855) (lf 1794253) (lf 9445818463007429755056)) (node (node (lf 113811198828687) (lf 2064596) (lf 113811198828687) (lf 113811198828687)) (lf 12819226791) (lf 14295802005) (lf 3178761)) (node (lf 100615985488019) (lf 855784546461073558) (lf 123710025195735) (lf 3490145)) (node (lf 18144022470673) (lf 9371810785588751548590) (lf 1908905) (lf 123155503644696))) (node (node (node (lf 10134560903) (lf 17047126142) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331913224) (lf 15906480269) (lf 17249050875)) (node (node (lf 14161191059) (lf 131956831289446) (lf 14161191059) (lf 14161191059)) (lf 62126769446953) (lf 15101272279) (lf 3227943)) (node (lf 1261025489527685128) (lf 106115557187765) (lf 9371954918371161129118) (lf 3375473)) (node (lf 53328528744465) (lf 9445602264933595480224) (lf 16980484301) (lf 117658213859356))) (node (node (node (lf 9740061023700435124228) (lf 117660629778496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1925295) (lf 8781650092566125265038) (lf 1153061709118554302)) (node (lf 86321931657349) (lf 106114751733905) (lf 14967070875) (lf 3473719)) (node (lf 102815008792731) (lf 9298023808194401632412) (lf 127558517031076) (lf 3506559)) (node (lf 106113677861009) (lf 14295801989) (lf 140203907735727) (lf 117658348077086))) (node (node (node (lf 6198790635083801870468) (lf 876611) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 16175079633) (lf 1157564758318907584)) (node (lf 30238247673863) (lf 103366241173652) (lf 16980287645) (lf 3162443)) (node (lf 10537312397) (lf 106115691405471) (lf 1044962122311188646) (lf 9664552976)) (node (lf 12148121765) (lf 8486466157489704943750) (lf 62129454063665) (lf 15033172003))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683683) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239321546759) (lf 15637995657) (lf 141303419363565)) (node (node (lf 112711552868493) (lf 16107724912) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 14430150867) (lf 3227907)) (node (lf 47832446984199) (lf 34638307581975) (lf 1826911) (lf 3211601)) (node (lf 105014166282391) (lf 106115691307167) (lf 62129454243881) (lf 85772107743256))) (node (node (node (lf 11074117765) (lf 12886376512) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 1794243) (lf 1859763)) (node (node (lf 97317584773263) (lf 15772336214) (lf 97317584773263) (lf 97317584773263)) (lf 16040452239) (lf 188022797295638) (lf 3277077)) (node (lf 118209782210711) (lf 12685107355) (lf 123710025097375) (lf 3457383)) (node (lf 53328528793625) (lf 1441187619047702560) (lf 1941739) (lf 16912678936))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 8560081976655523119240) (lf 6375989319) (lf 16980484285)) (node (node (lf 7748434236364146507923) (lf 2064491) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 14564368537) (lf 3457321)) (node (lf 119307817394327) (lf 106115557138605) (lf 193520556703776) (lf 3375481)) (node (lf 106113677910173) (lf 1614019) (lf 62129856897103) (lf 131951865233436))) (node (node (node (lf 10268778631) (lf 131954281152576) (lf 10268778631) (lf 10268778631)) (lf 7315267629) (lf 62128917192721) (lf 141304359002337)) (node (lf 117110136316053) (lf 8855234388183685070992) (lf 16980336853) (lf 3277119)) (node (lf 981871590655615122) (lf 35738356211759) (lf 57731273252903) (lf 9663963152)) (node (lf 8265006124671490523280) (lf 12027736546106338197510) (lf 140203773255855) (lf 131951999451166)))) (node (node (node (node (lf 1204359) (lf 11274838056) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 1044953874094915720) (lf 141303419347121)) (node (node (lf 9961593097067841052678) (lf 17047249022) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 4228243495) (lf 14430134419) (lf 3326211)) (node (lf 118207768879251) (lf 170427993604118) (lf 53332690001999) (lf 3490135)) (node (lf 8191075032088930599054) (lf 140200551866551) (lf 1908967) (lf 12080840728))) (node (node (node (lf 7231862348606289805445) (lf 14362771542) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 7315529805) (lf 17114833147)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688745) (lf 999917878962176150) (lf 3473689)) (node (lf 7896026205551489900690) (lf 12550824091) (lf 140202699612319) (lf 3309933)) (node (lf 18143888220177) (lf 106115691323553) (lf 1941613) (lf 92369446043676))) (node (node (node (lf 7305658333200028598407) (lf 15772074038) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385069) (lf 14966989007) (lf 210015244632158)) (node (node (lf 1243008891726479364) (lf 16913399920) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 132503030849681) (lf 6376087579) (lf 3260715)) (node (lf 7969714099905612644488) (lf 139101174472877) (lf 1892579) (lf 3506553)) (node (lf 123705863954585) (lf 14295867589) (lf 110620845065368920025317422) (lf 92369580261406))) (node (node (node (lf 92919001325701) (lf 1736899) (lf 92919001325701) (lf 92919001325701)) (lf 7315234829) (lf 14027448465) (lf 141304358772929)) (node (lf 6641530511650192507012) (lf 12550856883) (lf 16980386005) (lf 3440961)) (node (lf 1286173) (lf 69823350956079) (lf 1612345848116068390) (lf 105562780467216)) (node (lf 1315075282931302404) (lf 15503909063) (lf 9372026984762365821102) (lf 1474595)))) (node (node (node (node (lf 872488965) (lf 123156577386536) (lf 872488965) (lf 872488965)) (lf 96218610196615) (lf 12175328519692063703106) (lf 8892402629997261095088)) (node (node (lf 113810124972175) (lf 1736811) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 117112149942421) (lf 3514795)) (node (lf 100615582834823) (lf 104465887019158) (lf 69825498701855) (lf 3375457)) (node (lf 8191210140077751713934) (lf 140200551833759) (lf 15638257833) (lf 13087473688))) (node (node (node (lf 4764917767) (lf 1925300) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331929636) (lf 1679557) (lf 17114816699)) (node (node (lf 1204243) (lf 16913268832) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 123709622509781) (lf 3490079)) (node (lf 10330320810210796666888) (lf 35738222026781) (lf 140202699514015) (lf 3285391)) (node (lf 53328528777233) (lf 869299194305052832) (lf 16175177901) (lf 10469531676))) (node (node (node (lf 22541666164741) (lf 12885450816) (lf 22541666164741) (lf 22541666164741)) (lf 1532077) (lf 16040845519) (lf 141304358756543)) (node (lf 99516339626131) (lf 106114751766673) (lf 2056411) (lf 3178801)) (node (lf 972865490711117960) (lf 139100905971869) (lf 15906414757) (lf 3359103)) (node (lf 106113677893785) (lf 1613957) (lf 132507192058063) (lf 10603749406))) (node (node (node (lf 10268844169) (lf 15033983072) (lf 10268844169) (lf 10268844169)) (lf 15906250925) (lf 15101206733) (lf 141303419248833)) (node (lf 47830433718291) (lf 103915996995749) (lf 16980385949) (lf 3227975)) (node (lf 10478020867438799912972) (lf 69823216672799) (lf 131407143297191) (lf 117657408552976)) (node (lf 12148088997) (lf 118211393151111) (lf 62129856913489) (lf 1597475)))) (node (node (node (node (lf 10000343173) (lf 131952670539816) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 1925325) (lf 2056419)) (node (node (lf 783713206245908614) (lf 17047388286) (lf 783713206245908614) (lf 783713206245908614)) (lf 11745419407) (lf 972894631594852500) (lf 3211529)) (node (lf 118208171532435) (lf 4228358203) (lf 123710025162959) (lf 3514795)) (node (lf 35736342749213) (lf 9371810785588751483038) (lf 16175145129) (lf 126454038577176))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 97318121824421) (lf 1695823) (lf 16980599021)) (node (node (lf 10403111059) (lf 16913317990) (lf 10403111059) (lf 10403111059)) (lf 62125695639569) (lf 123709622509721) (lf 3309863)) (node (lf 1261025489527668744) (lf 106115557187741) (lf 1843297) (lf 3441009)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 16980484269) (lf 123155772080156))) (node (node (node (lf 84122371432583) (lf 123158187999296) (lf 84122371432583) (lf 84122371432583)) (lf 1925307) (lf 1712209) (lf 1153061709118423230)) (node (lf 99516339658901) (lf 132504104607913) (lf 16846119067) (lf 3506487)) (node (lf 120407194837147) (lf 9298010295745849426076) (lf 129757540286628) (lf 3539327)) (node (lf 123705863905425) (lf 1630279) (lf 132507191861423) (lf 123155906297886))) (node (node (node (lf 9887797121270329483268) (lf 1925187) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 15101206673) (lf 1157563658807279808)) (node (lf 47830433718279) (lf 99517749035156) (lf 16980222109) (lf 3195211)) (node (lf 6936696433977169445004) (lf 140200686117051) (lf 1071984270166769830) (lf 15771762704)) (node (lf 12148056197) (lf 14027382981) (lf 13577312605488510992464) (lf 15435874339))))) (node (node (node (node (node (lf 1106053) (lf 12080971816) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 1044953874766020804) (lf 132507192107217)) (node (node (lf 918828891648401540) (lf 2064451) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 14698586323) (lf 3252619)) (node (lf 84023517546408279781031942) (lf 1396149973036613654) (lf 53332690034775) (lf 3359063)) (node (lf 122606352326807) (lf 140200686117039) (lf 7047274537) (lf 86871619387416))) (node (node (node (lf 11074183301) (lf 1474627) (lf 11074183301) (lf 11074183301)) (lf 819750800968704134) (lf 1925339) (lf 1728691)) (node (node (lf 114910844690577) (lf 131955757547606) (lf 114910844690577) (lf 114910844690577)) (lf 8781505959783715618958) (lf 188022327394326) (lf 3277079)) (node (lf 118209782145159) (lf 16845873339) (lf 140202833862815) (lf 3539303)) (node (lf 35736342749201) (lf 1441187619047604256) (lf 1958123) (lf 139648178307096))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 1044928033423917192) (lf 7449731143) (lf 1153060609606910140)) (node (node (lf 1220629) (lf 2064619) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 15101272217) (lf 3522857)) (node (lf 119307280507017) (lf 106115557138589) (lf 15101321377) (lf 3424633)) (node (lf 123705863954589) (lf 1630403) (lf 62129856897071) (lf 16912711708))) (node (node (node (lf 11342520455) (lf 16913006656) (lf 11342520455) (lf 11342520455)) (lf 4094009381) (lf 12396644407632502292496) (lf 141304359002305)) (node (lf 99516339626117) (lf 12282405043) (lf 14698586269) (lf 3326271)) (node (lf 981886983952629915) (lf 35738356211743) (lf 61029808136231) (lf 92368640737296)) (node (lf 303139) (lf 14430101703) (lf 9372026984762366017742) (lf 16912728094)))) (node (node (node (node (lf 1597575) (lf 13087604776) (lf 1597575) (lf 1597575)) (lf 88858040197222780681601030) (lf 1044953874766020744) (lf 132507057660081)) (node (node (lf 87420906365063) (lf 14363033686) (lf 87420906365063) (lf 87420906365063)) (lf 7449468967) (lf 14698569875) (lf 3350935)) (node (lf 87421443301511) (lf 1396149973036613654) (lf 69825498701911) (lf 3539287)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 15638257833) (lf 100065759117336))) (node (node (node (lf 1543577607) (lf 15033860192) (lf 1543577607) (lf 1543577607)) (lf 26940786663433) (lf 14027432133) (lf 16980599003)) (node (node (lf 7674638256168252850316) (lf 15033262176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 972895731106496662) (lf 3490073)) (node (lf 7896026205551489900678) (lf 16845856923) (lf 140202699579599) (lf 3342701)) (node (lf 35736342732825) (lf 141300197744817) (lf 1639370194860736556) (lf 12080873500))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 385059) (lf 16040730831) (lf 210015244632126)) (node (node (lf 86321931657363) (lf 139654083887216) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 190221820583962) (lf 3309867)) (node (lf 972865490711134356) (lf 139101174472861) (lf 15638225061) (lf 3539321)) (node (lf 106113677910161) (lf 1679557) (lf 110621361578709332567638062) (lf 12080889886))) (node (node (node (lf 10268778629) (lf 14362001475) (lf 10268778629) (lf 10268778629)) (lf 11879686309) (lf 132506252353743) (lf 141304224686305)) (node (lf 7822122132367603810436) (lf 12282388627) (lf 15101239453) (lf 3506497)) (node (lf 85835946946058649289785356) (lf 69823350956063) (lf 13208364209916567142438) (lf 9664225296)) (node (lf 99517413531813) (lf 14430036103) (lf 9372022478413690945710) (lf 12214255651)))) (node (node (node (node (lf 1409359877) (lf 126455112319016) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 1695949) (lf 9445818464107209818288)) (node (node (lf 113811198713999) (lf 1925332) (lf 113811198713999) (lf 113811198713999)) (lf 12819243183) (lf 14564368533) (lf 3547567)) (node (lf 118207768879239) (lf 100617260679318) (lf 69825364451415) (lf 3440993)) (node (lf 1318945) (lf 140200551768223) (lf 1974505) (lf 14228324376))) (node (node (node (lf 4765048839) (lf 16107602032) (lf 4765048839) (lf 4765048839)) (lf 10920940888539839889416) (lf 1941709) (lf 16846119099)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 14564384981) (lf 3522847)) (node (lf 1261025489527685140) (lf 35738221912093) (lf 9371954918371161194702) (lf 3309935)) (node (lf 53330676293661) (lf 1153027620231151792) (lf 139104396091597) (lf 13087506460))) (node (node (node (lf 22541666230281) (lf 13087801408) (lf 22541666230281) (lf 22541666230281)) (lf 1925293) (lf 14966972559) (lf 140204578824383)) (node (lf 117108525670547) (lf 132504104607917) (lf 1794203) (lf 3359031)) (node (lf 1269787) (lf 139100905906333) (lf 129757943185604) (lf 3383707)) (node (lf 123705863938201) (lf 14295867589) (lf 132507192058031) (lf 13087522846))) (node (node (node (lf 11342585993) (lf 15435874371) (lf 11342585993) (lf 11342585993)) (lf 12684992677) (lf 16174948557) (lf 1157564759124345056)) (node (lf 30238650343447) (lf 103915996881045) (lf 16980287693) (lf 3293511)) (node (lf 12684861595) (lf 96114251522628260181950494) (lf 1071984270166999238) (lf 123154966773776)) (node (lf 11342749829) (lf 127007486173319) (lf 62129856913457) (lf 1736739)))) (node (node (node (node (lf 11074084997) (lf 16912810024) (lf 11074084997) (lf 11074084997)) (lf 100617059360903) (lf 1695939) (lf 2056403)) (node (node (lf 927837190414786694) (lf 123159664394326) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 1761367) (lf 3326217)) (node (lf 118209782145171) (lf 4228341787) (lf 140202833862871) (lf 3539297)) (node (lf 53328528793629) (lf 1581121) (lf 1925227) (lf 10201423896))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 92919941079177) (lf 5436465223) (lf 17249050861)) (node (node (lf 14161207443) (lf 139653412798566) (lf 14161207443) (lf 14161207443)) (lf 62126769446929) (lf 14564384921) (lf 3326247)) (node (lf 88520954929301) (lf 139101174472891) (lf 193520556818512) (lf 3457393)) (node (lf 53330676293649) (lf 1153027620096835744) (lf 9298240007368015970476) (lf 126454307012636))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 128655344124076) (lf 62128917192783) (lf 1153061708313116862)) (node (lf 117108525703317) (lf 132503030800529) (lf 15101288661) (lf 3522871)) (node (lf 102815008776339) (lf 1564735) (lf 129757942939812) (lf 83572547584016)) (node (lf 123708011454617) (lf 56630687948871) (lf 140203773452495) (lf 126454441230366))) (node (node (node (lf 86321394720901) (lf 1597547) (lf 86321394720901) (lf 86321394720901)) (lf 15906349229) (lf 16174948497) (lf 3162371)) (node (lf 47832447000599) (lf 846776247694688404) (lf 1008926177527169180) (lf 3244363)) (node (lf 1302559) (lf 106115691372719) (lf 1071983720075411622) (lf 131951059927056)) (node (lf 810742502202318980) (lf 14564253893) (lf 13577312605488510992432) (lf 1925155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x234e0ce83670749 0x23564248583109d 0x235e35587490e2d 0x39c0fc83510601) (w 0x2366173831483f3 0x236e07381f30601 0x97a46ec3750ca1 0x12a21bec37d070e)) (q (w 0x4ec35486990e0e 0xbea470c51111bf 0x14bc25548e3868e 0x239e3ab870691cb) (w 0x1c2c34987250ad9 0x1c2e3ab86d68d27 0x23ae18588e98d52 0x145446e48ed826e))) (q (q (w 0x23be07f813691bb 0xbfa478c5c30c9d 0x187c32c48f383ea 0x23de47386a891eb) (w 0x1d6432848f9894a 0xc2a348c7090d22 0x1d5c3aa48fb8206 0x56406a817c91fb)) (q (w 0x424087801291ff 0x240e08184a69203 0x1464482c6910949 0xf9c25849078206) (w 0xf4c24e49098a3a 0xbb40b4490b81d6 0x16c441c490d85de 0x16c444d490f906e)))) (q (q (q (w 0x7340a949119132 0xdec1c2825e9227 0x245e0e58152922b 0x157a48cc1f5048d) (w 0x1caa48dc3d103ea 0x1d5c38a472b8e6a 0x224248fc755123b 0x1802490c4c7098a)) (q (w 0xfbc02649238b06 0x249e1ca8314924b 0x155a494c3d10819 0x24b61e8892b8b62) (w 0x1c1a497c4c510b1 0x24c6251891d923a 0x15ea499c21b0af5 0x1c7438d493587da))) (q (q (w 0x12ba377c6ef0e37 0x1a543ad493787da 0x24ee31686469273 0x194249ec3ef0961) (w 0x1d5c375493f86d2 0x250e38586ea9283 0x1ee24a2c1ef04bd 0x97a4a3c7af01ca)) (q (w 0xdf444e4949859e 0x394403494b912e 0x1d5c39d494d9022 0x208c07288428e77) (w 0x20ec072889c929f 0x20dc072889892a3 0x1b3c389870092a7 0x97a4aac251082a))))) (q (q (q (q (w 0x86418b49578bb6 0x256e17582fa92b3 0xb741db495d81b2 0x25861f7801292bf) (w 0xef24b1c1ef0601 0x1b424b2c1cb0712 0xc62368c2510d1e 0x25a61c089678432)) (q (w 0xd240f7837d076d 0x25b61af83a692d7 0x25be06e80df1055 0xb9c17d4947928e) (w 0x1034217840e92e3 0x25ce137825e885f 0x4a4bac3ef095d 0xd5417d497785de))) (q (q (w 0xc624bdc0e912f3 0xe3412f497d8426 0xe9c4a0875492ff 0x25861e389609283) (w 0x260644881df10b1 0x1bb43a3c7490e8d 0x261628d893c9307 0x261e16e8671077d)) (q (w 0x1842390c7570e41 0x1b3c12849898b62 0x734293854a8d9f 0x1cee39d87549317) (w 0x26362e186531246 0x263e2ca821d0491 0x19324c8c4530bdd 0x1d5634c85050eaa)))) (q (q (q (w 0x86c1f88977062d 0x264e0fa824492ef 0x265616781ef0495 0x265e34c87070949) (w 0x266e2a189998e2a 0x4343ebc7d70025 0x1f6a4cec113022e 0x26764ce88711202)) (q (w 0x240643689010fb1 0x266a4cfc2e712f1 0xb74124499b8a1e 0x250c1d249a18b3a) (w 0x26961e8849c9347 0x54a4d3c0750299 0x250c18349a980ea 0x26ae2198556860f))) (q (q (w 0xc224d6c3690611 0x14da4d1c3691346 0xf442ad49af89b6 0x26ce31b86289363) (w 0x1c224dac1ab0f0d 0x26de3ac87098e92 0x26e60d5836f074d 0x1c1e34c87070945)) (q (w 0x1b624ddc62d0cb1 0xc2436cc7590e92 0x9ec2df49bd8ca2 0xc024dfc5570ab6) (w 0x15642ad86410932 0xd4c12f49c183ea 0x271632183009387 0x270a361c7490d85)))))) (q (q (q (q (q (w 0x70c48649c38686 0x271e18a8193032a 0xc324a2c94505f9 0xbf234cc6990dae) (w 0x143c25149c985ce 0x27362dd85569397 0x273e17886310c51 0xe6a4e8c1fb05f1)) (q (w 0x274e0c9818d0652 0x312346c68f0d19 0x9dc12f468f85d6 0x236417e82fb0716) (w 0x1c7438649d585ce 0x256e06a895a93af 0x97a4ecc35f0ca1 0x18bc31449db85da))) (q (q (w 0x277e1bc83b893bb 0x27862a086ef0749 0x1502498c9310a81 0x24742a049e3837a) (w 0x1a5436e830c923b 0x18d412f46958e1a 0x238607c88e093cb 0x150a358c6970d61)) (q (w 0x11742a249e788ca 0x1a1c342800493d3 0xa6c14a83b68d0b 0xa6c14a83ba8d0f) (w 0x27b602b813a93d7 0x1ce24f7c48b1365 0x3c409b49f18da2 0x8844ed831493e7)))) (q (q (q (w 0x27de17382f893eb 0x1b7a363c6970d8d 0x1b7e18486978d2e 0xed24fcc21704bd) (w 0x7ec4fb49fb85b6 0x1b2e365825093fb 0x10524ffc35f0cc1 0xcec12f46ff8dfe)) (q (w 0xd441a0825e9403 0x188419389449407 0x1d0439f49458b56 0x97a38cc7190e7f) (w 0x12344e74a0585a2 0x282613b82fa940f 0xc3a505c5bd0ab1 0x6c43d94a0d81ee))) (q (q (w 0x23a409d4a0f837a 0x19fc0024a11861e 0xdd4506467f8d02 0x28361c083b48d03) (w 0x1b12509c695094d 0x285635686c58e82 0x23de47788f7094d 0x1c3638689390c99)) (q (w 0x196a49cc1b10a81 0xd7c46c4a178706 0x27962d589e49433 0x4ea50dc52d0cc1) (w 0x73c1da4a1d81f6 0x23860d288e0943f 0xcc2355c7490d55 0x24744e54a2185da))))) (q (q (q (q (w 0x18b432d491d8a1e 0x28961af830e9447 0x272a513c6eb0751 0x12142564a2987ba) (w 0x28b62fc85429457 0x129a517c3db0ab5 0xe543304a3181e2 0x28d628284ac9467)) (q (w 0x208251bc3d10821 0x18a251cc8130a1e 0x31251dc48905de 0x198206bc0d702b2) (w 0x1bbc2a24a3d871e 0x1b5c3ab86c0947f 0x1b5e1ba89068d83 0x28f23abc29d0151))) (q (q (w 0xae41d449078c6a 0x6440848168947b 0xd145004a418326 0x290e13b835a9403) (w 0x1dda522c1fd05f9 0xc1c1d34a4780ae 0x2926242849c860f 0x292e28c836f0ca1)) (q (w 0x10ce30c84330c25 0x2802526c29d0141 0x293e1de83b90592 0x191c1dc85bd06f9) (w 0xdf2528c62d0692 0x294e1dc83bf05aa 0x191c310826f05f1 0x24c058427584ea)))) (q (q (q (w 0x295e2e1864c94ab 0x1d6239dc73b0c01 0x1c0954a598e92 0x178412f4a5b8012) (w 0x297e28e84aa94bb 0x2986245851b0955 0x47c531c48d095d 0xefc137830094cb)) (q (w 0xe0c28f865c94cf 0xd244638a0094d3 0xcf41a5825e94d7 0x1240258316867b) (w 0x29b622985ec8697 0x1cf2537c54d0af1 0x15ac39185ff0e92 0x29ce01e815294e3))) (q (q (w 0x3840aa801f05f9 0x29de16583bc94eb 0xef41df837f0679 0x97c19e89de94f3) (w 0x277e53c82d70596 0x1c8a53dc5ad0c8d 0x1d043924a5994b2 0x1d06290854a8e4b)) (q (w 0xc5414a81150451 0xe243e74a7d8626 0x2a061ee857e94ff 0xbf417d83211485) (w 0x245414a83bc9487 0x2452541c3451402 0x2a161dc83bf05aa 0x24541648093054d))))))) (q (q (q (q (q (q (w 0x2a141a28a011506 0xdfc16b825e9507 0x2a1e1dc83bf06f2 0x2a2610083dd0af5) (w 0x1d12545c2210625 0x165c30c4a8d91ce 0x1292548c47b151f 0xde412f4a93951a)) (q (w 0x2a5e0ad8330952b 0xc4a4dbc9b70949 0x12d45154a998706 0x7400f83009537) (w 0x2a7e2e08576953b 0x191a534c66d14d1 0x191c4634aa18b62 0x224a551c5ab0b4a))) (q (q (w 0x25ca552c8990b86 0xfc2bd4973852e 0xc041748972954f 0x1272554c3bf05f6) (w 0x189417c4aab81ca 0xbf2557c559155b 0x12145554ab18c4a 0x2ad614c865a9567)) (q (w 0x12c2346c68d0009 0x162c2bd4ab78a3e 0xf418b4ab98a9a 0x2af611283169577) (w 0xe7255fc1fd0601 0x174c114439d8642 0x2b0632d83130bb6 0x25fa561c5970c35)))) (q (q (q (w 0x9641ad497f8726 0x2b1e14f8312958b 0x2b2631683930cb6 0xb9c46c829b062d) (w 0x2b36318825f1597 0xe7646c8acb0739 0xbf2567c3f1081d 0x170c2ff4a099412)) (q (w 0x2b4e2e0866095a3 0x55256ac0e11489 0x1bcc3784ad78a92 0x2b664bf88d88de3) (w 0x26de28c89b71495 0xbec56589d50739 0xaf43d1439d85ce 0xe0c46c49d58ebe))) (q (q (w 0x2b7604a845a95b7 0x2b7e1738ac91385 0x4b2570c9e50cb5 0x3ba096c12f001a) (w 0xc4a097c00d000e 0x1d243914ae3808e 0xd3419f825e8e47 0x94c12c835c8e93)) (q (w 0x1d2414c8a2295cb 0x2ba62a6857695cf 0xc62575c0210939 0x1bcc35b4aed8702) (w 0x2bbe4c183a68d6f 0x197c32e85db13c9 0x292c1b7894095e3 0xb9c08889269283))))) (q (q (q (q (w 0xd1416b83be95e7 0x97c1c7865c95eb 0x16943234af793ca 0xee417d8aa90c42) (w 0x14643284aa98692 0x29360218a4c95f3 0x17ba31cc5ab0c71 0x169c2f345ef8b4e)) (q (w 0xfee1e383fa8bcf 0x17a22f5c5a70bd5 0x12ec48445e98b4e 0x17b62d385ec9213) (w 0x26422dfc5a50b7d 0x12e455949918b4e 0x29b62d38a6c9567 0x16ba471c0dd11c5))) (q (q (w 0x7a410745af8b42 0x8460f48210841f 0xf921f1c3c307c5 0x168c2e743e58786) (w 0x17462d185d08b9f 0x7b22e6c5a30b99 0x4844b441ed83ce 0x263e033898e92d3)) (q (w 0x2a1213ac35304e9 0xf1c4bb4a85839e 0xece1d98ae692ef 0x12541c1cf1505) (w 0x1a0c002468b8d16 0x1634480048d07 0x942344c6c904a1 0x1b4c14942518d9a)))) (q (q (q (w 0x1b2637d84148527 0x1052366c6fd0829 0x1c0c20a46d38e02 0x133e38884ce882b) (w 0x1ad2357c71d0d5d 0x1bcc35946b58e3a 0xa4e37982928d67 0x1b22344c7510d11)) (q (w 0x1d4c34146c98ea2 0x1b363a986cc8d07 0x1aea35cc7430d71 0x1d0c37a46bb8e86) (w 0x1639a80048de7 0x1bda128c73504a1 0x1c4c34546f58e26 0x1b4e38986d28d17))) (q (q (w 0x1afa373c6e90dcd 0x1ba434f46bf8dd2 0x1b8e37486e28d3f 0x4a374c8810025) (w 0xf24009441f883e 0xf161e280128793 0x4a37bc7f50025 0xf0400946fb90fe)) (q (w 0xf1e1e380128783 0x4a1e5c3cb0025 0x109400944198832 0x1bf64078012884b) (w 0x4a380c86d0025 0x2224009470390ae 0x1c4e44680128e23 0x4a38ec8850025)))))) (q (q (q (q (q (w 0x2104009473590e2 0x1d4643c80128e87 0x4a3a9c7950025 0x20a4009479590ea) (w 0x1dc63b880128feb 0x10a2009c7b70025 0x2c21440118022 0x3e00784288017)) (q (w 0xeca214c9f50631 0x199c52843b38756 0x11ec2cb8a368f6f 0x11ec1ea8410901f) (w 0x42c1e248298b2e 0xd9c47d4841822a 0x21b634b830a90af 0x16d41ad48718eba))) (q (q (w 0xc0417e855905d2 0x21d62cc81f51562 0x18d4504835b05f5 0xbac17e48798c42) (w 0x25fc18a487f83ea 0x22164c183a49103 0x222606980e30df9 0x223641b85c31061)) (q (w 0xb9c47dc1f305f9 0xecc1c383bc93eb 0xb5454a43b38e92 0x28de1df83b90592) (w 0xb24528c37f0779 0xee254aca370e92 0x12dc24e43b38766 0xa5c15080a895cf)))) (q (q (q (w 0x2bf601382f895f7 0x97a57fc62d0cb9 0x1a1216ac2d50592 0x14243284b0181e6) (w 0x117c23084149607 0x2c1e06a8700960b 0x2a5a584c0cb0279 0xb543188b0b85d2)) (q (w 0xaec1d44b0d8776 0x16842d185fe961f 0x7a40f382349623 0x2c5608e80c49627) (w 0x3540ac82eb091a 0x41c00286a6962f 0x1b4c39685ae820f 0x1cb648f85408d4f))) (q (q (w 0xc5258cc0f30615 0x2c6e17381250702 0x150258ec6c50e95 0x14cc57f4b1f8a12) (w 0x214c1c487d09643 0xe041c187e89647 0x13c11d4b239646 0x2c9e04a80ae964b)) (q (w 0x2ca619c82510dc1 0x1a92595c38915fd 0x81c2b64005800a 0x36407583c08d4b) (w 0x2cbe1f58408965b 0x1a2a598c3e711c9 0x443814b338192 0x1c4a59ac00b001e))))) (q (q (q (q (w 0x2cde465800b001e 0x2ce603f806b0165 0x151259dc66715fd 0x3ec5804b3d88c2) (w 0x2cfe07b830a9603 0x60249ec1231279 0x23f432846b78d6e 0x25d609189749683)) (q (w 0x24ea5a1c5310961 0x20448a4b458cce 0x2d26063813c968f 0x12b25a5c3ed0955) (w 0x26ea5a6c485096e 0xe5457f4b4f8cc6 0xedc1a28af096a3 0x1c425a9c66b0706))) (q (q (w 0x3325aac127023e 0xd42b64005800a 0x11142248568819b 0x11261a48970888b) (w 0x1d3a019c0330199 0xd244fb40cd8d62 0x220c338885496af 0x168c3264b59910e)) (q (w 0x2d761b1865096b7 0x2d7e331866710c9 0x2d7c4348671119d 0x219c33588d096bf) (w 0x18aa5afcb5f119a 0xfb42bb40cd819a 0x2d8e2e9859116c3 0x144c2a184430c99)))) (q (q (q (w 0x2d9e01583c496cb 0x19f250ec0511439 0x2da632e86610ba6 0x24da5b5c5d30cc1) (w 0x1c425b6c485096e 0x1d2c3154b6f81d6 0x285411d4b718d8a 0x260c3154a15827a)) (q (w 0xc6a5b9c3a91307 0x14142584b75824a 0x218c59a4b7781e2 0x2de62898650966b) (w 0xc325bdcb4d10d5 0x13ec3d44b7d81ee 0x14025c0c7d916ff 0x24ea5c1c49d086a))) (q (q (w 0x1e025c2c3530b72 0xc6a5c3c76109f6 0x441e34b898402 0x2e3637986fe9717) (w 0x2e3e15582b10d9d 0x2e462eb82210af1 0xe0c5a982d715e1 0x3c39a4b538cd6)) (q (w 0x2e4e45280110016 0x1982372c6e506ed 0x3644d24b958c3a 0xfbc09384ae972f) (w 0x2e6e37883a49733 0x1aae35586ed0749 0x2bc25cec70b0615 0x2b825cfc66b06fa)))))))) (q (q (q (q (q (q (q (w 0x19ac16b82cb06fa 0xd1c074897095c3 0x12dc2428b4a9743 0x3c41ee84b09697) (w 0x4ec47486809747 0xfb4207468181ee 0x1b6446e48e98b22 0x2e96318864691bb)) (q (w 0x2342396c72d0ca1 0x191a5d3c7e70a2a 0x2ea612f89c30b72 0x1c9a5d5c00f16cd) (w 0x142437f47278d2e 0x4459b4bad8a26 0x14cc3ec4b379196 0x1bbc2a04baf913a))) (q (q (w 0x222c29987d48ddf 0x293c1518a009763 0x293e0e78a851506 0x97a541c4630a89) (w 0x232a16bc2d70596 0x2ece2d385ab0cb2 0x4a5c2cb8506f9 0xc025dac0e901d6)) (q (w 0xfbc5c54bb7868e 0x3c38e4b8b87ce 0x1baa5dcc8c30022 0x3641e34bbb973a) (w 0x2efe242890a977b 0x103a5e0c3ed0961 0x1c7c2a24bc380c2 0x2ed606c8bb4978b)))) (q (q (q (w 0x89a5cec3691739 0x2f1e2bd8577053e 0x2f26030847f081d 0x2f2e207842f0905) (w 0x862078021080d 0xbea5e6c0d90939 0xa8c2f54afd95fa 0x2f4657f89bb179f)) (q (w 0x2f4e1f781270961 0x19325eac48d0791 0x196a48fc541123e 0x270a5ebc5db072e) (w 0x126c17f4bd99596 0x1b06360823697b7 0x2f7607b83670615 0xc22222c4450a85))) (q (q (w 0xc325efc3650416 0x10fc2b4420d841a 0x111622284438886 0xc4a5f0c2b50751) (w 0x14a42554be38426 0x2f9e38d874c97cb 0x2bc058801b0115 0x2fa607883188037)) (q (w 0x11a42a54beb8402 0x2825f7c52517db 0x22a020c4570082 0x9cc011843902f6) (w 0xfea011c0ab0162 0x3840aa40a188a2 0xd14533417b80de 0x2aa2533c66d06fa))))) (q (q (q (q (w 0xe0c1d94bf18ce6 0x1d2416b8a508767 0x2b82543ca87067e 0xf45534ae18ba6) (w 0xc5c01e8150954f 0x26664cc854097e7 0x191a5fac1190959 0x18245a24bf78b7a)) (q (w 0x288c2ed8749076e 0xece33383b28c13 0x12c14f85750451 0x2fe63338a228aeb) (w 0x552543c671150d 0x11943014bfb80d2 0x2ffe03283c897fb 0x724600c10f02a5))) (q (q (w 0x170c3294c0380ba 0x2bd41be83b8980b 0x53c01d8154980f 0x302e558855a9813) (w 0x102a606c2e71489 0x141432e4c0f88ba 0x16d40fd85589823 0x6ac28885429827)) (q (w 0x305e2a68558982b 0x2b1a60cc54d0aad 0x48437e4ac78546 0x3ac5224c1b8236) (w 0x307e24284ae983b 0x2b8e1738ae311b1 0x17aa52cca590ad5 0x2bfc564857308aa)))) (q (q (q (w 0x2a641c18bf90c12 0x308602382288c13 0x308e2e082a90bfd 0xc4c05b80470df9) (w 0x39c5224c25862a 0x27461a289d0984f 0x30a60e782d50769 0x129a615c0250151)) (q (w 0xde44b94c2d91ce 0x30c614a8228985f 0x30bc4fb4c338632 0x30d623d861a985f) (w 0x27f254ac1e11529 0x11ec2a54c3786a2 0x30ee0f483089873 0x1d1261ec0ff094d))) (q (q (w 0x15343144c3f8e16 0xbec1758b669883 0x5743ea4c438602 0x6f409b4c458f6a) (w 0x6940d88c44988f 0x312605c83c0988b 0x312e28783690d21 0x197a626c3c31879)) (q (w 0x38c6244c4f8bb6 0x31460d489e69893 0x1e4a629cc3d10dd 0x12dc262886f187a) (w 0xf0c3a288e718ab 0x31561e18c5498af 0x2a3661e8a8d0c55 0x21da481c3c31205)))))) (q (q (q (q (q (w 0x220c2e7857116d6 0x104e44584130786 0xc9441381fd05fd 0xf042b8c169065a) (w 0x15c262cc0bd16d7 0x27c420945718012 0x21ec3f982bf056a 0x104e19982fa856b)) (q (w 0x129c18282b50752 0x1d1437888e70e42 0xd941af83c30e9e 0x2ea215ac36106d2) (w 0x18b443e8663189e 0x1fce1f48576860b 0x27c62a6887b8bbe 0xc14441858310ee))) (q (q (w 0x18ac2c084f70022 0x3040af8827056a 0xd7c43e85710782 0xda4445862d1892) (w 0xad6435888709f6 0x15c643e84f70021 0x7240c9809516d6 0x31641af82b50ede)) (q (w 0x21ac624888709f6 0x221c27d87b5036e 0x13ec3da42b590d6 0x24c462cc1b716d7) (w 0x21ac44382b50a0a 0x26c0c942b58786 0xba4175816898b7 0xccc27d882705f6)))) (q (q (q (w 0x31243a786f1074a 0x317e0fa830098bb 0x198c630c5d30cb1 0x16242c3888310ee) (w 0xd540b44c638c5a 0x203462f887f064a 0x3174315882718c6 0x1d6c3284c5d9892)) (q (w 0x272c287869098cb 0x141449846918786 0x222c43583c318ba 0x21ac62c82b50d22) (w 0x221c41f84d710aa 0x40c35b870e856b 0xd9c0d589030a22 0x20fc0ab82b50faa))) (q (q (w 0xf4455942b590aa 0x21bc43586b7904e 0xf0215ac873056a 0x102262cc0110016) (w 0x13b44354c5d87aa 0xad615a8c67910e 0x31a6192834702d1 0x31ae62483c1157e)) (q (w 0x30417d8349110d 0x2f1a624cc4918d6 0x161c43b83ed0a9a 0x53a635c80d0b02) (w 0x1e40a84c6d8396 0x1a961e186a498df 0xad44358c49104d 0x8cc31542b589ae))))) (q (q (q (q (w 0x1d14186813b1893 0x239c07f86970d62 0x12dc62a886f0e1e 0x1ed40d883d1093a) (w 0x221c63384fb10e6 0x16c449d4c7190d6 0xf040618c7098e7 0x2cb462f880d03fa)) (q (w 0x31c6443834910d6 0xba417584fb02d1 0xd245968c7105fe 0x316a638c88710d6) (w 0x149c32f4c5b8a4a 0x1e4c26b8c7098eb 0x197a638c83f056a 0x30f263bc5d90a6a))) (q (q (w 0x191a63cc74511ce 0x31ee2de862d069a 0x25e2638cc71104d 0xbea4bcc0c10172) (w 0x2e40b38c7d864a 0x104c1d24c7f8182 0x314a640c8550827 0x1d1462b88e7095a)) (q (w 0x15344d84c538786 0x203443b81f518af 0x18ac2c08c630b06 0x14d4182888318a6) (w 0xd7c1b4888b0ae2 0x30e0af80bd0186 0x19140afc3d10abd 0x160463581f505fe)))) (q (q (q (w 0x1d1c61e862b10de 0x320437586ed11ce 0x6bc63f886b0186 0x135c1e189790f6a) (w 0x215441f82b50f26 0x30405c888718e2 0x2cb417d40b9904e 0x5a41968325104e)) (q (w 0x2e443584d702da 0x2e6443886b16d6 0x269a060c4f710d5 0x1cc0a540c38392) (w 0x6c447b42b58392 0x1272182c0ff0786 0x1a944064571886a 0x6ac2a046a590ee))) (q (q (w 0x25e60d2854091ef 0x1972629c2b9074d 0x2cfa197c32f0652 0xda44784b3f86ea) (w 0x12ac02484ac98e3 0x32061fa84b098ff 0x320e1b381ab074d 0x15f2642c5b10ab1)) (q (w 0x2f3c32e4c878b82 0xf442ab4bcf8cb2 0x1a461b486909913 0x2462645c74d0c55) (w 0x21dc406821d00ce 0x2d6441385c30b12 0x1d6c31585810c9a 0x272c47389d70e8a))))))) (q (q (q (q (q (q (w 0x221a48cc3c30a1e 0x2464646c88b0cce 0x190c17d491990aa 0x13140728aab0c4e) (w 0x27140fa880c991f 0x311c31580c70b12 0x1c3c47386b10e8a 0x323c3c980ff187a)) (q (w 0x220c435882707a2 0x222c1e188870cc6 0x20fc05c89190d22 0xf442428ae69233) (w 0x1f52573c86b138b 0x2cc449e888b0a2a 0x135c2a0800f0a0a 0x12dc242887d0ae2))) (q (q (w 0x311c0638ae69923 0x324e18586dd0d5e 0x2ec464ac12316f5 0x324c1b383690faa) (w 0x20fc48c886f0172 0x14c40074bb18f26 0x12c427b84d71927 0x1f5409183ef096e)) (q (w 0x21ac333888b06ea 0x325e42a887d110e 0x14540c086b518c9 0x141464a4181834a) (w 0x1f5443886b58ca2 0x221c333888b0302 0x55c5d88855192e 0x20fc48c886f0172)))) (q (q (q (w 0x24dc43b41818f26 0x21ac2c18485096e 0x1ad25d8c62b16b2 0x23f407b87d5192e) (w 0x32340788bb10e8a 0x13740b446b590aa 0x3c45bd4bb18c62 0x2dee48c886f0302)) (q (w 0x14cc00780c10cf1 0xe7c5bd84db0a62 0x60407b87d50d6a 0x20fc05c887d0f26) (w 0x60648c886f0a7a 0x59400783f51685 0x209c072857109ae 0x21ac24284b909f6))) (q (q (w 0x1ad608b800d10fa 0x12c426d8c9302c9 0x2dee00683ef09ee 0x60443786b5110d) (w 0x3a0c0c0b91232 0x1ad626d853509ee 0x340b4832d18f9 0x13ec41380e509ae)) (q (w 0x246605c886b110e 0x317a632c7450c55 0xbea63ec8870692 0x280412f8499065a) (w 0x8542058bc9065b 0x268423f89950096 0x2f26033887d0b3a 0x240c0638c9110dd))))) (q (q (q (q (w 0x1ac4473871b026e 0x18ac3a787450e9a 0x6945e488830b06 0x263c3ea887701ee) (w 0x240e43e82db149e 0x21bc2c083ef1251 0x1d1c6268c550c56 0x24a638a871711ce)) (q (w 0x854207832d0815 0x16744d089950096 0x150c22e84651106 0x240c3b781bb1252) (w 0x284a196c87d00ce 0x237c47387451892 0x237e1e180ff189a 0x1840548b470775))) (q (q (w 0x1dbc047815b05aa 0x6ec3ea8c690f6a 0x65c0d28c450362 0x2692481c00d10fa) (w 0x12dc358804f1692 0x21bc38f8929090a 0x203448188df0a82 0x14c449e432d865a)) (q (w 0x1e4c196882691bf 0xcbc1c48162865b 0x12c2197c4fb15fe 0x3c1fac3f5096e) (w 0x48c43e84d709ee 0xcbc44585150faa 0xcbe4438505001a 0xc1440680c718f9)))) (q (q (q (w 0x13ec31587b518c6 0x222c3a28887104e 0x21bc626850f11ce 0x1e4c1968505065e) (w 0xfbc259430590d6 0x18c40b581230c3e 0x3a196c4dd001a 0x5ac196853109fa)) (q (w 0x21f431884dd1762 0x13ec435432d801a 0x14c4060800e865f 0x21f426d832f02ca) (w 0x48c1fa40c1801a 0x10dc0b284ff001e 0x3443e864709ae 0x12dc5bd41658a7a))) (q (q (w 0xc940b1812310d6 0x304006887d02ca 0x2e40c08887065a 0x2bfa060c887065e) (w 0xc2c3ea835f0d6a 0x222c34b886b10ae 0x3fc62686910e1e 0x215444380c110de)) (q (w 0x60448c8793060a 0x2e641f80b910fa 0x21ac05c84ed10e5 0x306290893c8173) (w 0x102205cc0b9110d 0xe920b1c475079e 0x186a0b2c3670346 0x1234062418185ba)))))) (q (q (q (q (q (w 0x31608680d105d6 0xc164848985001d 0x3162196c63105ad 0x16c45d2432f801e) (w 0xcbe43e832e87eb 0x320226dc2970c2d 0x58c18244dd822e 0x58e032811707de)) (q (w 0x2692182c2810b7d 0x15342ad46918912 0x240e1b483a28d6b 0x2466226844f0cbd) (w 0x101a4c2c3e9080d 0x1c2c5ee498f87a2 0x2d1e1b4830a932b 0xf025a4c27f0b7d))) (q (q (w 0xaec3004b7b81a6 0x2ec62468936974b 0xc2a5e4c3690c9d 0xd545504c4581e2) (w 0x11ac30c4c498c5a 0x186c227861298b3 0xb5c197859718c7 0x2a841fa862f09ee)) (q (w 0x31a6435887d0b62 0x2d646348349104d 0x2d6642a85f1110e 0x31a641f8c55177d) (w 0x31a263ec3db0abd 0x31f2634c86b11ce 0x31ac44381f30b62 0x31a43a2862b0b02)))) (q (q (q (w 0x23cc6354c6990d6 0x1d140b2862b0666 0x1f544ca883f0dd6 0x31a41e082eb162a) (w 0x2d6441f80b9165a 0x24da05cc86b090a 0x15020b2c87718aa 0x20fc62a893d0a0a)) (q (w 0x21cc5ac81bd10d6 0x1c6c5ee87d518ce 0x2e45ac883f0e9a 0x246a479c8e70e16) (w 0x161c0b249378b02 0x16c40918937101a 0x18ac5ee88870faa 0x20fc38588e711e6))) (q (q (w 0x2e4435848516b2 0x5961e88c188173 0x24dc406858710ee 0x18ac2c088870b62) (w 0x2e643580b90e8a 0x270c40682c71325 0x18ac550804f0466 0x18b410085970276)) (q (w 0x221c35887450cc6 0x1c3c473888b1426 0x21bc62680ff1896 0x20fc43e83c30172) (w 0x319c4398b59037a 0x27a420440b9904e 0x1ed40d883d11252 0x2cb41f5849709f6))))) (q (q (q (q (w 0x13dc272832f104e 0x21cc41f886b110e 0x162464548f398ce 0x19c09e880d0d5e) (w 0x31c59688f3009e 0x6c441380b91106 0x221c43584fb0f6a 0x21da479cc6710e6)) (q (w 0x16042c1840b07d2 0x1514315804f08ba 0x1ac438a87450276 0x313407f870f11ce) (w 0x6c44798ae710de 0x13ec27b832f0f6a 0x21ac1e8888709ca 0x21cc41f80b91106))) (q (q (w 0x1adc3c940b998ce 0x165c4c746b78172 0x184a387c3e708d6 0x2dec4d248f38bba) (w 0x188c1f5801f1253 0x155c2af84070822 0x2dea49bc4c507a2 0x10344d2801f00ca)) (q (w 0x155c2af844b0c46 0x24de1e884c5126e 0x19403788f51251 0x101c206844d089e) (w 0x1962494c3d1098a 0x264e228898f88a6 0x1042494c62d1252 0x6d43b7807508da)))) (q (q (q (w 0x18fc494888b123a 0x13141e183d1126e 0x13ec3da86b710de 0x21cc27b84e5065e) (w 0x2e605c879318ce 0x16042cd858d0d49 0x160431587450e42 0x102205cc83f0172)) (q (w 0x12c4032832f889a 0x2e444346a5822e 0x1ade28885408173 0x21aa3b7c9190c2d) (w 0x122c25640b98172 0x20fe31185568f6b 0x54a48ec0d30d21 0x24de08a892980ca))) (q (q (w 0xbea4cac11517e5 0x209c17380e517b2 0x2e443e886b110e 0x209c0718c0c95cf) (w 0x42c1e080b910d6 0xf0605c8ae7022a 0xc5a573c0790821 0x39417e4b158436)) (q (w 0x2d6620d853a965b 0x2dee1e185110945 0xbf25ecc0e50891 0xc6a5f9c1f501a2) (w 0x165c4c44c0d872a 0xc5a60cc47b0cde 0x7d44e44c4d85ce 0x126624c855a98ab))))))))) (q (q (q (q (q (q (q (q (w 0x1c02633c06b0811 0x225c007800b0022 0x2c2e1c78b0a98d3 0x31ae06880e10e01) (w 0x12c425683f917a9 0x7d417482f897ab 0x2526161894898fb 0x1044229803f07f5)) (q (w 0xac0ff4c81880e 0x322e2ab82770057 0x91a646c3550f65 0x270c17b824b052a) (w 0x15b4147820e9923 0x1534499420f8ad2 0x2b762368adc9927 0x1d4a4dac1bd1369))) (q (q (w 0x1e84005800f0022 0x122406c868e992b 0xca619481688d1f 0x325e2348475001d) (w 0xc2a64cc97f1445 0x32763858c9b81fe 0x2ee6461800b1771 0x6325f2c48b17c9)) (q (w 0x13140aa4c9f8652 0x1d40a54ca180f2 0x46425e84b09947 0x324e2c78c92897b) (w 0xa9615284590bd5 0x1292652c43f07c9 0x1cc3f54ca78a1e 0x32a615f82bb0eca)))) (q (q (q (w 0x1bda655c1cd02a9 0x1bda656c2fb016e 0xb9c08a810b15aa 0x48407386f6995f) (w 0x68c0d787cb0f56 0x1aac09b4cb1816e 0x32ce1bf8be28d57 0x20043fe85c30ad5)) (q (w 0x16040f485970b1a 0x23ea65ac7450e42 0x12dc5df48fb81d6 0x12f628f84bc977f) (w 0x2d5a656cafd1959 0x32e64018cb783ea 0xafc120805f0ec9 0x1bdc5b982150552))) (q (q (w 0xbe406c83331386 0x1eac0db81f518aa 0xb9c3ff897b11f6 0x32e43f888030b02) (w 0x17e3fb85991002 0x1ffc3318adf1541 0x199c304497b8c5a 0x1b1c58982bb0fe2)) (q (w 0x25ec400862b0e9e 0x200c2c082e70ffe 0x18aa02fc05f0fd6 0x160402f8805196a) (w 0x182615e8b1280bf 0x1e224bdc4ed0fed 0x200402b8a8703be 0x79c0f48609046e))))) (q (q (q (q (w 0x1ffc3398a950eca 0x1fec4bd88029973 0x38437b405f80be 0x3643fb4cbb81a2) (w 0x1bdc47d87f6997b 0xc5c10c8cbd197f 0x741234cbd85ce 0x26dc4024cc183e6)) (q (w 0x7bc617897f0fe2 0x91c12487cb05ee 0x49c01d81210ff2 0x1ffc1888cc10dee) (w 0xbde05b80f100be 0xbdc1898047197d 0xbde1738cbd016e 0x4aa188c0f9136d))) (q (q (w 0x3152095c219017a 0x155420542f785ee 0x20043b2847f0c2a 0xaec15c804f07ba) (w 0x1c8458982370ada 0x18ac3a787450d8e 0x15563f581e703d2 0x1552537c22114dd)) (q (w 0xa542aa4c2f852e 0x29bc3fe8c2f0626 0xbf440184490fe2 0x17c17b82e7158e) (w 0x161c53787fc8aab 0x17c1738ac70aaa 0x29ba2aac2f70fd6 0x17c1738cbd958e)))) (q (q (q (w 0x1bdc07587f6997f 0x2b2c2aa80b7043e 0xbe419986aa9983 0xdfc3f88cb1185e) (w 0x1e24660831306be 0x2b1c56580f1195e 0x1554063805f05ce 0x1fac65f87fd0b0e)) (q (w 0x33409b455585ee 0x30be07287f68d57 0x200a399c6f30e65 0x11fc30a8cb18b62) (w 0xae42e088010eca 0x2c4c2b582a90576 0x1d3c3a286c70e42 0x24b43fb4cbf83d2))) (q (q (w 0x2774008492d9006 0x155c5b383cf091a 0x24b24eec5b10ab2 0x161c3fe854d00be) (w 0xbdc3f585891002 0x12040ee80b096cf 0x76c20987f09983 0x2be43fc4413832e)) (q (w 0xe0425f88050f96 0x1d9415c87f115b6 0x30bc0a8814b0826 0x1bc417388d906be) (w 0x13c589874511fa 0x18ac3a786c7046e 0x1fac5b381e703d2 0x1f2a209ccaf05ee)))))) (q (q (q (q (q (w 0x1fec0908137034a 0x112465c8cad018e 0xb9c3ff8a011006 0x1ac42aa82f70fd6) (w 0x2d9c315874f0d8e 0x2be607884130f12 0x1fec657c66f1005 0x174c40284a50a1e)) (q (w 0x1ff423f86150c36 0x1fc415d8cbf1002 0x239c02f80f115f2 0x1d9458982a90e8a) (w 0x8dc209878900ae 0x7a4315874f0d8e 0xbdc3f58b6703ce 0x1fec287864c9987))) (q (q (w 0x20142e0874511fa 0x1d9423f86150ba6 0x79c0f4823700ae 0x2c4c15d88010552) (w 0x32fc3fe874f0d8e 0x2d9c3c4862b0fe2 0x17c17b87eb0826 0x200423f861b195e)) (q (w 0xaa402f87f10576 0x1e2402b87651626 0x1d3c36382370826 0x2d9c0f381e90c56) (w 0x200a657c2f70fd6 0x28643284cb99972 0x2d9c315874511fa 0x1fec2878adb100a)))) (q (q (q (w 0x286656d88051972 0x1d3c3638cc3195e 0xbdc3f58b670c56 0x1b1c57c8a18995f) (w 0x1fac5b3862b0e9e 0x32c44004a1985ee 0x286457cc7f10576 0x1d3c3638b13195e)) (q (w 0xbdc3f58b670c56 0x23640938cac9433 0x9ec656c25f06f2 0x1ffc50082e713ee) (w 0x1b1c5898af90aaa 0x1fac5b3862b0e9e 0x9ee50c87f905ee 0x12ec11289dd0cf1))) (q (q (w 0x23a45b185d51572 0x1ff233cc3ed0a9a 0x170433c88e98ad6 0x200423f861b0c2a) (w 0x1ffc0f487f10576 0x7ec65646798552 0x1ffc33c8a0113ee 0xbdc3f5805f05ce)) (q (w 0x1fe413d8b670aaa 0x1e2402b87651432 0x2c4c11b804f0826 0x1d3c3a286c70e42) (w 0x1fac0f381e90c56 0x4f202fcb6705ee 0xaec589427b80ae 0x1c942b542f78b12))))) (q (q (q (q (w 0x189c17e44138db6 0x19e663e89488aab 0x1b6e4e18cbb1885 0x2ac455680791921) (w 0x7d43ff85b10ab2 0x85c10e86da8e4b 0x1b6e2a682470ab6 0x26b44eec70b18c9)) (q (w 0x7d44d887f69433 0x160c55cc7fd0a9a 0x85c1214af98b02 0x7d463e825f1292) (w 0x16242c187eb0ffa 0x1ffc2d885bd1002 0x12925b1c5810692 0x7ec50546958d2a))) (q (q (w 0x32464ee830c96cf 0x2c82656c3491541 0x2df461d87cb06be 0x15344964b7d83d2) (w 0x16042c387fd125b 0x16244004caf8c56 0x288a657c62b195e 0x1a7c02c4cb98ba6)) (q (w 0x2c4c2e782b90e72 0x15ac2b683df046e 0xc00081e90b0e 0x1d3c363824f03ce) (w 0x1d92000c7450e42 0x117423f8543037e 0x1704250859d1312 0x1c840f4856b0ada)))) (q (q (q (w 0xe3a6871b0e8a 0x1fac00185810e49 0x1fe407f87890002 0x1fec1b387cb1642) (w 0xd7c40285f112f6 0x1fbc3a78697061a 0x1fda000c1e900be 0x160465887eb1236)) (q (w 0x4001c62b195e 0x20143168cad0fe2 0xc61f8c3a8003 0x17c3f7800103cf) (w 0x18ac2c0892c8003 0xd7c61d870b0e8a 0x201400087fd1972 0x26b2000c05f0fde))) (q (q (w 0xcb41db424f83d2 0xcb61a487ff195a 0xa392c0e518bd 0x79a48dc70b0e8a) (w 0x17c3f7832d06be 0x1fc448d824e83cf 0x17c3f7800103ce 0x160c55c87ea8003)) (q (w 0x18ac2c081e78b12 0x1b6a127c0011002 0x1fac3fe807903ea 0x1ffc2c085890b06) (w 0xeda196c0011002 0xbdc15487f10692 0x1b1c00088011626 0x1d3c34b8c3b06be))))))) (q (q (q (q (q (q (w 0xcb402f87ef049e 0x85465d82b48db7 0x32a415f82410eca 0x1eac0db8b730552) (w 0x1ffc19989c306aa 0x4400897b0ff6 0xcb40f4830d01e2 0x1f2c36d87eb03ea)) (q (w 0x1d3c34b8c3b06ce 0xcb602f87ef049e 0x1fac1968c2f18bd 0x19e41db432d8db6) (w 0x1fac19687f10692 0x1a5c61d835f0db6 0x1fbc3ff824f0e9e 0x277461d424f80be))) (q (q (w 0xedc323835f16c6 0x31f417c89490c42 0x17c3f787ff03ea 0xaa41db432d8692) (w 0x1b1c61d8b1306be 0x32bc2c4874f0d2e 0x1fbc1a4832d0fd6 0xcb6000880100be)) (q (w 0x20046578b1d05ed 0x19e619687f10002 0x201407f8b7d0ff1 0x1b6e0f489ad061a) (w 0x1c2c3a28af90c55 0x1fc433c87eb0db6 0x1fbc1278789065a 0x6000880100be)))) (q (q (q (w 0x93e23281bf0a89 0xcb60fa859b155d 0x279a33cc54d16c1 0xaa450f46db836a) (w 0x18263048b130eca 0x65c0e789e70ec9 0x1fe44e08a349237 0xed407f8cb51236)) (q (w 0x3944a486270f12 0x317c63e82f9155a 0x1f2c30487eb03ea 0xc341af837501e2) (w 0x1a5c363871b1876 0x1fdc315874f0e9a 0x7a41a48667100a 0x1fec02f87ef0ffe))) (q (q (w 0x902304c00112f6 0x13c29984b30096 0x3fc09e86f70ff2 0x31c07580d90c4e) (w 0x72418082f90f12 0x3c43f587cb03ea 0xc3417b876506ce 0x1b1c38d824f1876)) (q (w 0x1d3c3a686970d62 0x7a4315867b0fee 0x25ec3fd805f0fde 0x18243f885f10002) (w 0x1c8c2b5491b832e 0x31f41628a04925b 0xbdc12787eb0eca 0x1d3c3a686c70e36))))) (q (q (q (q (w 0x25ec3fd87ff0c56 0x246e30487f11236 0x17c4000897b0cf5 0x1fe429981929313) (w 0x1e2437b80ff011e 0xc0407280eb01b2 0x1fac3b287cb03ea 0x93c1af836701e2)) (q (w 0x1c6c61d830d05ee 0x1d3c3a686970d8e 0x246c4c4862b0fee 0x1fec02f87ef03d2) (w 0xbde30487f112f6 0x7a42e085e111d1 0x15ac2fc85448def 0x1bdc15382170ffa))) (q (q (w 0xe943e5835f0126 0x1c6c3f5876511a6 0xaec15f86f10e42 0x1d3c3a2874d0552) (w 0x6dc0f4862b16e6 0xa9c4d18804854f 0x270c1aa87ab036e 0x18243f882f70666)) (q (w 0x17c3f787ff03d2 0x2012153c97b0ff6 0x19c433187f11432 0x1fbc0f482a71002) (w 0x19ea153c00100be 0x1d14000897b0006 0xe7c0f489ad0e16 0xe402805f0fde)))) (q (q (q (w 0x16243f58b630659 0x41a486711002 0x198c0f3880080bf 0x160402f87f10006) (w 0x197a000c001054e 0x17e2e080038a0a 0x295a0f3c6d90c9d 0x440141e98a0a)) (q (w 0x77c0728ca08003 0xbde2448b96854f 0x29da196c33b18f9 0x301c57a8a0106fa) (w 0x1bde26289a48c13 0x31623b2c1a50d6d 0x7dc12547898bb2 0x1f2e1ee8a308f57))) (q (q (w 0x2a823f5c3d11901 0x1a7c58247ef8cc6 0x312c653469f80b6 0xb1452a47f181fe) (w 0x1fe61b783a48fef 0x150a3fdc50f13c5 0x1ffe28287fd88ba 0x1292000c0010fd9)) (q (w 0x4345d847ed81e2 0x774240854a9003 0xf061e087929007 0xc12020c1890081) (w 0x12ec06041898876 0xc163338c7a8183 0x31aa3c9c6631971 0x131448e480581ca)))))) (q (q (q (q (q (w 0x200625f880091d3 0x3122407c4c1101d 0x12dc387491b8cc6 0x21e631688788e1f) (w 0x25aa0b1c4bf02c5 0x1684353491d8cce 0x182633586088d4f 0x2a524b5c66b1709)) (q (w 0x714586497b8ce6 0x268e1758bf29313 0x298a4c4c34f1311 0x7bc5ab49c1816e) (w 0x40658b329403 0x28660088baa940b 0x8261048051046d 0x186a50fc6651375))) (q (q (w 0x1562518c5b905b2 0x28d62d88aa10c3a 0x129a52ac0d910fd 0x23e409b4a6381ea) (w 0x29de18e830891f3 0x18a254ac0ff0271 0x30fc1854aaf8c5a 0x2bd60758bbc9573)) (q (w 0x174257cc1010619 0x3845fd4b0d851e 0x434068814e9627 0x130c0ef8154963b) (w 0xb42cc81889643 0xd241ed8a2f0aba 0x1b40f983011562 0x10942804b3381ca)))) (q (q (q (w 0x14444554b618832 0x143c3f44b638a2a 0x29aa5b1cb630fb6 0x2d8402382410586) (w 0x2ccc0a389a303ea 0x29aa5bec3470692 0x52c1d88241042a 0x268c0fa8b6100c6)) (q (w 0xd1c1a48b3301ca 0x178433049a396fa 0x3944d18c5e96fb 0x2e1628c84a49347) (w 0x8541204b978206 0x109c031894904be 0x189c1758b8316c2 0xcec1a381f505fa))) (q (q (w 0x39439283450692 0x1ea2120c9a31666 0x1d82392c763036a 0x1c96392819f0352) (w 0x268e2bf85a714b9 0x3c00580110ee1 0x9943534a5d8efa 0x2f82132c5fd0c02)) (q (w 0x12c2584b338372 0xfc2584b61808e 0x1cec3294b838076 0x29861f68a608e77) (w 0x19325d5c3d318cd 0x3e45c24bb18a2e 0x2ef637c83e4970b 0x19fa5f0c66516a1))))) (q (q (q (q (w 0x4341467f8002 0x1a36000868c8d07 0x1a2a342c0010d09 0x4367468b8002) (w 0x1b4600086d08d9f 0x1a22365c0010d95 0x412846898002 0x41e000810684a3)) (q (w 0x2e3a4aac00112a9 0x45944b8f8002 0x1600080049653 0x14e2000c0011601) (w 0x117430d4b0189a2 0x134429d4bf38552 0x301e62b88a097f7 0x15e233cc58d0cf1))) (q (q (w 0x30be2a6821b0b1e 0x9e430a84590159 0x2e6c3ae40ad8b72 0x19fe33f869a9737) (w 0x3c3ca469b80b6 0x30ee45880110016 0x30fe2db84770c21 0xe941d48361171d)) (q (w 0x134422a8c949893 0x10dc3338bf915fe 0x18aa62bc349168a 0x15aa39ec73d0e8e) (w 0x18ac10387450e42 0x315c182837c98b3 0x47c2564c578f42 0x10c42044c67891a)))) (q (q (q (w 0xf342b8801d18d7 0x6840d687a898f7 0x2d845c189249953 0x46418a4925822e) (w 0x4645154cad8c4e 0x32be07c88f89457 0xfe42bd4cb18346 0x12fc4d343f9843a)) (q (w 0x143428386fe934f 0xa2e14585cc996b 0xc64440821313b5 0x32e64bf866093b7) (w 0x234a140c2810111 0x250e1b3830b1286 0x2a025d9cbb30015 0x86c2bf4a818402))) (q (q (w 0x230c16e881a9977 0x16942d58646997f 0xeac1d78aa29987 0x2a8e2c58578875f) (w 0x1e82662c6271555 0x1bcc1f24cc781ba 0x1b7c3a746f38dfe 0x54c05b81548dbf)) (q (w 0x42c08a86e89993 0x333610383089997 0x32fe2c18587197d 0x225c2d485a51911) (w 0x20d41a48646999f 0x33462d285ab118e 0x3344669c671118d 0x81c189884c99ab)))))))) (q (q (q (q (q (q (q (w 0x45c3744cd78402 0x225a66cccc902a6 0x7ac2ae8cdb87a2 0x16142d485a5046a) (w 0x335a66ec81b1186 0x213412b81ff05ce 0x20d266bc81b040e 0x336c2ae8cd703fa)) (q (w 0xaa466e85a90b4a 0x16145b88cd5075e 0xebe40d8cd51186 0x8e266ac2290625) (w 0xf746074239840e 0xc4c6108314981f 0x2b8c1738cd49843 0x231c5358cc295c7))) (q (q (w 0x43c3744cd584b6 0x29ac3338cc299af 0x334266dc25b118e 0x55266ec8c70cce) (w 0x1cf44914cdf81c6 0x33443398c3b08ca 0xb6c52e82a9197e 0x170c20e84270846)) (q (w 0xb744618cdd1196 0x18a21d7c8c7075e 0xb9c2d485ab090a 0xa9e15382408b53) (w 0xb9265fc0ff0d31 0x2ef2670c5950b22 0x163445c4bbd8d1a 0x155a1d7cccf075e)))) (q (q (q (w 0x1292015c5590056 0xf7425141018202 0x34407086e899c7 0x374068816899cb) (w 0x335433984fe82d3 0x339e213841d118e 0x1f8a539c04714e5 0x14142888661072a)) (q (w 0x12a2674c5a70b56 0x1baa625c50f1896 0xf1a675c3a71682 0x74c0a680db019e) (w 0x33b6577862a81b7 0x232a663ccc70f85 0x16ac1af83690cc2 0x14cc3304cef8b4e))) (q (q (w 0x7cc3744cf19196 0x33c43f14cf38212 0x16ac1af836706d2 0x81c4d64cf18b4e) (w 0x1624d6c74f0d2e 0x41425340598cfe 0x6f41d3467f87c2 0x331e0db8cc699eb)) (q (w 0x33e06781090569 0xb8a67bc59b199d 0x96c12b8cf70b2e 0x12c212bcccf075e) (w 0x16a444b43af8226 0xd7c5f445a9906a 0x33e64d6862a97d3 0x331a67dc5c712a9))))) (q (q (q (q (w 0x39417d4cc7837a 0xda4438865299fb 0x26f267fc50f01fe 0x33fc2878c4b0ace) (w 0x3362625c0ff06d2 0x2c7458986e900ba 0xd1c3e1405d83b6 0x1bbe37783a89627)) (q (w 0x285e2d385ab142d 0x2d32668ccd110c5 0x334c4314cd9824a 0x172c3264cd39186) (w 0x334c66845cb8a26 0x334e2cb861499a3 0x46c06b4cff88fe 0x1df206bc48905de))) (q (q (w 0x6f40dc88b10902 0x16942d38cd28903 0x1c6c4f488c304ae 0x33440de862b0e9a) (w 0x230c463866f1162 0x16046674d018f42 0x225a680cd01199f 0x11ec30b4d0389da)) (q (w 0x95c2d285a71a02 0x1c6c2a24d059186 0x34263158d078e9a 0x11742408d051162) (w 0x340430986170b02 0x230c12b85a50b4e 0x193a240c7a119a2 0x10fc2514cd186c6)))) (q (q (q (w 0x231c68188b09a03 0x119e02b84669163 0x340e09e80550d15 0x1f0a682c6d11609) (w 0x1932685c1b109f6 0x342c24085430be6 0x34222f9c7a1118e 0x1f0a686c4810b12)) (q (w 0x9ac06384fb02ea 0x1a9c25b89a504da 0x1acc43e8d0d08c2 0x14244638d0b0e9e) (w 0x143c45284850a26 0x23f43a6871b0be6 0x16243d0862b0e8a 0x206c45888970902))) (q (q (w 0x170c33c88b882eb 0x1d2c39f85a70bfa 0x9b624085890c56 0x17ce3a6871b0a81) (w 0x343e2c48d0d8c56 0x231c44b8d0b0902 0x2d2c45c4d0b8f42 0x9b44524d1195a2)) (q (w 0xdc466c884c84db 0x11842fc89550c9e 0x344415682b304da 0x143c28a88a50fc6) (w 0x342c28285090a26 0x21f42cf8175112e 0x1d2c39f874511fa 0x206c2c488b10c56)))))) (q (q (q (q (q (w 0x1c6c4f141758902 0x16243d0862b0e9a 0x9b624088b11036 0x169c1368bf910c5) (w 0x231c1af81751196 0x5d466e88ca84db 0x3d407e868c8a13 0x1426284886293c7)) (q (w 0x1d3c3788cd999ea 0x22c424085890c56 0x9b613687a11036 0x232c2d385ab13fd) (w 0x3364136850502ea 0x1e84315874f0de2 0x1204458881b0b12 0x5d415d850882eb))) (q (q (w 0x5d667b84811036 0x295a136ca930c55 0x14263a2848191fa 0x199c50b47a18c56) (w 0x143c67488ca93ff 0x3fc018830c942f 0xdb41b186ce8063 0x5d408888d89527)) (q (w 0x337600c868499b3 0xad40a58063013d 0x5a40ba842304b6 0x5d421389d3031e) (w 0x27e12d825d0736 0x5a620284010abd 0x5d466588fb112d 0x23f449f439b85ce)))) (q (q (q (w 0xd7c66c44018e8a 0x267c463440599d6 0x10140db8cc70f86 0x26e43f18401109a) (w 0x18ac3a786f10576 0x339a200c8b11196 0xb9c0ba8bd911c6 0x2e346524405918e)) (q (w 0x118422f82051396 0x14fc36f8c051606 0x167c1a483b506be 0x1c6c287825710fa) (w 0x2e5c3f181cb0e9a 0x1d1447e88b111ce 0x101442688c702ea 0x18ac287840110c6))) (q (q (w 0x1df2102c8b11196 0x117423f8543037e 0x16942d38cd31162 0x1c6c287840184ae) (w 0x230c458862b0e9a 0x238e40d82051196 0x218c463867119a9 0x206c10288c311c6)) (q (w 0x1d3438d8400840b 0x22e43d088c30c56 0x8141cd82e7162a 0xe6e45888cb0a1e) (w 0x1f8c04f81970a81 0x21345ce8b9701e2 0x14f429b839f0736 0x143c24f84270846))))) (q (q (q (q (w 0x1d3438d874511ce 0x81445888cb0c56 0x218c1208896813f 0x14f40ba8205013e) (w 0x225a04fc8351162 0x1f8a102c7c309f6 0x285c0ba8af311ee 0x1d3438d88351162)) (q (w 0xe6e04f88630c56 0x27c1cd89ff118d 0x8160db82048737 0x141467744019162) (w 0x1d3438d84010a82 0x22c41cd884d0c56 0x100410283a68803 0x18ac3a786f10576))) (q (q (w 0x6dc2a242059162 0x330c22e83550f86 0x81446186630c2e 0x27c12b85a50b4e) (w 0x18ac3a6871b106a 0x206c46382059162 0x33c46d8cd68803 0x331c3e182b506aa)) (q (w 0x33e0ba88b1036e 0x255245cc5411161 0xd8445c850d0a0e 0x2dcc1d28289056e) (w 0x1d3c378887d0b3e 0x18ac3a6871b167a 0xa26458839b109a 0x339415a8cf30601)))) (q (q (q (w 0x151422e80b1011e 0x1cc06782890666 0x93c40d877d0392 0x20d40ba8257040a) (w 0x215c3f1874d0e36 0x2134315874f0d2e 0x317a067c8b10736 0x33c46342058666)) (q (w 0x184a067c8631186 0x16942d386630b3a 0x33c20088c704ae 0x20d466d809f10c6) (w 0xd7c001409f813e 0x1a458b86e88007 0x1f8c3e1877d007a 0x6dc0df8cc70296))) (q (q (w 0x22c40ba81970356 0xa26442862a819f 0xad604f85a91149 0x1f8c3be8113134d) (w 0x65c0d581bf198e 0x33c445881750512 0xad4426809f114a 0xed215ac83510c6)) (q (w 0x95c0cb81b51626 0xe6e45885411162 0x1df40ed8a6b0769 0x18ac3a6871b0736) (w 0x20d40ba825704b6 0xad212bc2b506be 0x59c062439b880a 0x1bc0e581d50dd2))))))) (q (q (q (q (q (q (w 0x9740a8814f00ca 0x10060ba84bf084e 0x3743e181b50a81 0x12fc02e877d0802) (w 0x1d3438d81751162 0x17604f88a50c56 0x3c443642b5856a 0x95c31582b50e9e)) (q (w 0x95e41a839b109a 0xb9c18b80cf0a81 0x33e45881750232 0xad64588cc70a81) (w 0x65c0df89a70ef9 0x22c42a088b102ea 0x20d43a6871b056a 0x33c4622809f114a))) (q (q (w 0x1a5c38d80cf109a 0x27c452874f0e9a 0x174431862b106a 0x339455f86e880bb) (w 0x5d402e8117021a 0x95c199809f114a 0x33e22e840880bb 0x20d212bc26b0c05)) (q (w 0x6fc629405d80ba 0x169c2d58660856b 0x6321cdc05d0a0a 0x12e42564045808a) (w 0x22940ba8897090a 0x100602e8505013e 0xe6428a839b1195 0x22c412e825b0fc6)))) (q (q (q (w 0x199c463425b80ba 0x43437485051766 0x109c20e8423022e 0x1743f185151196) (w 0x464089825b1162 0x27c45281750802 0x3f409c405d999e 0x2e2411a409f80a2)) (q (w 0x5d62938be08273 0x129a12dc66515fd 0x9764f1868d07c2 0x64c021829d0451) (w 0x149c0e38c0d072a 0x128c223864c838f 0x10061ca87928737 0x3ba202c3491919))) (q (q (w 0x10762248b57004e 0x2cea211c0570475 0xb9c60644278712 0x167e42887e711a2) (w 0x16964288aed0fcd 0x169e3278567061d 0x16a62c8847b080d 0x2b0a2d5c0650e21)) (q (w 0x3744cf46e98b62 0xd2433983be8efb 0x1f8e15d8b108f87 0x206e4278af30fc9) (w 0x1e343d28c570f4d 0x234456d8850906b 0x218e02e8acc909b 0xee2436c2250af5))))) (q (q (q (q (w 0xdfc12f487d93b2 0x221602e831506f2 0x101a44bc1df0f85 0xee2452c47b0b2e) (w 0xdc432848b18702 0x136047804c86e3 0x22e62c585d315d1 0x230e3d8834f1079)) (q (w 0x1b2a463c05d12fd 0x157a159c2b3055a 0x1572465c5b10b2e 0x13d43d448e38c8a) (w 0xc844ab497f8fce 0x232c13b8af11376 0x255e02e862d1542 0x21724cfc4c71871))) (q (q (w 0x2cea4d3c66f0ce2 0x19cc45b49d38706 0x199c332885c93b3 0x27fc4ec886893ff) (w 0x15342e98aa293b3 0x2a8e1c1865c942f 0x20ba55fc2070add 0x22d4423885d16ae)) (q (w 0x2b3608a87109587 0x29145048ad90216 0x1e9442888d105ce 0x2a8a576c05d1072) (w 0x20ec41188250c5a 0x2a8e41d88250cce 0x7fa578c58b0aad 0xaec3014b118b7a)))) (q (q (q (w 0x2bc62a68af09627 0x2e26418890f106e 0x97a1bec05d06f9 0x17448a425f80ba) (w 0x247602e891c922b 0x280a214c05d0851 0x1744df4a0380ba 0xcf602e833c937f)) (q (w 0x29e23dbc05d0f6d 0x1744b94a7980ba 0x2a1602e8a8492e7 0x270a3a4c05d0e91) (w 0x17457b49c380ba 0xe7602e839c95ef 0x2b6256fc05d15bd 0x1744404ad980ba))) (q (q (w 0x2e02e800a9103 0x294a51bc05d146d 0x1744c44a5380ba 0xb5602e82d49313) (w 0x42007c05d001d 0x1745d4401180ba 0x2e7e02e8b9e971b 0x293a533c05d14cd)) (q (w 0x17416b4a4f80ba 0x182602e860885af 0x2b824b5c05d12d5 0x1745434ae180ba) (w 0xece02e83b2950f 0x2e2a4efc05d13bd 0x1740b14b8b80ba 0x2ea602e8c2882c7)))))) (q (q (q (q (q (w 0x32624bdc05d12f5 0x1744a44bb380ba 0x2f6602e8c969293 0x32e250cc05d1431) (w 0x1744fc4be180ba 0x17602e89da93f3 0x1f3c41284271075 0x17441568602884f)) (q (w 0x42438842ad8bfa 0x276e00587f48c07 0x1f22614c1210631 0x30e63d887a915e6) (w 0x1b3a622c971108d 0x2b1c5f04c8d86ca 0x325e008871097c3 0x11d42348bd90016))) (q (q (w 0x4400787509933 0x1dc2044cb98016 0x331e1ee84a69987 0x302a665c37d0771) (w 0x29aa667c1f50b32 0x3c4ed4cd38426 0xb3c1be49db8022 0x157a66ac3b9077e)) (q (w 0x335e2cc81f10b6a 0x336648a89490769 0xbec48e82e91291 0x252248ec3490602) (w 0x72c4b28cd5067e 0x257a4b2c6670f9e 0x4437e496b92d6 0x25241de4cdb8016)))) (q (q (q (w 0x33541a6833f06fa 0x199c4b54cd58cce 0xcb44a4496b8692 0xde44a44ce58f86) (w 0x2942673c3bf0772 0x339c19f87491292 0x2f5e5eb8af694a3 0x97a674c397189d)) (q (w 0x327c0c94cef872e 0x24ea04cc10f0132 0x60c0954c9f8b7a 0x97c17683310626) (w 0xcc107405d80ba 0x7d42cd8c0a8257 0x83e2c786b48307 0x1ad6005800f192d))) (q (q (w 0x157a605c1b90ec1 0x64a64bc5990b62 0xe5c32f4cf1854a 0x2f863168be099e7) (w 0x2df24abc66312ad 0x7243b04b7d872e 0x74c3b14cf78382 0x5520e9ccf70f52)) (q (w 0x7d44fb4cf780e6 0x34460fa820e9a17 0x258a5f1c8c717c5 0x344e1c988c71406) (w 0x97a4b3c11512cd 0x91468ac2c705a6 0xe2c12f4d178b3a 0x20d43c84d198722))))) (q (q (q (q (w 0xb0c167805c906b 0x33a02ec383076e 0x33e09e8543009e 0xfea167c84d1071) (w 0x115429c49939326 0x270a68dcaff1446 0x30fc323861b0532 0x2cd261fc5b708ee)) (q (w 0x4a68ec52d0a6a 0x347e0058011001e 0x1562690c1bf13cd 0xb9c4ac4d238c4a) (w 0x349617787f492b3 0x349e23d859d0c31 0x184a566cacd10a1 0xb4e2c985d305a6))) (q (q (w 0x97a66dc00f19b5 0xb9c58a4d2986f2 0x2c5431289329a57 0x16544994b158b2a) (w 0x56c66c49338ea2 0x10e416d808699b3 0x336448a817d076a 0x211c22488b4810f)) (q (w 0x48408d87028873 0x270c10983910632 0x30a266cc9f512e2 0x25241254c298432) (w 0x34b60fa832d0b36 0x24da694c37f1a51 0x4843ca4937898e 0xf2c4994d2f8236)))) (q (q (q (w 0x25f408d87529267 0x28244e18d191852 0xb9c3d289f512e2 0x7bc68c4d318f0e) (w 0x16ba699c9c313ee 0x29b46174d35866e 0x19d44ef4d379926 0x25de4bb8b1493bf)) (q (w 0x339c53c82c30679 0x157c0c4802c867b 0x1c6638c86008313 0xb9c50488850739) (w 0x2c566598a6a94f3 0x2dc003811501dd 0x2c561738b149967 0x282a673c2a50321))) (q (q (w 0x258c04341f183e2 0x15e2043c34711b6 0x279458548db8bae 0xb1c125496384be) (w 0x1a4c61e49e58b3a 0x14440d589988d27 0x177430b4b0b8206 0x270c32282c71a73)) (q (w 0x16c42cc85589a77 0x282e505825e9a7b 0x282a4dbc103136d 0xa544e18c7d155a) (w 0x166c505c2470496 0x266263ec1f500f2 0x5440aa80f1032e 0x350608487429a7f)))))))))) (q (q (q (q (q (w 0x350e03680630e21 0x37606e8a030601 0x15f2505c1f51415 0x7bc12f4d458532) (w 0x351e17d830105d2 0x26626a4c3dd1879 0x82c2b54d4b834a 0x21fc1e24d4d8b8e)) (q (w 0x14446a541838306 0x1ebc1a7882490ff 0x11602480449a9f 0x19826a8c2af074d) (w 0x239c6a44d538bca 0xcf60ec833c9a93 0x157a6aac5df143d 0x34f26abc5b3079e))) (q (q (w 0xa6c32f4d3d8a9a 0x270c68a85db0492 0x345262fcc5f0686 0x134427f4d59871e) (w 0x138427889da9ab7 0x180e08786029abb 0xa960c982a50cc1 0x166c0fb83d50abd)) (q (w 0x35060878d409abf 0xf1a47bc51111ed 0xa54115434b8696 0x46c09087109ac3) (w 0x32c62888cb09ac7 0x359622e82a90c01 0x359e0dd84650a89 0x102a6b4c3910635)))) (q (q (q (w 0x32d26b5c04f07ba 0x321a095c12b0d76 0xafc1d34c8787ba 0x2540584d6d837e) (w 0x283616d8a0c9adf 0x32325fec2bf17f9 0xe5c5114c8d86c2 0x18b402e4d718bc2)) (q (w 0x43c389405d94a2 0xafc38c8d2094a3 0x1a5c5a342bf88ca 0x8041ee8a128e33) (w 0xdf2509c5790aee 0x35ce32e8b47860a 0xc141a781d51995 0x196c22a8afe9997))) (q (q (w 0x9d448a4d758c5a 0x2f3a3e1c7c30772 0x35de27f842109a2 0x9ea4f6c1bb13d9) (w 0x35e646b827b8376 0x28dc1de833f05a9 0x34a26bdc381039e 0x66447c4d7d83f6)) (q (w 0x30826bfc0f90a32 0x2bda6c0c3130d0e 0x2bfc1cb89c3193e 0x327e2ea857c95ef) (w 0x24523fbc0770fed 0x360e32383b70b72 0x155a6c2c5d50c31 0x72c4584d878c7e))))) (q (q (q (w 0x362614a857c9163 0x2c462ab8b110ab5 0x362e1ea81fd0ab5 0x14fc2fac5f50c99) (w 0x239c4eb87150eb6 0x363e023857a9b1b 0x28626c8c5c10c25 0x18bc16b83cf18c6)) (q (w 0xb5a631c5590aae 0x16243e24d9387ea 0x18746314d958f5a 0x318e2d88aa107ea) (w 0x365e4108589119d 0x2d1c3a485e117f1 0x2bfc2688d1a97f3 0x17842bc4d1b968e))) (q (q (w 0x20dc2c488069b33 0x367606384489b37 0x90a69ec1f51a79 0x7d40f8894913f2) (w 0x22ea6cfc54d065a 0x83a6d0c8170b12 0x318a107c3d503ee 0x318c3d14da38b2e)) (q (w 0x56c3188a209b4b 0x27ae4f58d4482b7 0x24ea510c0b70851 0x104c1864d458b76) (w 0x827 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012062339038109700),(1,1153061708312076351),(2,2435096330065307287556),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(13,515044718053547161499015979150),(16,1044953874766020741),(17,7674566192526900969608),(21,8707908162161353261224),(24,11437373169105750794247),(25,1612345848115683335),(32,122607224676495),(34,8191250673024489439367),(38,59847953106111429574983815),(44,19948161548430509430849540),(46,5192928284427317338857632328655000),(47,1153061705090981983),(67,58337349278956849164689556),(76,4503234736435614099234905578946695),(79,10330568516986596392967),(80,1035950524204638342),(86,42041724001879494541936253008205717640),(92,1491011),(96,123709487833223),(97,7969709596305985274001),(98,968373436022988947),(102,2302056),(103,58491711424075266906401996520458231828),(107,959367336615452819),(109,534850246823776878918754173062),(110,815247201072816281),(128,1540282755446136851),(131,212945636025492529259076435972),(149,32702281216349055335019047576339806516242026922007),(150,963870386419859607),(151,954848893111279751),(156,6004063715210746853849495322828836),(173,76471568700152851494854813),(175,129757943079076),(177,123709487784071),(178,129757943226581),(180,129755728085129),(186,1148557008301383839),(189,972877036053012613),(192,77380144848956864553558185),(193,815244451219816580),(196,623994323909180582197724250245),(227,5172583969358076896419974768468118),(233,725163654659670032),(243,170982581846078),(244,1720497661725778023),(246,160531650748420),(248,1139538264241578153),(252,99517413433477),(258,99517144924221),(260,89464348038143194538647559),(262,1396172513024851975),(263,15503532165),(264,10847144907794660253702),(284,89464348038150891925479432),(288,8265100717857529208985),(295,1585329197751476241),(296,1806001728584532012),(299,111225344837124888237309997),(301,1148557008301703358),(302,1012738319093439244299231444996),(303,12483674284),(306,7464206541841990579492301730054210),(310,57180913590294),(314,1153060604975915181),(317,10330613552982870097937),(320,1067465272343003277),(324,468410099535675424),(325,13503521126143398363185),(329,130870278536229392593764366),(338,5172633491494854327299237135769750),(339,959372835650085017),(342,61151911480016112704235382378603331625),(345,14610330271413866733609),(346,11806353092076256960529),(351,34156213156237184156049425),(359,1135013219036807222),(361,77380661380311127124451497),(362,106115355779217),(363,132504104681649),(379,118761551470739),(386,140204712665261),(387,19647332212727234408218646),(392,572004985794191385),(404,981889732597473426),(406,106115422920873),(407,8228220748206714683528),(414,9445746381770603176093),(421,896316943107244164),(440,1720444882952609847),(446,140200686117036),(461,14094852773211955454031),(462,9371810781190369230996),(471,8191327264457341788313),(473,1148557006153900192),(480,548888),(482,108311694327940),(483,109411205955716),(484,116008275722372),(485,124804368744580),(497,1468220762757849094),(498,1468229558850871302),(506,1153060609002537147),(508,8560329705974398263431),(509,1035945575865442438),(512,9408979020804250853535),(514,1139514621720789020),(521,4058752127205888016406),(522,15053020595190753755202),(524,112709740839044),(526,626461740068109465145184551058),(527,113809252466820),(529,89464347790445215033270289),(530,120406322233476),(531,9335052399378812108830),(532,1040435979809554582),(535,1044953874564694152),(537,9445818464106941358256),(540,8265010639265696841782),(545,1612345848116158543),(546,108211847831768195266109472),(548,1139516820879220884),(563,831924723608170158328480210953),(576,1860056472676524126),(588,8560307183028324827285),(606,9408852905718818726041),(615,230903750811674),(621,77380144857966262831538351),(622,8191327264457945718919),(644,1697926886091186270),(682,116010624778388),(696,972894631594926228),(698,131404995559591),(719,76169005104756330835918878),(722,9298028299147228397598),(723,945879886450987568304639893526),(724,8892371098751481725124),(725,1134991228535906436),(727,200118431744044),(735,1135039063399170220),(741,1720444883556900943),(742,13503521126143398363182),(743,13503584177088541343790),(744,13503584176538181550126),(755,1144046262788341966),(756,1144046262788341934),(757,1080995317645164718),(758,1144046262788145326),(759,1144045712428351662),(761,207264452165664),(762,14093884491596227657809),(769,1134994527540666500),(772,1148550409084117152),(796,1144052860663316666),(828,15973802199),(831,1540287703248461831),(832,38385424085766964454301704),(833,1769950938648330244),(834,1787965337157812228),(835,1153027620096827559),(836,1751958533056086060),(837,1823994134176776196),(838,1842008532686258180),(839,959366236768223379),(840,118761551200403),(841,31435871731111196889497625),(842,423386197419933718),(843,3547447),(844,227052842434582),(845,19948751844240868136501252),(847,153825244086824920865227695141825403731972),(850,65289927291495658212761735),(851,4021795574921199894572),(853,468391955110477844),(855,3514649),(856,3547417),(857,3547421),(858,138553096519884),(859,1585320400987095071),(860,3252517),(861,3252519),(863,3350823),(864,11474343210751126437896),(865,3449129),(866,3481897),(867,3547433),(868,14352044320389790793794),(869,1783483730447679532),(870,14499618272979467206722),(871,1819512527466643500),(872,1842030525603495980),(873,14942340130748496445506),(875,69824827285535),(876,3137847),(877,12987016787982039621649),(879,207262103035942),(881,3350845),(882,120897230824728158263427102),(883,3350847),(884,1153060609002700976),(887,3579091724402780667936),(888,3547457),(889,262474119257666047147430658054),(890,3318087),(891,117112082473108),(893,80273342496875),(894,756685010740740136),(895,14610298737421724516418),(896,116558031536260),(897,864771401797632064),(899,227055460081734),(900,3449175),(901,3383607),(902,188574767890526),(903,132505581297871),(904,138548264091780),(905,1143994578694602878),(908,1950128462002315286),(909,3514721),(910,1080944183911415920),(912,3383655),(913,3449191),(914,711654512695975969),(915,2941239),(917,3285357),(918,572010485298741280),(921,3006791),(922,963850593599782998),(925,314470926191642825358326612016),(926,3022952),(927,3481969),(928,77379554463065167451390111),(929,819735405523927094),(931,3449209),(932,139101174472878),(936,1035908187637710950),(937,684627416702812184),(938,227064117452910),(939,53199193175658590463164552),(946,1585320400987086873),(951,633902378027517763353822347440),(952,657604719426961424),(958,1139511323186667673),(964,9445881516150992003248),(969,1148557009375518910),(970,1008886589873487968),(976,572019282063188062),(981,1044931881915711621),(986,999919528296767638),(987,1148557006153883808),(993,633901772974109457307273527455),(997,188029844250711),(1003,711649014467035166),(1009,13577312603838974795817),(1013,72241878047170970334699728),(1014,188026622558295),(1015,1148557009979580604),(1016,4685909891719199383577),(1017,1071984270166999247),(1018,98965845491844),(1019,7674633757517434577041),(1020,11806488200064943783967),(1021,12987079838376353341465),(1022,1585381974309847072),(1023,1585389678407458848),(1024,127008022667411),(1025,77380144799411771630887057),(1026,99516071190662),(1031,132506252386440),(1037,77077876252823643182514206),(1044,1085491219751043205),(1050,83571339952152),(1055,129757943062724),(1056,887309742174822532),(1062,9298028307393566195766),(1067,1396163717603188767),(1073,9335183005420965167254),(1078,8560329705973257527431),(1080,210560637919254),(1082,76171218831155811610493076),(1084,9408969986663605567636),(1085,1148545463832297679),(1086,115461861375460918388842590),(1087,436896994691325974),(1088,1148518522240204950),(1090,869295345343234198),(1092,7859069664260307075112),(1094,1080990366486749295),(1099,9335065917328211706009),(1106,1085491219751551172),(1112,9445602263833748168857),(1116,140203907670214),(1121,9334903781686459678748),(1123,140200551833772),(1125,139104395755684),(1129,11806208974138932191261),(1130,1080990366620786742),(1131,2892057),(1132,104465887043734),(1133,8892375605650314879142),(1134,1400689309610598431),(1135,972895730904850567),(1136,3579060201952221798408),(1137,1139534963693559972),(1138,9408812373322977894598),(1139,3383639),(1140,14295441555),(1141,154485544902678),(1142,2287643980713353723924),(1143,10330568524683647590420),(1144,1720444884228038718),(1145,77380144848956864486310063),(1146,1153061708313116883),(1147,1585320400987365407),(1148,3468379716618840883220),(1149,959366238378991749),(1150,3383679),(1151,56826191963905616159858828),(1152,954847243776589854),(1153,11806488200064943972400),(1154,572008835561537558),(1155,1148548761762881695),(1156,123709488226454),(1157,972894631594729605),(1158,981885336094474395),(1159,15906275440),(1160,15906537584),(1161,8302007698110253547656),(1162,106115691282591),(1163,7969862721992052097160),(1164,1153061706366836926),(1165,1148557009375109277),(1166,9408978994412616229012),(1167,572017632325910560),(1168,14563876960),(1169,13577312605488175251504),(1170,8191327264454321750151),(1171,1148518522240098454),(1172,972865490711134343),(1173,1139543212446990532),(1174,1896075923242672166),(1175,119309897769024),(1176,436900846740488224),(1177,59848580340443732211957862),(1178,1044962122311327910),(1179,1013410532210974855),(1180,1585320401456832537),(1181,1153061709319864508),(1182,999917878961758343),(1183,1720444882952658999),(1184,4685864843627156733983),(1185,2398346975798534316054),(1186,9261116804849248575636),(1187,10268876828),(1188,106115355779241),(1189,954869236693827710),(1190,92369245610024),(1191,100065827004470),(1192,139648245604478),(1193,131951664210032),(1194,262470492037476332793191841836),(1195,1148557009375445188),(1196,824258248953741447),(1197,103366241001619),(1198,117110606307475),(1199,9445818439365111021737),(1200,118210855846020),(1201,77075957791451526288629917),(1202,77078355922227602392293406),(1203,855784545856987271),(1204,869295344739147911),(1205,9408979020801700700329),(1206,1441256888481480736),(1207,10537345173),(1208,103366375415956),(1209,105015844151461),(1210,972895731106177159),(1211,1040432130579153028),(1212,1585320401456848921),(1213,1139534413736370321),(1214,855784546259771542),(1215,123705661571100),(1216,954851641957023808),(1217,2629736),(1218,8560329700476370673860),(1219,9335137974922719338656),(1220,633901771793504321941212995729),(1221,77380661308242536426627225),(1222,38387564200847578690469936),(1223,9445881521098123239623),(1224,1144045712428294318),(1225,77380661420840224095264902),(1226,7969817696441138839687),(1227,227055460081686),(1228,436900846740176918),(1229,4685909891720205828118),(1230,689133764974657566),(1231,9445818456959444320409),(1232,1085473624411127944),(1233,77077544414117043620905126),(1234,118761551708308),(1235,1157564208629153856),(1236,972865490711134353),(1237,1044959372391325892),(1238,13909417045358889328681),(1239,9371954918370892693659),(1240,127558517170340),(1241,1017933926403367090),(1242,711652310518341665),(1243,572004985794387999),(1244,11806488217657465503775),(1245,1153061709319880926),(1246,572008833883758630),(1247,9298240004618700030148),(1248,972895730300788883),(1249,139100905971886),(1250,14430150804),(1251,549711270910464833507912982670),(1252,100617461989524),(1253,1540300898059345990),(1254,1139538264241840324),(1255,1139534964633067667),(1256,106115020243117),(1257,1148557008100139191),(1258,8855121781692070961176),(1259,3514711),(1260,1157564200911634496),(1261,119860593524916),(1262,2547816),(1263,8892344059559316553885),(1264,3579091724402914983968),(1265,15089828501747556081668),(1266,1085463728806461576),(1267,12987016787982039646225),(1268,193528073035808),(1269,5192871332535827907674167399800992),(1270,10330613552982870114321),(1271,1017933926738911410),(1272,140203303690447),(1273,1261090910939324436),(1274,824258248953725061),(1275,103366375415972),(1276,1040433780048076967),(1277,7121298999746523037841),(1278,103366375415981),(1279,1157565308946088000),(1280,9334921796642577686697),(1281,103915996954781),(1282,14942159953224739758086),(1283,1139534964968611987),(1284,99517749108884),(1285,1139538261221646472),(1286,58337607596429223751049361),(1287,864776896871931929),(1288,18740379517029239962648584),(1289,71939646596776401702412310),(1290,257506036793989633953746812936),(1291,140203907670182),(1292,981897982156251301),(1293,9408965508355296051359),(1294,10330424401798990340103),(1295,1148557009174143198),(1296,8523251546599871127699),(1297,1153061709319880894),(1298,1396220891536605206),(1299,1855518784631472160),(1300,1540340482491293783),(1301,8191327264458348617881),(1302,106389641590200916993515552),(1303,1044959372659425413),(1304,77380587593332631719485585),(1305,9408965508355497320607),(1306,9445872508951737106596),(1307,9445602263833748177041),(1308,9371909852130196578344),(1309,1126024165952250003),(1310,11806208974137992675345),(1311,176478126473248),(1312,4503234731298638601069813579325582),(1313,76169411045732989051043988),(1314,99517748904069),(1315,8264789916147530276873),(1316,972895731307806868),(1317,1720444882482896927),(1318,113260906135695),(1319,1153027619626934417),(1320,76772656299278158145814654),(1321,9445881489759759761553),(1322,117110136447123),(1323,1720444884228038750),(1324,1724939137402593318),(1325,963857191877664901),(1326,981897982155816976),(1327,8302007728900404797638),(1328,1040455223679320279),(1329,1540278906014343187),(1330,972895730301067411),(1331,77077322904565522776719508),(1332,9408965501208202059959),(1333,106115557138606),(1334,1144046262788087982),(1335,1071984270166646959),(1336,34156213174255431560069158),(1337,972869339471618183),(1338,7969808689242353901701),(1339,1396149423549374502),(1340,1144014922813980820),(1341,1153060609606516845),(1342,69520245214845787398537369),(1343,1148524020670824478),(1344,1071983720074371111),(1345,1585320400316006417),(1346,1153027620096696465),(1347,1139543209829392544),(1348,1044962122310148135),(1349,1040435979809603759),(1350,468422194700410905),(1351,1153054011731607728),(1352,1153054011731746992),(1353,14905541226988472623148),(1354,10330568524683177787400),(1355,75564874335441879278280861),(1356,1148524020133937318),(1357,1013431976379195542),(1358,103366240837765),(1359,1044962122311188591),(1360,1153060609606951100),(1361,9335052399378812108854),(1362,1080990368634232943),(1363,1044962122310688903),(1364,9445872482560035258516),(1365,7969952822025031950489),(1366,124807187701924),(1367,1148557008368713906),(1368,124806717800596),(1369,968391031027835033),(1370,9445881521095975510191),(1371,9408852906269715513494),(1372,207262103035926),(1373,824256598411124871),(1374,1040432131183132807),(1375,108202919607636518030991401),(1376,5192928283521619084813092766679174),(1377,1008896482927444022),(1378,9298023808193663434908),(1379,131403921899695),(1380,9445881522744773197999),(1381,100617462079638),(1382,9297848146915528572982),(1383,8560329700476370092167),(1384,111225861386506744800010288),(1385,1148555358832672879),(1386,99517748945029),(1387,9482639882560392560776),(1388,1148518522441531542),(1389,1148524020133961878),(1390,8781650092015765151889),(1391,9445881522745175892149),(1392,1148550411634352305),(1393,8486358058453056209064),(1394,1135011022027219100),(1395,8560262142083107987609),(1396,130857454854342),(1397,7969952822021810364549),(1398,1134988478413979672),(1399,1697892797807722528),(1400,132506990731460),(1401,1148518522441425049),(1402,959376134184804486),(1403,9445881522747390468255),(1404,1396163716931960851),(1405,7047444454062500708488),(1406,103366241173637),(1407,1153061709319749822),(1408,1008928926440472734),(1409,1720444883154198590),(1410,123314603042287727034376258),(1411,7822234725107067043972),(1412,10330320812410021150725),(1413,436896996973273119),(1414,13503584176538181550119),(1415,11806425149670160670752),(1416,76473118397796776538341508),(1417,111225344855152482161532969),(1418,869298644213735593),(1419,968373436358566035),(1420,1396149973036507155),(1421,968380035039142047),(1422,7969961813278951940243),(1423,1585336894333083680),(1424,8301994206003069091976),(1425,869299739899117598),(1426,10921089541962830520356),(1427,62871780364728738858016908),(1428,3910984495092619116572),(1429,9445881522747390566559),(1430,959366238378950809),(1431,7969930302377627287687),(1432,1148536666665402575),(1433,11806208974138261053457),(1434,981897982156210240),(1435,1144034165945630846),(1436,7674638256169058181253),(1437,1148557008100139198),(1438,1585329197751574560),(1439,1396185707164459033),(1440,227057674731582),(1441,7969961827575153287318),(1442,1148557009039663292),(1443,140204712665279),(1444,1135039063399170237),(1445,127008492937429),(1446,122060220833942),(1447,1148557009375576286),(1448,9445881522747390484639),(1449,9408924967160811806901),(1450,1135025315879510148),(1451,1139516820879220900),(1452,9371954918370355814558),(1453,210015244607582),(1454,1720444882952659003),(1455,141295700803648),(1456,999917878961823879),(1457,1144031963700273247),(1458,14094897809208430420000),(1459,1139538264241643693),(1460,631425591586592153365460287678),(1461,139102515650588),(1462,127008023158934),(1463,9298118379386046660742),(1464,2433128),(1465,468410099401359392),(1466,7932955736241568268447),(1467,972895730300346391),(1468,1720444883154100286),(1469,1540284404713676831),(1470,9408965504507206557855),(1471,1139527814316539932),(1472,139098824359964),(1473,999917878961578119),(1474,1540300897387798553),(1475,117107652263952),(1476,107764220035174),(1477,981902929958592644),(1478,77380587633869974691815598),(1479,14905446628855839596585),(1480,8892375605650314944687),(1481,981902380337037398),(1482,1148548762098712766),(1483,1540300897387995167),(1484,972895731106373767),(1485,1724914395572043808),(1486,1860056469454905366),(1487,1148550411030372524),(1488,959372835784401053),(1489,999917878961037335),(1490,111225344864159681416273961),(1491,1144052854421200991),(1492,7121298999747663880337),(1493,7969952820925654245509),(1494,119688342092277903713206338),(1495,1004420928631717918),(1496,1720444884026613847),(1497,9445881522748464226476),(1498,959366236432547868),(1499,869294244891959444),(1500,1080983771162443888),(1501,176475777458198),(1502,30830486412040401280090116),(1503,118211795656837),(1504,1040453574210543766),(1505,8560262142083242008711),(1506,237501021814816),(1507,70126220951332925597876358),(1508,1720444884026400823),(1509,594281344819634416248090132616),(1510,7969952822025031950483),(1511,77380661420845722727334094),(1512,77380661434356521609445582),(1513,999917878961954951),(1514,8523395679932774531204),(1515,77380661420846271945867423),(1516,123709689569415),(1517,7859200287893102149796),(1518,1396151622303997977),(1519,1396172513696210991),(1520,77078356052833641457639596),(1521,9408663734191960457385),(1522,1148538315999994054),(1523,3088737),(1524,100616454529047),(1525,104465885880343),(1526,9445746397715736682656),(1527,9445746394416597434527),(1528,9335065917328211574932),(1529,9445818463007428714545),(1530,8191327264458147291289),(1531,1153060609606516909),(1532,1148557008704118973),(1533,1144037465621381278),(1534,111225344855152483302383633),(1535,950343643813716100),(1536,7969714103204348756103),(1537,972864940955279495),(1538,14093884491596093440062),(1539,8560253137630484283478),(1540,972865490711117959),(1541,5756032705080064180249),(1542,9408663734191356371094),(1543,1044942874816946247),(1544,1153061709118160991),(1545,1085495068713197741),(1546,12986944724889504325663),(1547,129757943226532),(1548,139104396099809),(1549,6752265023136403062824),(1550,117110136520837),(1551,972895731307823254),(1552,8486358058452854882472),(1553,13577880095875534782568),(1554,57430728741758966143418408),(1555,99517748977797),(1556,855784545857036423),(1557,53198824209243672341971077),(1558,227054990180374),(1559,130857387352233),(1560,1035925232349929606),(1561,69520245214845237038596230),(1562,9445818463007429894320),(1563,100617462063261),(1564,54709649410832983379918876),(1565,1008926177124515936),(1566,1540278906014588953),(1567,77380587633869977779019957),(1568,137454457340082),(1569,887312492832915590),(1570,8264988121267559989302),(1571,10330613566177009647636),(1572,1000352269719158943043713048608),(1573,38387195238940657437827097),(1574,100617462005910),(1575,9445881516150320775343),(1576,12987016787982039638033),(1577,11806208975237504303121),(1578,100617462030484),(1579,9408978994412616089624),(1580,495453140528062505),(1581,68009715161149554038136982),(1582,972891882009985157),(1583,42540468506036745328203281820434989192),(1584,9445881521099398504670),(1585,9445872508951737147580),(1586,3375208),(1587,999917878961954963),(1588,119860996194508),(1589,972890232743035016),(1590,7969862721992052097172),(1591,972870438513459348),(1592,14093884491596093202487),(1593,1153061709319905468),(1594,9445881514501254660255),(1595,9445881516149314142367),(1596,1697904892972556313),(1597,7969952822025636069509),(1598,139100369002649),(1599,999917878962176135),(1600,72241878047170970334658756),(1601,11806353092075787255839),(1602,1139543212446990500),(1603,1044962118283944007),(1604,129757943185621),(1605,71335183664430754255143077),(1606,14905446628856175190060),(1607,9482765981703577444505),(1608,57178295943190),(1609,127006882062505),(1610,981897982155882520),(1611,1139543210030604452),(1612,138553566380241),(1613,1396163717401862169),(1614,1860034479021023257),(1615,8892375605649039999142),(1616,959359640101134484),(1617,720660063086346385),(1618,1468229559052197894),(1619,1540300898059345942),(1620,711654505246302225),(1621,8302007698110253531272),(1622,968389931113570457),(1623,3468379716619243560980),(1624,3579060199203442728980),(1625,7822243731756700311687),(1626,119687567288493311217205314),(1627,1139516820879220905),(1628,1035947774888738918),(1629,8781690634857772146857),(1630,1044962119425343663),(1631,1860034478551121945),(1632,72846082459332233862955144),(1633,7969930297429825233041),(1634,7969952814327443906713),(1635,188029843726358),(1636,972865490711109768),(1637,9445881522745444114585),(1638,1396172513494884393),(1639,1085475274483900564),(1640,1720444884026400827),(1641,7121294493398921978023),(1642,1148557006153785504),(1643,132504305901737),(1644,626455695070067496728996773952),(1645,981897982156013608),(1646,14647012052442963582982),(1647,7969952794534355206277),(1648,8597223167181031047312),(1649,188029843783767),(1650,9335065917328211648672),(1651,594283460661206683532781674650),(1652,9445881516150320652447),(1653,4685896368825487982624),(1654,468410099535577120),(1655,1148522920823586975),(1656,594283460661206683532781674646),(1657,9445881514501053210783),(1658,11806353092076257017881),(1659,7969754636150751002769),(1660,4685941425712683999273),(1661,18777597050402363529304283675741339692),(1662,959370086871089305),(1663,1085498367919128721),(1664,1540282755446349903),(1665,8215069155849715135436939159814150),(1666,2292174757820739162940200808988716),(1667,207264452050976),(1668,57181114859552),(1669,103366375415977),(1670,57181114974240),(1671,508960090515382304),(1672,127006747828393),(1673,77076068480927015890034836),(1674,132503634845865),(1675,8892168405978568753288),(1676,105015642783903),(1677,77380661434347724442443934),(1678,9408843892471847182400),(1679,981897982155915292),(1680,12987016787982039916561),(1681,129757942800548),(1682,824257699868885124),(1683,9445818464106471358633),(1684,106115691372716),(1685,1040432131384615062),(1686,106115020169352),(1687,8264965591174996852832),(1688,55315034729915877442175000),(1689,76471605571119701638324383),(1690,13429720619805741391901),(1691,9372026980360896495785),(1692,77380144848943670346776751),(1693,633901773564472832106287243433),(1694,1139543212379513001),(1695,65287639629484048708780119),(1696,6715330999293802741814),(1697,1135000025098764425),(1698,1153061709319610556),(1699,846776247426293908),(1700,1860096053349900313),(1701,3579091736495462227990),(1702,13208377720715449131055),(1703,1139514621653680156),(1704,11806425149670294937632),(1705,9408965499558397722799),(1706,9408979015306290381007),(1707,132506722082980),(1708,9408924950117307719839),(1709,1008928926306238620),(1710,139103322095796),(1711,15839076485),(1712,1035927981732978822),(1713,1135007722082852996),(1714,13577744987886713684072),(1715,1585329197751148561),(1716,6752310067929776644246),(1717,1044949475913162761),(1718,11806425167262682431505),(1719,62871780364728738858016904),(1720,9445881522747994398879),(1721,9445881522749269852353),(1722,1153061709319626942),(1723,5192928283521582371491472712761500),(1724,13023838187744464633873),(1725,9445872482560169468049),(1726,869299743725363365),(1727,4685864824934183936020),(1728,633894820470041541673359917224),(1729,633901773896662836524113854623),(1730,77380144830941916288377008),(1731,1157564208026239172),(1732,8781695141206178537647),(1733,127558516908165),(1734,12655038453846882656350),(1735,8560329705973257265287),(1736,9445818463007429492847),(1737,9445872508949119860913),(1738,1080956280015495196),(1739,1144046258022760553),(1740,9408884439714182324390),(1741,131953476305001),(1742,1139516820879220757),(1743,9335097463417129574569),(1744,1080990365681262694),(1745,1153060609002578108),(1746,633901773232363874337260699672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612643,get4 s2612643 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612643 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ca374c47b0dd1 0x34a46124da79b46 0x11241738d8b16ce 0x16046d088090a9a) (w 0x2cd26d4c81d0b06 0x2a84309862f0baa 0x155c13b826f086a 0x16c42a685590056)) (q (w 0x16242c3886510be 0x327a015c581045a 0x16e4169427787d2 0x97c4fc8d9885a7) (w 0x27361e789cc886b 0x184264fc46b1b09 0x36662eb8d8588d6 0xfd4317825f166a))) (q (q (w 0x3622317c5b11542 0x175c308861307fa 0x155c1e7862f1386 0x161c42f854d16ce) (w 0x1e42317c5b10b02 0x1fca6c4c80b18fa 0xa5430947f38baa 0x150c6bc8a5c9b57)) (q (w 0x35e622e846b08fe 0x18426d6c46b13b5 0xa7c6d54daf8bba 0x36c60d787bc9b57) (w 0x33ba643c201190d 0x162c60b4cef871e 0x36ce23680aa982f 0x10a22f5c5eb1445)))) (q (q (q (w 0x6e450a4a239a32 0x14b466d4a1580ae 0x333436c8c049b6b 0x333621686a68db3) (w 0x35726dbc0510275 0x35d42f54d5d97de 0xd6619083588bd7 0x35a2666cccd1749)) (q (w 0x17845374d698442 0x17162e28cfa8bc3 0xe540888cf11465 0xa0621d828099e3) (w 0x23ea21dc4bb14c1 0x12e45154a6185ce 0x2b561738ad49457 0x355a67dc1111a81))) (q (q (w 0x164413b4d418b2e 0x249625f892484ef 0x1ba23f1c5890fc5 0x16443f946e98cde) (w 0x355e2c18ad08fe7 0x16211cc5870471 0xf0c5de40598782 0x258e5018962977b)) (q (w 0x1bca4efc1d913bd 0x112466c46f38786 0x266006809899b3 0x332a5f0c25317c1) (w 0x163c6cf4ccb8cce 0x17162d185c49b3f 0x172056c2d90159 0x18bc015405d8cce))))) (q (q (q (q (w 0x11062208d008057 0x21a04cc4210131 0x11cc0564087838a 0x18be07c887e815b) (w 0x2e3243fc35f0615 0xa6412f438f871e 0x2fbe0e68bee9a03 0x102a538c5ad14e1)) (q (w 0x32043084db987d6 0x36ee310831a9903 0x17643c48d590cbd 0xc342b284a69ab3) (w 0x24ae2cb892a9b7b 0x2a8417c81fb10c5 0x9ac2ff4dbf85ce 0x170c2c284129b83))) (q (q (w 0x1ccc2e64dc3840e 0xc24393856c8e67 0x177c56e4727840e 0x5841984dc58a6a) (w 0xcc62c2823482c3 0x2fb26e3c1af026d 0x6f43c24dc98a46 0x3fc4cc4dcb836e)) (q (w 0x4ec027840a9333 0x119451f8d6c9b9b 0xe5c6a94a3f837e 0x32d44984d538a6a) (w 0x1a1434686f9194a 0xa5c268865e8d1b 0x165c61f861309fe 0x270c2ed891b0b62)))) (q (q (q (w 0x1be6331862d1542 0x20448dc0951b65 0x1b661b486d89263 0x1fda61fc2970cbd) (w 0x270c6a347f788fe 0x20542c388ac9b67 0x160c2c3881c9b9f 0x20542c488b29ba3)) (q (w 0x20842c388be9ba7 0x1b7c64386529bab 0x23f4473850f1396 0x176c3084c878e8a) (w 0x1be4550847b1386 0x1be62d8862d0cc6 0xc526ebc369190d 0x322c60b4dd98c4a))) (q (q (w 0xfc41e34c8b8a9a 0x1e4c16988c69bb7 0xd7c32942d38cc6 0x15f431285c10636) (w 0x12941ee80f10af6 0x143c47388fd1396 0x210642089768f27 0xf2a4bbc1210e25)) (q (w 0x377600780110016 0x20c269bc2a31a6d 0x157a6efc8370b06 0x378668581f50c8a) (w 0x23e26f1c0790f45 0x329425148f981ea 0x3f42524ca58dea 0x1fd2652cca51bcb)))))) (q (q (q (q (q (w 0x336a6f3c1210236 0x35d26f4c4e509ee 0x35ec3d44deb8706 0x109a6f6c4fb170e) (w 0x37be282850f0a22 0x6643bb8d7b0fb9 0x235c09b41ad835a 0x35ee28880f90a86)) (q (w 0x288a6f8cd290851 0x4dc3b480f11462 0x35e438f86b104f6 0x100441d850f0ff6) (w 0x164441584f709ca 0x100665887cf106e 0x2fda066c0cd0279 0x3c421483150c42))) (q (q (w 0x1ac467a813706be 0x2dcc3a783330de2 0x10042c482bb0c56 0x20aa200c8071046) (w 0x1584511cb8907a2 0x2324445868c9463 0x1414287846113a6 0x15042a2805501ea)) (q (w 0x1c6c04f813d026e 0x18ac3a7874d0d62 0x15844128a310b12 0x117c5de89ca9463) (w 0x32ba5c4c50f0a86 0x10045184bf78a22 0x283a200c823100e 0x6f442c8a3189f6)))) (q (q (q (w 0xeec0ad82d4995f 0xe043b987b9069e 0x65c6578b811bda 0x56e0d881bb034a) (w 0x2a125c0c4fb0f59 0x20f43e8876b1186 0x6940dd81b102b6 0x63a0adc401037a)) (q (w 0x3c42828315121a 0x1ac438d81370a82 0x288a200c74f0e9a 0x2c42461c62b0b12) (w 0x2c50c86610ae6 0x29404a8283166e 0xc640f289c70146 0x3c429e84011bb2))) (q (q (w 0x14143a786b1026e 0x28e3a6871b0a82 0x10a2052c3951075 0x139428780a50146) (w 0x20ac2a084f709f6 0x1c6c321863b0c7e 0x1ac409b80f10e9a 0x56c2b088c30e9e)) (q (w 0x28e4038bf70f9e 0x222c5af84610d19 0x15042a2850f1192 0x4f409b805501ea) (w 0x1d34358871b013e 0xe7c2b088c30e9e 0x56c05188070cce 0xf0c4e5409f9046))))) (q (q (q (q (w 0x2966f784a48147 0x1eba0adc4fb1055 0x1e3404f815b0362 0x19bc33188b6813f) (w 0x1006461880682b7 0x20ac2b9c4ed105d 0x13b440a409f813e 0x13842788c688d1b)) (q (w 0x15342c689b0938f 0x64c22680b09433 0x13046ae4b11812a 0x94612886e4995f) (w 0x347a372c29704bd 0x1f22658c4e509ee 0x357627d87bd0ff6 0x1fec6bcc7930e29))) (q (q (w 0x20bc6f9c83b1bdb 0xb4e41282d30436 0x276a6f9c21b1be5 0x2d4421b85350a5a) (w 0x2fdc3e78df31276 0x1e4c5134df3837a 0x143c2a1862b0bf6 0xadc54947939af2)) (q (w 0x239c1d483a5194a 0x1e4c3a787450de2 0x15842878d790a86 0x13dc4ed4793837a) (w 0x2a4e29a852d144f 0xccc3c9883b16a2 0x6f45fb87cf1be6 0x20ac419882f106e)))) (q (q (q (w 0xb4e41282d30436 0x288e2b085f11445 0x189417681f10869 0x15340fb8a2e886b) (w 0x48408d87f503ef 0x329421a8c0c994b 0x20bc0de8bf70f9e 0x86c511867b1056)) (q (w 0xb4e412809f05a6 0x10d627684f50f71 0x20aa652cd37185d 0xb4e1698d3789da) (w 0x37ce19a83370d9d 0xb4a267c517099d 0x172169c09f0b1e 0x1c344e5405d97f2))) (q (q (w 0x324c61783dd0b82 0xe7c4178def1076 0x12469245179a6e 0x7dc69483190626) (w 0x86c2a68c9303e2 0xb4c02e85168e1b 0x1e34411809f093e 0x371c21a882e80bb)) (q (w 0x2a2204fc0ff188e 0x239c18684a70a9a 0x27c2ca86a90e16 0xb4e02e80ff104a) (w 0x32ba052c0a5105d 0x65c3e780a50ce6 0x1ac44738137172e 0xe7c07f874f0e8a))))))) (q (q (q (q (q (q (w 0x170450940a59056 0x12944eb875b0c9a 0x1534276882f1bde 0x20ac169839f01fe) (w 0x29fa28bc05d0b2a 0x276c0d88d7517ee 0x13b427284f7105e 0x20ec33384fb0f5e)) (q (w 0xb4e169882b0a2e 0x294a052c0a51049 0x29441d866717f2 0x15c3b4809f104a) (w 0x2a5409b8197100e 0xb4c200874f0d62 0x17602e80ff0ac2 0x143c04fc0ff132d))) (q (q (w 0x1e32169c6a9014b 0x441e2405d80ba 0xf5e1ed83d7001e 0x1ec228bc7150a81) (w 0x6f4144499789f6 0x294e1e184a29427 0x29fe10d85951bd9 0x2a263a6871b0ff5)) (q (w 0x208c2b08a7f0802 0x29fe4128d37105e 0x1c3254ac0fd1b6d 0x2e22617c82b0b2a) (w 0x37bc0d884a501fa 0x239c38d8d37105e 0x30bc20087450e9a 0x1742b080c90196)))) (q (q (q (w 0x20dc53f839f1046 0x3f627d87ae80bb 0x1c3202ec82b00ba 0x24e2386c82b0b26) (w 0x20bc07e839f1bde 0x10043a6871b1a6e 0x208c53f805d0e1a 0x329a02ec5611056)) (q (w 0x275c2b9840181fe 0x20ac07f830b0dba 0x15ce02e882506d2 0x1292386c0a50e89) (w 0x37bc386862b1b1a 0x3fc41b8d37105e 0x1742b98a23073e 0x15ce354813a80bb))) (q (q (w 0x2e440480310d35 0xfa4236845a8e1b 0xd7c51f8769012a 0x177c29a8661084e) (w 0x20dc27284f713b6 0x13b4417817f0c5a 0x109e415805d1076 0x18b43318a9318c1)) (q (w 0x20ac02e883b084e 0x34dc317882e80bb 0x289a02ec05d0f9e 0x1743c6442789ca) (w 0x288e2438c408c5f 0x14641b7819d19d5 0x29fe6528312944f 0x2412549c08f0155))))) (q (q (q (q (w 0x2692482c3750206 0x16c41e88597107e 0x2e265a38d74907f 0x1394322876f0a71) (w 0x14da29cc5db0cbe 0x63e0c7818b08ae 0x115e2d8858b1915 0x1d241be82d70a71)) (q (w 0x62c4d781928a73 0x14e20c5c0931622 0x127c29e834d067e 0x368a29cc62d1542) (w 0x2c4641d89af8692 0x1842617cd7d076d 0x176c48c8c618b2e 0x13dc2728b350b62))) (q (q (w 0xa5c2cb86129927 0x270c2ed85b11926 0x18b45508865104a 0x14b46744c9390ca) (w 0xd3419f89db04be 0x31cc1c48c770692 0x35d45dc4c7389ee 0xe2463984e509ee)) (q (w 0x27b607f89ec98e7 0x1572652c1ef05f1 0x32be0fd8bdb97b6 0x360c48a86211949) (w 0x32961a482dd12be 0x2aa2692c70b10ad 0x185a6bec1cb01ca 0x16e622685b904e2)))) (q (q (q (w 0xe6612982550731 0x34e26c1c4e51929 0x34e619f874905ae 0x17645d985b91375) (w 0x17c41a48da68b73 0x33a629a8ce89767 0xae430b84730eed 0x13dc61d4d8d8552)) (q (w 0x23cc3a44da789ca 0x30a438148f385ba 0x2d1c6ba8da69b6f 0x1a4a6f6c85d116e) (w 0xfdc2bf4693840e 0x3b2111c5e30446 0x84c3a443f7816e 0x35562918d548bc7))) (q (q (w 0x8043548d490af9 0x284607f8a110276 0x6a29ccc730a71 0x37be1298d49859a) (w 0x37d63df81b10f39 0x15043b2819f0f09 0x31266f98c489bef 0xd94155c2ab074d)) (q (w 0x17c429c4c499892 0x14e42f88c928a73 0x1e1c0d887a89927 0x143c2f94df79bee) (w 0x29411985729bf3 0x33a41c742338d2a 0x37a41c7c62d18ee 0x15ce41088070f9a)))))) (q (q (q (q (q (w 0xf92512ca250cbd 0x159c14784470e66 0x41432983091396 0x23f42878ca706d2) (w 0x26f2082c70b11ce 0x4143a2862b0462 0x416287836919d6 0xa3e50288f91a05)) (q (w 0xaaa223c591193d 0x14e441042ab86da 0xd24403436d9016 0x247c6c98d908e67) (w 0x18ac40385810692 0x16c42a087170e8e 0x1f346be880691f3 0x23e40d8819f0f16))) (q (q (w 0x13ec3d6836d0a1e 0x2c44434436d9016 0x117463048f99926 0x2bc13e801a9623) (w 0xd2469c89da98c3 0x17046c986169927 0x13942d88c930c9a 0x32bc12f4c9389ee)) (q (w 0x2a841fa861d0c42 0x1f4c04a8def1386 0x2cd40da819f0eda 0x117464988250f66) (w 0x13dc2a0853f032e 0x23f438d84fb09ca 0x16c431587450e9a 0x20c247cc8f90a1e)))) (q (q (q (w 0x368c2d883491916 0x23e42c085870056 0x24bc4d2402b86da 0x1c6c3fe861686db) (w 0x18ac5b9874d0552 0x202469287148ffb 0x15cc6f485b911ee 0xd7c3b745739042)) (q (w 0x161c5b982890552 0x276c22b85d91062 0x115e19985b11076 0x160414480030ff9) (w 0xf2c4e185570bb6 0x2cdc007800b0022 0xe19985b107ae 0x185a3b7c5dd1385))) (q (q (w 0x1d34154871b13d2 0x37523fec62b16e6 0xa5422589190afa 0x184c30889c3052e) (w 0xc3b787fd0b02 0x13dc27285b108ae 0x1ea2001c5730666 0x1f243d78cb1071e)) (q (w 0x115e27d81ab036e 0x1d3438d8b110a89 0x36646ea45738c56 0x97c2ee85730b02) (w 0x2cdc41d8bdb03f6 0xfd449d861d0c42 0x16c422b80031542 0x1932001c4f709ca))))) (q (q (q (q (w 0x1d1c31585811b22 0x1c5438b82a911fa 0x115e28785410dde 0x26c23982cd18c1) (w 0x32c43d48b871386 0x6ac0db81bf0f5e 0x13ec1998457032e 0x1604644445789ee)) (q (w 0x150438b87470c56 0x37bc12f45738a1e 0x2f6c239809503f6 0x1ebc65887a9170e) (w 0x65c0d581b7037e 0xfd430e86210ae6 0x13dc00184571542 0xe2d8802b09f6))) (q (q (w 0xae0018bb3105d 0xe3c3ee81031285 0x20bc2dc88470666 0x24ec27d8da70f7a) (w 0xc015885d0b62 0xb36166825e88af 0x3612309c0e5107d 0x11cc6f746ef8b02)) (q (w 0xea40cb81b30eee 0x1bbc315874f0de2 0x363451387dd0136 0x1ef441789c30bba) (w 0xccc27d84f71b4e 0xac42e88150b62 0x1dbe0018457116e 0x1bbe6e785d50ddd)))) (q (q (q (w 0xda44238d2f0635 0x11cc6a447fd86be 0xe9c0cb81b30eee 0x1f74100809b0ffa) (w 0x23f46c68a4b046a 0x1d142ee86f10d8e 0x7ec315825f0e9e 0x20bc5ed81eb03fa)) (q (w 0x13dc6d387bd0dde 0xfd430e862109f6 0x115c45b876f1542 0xc40a802b10ba) (w 0xe5c3e940038b62 0xae28285110cbe 0x25e16a80970035 0x1d241be85e50cbd))) (q (q (w 0x25c3a44457869a 0x33ca04bc34d067e 0x15040cf87d31a3a 0x23ba015c5e50056) (w 0x2c9c3e9434d8362 0x6d40cf845d0eda 0x11ce2a0853f032e 0x17763d189e70ebd)) (q (w 0x1bbe3c281b50ebd 0x1bbc0d881bb170d 0x1d467184088edf 0xa442ff47fd898a) (w 0x289e353895511f3 0x20da399c7331015 0x2c4600188650692 0x2c9e16a81cf18c1)))))))) (q (q (q (q (q (q (q (w 0x276a5d9c4051a9d 0x270a22bc34908ae 0xae4128b350056 0x15042828bb308ae) (w 0x1624315874d0e36 0xcfc04a8b2698c3 0x21a45b18b370f06 0x151422e846518c2)) (q (w 0x18ac3a6871b0a82 0x139427b8589093e 0x2c9e3998b1109f6 0xf5c00883cb11c5) (w 0x13dc272800f0016 0x276c29a87ce91c7 0x67c015834908ae 0x18ac3a6871b1766))) (q (q (w 0xae27b84e50b12 0x25c1c2844d1481 0x1e9c3c187e90126 0x1d240d881b5033e) (w 0x21a43e48b37067e 0x13ec27284f70056 0x1ccc5888b27032e 0x2d1c6ba8de88057)) (q (w 0x102204bc80b1042 0xf44262833f80ea 0x2c043b18df708a2 0x11740cf81b5093e) (w 0x102222bc5050a7e 0x32542628075078e 0x2c1eb801114ba 0x117422b8535001e)))) (q (q (q (w 0x6d40d885050a7e 0xeec611865e88af 0x16ec2d68457168e 0x65c27284fb1276) (w 0x115c5c48cb088af 0x31cc68d445789f6 0x2906001849f10ca 0x1414595849f1a35)) (q (w 0x18ac3a6871b0a82 0x297604b8a410b12 0x14142888af70fa5 0x18ac3a6871b0a82) (w 0x29042c48a5d104a 0x1cfc22b4a5d812e 0x18ac3a6874b0e36 0xac04b8a410b12))) (q (q (w 0x347457b409794ba 0x20943d9819f0fa6 0x16ec27d8a5d012e 0x1e0a04bc02b1276) (w 0x35f43d38d67150a 0x1d3438d86b70fd2 0x365c41d88cf0c56 0x35f43f4445790d2)) (q (w 0x1f240d8819f106a 0x115c434883b09f6 0xae001802b012e 0x25e26280750821) (w 0xd242878d9b1a19 0xb241c283bc88af 0x67c3a487690f9e 0x65c1a48bb3036a))))) (q (q (q (q (w 0xe16001802b08ae 0x343222bc3d10ff9 0x1ff62c486b78a1e 0x290649787ed0185) (w 0x1e443b687d301ca 0x20940d881b5033e 0x18ac3a288e71766 0x21943fe85890a1e)) (q (w 0xac0018733070a 0x33f42628cc4870b 0x2fdc6ce88088e67 0x1c3252ec50f120a) (w 0xd3408089e7002e 0x1ac4473871b0276 0x1d3c3a2874d0d2e 0x2c0607f83030a1e))) (q (q (w 0x275c3ad85f51335 0x3fc580862b094a 0x279a2fac50f103a 0x2a143a687670e36) (w 0x1f342fa8da90c56 0x1eb4399878b14ba 0x20741e8880709f6 0xf44399499b8a1e)) (q (w 0x3fc1194a5d906e 0x89438e42338a1e 0x34a406c83131603 0x8cc427844905ce) (w 0x36842a68b671b16 0x37e431585811ba2 0x266c52e87a3106e 0x343c001802b070a)))) (q (q (q (w 0xac28780031336 0x13ec3924233870a 0x22c60cb8a371162 0x24143f28d7d106d) (w 0x22c628788b1109e 0x6c44cdc4fb0f89 0x1022458c8b10f46 0x25345544a299452)) (q (w 0x23f443e4a37900e 0x28dc2c4862b0e8a 0x2e0243ec1970a1e 0x37da51bc78b0362) (w 0x1c6c27d876f150a 0x28dc2c4862b0e9a 0x143c00188b110fa 0x8ce11983850056))) (q (q (w 0x1d404a80231481 0x11940cf876d0fa6 0x14fc3d98b3508ba 0x239c27d84e509ee) (w 0x1d3438d8541032e 0x143c2c4862b0e8a 0x1dbe5188790870b 0x1d3438d8541070a)) (q (w 0x21942c4850f0c56 0xc01582331016 0x8ce1af8d748057 0x139427b89e11772) (w 0xe16199802b0006 0x21f64e185e519e5 0x139427b8bb9106e 0xe1428285110fca)))))) (q (q (q (q (q (w 0x266a1c2c003119e 0xac1c288b1836e 0x81c20943858006 0x23a44ca871c9463) (w 0xb9c4a98ad5098a 0x32f46d04a37906e 0xb9c35b85811ba2 0x41442788371386)) (q (w 0xc1c288b1103a 0x117422b43858056 0x8cc4f044578a86 0x17946f442339bd2) (w 0x14443e683970cbe 0x201c4e182330a0a 0x8ce41083330056 0x179615d858916e5))) (q (q (w 0x2aac32286230ae5 0x17941e884c5100e 0x179440345738666 0x2c7c15b8d0493c3) (w 0x1c6c1d48b5d0a86 0x1d143a686f111fa 0x8843c94a5d8e9e 0x18ac2c08dd11b42)) (q (w 0xa142fa880914ba 0x278427d89c30f5a 0x8cc28785730f16 0xc2f2880d1032) (w 0x8ce1c283330056 0x1622b9c1b701f9 0x8d400ccaf90032 0x1efc10382390cfe)))) (q (q (q (w 0x1ea412f8c391ae2 0xd4c1a187c90f0a 0x6dc0d5857309f6 0x1b1c34b81bd037e) (w 0x18ac3a7874511ce 0x8ca02cc5890576 0x1efa2b9c02b0ae6 0xb9c0888d690902)) (q (w 0x13ec3d487b11386 0x240c28787450ae6 0x18ac3a786f100b2 0x6dc5c082bb0b12) (w 0xe1419982330356 0x13ec3c240598056 0x6f40db8059070b 0x20da02cc02b0466))) (q (q (w 0x15043f2850515ee 0x18ac3a6871b11ee 0x233c27d87c5036e 0x37444f88da08467) (w 0x13945dc82330b02 0x8ce467893b0b76 0x8cc2b9c50f0a81 0x1d3438d800300b2)) (q (w 0xac458802b0c56 0x2c046bc47938006 0x362c31e87fb1476 0x213c51b87a30c5e) (w 0xf442a68557020a 0x16046e88da11162 0xc40e82330f26 0x30fa082c0590056))))) (q (q (q (q (w 0x1c32119c2e30532 0xd3409d80cb0192 0x6c0e4878b01fe 0x2d4422e88090466) (w 0x6dc29a80950a8a 0x1d9c47b87ad0f9a 0x16f42dd84fb1bd2 0xe7c410893b049e)) (q (w 0x1c6c3a786b10d2e 0x15021a6c62b0e9a 0x24ec2d685ff00be 0x141c2308a2680bf) (w 0xcdc2a085450a1a 0x1f2231ec31d0fc6 0x222c31e470d89f6 0xe9c1af805f0bca))) (q (q (w 0x1cfc15d874f0de2 0x18ac3a6871b0e96 0xe9c1af805f0e1a 0x1d3438d874f0de2) (w 0x18ac3a5873f0576 0x2c4c22e801a80bf 0x14d42d685bd0466 0x1f243d480951276)) (q (w 0x13ec27b8cb1170e 0x6ac0db81bf073e 0x1cfc1a6805f032e 0xac001862b0e96) (w 0x37a202cc10500b2 0x37446d0854d10f6 0x1642c085891b2e 0x2e0202cc1050006)))) (q (q (q (w 0x247a02fc6b7036e 0x143c6f483e9153e 0x13ec6ca42338a9a 0x37446d08233036e) (w 0x53202fc05f0b02 0x131403a80230fda 0x1e143d4846d012a 0x6dc27d8cb1170e)) (q (w 0x34843fe8197037a 0x1bc4473871b1372 0x18ac3a787450e9a 0x143c02f82bb0b12) (w 0xc015810500b2 0x1661998b728057 0x20ba02fc4fb0f79 0x6743ee853510fa))) (q (q (w 0x16427d8da70f7a 0x205445b8ded0576 0xc01588b31ba6 0xac1a4882e80b3) (w 0x536015882e820b 0x1f743cd81111595 0xea4423836f035e 0x270c4c189030746)) (q (w 0x1641998dd3029a 0x22cc082885d0576 0x17c01588150006 0x6743ee40598056) (w 0x26ec1af8535074e 0x1cfc2ff85c10cb6 0x18b43a7874b0de2 0x20546f6862b0576))))))) (q (q (q (q (q (q (w 0x16b400188b31ba6 0x13ec3de8da71276 0x4160158059116e 0x65c0e78a470275) (w 0x10e436b87dc829b 0x28c2119c0e51afa 0x2a04254434d8b86 0xe8e2a680ff061a)) (q (w 0x17041d1864b1939 0x1d3c34b85ad0bfe 0x1d2c39f874511ce 0x3fc1a688ad0c56) (w 0xeec16487768747 0x8ec48a825f00ae 0x18c45ed81eb03f6 0x15341d186470c42))) (q (q (w 0x1f740a6834d115a 0x1b1c35880ff172e 0x18ac3a288e70e9e 0x4da164c2330f36) (w 0x6b411a8d2917d6 0x10e40f581fb018e 0x1ac416488471586 0x1e6c315874f0d8e)) (q (w 0x6b642e882f0466 0x1f740a6887f0775 0x1ac434b80ff172e 0x18ac3a288e70e9e) (w 0x2b0a0a6c2330f36 0xaa40a68847185e 0x374c40a882f035a 0x41402c80031166)))) (q (q (q (w 0xac02f802b10ba 0xf441f4833e829b 0xe9c0d987771242 0x18ac22e874f0de2) (w 0xaec5898d57115a 0xda41d1879b0e7a 0x31120d6c5ad0576 0x3794147423381ca)) (q (w 0xea42ff8df30c96 0x239c39f83a70556 0x1d143a586f10d62 0x1e6c0d7862b0e9e) (w 0x21cc2d681ad0466 0x64a0d6c2bb115e 0x1ddc57d809b0212 0x13c3ee8505083e))) (q (q (w 0x24fc11181970366 0x22b41d3823b1496 0x26b437886c711fa 0x18ac1b4874f0e8a) (w 0x1e6c0d78cec8447 0x4e2111c3690446 0x1d3c68c8d2f0d8e 0x1e6c188862b0fba)) (q (w 0x22c11188470466 0x7ac0fd81fd04be 0x1874310863117b6 0x13dc6d381ad0c8e) (w 0x1646e9816d105e 0x22cc0a682bb020a 0x17c01588150006 0x8c0aa40038056))))) (q (q (q (q (w 0xe9415b8c8c8057 0x37e441040598752 0x5ba082c1b70cc6 0x1ac4065813d002a) (w 0xc7c0b9807d0d66 0x32e287893880fb 0x2c2209cc4610a7d 0x2d6c464414d80aa)) (q (w 0x5ce3f188c082df 0x129a0d6c81b106d 0x6dc35b422393c6 0x17344f187388467) (w 0xaac0a6864d094a 0x1bc435888e711fa 0x143c065871f0e2a 0x32e1198587037a))) (q (q (w 0x10fc3ac87091395 0x8ce287854316ca 0x1c5447388fd0735 0xea2119c50f0466) (w 0x3092164c3370562 0x286422482e703fa 0xe0424088170c5e 0x17d43b288090f9a)) (q (w 0x279c3b384570f16 0x1d143a688e70e36 0x199c51c88210c56 0x202c338881d093e) (w 0x361a18fc53d0006 0x37446d083818a9a 0x19c41e8831f0b02 0x2e0429e80031016)))) (q (q (q (w 0x17c42b98b5e863f 0x1d3438d853d0006 0xd4379439b8c56 0x1a9a01ac4a3094a) (w 0xab615685d1049a 0x1d46018cdf0e25 0x1e0c0e584c511d2 0x8d21d1c66716c6)) (q (w 0x17e457c823919ba 0x20f455f867f040e 0x7242048cf107ba 0x1db431683d100ea) (w 0xe8c33d892f0fa6 0x1584684845d08ca 0x1b1c34b853d093e 0x1d1439088e70e9e))) (q (q (w 0x143c5af85110a0a 0x143428386ff0c56 0x10e609883c11a1a 0x25a132c2ad04c9) (w 0x1634208409787a2 0x1db442f83d100ea 0x117423283a3125e 0x1b34398843904ca)) (q (w 0x14342838b5f093e 0x4c41e08d0d0a1e 0x996315874b0e7e 0xab643086671191) (w 0x996686850f04ca 0x324028825d1779 0x278c25381370276 0x1ac40a6874511ce)))))) (q (q (q (q (q (w 0x97620a80518e9e 0x2e444589d310a9 0x141c41a82ad04ba 0x3434282850f0a1a) (w 0x102a132c62b04ca 0x28642c681eb164a 0x13ec3d942ad87a2 0x10e6333870c882b)) (q (w 0x99468684150a1e 0xc7c29e80030736 0x143c59e8b5e84cb 0x1d3438d82650a82) (w 0x99629e80030c56 0xe066d083d10701 0x59442f439b8b02 0xe6c21fc6710b62))) (q (q (w 0xc7c13285810b0e 0xaa132c53d0006 0x14fc5dc845d012a 0x1dfc3f2807509ee) (w 0x1c6c0cb81b5033e 0x2d7c287862b0e9a 0x266c26284e50ce2 0x11cc59a402b8ce2)) (q (w 0x1ecc27b826f04f2 0x9c07280df03fe 0xf44465883f09ca 0x143c015892f10ca) (w 0x99429e800316be 0xae315874d0e36 0x9be23c846d19b5 0xc7e23c846d166d)))) (q (q (q (w 0x12a407180f102a1 0x102460183dd078e 0x23a403a84e5063e 0x1e0c3f483d1098a) (w 0x55c0c7431f8cce 0x132c58184cf06be 0x127c29f845f006a 0x1294078816f0a7a)) (q (w 0x117419f8762806b 0xf74240853f006a 0xc7c1e884c50946 0x23f43a381970272) (w 0x239c015874d0e36 0xc333862b0e8a 0x9940cf81b50a7a 0xd428783a2806b))) (q (q (w 0xc132849f036a 0x11b451440358a7a 0x13ec5c38cb100ea 0x4e626283d111ce) (w 0x4e40abc4650a7d 0x1d14015874d0e36 0x199c01a870d0c56 0x1c34287853d0006)) (q (w 0x14f40018667006a 0x38c60187028057 0xd6474892f1482 0x9409cc6230ab9) (w 0x2ac011870306da 0x2cd423680950132 0xd428284f70c7e 0x67c3b687d300ea))))) (q (q (q (q (w 0xc0cb816d036a 0xf4427288e90a7a 0x239c132802b082a 0x1202015c62b0e8a) (w 0x16346c340358a1e 0xd43ce816f8a9a 0x6c43d187a707a2 0x266a0c7c6710cce)) (q (w 0x67e29e80030ce2 0x6d629e84390005 0x37d42a6858d0aad 0x6d427d863f006a) (w 0xc0c7819f07a2 0x18ac3a2802b0a7a 0x143c386403584ca 0xac01a876e831f))) (q (q (w 0x37441c0402b84ca 0x14f40018671006b 0x10fc432419f8b02 0x67c40585890b0e) (w 0x14f4001802b0b02 0x67e10185ce8057 0x23e20dac5070a81 0x31240d642658d4e)) (q (w 0x207409883c10da6 0x30a0d6c6631182 0x25401184090f96 0x118c3bf80750392) (w 0x15145dc845d035a 0xc33187e509ee 0x239c3a786f10a7a 0x1d3438d81b50e8a)))) (q (q (q (w 0x14341e884c509ca 0xac31585f30a22 0x19ec4a8883e835b 0xa4a18fc4c5073e) (w 0x32342e282af0416 0x23419b83351be6 0x205c404867f00b2 0x1a8c208858d19e2)) (q (w 0x1b3403a81c904de 0x20643e687670da6 0x23609883c10de2 0x82e19b82651be5) (w 0xaec2f286d3074e 0x2cf4127808d02e6 0xc7c3168663035a 0x1414287850d0a22))) (q (q (w 0xf4426284e50be6 0xac29e8003036a 0x1d14473874f0de2 0x1d2c39f874d0e36) (w 0x23609883c10c56 0x8c01281390939 0x25403a80130156 0x2e1c3d4846d0132)) (q (w 0x74c27d863f1962 0x1c34331899b049e 0x17cc282850f0a22 0x2341e884c511d2) (w 0x1c6c015853d0006 0x3732012c62b0e9a 0x15b2046c3dd0942 0x1ce40468569033e))))))))) (q (q (q (q (q (q (q (q (w 0x22fc2a2845d00a2 0x222c3d385570a9a 0x198c2d88597020a 0x1d14390874f0d62) (w 0x1434287874d0e36 0x220c12e40998c56 0x2aba082c62b1182 0x12442a7813985ce)) (q (w 0x31242048301109e 0x31c502804f106e 0xf840468dc70276 0x1ac437883dd0942) (w 0xac1cf867b07a2 0x1e8c460881d1106 0x67e29e80030c86 0x8040ca890d1819))) (q (q (w 0x1704616856f01e2 0x1a4c42783951466 0x13945dc8095033e 0x5b43a287210e9e) (w 0x18b428887e50a0a 0x1174215839f0cf6 0x4142a284630efe 0x6d4286881d0f46)) (q (w 0xf4404c874d0e36 0xac0128d0d0c56 0x22ea082c53d0006 0xf4404c810502de) (w 0x9429e80031a1a 0x1f450940998056 0xabc15b8df312aa 0x1a84369874f0d66)))) (q (q (q (w 0x1d3438d8b3d0d92 0x82c67a407d8c56 0x1e2c369807d16e6 0x1d3c378880d1032) (w 0x1d3438d824f167a 0x416315874b0e7e 0x15a42ba82ad10ed 0xb9c07885c1181a)) (q (w 0x209c3ea84a71466 0x117451383c30172 0xe9c19b83350a8a 0x4140b982bb0bca) (w 0x3434282850d0a22 0x17c459e867b0c5a 0x14f400181b50132 0x1b1c378802b073e))) (q (q (w 0x1d1439088e70e9e 0x1d2c39f874d0e36 0x2e04012c0250c56 0x143c331870c8133) (w 0x81c58641059336 0x1cdc1bb82350bfe 0x934133826b0dce 0xc745138b050da6)) (q (w 0xe9c2a28b6b08c2 0x41415d87e30bca 0x143428385110132 0xc0128d0d0a1e) (w 0x1b1c378802b0a7a 0x1cfc3a6871b0e9e 0x3a012c62b0e96 0x1d8427b8065015a))))) (q (q (q (q (w 0x38c06f83cb03fe 0x20fc272855701ca 0x131447485971196 0x6fc0db85b107a2) (w 0x6dc4cd802b004a 0xb8a04cc02b004a 0x2c405582731aa6 0x1ea404a846d00ea)) (q (w 0x18b427d8cb1170e 0xc04c85f10cf6 0x6ac0cb839f0a7a 0xac01281bf036e) (w 0x6f40db83848133 0x6f404c8384815b 0x960158025036e 0x266262894d107d))) (q (q (w 0x13142f986131185 0x37e04c80250b0e 0x37c0db81650f7d 0x160401580990b0e) (w 0x26627d85b1004a 0xc04c8dd10735 0x376204cc0250a7a 0x312c4048c1b1a32)) (q (w 0x7f40fd854d102e 0x201c1e888cb0aae 0x1e2c41083110f9a 0x26401285810056) (w 0x16c429e80030cc6 0x1efc11980ca81bf 0x15346ea88770f3a 0x161c2c083d10aae)))) (q (q (q (w 0x9401580df1b96 0xc33185f10132 0xd427d85b10a7a 0x942c0853d0006) (w 0x16c40b28dd48057 0x143c01a85810cc6 0xc01285810056 0x38c52840258a7a)) (q (w 0xd62e18bb08057 0x26641b89531b65 0x1646f983651aa1 0x131463740cb8da6) (w 0x416338818081bf 0x41449783d115cd 0x10420b2c5990b62 0xf4426280790b36))) (q (q (w 0x2d020b9c45d02df 0x14fa0c0c3b506be 0x1d3438d802502e6 0x259441d41738c56) (w 0x3946d941958482 0x37cc02c419f8f9e 0x2dca0d6c6d300b3 0x2a84199854517e6)) (q (w 0x82e2d8862d0cc6 0x82e1058be70c55 0x8ce3e889d30fa5 0x1f3c0cf82e717c1) (w 0x1664105424d8fa2 0x6546c488248417 0x4c4012822d0a7a 0x6560b985110a1e)))))) (q (q (q (q (q (w 0x1e42ce80e518bd 0x276a12ec6630f9e 0x1e43318c5f1ab2 0x1174208849b0b3a) (w 0x1e42ce84e50a8a 0x97627b825d098a 0xa143d48b3d0359 0x1f840cf87e509f6)) (q (w 0x2ee20cfc1310782 0x26427284f71aa6 0x72465040998c5a 0x6b6419877b01ca) (w 0x3282132cb3d0195 0x6b4132894703a6 0x9740cf8099049e 0x141409883c1004a))) (q (q (w 0x5cc28885070a1a 0x1d3438d874f0de2 0x328204cc1950c56 0x2640cb81b7128e) (w 0x328204cc025032a 0x72c48b8cc90056 0x2792015c079098a 0x99438988cf03e6)) (q (w 0x1bc438d8109021e 0x1d3c3a68db302a2 0x6dc41d89510c56 0xac43484fb0f92) (w 0x2d8c46484c500f2 0xf04012849f0132 0x141c286850f0262 0xe544b3409982e6)))) (q (q (q (w 0x38c069894f0fea 0x189c47d419581ca 0x4441e988231556 0x1e40ca815119f6) (w 0x1414012824d098a 0x65604c81730a22 0x1e4088895102a1 0x6545b18853098a)) (q (w 0x127c0b9850f0132 0x6c45bf4099804a 0x247441941738f0e 0x2a0c65a419590c2) (w 0x1a0c34e805b0a82 0x16e00b80c90d0a 0x16c20a891d01f9 0x4ec0638031032a))) (q (q (w 0xc0c05c822d026e 0xb6c3b0419581fe 0xe2433384fb0776 0x6ec5d98173082a) (w 0x6540cb81b1034a 0x1d3434b86b10e36 0x9441a862b0e9e 0x35ba0b9c6490132)) (q (w 0x6d4132419588da 0x360a0cfc3030172 0x6b633184f7071e 0x6b43d1819f0709) (w 0x1e1c3c68d0d0a1a 0x34943a786f10f3e 0x18ac3a6871b0e8a 0x23020cfc09902e6))))) (q (q (q (q (w 0x94116805b0416 0x1ac409d874d0e36 0x32c20d6c62b0e9e 0x266c3318c7709f6) (w 0x1458c835f16fe 0x5c69280b9035a 0x4ec3a286970062 0x18ac3a786b1188e)) (q (w 0x5cc181819f01fe 0x5c064869a835b 0x1f0434f8d0683a7 0x6b412781d309f6) (w 0xc400b8d0d0a0e 0x67c07f8c470276 0x1a5c05c8025045a 0x1d3438d874f0d62))) (q (q (w 0x2b418181730c56 0x3292056c09902e6 0xb6c0c041738ce2 0x5cc2ee81cf0303) (w 0x1e1c38d878d0692 0x18ac48287450e9a 0x1e9c2878791004a 0x34b20b9c099015a)) (q (w 0x21c41d419f80ee 0x2324434805b0f92 0xc4252850f16c6 0x1c6c09b813b018e) (w 0x1d3434b86b111ce 0x3fc315874f0e8a 0x94116849f02e6 0x21e05683030172)))) (q (q (q (w 0xd2427d81810ddd 0x9431587450f1a 0x143c3c88087032e 0x5ce04c80ad0f4e) (w 0x8441f286f50d79 0x18ac04f87448303 0x6c40c78173013f 0x21e056808702e6)) (q (w 0x159c3ce858f1bad 0xda436f86530946 0x2b401287a70a1e 0x18ac3a288fd11ce) (w 0x35720b9c099010e 0x4ec464803100b6 0x6f407f8c470802 0x1ac4473871b02e6))) (q (q (w 0x1d3c3a2874d0d2e 0x2e405680870c56 0x94116853d0606 0x1e4465b878c80b7) (w 0x26402d878f004a 0x166c1e8840a810f 0x5ce2cd8a0a815b 0xb9c1a98be31385)) (q (w 0x940d6cd0b031f 0x74e02d80990f1e 0x325a126c0d90ea5 0x1e3412ec1f507a2) (w 0x99e04c87a3004a 0xafc3af807702e5 0x86c53f41738b86 0x99c2f881730f3a))))))) (q (q (q (q (q (q (w 0x1e3417381d30f4e 0x16c04c878f004a 0x2643c64087810e 0x34c4614824c82e7) (w 0x1e1c1ca817314c2 0x21c28785110f4e 0x16c04c878f004a 0x5ce1d987b2810f)) (q (w 0x74e03380710e39 0x2a8a056c0770159 0x3434287850500b6 0x15a43168ad2849b) (w 0x2e444587d5072a 0x34d42ff42678786 0x1d2c39f807d16e6 0x3f436487290c56))) (q (q (w 0x20dc1278d0908c2 0x18b433086630b82 0x20cc3e7839516a2 0x1c6c13388231076) (w 0x18ac3a2874d0e42 0x1414043805b049a 0x1444283850d0a1e 0x26431788311a1a)) (q (w 0xd7c4be89c281fb 0x93668583331426 0x9be3338b2315fd 0x33641ca80d91b6d) (w 0x8cc137883d14c2 0x25a406c87128467 0x214c4348a6119b2 0x8ce282823316c6)))) (q (q (q (w 0x9407e850f0416 0x82e02d8511093e 0xd545b9807d0f61 0x212c283850d0666) (w 0x18ac3a6871b049e 0x127c28785110466 0x3434105884f010e 0x1f601280fd00b6)) (q (w 0x4aa137c59b1361 0x31c09b84a1167a 0x1f4137862505fe 0x212c105884f03ea) (w 0x1c843a786b1045a 0x18ac3a6871b0e8a 0x9402d80fd1a1a 0x27cc440407d810e))) (q (q (w 0x25c44fb80c703de 0x1f4095c2e7031e 0x3f4315874f0d62 0x25da03ec087004a) (w 0x2984126818f8236 0x8cc03e8b6310a6 0x127c686850f0a22 0x3f4043805b004a)) (q (w 0x28c282826680fb 0x239c3908a5316f6 0x1f603e862b0e8a 0x2124051c1f51431) (w 0x1f407e805b004a 0x8ce46383128417 0x18ac3a786b10255 0x22fc0c78d2a8257))))) (q (q (q (q (w 0x3434287812b16c6 0x9424f820b14c2 0x1f603e80fd010e 0x1f40d8805b132d) (w 0x13ec0b940fd810e 0x6c40de812b832e 0x5ce07e808700fa 0x63e0cb8a870f89)) (q (w 0x261c3f28a0d0efd 0x10540cb818f069e 0x6940d881bd004a 0x3f4043807d0376) (w 0x1e0c59189fa831f 0x1f3c50687688417 0x1e84434424d9766 0x940b9818f049a))) (q (q (w 0x6940d881bd032e 0x3f4043807d0376 0x21a41a7820a82e7 0x65c287812b0f92) (w 0x1f7c1a78a0c8257 0x5cc6fa885f0ef2 0x264012862f0256 0x6c40de819700b6)) (q (w 0x21c03e81bb034a 0x25a45da405b81fa 0x13ec4b88a0f0f52 0x69407e805b080a) (w 0x21c03e81bd0362 0x36ac4d0405b804a 0x318c2d8874900f2 0x19c402d8581004a)))) (q (q (q (w 0x23cc23b8d8280fb 0x1f46d285b1020a 0x16c2c085830ce2 0x160c41b407d804a) (w 0x1c0c272800e810f 0x23a4071846b08ee 0x1e44497883f02ca 0x16c012808700fa)) (q (w 0x266333853880fb 0x2d1c21889190905 0x33540ed866702de 0x26604c80250a7a) (w 0x26407ec62f0f39 0x241445f409980fa 0xfea095c8490fbe 0x103448b844b021e))) (q (q (w 0xf44262807902de 0x43e2c0849f0256 0x23a41e88ddb0819 0x4ae0fb84c500f2) (w 0x16c01281658b02 0x3f402d8025021e 0x2d8a087c07d0132 0x264087850f0056)) (q (w 0x1f407e8025093e 0x13944ed402b904a 0x368c08288f308ee 0x19c42c18581121e) (w 0x16c6ef805b004a 0x20c4015813100ba 0x2094015813100ba 0x13946d6816e8057)))))) (q (q (q (q (q (w 0x21c3c684f7004a 0x4ac418407d80b6 0x1604012807d01fa 0xd646ba407d80b6) (w 0x13ec2728cd713b6 0x198c27b8aa107a2 0xac1cf80250c5a 0x208c625883a810f)) (q (w 0x20dc03e802b010e 0x4c402e88310b06 0x232a015c05b00fa 0x974012405d87a2) (w 0x176422689ba80fb 0x7d455088e31a76 0xaa043c6630c5a 0x34943a2407d80fa))) (q (q (w 0xd24556826e8133 0x160c43280fd83ea 0x41407e885e820b 0xac02d80250146) (w 0xdc0c0410580fa 0xc2c18684a706ca 0x1e8a01bc8e70e16 0x12a2087c79d0b06)) (q (w 0x145c47386990aca 0x239c6de417381fe 0xbfa0c0c6a90e16 0x63e0638af70c82) (w 0x6042878c47119e 0x5cc28285110fca 0x16041e8855f0b06 0x31f408780ff0c4a)))) (q (q (q (w 0x16c01281f504de 0xde01b86a882e7 0x143c623818f117d 0x143428887df006e) (w 0x3fc0b989990a0a 0x157c3128c7d021e 0x160411683d104de 0x286401281f500b6)) (q (w 0x235201bc02503ea 0x1f408280370146 0xae02d80250056 0x112c1fd84f7001d) (w 0x1e40b784e5081a 0x43c01bc3d1098a 0x6f40b2810f8b02 0x16c03e802b020a))) (q (q (w 0x18ba0b2c49f004a 0x6f408781650146 0x127c015807d020a 0x368a015c05b004a) (w 0x19c469483130bc6 0x37842ab8625104a 0x942d883d119ae 0x1f6015805b0b02)) (q (w 0x34f42ab88410c5d 0x28e2d8854d03ee 0xf2a082c00b0791 0x13942dc8011001e) (w 0x16c4331893b09ee 0x34646f38dd8821f 0x20ec3c683110f9e 0x357c66b8557021e))))) (q (q (q (q (w 0x160424f83d1006e 0x16c403e802b00b6 0x84c121407d804a 0x342c1a189c31a2a) (w 0x1604012807d03ea 0x94051802b00b6 0x1f6015805b0b02 0x941e88de11bbd)) (q (w 0x1f4015805b0b02 0x4ac0fa862e8057 0x1604015807d9432 0x20bc012c02500b6) (w 0x16e1e88c8e8057 0x281434580f5026d 0xea41b18b8f0147 0x1ac437881af0512))) (q (q (w 0x172087c62b0e9e 0x1d3c363820903d6 0x28c6f9405d8c56 0x6bc0a682ab021e) (w 0x1ac438d805d1aba 0x18ac3a7874d0de2 0x56c015805b0f36 0x20546e78663134e)) (q (w 0x21cc45788ad0006 0x165c640402b804a 0x130423d85b107a2 0xae24f802b0cde) (w 0x37ca02dc1a3074d 0x94346405d940a 0x94399882e8147 0xc3cd83d10c86)))) (q (q (q (w 0x119c11d410f804a 0x1a9c36682690e0a 0x355c300842d0882 0x1cfc473874f0d8e) (w 0x23f42e18bb10e96 0xa3a095c62b0e8a 0x2b720adc5050412 0x9e40b485e903d2)) (q (w 0x6c05880af04a6 0x1ddc0e7809508da 0x4ac3ee82a9057a 0x21744ec89ff170a) (w 0x239c45988af10e6 0x6e315874511fa 0x10b42d780510e5d 0x1d2c39f8ba50bfe))) (q (q (w 0xaec0d783a9066e 0x1982028c74f0de2 0x1b2c35c81ed02b6 0x1442e085c71be6) (w 0xe9c19a833706be 0x6bc33d814d0752 0x10f400d839f0576 0x369c31f863b0f7a)) (q (w 0x1ac436384fb09ee 0x43c315874f0de2 0x21cc45780031166 0x28c0158dd1004a) (w 0x104401f84068037 0x14628284808057 0x6a051c9510f4d 0x13b4456401b89da)))))))) (q (q (q (q (q (q (w 0x6e012801b021f 0x31e2095c1031739 0x1a5c07f83690b4e 0x56e3a288fd0e9e) (w 0x1e544be80d91b65 0x5965308c291a5e 0x5960b283911a65 0x6bc6e38a0500b1)) (q (w 0x1e6c2cd803682d3 0x13b424f80250036 0x217407e882e806f 0x5a402f40fd804a) (w 0x211c07f867f1a9a 0x21cc04388b3035a 0x1d3c35886f1115e 0x18ac3a2872111ce))) (q (q (w 0x17e012882f01fa 0x56c3ee8165108d 0x20bc02f88b70622 0x17e01280fd0c56) (w 0xf4464b81f5105d 0x9402f85831166 0x43c00d803709da 0xaf4211401b804a)) (q (w 0xde1b48c9c804b 0x17e0fe83db0ab9 0x18ac15d836915dd 0x13b431f8002810f) (w 0x1f42a683d10aae 0x12aa001c01b0b1a 0x15ea00dc51f0976 0x12aa03ec3ed0b2a)))) (q (q (q (w 0x8207ec485096a 0x1754574410f8b2e 0x59611e83b682b7 0x5be08f81270df5) (w 0x13940b78b8b095d 0x12145df84f7096e 0x20cc45188c5112a 0x203c44d416f9096)) (q (w 0x12c1134173916a 0x2f420c0c5790aee 0xc42d418f8cca 0xc41541ad90b2) (w 0x7b601b86ea83d3 0x7de0dc81a30ec5 0x7dc3e981a10ed9 0x82e025831a8343))) (q (q (w 0xee2113c0030e01 0x2d5c1a481fb1a52 0x93633981e9047b 0x9763ac82011259) (w 0x92133ccb703d1 0x1ab444985850d8a 0x36fc09a8df11132 0x31c05b81eb03f6)) (q (w 0x112420e8b570692 0x99c408805703d2 0x1e5c3ec877301f2 0x7440f081d909da) (w 0x4d6339824d032e 0x364c17286870625 0x19cc0fd8d29076e 0x25ec5ab82e70692))))) (q (q (q (q (w 0x9361f384aa83b3 0x76627681d91055 0x280420e811f1109 0x223c19e882b05ce) (w 0x19cc09a81d909da 0x147425d824c826b 0x319c01083c883b3 0x11a41f381d917a6)) (q (w 0x2fb2126c51d0976 0x16a2133c4bb0a3a 0x2ee465c83c51716 0x12ec00780110016) (w 0x19cc11e8d3684d3 0x226209ac13503be 0x13b4634423d8b12 0x99c13cc4e109e2))) (q (q (w 0x4a2147c67303be 0x4d425584af0a42 0x12ec2708b8b051e 0x191c1a48d368527) (w 0xa4c0ec800e855b 0x154c156429389c2 0x14745c18409081e 0x187c1e48bd9001e)) (q (w 0x12ec2708b8b0526 0x2c149c4f10ce6 0x1c09442ad8022 0x12bc26c853a855f) (w 0x172432942bf8962 0x166c2af42e38a26 0x47c1e242e587a2 0x5c09b431f824e)))) (q (q (q (w 0x147c12d40178276 0x1274269850084b7 0xd3e03a8768867b 0xd6645c804b142d) (w 0xd8e0fe8ab1145d 0x5de0bb832506b5 0x12aa143c2870611 0x16ba192c3c70792)) (q (w 0xb5a1b6c6d10e5e 0x30841de837785da 0xe160dc8a3c8703 0x351a1c7c0031121) (w 0x7a4416439b94d6 0xe8e2498d3e83d3 0x287a1d9c5b1182d 0x18b43f743c18a3e))) (q (q (w 0xf8628f8a9a8787 0x2f3a1f2c1d10e81 0x49460644058c66 0x8042bf8750882b) (w 0x193c18785c10b86 0x12cc07881250e86 0xc3e1e483c70796 0x107638884ed0e01)) (q (w 0x12bc211c4b90e01 0x32544ce83c9078e 0x107461d81bd0356 0x127c20c841f084a) (w 0x10e62118c948857 0x6e1e483c70035 0x10f625587ff0811 0x151422e84b71985)))))) (q (q (w 0x1c6c21583c7078a 0x6c61d862b0e9a 0x1c042128419083e 0xaec37e8d6d0ee2) (w 0x6c61d842b074e 0x10fe2128419083e 0x160c3a88d110fe9 0xaec37e843f078a)) (q (w 0x12ba21fc42b074e 0x11061e483c7096e 0x26c403e823f0819 0x160c37e8751096e) (w 0xf2c31585810b12 0x1c0411fc3c7078a 0x10fc376874708af 0x87f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012062339038109700),(1,16980287575),(2,2435096330065307287556),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,1261025489527685125),(12,6287762395322985626488614850469894),(13,9408852905715328663684),(16,1044953874766020741),(17,7674566192526900969608),(18,89464680084040120937947153),(21,1044953874766004359),(24,11437373169105750794247),(25,1612345848115683335),(26,14093884491596093415511),(27,15237582609869884022809),(32,122607224676495),(34,8191250673024489439367),(38,59847953106111429574983815),(40,1860109250174263399),(44,8194885795656482901271741005561885),(45,11806208975237974056985),(46,2150098845719558013830939430526982),(47,1062973771169046661),(62,1040455773166313638),(67,38387564205335233721344032),(70,5679649156072070306680192903675929),(75,1044952225498210449),(76,1697904892637011999),(79,468426044131958809),(80,1035950524204638342),(81,139647976980504),(82,15237582615368918556697),(86,959381083128144017),(92,1491011),(96,123709487833223),(97,7969709596305985274001),(98,968373436022988947),(101,435580207154399965940830382033066233430045),(102,468391955110461448),(103,58491711424075266906401996520458231828),(107,959367336615452819),(109,534850246823776878918754173062),(110,815247201072816281),(111,959359639631347860),(126,1013431976379195590),(128,1540282755446136851),(130,8043730788922128744582),(131,212945636025492529259076435972),(135,1085486271412355205),(149,15237582609869884022815),(150,963870386419859607),(151,954848893111279751),(154,139103321989303),(156,9408979012556504359093),(166,10330361346456203501573),(171,1585329197751713809),(173,1085495069048955078),(175,129757943079076),(176,75565944255605904046964895),(177,123709487784071),(178,77378373754336013704290469),(180,3568500366793346693032449944603238202729480198),(183,7181353014),(185,138554639450208),(186,1148557008301383839),(187,1135012671898615963),(189,972877036053012613),(192,71939646596776408078729384),(193,815244451219816580),(196,623994323909180582197724250245),(197,345764107516461582118808967110381446242440),(199,77078356133924276428062926),(202,7637744768021773295752),(207,106115020169361),(208,864777999537676313),(214,139102583783488),(218,1585320401255981088),(227,5172583969358076896419974768468118),(233,1080956829100482672),(236,123709488251087),(243,170982581846078),(244,16980295860),(246,11843381700307326525465),(248,1139538264241578153),(251,711647910324084761),(252,99517413433477),(258,99517144924221),(260,89464348038143194538647559),(261,7342659925882862485639),(262,1396172513024851975),(263,15503532165),(264,10847144907794660253702),(273,123625283020393905364606980),(275,1139490979067232343),(281,1148518522240204966),(284,10920936392637465042952),(286,131955623272489),(287,113646960103073831501987953),(288,8265100717857529208985),(294,1044958823038181559),(295,1585329197751476241),(296,311992928758686608703401328670),(299,111225344837124888237309997),(301,1148557008301646014),(302,1724970473886646375),(303,12483674284),(306,3925366735148544090211014647609288722236047389),(307,1153045214095073440),(308,68010121102126211715170406),(310,57180913590294),(311,124259109511332),(314,1153060604975915181),(315,132506654990502),(316,16980385998),(317,10330613552982870097937),(320,130302598054029),(323,1396149973036703791),(324,468410099535675424),(325,13503521126143398363185),(327,1139534415212847257),(329,9335065929423644672132),(338,5172633491494854327299237135769750),(339,959372835650085017),(341,11806488200064071442464),(342,76472860107361394691244225),(343,6715326495144419672197),(345,14610330271413866733609),(346,11806353092076256960529),(351,628941247772833425907936116886),(356,11806208965891655467037),(358,1085469776657350801),(359,1135013219036807222),(361,10367642179909596930073),(362,106115355779217),(363,132504104681649),(369,14093884491595690663998),(370,129756667650212),(379,118761551470739),(386,140204712665261),(387,19647332212727234408218646),(391,520002968743257931949863352819783341842494),(392,572004985794191385),(399,968382234062151812),(402,8191327264453851922564),(404,981889732597473426),(406,106115422920873),(407,8228220748206714683528),(408,89464680079540369936924708),(414,623989487615682896509439017108),(415,7969930297429825101969),(421,896316943107244164),(422,38387564205356124442271766),(423,98966315278352),(428,140203907670151),(433,1044952223686230149),(438,4021867631414518071340),(440,1720444882952609847),(443,1085473625350758577),(446,140200686117036),(448,5192893615154119108661173332279456),(450,11806208974137992618001),(455,139103254085719),(460,864796144030818462),(461,869294245563146388),(462,9371810781190369230996),(465,534854480056393882381694255191),(471,8191327264457341788313),(473,139104396042404),(480,1148557009174143191),(481,140204713058492),(482,108311694327940),(483,109411205955716),(484,116008275722372),(485,124804368744580),(491,119861063303365),(496,1148541614467752086),(497,1468220762757849094),(498,77379554463065167451660447),(506,1153060609002537147),(507,6641530511650326749316),(508,8560329705974398263431),(509,1035945575865442438),(512,12618144956902162227225),(514,77380661375804228358594766),(521,4058752127205888016406),(522,9408807852129016660127),(524,112709740839044),(526,123704857116804),(527,113809252466820),(529,8006855286032268574852),(530,120406322233476),(531,139102516789428),(532,1040435979809554582),(533,7932757550916841250849),(535,1044953874564694152),(537,9445818464106941358256),(538,16980385820),(540,4422102624560477789119090802065432),(541,127008694296791),(542,7139943035569870602125952512958496),(543,631414405185401050965301796926),(544,7933059300888908185732),(545,1612345848116158543),(546,108211847831768195266109472),(547,1153054011261837488),(548,1139516820879220884),(555,13872919897622809968753),(576,1860056472676524126),(588,8560307183028324827285),(606,9408852905718818726041),(621,77380144857966262831538351),(622,8191327264457945718919),(644,1697926886091186270),(682,116010624778388),(696,972894631594926228),(697,1585336894333050912),(719,76169005104756330835918878),(722,9298028299147228397598),(724,8892371098751481725124),(725,1134991228535906436),(727,200118431744044),(735,1135039063399170220),(741,1720444883556900943),(752,1148545463831945391),(754,508942496047636512),(755,1144046262788341966),(757,77380661434356521609183406),(758,1144046262788145326),(759,1144045712428351662),(761,207264452165664),(769,1134994527540666500),(772,1148550409084117152),(791,1139537711398584407),(796,1144052860663316666),(828,15973802199),(831,1540287703248461831),(832,38385424085766964454301704),(834,1787965337157812228),(836,1751958533056086060),(837,1823994134176776196),(839,959366236768223379),(840,118761551200403),(841,31435871731111196889522201),(842,423386197419933718),(843,3547447),(845,19948751844240868136501252),(850,65289927291495658212761735),(853,468391955110477844),(855,3514649),(856,3547417),(857,3547421),(858,138553096519884),(861,3252519),(863,3350823),(864,11474343210751126437896),(865,3449129),(867,3547433),(869,1783483730447679532),(871,1819512527466643500),(875,69824827285535),(876,38387564200847577683779625),(877,12987016787982039621649),(879,207262103035942),(881,3350845),(882,105015844151468),(884,139104395993264),(887,5756068777312087449624),(888,3547457),(889,32040297760945562395926534),(890,3318087),(891,117112082473108),(892,9408979020804318199989),(894,756685010740740136),(896,116558031536260),(899,227055460081734),(901,3383607),(903,132505581297871),(904,138548264091780),(905,1143994578694602878),(908,1950128462002315286),(909,3514721),(910,1080944183911415920),(912,3383655),(913,3449191),(914,711654512695975969),(915,3837386676580274069545),(917,3285357),(918,572010485298741280),(922,963850593599782998),(925,314470926191642825358326612016),(927,3481969),(929,819735405523927094),(931,3449209),(932,139101174472878),(936,1035908187637710950),(937,684627416702812184),(938,227064117452910),(939,53199193175658590463164552),(946,1585320400987086873),(952,657604719426961424),(958,1139511323186667673),(964,9445881516150992003248),(970,1008886589873487968),(981,1044931881915711621),(986,999919528296767638),(987,1148557006153883808),(993,633901772974109457307273527455),(1003,711649014467035166),(1013,72241878047170970334699728),(1014,188026622558295),(1016,4685909891719199383577),(1017,132506655146191),(1018,98965845491844),(1019,8892118866382264983697),(1020,11806488200064943783967),(1024,127008022667411),(1025,77380144799411771630887057),(1026,99516071190662),(1031,132506252386440),(1044,1085491219751043205),(1055,1139543211373142164),(1062,9298028307393566195766),(1067,1396163717603188767),(1073,9335183005420965167254),(1078,8560329705973257527431),(1080,210560637919254),(1082,76171218831155811610493076),(1084,9408969986663605567636),(1085,1148545463832297679),(1088,1148518522240204950),(1090,869295345343234198),(1092,7859069664260307075112),(1094,1080990366486749295),(1099,9335065917328211706009),(1106,1085491219751551172),(1116,140203907670214),(1123,140200551833772),(1125,139104395755684),(1129,11806208974138932191261),(1131,2892057),(1132,104465887043734),(1133,8892375605650314879142),(1134,1400689309610598431),(1135,972895730904850567),(1136,3579060201952221798408),(1138,9408812373322977894598),(1139,3383639),(1140,14295441555),(1141,154485544902678),(1142,2287643980713353723924),(1143,10330568524683647590420),(1144,1720444884228038718),(1146,1153061708313116883),(1147,1585320400987365407),(1149,959366238378991749),(1150,3383679),(1151,56826191963905616159858828),(1152,954847243776589854),(1155,1148548761762881695),(1156,123709488226454),(1157,972894631594729605),(1160,15906537584),(1161,8302007698110253547656),(1162,106115691282591),(1164,1153061706366836926),(1165,7637672709877039988872),(1168,14563876960),(1169,13577312605488175251504),(1170,999917325045055623),(1171,1148518522240098454),(1172,972865490711134343),(1173,139104396001476),(1176,62568294459169925386870920),(1177,59848580340443732211957862),(1178,1044962122311327910),(1179,1013410532210974855),(1181,1153061709319864508),(1182,999917878961758343),(1184,4685864843627156733983),(1185,2398346975798534316054),(1186,9261116804849248575636),(1187,10268876828),(1188,106115355779241),(1189,954869236693827710),(1193,131951664210032),(1194,262470492037476332793191841836),(1195,1148557009375445188),(1196,824258248953741447),(1197,103366241001619),(1198,117110606307475),(1199,9445818439365111021737),(1200,118210855846020),(1201,9408654724793481027741),(1205,9408979020801700700329),(1206,1441256888481480736),(1207,10537345173),(1208,103366375415956),(1209,105015844151461),(1210,972895731106177159),(1212,1585320401456848921),(1215,123705661571100),(1216,954851641957023808),(1217,2629736),(1218,8560329700476370673860),(1220,633901771793504321941212995729),(1221,77380661308242536426627225),(1222,38387564200847578690469936),(1223,9445881521098123239623),(1224,1144045712428294318),(1225,77380661420840224095264902),(1226,7969817696441138839687),(1230,689133764974657566),(1231,9445818456959444320409),(1233,77077544414117043620905126),(1234,118761551708308),(1236,972865490711134353),(1237,1044959372391325892),(1238,13909417045358889328681),(1239,1153060609002578101),(1240,127558517170340),(1241,1017933926403367090),(1242,711652310518341665),(1243,572004985794387999),(1245,1153061709319880926),(1246,572008833883758630),(1247,9298240004618700030148),(1248,972895730300788883),(1249,139100905971886),(1250,14430150804),(1251,139103322144974),(1252,100617461989524),(1254,139103792021709),(1255,1139534964633067667),(1256,106115020243117),(1257,1148557008100139191),(1258,8855121781692070961176),(1259,3514711),(1261,119860593524916),(1262,2547816),(1263,1085491218207924381),(1268,193528073035808),(1269,5192871332535827907674167399800992),(1270,84628386433217748785111057),(1271,1017933926738911410),(1274,824258248953725061),(1275,103366375415972),(1276,1040433780048076967),(1278,103366375415981),(1281,103915996954781),(1282,14942159953224739758086),(1283,1139534964968611987),(1284,99517749108884),(1287,864776896871931929),(1288,4827787959666002072814074915397640),(1289,3837359652233730818073),(1290,257511174986999933356833144849),(1292,15503892644),(1293,9408965508355296051359),(1294,10330424401798990340103),(1296,8523251546599871127699),(1297,1126026915134218418),(1298,767600205018302563057305698326),(1301,999917329071923353),(1302,106389641590200916993515552),(1303,1044959372659425413),(1305,9408965508355497320607),(1306,9445872508951737106596),(1310,11806208974137992675345),(1311,508960088569397265),(1313,76169411045732989051043988),(1314,99517748904069),(1316,972895731307806868),(1317,1720444882482896927),(1318,113260906135695),(1319,1153027619626934417),(1322,117110136447123),(1323,1720444884228038750),(1324,1724939137402593318),(1325,963857191877664901),(1327,8302007728900404797638),(1329,1540278906014343187),(1330,972895730301067411),(1331,77077322904565522776719508),(1332,9408965501208202059959),(1333,106115557138606),(1334,1144046262788087982),(1335,1071984270166646959),(1336,71633024271780577488011302),(1337,972869339471618183),(1338,7969808689242353901701),(1339,1396149423549374502),(1340,1144014922813980820),(1341,1153060609606516845),(1342,69520245214845787398537369),(1348,13909417042061830922265),(1349,1040435979809603759),(1350,468422194700410905),(1351,1153054011731607728),(1352,1153054011731746992),(1353,62870046294216368882516103),(1354,10330568516987066195975),(1355,75564874335441879278280861),(1356,1148524020133937318),(1357,1013431976379195542),(1358,103366240837765),(1360,1153060609606951100),(1362,1080990368634232943),(1363,1044962122310688903),(1365,7969952822025031950489),(1366,124807187701924),(1368,124806717800596),(1369,968391031027835033),(1370,9445881521095975510191),(1371,9408852906269715513494),(1372,207262103035926),(1373,824256598411124871),(1374,1040432131183132807),(1376,5192928283521619084813092766679174),(1378,9298023808193663434908),(1379,131403921899695),(1380,9445881522744773197999),(1381,100617462079638),(1382,9297848146915528572982),(1383,8560329700476370092167),(1384,111225861386506744800010288),(1386,100617461899397),(1387,9482639882560392560776),(1388,1148518522441531542),(1389,1148524020133961878),(1390,8781650092015765151889),(1391,9445881522745175892149),(1392,1148550411634352305),(1393,8486358058453056209064),(1394,1135011022027219100),(1397,7969952822021810364549),(1398,1134988478413979672),(1400,132506990731460),(1401,1148518522441425049),(1402,959376134184804486),(1404,1396163716931960851),(1406,103366241173637),(1409,1720444883154198590),(1410,123314603042287727034376258),(1411,7822234725107067043972),(1413,436896996973273119),(1415,11806425149670160670752),(1418,869298644213735593),(1419,968373436358566035),(1421,968380035039142047),(1422,7969961813278951940243),(1424,8301994206003069091976),(1428,3910984495092619116572),(1430,959366238378950809),(1431,7969930302377627287687),(1432,1148536666665402575),(1433,11806208974138261053457),(1434,981897982156210240),(1435,1144034165945630846),(1436,7674638256169058181253),(1437,1148557008100139198),(1438,1585329197751574560),(1439,1396185707164459033),(1441,7969961827575153287318),(1442,1148557009039663292),(1443,140204712665279),(1444,1135039063399170237),(1445,127008492937429),(1446,122060220833942),(1447,1148557009375576286),(1449,9408924967160811806901),(1450,1135025315879510148),(1451,1139516820879220900),(1452,9371954918370355814558),(1456,999917878961823879),(1457,1144031963700273247),(1459,1139538264241643693),(1460,631425591586592153365460287678),(1462,127008023158934),(1463,9298118379386046660742),(1464,2433128),(1465,468410099401359392),(1466,7932955736241568268447),(1467,972895730300346391),(1468,1720444883154100286),(1470,9408965504507206557855),(1473,999917878961578119),(1476,1153061709319626945),(1477,981902929958592644),(1478,77380587633869974691815598),(1479,14905446628855839596585),(1480,8892375605650314944687),(1481,981902380337037398),(1482,1148548762098712766),(1484,972895731106373767),(1485,1724914395572043808),(1487,1148550411030372524),(1488,959372835784401053),(1489,999917878961037335),(1490,111225344864159681416273961),(1491,1144052854421200991),(1492,7121298999747663880337),(1493,7969952820925654245509),(1494,119688342092277903713206338),(1495,1004420928631717918),(1498,959366236432547868),(1499,869294244891959444),(1500,1080983771162443888),(1501,176475777458198),(1503,118211795656837),(1504,1040453574210543766),(1505,8560262142083242008711),(1506,237501021814816),(1507,70126220951332925597876358),(1508,1720444884026400823),(1509,594281344819634416248090132616),(1510,7969952822025031950483),(1511,77380661420845722727334094),(1514,8523395679932774531204),(1515,77380661420846271945867423),(1516,123709689569415),(1518,1396151622303997977),(1519,1396172513696210991),(1522,1148538315999994054),(1524,100616454529047),(1527,9445746394416597426329),(1528,9335065917328211574932),(1530,8191327264458147291289),(1532,1148557008704118973),(1533,1144037465621381278),(1534,111225344855152483302383633),(1535,950343643813716100),(1536,7969714103204348756103),(1538,14093884491596093440062),(1539,8560253137630484283478),(1540,972865490711117959),(1541,5756032705080064180249),(1543,1044942874816946247),(1544,1153061709118160991),(1545,1085495068713197741),(1546,12986944724889504325663),(1547,132506990731428),(1548,139104396099809),(1550,117110136520837),(1551,972895731307823254),(1552,8486358058452854882472),(1555,99517748977797),(1556,855784545857036423),(1557,53198824209243672341971077),(1560,1035925232349929606),(1561,69520245214845237038596230),(1562,9445818463007429894320),(1563,100617462063261),(1564,54709649410832983379918876),(1565,1008926177124515936),(1566,1540278906014588953),(1568,137454457340082),(1569,887312492832915590),(1571,10330613566177009647636),(1572,1000352269719158940293994381341),(1573,38387195238940657437827097),(1574,100617462005910),(1575,9445881516150320775343),(1576,12987016787982039638033),(1577,11806208975237504303121),(1578,100617462030484),(1579,9408978994412616089624),(1580,495453140528062505),(1581,68009715161149554038136982),(1582,972891882009985157),(1586,3375208),(1588,119860996194508),(1589,972890232743035016),(1590,7969862721992052097172),(1592,14093884491596093202487),(1594,9445881514501254660255),(1597,7969952822025636069509),(1599,999917878962176135),(1601,11806353092075787255839),(1602,1139543212446990500),(1603,933476915841682148304714448951),(1608,57178295943190),(1610,981897982155882520),(1612,138553566380241),(1613,1396163717401862169),(1614,1860034479021023257),(1617,720660063086346385),(1618,77380587593311189430771871),(1619,1540300898059345942),(1620,711654505246302225),(1621,8302007698110253531272),(1622,968389931113570457),(1625,7822243731756700311687),(1626,119687567288493311217205314),(1629,8781690634857772146857),(1631,1860034478551121945),(1632,72846082459332233862955144),(1635,188029843726358),(1636,972865490711109768),(1637,1148557006153687193),(1638,500914421684396838920432223179100360376361),(1639,1085475274483900564),(1640,1720444884026400827),(1641,7121294493398921978023),(1643,132504305901737),(1645,981897982156013608),(1648,8597223167181031047312),(1650,9335065917328211648672),(1651,594283460661206683532781674650),(1653,4685896368825487982624),(1655,140200551743647),(1658,11806353092076257017881),(1659,7969754636150751002769),(1660,4685941425712683999273),(1663,1085498367919128721),(1664,131404123218092),(1668,57181114859552),(1669,103366375415977),(1670,57181114974240),(1672,127006747828393),(1673,77076068480927015890034836),(1674,132503634845865),(1675,8892168405978568753288),(1676,105015642783903),(1679,981897982155915292),(1681,129757942800548),(1682,1860034479222349855),(1683,9445818464106471358633),(1684,106115691372716),(1686,106115020169352),(1687,8264965591174996852832),(1691,16980385972),(1696,16174915748),(1697,1135000025098764425),(1698,1153061709319610556),(1701,3579091736495462227990),(1705,1148555357825917087),(1706,1148557008704381135),(1709,1008928926306238620),(1712,1035927981732978822),(1713,1135007722082852996),(1714,13577744987886713684072),(1715,1585329197751148561),(1717,1044949475913162761),(1721,9445881522749269852353),(1722,1153061709319626942),(1723,5192928283521582371491472712761500),(1725,29319661219429147404869652),(1727,4685864824934183936020),(1728,633894820470041541673359917224),(1733,127558516908165),(1735,8560329705973257265287),(1737,9445872508949119860913),(1739,1144046258022760553),(1741,131953476305001),(1743,1139537712271237289),(1744,1080990365681262694),(1745,1153060609002578108),(1751,77380144848956864553672879),(1752,8264843959344669401113),(1754,77077249176143169047486504),(1756,8560226112736332939399),(1757,1130507972356915350),(1760,111225344864159680141066285),(1761,4685981958108659130390),(1762,9408879922918536241297),(1763,10330469431197724491796),(1764,9445881507353825239200),(1765,702645111263600673),(1767,1035951070872674400),(1768,131952670482535),(1774,124809201172684),(1775,131956831846505),(1777,1080956828496298008),(1780,1139527817538895912),(1781,9445881522746383933623),(1785,14905446628856040898589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612643 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c3158581137d 0x12dc38044638e2e 0x14cc239c32508cf 0x10fe21f83670fae) (w 0x12ac28284630a81 0x10fc3a1813908ce 0xf241e383c50796 0x107c00d8c3b0856)) (q (w 0x1fd42f884250832 0x194c5168c3a8037 0x1f5c25985050a42 0xe9c18580f101ee) (w 0x1bc434b88fd0e36 0x115c3a787450e9a 0x107c1e3842506d2 0x1c4c21583c90832))) (q (q (w 0x170465d41398036 0xf2c60286530ea2 0x160c499443f878e 0x10fc3ac87470c56) (w 0xf1c67582bb0dfa 0x30ec25a8700887f 0xc9409287d70a2a 0xf1c21285050966)) (q (w 0x1c4c1e48419083e 0xc9609c87430036 0x1f5c09284410e01 0x10ac192843f06de) (w 0x4e43a1801b0e26 0x107c20c84390273 0x107429d4325884a 0xf241e384af0226)))) (q (q (q (w 0x106409c8c950036 0x6e1928425083e 0x12aa09cc8711809 0x6c1e483c7064a) (w 0x26741ba87428037 0x12ba192c49f0232 0x108c19283c9078e 0x107625a849c864b)) (q (w 0x15ec2bb829f0bd9 0xf2c2f8858d0847 0x10ae324841f078e 0x12ec3a287550955) (w 0x5944fb44398c56 0x5961738b150626 0xf241e385830871 0x10e621587510b86))) (q (q (w 0x18ac3a6871b1acd 0x293c3b8843f8b06 0x5943a183750fae 0x1d4c1af801b166a) (w 0x30ec2158751064a 0x109420c841f0872 0x1d1402884b282cb 0xf1c1a6862b01e2)) (q (w 0x59437e85850792 0x18e2028c42b0ea2 0x360431482590692 0x1443a182e715c6) (w 0x2cd41e483cb02ca 0x1064212841f0036 0x146215835f0c92 0x2cd458d853b08e5))))) (q (q (q (q (w 0x107c21c86490036 0x2ea20b2c4250832 0x19dc3b883490c62 0x6c59a85f1087e) (w 0xc943a9835f0c92 0x10e461d842b0ea2 0x1442128419083e 0x5943a183750fae)) (q (w 0xd361e483cb0c52 0x10fc1a48ba90ee1 0x1f5c1a682e90cee 0x1440b2874306ea) (w 0x192400d8b350be2 0x1d44192875306be 0x107c21c8c3b0856 0x6e3fa84250832))) (q (q (w 0x15dc187858113b9 0x17042e187d70ea2 0x194432785050a2a 0x30ec00d83c70796) (w 0x109420f84190872 0x160c21187508037 0xf1c1e585f10b02 0x6a028c649083e)) (q (w 0x144315874511fa 0x1dc425f833e8037 0xf1c1e2845d08ca 0x1d3438d853e80a3) (w 0x30ec0288505047e 0x107c00d87130a3e 0x14638084250832 0x1c6c09d804f0879)))) (q (q (q (w 0x1d3c3a680f10d62 0xf1411f8441096e 0x1f5c0d283c9078e 0x30ec02887530a66) (w 0x109400d87130a3e 0x6e3808419083e 0xf1c00d84b70955 0x5f200dc7010792)) (q (w 0xb9c31440518102 0x2e4c113871082cb 0x106420f84250036 0x89e1af8c108037) (w 0x31fa11fc51d18fd 0xe1c1ad430f8a36 0x26fa192c32104a6 0x11c54c433f9356))) (q (q (w 0x25621a6c2e715b6 0x45439a435b822a 0x18454943c98216 0x10e60df8a3c8857) (w 0xc320adc3f302b5 0xaec198430d8d82 0x10f629587b48663 0x7e071801f15ad)) (q (w 0x13ac26f81d9166d 0x1c3c6cb443f890a 0x139427b81f5166e 0x227431588d11076) (w 0x33c5bb81368883 0x28c4e240cf8362 0xfbc06740a3913a 0x3a406c87c90e26)))))) (q (q (q (q (q (w 0x28c21f88b71076 0x1d3c3a686b10e36 0x31c1e884b70882 0x28e44e89c5004e) (w 0x10fe22984550961 0x297a220cd8f178d 0x18dc0b0445787e6 0x2dc05e817c88c7)) (q (w 0x5ae26b816a817b 0x102a233c4891799 0x11ce23f83f100c2 0x28c455800311a1) (w 0x146c3da40a3913a 0x12861f685a88927 0x1402251c1a718a5 0x120a254c4170842))) (q (q (w 0xf9c0054483889a 0x281c4fc44cb9716 0xfe40f8807d0fea 0x366c6ef854d041e) (w 0x10c44ed407d8b02 0x27120f8c4d1089a 0x1084202420f816e 0x327438a876487f3)) (q (w 0x1136151825e880b 0x1f3a0c2c1850a95 0x9fc22644cf8226 0x1136190861b0c32) (w 0x1a02269c1251535 0x7443b487cf00ae 0x208c403819703c2 0x1366147878d026a)))) (q (q (q (w 0xeda289c9190a95 0x2964327437786ee 0xb2c3a48d928a2f 0x14ae2d98af08a37) (w 0x2d2c1f681f1080d 0x1c3c21388388a73 0x16041e885391bbe 0xaa430a4539896e)) (q (w 0x14fe09284b28a77 0xeba2a7cbc91045 0x6a43c687cf097e 0x1f43b48d090376) (w 0x11a4235846d105e 0x112c0f481f108ba 0x7c6213882a80fb 0x12fc5fa407d80fa))) (q (q (w 0x15966738660875f 0x20e22bac8f511c9 0x112c2ba407d80fa 0x16d4578444b889e) (w 0x145426784b08aeb 0xcc10644cf8a0a 0x7a429c882a8067 0x146e338851a841b)) (q (w 0x20ac0f4870f084d 0x170433c888c8a73 0x16563338d728aff 0x101a2d3c4e51055) (w 0x12dc27b83d10996 0x1f40f485a71056 0x2e2426c883a8b4f 0x13844ed820704ce))))) (q (q (q (q (w 0x4d433984f11046 0x1634418882503d2 0x13662d3859b100e 0x145425881250f9d) (w 0xfdc25845b98a0a 0x3b21fbc505099e 0x81c1a7882314ca 0x1c8c38d856b0db6)) (q (w 0xfdc32687590eb6 0x13ec20487af003a 0x15fc41589c507a2 0x20c42cd8807041a) (w 0x136441785a70b1a 0x7a41f38539106e 0x199c5c4407d80fa 0x209403e883b01db))) (q (q (w 0x12dc415407d83e2 0x1f60f4807d069f 0x109a1a7c34f03d1 0xd3c0f484851662) (w 0x15fc41d83f79056 0x15ea213c53903d2 0xfb42a6858d053e 0x7c2267c5e70bda)) (q (w 0x153a0f8c1e907ce 0x23f432681e90b72 0x20bc0f8862b0e8a 0x109c1a7807d041a) (w 0x1f669b83f71076 0x2ffa0c7c51f031d 0x105c5ac41e980de 0x17642978b4e83e3)))) (q (q (q (w 0x56e2c5815a841b 0x2baa03ec07d1071 0x14544bc434f81c6 0x109e1b48a1287ef) (w 0x136631587190e9d 0xad229ccab90c55 0xda41d342b586d2 0x45408587008a9f)) (q (w 0xc8413886e48aff 0x2adc24681288b4f 0x2332094c51f0956 0xd9c576417382e6) (w 0x16e6072813106de 0x23f442b8a4b15d9 0xe9a2e2c6eb0e16 0x39409885c50b72))) (q (q (w 0xc466881f0576 0x17261f8886c8b73 0x7ec2ac827f13ed 0x26ca2e6c58d0a9a) (w 0x1ad412f848f891e 0x16fe2df87f31722 0x2fc4b883210851 0x10a617386290176)) (q (w 0xc9c1958a2112e1 0xc6a214c25f0852 0x18e41518629017e 0x96411085e114de) (w 0xb9c2df841b0852 0x15342e48d8b0e22 0xc6a214c5cd0b1a 0x16fe1108a6f0546))))))) (q (q (q (q (q (q (w 0x2362190c32112e1 0x2ee05d8321017e 0xcac4b880b711b1 0x153405d8629064e) (w 0x173412f40bb85ce 0xc5a05fc0bb0442 0x2de05f82e7016e 0x7ec2ac827f05fd)) (q (w 0x884563825e8443 0x2ec05f8579016e 0x172205bc2e70a9a 0x362c05b87010a9a) (w 0x28bc1e240bb8a9a 0xf1c0fe80bf8ab6 0x15342bc8577044a 0x1c72190c0bb016e))) (q (q (w 0x2fc0fe83278036 0x88424a855a817f 0x195c463862903f6 0x1242df831b14da) (w 0x153405f82250af6 0xc8405d80b705ce 0x155c2d88428816f 0x153405d80b707a2)) (q (w 0x7f41ec855c816f 0x2de2c680b68177 0x27f2110c6351345 0x1ea2112cd2914d6) (w 0x45455e431b8346 0x236456582248643 0x2824440839c8657 0x39c19343d985ce)))) (q (q (q (w 0xf5c2ab442981aa 0x34c071841e87af 0x38e1e8857481a7 0xf1419385910819) (w 0xaa43744495878e 0x7b421a81af0a9e 0x18bc33789ae83db 0x35544e3455d8262)) (q (w 0x21640f68575913a 0x1f0a0f6c0030aba 0x15760e883490ce6 0x14de20b841b0a6d) (w 0x15ee0a68a950d09 0x37aa2dfcdd11b41 0x4641e445c98cce 0x134e29084d28793))) (q (q (w 0xd8a2e6c4c717dd 0x122c18740eb81d6 0xd8e2c88472861f 0x1072239c4bb0941) (w 0x14bc225441d890a 0x8961bf82248897 0xdb2250c6711b45 0x169c226436d8b42)) (q (w 0x7e261801e889b 0x1be2110c61d0441 0xae450a45a18b2e 0x17460d28d7a8b9f) (w 0x992143c373050d 0x16244664265836e 0x1e46964373903e 0x23342c188bc8bab))))) (q (q (q (q (w 0x19d40ef899e8bbb 0x14ae1e7852a8bc3 0x18542bc82950301 0x15e600583268303) (w 0x56c21d83cf04d1 0x9a62f8856108e6 0xf3e44985871021 0x156a21dc2531589)) (q (w 0xc2a239c58d07aa 0x163449a45e3863a 0x147c63f45e78a9a 0xda45cd8bc88bd3) (w 0xff40c045ed835e 0x305c2a6857703ea 0x314a0c0c58b15e2 0xc44943fd8366))) (q (q (w 0x207c00188108beb 0x18cc29586b48bf3 0x186e261889a8c27 0x226a314c1dd19ed) (w 0x16145684635934a 0x226c1ed841c8c73 0x242c0fe8554883b 0xf44233871115ea)) (q (w 0x166c349881e8c77 0x158440784110bba 0x137c64c83d10982 0x18ec41c463d9136) (w 0x226c260863d007e 0x324231dc3dd1152 0x16042cd881f040e 0xf4426f8c99080e)))) (q (q (q (w 0x3fc44d84c10c76 0x2524121463b9152 0x181433e863d865a 0x143c468865d0cc2) (w 0xc2c252835f0a0a 0x1d3c3a2869711ce 0xb94137861d0c56 0x81c40f81f50b36)) (q (w 0x22d441c8c910402 0x7d431e42e59136 0x18fe0dd87808c7b 0x2332325c1f51071) (w 0x207c2ff81f51a2e 0x1d2c39f82070ace 0x3fc3a288e7094e 0x1d3c34b8af90402))) (q (q (w 0x8845b4464d8c56 0x14141ee864d117a 0x40412c84a70402 0x1f1c002896315f2) (w 0x98419b826b1072 0x1a5c43380ff110e 0x18ac3a288e70e9e 0x1b3c5028b288203)) (q (w 0x221c46283a10202 0x1f9c1b0836506be 0x842080c86706ce 0x1aec57c822f05ca) (w 0xd9436786cb0d16 0xc408083a906c2 0x5c09d804f0d2e 0x1aac26c88d10d62)))))) (q (q (q (q (q (w 0x231444380ff0a72 0x18ac3a786f10a7a 0x1fda110c867037a 0x1f1c41c89630386) (w 0x1e04466869b0192 0xac459982b7103e 0x4041d4822104c2 0x4ec00b804f0062)) (q (w 0x1bc434b86b10fce 0x1aac468874f06ce 0x6f426c862b0a72 0x3fc29e888710ce) (w 0x350c52a889a8063 0x88625f8bc08203 0x20e2117c61b1955 0x131444d425983fa))) (q (q (w 0x10e43c081c902aa 0x207c12c83010666 0xac6070874f0de2 0x2a743c083330871) (w 0x1bc440f82b100d2 0x3fc16742b18e9e 0x5742b242b781e2 0x1bc2d5415d8c66)) (q (w 0x18cc296865c859f 0x129e0858acc8743 0x242a29cc85113ea 0x234a2b2c8fb0c4e) (w 0x1f9c09885c5040a 0x219c29c85650c06 0x226c15384c501be 0x23a438840df8f8e)))) (q (q (q (w 0x54444d8c1d00ca 0xbac1a785aa840b 0x8160a882050c4e 0xa9e44d84c51136) (w 0x14440a183a30c69 0xa9c0a281cb0fce 0x5160ef88b51136 0xa9e1a7862714e9)) (q (w 0x129c428434f8c06 0x5ec60487108747 0x514253c4c505ee 0x9dc35a41459136) (w 0x1f1c34a84e70402 0x294354813b0362 0x22e407f88d10a1e 0x100c42888a9116a))) (q (q (w 0x1a4405b89c50982 0x1ac38881ff01b2 0x14ac0718a19009e 0x22f41b983d106c6) (w 0x3102035c81f0b0e 0x362c38884d505d6 0x20e429cc4870a9a 0x102c1f485658d6a)) (q (w 0xf44295836300d6 0x11fc2c388bd0b02 0x1e9444d881f06e6 0x1ac04b889a80d7) (w 0x1ae1b9858108fe 0x1c4424380271349 0x103423583f10d6a 0x131447482cf0822))))) (q (q (q (q (w 0x25e29583d11432 0x96644d82591431 0x29446886130cb5 0x27b450886a906be) (w 0x9640ff80b710a2 0x181c30588b50376 0x38c50c847b08d6 0x1e0402b83d115e2)) (q (w 0x226c04b87a500d6 0xdcc40f8587117a 0x28cc17942598b02 0x1f9c004852d120e) (w 0x121c47081ff1882 0x184c35a83dd0a72 0x21ec1ac88b90ba6 0x14ac0718a190a9a))) (q (q (w 0x1e94035878100ae 0x161c45e889b012e 0x7fe2c08373103e 0x288a167c2d313d9) (w 0x97c35a82ed0c6e 0x38c2a68b910fe6 0xb3c46840e38a56 0x1e94035878103fe)) (q (w 0x226c0718851012e 0xdcc40f8587117a 0x261435a406b8b02 0x1ac45a84df0982) (w 0x226c1e8852b04b2 0x161c45e83730b02 0x38c220406b903e 0x226c1f6854d16da)))) (q (q (q (w 0x1ac454858103ff 0xdcc40f8587117a 0x2dc071882a80d7 0x102c027830c81c7) (w 0x96613b846b0402 0x137c45a80a518c9 0x1e9407f82590d6a 0xf4404b852b03d6)) (q (w 0x7fc454889b1432 0x22e446880e310a2 0x159204bc06b103e 0xfa41f8889b0a56) (w 0x10dc4df4097812e 0x153444d83d10aae 0x6943554097812e 0x7fe65a854081c7))) (q (q (w 0x43438842598d0a 0x264315410d822e 0x260c1fe409980d6 0xb4e14b82e0859f) (w 0xb4c30b85530c31 0x197c47a8399093a 0x19a429185d91006 0x432169c46f0986)) (q (w 0x1c9c1ee84b1083a 0x3c45dd42e1917a 0xaec45483a707c2 0xd9c16988cd0b72) (w 0x13ac35a80e50606 0x5fc433881f09be 0x16e400f8ac085a7 0xe8c08a8a43165a)))))))) (q (q (q (q (q (q (q (w 0x28ac1ec82e71152 0x1f1c0ce82d310a2 0x137c27586b50a46 0x13bc072887910ce) (w 0xd3c0a7401f916a 0x130c07281cd045e 0x299c289422f916a 0x148c00f81df0cda)) (q (w 0x13ac35a84c301ca 0x8bc3f388b509be 0xb4e07284a6803f 0x121422b82e110a1) (w 0x128c2e288a91456 0x151c433878106de 0x234416981df03ba 0x4c440f806b003e))) (q (q (w 0x13ac35a84c301ca 0x8bc3f388b509be 0x31c443a88cc803f 0x22f43fc86eb11fa) (w 0x263c47241dd90ce 0x10ec4a281dd11a2 0x66c22b81df0a92 0x21443e386290f02)) (q (w 0x37c454851d17ea 0x4040aa41dd8666 0x147426e8c4303ba 0x37c4548ab3090a) (w 0x13bc11787e7003e 0x130c26f84eb0d6a 0x81200fc0e5116a 0x2b541d1410181ca)))) (q (q (q (w 0x310a0eec10110a2 0xe9455981170666 0x39404c8bbb1152 0x266433836701e2) (w 0x43655983d30219 0x4043f381970131 0x22a204cc1dd05a6 0x39404c8145021a)) (q (w 0x2c2c45440998202 0x9044338101021a 0x1f9c00f853d0132 0xac4315409983ba) (w 0x44c45480df00d6 0x70400f80e50c06 0xb4c04c81cb10ce 0x266262801f8202))) (q (q (w 0xb9c07080d10695 0x26604c889a81bf 0x40608b84bf1251 0x1a2c50280f30d55) (w 0x1ac40a686f11892 0x4360d7862b0e9e 0x14c16082e304c9 0x1a2c50286d5019a)) (q (w 0x2c0c1438df30d12 0x1a5c47e871b0a9e 0xcdc07d80f30de2 0x1d3c3a2874d066a) (w 0x6f4315842709b2 0x26c444d414586d2 0x4340a241dd8c96 0xc0c05c84d901f6))))) (q (q (q (q (w 0xa2c5828d08821b 0x2de410886bf0e72 0x2c0c5948a7719a2 0x3ec131874511fa) (w 0xa1c18180b909b2 0xda434b86f10a9e 0x6f4213862b0e9e 0xfac20740fb821a)) (q (w 0x4dc06389c4828b 0x8460ed89a8840b 0x15aa117c3f11785 0x145a101c5c70406) (w 0x2b1c6104241840e 0xa1e16c82cc84cb 0x36a145c5150e59 0x36e25883ef00ea))) (q (q (w 0x36a158cdbb0cc1 0x80415840db897e 0xac62b4856d0b82 0xeba056c47f0159) (w 0x1c43d542c1995a 0xb4e26089a4859b 0x118a16cccbf0e89 0xbea170cba905d2)) (q (w 0x17ca171c2eb01a2 0x146c37442f38356 0x13846e48c68861b 0x2d1c59d433589e2) (w 0xd3e304807c8697 0x1f21acca6b00f9 0xd2403e432d865a 0x9061b4824086c7)))) (q (q (q (w 0x2dba1b3cd65081d 0xdce535839b12ba 0xf2a1ccc59b0c79 0x774166818301b2) (w 0xc16182150b36 0xf469641838732 0xe64001818306e6 0x137c64c84088307)) (q (w 0x6c468641dd8982 0x77445a850f06e7 0x1ac5d087c707a2 0xd3446880990f4a) (w 0x2bf4388803d0096 0x776535895d05ce 0x21443f38d630b49 0x23440ee8d7f0733))) (q (q (w 0x2bf40638711069a 0xb9c535895d12e2 0x1e944288ba10f8e 0x146413641dd8132) (w 0x23440788c1d0732 0x21441738a990632 0x13c2e1817284db 0x1c8411b8ca70ad6)) (q (w 0x1d3c3a286c711ce 0x2dc411b41738c56 0x7ac0b981330733 0x144416988b48267) (w 0x18ac3a288e7094a 0xadc4268d630fce 0x307438884890266 0x2643d2826d0402)))))) (q (q (q (q (q (w 0x214417380c705fa 0x5ce0e78c2a8267 0x87c09942b79ac6 0xb9c54588bd04da) (w 0x207c035885106fe 0x13040c5413383ba 0x15c3c082f7039e 0x62e04c87a5103e)) (q (w 0x62a169c2010731 0x13c1bf87111ac6 0x62c0b987808317 0x7ac169804f00ae) (w 0x1ac04c87a5103e 0x5ce14a829d043e 0x2b6a0c5c0d916dd 0xa5414e8173056e))) (q (q (w 0xb4c02b8781009e 0x87c0c582fd03d6 0x2643d2806b05ce 0x38c45a4173903e) (w 0x1ac38882f70982 0x296c3f380990f4a 0x1f9c07c8d7f109a 0x9b410f813302e6)) (q (w 0x1e9403581dd06fe 0x21445d087c70132 0x30745aa4133893e 0x4cc19588a905ce) (w 0x3043f3413390a2 0x4dc0d88199116a 0x165c5a440c191d6 0x3ac02f8301086e)))) (q (q (q (w 0x1894175871103fa 0x25a02fcc1d0316 0xb9445e40978b1a 0x22a4075c0ff012e) (w 0x1e9417b84c1138a 0x17c388806b0132 0x3a02fc18b0266 0x3020b9c30f047e)) (q (w 0x1f9c06380f706ea 0x31fc0b985210ae2 0x13bc2f487c711a2 0x4cc04c87a5096a) (w 0x33a060c48500be 0x12dc1e886b10e36 0x18ac3a7874d07de 0x22d406380e90f8e))) (q (q (w 0x3044e280990f4a 0x22f202fc05f00d6 0x1ac0754097812e 0x25a060c0990f4a) (w 0x30404c87a50c76 0x17e099805f1152 0x25e2a6858b1825 0xc02060c6330cb9)) (q (w 0x1f2067caad0932 0x50c15340b7816e 0x19460040eb828e 0x4cc08483268267) (w 0x50e37a83e28213 0x51e1a4851b077d 0x2eb20b9c52907f1 0xa6c11541998002))))) (q (q (q (q (w 0x87e46e8b3e83bb 0x33211fc6d70fb1 0xc44c405780ae 0x2cc42948bb884db) (w 0xa6e27b8485169a 0x5ec58e8101064d 0xa9e13688cc8203 0x229a0e9c1d31a59)) (q (w 0xfac20342a7854e 0x226427688cc856f 0xb966f18d2c85a7 0xc3e25f81cb0201) (w 0x14c45dc84f71199 0xbdc193893d09a2 0xa9c44c807d177e 0xbdc25b889885ef))) (q (q (w 0x12fc08042f7854e 0xcae6218a488203 0x233a1ccc9c51131 0x23ac1ba88cd0f6e) (w 0x81610288988737 0x4043d180f70736 0x11020d4c8b30352 0x233c14d83ed0a9a)) (q (w 0x23342c085bf096e 0x23ac315889906ea 0x1abc3a680f70606 0x69407b82048537) (w 0x1f9415381010f46 0x1f416988b305ee 0xa9c08087a30536 0x67c03e82f70fca)))) (q (q (q (w 0xbdc3f281a90efe 0x6a603e82d3054e 0x74a0cfc19f00f9 0x4c40f1834712b6) (w 0x6a417b82d305ca 0x8120cfc19f00fa 0x74e0cb80f70536 0x74c3d189530731)) (q (w 0xbdc3f281a9033e 0x2efc44c419f854e 0x2364093811f064e 0x18f20d4c2a7044a) (w 0x6a403e41d399a6 0x14fa0cfc19f109e 0xf420441a98a62 0x47c19342058096))) (q (q (w 0x1674166429b824e 0xc8c61042a785ba 0x3602166cae506ba 0xb9c16642d386ee) (w 0x30d430b859104ca 0x11ec33a81350762 0x16441f6802085cb 0x9342f7861885ef)) (q (w 0x3f4281432388f6 0x264420b84210a3a 0x9fc30b80fd8bde 0x4d4694837f0756) (w 0xe021aec47b0cea 0x3f21bbc2cb0762 0x4d430b82e504a6 0xddc33a83bd08f6))))))) (q (q (q (q (q (q (w 0x3f64ef867506ba 0x29a432f862104c9 0x2722172c3830a3e 0xb340fe8829003a) (w 0x4d416980fd04fe 0x11ec17b82e513be 0x3f633a84bb054e 0xdfc16b85970645)) (q (w 0x19d417280fd06f2 0x11ec25d82f7054e 0x9fe09a889a81fb 0x137c00542cd89d6) (w 0xb961f485a885a7 0x296c54883ad1865 0x114c2f0854b03a2 0x1c23d86750142))) (q (q (w 0xf4c16982e5054e 0x11ec260810f0982 0x67c07e82cd04fe 0x43e09a86b481fb) (w 0x11441e884c11149 0x130423d86750a96 0x101c1f5807a854f 0x130423d83d1101e)) (q (w 0x1ee0f085970262 0xb7469384470fd5 0x11ec33a859700f6 0x43c153810f0982) (w 0x77c3d2407b84fe 0x34c0a741e1826a 0x7843d283a3126e 0x1ec26081350606)))) (q (q (q (w 0x9fc26f827f021e 0x101a03dc0fd033e 0x49c08f831f078e 0x441e2840681a7) (w 0x34c24984cb001e 0x11ec2cb84bb049a 0xb3407e819f00f6 0x34e5d0807c80f7)) (q (w 0x342a07ecb8d00f9 0x60c02f410f83a6 0x1aa0c1c8a91136 0x43e1b98581021e) (w 0x8946138b5511b1 0x2e9c08787c705ce 0x192403e81831636 0x74e04c87a4821f))) (q (q (w 0x1ec45a807d021e 0x257c5708c30821f 0x11fc54741e1876e 0x2b6c0c3809903c6) (w 0xd1c335860916a6 0x29ac14f833b05ae 0x2a64468418791a2 0x27da0c3c2e7030e)) (q (w 0x67c03d81870146 0xd340f08a98849b 0x61c12683830cd6 0xb9c03d819f021e) (w 0xd24250407b80fa 0x67c03e807b021f 0x61e00e841e80f7 0x227a0f0c5f51141))))) (q (q (q (q (w 0x123c008424d871e 0x5ae0b5817c84ff 0xa9e27484fd18d1 0x39e3dc80e7160d) (w 0xb3617580d905fd 0x2eda169c5070949 0x33a16bc07d01d2 0x64a067c07d03ea)) (q (w 0xcac03e42e5839e 0xc7e0898b4285ef 0x2b3a191c3e91b89 0xbec03e432b954e) (w 0xad615a877285f7 0x24e04983970321 0x24c4b18a0300a1 0x258a028c0d502b2))) (q (q (w 0x566049817d0102 0x5f61f88aa70819 0x2c405582730115 0x4400785788157) (w 0xfcc220843e8323 0x177c29789ba84e7 0x4160078104869b 0x6421aec4d10321)) (q (w 0xdc21b9c4e909fa 0xbc413f4371975a 0xbc623a819084ff 0xdde13d88d71acd) (w 0xf042258185087d 0x302a0c2c51f031e 0x2f640a24379835e 0x81c19841458322)))) (q (q (q (w 0xdfe1a3807c8663 0x2a5a022c04507f5 0xd1e1a382e906f6 0x14bc47284531375) (w 0x204c2428de906f7 0x27121c0c6670006 0xe0440f438f9112 0x44c63643819042)) (q (w 0xe061c08810872f 0x12dc1ccc5f91025 0x36d21c0c3811022 0x2bf403e439b8a6a) (w 0xc7e1f3831e8747 0x476258811d0df9 0x43e03e810f103d 0x1e2a1d5cde9103d))) (q (q (w 0x13b440f438f871e 0x87c46f87cc875b 0x141408e43af8f16 0xfdc2a08bab0f9a) (w 0x1174232871b0ece 0x6c43158d090e9a 0x12dc1c0810f103a 0x37a41f383ad102a)) (q (w 0x13ec3d685f91026 0x17e4409838f103e 0xebc1f386a4823b 0x4745cc880907a2) (w 0x121440f83811bd2 0x20542fc8813096e 0xa6c220411d875a 0xfb450c854d004e)))))) (q (q (q (q (q (w 0x16042df89c516da 0x43c2fc8813023a 0x43e28a82f2804f 0x15c463d89c10df9) (w 0xec635411d890a 0x336c60f83cd023a 0xe0624284b71662 0x102410f8bd91029)) (q (w 0xec3e688090f16 0xe3e4ba8b99022e 0x47400e832f19b5 0x29244e0838f0dfa) (w 0x12dc60f84850956 0x7424d89c4803b 0x12dc24284ab09a2 0x2f941c0401d9042))) (q (q (w 0xeac1f384b7003a 0x3a403e401d8732 0x176c26d865a81d3 0xcbe46c807c823b) (w 0x2252175c2eb00f9 0x20aa1c0c8c50006 0xe3e25080030692 0xe6610382d90c55)) (q (w 0x51e338814700f9 0x25ac652823f1139 0x93211fc67100fa 0x18ac3a280a5061a) (w 0x339441543ab893e 0xeac44c8dc30bf2 0x1b5c3ec80ff03a2 0x18ac3a280a5049a)))) (q (q (q (w 0xb621d5c49f1126 0xeac42c8bc90ace 0x18ac546874511fa 0xd0c03e42d99126) (w 0x34541d5c3f50687 0x312c126866f0dd2 0x8fc42c43ad893e 0x160c1e78899075a)) (q (w 0x204211fc89305b2 0xd246cf84a1047a 0x8f6098823f0c5e 0x17dc18381af0869) (w 0x7b42be88990402 0x2f2412683dd0b82 0x275c3ae8401187a 0xda418586dd0d2e))) (q (q (w 0x127c2c0823d10b2 0x1d1211ec23f01fe 0x29ea01bc62b006e 0x170412f85ff0c62) (w 0xaa41f4857713d6 0x74427083bb18d2 0x2d9c1af824d0ce6 0x153464e80a5139a)) (q (w 0x1d1436b87d90b1a 0xd24315874b0e7e 0x127c11e8037035a 0x296098823f0c5e) (w 0x6b4052838f1131 0xde24f823d006e 0x2961cf8981028d 0x1aaa0e8c16d0869))))) (q (q (q (q (w 0x54345423d941e 0x8fe1a8807c802b 0x1f20f7c1ef00f9 0xbf403e42d985f2) (w 0x7e60fc807c85f3 0x1f217ec33b00f9 0x39403e433b868a 0xbfe17f807c81cb)) (q (w 0x1f2180c30100f9 0x35403e434591fe 0x346068807c81ab 0x1f206cc0d900f9) (w 0x7cc03e40e181c2 0xb9e173807c83e7 0x1f217ac2f500f9 0xd0403e42e985d2))) (q (q (w 0x7d60fa807c8683 0x1f20fdc1fb00f9 0xd5403e41fd83fa 0xd461a9807c8693) (w 0x1f21a9c9f700f9 0x272403e43559406 0xeb63db807c871f 0x1f21d7cadb00f9)) (q (w 0x2aac03e43b195e6 0xef6559807c8777 0x1f213ac27500f9 0x290c03e43bf9412) (w 0xf4e4e1807c879f 0x1f21cec39d00f9 0x2b6403e43e195be 0xfa6565807c87c7)))) (q (q (q (w 0x1f21f5ca7500f9 0x2ab403e43f3948a 0xfde558807c87eb 0x1f21fccb1700f9) (w 0x262403e43fb93ea 0x1076224807c8803 0x1f221acb5700f9 0x2c6c03e443b92e2)) (q (w 0x1106485807c887f 0x1f2223cbb500f9 0x30dc03e417b82f6 0x1146621807c8893) (w 0x1f2062c0c500f9 0x201403e4457984e 0x11d6596807c88c7 0x1f2244c68f00f9))) (q (q (w 0x315403e448f977e 0x126657a807c8927 0x1f224dcc5700f9 0x218c03e449d95aa) (w 0x129644b807c8947 0x1f2253c77d00f9 0x313403e44b58b3e 0x136e53c807c89b3)) (q (w 0x1f226ecd1100f9 0x258c03e4503999e 0x144e685807c8a0f 0x1f228bcbf100f9) (w 0x30e403e45199a26 0x37606e807c8a37 0x1f2298cb6700f9 0x168403e45399b16))))))))) (q (q (q (q (q (q (q (q (w 0x5960b2807c8a7f 0x1f21adc35b00f9 0x89403e446788ce 0x15262ae807c844b) (w 0x1f21ecc3d900f9 0x2fc03e40bb8176 0x10a6214807c817f 0x1f22a7cc1d00f9)) (q (w 0x26403e41818302 0x7e00f807c8133 0x1f22aac55500f9 0x40403e40df81be) (w 0x74e0e9807c8203 0x1f2187c30f00f9 0xb8403e41838306 0xb36166807c85c3))) (q (q (w 0x1f2075c0eb00f9 0x39c03e418b8316 0xb8e171807c81cf 0x1f22abc5d500f9) (w 0x25c03e405f80be 0x146028807c812f 0x1f20acc15900f9 0xd1c03e455d93a2)) (q (w 0xd1e2a6847280fb 0x11ce090811b0e69 0x24ea2b2cc090e69 0x514204855307a6) (w 0x138428f81291706 0x114c2348417030a 0xa8c33284bb031e 0xbc2094c25b0782)))) (q (q (q (w 0xd0417f418588d2 0x135c0b3418f85d2 0x2fc31189a482cf 0x101c208803f0932) (w 0xba412f40bf88ce 0x564049835485e3 0x102401d8c1e8127 0x30a42d3824282b3)) (q (w 0x16640fa82190a26 0x4410789088683 0x61a107c4eb09be 0xf444d284091706) (w 0x67c4324187890a 0x132c28e81868823 0x137c25d8191030a 0x1ad4387820f09d6))) (q (q (w 0x61e27684df09d6 0x83e27084f10995 0x1e5a0b0c2e902c1 0x224c29e81ed014a) (w 0x1e5c01b857483db 0x10401144539126 0x54c0a28ce10a96 0x138414b8bd900ca)) (q (w 0x145c1dc827508c6 0x26042788363094a 0x2484339853d073e 0x14f444781ed08a6) (w 0x199c1db40419126 0x2274182889d1296 0x1e5c4478363006e 0xcb42ab88431292))))) (q (q (q (q (w 0x12820a2c3630a26 0x1fb465141ed86c6 0x223c0e58947052f 0xa5e14b888e860b) (w 0x14dc634846d0155 0x1b7c1af819305c2 0xfc4047804d0402 0xa5c07084631202)) (q (w 0x192403a830502da 0xd8c29e87d90396 0x18ac3a284811126 0x1360a288110b12) (w 0x1c6c02681570ee5 0x22642c4862b0e9a 0x1f6418781451022 0x1d142c4862a809b))) (q (q (w 0x514026881111ce 0x1f6418788991136 0x424231814e809b 0x248203ac17b0266) (w 0x1f640e58075009a 0x1f642a488910a1e 0x9cc211404d8dae 0x155c2c6854d0cf2)) (q (w 0x12fc324830307da 0x204203ac04d111e 0x224c4c682bd0aae 0x14543b9846500ea) (w 0x1f644c081db06ea 0x134447830f0202 0x222026c899073e 0x76c19d82810176)))) (q (q (q (w 0xc0401683f703aa 0x7f40bd806f07aa 0x18cc2948658805b 0x1d6267867880df) (w 0x1cba044c11907b1 0x7d42af40bb8dc6 0xb2c1db41338b36 0x189c37b41578cd6)) (q (w 0x9ce072819385f6 0x2c840248c6b0679 0x1bdc39a81e902a2 0xf4426288e9005a) (w 0x394139837f06c6 0x6dc3dd402d90b6 0xa5e2aa86f68503 0x23a42b242bd81ca))) (q (q (w 0xaf2165c0e5098a 0xcf2165c2cb03fa 0x22841e8883f0a56 0x8ec2c48587114e) (w 0x10e415c86ed0d86 0x724027889f0eea 0x53c0a881cd0382 0x9cc199802d01ca)) (q (w 0x7ac0fe899d098a 0x70607282970fb6 0x204c0fa83f704dd 0x21120e0c0e50382) (w 0x54407889951286 0x9bc0fe873484df 0x1bdc0bc81e90f76 0xaf417a84c511d2)))))) (q (q (q (q (q (w 0xb2c01680e50666 0xb607281930382 0x223a0c9c96f02a9 0x10c428041c1805a) (w 0xb4001801e84df 0x2cba00fc4c5090a 0x7c1dd402d88da 0xf5a00fc3d1098a)) (q (w 0x9ce2808ddd0b62 0x13b4126429789ca 0x3c23582b6857b 0xadc29c841e856f) (w 0x26942738623020a 0x119c2cb80e909f2 0x11ec139410587a2 0xf1c20c841f080e))) (q (q (w 0x4141e884670b2e 0xadc23b802a84e7 0x14e43118440856f 0xf4415b82728597) (w 0x3422139c5970596 0x68445a82b780d6 0x1e940c181e5008a 0x137c2108105003e)) (q (w 0x11fc22e84d709ca 0x109463f854d0056 0x134423385970596 0x116139848707a2) (w 0x114099860f0491 0x1094015803f0096 0x165c13984670596 0x1c943bb404587a2)))) (q (q (q (w 0x6860cb818d1952 0x3343588bc51b9d 0x11743d281a1027a 0x13c033803b0072) (w 0x7c2a68045081a 0x31c27284df020a 0x121c26b84d1134a 0x9cc212802b08fe)) (q (w 0xf442cb84670596 0x1ac2e7881e8077 0x17c0e988670f02 0xec4d881f503d6) (w 0x2694063802b08fe 0x9cc24384e5084a 0x165c1e884670596 0x325427386ee8057))) (q (q (w 0x117415b863f003e 0xee235847708fe 0xec00184e51725 0x11ac23b802b096e) (w 0x11631f87a48077 0x1dd2082c4fb052d 0x11400187990376 0xf442d88132808b)) (q (w 0x11fc02289e88343 0x6ee00f802b096e 0x23bc42883410315 0x140c06385d10fce) (w 0x1e940dd871f0d62 0xec22e83d11152 0xac25b847f008a 0xee01d81a1003e))))) (q (q (q (q (w 0x12dc022c24d1169 0xac260803b0343 0xac26081a08077 0x6ee0338db88343) (w 0x7961d086051435 0x116c483809b04bd 0x82a04dc5d90a6a 0x7ec2af40498092)) (q (w 0x1ac04f420b8b6a 0x6843d2850f0b62 0x22a204fc01f0b62 0x92601584b70b62) (w 0xac25b809f1151 0x60c433409f8b62 0x1e9426e88bd1896 0xf442d8809f0492))) (q (q (w 0x68401584b7003e 0x4ce1e88133013f 0x1c8411b8d6b0ad9 0x18ac3a787450d8e) (w 0x204c4508587040e 0x22f42c38398846f 0x205c625880a8493 0x1e940018249004e)) (q (w 0x7ac09982370006 0xf4404f8af10abe 0xac25b8597003e 0x1982013c1a10076) (w 0xe6c6778bd70c0a 0xc204fc8210f9a 0x7c3d2806b00be 0x412018c0030342)))) (q (q (q (w 0x255c331861108aa 0x165c1e885b109ee 0x22a402fc02b0982 0x12dc01388ab0076) (w 0xc601881058056 0x107c16681770911 0x19ac096840b00e2 0x2e5432d85350142)) (q (w 0xc0c01584b7003e 0x1874082800319ae 0xec01881bb0a9a 0x2862ec83d10b2e) (w 0xac32a844d019d 0x33e01885970076 0x2b422d82a10139 0x33c1e885970376))) (q (q (w 0x176401d802b0806 0xf440188cd719de 0x9143068992813b 0x2840ee809d0816) (w 0xec01584b70376 0x153430e80310606 0x2762cb83d10abe 0x33bc3f384050f49)) (q (w 0x219a050c00306be 0xc2688b0b173e 0x37741e8803119ae 0x6840828d41013a) (w 0x2746ee81e50fce 0xc2cb8d410abe 0x335c08280a10c3a 0xf4400f81a10062))))))) (q (q (q (q (q (q (w 0x9c468803103ea 0x26c2013c1050006 0x9c018859703ea 0x21140018850804f) (w 0xc60158027096e 0x219c04eca890c55 0x23443d288a900d6 0x8d42e0853a8143)) (q (w 0x346418c82010ad6 0x1b1c39087db08e6 0x18ac3a78745021e 0x7f405188130b0e) (w 0xc0d681e103d6 0x124c05085b11196 0x7c01880b700f6 0x68401d84b70be2))) (q (q (w 0x165c105802b092e 0x124388403187a2 0x1f9c35a80d70136 0x59429c84d50a02) (w 0xb9c01584910982 0xf442cb820b118e 0x16cc01d803100be 0x14140bc80928093)) (q (w 0x6f40f285410a02 0x10e43d287e70f02 0x27c180833302ee 0x23dc024861d0aa2) (w 0x1d3c37886490982 0x1ec454874d0e36 0x125c249820b118e 0x684018803b00be)))) (q (q (q (w 0x17c42cb802b096e 0x219c2d983d1003e 0xc401d805f00f6 0x23415840498be2) (w 0x1f9c2a08d630a0a 0x219c45e8765037a 0x157c0fe87a500d6 0x1c8438d88a90092)) (q (w 0x1d3c3a2874d0d62 0xf442cb820b118e 0x125c24984b7016e 0x6842f8807b003e) (w 0xac01d803100be 0x124035862a8093 0x17c01584970926 0x2142015c03b0062))) (q (q (w 0x9c015803b00be 0x36bc1e940278062 0x184016402b8c86 0xc61128318805b) (w 0x96201dc29b065d 0x36419340498192 0x17e01389c5091e 0x2cf407a857b03fd)) (q (w 0x1ac0248dc680d7 0x1260a68a95167a 0x1ae28683df0e0d 0xd4a00ec01d1021) (w 0x18c403e408d83f6 0x13c42ef819080fb 0x2272049c3c10252 0x13841868093030e))))) (q (q (q (q (w 0x2272049c1310606 0x26e04988ab0006 0x289204fc4ed111d 0x104c3a785c10d2e) (w 0x742df82070c56 0x9e429181ed028a 0x114c2b080ff0ce6 0x24c04d809f0006)) (q (w 0x77c19a40938262 0x13b43398797098e 0x1e9c00f889c8137 0x292049c0930136) (w 0x4e4208409b8a7a 0x14141ba81030136 0x11a42e6854b0fb2 0x7c447804104f2))) (q (q (w 0x131c0498673073e 0xc3cb404183be 0x10602087990137 0x10414781870f2d) (w 0x187c2a384aa8083 0x1384156409f8c8e 0x2600482ae8143 0xa4c052c48d03b1)) (q (w 0x11a448483e50012 0x19cc18185bb0142 0x2625d80410262 0xf9c1338363013d) (w 0x2600484bb0ce6 0x2600484f10141 0x1040498037111d 0x1e92004c4ed0012)))) (q (q (q (w 0x144c00e40418136 0x16546658d5a8127 0x27e0fa801c8137 0x28620b842109fd) (w 0x286c33085351725 0x14f40d0888e815b 0xbf40b380c4819f 0xef422883c506fe)) (q (w 0x31607284b9072e 0x45c0a8803f183d 0x31201fc4b901ca 0x7041de803f07b6) (w 0x35e125801c818b 0x262082c3630131 0x7040628891051e 0x12c40f88d5a818b))) (q (q (w 0xd8c21b8b44825b 0x34417582f88267 0x516112832e8273 0x37c08c81490259) (w 0xbda096c3630876 0xfe07284b9007e 0x4b442184a10099 0xfc44e853d0396)) (q (w 0x51c080412d86c6 0x51c0ea812d028f 0x4b604c80c50382 0x4b431681330135) (w 0x70404c8363007e 0xfa201fc0c50a7a 0x2584257409b8232 0x4b631082fa818b)))))) (q (q (q (q (q (w 0xdf412f8ab5076d 0x224428887d8828f 0x51c333809882a3 0x7ec17d82e9025a) (w 0x13442141478602 0x51c051803f0006 0x28e04c841d0602 0x4b404c86711541)) (q (w 0x1dda051c1050146 0x1c943ee87bd0336 0x4260bd8108820b 0x262096c1350131) (w 0x39409688430012 0x4cc6bb412d8146 0x25bc04c86670c5a 0x17c4096856101ca))) (q (q (w 0x13404c41478146 0x17c405180e51086 0x295c12e803082cb 0x22440b2850f1966) (w 0x16140a3889d0b86 0x3944b780e10036 0x4b401f80a301a2 0x7b404c401b803a)) (q (w 0xe7c00d8411007f 0x18c00e401b8aae 0x4b6173832080c7 0x26402683ad1139) (w 0x6c449812d1086 0x17c405180e508c6 0x227443d8bca828f 0x264026854d0b1a)))) (q (q (q (w 0x51c0ef81db0292 0x4b4421806507e2 0x394231801b1126 0x254a00dc5f10146) (w 0x6e051801b007e 0x125201fc2470039 0xdb2026c4bf1002 0x84c1aa4065885a)) (q (w 0x2a204cc2e70626 0xa743eb807f00d2 0x29f418981150216 0xf641aa88c70132) (w 0x1d8c4b782fb077e 0xb9c18183b10a36 0x115c3a940a38c92 0xb9c49381210236))) (q (q (w 0x6fc05189b51b96 0xe7c0cb81b70356 0x1e6c0ba81d28147 0x2f40b540a98146) (w 0x2f612a823f0102 0x1e6c096c4ef0f2d 0x1e1c0ce87850146 0x6743ec40a98152)) (q (w 0x11d406e81478f72 0x526173825303de 0x33020b2c49d0fad 0x1e5420f82df149a) (w 0xfea039c073064e 0x42c039816781c2 0x52446383e30626 0xd6c1d880a305ce))))) (q (q (q (q (w 0x69c3eb40738152 0x3441ec41498ee2 0x59c0a4816b8216 0x1cc1ad83b1073e) (w 0x130c3ec40738152 0xfa426c822914e6 0x42c0b241498762 0x5263ee8149022a)) (q (w 0xec40518197033a 0x5220b2c0730152 0x13bc2bf41498762 0x59e08581150026) (w 0x2a40b28177893a 0xc4c3ab8c2082f3 0x2f403488c714fa 0x1ddc3ca896f00fe))) (q (q (w 0x45408581790f7a 0x5240d383b105ce 0x28c054807302ca 0x251c0a5407f832e) (w 0xfa426c8229007a 0x2a4039816500fe 0xe541974073832e 0x6bc0d187a900ff)) (q (w 0xe4c19740a380e6 0x2a617383170452 0x2f6057897306a5 0x13cc00784710122) (w 0xe34040823f09c6 0x7dc054832f118e 0x1cc0cb82e7038e 0x3543eb40a98146)))) (q (q (q (w 0xf8c28c821903f2 0x2a41978927062e 0x1cc0d182e70146 0x28c03f87dc8147) (w 0x1fe03981a3037a 0x1f7469782e708ad 0x7bc1a940a38f7a 0x26418982130a0e)) (q (w 0x31d204cc39505ce 0xb9c193866904ca 0x46c22b8099072a 0x1fc05182e70242) (w 0x1cc0de81a3035e 0x6bc03f80a312fe 0x26603981bd0346 0x2643d481750f8d))) (q (q (w 0x68c0d7807f0146 0x1e1a039c073037a 0x1e1203fc1af033a 0x1e6a03fc07f0636) (w 0x2664da87dd0346 0x28e6e58db10f35 0x344009819d0fad 0x2dc03940a981c2)) (q (w 0x356261814680e7 0x1f5c0d980690ec5 0x1a43b041478f52 0x51c0ce81a70026) (w 0x53c60481550216 0x29cc18b4147832e 0x51c07280a91966 0x2a60cb82e701aa)))))))) (q (q (q (q (q (q (q (w 0xf6206ac197126d 0x2a408880d508c6 0x4441ec40a9873e 0x356054896f073e) (w 0x1cc1cf896f0739 0x69c3ec41478152 0x59c03480eb0ee6 0x354054816d028e)) (q (w 0x5b40bb814a80d3 0x2a44b7819700d2 0x1e540d587d680d3 0x44408a810b093a) (w 0x1cc26d40a980d2 0x39444840d58152 0x251a06ac06901aa 0x2a406a84db036e))) (q (q (w 0x4b404c407380e6 0x2a6039817f0346 0x2a43f384fb0fb1 0x35602087988153) (w 0x2a4a072c4491a31 0xd1438081211576 0xb9c0fc823f0102 0x39c1f9870081d7)) (q (w 0x346419781210236 0x11f40b682e701d6 0x6e405481970ee6 0x3ae277807301aa) (w 0x39609280e5065d 0x262054c0a901d6 0x26603980a901ca 0x26406a81bd0089)))) (q (q (q (w 0x2f2022c0a900e6 0x6342928d1f010a 0x3464090800d0652 0x2aa006c08f0716) (w 0xb9c006841b1576 0x360478121000e 0x34138827d015d 0x6bc1bc808f08fa)) (q (w 0x1fc68c80a3032e 0xefa006c073008a 0x3406a84d3025e 0x1fc68c80a305ce) (w 0x4841978073008a 0x36039804500fe 0x1ee4009844707e5 0x1fc173832f0236))) (q (q (w 0x1140d7800d00e6 0x1eec00187b88027 0x2361e9808c810b 0xf3a04cc4d30f71) (w 0x2643dc8085088e 0xe7c17381af0026 0x1cc02280a300fe 0x2340e9400d801a)) (q (w 0x4941f4832f1a32 0x11403f800d01aa 0xbcc315400d80e6 0xdbc14540138a2a) (w 0x25542e08dc0808b 0x1504282850b0cc2 0x117c230871b0e7e 0x18ac684874d0e96))))) (q (q (q (q (w 0x2114001884280e7 0x14a4297819080ff 0x23627d82a6810b 0xf1419383cb1255) (w 0x167400e40998e22 0x2a623d81848147 0x39a055c01b0935 0x12fc18f40bd888e)) (q (w 0x3961c3815681ab 0x80a073c0270a7d 0xc01b40eb8b0a 0x22600d80888217) (w 0x902090c52d02b9 0x1914015412d8b0e 0x51e168801c8057 0x720a4c1ef0039))) (q (q (w 0xb6c00e414b8586 0x55616e801c829f 0x720abc58f0039 0x164c00e415d8b36) (w 0x59e163801c82cb 0x720bbc2c50039 0x1e400e407780ee 0x1b6036801c80f3)) (q (w 0x72033c0670039 0x84c00e417983e6 0x5fe10a801c82f7 0x720c2c2170039) (w 0x86c00e418d843a 0x1c6038801c8337 0x720d0c2190039 0x91400e41a78486)))) (q (q (q (w 0x6ae1168228803b 0x10320d9c09f0ab5 0x15da0ddc4bf00f2 0xf2c19385d3078e) (w 0x6fe19381650e26 0x2620e3c1bd16e5 0xffc25641cb8342 0xf540c441d58966)) (q (w 0x14843ec418982f2 0xe405741db911e 0x45404c40398166 0x262057ccc902a6) (w 0x262057c0af00c6 0x133c227832b0042 0xfb433c858d0a9a 0xfc40c6857c8043))) (q (q (w 0x4fc31380c48167 0xb8c18082d901c2 0xee1c1803a818b 0xdd407b81e70615) (w 0x54e4008020822b 0x77607081790601 0x77e06b8d61007d 0xe3a0f2c01f1121)) (q (w 0x169c0d341e7813e 0x10c408e41ef8626 0x18b42db8d4507a6 0x7c60a4837c823b) (w 0x2ce05185d30165 0xf412f814901ad 0x61446d403d82fe 0x317404c41f382ca)))))) (q (q (q (q (q (w 0x7a6246892503d2 0x2c00780110131 0x3e06f80888017 0x216400481351085) (w 0xdec22581e88013 0x147c1e0827908b2 0x602008c20f0976 0x157a044c5b1016e)) (q (w 0x69a06fc0a3013e 0x153c5aa403d807a 0x2040a38282826b 0x5242ac41478292) (w 0x5241a941818b7a 0xb9c1f580ae8293 0x136407081ca815f 0x1362070c16b07b2))) (q (q (w 0x5220e5c1a1024e 0xf84049414986a2 0x7d6131825683d3 0x5ac0a0813f015d) (w 0xbfa057c1e701c2 0x2440c840e18c4e 0xe601c80b10106 0x20e0e5842903cd)) (q (w 0x226a048c0c701c5 0x199400840e38012 0x4fe56485ea8023 0x15020a0c5bd028d) (w 0x51e44881b702a2 0x5ae3a6871b11ed 0x31401f829507a5 0x1e40ae809f01ae)))) (q (q (q (w 0xf4a062c101097e 0xa6c18983a302f6 0xb9c0a48881118e 0x141c6a9800a8397) (w 0xd2427e814109d2 0x24c467741f78c5a 0x7e60e1865d179e 0x14e40ea81230131)) (q (w 0x7e430e861f0366 0x1dc299815d07f2 0x440e581288367 0x3e00784bc8023) (w 0x64a008c0e70021 0x5ec1aa412983ae 0x57404f809303de 0x5dc283419385ce))) (q (q (w 0x10ac04780810162 0x5fc0ef408180ee 0x23e03c80dd007e 0x1dca058c16701ad) (w 0x1d3438d824f03ee 0x359c3b940dd8c56 0x1f6406e867d0366 0x1d3434b871b17ba)) (q (w 0x23c3cb862b0e9e 0x22642c1815d013e 0x216442188911126 0x38425940838106) (w 0x3761f78123025e 0x3cc066801502e1 0xcc02c8169140a 0x32c2a084cd17be))))) (q (q (q (q (w 0x1c8438d8b3d088a 0x1bc434b86b10d66 0x18ac3a787450e9a 0x21ac44a80c50f2e) (w 0x210c0db88990b06 0x20c3dc88930396 0x5644d88591122 0x4600a80111135)) (q (w 0x4400ac0e71135 0x27c057808e8023 0xd9c00e403382ba 0x298c10083dd0ace) (w 0x4ec002804f15f2 0x3fc33f88ef002e 0x239c3a786b10d2e 0x18ac3a5873f0e8a))) (q (q (w 0x16604f815d0b06 0x164041c1931085 0x1e5c0de816d10d6 0x216444880330992) (w 0x224c44c8011111e 0x131c03c81288067 0x16b469182fe80b3 0xaa41d485ff0666)) (q (w 0x298c1008567003a 0x31c002804f15f2 0x1bc447780170276 0x1cfc3a786b10d2e) (w 0x19fc07f809f0e96 0x160c315874511ce 0x1440c48326803b 0x7440408527017a)))) (q (q (q (w 0x1dcc3ec847d00ee 0x5b40cb81b90346 0x1460ae80590f2e 0x574028801d0105) (w 0x1e5c0b6889910d6 0x223c42c803300b2 0xbc200ec8930022 0xfd416c889b0a62)) (q (w 0xaa40bf8b730666 0x2bc06b803f03be 0x22642c1815d013e 0x22440db80791126) (w 0xce42c801d0f72 0x226a028c1b70369 0x12c20780a909c2 0x57404f803f03be))) (q (q (w 0x244a040c4c700f2 0x20e26381cd0212 0x7a2019c0810065 0x2bc01940818cca) (w 0xc9c06383f28067 0x3c4023811b047a 0xb9c1ca89270626 0x1443ec80cb1086)) (q (w 0x225459e816b00d6 0x1ee442c81af10d6 0x1c6c3a2874f0de2 0x22642c1862b0e9a) (w 0x5a41b2830a808f 0x226a035c0ff0cfe 0x224403588430102 0x1a5c35888e7008e))))))) (q (q (q (w 0x18ac3a787450de2 0x743dc80330f2e 0x225442c88990b06 0x44447889310d6) (w 0x12c0ef4011802a 0x35140054015807e 0x7633380ed02e6 0xce0a7807701ad)) (q (w 0x14145d78c510ee5 0x12fc08c82c10422 0x1dcc0ae8032808f 0x1d3438d809f1ace) (w 0x6c3cb88910c56 0x440cf88930b06 0x1f640a889788067 0x38c019404b9122))) (q (q (w 0x8aa019c011073e 0x39406b81a700ce 0xedc0f881550146 0x17c403d866b02aa) (w 0x11fc29681e28103 0x10cc30c8a910016 0xd6419285db189e 0x6c3358789069e)) (w 0x554040837f06c6 0x4600880330146 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012062339038109700),(1,16980287575),(2,2435096330065307287556),(4,139103322144832),(5,14631420108),(6,12281454625),(7,1148541614467506329),(8,140203169316904),(9,572014333790789663),(10,70126183936238790938525736),(11,1261025489527685125),(12,6287762395322985626488614850469894),(13,1581209),(14,77078356133924275756736700),(15,1745049),(16,9372026980363111424146),(17,7674566192526900969608),(18,89464680084040120937947153),(19,1974485),(21,9335137996364538568893),(22,972891332120027271),(24,106115154362518),(26,14093884491596093415511),(27,9335007334242862948377),(28,4868318109604165922084120947654791),(29,9408920459712893739140),(30,8560127016499953066024),(31,1044926384022028328),(32,10201260056),(34,572010483352338463),(35,58490393057545997855293292588804481121),(36,3925312289969836740055953370581014103101513753),(37,12987516750766891786265),(38,8523364120095464931460),(40,12986944727088997343261),(43,3837107432510172856337),(44,123705595469864),(45,11806208975237974056985),(46,2150098845719558013830939430526982),(47,14430150790),(49,84121834545192),(50,490936893496999980),(51,9195020328),(52,1013410531740491809),(53,31243166039176475030297335398387464088646855139353),(54,84121834528808),(55,1153061708313092311),(56,9195003944),(57,190836491851730599463408041895560022043575116036833311),(58,1144046262251348174),(59,9731907624),(60,10268778536),(61,12953510000),(62,1139516821147476125),(63,139102583701558),(65,1080987616298606728),(66,1148549861341847756),(67,38387564205335233721344032),(68,139104396099815),(70,16980230301),(72,5497598161655087439894),(73,12617965608),(75,16175128749),(76,9798992004),(77,118209782341785),(78,4685941422415625592857),(79,1351720),(80,123159531085980),(81,16175145000),(82,123709488226451),(84,15101280465),(85,140204712665112),(86,631424986680883916090914365526),(88,8892375574859828232232),(89,1148550411633877032),(91,1892535),(92,1491011),(93,2990397),(95,8855482109255686422724),(96,1153061707239350462),(97,7969709596305985274001),(101,435580207154399965940830382033066233430045),(102,468391955110461448),(103,132506252394582),(104,10268876947),(105,117110941868189),(106,118211392823449),(107,1044931881580167208),(108,14295408787),(109,8191322728968857239697),(110,4503227310307568701659317993144455),(111,132506990444584),(113,15101231168),(115,17114833137),(116,14295474325),(117,1612350795918204969),(125,2576128494387925527115876492705817),(126,9445872513900143394990),(128,131955825049753),(130,1008893188419747873),(131,212945636025492529259076435972),(133,1139480530552021017),(134,314468810350066029730768068633),(135,1697926885017133087),(138,572017629506822169),(142,1153061709319905485),(144,631421964071209484638166966429),(149,15237582609869884022815),(150,4685968447310448222249),(153,140204712763585),(154,9298127404179769409687),(156,11007107219),(159,633902378470248625022430535858),(160,9334899273145271853096),(161,1824005133320118278),(162,12953510038),(163,106393737222282377513410589),(164,139100503253032),(165,106114751782952),(166,10330361346456203501573),(169,9372026980363111424153),(171,15638257704),(172,65289927318522753669693575),(173,132506655056079),(174,1908776),(175,129757943079076),(176,9224358429639392583839),(177,123709487784071),(178,132506789404712),(179,132503030849576),(180,3568500366793346693032449944603238202729480198),(181,1697910391671627807),(183,7181353014),(186,1148557008301383839),(188,11074052136),(189,100617059360808),(190,8560329705974465593479),(191,96218475716648),(192,1139538264241578024),(193,16913187009),(194,127005338427432),(195,15101255893),(197,138552760508550),(198,127004801294376),(199,102815344337044),(200,131956026753228),(202,7637744768021773295752),(204,21103644608692608973194863281422131204),(205,127005875298344),(208,100616522227752),(212,7933045821429597528223),(213,1035923583015108649),(214,139102583783488),(221,8560257632985922347048),(223,8523053361275547402280),(224,14362550358),(227,3837359652233596502041),(233,2064408),(234,999917328870711446),(236,123709488251087),(237,1013432525932642334),(238,103364361756712),(239,70126183859667699789512744),(240,139103657705574),(242,15033639008),(243,12282134568),(246,16980517057),(247,70124671231164953828556840),(249,1085494518957334568),(250,13577312602188096708653),(253,1417381),(254,1351813),(258,972891881876021383),(260,89464348038143194538647559),(262,1148557009375387855),(271,572010482681241625),(272,1040453574142926998),(273,123625283020393905364606980),(274,12953575607),(275,1153061709117382719),(279,8560329700476370165895),(281,1148518522240204966),(284,10920936392637465042952),(295,1585329197751476241),(296,311992928758686608703401328670),(301,1148557008301646014),(303,12483674284),(308,132506655138007),(310,139104327958615),(311,1135030266031120540),(314,140754468348077),(315,132506654990502),(316,16980385998),(317,10330613552982870097937),(319,1017926779175133331),(320,7895909078421643730977),(323,132503634845841),(324,468410099535675424),(338,5172633491494854327299237135769750),(341,11806488200064071442464),(345,14610330271413866733609),(346,792345703524317254993402322985),(350,139102583955552),(351,628941247772833425907936116886),(356,11806208965891655467037),(359,3837215535394977980433),(361,1540284404982276118),(362,106115355779217),(363,117110941712541),(364,12617924772),(368,8080543203479088521361),(370,67102504287595721525436558),(371,1499315),(372,1532083),(373,1466515),(383,103366039732372),(384,12617810068),(387,19647332212727234408218646),(392,572004985794191385),(401,1148544912465322129),(407,12752183446),(408,89464680079549716725309476),(415,9298240004618700071108),(417,16980091067),(419,15503491205),(420,16980091037),(421,140204712902849),(422,9445881522747994726607),(424,16980091053),(425,12617965732),(430,131956362297548),(433,16980123837),(438,490934144717930540),(440,8032780027623381437812186888495159),(441,139104328728733),(443,4169401032363879858193),(448,876631),(450,11806208974137992618001),(464,1153061707037786271),(469,140754468872379),(471,140200686051478),(472,140200014766233),(473,139104396042404),(480,1148557009174143191),(481,140204713058492),(484,824242854582845526),(489,16980091054),(500,12282355862),(505,11946590341),(506,15235252388),(507,15235055764),(508,118208171581587),(510,11806208975237504278545),(512,77380587377136756573053073),(522,9408807852129016660127),(526,139101174423700),(531,38387232132416709893480473),(535,1044953874564694152),(538,139101174423716),(542,986407080079646870),(543,118210453495967),(545,1612345848116158543),(561,10268876934),(563,118761551593619),(576,1860056472676524126),(577,8855446084306689687696),(583,14430150789),(590,12282175621),(593,1139548706716352662),(595,139100503122073),(596,138553499181212),(602,9297906693159585759262),(613,119861197504711),(643,1148513574035120285),(644,1697926886091186270),(661,16175128781),(664,139103792021677),(668,15571107973),(679,14295646341),(686,12953469101),(696,972894631594926228),(697,1585336894333050912),(727,200118431744044),(740,1148557007093506231),(741,1720444883556900943),(750,138554573111401),(753,1396149423549374486),(754,508942496047636512),(755,15503909030),(757,77380661434356521609183406),(758,38387453349227657217417241),(762,139103656788055),(796,111225861386506744732450857),(828,15973802199),(831,1540287703248461831),(834,1787965337157812228),(837,1823994134176776196),(843,3547447),(853,468391955110477844),(856,3547417),(867,3547433),(869,1783483730447679532),(871,1819512527466643500),(876,38387564200847577683779625),(884,139104395993264),(888,3547457),(889,32040297760945562395926534),(901,3383607),(909,3514721),(912,3383655),(913,3449191),(915,3837386676580274069545),(917,3285357),(918,572010485298741280),(925,314470926191642825358326612016),(927,3481969),(946,1585320400987086873),(1016,4685909891719199383577),(1024,127008022667411),(1067,1396163717603188767),(1085,1148545463832297679),(1090,869295345343234198),(1125,139104395755684),(1135,972895730904850567),(1139,3383639),(1142,2287643980713353723924),(1144,1720444884228038718),(1150,3383679),(1152,954847243776589854),(1160,15906537584),(1162,106115691282591),(1165,7637672709877039988872),(1168,14563876960),(1169,13577312605488175251504),(1171,1148518522240098454),(1181,1153061709319864508),(1184,4685864843627156733983),(1200,118210855846020),(1206,1441256888481480736),(1210,972895731106177159),(1221,77380661308242536426627225),(1238,13909417045358889328681),(1240,127558517170340),(1243,572004985794387999),(1246,572008833883758630),(1250,14430150804),(1254,139103792021709),(1255,1139534964633067667),(1257,1148557008100139191),(1258,8855121781692070961176),(1270,84628386433217748785111057),(1271,1017933926738911410),(1292,15503892644),(1294,10330424401798990340103),(1306,9445872508951737106596),(1311,508960088569397265),(1323,1720444884228038750),(1329,1540278906014343187),(1336,71633024271780577488011302),(1354,10330568516987066195975),(1362,1080990368634232943),(1380,9445881522744773197999),(1390,8781650092015765151889),(1410,123314603042287727034376258),(1415,11806425149670160670752),(1428,3910984495092619116572),(1436,7674638256169058181253),(1438,1585329197751574560),(1443,140204712665279),(1456,999917878961823879),(1457,1144031963700273247),(1466,7932955736241568268447),(1470,9408965504507206557855),(1479,14905446628855839596585),(1484,972895731106373767),(1489,999917878961037335),(1490,111225344864159681416273961),(1494,119688342092277903713206338),(1495,1004420928631717918),(1508,1720444884026400823),(1514,8523395679932774531204),(1518,1396151622303997977),(1524,100616454529047),(1532,1148557008704118973),(1533,1144037465621381278),(1534,111225344855152483302383633),(1539,8560253137630484283478),(1543,1044942874816946247),(1546,12986944724889504325663),(1548,139104396099809),(1571,10330613566177009647636),(1580,495453140528062505),(1581,68009715161149554038136982),(1588,119860996194508),(1592,14093884491596093202487),(1599,999917878962176135),(1601,11806353092075787255839),(1602,1139543212446990500),(1603,933476915841682148304714448951),(1613,1396163717401862169),(1635,188029843726358),(1638,500914421684396838920432223179100360376361),(1640,1720444884026400827),(1653,4685896368825487982624),(1655,140200551743647),(1658,11806353092076257017881),(1660,4685941425712683999273),(1663,1085498367919128721),(1664,131404123218092),(1676,105015642783903),(1682,1860034479222349855),(1696,16174915748),(1698,1153061709319610556),(1701,3579091736495462227990),(1705,1148555357825917087),(1706,1148557008704381135),(1709,1008928926306238620),(1713,1135007722082852996),(1715,1585329197751148561),(1722,1153061709319626942),(1760,111225344864159680141066285),(1761,4685981958108659130390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612643 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x132019c1e50f35 0x55c03c81bb07aa 0x1362f3818d07da 0x273c0df8179068d) (w 0x604005825f0916 0x6342a68157139a 0x13fa040c5e7030a 0xd2c6a2852906e6)) (q (w 0x23e333834d17f2 0x19242a6887b0101 0x1bc005408182ae 0x1be1068663023a) (w 0x8ca057c2e905b1 0x2f6173819b0292 0x21ec12f827f037d 0x27c295834703e6))) (q (q (w 0x594324854d012e 0x355413c40b38166 0x117c2868542818b 0x6dc0288b3d0196) (w 0x1384054898a80a3 0x32e42b89210fb2 0x20644d80810021 0x320c60a85fb0c55)) (q (w 0x349437587150e8a 0x21646a580aa81c3 0x210c288810301c2 0x97a055c011017a) (w 0xe845be864102c2 0x14c40c88cef0a5a 0x27c4e6887b0ab2 0x4431681570a9a)))) (q (q (q (w 0x20444780ab0fb2 0x20644d88991122 0x2ae365800102d1 0x20400880c51135) (w 0x2a008c0110166 0x16344e6408189fa 0x25b418a40b38a9a 0x2f6173800d0232)) (q (w 0x9ac2d780bb0671 0x38639585ae8177 0x248c2ff842d0175 0xd7c18e86610b82) (w 0xaec2c48b0f074e 0xc741b580728177 0x1d3c37883a706be 0xba44f740738c56))) (q (q (w 0x13f404280ba81cb 0x372042c62d02da 0xa340d5823503d6 0x2ebc1288415050a) (w 0x1ee416480730fb2 0xc7405b8893010a 0x2f42f283a70666 0x1b1c39f82e7001a)) (q (w 0x18ac3a7874b0de2 0x162443588950c92 0x226415d88911086 0x21644d862d0022) (w 0x18ac3a6871b008d 0x4444c85890c92 0x2441f940478706 0xebc01d87d901e2))))) (q (q (q (q (w 0x11c3cb82e7087e 0x224400888990b12 0xee421808510b2 0xaec1af805b0fb1) (w 0x226c004825b02ea 0x1d3c378800f0f2e 0x210c01d85890c56 0x224a007c0111132)) (q (w 0x884152403b816e 0x19245d783a706be 0x93c3b981c90226 0x1f64316874d0e36) (w 0x18ac3a786f11906 0x4444c82bb0b12 0x36c3dc4047801e 0x1dcc0898047036e))) (q (q (w 0x320c12787d9175e 0x1d3c3a686f10e36 0x3c2c486490c56 0x226c00888990576) (w 0x11841b640479122 0x17042ff8ba504d6 0xd7c1b083650cc2 0x1cfc64183a7175e)) (q (w 0x18ac3a7874b0de2 0x11c3cb81bd038e 0x1624324889b0c5a 0x226415d8891001e) (w 0x6c42c40478022 0xd8c047801c80b7 0x7644d804710b2 0xf4c1038a711275)))) (q (q (q (w 0xaec2e082a31126 0x241e0825b018a 0x22642c4889b0cca 0x3e00e8011001e) (w 0xec425381470f71 0x18ac3a6871b111e 0x1624007801b10b2 0x8e200ec0111132)) (q (w 0x81c33f83310032 0x1d3c36386970576 0x1624315874511ce 0x224c191808c8033) (w 0x1443ec87b90032 0x1dcc00e88431906 0x21ac44a889b049e 0xaec0988891111e))) (q (q (w 0x1d3438d874f0de2 0x3c00d88590c56 0x6600888990b12 0xa4437080e10bfd) (w 0x7618e8b290672 0x9842838d530101 0x12c0e18121003a 0x1bc467a835f0ac2)) (q (w 0x1243dc824f0ee6 0x1ac4447889510d6 0x71c2a284610e9e 0x1d3438d889b0c5a) (w 0x3c315874b0e7e 0x643cb81bd0b12 0x224444c80110576 0xd7201dc03b003b)))))) (q (q (q (q (q (w 0x21644e985c90266 0x1bca01dc89b0076 0x298c00e845f08c2 0x287400b80050a8a) (w 0x22540de8051188e 0x1d3c35886f110d6 0x3fc169874d0e36 0x1d14473803b1086)) (q (w 0x162400c87970c56 0x223c44880111132 0x30427f4005801e 0x1f641c484011ab6) (w 0x216433381330eca 0x210c4f68773000a 0x2244447889b0076 0x1d3438d874f0d62))) (q (q (w 0x3c00c87970c56 0x1600888990b12 0x118458286f30445 0x2dc2f5401988be) (w 0xb9c1d38ac906be 0x2415d866500d2 0x14315874f0de2 0x7600888990b12)) (q (w 0x223c00e80cb1085 0x24332853d001e 0x14315874f0d2e 0x3e00888990b12) (w 0xe9c1af8d7504f1 0x1e5c27a87b9035e 0x18ac3a786f1001e 0x2415d86650b12)))) (q (q (q (w 0x4444c80051136 0x1bc2ed83d2800b 0x39c00240098786 0x139400540059136) (w 0x12dc63f805e801f 0x35a008c005090a 0x76038815d02f2 0x26201dc4f70f49)) (q (w 0x3a4137896102b2 0x13dc1e6857108ce 0x1424284b7091e 0x14bc294800b0a3e) (w 0x2f240b740118022 0xbb418a40478b46 0x502024cd1904be 0x10f4005404b86ae))) (q (q (w 0x1be1c88c5a80d3 0x1e3a029c0530d15 0x333431c4071803e 0xd615d85c3006a) (w 0xb6272802d0015 0x3702040c46d0015 0x78445e408584c6 0x1f1c00187ba811f)) (q (w 0x234400888a88123 0x2f60518a348177 0x221203fc07f10a1 0x3a060c11f05de) (w 0xbc066400f89ee 0x18ac3a786b1026e 0x3160718890805f 0x202065cd1916e9))))) (q (q (q (q (w 0x132c0d4408188f2 0x32146a086230016 0x3761c088a281b7 0x4f401780f500a5) (w 0x9c2ee4053826e 0x264030803881c3 0x1444e40399672 0x39e0ae815e80c3)) (q (w 0x8201cc0810071 0x29625d8075014a 0x12fc08980d500d1 0x210c15a885880d3) (w 0xafc22a867881ab 0x12fc003811717aa 0x170c62c400787da 0xe9c27d828081db))) (q (q (w 0x177408640f386d2 0x2e643e3802110a2 0x17c25b80e901b2 0x7c3d28027138a) (w 0x4424280bb118a 0x39412f40f59152 0xda447880fa81cb 0x18ac28488cc81f7)) (q (w 0x2dc04780e1004e 0x1e9428787f100fe 0x42607a849f003e 0xb9c493854f1ac5) (w 0x89a08bc16b0fce 0x26c464d85410c3a 0x1d3434b871b02ba 0x6f42c1862b0e9e)))) (q (q (q (w 0x19f4466810911a2 0x3d429e839f004e 0x46604f801f0f4a 0x27c08c8a19011d) (w 0x7d208cc0f5093e 0xd9459483310032 0x2874169805103d6 0xc0467a85e3002e)) (q (w 0x1b1c473871b0e7e 0x31c37886970d62 0x1d3c3a2874d0e96 0xaec199862b0d56) (w 0x3fc08c85e50b12 0x1e940de88c5110e 0x9c46680f5003e 0x358c10084b4802f))) (q (q (w 0x1f9c0f581fd046a 0x38408b862a8033 0x234400b807f016e 0x5e07a849f0212) (w 0x5c45a81871151 0x1ac277809080a3 0x1bc434b86b111ce 0x160c315874f0e8a)) (q (w 0x127c45a88c5110e 0x163419f80be80d7 0x23c2a683d10982 0x22d401388cd00d6) (w 0x1e94028849f002e 0x6845f4406b803e 0x31c0c583a50d56 0x3404981e70666))))))) (q (q (q (q (q (q (w 0x384315874f0de2 0x127c035807f016e 0x24600f87a500a2 0x9ac30084430069) (w 0xd615d86390b86 0x64102818b05fd 0x1e9407880f9096a 0x661e882e7003e)) (q (w 0x4ec0278cc70811 0x2c3c19980350032 0x130446680a90576 0x24401383d109be) (w 0x239c39088fd0e7e 0x1d2c37886b10d8e 0x384315874f0e8a 0x1fc05b800d011e))) (q (q (w 0x22d4028849f00d6 0x221c00f87a5002e 0x31fc4ba8bfa802f 0x61c02f84b70952) (w 0x4404f82d7090a 0x6600b88671152 0xd6466858901d9 0x271403a80e90951)) (q (w 0x9c01a88bd030e 0x6445480110176 0xb9c09a81448033 0x219c454801910a2) (w 0x127c0c14019802e 0x5e00b88670032 0x5741f780670819 0x661e8805f096e)))) (q (q (q (w 0x1c8c1858ba30ad1 0xd63ae87590d2e 0x5c00180190f31 0x3ec3e24051803e) (w 0x1d1447e804709f6 0x11e08680030c56 0x17042b48c0f0bf9 0x1dd46778077015a)) (q (w 0x22ac5ee8bfd0fb6 0x1d3c34b80dd008e 0x1d2c39f87450e42 0xc45385830c56) (w 0x6b41b183f4808f 0x1874276889f008e 0x26c42d685bd0b76 0xf440ae80e7180e))) (q (q (w 0x64028809f004e 0x7ba023c0170006 0x24c173809f02ba 0x24c1e9805182f6) (w 0x5c00c804700fe 0xdd428a873a8033 0x1e743c384650b86 0x8446f89d50ebe)) (q (w 0x364007802d0b12 0x17c25b87a30f36 0xec0c389c507a2 0x5c00f87a7004e) (w 0x9ec3b140118022 0x31c007802d11be 0x13dc1e8805f096e 0x15340be4021938a))))) (q (q (q (q (w 0x22ec1e8805f096e 0xee2c085890b0e 0x31c07b81a5026d 0x1202010c9c50042) (w 0xc0c05c8dc30332 0x1d3c3588020808f 0x86013803b0c56 0x237c3bb810500ad)) (q (w 0x31c074800f005a 0x13dc1e8805f096e 0x8402bc187138a 0x5c00880270076) (w 0x12dc5cc40118032 0x86242807100be 0x15c42783770ed5 0xec0638b99005a))) (q (q (w 0x13dc1e8805f096e 0xb62428027138a 0x18e4230808506d9 0x33445d282ab0bca) (w 0x1d3c378800d0576 0x1d2c39f874511fa 0x8201dc5c30c56 0x6400b8011005a)) (q (w 0x6b415d80f28023 0xaca010c003114e 0x4ec11d800106e2 0x246c170800a805b) (w 0x1dd40e7802d009e 0x7f448a80250116 0x1634059853103d6 0x11c047854d1432)))) (q (q (q (w 0x1eec0d88b3d029a 0x1f6c010836309f6 0x1bc443780dd043e 0x23f43a786c70d62) (w 0x18ac3a6871b0e8a 0x6401388a70b12 0x5c00180110f32 0xb945b14021803e)) (q (w 0xc452b80430a0a 0x6c43ba813701e2 0x3643dd80250132 0x8940f581fd018e) (w 0x6b421a841d01a6 0x1ac405b808f0076 0x1d1447e874f0d8e 0x9c45385890c56))) (q (q (w 0xc00887990032 0x96324801f002e 0x44012802100fd 0xd940a680aa8043) (w 0x33d43dd831d066e 0xaec27d85e5143a 0x1bc443781ad037a 0x1624315874f0d62)) (q (w 0x3a012c0030f32 0x943338b471aea 0x6401388a701ba 0xc01088ab003e) (w 0x942007c011002e 0x1eec164807301d6 0x179467a831d09f6 0x1bc443781bd0576)))))) (q (q (q (q (q (w 0x18ac3a287210e9e 0xc455862d0b12 0x894333813e804b 0xb9c0478025035a) (w 0x22ac007807f016e 0x6401388a70042 0x7c00b80030f32 0x4415e801101ba)) (q (w 0x7043cc4003802e 0x460c7825e801f 0xf404c80d10f2d 0xf4c1a1802902ce) (w 0x321406f83f507ee 0x28c04f80030b62 0x26403681de802f 0x5e00b81d28033))) (q (q (w 0x97a00fc0a70905 0x9d40bf83d3015e 0x8603180d7007e 0x77401f818507a5) (w 0x8404c801900da 0x10bc00f40218272 0xfc00a8b61081e 0x1e4080801901ae)) (q (w 0x27c09c804d02ba 0x3c00b853d097e 0x26200ac0030f2e 0x200429c8069000e) (w 0x1e2cb854d0a56 0x1f6200bc0031135 0x141428a84b10226 0x81c39383dd137a)))) (q (q (q (w 0x227444983690b0e 0x1400384bf003f 0xc421853d0006 0x1e5c001888f002a) (w 0x54c00f40078006 0x1e5c0018005097e 0x223c0038003002a 0x1e00188430006)) (q (w 0x1e5c00ac00300b5 0x1c00a401f8006 0xf4a003c0030f2e 0x641fa80630162) (w 0x4e405183b3190a 0xc00ac89b013e 0x26b464385f4804b 0x1ee2013c3690c56))) (q (q (w 0x33ac63481b709d2 0x26f4100823104ee 0x9c2c385f50a56 0x226c1b4850f0b2e) (w 0x18400188430006 0x960038003004a 0xc44d815d0041 0x16340134021813e)) (q (w 0x9b436c85890bea 0x227428780031136 0x9433d80211086 0x141cf80070a7a) (w 0x7c00380410006 0xc242b185ec800f 0xe943dc86eb0e16 0x6f41998349084e))))) (q (q (q (q (w 0x1444e889b06d2 0x23b407881d48043 0xbfc063872d0a0a 0x224c31286230042) (w 0x24441d98c8501be 0x223c44e83691136 0x17c40de8003000a 0xc42180a3013e)) (q (w 0x1fc444e4021800e 0x352012c843000a 0x1d3c1ee86f115ba 0x4b431587270b82) (w 0x1f640ad88930b0e 0x223c3968505043e 0x6f40128021073e 0xc002889d06d2))) (q (q (w 0x3940054027800e 0x25c33c852b0bae 0x4342c388930a9a 0x226c013808d0f72) (w 0x14447889d112a 0x1c00180250042 0x42005c0031086 0x2540ca80230532)) (q (w 0x70c265808115ba 0x13a41b984fd0096 0x224a008c077013e 0x28408680750b06) (w 0x1dcc28280110f72 0x6f429e8a3f0e5a 0x226c1b48899112a 0x1444e821f0fb2)))) (q (q (q (w 0x162404340118006 0x223c44e88990022 0x210c0de8003000a 0xc00380250016) (w 0xc0f6889a8017 0x46005800310b2 0xed40e2801d01dd 0xc48a825f0296)) (q (w 0xba417583010262 0x60200ec09f05b2 0xd8c1fa801d02ba 0x87c3ec809f1136) (w 0x760018005113a 0x8627483f90071 0x8e00280371139 0x73c03e82d50041))) (q (q (w 0x1a1406486aa8043 0x28742a08bad0002 0x1ee40d88b3d029a 0x1dcc011888f0042) (w 0x1ac438d80171ace 0x1624315874f0e9a 0x216410f87d9003a 0x2e444e88951132)) (q (w 0x440058003000a 0x60018843000e 0x1e00180150f2d 0x1c005c58719f1) (w 0x1e5c00d885900c2 0x175c04440078006 0x74c33783ab04be 0x22440038893012e)))))))) (q (q (q (q (q (q (w 0x1e00080031132 0x4e40ae81630031 0xc4484011813e 0x11bc01540158002) (w 0x27c33780bd04f2 0x5e00a80170146 0x306437482751a01 0x22f400cc66f0756)) (q (w 0x2ea005c00b04d2 0x5c24f800b0032 0xdc067400b802a 0x226c0018005113a) (w 0x2c00380150006 0x400180c4800f 0x1e0018899000e 0x1c005c0031085))) (q (q (w 0x2940088014800f 0x1c2f880030f2e 0xd2008c0150c92 0x160c08a8c7103b6) (w 0x224c1b4849f0b86 0x1c00a80c50976 0x4600880010006 0x17c400a86490149)) (q (w 0x4b2008c011000e 0xc00bc893154a 0x31400880070be2 0x192405280010006) (w 0x4600385f1002a 0x804081819d060d 0x35c01f87d90552 0x1e41b487b90106)))) (q (q (q (w 0x27c3cb801f00b2 0x6e001815d111e 0x223c00d810b1135 0x5400385f10006) (w 0x8bc231401b8022 0x1dcc00ec47d0186 0x240427a87b907fa 0xda437589b70fb2)) (q (w 0x7e447810b0f2e 0x1ee400e82cf0ee5 0x4ac3ec890109ea 0x16344908539003e) (w 0xda400b87970a9a 0x444d80e30216 0x1c2c480150be2 0xc008888f0036))) (q (q (w 0x1e001888e8003 0x2c001800100c1 0x226a005c0510003 0x24c001800b07a6) (w 0x1143ec400b8002 0xf4c1a981fb0092 0x3424e83c90136 0x224444e8001093e)) (q (w 0x2d407740118006 0x36c083802909d2 0xbc02a85971196 0xbfc06380cd0d56) (w 0x21ac24f82e70606 0x2dc449800b0b0e 0xc3ec87970002 0x172c0a18b8e802b))))) (q (q (q (q (w 0x18542e08cd10ade 0xae43b9847f0b2e 0x32c10082350552 0xb9c0f581fb0412) (w 0x161c181849f02de 0x2dc00188930016 0x33fc3b940178002 0xe140658295053e)) (q (w 0x54199835107a6 0x1c8447e87d9002e 0x1d1408786f10d8e 0x443cb862b0e9e) (w 0x227400682e71122 0x224c00585870012 0x4600080b70006 0x191c13c861f03b1))) (q (q (w 0xfa2008c0110cde 0xa241b787d9024a 0x161c008833307a6 0x2dc449800d0016) (w 0x2444e89110002 0x26001889b1132 0x248c31c808500c9 0x1cfc58782ab19a2)) (q (w 0x1d143a586f111fa 0x161415d800d0e9e 0x18ac2e1800b0002 0x24008c58500c2) (w 0x405b80031126 0x161c00940098016 0xc44d81e100c2 0xcc000800b016e)))) (q (q (q (w 0xc44e40138012 0x226c00c8898802b 0x2502009c0130006 0x4004800f001a) (w 0x3e00580130576 0x3e007800300c1 0x240078311111d 0x3e00180610006)) (q (w 0x9e2003c009000d 0xeac00080fd00de 0xd441a940098cde 0x73400484a303f6) (w 0x1d3438d85731122 0x2264003800d0c56 0x2dc449800b0b0e 0xc00787d90222))) (q (q (w 0x1e5c030889b0002 0x161c04e40098006 0x405b80031126 0x174029400f8016) (w 0x33441d487730d9e 0x170415482870592 0x306437487b90756 0x3c44884f50cde)) (q (w 0x21ac44c88951136 0x1bc4155874511fa 0x1d3c3588a9500c2 0x2dc44985870c56) (w 0x400680070006 0x224a003c00b0012 0x405b80030022 0x226a003c0070016)))))) (q (q (w 0x49c04c81fd086a 0x8942ae80c1065e 0xb9c0018859111e 0x2162004c0070002) (w 0x403d80070006 0x120428780c4801b 0x161c3158745001a 0x400380b71126)) (w 0xc00280150016 0x12 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h81 h92 h100 h110 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612643 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4009,(R u1 Z6 1),(R u1 Z6 1)⟩,Z936,(R u100 Z1848 100),(R Z2884 u64 64)⟩,⟨⟨Z287,Z4094,Z287,Z287⟩,(R u85 Z1112 85),Z2057,Z3318⟩,⟨Z528,(R (R Z1340 u92 92) u122 122),(R u110 Z2379 110),Z3668⟩,⟨Z747,Z1585,Z2647,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4033,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨(R Z352 u69 69),Z4126,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1169 85),Z2188,Z3372⟩,⟨Z555,(R u85 Z1475 85),Z2415,Z3784⟩,⟨Z782,Z1608,(R u37 (R u21 Z2710 21) 37),Z3935⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4052,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1036 u92 92),(R u37 Z1960 37),Z3199⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1205,(R u100 Z2260 100),Z3508⟩,⟨Z595,Z1532,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3830⟩,⟨Z804,Z1659,Z2806,Z3955⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4073,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1076,Z2025,(R Z3263 u123 123)⟩,⟨Z499,Z1229,(R u110 Z2358 110),Z3602⟩,⟨Z660,Z1554,Z2594,Z3896⟩,⟨Z823,Z1785,Z2850,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4018,(R u65 Z21 65),(R u65 Z21 65)⟩,Z946,(R u100 Z1866 100),Z2889⟩,⟨⟨(R Z297 u69 69),(R Z4100 u62 62),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1131 21),(R u121 Z2100 121),Z3323⟩,⟨Z539,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2385,Z3719⟩,⟨Z768,Z1589,(R u60 Z2665 60),Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4037 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z985 u81 81),(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z400,(R Z4131 u62 62),Z400,Z400⟩,Z1182,(R (R Z2195 u44 44) u59 59),Z3432⟩,⟨Z559,(R u85 Z1487 85),Z2420,Z3810⟩,⟨Z786,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3940⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1040 u92 92),(R u37 Z1972 37),Z3211⟩,⟨⟨Z460,Z4160,Z460,Z460⟩,Z1216,(R Z2272 u124 124),Z3517⟩,⟨Z604,Z1539,(R u110 Z2477 110),Z3861⟩,⟨Z808,(R u101 (R u65 Z1703 65) 101),Z2814,Z3960⟩⟩,⟨⟨⟨Z178,Z4078,Z178,Z178⟩,(R u21 Z1083 21),(R u100 Z2042 100),Z3298⟩,⟨Z504,(R u121 Z1268 121),(R u110 Z2365 110),Z3613⟩,⟨(R Z669 u69 69),Z1560,(R (R Z2615 u49 49) u59 59),(R Z3901 u26 26)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1797 100),Z2854,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4023 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,(R u100 Z1870 100),Z2906⟩,⟨⟨Z333,(R Z4115 u42 42),Z333,Z333⟩,(R u21 Z1144 21),(R u110 Z2144 110),Z3333⟩,⟨Z544,Z1384,Z2389,Z3737⟩,⟨Z774,Z1596,(R u100 Z2679 100),Z3925⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4043 u26 26),(R u1 Z91 1),(R u1 Z91 1)⟩,Z996,(R u110 (R u101 Z1933 101) 110),(R u121 Z3138 121)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,Z1193,(R Z2221 u123 123),Z3439⟩,⟨Z565,Z1496,Z2426,Z3820⟩,⟨Z790,Z1646,(R u114 Z2790 114),Z3945⟩⟩,⟨⟨⟨Z149,(R Z4063 u62 62),Z149,Z149⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z488,(R Z4167 u62 62),Z488,Z488⟩,Z1220,(R u110 (R u101 Z2304 101) 110),Z3525⟩,⟨(R Z615 u92 92),Z1543,(R u114 Z2574 114),Z3866⟩,⟨Z813,(R u114 (R u100 Z1752 100) 114),Z2832,Z3965⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4084,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1104 85),Z2046,Z3305⟩,⟨Z512,(R u121 Z1280 121),(R u110 Z2369 110),Z3619⟩,⟨(R Z693 u46 46),Z1566,(R (R Z2620 u49 49) u59 59),Z3905⟩,⟨(R u114 Z922 114),(R u100 Z1801 100),Z2859,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R u101 Z1890 101),Z2910⟩,⟨⟨Z344,(R Z4120 u42 42),Z344,Z344⟩,(R u85 Z1159 85),Z2158,Z3341⟩,⟨Z548,(R (R Z1392 u92 92) u123 123),Z2401,Z3761⟩,⟨Z778,Z1600,(R u114 Z2686 114),Z3930⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4048 u26 26) u62 62),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1014 u28 28),(R u110 (R u101 Z1940 101) 110),Z3155⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1199,Z2253,Z3491⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1525 u26 26) u62 62),Z2430,Z3825⟩,⟨Z794,(R Z1655 u92 92),Z2794,(R Z3950 u42 42)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4068 u42 42),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R Z3258 u123 123)⟩,⟨Z495,Z1224,(R u101 Z2313 101),Z3575⟩,⟨Z645,Z1547,(R (R u114 Z2589 114) u122 122),Z3883⟩,⟨Z819,(R u114 Z1757 114),Z2840,(R Z3970 u42 42)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4090,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1108 85),(R u100 Z2050 100),(R Z3313 u124 124)⟩,⟨Z519,(R (R Z1336 u92 92) u122 122),(R u110 Z2373 110),Z3651⟩,⟨(R u110 Z713 110),Z1580,(R Z2642 u123 123),Z3911⟩,⟨Z926,Z1811,Z2869,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4013 u62 62),(R u1 Z10 1),(R u1 Z10 1)⟩,Z943,(R u100 Z1853 100),(R Z2885 u64 64)⟩,⟨⟨Z288,Z4095,Z288,Z288⟩,Z1128,Z2061,Z3319⟩,⟨Z531,Z1341,(R u110 Z2380 110),Z3670⟩,⟨Z751,Z1586,(R u60 Z2652 60),Z3917⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4034 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,Z981,(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨⟨Z381,Z4127,Z381,Z381⟩,(R u85 Z1170 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3384⟩,⟨Z556,(R u85 Z1478 85),Z2416,Z3787⟩,⟨Z783,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3936⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4054 u42 42),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1037 u92 92),(R u37 Z1961 37),(R u110 Z3200 110)⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,Z2262,Z3510⟩,⟨Z596,Z1533,(R (R Z2460 u44 44) u64 64),Z3854⟩,⟨Z805,(R u37 (R u1 Z1672 1) 37),Z2811,Z3956⟩⟩,⟨⟨⟨Z175,Z4074,Z175,Z175⟩,(R u21 Z1078 21),Z2026,Z3292⟩,⟨Z500,Z1230,(R u110 Z2359 110),Z3604⟩,⟨(R Z665 u69 69),Z1557,Z2601,Z3897⟩,⟨Z825,(R Z1787 u36 36),Z2851,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4019,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R u100 Z1867 100),Z2899⟩,⟨⟨(R Z298 u69 69),Z4101,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R u121 Z2102 121),Z3325⟩,⟨Z541,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2386,Z3721⟩,⟨Z771,Z1591,(R u114 Z2674 114),Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4039 u26 26) u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z988 u81 81),Z1905,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,Z1187,(R Z2217 u123 123),Z3434⟩,⟨Z560,(R u85 Z1488 85),Z2421,Z3814⟩,⟨Z787,Z1634,(R u101 (R u85 Z2746 85) 101),Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1041 u92 92),(R u101 Z1985 101),Z3231⟩,⟨⟨Z470,Z4161,Z470,Z470⟩,Z1217,Z2276,Z3521⟩,⟨(R Z612 u92 92),Z1540,Z2486,Z3862⟩,⟨Z809,(R u101 (R u65 Z1704 65) 101),Z2823,Z3961⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4081 u42 42),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1085 21),(R u100 Z2043 100),Z3299⟩,⟨Z505,(R u121 Z1271 121),(R u110 Z2366 110),Z3614⟩,⟨(R Z670 u69 69),Z1561,(R (R Z2616 u49 49) u59 59),Z3902⟩,⟨Z883,(R u100 Z1798 100),Z2855,Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4024,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z967,(R u37 Z1878 37),Z2907⟩,⟨⟨Z334,(R Z4117 u42 42),Z334,Z334⟩,Z1154,(R u110 Z2150 110),Z3335⟩,⟨Z545,(R (R Z1389 u92 92) u123 123),Z2390,Z3756⟩,⟨Z775,Z1597,Z2680,Z3926⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4044 u26 26),(R u1 Z102 1),(R u1 Z102 1)⟩,Z999,(R u101 Z1934 101),(R u121 Z3143 121)⟩,⟨⟨Z405,Z4137,Z405,Z405⟩,Z1195,(R Z2222 u123 123),Z3458⟩,⟨Z567,Z1500,Z2427,Z3821⟩,⟨Z791,Z1647,(R u114 Z2791 114),Z3946⟩⟩,⟨⟨⟨Z152,Z4064,Z152,Z152⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z489,Z1221,(R u110 (R u101 Z2307 101) 110),Z3543⟩,⟨(R Z616 u92 92),Z1544,(R u114 Z2579 114),Z3868⟩,⟨Z814,(R u100 Z1753 100),Z2837,Z3966⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,(R u85 Z1105 85),Z2047,Z3306⟩,⟨Z515,(R Z1282 u81 81),(R u110 Z2370 110),Z3620⟩,⟨(R Z695 u46 46),Z1571,Z2627,(R Z3907 u42 42)⟩,⟨Z923,Z1808,Z2862,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4029,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,(R u101 Z1891 101),Z2911⟩,⟨⟨Z346,(R (R Z4122 u42 42) u62 62),Z346,Z346⟩,(R u85 Z1166 85),(R u110 Z2161 110),Z3351⟩,⟨Z550,(R Z1393 u123 123),Z2409,Z3762⟩,⟨Z779,Z1601,(R u114 (R u100 Z2689 100) 114),Z3931⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4049 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1015 u28 28),(R u101 Z1941 101),(R u110 Z3187 110)⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1200,(R u100 Z2254 100),Z3501⟩,⟨(R (R Z590 u28 28) u44 44),Z1527,Z2432,Z3826⟩,⟨Z795,Z1656,(R u114 Z2796 114),Z3951⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4069,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1068 85),Z2009,(R Z3259 u123 123)⟩,⟨Z496,Z1225,(R u101 Z2317 101),Z3577⟩,⟨Z647,Z1550,(R (R u114 Z2591 114) u122 122),Z3885⟩,⟨Z820,(R u114 Z1758 114),Z2841,Z3971⟩⟩,⟨⟨⟨Z188,Z4091,Z188,Z188⟩,(R u85 Z1109 85),(R u100 Z2054 100),(R Z3315 u124 124)⟩,⟨Z520,(R (R Z1337 u92 92) u122 122),(R u110 Z2374 110),Z3661⟩,⟨(R u110 Z715 110),Z1582,(R Z2644 u123 123),Z3912⟩,⟨(R u114 Z927 114),Z1817,Z2878,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,(R u100 Z1854 100),Z2887⟩,⟨⟨Z289,Z4096,Z289,Z289⟩,Z1129,(R u121 Z2093 121),Z3321⟩,⟨Z532,Z1358,Z2382,Z3690⟩,⟨Z756,Z1587,Z2654,Z3918⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4035 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨Z387,Z4128,Z387,Z387⟩,(R u85 Z1171 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3417⟩,⟨Z557,(R u85 Z1481 85),Z2417,Z3789⟩,⟨Z784,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),(R Z3938 u62 62)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R u37 Z1969 37),(R u110 Z3204 110)⟩,⟨⟨Z455,(R Z4158 u62 62),Z455,Z455⟩,Z1214,(R u100 Z2264 100),Z3512⟩,⟨Z598,Z1537,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3858⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),Z2812,Z3957⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4075,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1080 21),Z2031,Z3293⟩,⟨Z501,Z1231,(R u110 Z2361 110),Z3610⟩,⟨(R Z666 u69 69),Z1558,Z2604,Z3898⟩,⟨Z829,(R Z1788 u36 36),Z2852,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,(R u100 Z1868 100),Z2900⟩,⟨⟨(R Z322 u5 5),Z4102,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u21 Z1140 21),(R u121 Z2106 121),Z3327⟩,⟨Z542,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2387,Z3722⟩,⟨Z772,Z1592,(R u114 (R u100 Z2676 100) 114),(R Z3923 u26 26)⟩⟩,⟨⟨⟨Z87,(R Z4040 u26 26),Z87,Z87⟩,Z989,(R u37 Z1908 37),(R u121 Z3132 121)⟩,⟨⟨Z402,Z4134,Z402,Z402⟩,Z1189,(R Z2219 u123 123),Z3436⟩,⟨Z561,(R u85 Z1490 85),Z2424,Z3816⟩,⟨Z788,Z1640,Z2753,Z3943⟩⟩,⟨⟨⟨Z139,Z4060,Z139,Z139⟩,(R u21 Z1044 21),(R u101 Z1986 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4163 u62 62),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,Z1218,(R u37 Z2291 37),Z3522⟩,⟨Z613,Z1541,(R u121 (R u114 Z2516 114) 121),Z3863⟩,⟨Z810,(R u100 Z1749 100),Z2829,Z3963⟩⟩,⟨⟨⟨Z181,(R Z4082 u42 42),Z181,Z181⟩,(R u21 Z1086 21),(R u100 Z2044 100),Z3300⟩,⟨Z506,(R u121 Z1274 121),(R u110 Z2367 110),Z3616⟩,⟨Z671,Z1562,(R (R Z2618 u49 49) u59 59),Z3903⟩,⟨(R (R Z908 u26 26) u50 50),(R u100 Z1799 100),Z2856,(R Z3983 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4025,(R u1 Z36 1),(R u1 Z36 1)⟩,Z968,(R u37 (R Z1888 u5 5) 37),Z2908⟩,⟨⟨Z335,(R Z4118 u42 42),Z335,Z335⟩,(R u85 Z1156 85),Z2152,Z3337⟩,⟨Z546,(R (R Z1390 u92 92) u123 123),Z2392,Z3758⟩,⟨Z776,Z1598,(R u100 Z2683 100),Z3927⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4045 u26 26),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1011 u28 28),(R u110 (R u101 Z1936 101) 110),(R u121 Z3144 121)⟩,⟨⟨Z406,(R Z4139 u62 62),Z406,Z406⟩,Z1196,Z2250,Z3465⟩,⟨(R Z586 u28 28),Z1503,Z2428,Z3823⟩,⟨Z792,(R Z1653 u92 92),(R u114 Z2792 114),Z3947⟩⟩,⟨⟨⟨Z155,Z4065,Z155,Z155⟩,(R u85 Z1062 85),(R u101 Z1998 101),Z3247⟩,⟨Z491,Z1222,(R u110 (R u101 Z2310 101) 110),Z3545⟩,⟨(R Z617 u92 92),Z1545,(R u114 Z2586 114),Z3880⟩,⟨Z815,(R u114 (R u100 Z1754 100) 114),Z2838,Z3967⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4086,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1106 85),(R u100 Z2048 100),Z3310⟩,⟨Z516,Z1319,(R u110 Z2371 110),Z3645⟩,⟨(R Z697 u46 46),Z1572,Z2639,Z3908⟩,⟨(R u114 Z924 114),Z1809,Z2865,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,(R u101 Z1892 101),(R u121 Z2939 121)⟩,⟨⟨(R Z347 u69 69),(R Z4123 u42 42),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1167 85),(R Z2167 u122 122),Z3352⟩,⟨Z551,(R u21 Z1449 21),Z2413,Z3763⟩,⟨Z780,Z1603,(R u100 Z2692 100),Z3933⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1016,Z1958,(R u110 Z3192 110)⟩,⟨⟨(R u65 Z443 65),(R Z4152 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1201,Z2256,Z3505⟩,⟨(R (R Z591 u28 28) u44 44),Z1529,Z2435,Z3828⟩,⟨Z796,(R Z1657 u92 92),(R u114 Z2797 114),Z3952⟩⟩,⟨⟨⟨Z172,Z4070,Z172,Z172⟩,(R u85 Z1073 85),Z2011,(R Z3260 u123 123)⟩,⟨Z497,Z1226,(R u101 Z2322 101),Z3578⟩,⟨Z648,Z1551,(R (R u114 Z2592 114) u122 122),Z3886⟩,⟨Z821,Z1765,Z2842,Z3972⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4092,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),(R u100 Z2055 100),(R Z3316 u124 124)⟩,⟨Z521,(R (R Z1338 u92 92) u122 122),(R u110 Z2375 110),Z3663⟩,⟨Z718,Z1583,(R Z2645 u123 123),Z3913⟩,⟨(R u114 Z929 114),(R u100 Z1845 100),(R Z2880 u64 64),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4017 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u100 Z1865 100),Z2888⟩,⟨⟨(R Z296 u69 69),(R Z4099 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),(R u121 Z2096 121),Z3322⟩,⟨Z538,(R (R Z1362 u25 25) u28 28),Z2383,Z3716⟩,⟨Z757,Z1588,(R u60 Z2656 60),Z3919⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4036 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z983 u81 81),(R u101 Z1901 101),(R u121 Z2944 121)⟩,⟨⟨Z399,Z4129,Z399,Z399⟩,Z1180,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3427⟩,⟨Z558,(R u85 Z1482 85),Z2418,Z3792⟩,⟨Z785,(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3939⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1039 u92 92),(R u37 Z1970 37),(R Z3206 u122 122)⟩,⟨⟨Z459,(R Z4159 u62 62),Z459,Z459⟩,Z1215,(R u100 Z2267 100),Z3515⟩,⟨Z600,Z1538,(R u110 Z2465 110),Z3860⟩,⟨Z807,(R u101 (R u65 Z1698 65) 101),Z2813,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4077 u62 62),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1081 21),(R Z2033 u36 36),Z3294⟩,⟨Z502,(R u121 Z1265 121),(R u110 Z2362 110),Z3612⟩,⟨(R Z668 u69 69),Z1559,Z2613,Z3900⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1796 100),Z2853,(R Z3979 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4021,(R u65 Z27 65),(R u65 Z27 65)⟩,Z957,(R u100 Z1869 100),Z2901⟩,⟨⟨Z331,(R Z4114 u42 42),Z331,Z331⟩,(R u21 Z1142 21),(R u121 Z2109 121),Z3328⟩,⟨Z543,(R (R Z1366 u28 28) u59 59),Z2388,Z3724⟩,⟨Z773,Z1595,(R u114 Z2677 114),Z3924⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4041 u26 26),(R u1 Z90 1),(R u1 Z90 1)⟩,Z995,(R u101 Z1932 101),(R u121 Z3137 121)⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,Z1191,(R Z2220 u123 123),Z3437⟩,⟨Z563,(R u85 Z1493 85),Z2425,Z3817⟩,⟨Z789,Z1641,(R (R Z2778 u50 50) u62 62),(R Z3944 u26 26)⟩⟩,⟨⟨⟨Z141,Z4061,Z141,Z141⟩,(R u21 Z1049 21),(R u101 Z1987 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z486,Z4164,Z486,Z486⟩,Z1219,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3524⟩,⟨(R Z614 u92 92),Z1542,(R u114 Z2571 114),Z3864⟩,⟨Z811,(R u114 (R u100 Z1750 100) 114),Z2830,(R Z3964 u26 26)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4083,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1103 85),Z2045,Z3304⟩,⟨Z507,(R u121 Z1277 121),(R u110 Z2368 110),Z3618⟩,⟨Z692,Z1563,(R Z2619 u59 59),Z3904⟩,⟨Z920,(R u100 Z1800 100),Z2858,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u101 Z1889 101),Z2909⟩,⟨⟨Z336,(R Z4119 u42 42),Z336,Z336⟩,(R u85 Z1157 85),(R u110 Z2156 110),Z3339⟩,⟨Z547,(R (R Z1391 u92 92) u123 123),Z2394,Z3760⟩,⟨Z777,Z1599,(R u114 (R u100 Z2685 100) 114),(R Z3929 u42 42)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4046 u26 26),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1013 u28 28),(R u110 (R u101 Z1939 101) 110),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1197,(R u100 Z2251 100),Z3467⟩,⟨(R (R Z588 u28 28) u44 44),Z1514,Z2429,Z3824⟩,⟨Z793,(R Z1654 u92 92),Z2793,Z3948⟩⟩,⟨⟨⟨Z158,Z4066,Z158,Z158⟩,(R u85 Z1064 85),(R u101 Z1999 101),Z3252⟩,⟨Z492,Z1223,(R u110 (R u101 Z2311 101) 110),Z3572⟩,⟨Z618,Z1546,(R (R u114 Z2588 114) u122 122),Z3881⟩,⟨Z816,(R u114 Z1755 114),Z2839,Z3968⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4089,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1107 85),(R u100 Z2049 100),(R Z3311 u124 124)⟩,⟨Z518,Z1331,(R u110 Z2372 110),Z3649⟩,⟨(R u110 Z707 110),Z1579,(R Z2641 u123 123),Z3909⟩,⟨(R u114 Z925 114),Z1810,Z2866,(R Z3995 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4032 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,Z979,(R u101 Z1894 101),(R u121 Z2940 121)⟩,⟨⟨(R Z349 u69 69),Z4124,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),Z2170,Z3359⟩,⟨Z554,(R u21 Z1461 21),Z2414,Z3764⟩,⟨Z781,Z1606,Z2700,Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1018,(R u37 Z1959 37),(R u110 Z3198 110)⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1202,(R u100 Z2258 100),Z3506⟩,⟨Z592,Z1530,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3829⟩,⟨Z797,(R Z1658 u92 92),Z2803,Z3954⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2019,(R Z3262 u123 123)⟩,⟨Z498,Z1227,(R u110 Z2356 110),Z3579⟩,⟨Z656,Z1553,(R (R u114 Z2593 114) u122 122),Z3895⟩,⟨Z822,Z1782,Z2849,Z3974⟩⟩,⟨⟨⟨Z284,Z4093,Z284,Z284⟩,(R u85 Z1111 85),(R u100 Z2056 100),Z3317⟩,⟨Z522,(R Z1339 u122 122),(R u110 Z2377 110),Z3665⟩,⟨Z724,Z1584,(R Z2646 u123 123),Z3914⟩,⟨(R Z930 u81 81),(R u100 Z1846 100),(R Z2881 u64 64),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
