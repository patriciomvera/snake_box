import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2647327 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9298154428528259072156) (lf 141838207991812) (lf 141838207991812)) (node (lf 14496743560) (lf 1876149) (lf 14496743560) (lf 14496743560)) (node (lf 16040583343) (lf 3391829) (lf 16040583343) (lf 16040583343)) (node (lf 47834058006599) (lf 139648446742556) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 1122439) (lf 193520556818512) (lf 1122439) (lf 1122439)) (node (lf 990895282651873428) (lf 2089087) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 319511) (lf 3514795) (lf 319511) (lf 319511)) (node (lf 1794255) (lf 126455917625396) (lf 1794255) (lf 1794255))) (node (node (lf 936845489248239752) (lf 130857454854342) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1026919682631049348) (lf 1157564759124410592) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115557187741) (lf 3408249) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709085556881) (lf 138551887888456) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 12147925125) (lf 69826438291503) (lf 12147925125) (lf 12147925125)) (node (lf 163831125229612) (lf 3522845) (lf 163831125229612) (lf 163831125229612)) (node (lf 1144019321196232862) (lf 3539327) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122610110881991) (lf 138553498501216) (lf 122610110881991) (lf 122610110881991)))) (node (node (node (lf 1089541) (lf 69825498701911) (lf 1089541) (lf 1089541)) (node (lf 32437673631771) (lf 17249018073) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953460909) (lf 3539285) (lf 12953460909) (lf 12953460909)) (node (lf 127008023060679) (lf 117658348077086) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 13490004101) (lf 1153045214564942040) (lf 13490004101) (lf 13490004101)) (node (lf 855771350710796430) (lf 140754603065566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 991285) (lf 3391845) (lf 991285) (lf 991285)) (node (lf 7315497029) (lf 109964048269376) (lf 7315497029) (lf 7315497029))) (node (node (lf 10403094675) (lf 1908841) (lf 10403094675) (lf 10403094675)) (node (lf 11745419399) (lf 3252619) (lf 11745419399) (lf 11745419399)) (node (lf 139101174472885) (lf 3187075) (lf 139101174472885) (lf 139101174472885)) (node (lf 6107619411) (lf 125358553464916) (lf 6107619411) (lf 6107619411))) (node (node (lf 1237015) (lf 140203773255855) (lf 1237015) (lf 1237015)) (node (lf 12483674284) (lf 3244331) (lf 12483674284) (lf 12483674284)) (node (lf 141300197744817) (lf 123154966773776) (lf 141300197744817) (lf 141300197744817)) (node (lf 118761685827734) (lf 139653278580836) (lf 118761685827734) (lf 118761685827734)))) (node (node (node (lf 11074117765) (lf 69825364418639) (lf 11074117765) (lf 11074117765)) (node (lf 981871590655615122) (lf 8389615707) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417811) (lf 3490135) (lf 417811) (lf 417811)) (node (lf 127008023044231) (lf 136350046027806) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 24740957921293) (lf 1876069) (lf 24740957921293) (lf 24740957921293)) (node (lf 53328528793617) (lf 140203706269886) (lf 53328528793617) (lf 53328528793617)) (node (lf 12685107355) (lf 3178861) (lf 12685107355) (lf 12685107355)) (node (lf 14966989007) (lf 125357211287616) (lf 14966989007) (lf 14966989007))) (node (node (lf 46731190509573) (lf 16712016103) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879637129) (lf 3416479) (lf 11879637129) (lf 11879637129)) (node (lf 1564735) (lf 3441021) (lf 1564735) (lf 1564735)) (node (lf 1531270608053633044) (lf 139652204838996) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 10671546515) (lf 1007699) (lf 10671546515) (lf 10671546515)) (node (lf 12684992677) (lf 3424567) (lf 12684992677) (lf 12684992677)) (node (lf 140750441922736) (lf 98966515908636) (lf 140750441922736) (lf 140750441922736)) (node (lf 14564384969) (lf 2080894) (lf 14564384969) (lf 14564384969)))) (node (node (node (lf 10134560903) (lf 140202699612375) (lf 10134560903) (lf 10134560903)) (node (lf 10477894764999764770828) (lf 208915598884972) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 33538661720085) (lf 3375457) (lf 33538661720085) (lf 33538661720085)) (node (lf 8560262138234951729288) (lf 109963242962996) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 43432789811215) (lf 61029942616135) (lf 43432789811215) (lf 43432789811215)) (node (lf 12148056197) (lf 141304358772929) (lf 12148056197) (lf 12148056197)) (node (lf 68723570860085) (lf 3391859) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040845519) (lf 116561655005256) (lf 16040845519) (lf 16040845519))) (node (node (lf 12147925139) (lf 68726792429613) (lf 12147925139) (lf 12147925139)) (node (lf 127555161342116) (lf 3178773) (lf 127555161342116) (lf 127555161342116)) (node (lf 140200686117051) (lf 3383707) (lf 140200686117051) (lf 140200686117051)) (node (lf 1540282755446358086) (lf 139652339056726) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 14429642887) (lf 2040037) (lf 14429642887) (lf 14429642887)) (node (lf 12819243183) (lf 3244363) (lf 12819243183) (lf 12819243183)) (node (lf 46734143692805) (lf 123155772080156) (lf 46734143692805) (lf 46734143692805)) (lf 16711885001)))) (node (node (node (node (lf 1106053) (lf 1826911) (lf 1106053) (lf 1106053)) (node (lf 14496727176) (lf 1745077) (lf 14496727176) (lf 14496727176)) (node (lf 8781505959783715618958) (lf 3424597) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 56630687899719) (lf 98966650126366) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 13490004103) (lf 1585320401457250336) (lf 13490004103) (lf 13490004103)) (node (lf 34636831121435) (lf 1720444884832075870) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228276247) (lf 3228003) (lf 4228276247) (lf 4228276247)) (node (lf 14631420108) (lf 1474612) (lf 14631420108) (lf 14631420108))) (node (node (lf 1204243) (lf 130857454854310) (lf 1204243) (lf 1204243)) (node (lf 1368103) (lf 3162371) (lf 1368103) (lf 1368103)) (node (lf 139101174472891) (lf 3424633) (lf 139101174472891) (lf 139101174472891)) (node (lf 5839167571) (lf 139651399532616) (lf 5839167571) (lf 5839167571))) (node (node (lf 14295670933) (lf 1648378493358686254) (lf 14295670933) (lf 14295670933)) (node (lf 1433773) (lf 3408159) (lf 1433773) (lf 1433773)) (node (lf 1581121) (lf 85771570872336) (lf 1581121) (lf 1581121)) (node (lf 122610110881943) (lf 139653010145376) (lf 122610110881943) (lf 122610110881943)))) (node (node (node (lf 10000343173) (lf 53332690001951) (lf 10000343173) (lf 10000343173)) (node (lf 50029859676187) (lf 141303956185305) (lf 50029859676187) (lf 50029859676187)) (node (lf 106114751766673) (lf 3359063) (lf 106114751766673) (lf 106114751766673)) (node (lf 127007083520135) (lf 123155906297886) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 1187977) (lf 1153045214430691536) (lf 1187977) (lf 1187977)) (node (lf 999903581552459918) (lf 140754603065534) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 991297) (lf 3424613) (lf 991297) (lf 991297)) (node (lf 14027432133) (lf 116561118134336) (lf 14027432133) (lf 14027432133))) (node (node (lf 10403111059) (lf 66527500755045) (lf 10403111059) (lf 10403111059)) (node (lf 15503581351) (lf 3293443) (lf 15503581351) (lf 15503581351)) (node (lf 106115557073053) (lf 3375485) (lf 106115557073053) (lf 106115557073053)) (node (lf 1744981) (lf 126458065109076) (lf 1744981) (lf 1744981))) (node (node (lf 5838659603) (lf 131407076245678) (lf 5838659603) (lf 5838659603)) (node (lf 7315365933) (lf 3309867) (lf 7315365933) (lf 7315365933)) (node (lf 141300197728433) (lf 1179664) (lf 141300197728433) (lf 141300197728433)) (node (lf 122060220711062) (lf 1884262) (lf 122060220711062) (lf 122060220711062)))) (node (node (node (lf 11074183301) (lf 69825364418591) (lf 11074183301) (lf 11074183301)) (node (lf 1286173) (lf 8389615675) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 3391835) (lf 1482805) (lf 1482805)) (node (lf 963883583378350214) (lf 138549069316126) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 918828891648401540) (lf 13134568226422340206660) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 53328528777233) (lf 141304359002305) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819325083) (lf 3342703) (lf 12819325083) (lf 12819325083)) (node (lf 14966972615) (lf 1572928) (lf 14966972615) (lf 14966972615))) (node (node (lf 46732801187861) (lf 15638257865) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879620745) (lf 3449251) (lf 11879620745) (lf 11879620745)) (node (lf 8523341871) (lf 3506557) (lf 8523341871) (lf 8523341871)) (node (lf 1531270608053633044) (lf 123159664394326) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 14429642899) (lf 811091) (lf 14429642899) (lf 14429642899)) (node (lf 1433647) (lf 3522871) (lf 1433647) (lf 1433647)) (node (lf 140750441906352) (lf 105563585773596) (lf 140750441906352) (lf 140750441906352)) (node (lf 16711885015) (lf 138555109113976) (lf 16711885015) (lf 16711885015)))) (node (node (node (lf 13355901063) (lf 122609976598687) (lf 13355901063) (lf 13355901063)) (node (lf 10478020867438799962132) (lf 208915598884924) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11363464594523139899412) (lf 3408225) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8560262142083443769480) (lf 116560312827956) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 96217938927759) (lf 13208337187768711561254) (lf 96217938927759) (lf 96217938927759)) (node (lf 15369412773) (lf 141304224751809) (lf 15369412773) (lf 15369412773)) (node (lf 68723570810909) (lf 3424627) (lf 68723570810909) (lf 68723570810909)) (node (lf 53331750395921) (lf 117661166649416) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 10537312389) (lf 1639370194458083372) (lf 10537312389) (lf 10537312389)) (node (lf 127554490237064) (lf 3227925) (lf 127554490237064) (lf 127554490237064)) (node (lf 106115691307167) (lf 3408255) (lf 106115691307167) (lf 106115691307167)) (node (lf 1540282755446358038) (lf 125359358771296) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 14563860617) (lf 2040021) (lf 14563860617) (lf 14563860617)) (node (lf 16040468655) (lf 3293515) (lf 16040468655) (lf 16040468655)) (node (lf 55531042086981) (lf 1277980) (lf 55531042086981) (lf 55531042086981)) (lf 9150593986187843240136)))) (node (node (node (node (lf 1204359) (lf 53332690034775) (lf 1204359) (lf 1204359)) (node (lf 1269787) (lf 2039929) (lf 1269787) (lf 1269787)) (node (lf 12953460911) (lf 3473749) (lf 12953460911) (lf 12953460911)) (node (lf 47833655336967) (lf 109961766567966) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 9731907717) (lf 193520556818464) (lf 9731907717) (lf 9731907717)) (node (lf 86441664369572614550798358) (lf 1720444884831944766) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1396149972701069334) (lf 3309923) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1679437) (lf 138550545711156) (lf 1679437) (lf 1679437))) (node (node (lf 1812111379) (lf 1071984270166769830) (lf 1812111379) (lf 1812111379)) (node (lf 6912598055) (lf 3187075) (lf 6912598055) (lf 6912598055)) (node (lf 106115557138605) (lf 3449251) (lf 106115557138605) (lf 106115557138605)) (node (lf 6107603027) (lf 117661971955796) (lf 6107603027) (lf 6107603027))) (node (node (lf 99516339626117) (lf 140203773452495) (lf 99516339626117) (lf 99516339626117)) (node (lf 1532077) (lf 3440927) (lf 1532077) (lf 1532077)) (node (lf 35738356260897) (lf 86871082516496) (lf 35738356260897) (lf 35738356260897)) (node (lf 122060287959238) (lf 1867876) (lf 122060287959238) (lf 122060287959238)))) (node (node (node (lf 11074084997) (lf 69825498701855) (lf 11074084997) (lf 11074084997)) (node (lf 102815008792731) (lf 140754200363224) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953460881) (lf 3408215) (lf 12953460881) (lf 12953460881)) (node (lf 127008023109831) (lf 125354929586206) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1646729) (lf 6913040483) (lf 1646729) (lf 1646729)) (node (lf 18144022470673) (lf 140754602934462) (lf 18144022470673) (lf 18144022470673)) (node (lf 4228358203) (lf 3457381) (lf 4228358203) (lf 4228358203)) (node (lf 14832738445) (lf 117660629778496) (lf 14832738445) (lf 14832738445))) (node (node (lf 1220629) (lf 57731273498697) (lf 1220629) (lf 1220629)) (node (lf 15503515783) (lf 3326211) (lf 15503515783) (lf 15503515783)) (node (lf 139101174472877) (lf 3391869) (lf 139101174472877) (lf 139101174472877)) (node (lf 186922681647172) (lf 1736788) (lf 186922681647172) (lf 186922681647172))) (node (node (lf 5838725143) (lf 139654017433774) (lf 5838725143) (lf 5838725143)) (node (lf 11879686309) (lf 3326251) (lf 11879686309) (lf 11879686309)) (node (lf 106115624304816) (lf 136349106503696) (lf 106115624304816) (lf 106115624304816)) (node (lf 136904298930391) (lf 2031736) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 13221666949) (lf 123710025195735) (lf 13221666949) (lf 13221666949)) (node (lf 33537051025429) (lf 8523833403) (lf 33537051025429) (lf 33537051025429)) (node (lf 33538661834773) (lf 3490139) (lf 33538661834773) (lf 33538661834773)) (node (lf 1035941177416278150) (lf 139648580960286) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 17043571204103) (lf 13134550210374361710628) (lf 17043571204103) (lf 17043571204103)) (node (lf 1351717) (lf 141304358969569) (lf 1351717) (lf 1351717)) (node (lf 104466222637210) (lf 3482023) (lf 104466222637210) (lf 104466222637210)) (node (lf 16040714439) (lf 138551351017536) (lf 16040714439) (lf 16040714439))) (node (node (lf 10182836931262867980292) (lf 16712016101) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15637815433) (lf 3547567) (lf 15637815433) (lf 15637815433)) (node (lf 8523341855) (lf 3539325) (lf 8523341855) (lf 8523341855)) (node (lf 186922681532436) (lf 1753174) (lf 186922681532436) (lf 186922681532436))) (node (node (lf 10671546503) (lf 1666398938913718322) (lf 10671546503) (lf 10671546503)) (node (lf 7449600047) (lf 3547567) (lf 7449600047) (lf 7449600047)) (node (lf 46734412161093) (lf 116558702215196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101272265) (lf 139654620758136) (lf 15101272265) (lf 15101272265)))) (node (node (node (lf 13356032135) (lf 140202699579551) (lf 13356032135) (lf 13356032135)) (node (lf 10478020867438799912972) (lf 1711436586065690684) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 103915996881045) (lf 3440993) (lf 103915996881045) (lf 103915996881045)) (node (lf 181425459019852) (lf 117659824472116) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 927837190414786694) (lf 128108608413863) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 99517413499013) (lf 141304224555201) (lf 99517413499013) (lf 99517413499013)) (node (lf 68723570745373) (lf 3252619) (lf 68723570745373) (lf 68723570745373)) (node (lf 53331750363153) (lf 123158724870216) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 12147990677) (lf 1957999) (lf 12147990677) (lf 12147990677)) (node (lf 127555161342088) (lf 3391773) (lf 127555161342088) (lf 127555161342088)) (node (lf 140200686117039) (lf 3441023) (lf 140200686117039) (lf 140200686117039)) (node (lf 1540278906820018198) (lf 1835104) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 10067542152) (lf 2039989) (lf 10067542152) (lf 10067542152)) (node (lf 11745419407) (lf 3342667) (lf 11745419407) (lf 11745419407)) (node (lf 1026937276964839556) (lf 136349911810076) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 12765696389844703002650)))) (node (node (node (node (lf 9798992004) (lf 53332690001999) (lf 9798992004) (lf 9798992004)) (node (lf 17044376608787) (lf 25233924200) (lf 17044376608787) (lf 17044376608787)) (node (lf 106114751783057) (lf 3490133) (lf 106114751783057) (lf 106114751783057)) (node (lf 12027736546106405347334) (lf 116558836432926) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 1122437) (lf 193520556703776) (lf 1122437) (lf 1122437)) (node (lf 86441664369572614550765582) (lf 141304358756543) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 532533) (lf 3342691) (lf 532533) (lf 532533)) (node (lf 7315529805) (lf 139650057355316) (lf 7315529805) (lf 7315529805))) (node (node (lf 10134659219) (lf 127558852591782) (lf 10134659219) (lf 10134659219)) (node (lf 6912532487) (lf 3227907) (lf 6912532487) (lf 6912532487)) (node (lf 106115557138589) (lf 3506553) (lf 106115557138589) (lf 106115557138589)) (node (lf 5704933395) (lf 123159530176596) (lf 5704933395) (lf 5704933395))) (node (node (lf 7822230220957683957892) (lf 140203773452463) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532079) (lf 3162411) (lf 1532079) (lf 1532079)) (node (lf 141300197744829) (lf 116557896908816) (lf 141300197744829) (lf 141300197744829)) (node (lf 122060287959190) (lf 138553766936676) (lf 122060287959190) (lf 122060287959190)))) (node (node (node (lf 10000375941) (lf 69825364451415) (lf 10000375941) (lf 10000375941)) (node (lf 102815008776339) (lf 8523849851) (lf 102815008776339) (lf 102815008776339)) (node (lf 434227) (lf 3424599) (lf 434227) (lf 434227)) (node (lf 118211393151111) (lf 1294366) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 15944059559941) (lf 194620404039779) (lf 15944059559941) (lf 15944059559941)) (node (lf 53328528793629) (lf 1153061708313116862) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819341499) (lf 3359079) (lf 12819341499) (lf 12819341499)) (node (lf 7449747535) (lf 123158187999296) (lf 7449747535) (lf 7449747535))) (node (node (lf 46731190509587) (lf 66527500738633) (lf 46731190509587) (lf 46731190509587)) (node (lf 126455515504774) (lf 3350935) (lf 126455515504774) (lf 126455515504774)) (node (lf 9298010295745849426076) (lf 3416479) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 186922681647124) (lf 136353669906516) (lf 186922681647124) (lf 186922681647124))) (node (node (lf 5838659591) (lf 1007715) (lf 5838659591) (lf 5838659591)) (node (lf 12685025453) (lf 3522869) (lf 12685025453) (lf 12685025453)) (node (lf 140750441922748) (lf 86871887822876) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101272279) (lf 2064508) (lf 15101272279) (lf 15101272279)))) (node (node (node (lf 1105927) (lf 140202833862871) (lf 1105927) (lf 1105927)) (node (lf 33537319477269) (lf 2072701) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094074901) (lf 3318163) (lf 4094074901) (lf 4094074901)) (node (lf 1646665) (lf 105565196386356) (lf 1646665) (lf 1646665))) (node (node (lf 25840603766799) (lf 1892455) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148121765) (lf 141304358969537) (lf 12148121765) (lf 12148121765)) (node (lf 1548349) (lf 3359091) (lf 1548349) (lf 1548349)) (node (lf 13893165199) (lf 139650862661696) (lf 13893165199) (lf 13893165199))) (node (node (lf 10537312403) (lf 16712016073) (lf 10537312403) (lf 10537312403)) (node (lf 96768164659336) (lf 3383707) (lf 96768164659336) (lf 96768164659336)) (node (lf 106115691405471) (lf 3359103) (lf 106115691405471) (lf 106115691405471)) (node (lf 1761367) (lf 136353804124246) (lf 1761367) (lf 1761367))) (node (node (lf 14429708439) (lf 2072825) (lf 14429708439) (lf 14429708439)) (node (lf 11879702695) (lf 3227975) (lf 11879702695) (lf 11879702695)) (node (lf 55531042054213) (lf 117658213859356) (lf 55531042054213) (lf 55531042054213)) (lf 16711950553))) (node (node (node (lf 9731907719) (lf 1843297) (lf 9731907719) (lf 9731907719)) (node (lf 846763051944411276) (lf 208915598770236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103366241058964) (lf 3490145) (lf 103366241058964) (lf 103366241058964)) (node (lf 1695949) (lf 123157382692916) (lf 1695949) (lf 1695949))) (node (node (lf 1187857) (lf 131407143297191) (lf 1187857) (lf 1187857)) (node (lf 125906229436549) (lf 141303956119745) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557187765) (lf 3375481) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709085573265) (lf 1638472) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 14295474325) (lf 69826438291535) (lf 14295474325) (lf 14295474325)) (node (lf 127555161325704) (lf 3440925) (lf 127555161325704) (lf 127555161325704)) (node (lf 140200686117023) (lf 3506559) (lf 140200686117023) (lf 140200686117023)) (node (lf 1540282755446259734) (lf 136354475212896) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 14496743572) (lf 2072757) (lf 14496743572) (lf 14496743572)) (node (lf 16040452263) (lf 3375445) (lf 16040452263) (lf 16040452263)) (node (lf 1630279) (lf 138548935098396) (lf 1630279) (lf 1630279)) (lf 9298167940976811344076)))))
set_option maxRecDepth 65536 in
private def p2647327 : Prog := (q (q (q (q (q (q (q (q (w 0x47a1fbc18303b1 0xa92032c0650172 0xfee0aa83f9851e 0x3a21fec1c303b5) (w 0xca20acc15902ba 0xd64185415d869e 0xffe10683fa8653 0xc6c200c34f0699)) (q (w 0x346068816c8807 0xd5a202c1c3039d 0xa941a5840786b2 0x102614782130536) (w 0x102e0388075000d 0x55e0ab815b01d1 0xcfa0adc34f05b9 0xbfa16ec35706b2))) (q (q (w 0x9d2206c30b06b2 0xbfc19bc2d7066e 0x10460af80a8881f 0xd5c209c3590631) (w 0xef40f883d2882b 0x7bc0fa83ba87a7 0x57c15643bb87a6 0x105e12b828c87a7)) (q (w 0xc0220cc2730469 0x107618d841b869e 0xc7a209c4130615 0xa3c151431f8642) (w 0xc0e1a28302883f 0xeba210c2710545 0x3a2211c3a903ea 0x18c1e644258212)))) (q (q (q (w 0xc5c17d40638746 0x109e070819d05d6 0x5c2214c0b7023d 0xb3c176442b82be) (w 0x6ac0cd42ed81c2 0x3b4074419b8332 0xcb419a83048357 0xc84183430583a2)) (q (w 0xcb61a28342860f 0xcba19ac41b0681 0xbac070432f86b2 0x10b619a828685d7) (w 0x10be08480b701bd 0x10c603c8073000d 0x10c6218840b0711 0x1a219c34506a1))) (q (q (w 0x20a02bc05b00ae 0xd14187405b80b6 0xd14178443586ba 0xba419e82c685e3) (w 0xd3414d44378002 0x100c14d443985a2 0x10ee10481d88807 0xb3220ac4150549)) (q (w 0xc8418842cd859e 0xa6c0b283f8859f 0xc641a5835d044a 0xc2c18782d705a6) (w 0x59614781c303b2 0xa32169c28f0531 0xa6a0f0c2a903c2 0x5dc1d443118696))))) (q (q (q (q (w 0x100c112443d8762 0x104e2098224887f 0x5cc0b8814b02ad 0x55c0a0816e8883) (w 0x732221c10901d2 0xc0c1a8444582ee 0x2224c1d5088f 0x10ea163c2c9058e)) (q (w 0xb260e181cf081a 0xa62199c2ed0665 0x32c07441a98352 0xb5616a82ee8897) (w 0x5b2020c10d0081 0x10dc07042ef821a 0x113615b83b2886f 0xba4070444f87e2))) (q (q (w 0xbe617c819c85d3 0xa6a228c13f01d1 0xc041a681cd04e2 0xb0c00042d185a2) (w 0x8240b242c3858a 0xb5c18581dc82cb 0x10ea162c1cf05fe 0x10ea16bc2090826)) (q (w 0x104e1f883018386 0x9dc1f7443b87aa 0xa3c01683c288a7 0x73408b81770536) (w 0x11561a582ff039e 0x11541ac830b0825 0x1a404044138386 0xfc222ac1c303ba)))) (q (q (q (w 0x45c14d8457851e 0xd641a582ff039e 0xa2420984550616 0x15c03f44138386) (w 0x45c1ac831088ab 0xa3c18082c90616 0x9e40bf841307d2 0x9ec1e6845307aa)) (q (w 0xc4613d83cc822f 0x2a407e802b0079 0xd3c1ad82a502a2 0x113c003834d0092) (w 0x1fc09d800b0536 0x11540b1808106f6 0xa6a024c01d0512 0xdcc09d80530892))) (q (q (w 0x1240938279087a 0x12600e828908aa 0x1241478127089d 0xa2403b81e70406) (w 0x15c1b140498622 0x1a4040807f0056 0x894092813b0162 0xd2c18c82f30536)) (q (w 0xd5c1b0835905ea 0x30c10683ff02aa 0xe3c0878289003a 0x1240938457089e) (w 0x114c08b8189031a 0x4ec057843e8093 0x30e19982628153 0x4e407ec1af01ea)))))) (q (q (q (q (q (w 0x88415183f901d6 0xc641ae82990536 0xc3c1ac83450696 0x82414783010616) (w 0x4e60168082822f 0x49c1d9418983f2 0x12602482b7035f 0xe8a131c0270105)) (q (w 0x126024828984fa 0xe72179c14508a1 0x5960bf8165024e 0x594180c127074d) (w 0xedc08b83ac82cb 0x5960bf8165072e 0x5941cd81270755 0x2a4055838682cb))) (q (q (w 0xf441ba8209051e 0x10ea054c39b078a 0xa6c1a6834f061a 0x2ae1f8817f051e) (w 0x50409781310152 0x2a609b81b70366 0x82414780b3087d 0xf441ba8367025f)) (q (w 0x37c01580ab078a 0x3a40a580f101de 0x582054c1370152 0x5cc0b781330886) (w 0xb5a02bc0570142 0xe9c0e182c9012e 0xdda04bc13b073a 0x25c1b88381022e)))) (q (q (q (w 0x2a402b83cd0156 0x6cc0ff82a902ca 0x7e40c9819f0342 0x9f413d828d03e6) (w 0x8f400e817f046e 0x114c14b821f047e 0xa32024c0cb0092 0x64a02bc3e303ee)) (q (w 0x7840fc82a90366 0x12400e8057051a 0xc0202bc23d047e 0xf8c15f83b704fa) (w 0xe7a04bc0570092 0xadc1d7812704fa 0x15c04b82b50092 0x5bc08382f280af))) (q (q (w 0x42c0ac409782e2 0x109a054c16f02e6 0xcaa045c0890116 0x8540f240ab8866) (w 0x5cc076811e8197 0xff420681ce81df 0x5040a580e881e3 0x45e0da826c81d3)) (q (w 0x58612f8261084d 0x5960e181830589 0xa720dbc21307f5 0x16a0e9c1d3088e) (w 0xdc21b41e18052 0x29c0448087006a 0x1fa01ac0ad014a 0x5c2005c0810016))))) (q (q (q (q (w 0x514179815701ee 0x5cc0858156810f 0xec081410b82de 0xbcc0438157020e) (w 0xd0a01dc10b028a 0x21e143829b0866 0xca419f4103851e 0x7fe16e8286820f)) (q (w 0x70c143810703b5 0x8de21a83fc820f 0x73a0ffc1ff07f1 0x6aa11ec287066a) (w 0x8dc0db40f981f2 0x10220d5c06d0426 0xb3400041b782aa 0x274018808a846f))) (q (q (w 0x22c09e80ad0136 0x29c0528039006e 0xc605682df05ca 0x8f201bc06d071d) (w 0xd0414340398386 0x60c116823a8117 0x29609b8102813b 0x53a053c15702e1)) (q (w 0x3c2073c0e301ce 0x1b41c940f18386 0xf040bb83e6827b 0x276126809c829f) (w 0x382000c2cb0001 0xbec0ce40e185ce 0x67617e819c8477 0x7f211ec31303f9)))) (q (q (q (w 0xc8c11741fd862a 0x986193822e84bf 0x9d2117c325045d 0xcec13a42b58672) (w 0x8f61a7823c84eb 0x9d215ac34f0569 0xc840fe4275868a 0xb1617a82e083fb)) (q (w 0xb6a070c34901c1 0xcf417b42c9867a 0x97e19e825e8597 0x8ea000c3170001) (w 0x3b4060423b862e 0x60c1d042cd81b6 0x93c1dc42d78732 0x92c1f542db8792))) (q (q (w 0x47c05a823485bb 0x7540e6804d04e6 0xdfa11ac41b02ba 0x8ca16fc149028e) (w 0x54c17542e1845a 0xb9e147843e85cb 0xec04b810105e5 0x6ec113403b8216)) (q (w 0x8d409b82d08203 0xee01d836a8217 0x5f60cd817d0331 0x66e112841d039d) (w 0xa1a043c271010d 0x6ee112831d065a 0xa8412080570485 0xa4030808280af))))))) (q (q (q (q (q (q (w 0x5640a280ee8053 0x42c04540ef8572 0x9cc0e9408b82ee 0x9c4182410b84de) (w 0x42e085829d0466 0x74e0fb82bf0519 0x76a0fbc04d0071 0x89e11283190652)) (q (w 0xfe4147843906b5 0x9be138843e8467 0x652139c2b707a5 0x6ce0f481e70366) (w 0x20a14ec05900fd 0x89a00cc07f0032 0xab2138c43f04e2 0x12412142ad856e))) (q (q (w 0x93c04542eb8482 0xbd60dc826a8117 0x75217bc4150449 0x4cc07c42fb82ee) (w 0x16a099c17302de 0x2bc113405b804e 0xc0603682fd8416 0x47a05dc0bb023d)) (q (w 0xac03e41338266 0x79400d81e6860b 0xc3e01080808617 0x792189c15702d9) (w 0x1740504315832a 0xc6621681cc862f 0x4d218ec02d0101 0x3ec1364321811e)))) (q (q (q (w 0xc9608284248647 0xc9e147813b0535 0x47a195c42103b5 0x6d40c9432d80c2) (w 0x7d409c41938486 0x1f401681fa8273 0x6c411541fb80fe 0x8ae0a383168363)) (q (w 0x5f20d9c0050365 0x97a00ac199002a 0x3d409682e902c2 0xa641fc82a301d6) (w 0x100415a823d06be 0x1141fe830d059e 0x1160e1811100d6 0x3ac07a812d05d1))) (q (q (w 0xd7c14c83f90546 0x77418682cf0802 0xb24161818500de 0x4b417240f585b2) (w 0xd7c14c83f901d6 0x66618682cf0802 0xd2c14c80eb05d1 0x48c0968153066e)) (q (w 0x15404a81fc8487 0xd7c15a8115033a 0x98412182a506b6 0x6640ec81810306) (w 0x1bc1638001046e 0xcc412d400181ea 0x3ac096815301c2 0x10041af829907f2))))) (q (q (q (q (w 0x41fe830d059e 0x5e40bb81c3008a 0x98419b400182ea 0x60c0358123046e) (w 0x7640ed83f9030a 0x73a022c329080e 0xd2c17f829b0002 0x70c0bb8179008a)) (q (w 0x54c07580c28003 0xa6c0c08183025a 0x7641fc82a30532 0xc1c194840706a6) (w 0x70c00081cd05fe 0x1400180668003 0x106c0d481cc800b 0x1cc14e40458802))) (q (q (w 0x19e07f80d680ab 0x256106820b07b1 0x2541c482090729 0xf9412783be812b) (w 0x84c0aa81fe8187 0x3d6038800681c3 0x4561b280b306dd 0x45405780b106c5)) (q (w 0x48e0de83be822b 0x68a0a9c1b10451 0x66a0ccc1c1037e 0x8dc0ce41a9840a) (w 0x37400680d88363 0x6fe2258244801b 0x706103820505f1 0x14402781750361)))) (q (q (q (w 0x6040e18405039a 0xb2c0c341b1830a 0x824000418785f2 0x11c0414001851e) (w 0xadc15540478102 0x46608c81d483b7 0x2020eac30b0629 0x70c022401f803e)) (q (w 0x7f603782c6808b 0x1062114c1f10639 0x1140ce424382ee 0x93e1078211051e) (w 0xa920bac1750339 0x8ba096c295025a 0x6060c081830476 0x6c20bac1750399))) (q (q (w 0x3bc0b741838522 0x5c407d82f28363 0x3ee15782b90362 0xae41ee40ef81de) (w 0x96414982ec845f 0xbcc14f829b01e6 0x1c05c811f026e 0xe3c0fd807100ea)) (q (w 0x5ec1a0819d0802 0x75c0e58319050e 0xfbc10f82850386 0xe41028207009a) (w 0xe3c0af80fa81e7 0x3cc0fb822f07ba 0x4a41d140f38406 0xf02079c0f301f7)))))) (q (q (q (q (q (w 0xe5a0bdc3e10272 0x10b4222419d8252 0x3ce07983b2840b 0x13409c82050785) (w 0x8161f180390386 0xf72079c0f307e1 0x3be026822f01de 0x5c40b9814502b1)) (q (w 0xbcc0ac816e845f 0x8be11781050212 0x80c07d80ef0071 0x82c10280f30416) (w 0x562077c3b301e6 0x3ce0b781730212 0x3bc07d828107c9 0x81609483a681df))) (q (q (w 0x8ee0ab832502d9 0x96e0ac832502e1 0xacc079814d0286 0x812130c0ef04bf) (w 0x816077826104fe 0x814077827f0339 0x6140ee40ef8256 0xae4117406f80de)) (q (w 0x676140843c830b 0x96a102c27f0769 0x50607981410296 0xc741d4414b8572) (w 0x6d4154425b8846 0xe402681fa836b 0x87c14281d70396 0x3bc130c10700d2)))) (q (q (q (w 0xa5603481068527 0xe4026818503f5 0xa7614281d70396 0xd0420d819d0399) (w 0xa7e14381970386 0x41c034829d04b6 0xe6214ec0ef0526 0x4e414d81d90306)) (q (w 0xcfc02684010652 0xa1c01c842d0682 0xdc407981370386 0x97c0a582b9074a) (w 0x3bc14e8397073e 0xa4411e40ef8526 0xe14222838c81e7 0x4a409580ee8297))) (q (q (w 0x23411d40ef87e2 0xca050c0a1011b 0x27c0b681ad021a 0x23604681570142) (w 0x2860fd840b0715 0xc4c069840b00f9 0x52c08f80b9016e 0x2ec05c80a10272)) (q (w 0x70c0eb81cb023e 0xa1c1a0841b050a 0x3bc1048213014a 0xa1c11a83408297) (w 0x4e413f814f07ce 0x47c05d80b90142 0x84c14281d70396 0x2860a580ef0412))))) (q (q (q (q (w 0xca4037823702e9 0xa1c1a0833f0836 0xb7c0bd8051009e 0x1340a580a10292) (w 0x824108820f0386 0xec201cc03901de 0x13e1d480bb088a 0x146010807500f9)) (q (w 0x70c09c80a5009d 0xa1c1a0841b075e 0x8140fb80ef0412 0x11140c040398072) (w 0x2411b8111056a 0x1a403881dd000e 0x70c037841b00a2 0xb1c0bc81cc809f))) (q (q (w 0x1f401380070086 0x1440e1806f009e 0x11419482f90836 0xa1c1a0833f049e) (w 0xe0c108820f051e 0xe7c09c83990426 0x10e01c80ef0412 0x5bc0b9810902ad)) (q (w 0x13e19280a6808b 0xaf4022814d0286 0xe940fb804280df 0xe7c1cb838300de) (w 0x3bc10482130072 0x47c069816c8073 0x1a403e80a50087 0x3bc0ff810702a2)))) (q (q (q (w 0x55c02140a18072 0x2dc034813d00fa 0x10e13f8107023e 0x284021814907dd) (w 0x8406b40438072 0x7dc02140a18192 0x29613083ae8087 0x29409c829f0751)) (q (w 0x672053c0430072 0x106c12d81d1032e 0xa1c083834100d2 0x87c053804d0386) (w 0x10e01c8043014a 0x75c0e5829503f5 0x35412240a5850a 0x54412e816d01a2))) (q (q (w 0xe0a053c1ff083e 0x1be1d2806f00da 0x40c07740a7814e 0xb5c053813700de) (w 0x101c03e81d902fe 0x41c19f80690652 0x4e41cb81c3050e 0x10c0778039014a)) (q (w 0x36201cc12b03ee 0xe2006c00d0182 0x41407440398252 0x9440c982468087) (w 0x2960fc831c80df 0x51c03284290119 0x23601c83ec80cb 0xe42032c05d00c9)))))))) (q (q (q (q (q (q (q (w 0x62c00a40a78602 0x99c02b40c984a6 0x9f4046405784a2 0xb3406e408d8746) (w 0x3560fc841681a3 0x37c06d80f7019d 0x3a60d5839081b3 0x1102077c2510519)) (q (w 0x74a021c0450086 0xab207bc3dd04a2 0x4140ac81db05ea 0x9dc1f641078212) (w 0xc9406e41098252 0x4f613f83a28223 0x112c08841098212 0x8c0644111805a))) (q (q (w 0x32612981108047 0x6a2088c2b90361 0xb741f241438392 0x53601683be8297) (w 0x7f2044c08905d1 0x86c0ca406b80d6 0xfca0a7c1e703d2 0xfb2074c10901d2)) (q (w 0x3fc13641518252 0x5ca0bac2470482 0xbba07cc16f01f2 0x854185416f82be) (w 0x57412181cc82f3 0x6e40f2415d8836 0x824173417b8482 0x17e02f817c8303)))) (q (q (q (w 0x320bec4030441 0x1e4114400d81c6 0x60e20d82fa81c7 0x5be022816f0581) (w 0x1bc001802101a1 0x9440fc81f304fa 0x1be0e280f28007 0x572068c18d02f5)) (q (w 0xa407d40f382ee 0x52c0238023000e 0x30c01681f50272 0x8c14080fa8047) (w 0x98a011c0390396 0x58407e402d80c2 0x3ee0ff841f0442 0x1a067c0cf01ad))) (q (q (w 0x2040f080470036 0x3b400980c08037 0x5402480dd01b6 0xa6200ac18904ae) (w 0xe8a023c221034e 0xa041d1404985e6 0x36e0a483a28183 0x35206ec1f9077d)) (q (w 0x52076c3bf056e 0x1d406c401584f6 0x46c1ff80b5071e 0xd541a582d5080e) (w 0x1d6087813b064e 0xdec0f0801b00bd 0x624052804d00ea 0x8c412b814d002a))))) (q (q (q (q (w 0xfbc15f83dd0226 0x3b41f880d50576 0xf9200ac3bf01ba 0xa2400a801b84f2) (w 0x17e10e8272802b 0x1a03ac01502a1 0xa6014805501c6 0x8c052c2830799)) (q (w 0xe8c0fa802907aa 0x541f683bf00ea 0x7ec02880f4816b 0x564177836a81ab) (w 0x6ac11383f10162 0xfbc1c780370416 0x35206cc1c30212 0x77206ac11f0172))) (q (q (w 0xbc0e0818700d6 0xca418d80990202 0x106c1038017058a 0x50c003830905fe) (w 0x13403084050336 0x4d4042808f01aa 0x5bc1bd836b0166 0x4fc06c806502ae)) (q (w 0xf940a580c90496 0xefc0a68281085e 0xf740e580750746 0x9240e18109016a) (w 0x541f683d50072 0x5e03a83a3014a 0xefc014c1f10051 0x5e00b80750746)))) (q (q (q (w 0xbe1ec802307a1 0x11c07d80a300dd 0x8340ff812d044a 0xc7c19f8407051e) (w 0x100416980eb068e 0xcb2023c2870682 0x2bc1374065817a 0x9cc1c7406b85fa)) (q (w 0x80c104820b07e2 0x7b415f80ee80df 0x21609383a280eb 0xc9401e81310821) (w 0xdc022842b021a 0xdec02980f100d2 0xf340018141019a 0xbac02b826500de))) (q (q (w 0x9ec13c80ef0746 0xe12882b704fa 0xde13e81af0745 0xf5201ec27d0109) (w 0x41ea40038006 0xfbc00a800307e2 0xdc07b831104ee 0xc8c11f800c8007)) (q (w 0xbac2268175022e 0xf413c828d04fa 0xc12881f301a2 0xdc03a83dc801b) (w 0x1a001c003001a 0xa0c1d1400d80f2 0x55405782f6806f 0x48c1b5403d841a)))))) (q (q (q (q (q (w 0x1be086817280af 0x1d60f281b503a9 0x51c1d14085842e 0x26615b80a8811f) (w 0x40a051c07700fd 0x1741d14047808e 0x29605b83a280bb 0xe8a054c13f0745)) (q (w 0x47c1d140af828a 0x16602c83a28167 0xe8a030c0610745 0x2fc1d140b58172) (w 0x2e608e83a2816f 0x39a04bc0970745 0xec1d140bd8226 0x2ee05d83a28077))) (q (q (w 0xe8a05fc1330745 0x1541d140c98456 0x22e04583a280ab 0xe8a002c1130009) (w 0x6141d140cd8222 0x36611783a281a3 0xe8a016c02d0745 0xa41d140d581aa)) (q (w 0x19603283a28053 0xfd2020c02b0081 0x6206ec3d701d2 0x2ac0854005800a) (w 0x5c1d9401985c2 0x39e08483ee8157 0x67c0d0820102a5 0xca4104832a81d3)))) (q (q (q (w 0x5e40ca40eb880e 0xc0d081ed0196 0x106c08c80f28197 0x3c606082da81df) (w 0x39a079c0b50165 0x7bc13140018002 0xac40f1807c81cf 0x9c08280d701fe)) (q (w 0x2bc0248159016a 0x3de03080f300c2 0x3ee03080db01e5 0x2dc07ec08b07b5) (w 0x37a07fc0610166 0x92405b8027020a 0x124045810307b6 0x3ec1f780ff026e))) (q (q (w 0x7cc1ef80f707c6 0xf541e3802d0776 0xf5403080e7006e 0x7bc02a8006816f) (w 0x39e04780b280ab 0xf5405b805507b9 0x2de03c830e80ab 0x4f406080fd07dd)) (q (w 0xa2407183df077a 0xf5401b8055078e 0x38c0f7830e81c7 0x1561ea805500f2) (w 0x192071c05d01cd 0x11c1e14065815e 0xf41f840e7870a 0x3201ec37b071e))))) (q (q (q (q (w 0x34c09a807d0096 0x2940ac816d064a 0x17404780e301e6 0x5ac03382b0801b) (w 0x3cc0ac81e30092 0x19405a802704c6 0x3640398079000e 0x99c1348194804f)) (q (w 0x6ea025c2b103d6 0x12c101821d022a 0xa4061804902ce 0x1760ac816c8097) (w 0x12c05980a501a6 0x1f4010802b0182 0x9e06c800d004e 0xae10e82190121))) (q (q (w 0x7ac0c7819104d5 0x41409a802b0562 0x7aa015c16d064a 0x5a405280d7003a) (w 0x28200ec159054e 0xac02480b902d6 0x1c03c8021003a 0x364013806100b2)) (q (w 0x304061400d801a 0x15400683d4803b 0xf4422283c2801b 0x9e081808707d2) (w 0xe32015c0e70771 0xf3404583e9008e 0x30402280c30056 0xa1416083250152)))) (q (q (q (w 0x87c01b813d07de 0x9c09b81728057 0x30c14383410836 0xb0401580c1006e) (w 0x4f41f78285043e 0x1541ea800d0052 0x3414483ec801b 0x36c1608096801b)) (q (w 0xa601b83ce804f 0xfd409b812f0019 0x36c1f9808f06fa 0xac013836c8057) (w 0x9e10f80af02ae 0x340eb803701a9 0x30c0cb80aa8057 0xe60b183cd0072))) (q (q (w 0x1160608037001a 0xdb4052810d00b9 0x70c03682270162 0xf7c01583910416) (w 0xa2400680b3019a 0xf7c053837c8057 0xa2401440478386 0xf2015c0450056)) (q (w 0xf61f883dd051e 0x3414480470051 0xa401b80388053 0xca014c0bb001a) (w 0x27c00881ad00de 0x3e405f80e50192 0xa2416040118166 0x4f401480110056))))))) (q (q (q (q (q (q (w 0x3c407083868023 0xa60eb8023005e 0x75c01480dd079d 0xac1448037001a) (w 0x4409c813d07de 0x1c19083248023 0x3cc02881570626 0x4600880b3014a)) (q (w 0x6ac014c037078d 0xae00683e30716 0xbe0eb802301b9 0xdc1e6802307d9) (w 0xba011c00d057e 0x3405480af009e 0xbc01b83cc805f 0x34400880230512))) (q (q (w 0xbe03682708047 0x44057815902e1 0xde405683688067 0xc92023c1150716) (w 0xce00880330152 0x8cc1c083010729 0x1260e181d7012a 0x1241f181b70715)) (q (w 0xfbc047803c8093 0xf6011801101b6 0xee01f803b0066 0x13a013c02707bd) (w 0xfe00880a9015e 0x36c1f781370301 0xbc1ca404b801a 0x340eb80950096)))) (q (q (q (w 0xac06d83ef026e 0x11c01980db07de 0x23c011803b007e 0x124014402b8022) (w 0x36c1f7808f026e 0x341c581550542 0xe2014c0230022 0xadc1ef80370182)) (q (w 0x8c006802907c6 0x1b403540298056 0x1141c8837d0416 0x23c09b800d056e) (w 0x4401580db07de 0xf2a014c03d0052 0x9740bf8239037e 0xca407583fd03be))) (q (q (w 0x40c14d82490696 0x75c01b81fb00d2 0x8c05480af026e 0xfbc1428209051e) (w 0xbe006801101b6 0x14403f802d01e9 0x2d406f402d8052 0xce038807b000e)) (q (w 0xcc182805702f9 0x1440c4802d0516 0xa3c104802f004e 0xfbc09b800d0542) (w 0xac0b5802301b6 0xfc2013c0290022 0x2341e6402f856e 0x5ac01680330492))))) (q (q (q (q (w 0x7ec02880110056 0x340eb80370052 0x9c015802f0046 0x72008c02307ba) (w 0x2341f68017032e 0xa240088063001a 0x4600183ea801b 0xca41fb82030559)) (q (w 0x70c02981cf05fe 0x5e00680ed0022 0x57c13c809d0719 0xcbc03680170242) (w 0x14c0e7816505fe 0x3b400881c3001a 0xadc0a0837a8023 0xfc2008c011002f))) (q (q (w 0x600880150002 0xe3a008c01107e1 0x103a00ec0110356 0xf940298405045a) (w 0x7402181c306f6 0x44147800d021e 0xfac0e98255057e 0x600083dd0006)) (q (w 0xdec18d80530305 0xf9405881410446 0x1d402f8203071e 0x6f41f882b704f2) (w 0xf540f98003001a 0xdac00a81970002 0x5e00b83f08023 0x6cc005801f000d)))) (q (q (q (w 0x33a00ec1f30006 0xfc404c80bd020e 0x1c01280830026 0xa5c001801d00e6) (w 0x24c0028015032e 0x7cc00881cb002e 0x16006800107aa 0x4615f82b707c5)) (q (w 0xc1f8808507b9 0x4400a819703e6 0x1600083d5000a 0xbec1c7804d0145) (w 0xd441ad830307fe 0x5dc147829b05a2 0x204010814e8023 0xe3c02d84310027))) (q (q (w 0x3bc1bd835b07fe 0xfac12680110276 0xf540f98003001a 0x5dc00281970002) (w 0x1dc0094011802a 0x6ca009c1f30006 0x5e0f9800300e6 0x26a00ec1990081)) (q (w 0x31406382c70112 0xb8c09281c702b6 0x2b401a82f104ea 0x96400e836b0062) (w 0x68c00c8203034a 0x134007813b03aa 0x98c034837b01d2 0x1c004800b00b6)))))) (q (q (w 0x32c116824d016e 0xc1ee83eb057e 0xa3c0f982970396 0x340878177002e) (w 0x4c008838f02aa 0x41ea8015032e 0xf34229801b000a 0x4a41f681af04f6)) (w 0x32001c2890003 0x4ac1f640018002 0x80030766 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2647327 : (runProg 5 (evenMask 217) (s2647327,get4 s2647327 0) p2647327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h44 h46 h56 h58 h59 h64 h76 h80 h91 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u84 := (R (R (R Z4030 u20 20) u56 56) u120 120)
  have u27 := (R (R (R Z4061 u56 56) u91 91) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2647327 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2380,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R u122 (R u121 Z2981 121) 122),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R u85 Z1170 85),Z3708,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1770,Z3960,Z1770,Z1770⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R (R (R Z2456 u44 44) u46 46) u64 64),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z720 u80 80),Z3211,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z3763,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u101 Z1895 101),Z4043,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z2641 u113 113) u123 123),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z934 u81 81),(R Z3311 u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1529,Z3859,Z1529,Z1529⟩,⟨Z2052,Z4112,Z2052,Z2052⟩⟩,⟨⟨(R u76 Z499 76),Z2824,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3458,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1605 u91 91),Z3886,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2201,Z4139,Z2201,Z2201⟩⟩⟩,⟨⟨⟨Z35,Z2388,Z35,Z35⟩,⟨Z621,(R u122 Z3090 122),Z621,Z621⟩,⟨(R u84 Z1219 84),Z3715,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1799,Z3971,Z1799,Z1799⟩⟩,⟨⟨(R u76 Z182 76),(R Z2484 u80 80),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z771 u80 80),(R (R Z3258 u123 123) u125 125),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z3776,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u37 Z1911 37),Z4067,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u65 Z437 65),Z2647,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z968 84),Z3322,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1539,Z3866,Z1539,Z1539⟩,⟨(R u57 Z2076 57),Z4116,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨Z512,Z2852,Z512,Z512⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3521,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1641,Z3909,Z1641,Z1641⟩,⟨(R (R Z2220 u105 105) u123 123),Z4147,(R (R Z2220 u105 105) u123 123),(R (R Z2220 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2399,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z666 u69 69),(R u57 Z3111 57),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3722,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1811,Z3978,Z1811,Z1811⟩⟩,⟨⟨Z261,Z2541,Z261,Z261⟩,⟨Z786,(R (R Z3263 u123 123) u125 125),Z786,Z786⟩,⟨(R u85 Z1481 85),Z3810,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z1986 101),Z4071,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z477,(R u84 Z2682 84),Z477,Z477⟩,⟨(R u84 Z1021 84),Z3331,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1553,Z3876,Z1553,Z1553⟩,⟨(R (R Z2141 u44 44) u58 58),Z4123,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨(R u76 Z539 76),(R u57 Z2924 57),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u85 Z1107 85),Z3575,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R Z1657 u80 80) u92 92),Z3944,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u76 Z2258 76),(R (R Z4164 u56 56) u120 120),(R u76 Z2258 76),(R u76 Z2258 76)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2420,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z693 u46 46),(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1305,Z3758,Z1305,Z1305⟩,⟨Z1868,Z4038,Z1868,Z1868⟩⟩,⟨⟨Z309,Z2600,Z309,Z309⟩,⟨(R u84 Z923 84),Z3300,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1507,Z3835,Z1507,Z1507⟩,⟨(R u101 Z1998 101),Z4103,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u76 Z488 76),Z2771,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u84 Z1037 84) u92 92),Z3412,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1583,Z3881,Z1583,Z1583⟩,⟨(R (R Z2191 u44 44) u59 59),Z4132,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨(R u76 Z547 76),(R u122 (R u121 Z2974 121) 122),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u85 Z1157 85),Z3665,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1727,Z3952,Z1727,Z1727⟩,(R u76 Z2269 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2382,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u122 (R u121 Z2982 121) 122),(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1180,Z3710,Z1180,Z1180⟩,⟨Z1773,Z3964,Z1773,Z1773⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z2457 u44 44) u46 46),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z727,(R (R Z3232 u59 59) u64 64),Z727,Z727⟩,⟨(R u27 Z1353 27),Z3769,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z4046 u56 56) u120 120),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z406,(R (R Z2642 u113 113) u123 123),Z406,Z406⟩,⟨Z936,Z3317,Z936,Z936⟩,⟨Z1530,Z3860,Z1530,Z1530⟩,⟨(R u57 Z2067 57),Z4113,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z2829 u53 53) u56 56),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u85 Z1060 85),Z3462,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1606,Z3896,Z1606,Z1606⟩,⟨Z2203,Z4140,Z2203,Z2203⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2389,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z622,Z3095,Z622,Z622⟩,⟨Z1222,Z3716,Z1222,Z1222⟩,⟨Z1801,Z3972,Z1801,Z1801⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z2487 u80 80),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z774 u80 80),(R (R Z3259 u123 123) u125 125),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z3778,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u101 Z1932 101),Z4068,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u65 Z443 65),Z2649,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 Z969 84),Z3325,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1540,Z3873,Z1540,Z1540⟩,⟨Z2117,Z4117,Z2117,Z2117⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z2855 u117 117) u120 120),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u21 Z1085 21),Z3524,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1647,(R (R Z3914 u56 56) u120 120),Z1647,Z1647⟩,⟨(R (R Z2222 u105 105) u123 123),(R (R Z4150 u56 56) u120 120),(R (R Z2222 u105 105) u123 123),(R (R Z2222 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2401,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z671,(R u57 Z3112 57),Z671,Z671⟩,⟨Z1288,Z3735,Z1288,Z1288⟩,⟨(R Z1813 u97 97),Z3979,(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨(R Z296 u69 69),(R Z2562 u58 58),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z792,Z3294,Z792,Z792⟩,⟨(R u85 Z1487 85),Z3825,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z1995 101),(R (R Z4075 u56 56) u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨Z478,(R u84 Z2683 84),Z478,Z478⟩,⟨(R u84 Z1027 84),Z3333,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u27 Z1571 27),Z3878,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2142 u46 46) u58 58),Z4124,(R (R Z2142 u46 46) u58 58),(R (R Z2142 u46 46) u58 58)⟩⟩,⟨⟨(R u76 Z542 76),(R u57 Z2926 57),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1129,Z3579,Z1129,Z1129⟩,⟨(R (R Z1658 u80 80) u92 92),Z3946,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u76 Z2259 76),Z4165,(R u76 Z2259 76),(R u76 Z2259 76)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2426,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z694 u46 46),(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1313 u58 58),Z3759,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z1869,Z4039,Z1869,Z1869⟩⟩,⟨⟨Z334,(R Z2618 u59 59),Z334,Z334⟩,⟨(R u84 Z924 84),Z3303,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1519,Z3837,Z1519,Z1519⟩,⟨Z2026,Z4104,Z2026,Z2026⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z2776 u53 53) u56 56),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R u84 Z1039 84) u92 92),Z3415,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1587,Z3882,Z1587,Z1587⟩,⟨(R (R Z2193 u44 44) u59 59),Z4133,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨(R u76 Z600 76),(R u122 (R u121 Z2975 121) 122),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u85 Z1159 85),Z3668,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1729,(R (R Z3957 u56 56) u120 120),Z1729,Z1729⟩,Z2270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2383,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z618,Z3052,Z618,Z618⟩,⟨(R u84 Z1213 84),Z3712,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1774,Z3969,Z1774,Z1774⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z2458 u44 44) u46 46) u64 64),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z747,(R (R Z3234 u59 59) u64 64),Z747,Z747⟩,⟨(R (R u27 Z1367 27) u59 59),Z3773,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z1905,Z4048,Z1905,Z1905⟩⟩,⟨⟨(R u1 Z411 1),(R Z2643 u113 113),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z954 27),Z3318,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1537,Z3861,Z1537,Z1537⟩,⟨(R u57 Z2070 57),Z4114,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z502,Z2849,Z502,Z502⟩,⟨(R u85 Z1062 85),Z3463,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1609,Z3897,Z1609,Z1609⟩,⟨(R (R Z2217 u105 105) u123 123),(R (R Z4144 u56 56) u120 120),(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2392,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z647,(R (R Z3103 u92 92) u123 123),Z647,Z647⟩,⟨(R u84 Z1225 84),Z3718,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1808,Z3973,Z1808,Z1808⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R u57 Z2490 57),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z779,(R (R Z3260 u123 123) u125 125),Z779,Z779⟩,⟨(R u21 Z1449 21),Z3780,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1940 101),Z4069,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨Z459,Z2650,Z459,Z459⟩,⟨(R u84 Z972 84),Z3327,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1541,Z3874,Z1541,Z1541⟩,⟨(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z4120 u56 56) u120 120),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R Z2138 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z2856 u117 117) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1103 85),Z3525,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R Z1653 u80 80) u92 92),Z3915,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨Z2255,(R (R Z4162 u56 56) u120 120),Z2255,Z2255⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2409,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z677,(R u57 Z3118 57),Z677,Z677⟩,⟨Z1294,Z3739,Z1294,Z1294⟩,⟨(R Z1814 u97 97),Z3980,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨Z305,(R Z2565 u58 58),Z305,Z305⟩,⟨Z883,Z3296,Z883,Z883⟩,⟨(R (R Z1496 u89 89) u125 125),Z3830,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u101 Z1996 101),Z4077,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R Z480 u12 12),(R u84 Z2688 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u84 Z1034 84),Z3339,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u27 Z1572 27),Z3879,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z4129 u56 56) u120 120),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u76 Z543 76),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u21 Z1144 21),Z3620,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1723,Z3950,Z1723,Z1723⟩,⟨(R u76 Z2267 76),Z4166,(R u76 Z2267 76),(R u76 Z2267 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2427,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z697 u46 46),(R (R Z3183 u46 46) u58 58),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1331,Z3760,Z1331,Z1331⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z4040,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R Z349 u69 69),Z2630,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z926,Z3306,Z926,Z926⟩,⟨Z1520,Z3854,Z1520,Z1520⟩,⟨Z2029,Z4105,Z2029,Z2029⟩⟩,⟨⟨(R u76 Z497 76),Z2806,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R u84 Z1040 84) u92 92),Z3452,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1588,Z3883,Z1588,Z1588⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z4137 u56 56) u120 120),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u122 (R u121 Z2976 121) 122),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R u85 Z1167 85),Z3670,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R Z1763 u97 97),Z3958,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R Z2299 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2387,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z619,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z619,Z619⟩,⟨Z1216,Z3713,Z1216,Z1216⟩,⟨(R Z1788 u33 33),Z3970,(R Z1788 u33 33),(R Z1788 u33 33)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z2461 u44 44) u46 46) u64 64),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z749,Z3247,Z749,Z749⟩,⟨(R u28 (R u27 Z1395 27) 28),Z3774,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u37 Z1908 37),Z4049,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2644 u113 113) u123 123),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z956 27),Z3321,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1538,Z3863,Z1538,Z1538⟩,⟨(R u57 Z2074 57),Z4115,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z510,Z2850,Z510,Z510⟩,⟨(R u85 Z1066 85),Z3517,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1636,Z3907,Z1636,Z1636⟩,⟨(R (R Z2219 u105 105) u123 123),Z4146,(R (R Z2219 u105 105) u123 123),(R (R Z2219 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2394,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z656,(R u57 Z3106 57),Z656,Z656⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3719,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1809,(R (R Z3977 u56 56) u120 120),Z1809,Z1809⟩⟩,⟨⟨Z258,(R (R (R Z2511 u17 17) u33 33) u53 53),Z258,Z258⟩,⟨Z781,(R Z3261 u125 125),Z781,Z781⟩,⟨(R u85 Z1475 85),Z3784,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z1961 37),Z4070,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z466,Z2661,Z466,Z466⟩,⟨(R (R Z988 u81 81) u91 91),Z3328,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z1551,Z3875,Z1551,Z1551⟩,⟨(R (R (R Z2140 u44 44) u46 46) u58 58),Z4121,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R Z2140 u44 44) u46 46) u58 58)⟩⟩,⟨⟨(R u27 Z532 27),(R u57 Z2923 57),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u85 Z1104 85),Z3570,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R Z1655 u80 80) u92 92),Z3940,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u76 Z2256 76),(R (R Z4163 u56 56) u120 120),(R u76 Z2256 76),(R u76 Z2256 76)⟩⟩⟩,⟨⟨⟨Z88,Z2414,Z88,Z88⟩,⟨Z683,Z3158,Z683,Z683⟩,⟨(R u28 Z1300 28),Z3756,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z1818,Z4035,Z1818,Z1818⟩⟩,⟨⟨Z308,Z2594,Z308,Z308⟩,⟨(R u84 Z920 84),Z3297,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1500,Z3833,Z1500,Z1500⟩,⟨(R u101 Z1997 101),Z4078,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨(R u76 Z486 76),(R u84 Z2693 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R u84 Z1036 84) u92 92),Z3341,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1582,Z3880,Z1582,Z1582⟩,⟨Z2170,Z4130,Z2170,Z2170⟩⟩,⟨⟨(R u76 Z545 76),(R u122 (R u121 Z2973 121) 122),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u85 Z1156 85),Z3645,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1726,Z3951,Z1726,Z1726⟩,(R u76 Z2268 76)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z2435,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z718 u80 80),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1335 u89 89) u92 92),Z3762,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩,⟨(R u101 Z1889 101),Z4041,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z353,Z2639,Z353,Z353⟩,⟨Z929,Z3309,Z929,Z929⟩,⟨Z1527,Z3858,Z1527,Z1527⟩,⟨Z2046,(R (R Z4110 u56 56) u120 120),Z2046,Z2046⟩⟩,⟨⟨(R u76 Z498 76),Z2823,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R u84 Z1041 84) u92 92),Z3454,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1589,Z3885,Z1589,Z1589⟩,⟨(R (R Z2195 u44 44) u59 59),Z4138,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R u122 (R u121 Z2979 121) 122),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R u85 Z1168 85),Z3707,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1765,Z3959,Z1765,Z1765⟩,Z2376⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2647327 ok2647327)
