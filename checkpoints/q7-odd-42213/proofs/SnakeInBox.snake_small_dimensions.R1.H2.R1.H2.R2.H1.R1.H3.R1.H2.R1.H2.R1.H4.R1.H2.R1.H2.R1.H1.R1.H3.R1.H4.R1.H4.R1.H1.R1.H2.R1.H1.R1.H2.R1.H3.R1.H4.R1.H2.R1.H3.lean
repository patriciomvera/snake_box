import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (lf 57349) (lf 125908377247941) (lf 2056315) (lf 57349)) (node (lf 1543675923) (lf 1712209) (lf 98965710602256) (lf 1543675923)) (node (lf 6509830173) (lf 68725718556701) (lf 15302295604) (lf 6509830173)) (node (lf 12550824083) (lf 9076870067985174806694) (lf 1925350) (lf 12550824083))) (node (node (lf 11074084997) (lf 127007486173319) (lf 1153060609606910172) (lf 11074084997)) (node (lf 14295408787) (lf 6107619411) (lf 13423050780) (lf 14295408787)) (node (lf 125905424130181) (lf 121510330736797) (lf 139650191573046) (lf 125905424130181)) (node (lf 1482921) (lf 140203773452463) (lf 1482921) (lf 1482921))) (node (node (lf 11208417415) (lf 12175328519692063703106) (lf 141304359002337) (lf 11208417415)) (node (lf 12282159239) (lf 1098995421161226388) (lf 1597603) (lf 12282159239)) (node (lf 1433773) (lf 8523604055) (lf 17046683715) (lf 1433773)) (node (lf 1564735) (lf 2023635) (lf 1564735) (lf 1564735))) (node (node (lf 86321394720901) (lf 15906480325) (lf 3227975) (lf 86321394720901)) (node (lf 981886983818403986) (lf 14967087323) (lf 14228455508) (lf 981886983818403986)) (node (lf 12819226791) (lf 1153045214564843680) (lf 138552693194836) (lf 12819226791)) (node (lf 4161142816) (lf 16980549813) (lf 4161142816) (lf 4161142816)))) (node (node (node (lf 1106053) (lf 7822338331541218279556) (lf 114248139091603012690067514) (lf 1106053)) (node (lf 10403111059) (lf 123709085573321) (lf 13422952464) (lf 10403111059)) (node (lf 123705863938193) (lf 139103322218715) (lf 138550545711156) (lf 123705863938193)) (node (lf 1098977826827436180) (lf 1958123) (lf 16913358972) (lf 1098977826827436180))) (node (node (lf 11074183301) (lf 8486466157489704943750) (lf 572024230805094494) (lf 11074183301)) (node (lf 12147990677) (lf 14698602707) (lf 15436316700) (lf 12147990677)) (node (lf 1368103) (lf 9298167940976811344028) (lf 14228676692) (lf 1368103)) (node (lf 12550824091) (lf 974931) (lf 12550824091) (lf 12550824091))) (node (node (lf 11342520455) (lf 1695939) (lf 3162371) (lf 11342520455)) (node (lf 963870385950048390) (lf 531476438915366982) (lf 15033720928) (lf 963870385950048390)) (node (lf 1532067) (lf 140202833862871) (lf 15034024032) (lf 1532067)) (node (lf 516151) (lf 2056371) (lf 516151) (lf 516151))) (node (node (lf 918828892453707908) (lf 8707854109071898083468) (lf 3260747) (lf 918828892453707908)) (node (lf 88521223397517) (lf 14967070875) (lf 1884328) (lf 88521223397517)) (node (lf 16040452239) (lf 130307497435301) (lf 15436791894) (lf 16040452239)) (node (lf 680003) (lf 2023543) (lf 680003) (lf 680003)))) (node (node (node (lf 1204359) (lf 118211393167559) (lf 17114816731) (lf 1204359)) (node (lf 7748434236364146507923) (lf 114912724066449) (lf 9664552976) (lf 7748434236364146507923)) (node (lf 1351843) (lf 139103053766813) (lf 13423263798) (lf 1351843)) (node (lf 531458844581576726) (lf 139104127590605) (lf 531458844581576726) (lf 531458844581576726))) (node (node (lf 2617434119) (lf 114362699792580) (lf 572022031244836926) (lf 2617434119)) (node (lf 14295670933) (lf 1744981) (lf 139648446742556) (lf 14295670933)) (node (lf 127004935774343) (lf 69825498701915) (lf 15033983072) (lf 127004935774343)) (node (lf 483357) (lf 679987) (lf 483357) (lf 483357))) (node (node (lf 110510650499205) (lf 5436448837) (lf 3211535) (lf 110510650499205)) (node (lf 1319061) (lf 118211661586583) (lf 1925283) (lf 1319061)) (node (lf 15906218149) (lf 1843297) (lf 1925320) (lf 15906218149)) (node (lf 1040447) (lf 9224480056518695862450) (lf 1040447) (lf 1040447))) (node (node (lf 113261375774854) (lf 14027448519) (lf 3293533) (lf 113261375774854)) (node (lf 990878240020267148) (lf 1810525) (lf 17047027838) (lf 990878240020267148)) (node (lf 401425) (lf 1099004218327990436) (lf 139652339056726) (lf 401425)) (node (lf 1728707) (lf 8523800663) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1597587) (lf 118210990497927) (lf 563017031416119388) (lf 1597587)) (node (lf 46732801122309) (lf 941365585509941392) (lf 98966515908636) (lf 46732801122309)) (node (lf 1351717) (lf 139103322218701) (lf 15302311990) (lf 1351717)) (node (lf 105015642742935) (lf 1135037413930401964) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 11208302727) (lf 114362699776136) (lf 9445881521099733975230) (lf 11208302727)) (node (lf 117110136283269) (lf 522468140014665748) (lf 12214255651) (lf 117110136283269)) (node (lf 11879653541) (lf 6510338127) (lf 876611) (lf 11879653541)) (node (lf 1024053) (lf 2007267) (lf 1024053) (lf 1024053))) (node (node (lf 11342585993) (lf 14027432133) (lf 3195179) (lf 11342585993)) (node (lf 120409073885339) (lf 1108007568553951382) (lf 12215189558) (lf 120409073885339)) (node (lf 3288719375) (lf 53332488618016) (lf 123159530176596) (lf 3288719375)) (node (lf 140200551833775) (lf 8389566549) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 7674638247921714299016) (lf 16040714439) (lf 3219847) (lf 7674638247921714299016)) (node (lf 270365) (lf 68725987057749) (lf 13423247412) (lf 270365)) (node (lf 3691421747) (lf 1108016365720846502) (lf 138553498501216) (lf 3691421747)) (node (lf 125907840344261) (lf 17114783959) (lf 125907840344261) (lf 125907840344261))))) (node (node (node (node (lf 155655) (lf 125907840311429) (lf 8523849851) (lf 155655)) (node (lf 10134659219) (lf 6510223439) (lf 100065222246416) (lf 10134659219)) (node (lf 6509830161) (lf 105181121531399715726917660) (lf 15436513332) (lf 6509830161)) (node (lf 6863008549520194945170) (lf 909419) (lf 16913318012) (lf 6863008549520194945170))) (node (node (lf 13221568645) (lf 127008023044231) (lf 1139548161054703836) (lf 13221568645)) (node (lf 99516339626131) (lf 14430150867) (lf 116558702215196) (lf 99516339626131)) (node (lf 125906229502117) (lf 139103053717661) (lf 1638467) (lf 125906229502117)) (node (lf 12215287976) (lf 1076488969238724782) (lf 12215287976) (lf 12215287976))) (node (node (lf 13355901063) (lf 1695949) (lf 17249059068) (lf 13355901063)) (node (lf 14429642887) (lf 9003002017000365523092) (lf 1638563) (lf 14429642887)) (node (lf 1532077) (lf 123710025195735) (lf 17047249022) (lf 1532077)) (node (lf 516155) (lf 2023603) (lf 516155) (lf 516155))) (node (node (lf 112710479126669) (lf 13758931085) (lf 3293511) (lf 112710479126669)) (node (lf 119859250946194) (lf 16846135515) (lf 14362673238) (lf 119859250946194)) (node (lf 16040452263) (lf 1153045214430625952) (lf 139652204838996) (lf 16040452263)) (node (lf 1597507) (lf 16443547861) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1204357) (lf 8412634141899923931268) (lf 17114833147) (lf 1204357)) (node (lf 12013723795) (lf 114912858284177) (lf 116557896908816) (lf 12013723795)) (node (lf 15100813457) (lf 123709890977949) (lf 139650057355316) (lf 15100813457)) (node (lf 1499191) (lf 1925347) (lf 17046683755) (lf 1499191))) (node (node (lf 13221666949) (lf 114912455614661) (lf 572024230805094462) (lf 13221666949)) (node (lf 14295474325) (lf 14430134419) (lf 10469859356) (lf 14295474325)) (node (lf 1324083581831888902) (lf 9298167940976811278492) (lf 14362001475) (lf 1324083581831888902)) (node (lf 16845856923) (lf 974899) (lf 16845856923) (lf 16845856923))) (node (node (lf 13490004103) (lf 1794255) (lf 3187075) (lf 13490004103)) (node (lf 1237141) (lf 531476438915366934) (lf 1867939) (lf 1237141)) (node (lf 1925307) (lf 140202833862863) (lf 1867976) (lf 1925307)) (node (lf 8523341879) (lf 1859795) (lf 8523341879) (lf 8523341879))) (node (node (lf 1171471) (lf 5436465223) (lf 3293515) (lf 1171471)) (node (lf 86322065875085) (lf 14698569883) (lf 1376363) (lf 86322065875085)) (node (lf 1450033) (lf 1099008066820260036) (lf 14362173526) (lf 1450033)) (node (lf 811075) (lf 1040503) (lf 811075) (lf 811075)))) (node (node (node (lf 1335431) (lf 127007486189767) (lf 17114816699) (lf 1335431)) (node (lf 1220629) (lf 123709085556881) (lf 138548129792016) (lf 1220629)) (node (lf 1368227) (lf 123709890928845) (lf 116560447045686) (lf 1368227)) (node (lf 531454995955236886) (lf 139104127590573) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 4764917767) (lf 936859236700815496) (lf 141304358887647) (lf 4764917767)) (node (lf 99516339626117) (lf 522468140014780484) (lf 1376291) (lf 99516339626117)) (node (lf 127005875364007) (lf 6510338139) (lf 1867843) (lf 127005875364007)) (node (lf 1024059) (lf 4501537042519412064306) (lf 1024059) (lf 1024059))) (node (node (lf 11342520453) (lf 6241787981) (lf 3178773) (lf 11342520453)) (node (lf 87970997764232) (lf 122609976533143) (lf 16912769148) (lf 87970997764232)) (node (lf 15906218125) (lf 53332622934096) (lf 16913072252) (lf 15906218125)) (node (lf 8523341883) (lf 1024117) (lf 8523341883) (lf 8523341883))) (node (node (lf 44533509398543) (lf 14966989007) (lf 3318163) (lf 44533509398543)) (node (lf 990879889489035404) (lf 53332555817045) (lf 100067638165556) (lf 990879889489035404)) (node (lf 97318524493969) (lf 9003074083391570215076) (lf 15302656096) (lf 97318524493969)) (node (lf 1859779) (lf 8523800631) (lf 1859779) (lf 1859779)))) (node (node (node (lf 873787397950718084) (lf 127007083520135) (lf 141304224653533) (lf 873787397950718084)) (node (lf 10182836931262867980292) (lf 1008921229322190992) (lf 100066027552796) (lf 10182836931262867980292)) (node (lf 99517413531813) (lf 123709890863261) (lf 15436529718) (lf 99517413531813)) (node (lf 9076653868811560468630) (lf 1957999) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 13355786375) (lf 647235) (lf 9445881521099197104318) (lf 13355786375)) (node (lf 1237015) (lf 1098999269653364932) (lf 12215148598) (lf 1237015)) (node (lf 11342749833) (lf 8523620447) (lf 1925187) (lf 11342749833)) (node (lf 1024045) (lf 2007251) (lf 1024045) (lf 1024045))) (node (node (lf 13490069641) (lf 14832771277) (lf 3260715) (lf 13490069641)) (node (lf 120409073868947) (lf 1108003719927611542) (lf 1376323) (lf 120409073868947)) (node (lf 7449485359) (lf 1153045214564942032) (lf 15436775508) (lf 7449485359)) (node (lf 105015844192430) (lf 7852433461) (lf 105015844192430) (lf 105015844192430))) (node (node (lf 7674638256168252850316) (lf 13893165199) (lf 3277179) (lf 7674638256168252850316)) (node (lf 270353) (lf 53332555767837) (lf 116560312827956) (lf 270353)) (node (lf 12550840499) (lf 1071983720075411622) (lf 139653010145376) (lf 12550840499)) (node (lf 125908377215173) (lf 16577781975) (lf 125908377215173) (lf 125908377215173))))) (node (node (node (node (lf 548871) (lf 125908377182341) (lf 8523833435) (lf 548871)) (node (lf 10403094675) (lf 6510223437) (lf 9664225296) (lf 10403094675)) (node (lf 10805813393) (lf 105181121517887267174711324) (lf 12080472116) (lf 10805813393)) (node (lf 1482805) (lf 1007723) (lf 17047535742) (lf 1482805))) (node (node (lf 11074117765) (lf 7896134315035445444742) (lf 1153060609204256988) (lf 11074117765)) (node (lf 117110136283283) (lf 14698586323) (lf 117658213859356) (lf 117110136283283)) (node (lf 125906229436549) (lf 139103053652125) (lf 1638595) (lf 125906229436549)) (node (lf 12819325107) (lf 1144045712696787118) (lf 12819325107) (lf 12819325107))) (node (node (lf 13356032135) (lf 1679555) (lf 17249059040) (lf 13356032135)) (node (lf 14429905047) (lf 1098999269653250196) (lf 14228414548) (lf 14429905047)) (node (lf 1532079) (lf 140202833862875) (lf 14228717652) (lf 1532079)) (node (lf 8523341883) (lf 2056419) (lf 8523341883) (lf 8523341883))) (node (node (lf 112710479093893) (lf 15906611405) (lf 3342663) (lf 112710479093893)) (node (lf 1286173) (lf 14832853147) (lf 15033761888) (lf 1286173)) (node (lf 12819226767) (lf 15504023779) (lf 123159664394326) (lf 12819226767)) (node (lf 565315) (lf 16443547829) (lf 565315) (lf 565315)))) (node (node (node (lf 1335429) (lf 1630279) (lf 16980599003) (lf 1335429)) (node (lf 12013756563) (lf 123709085573265) (lf 123154966773776) (lf 12013756563)) (node (lf 319523) (lf 139103053766869) (lf 12214362166) (lf 319523)) (node (lf 279253416822489110) (lf 2056427) (lf 279253416822489110) (lf 279253416822489110))) (node (node (lf 13221798021) (lf 110514274869385) (lf 572024230804963390) (lf 13221798021)) (node (lf 12147925125) (lf 14698569875) (lf 15771861020) (lf 12147925125)) (node (lf 127005338443943) (lf 9298167940976408625308) (lf 14362894422) (lf 127005338443943)) (node (lf 1126004372998078618) (lf 1007699) (lf 1126004372998078618) (lf 1126004372998078618))) (node (node (lf 9731907717) (lf 1794243) (lf 3326211) (lf 9731907717)) (node (lf 1319063) (lf 531472590289027094) (lf 1884323) (lf 1319063)) (node (lf 1053944579064430754) (lf 140202699612375) (lf 1884360) (lf 1053944579064430754)) (node (lf 516143) (lf 1859763) (lf 516143) (lf 516143))) (node (node (lf 9961593105863934074886) (lf 7449747535) (lf 3342667) (lf 9961593105863934074886)) (node (lf 720662262378037388) (lf 16846119067) (lf 1925288) (lf 720662262378037388)) (node (lf 3288719377) (lf 1099008066820260004) (lf 15772336214) (lf 3288719377)) (node (lf 1614019) (lf 974935) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1597575) (lf 113812943986823) (lf 16846119099) (lf 1597575)) (node (lf 46732801122323) (lf 123709085524113) (lf 10940022812) (lf 46732801122323)) (node (lf 1466531) (lf 139103322218709) (lf 117659958689846) (lf 1466531)) (node (lf 531458844581478422) (lf 130307497500845) (lf 531458844581478422) (lf 531458844581478422))) (node (node (lf 9597689991) (lf 110514207752328) (lf 141304358887615) (lf 9597689991)) (node (lf 117108525670533) (lf 522468140014780436) (lf 1376419) (lf 117108525670533)) (node (lf 127005875298439) (lf 69825498701911) (lf 1867971) (lf 127005875298439)) (node (lf 434221) (lf 2023669) (lf 434221) (lf 434221))) (node (node (lf 13490004101) (lf 7315529805) (lf 3227925) (lf 13490004101)) (node (lf 1269787) (lf 1108007568553951430) (lf 17046986878) (lf 1269787)) (node (lf 3288719399) (lf 53332622934048) (lf 17047289982) (lf 3288719399)) (node (lf 8523341879) (lf 958549) (lf 8523341879) (lf 8523341879))) (node (node (lf 6493974569610265067656) (lf 16040730831) (lf 3285391) (lf 6493974569610265067656)) (node (lf 423372451980984334) (lf 68725718605909) (lf 12080144436) (lf 423372451980984334)) (node (lf 97318390276241) (lf 1099008066820014244) (lf 15436873824) (lf 97318390276241)) (node (lf 1613893) (lf 7986667575) (lf 1613893) (lf 1613893)))) (node (node (node (lf 4630683653) (lf 127008023109831) (lf 1153060609606975724) (lf 4630683653)) (node (lf 10537312403) (lf 1728595) (lf 10469531676) (lf 10537312403)) (node (lf 125905692598437) (lf 139103322218653) (lf 12214689846) (lf 125905692598437)) (node (lf 1499317) (lf 8523735119) (lf 1499317) (lf 1499317))) (node (node (lf 10134610055) (lf 745551) (lf 9445881518900173848766) (lf 10134610055)) (node (lf 5838921751) (lf 990909030104334484) (lf 548899) (lf 5838921751)) (node (lf 792726454291169416) (lf 69825364451415) (lf 16912449603) (lf 792726454291169416)) (node (lf 1024029) (lf 2056439) (lf 1024029) (lf 1024029))) (node (node (lf 110512261177481) (lf 15906513101) (lf 3309867) (lf 110512261177481)) (node (lf 102265051635858) (lf 1108007568553853078) (lf 1597608) (lf 102265051635858)) (node (lf 7449468967) (lf 1013431976714698912) (lf 14227955796) (lf 7449468967)) (node (lf 139650796044470) (lf 16980549861) (lf 139650796044470) (lf 139650796044470))) (node (node (lf 7674638256168252850312) (lf 16040845519) (lf 85771570872336) (lf 7674638256168252850312)) (node (lf 6509830161) (lf 68725987057693) (lf 117659824472116) (lf 6509830161)) (node (lf 12148170899) (lf 1108012517094375590) (lf 1884388) (lf 12148170899)) (node (lf 117111478853765) (lf 16577781943) (lf 117111478853765) (lf 117111478853765))))) (node (node (node (node (lf 9518817198302440767492) (lf 8412670172896167502018) (lf 8523833403) (lf 9518817198302440767492)) (node (lf 12013707411) (lf 6510223377) (lf 13087408144) (lf 12013707411)) (node (lf 15100813469) (lf 123709890978005) (lf 15772057652) (lf 15100813469)) (node (lf 522446697188851732) (lf 1941739) (lf 16912449643) (lf 522446697188851732))) (node (node (lf 13221601413) (lf 8486430125394151096454) (lf 2089087) (lf 13221601413)) (node (lf 10537312389) (lf 14295916691) (lf 123155772080156) (lf 10537312389)) (node (lf 6641602578041397330052) (lf 9298167940976811344076) (lf 14227767363) (lf 6641602578041397330052)) (node (lf 12819325083) (lf 1007735) (lf 12819325083) (lf 12819325083))) (node (node (lf 7305658333200028598407) (lf 1794253) (lf 17249042656) (lf 7305658333200028598407)) (node (lf 118209782145171) (lf 1761367) (lf 14362632278) (lf 118209782145171)) (node (lf 1925295) (lf 123710025162959) (lf 14362935382) (lf 1925295)) (node (lf 4228309039) (lf 2056403) (lf 4228309039) (lf 4228309039))) (node (node (lf 918828891648401540) (lf 15906480269) (lf 3244363) (lf 918828891648401540)) (node (lf 88521223397525) (lf 16846151899) (lf 1867944) (lf 88521223397525)) (node (lf 16040583343) (lf 8634112179769926238370) (lf 15302574166) (lf 16040583343)) (node (lf 581699) (lf 16443416757) (lf 581699) (lf 581699)))) (node (node (node (lf 1597573) (lf 1468216364241534982) (lf 16980598971) (lf 1597573)) (node (lf 14161240211) (lf 123709085556937) (lf 15436218384) (lf 14161240211)) (node (lf 417827) (lf 121510733455517) (lf 13087719478) (lf 417827)) (node (lf 531458844581576742) (lf 1941613) (lf 531458844581576742) (lf 531458844581576742))) (node (node (lf 7231862348606289805445) (lf 114912455614601) (lf 572024230268092478) (lf 7231862348606289805445)) (node (lf 14295408773) (lf 8043744303020015894674) (lf 138548935098396) (lf 14295408773)) (node (lf 127005875314855) (lf 1826911) (lf 15033172035) (lf 127005875314855)) (node (lf 483381) (lf 1007667) (lf 483381) (lf 483381))) (node (node (lf 92918464454789) (lf 1053962173398220994) (lf 3350935) (lf 92918464454789)) (node (lf 1237129) (lf 4353854987594686316566) (lf 1335403) (lf 1237129)) (node (lf 401453) (lf 140202699579599) (lf 1638507) (lf 401453)) (node (lf 8523341871) (lf 1728691) (lf 8523341871) (lf 8523341871))) (node (node (lf 113809185431687) (lf 6375989319) (lf 3277149) (lf 113809185431687)) (node (lf 990879889489084564) (lf 9224371956933029675162) (lf 16912810108) (lf 990879889489084564)) (node (lf 401455) (lf 1062975421309026468) (lf 138552827412566) (lf 401455)) (node (lf 1630403) (lf 974903) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1335443) (lf 127008023060679) (lf 2072701) (lf 1335443)) (node (lf 46732801187861) (lf 1008921229322191048) (lf 11275567132) (lf 46732801187861)) (node (lf 1859747) (lf 123709890928797) (lf 123157516910646) (lf 1859747)) (node (lf 100617327796375) (lf 1067481769849749676) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 10134560903) (lf 114362699792520) (lf 9445881521099734106334) (lf 10134560903)) (node (lf 117110136348821) (lf 522464291522641940) (lf 12080930868) (lf 117110136348821)) (node (lf 6715398561535624495238) (lf 6510338135) (lf 1884355) (lf 6715398561535624495238)) (node (lf 434205) (lf 2056437) (lf 434205) (lf 434205))) (node (node (lf 110512261111941) (lf 6241755205) (lf 3211559) (lf 110512261111941)) (node (lf 120407060603027) (lf 999917328870719638) (lf 12080971828) (lf 120407060603027)) (node (lf 4228259887) (lf 53332622835744) (lf 117661971955796) (lf 4228259887)) (node (lf 140200551866551) (lf 958517) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 7674566190327676371080) (lf 14966972615) (lf 3252619) (lf 7674566190327676371080)) (node (lf 1318945) (lf 53332555767885) (lf 13087703092) (lf 1318945)) (node (lf 1466419) (lf 1108016365720846534) (lf 15772418144) (lf 1466419)) (node (lf 117111747322053) (lf 17114783975) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 10000343173) (lf 118211393151111) (lf 1153060609606975708) (lf 10000343173)) (node (lf 12147925139) (lf 5839167571) (lf 13087506460) (lf 12147925139)) (node (lf 125906229469349) (lf 139103053717709) (lf 138550679928886) (lf 125906229469349)) (node (lf 1499305) (lf 140203773452495) (lf 1499305) (lf 1499305))) (node (node (lf 13355835527) (lf 745539) (lf 9408965512754617893054) (lf 13355835527)) (node (lf 14429642899) (lf 1098999269653364884) (lf 1335363) (lf 14429642899)) (node (lf 10994736881380318609442) (lf 69825364418639) (lf 16913031292) (lf 10994736881380318609442)) (node (lf 8389042205) (lf 2023651) (lf 8389042205) (lf 8389042205))) (node (node (lf 13490266249) (lf 14832738501) (lf 3326251) (lf 13490266249)) (node (lf 119857237680274) (lf 9076798001593970114710) (lf 1638568) (lf 119857237680274)) (node (lf 16040468655) (lf 1153045214564941984) (lf 15772319828) (lf 16040468655)) (node (lf 139650796011694) (lf 16980549845) (lf 139650796011694) (lf 139650796011694))) (node (node (lf 7674638256168252833928) (lf 16040714383) (lf 10939924496) (lf 7674638256168252833928)) (node (lf 794657) (lf 68725718556749) (lf 123157382692916) (lf 794657)) (node (lf 12550856883) (lf 1108016365720617126) (lf 1925348) (lf 12550856883)) (node (lf 125907571875973) (lf 16577650871) (lf 125907571875973) (lf 125907571875973))))))
set_option maxRecDepth 65536 in
private def p2506472 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b2204c3850811 0xfcc0ea858d8806 0x164614f82ca8b1f 0x164e20c83ad0565) (w 0xea61d483ad0859 0x1082033c26300cd 0xb52210c425076e 0x163a212c3f9069e)) (q (w 0xee41ba45958676 0xf1c21b436f86de 0x21406e43758782 0xebc0c840e781ce) (w 0xec416543b9885a 0xeec15e43b18756 0x5e40c842bd858a 0xad22cbc0bd058b))) (q (q (w 0xfe416c4599853e 0x167605e82cc8b37 0xb722cfc29f07ea 0x84416bc2d70782) (w 0x7f416042dd868e 0x2c415f45a18172 0x1696205841e8b47 0xdf22d3c219008d)) (q (w 0x85c16d45a9842e 0x16b620184288b57 0xae22d7c179030d 0x7dc15d42b987aa) (w 0x168e1f385a28b63 0x46c08f857f0299 0x86416b411b8222 0x169622085a48b67)))) (q (q (q (w 0x16ba2dac3eb0855 0x7dc15e45af87ae 0xf841ef84fa8b6f 0x1174239846a8b73) (w 0x6a2ddc13f0482 0x113c22f45bd8432 0xa8c15f445f827e 0x170614f82b68b7f)) (q (w 0xafa2e1c3e1083d 0x171e19185c587be 0x172626b819f09e5 0x17240d0819d09b1) (w 0x125c0cf849a8b93 0x8d412c82368b97 0x13ac0cf851c8b9b 0x75e0eb814c8b9f))) (q (q (w 0x17022dec1ef0b79 0xd0c2d945c187aa 0x174608380d28b67 0xbba202c4050859) (w 0x117409f45d3881a 0xf7c18a85a488bb 0xab406b82ee8bab 0xea61d482ca8baf)) (q (w 0x176610e82130a8d 0x16da2edc2e307a1 0x81416045dd8642 0xfcc0e5818e8bbf) (w 0x178e0fd83708bc3 0x78220ac41507a1 0x102c21b45e583a2 0xdc40a883988bcf))))) (q (q (q (q (w 0xcd416445e986d6 0xe441b545eb87e2 0x17be1c8836c8bdb 0x17c60c0840f07a1) (w 0xfcc2f9c179031d 0x1136227844c8beb 0x1062227c17f07a1 0x72c2fa44198806)) (q (w 0x17de20683d08beb 0x17e614f83f50591 0xd5a2cbc3f50b2d 0x4b40a645fb850e) (w 0x17f60c083d0825b 0xdb2233c4670481 0xaac2f845ff872a 0x60e04681828be3))) (q (q (w 0x3ca244c2870911 0xe4c1b6460180c2 0xebe1d7842c8c07 0x11262258449000d) (w 0xaca225c2ad07a1 0x7240ca460583ea 0xeac0c643f587ea 0x5e40c9418d832a)) (q (w 0x181e1028370832b 0x1662304c2050579 0x1da1edc3db05f6 0x25c1ed4077809a) (w 0x166619182be87b7 0xb62305c1c90be5 0x6a41e8460d8546 0x18403b460f8356)))) (q (q (q (w 0xdc4130836c80ef 0xd040e8842c8c23 0x185618082b48c27 0xb5230bc34705a9) (w 0xb6a30cc2a90686 0xffc063861b8556 0x187e13c83a48c3b 0x163a310c36506f1)) (q (w 0xe6c1bb46238682 0xa7c1e982b48c4b 0x10409b46278602 0xdf20b0c1610332) (w 0xf5430a41998076 0x18a61f685908c2b 0x18a2315c0b10581 0xfdc1be462d8682))) (q (q (w 0xf9c151862a8c5f 0x18ce12e83628c63 0xb5a003c44d000d 0xd2416b444d8686) (w 0xfc61f886128c6b 0x8da0ebc1d903ad 0xd242cd41d98436 0x9601280f28c27)) (q (w 0xd7a31bc315057d 0x8343124639865e 0x18ee0de84a88c4b 0x10ee21d83bd0879) (w 0x582033c02700cd 0x7bc11441618226 0xe8e1c483a28453 0xd9a113c1ef044d)))))) (q (q (q (q (q (w 0x7bc112436783e6 0x81e0f68206844b 0x822157c1f1055d 0x7b4105420983da) (w 0x4de08981368417 0xe5a1d2c3890749 0xe1c1cc4397870e 0x49e08881268733)) (q (w 0x187a0c1c1a90305 0x434095443d8712 0x83e0f3820e8257 0x178a2f7c3dd0bdd) (w 0xf7430145e387c6 0x1de08280768c07 0x18aa303c3e30c0d 0x2f41fa461f87ce))) (q (q (w 0x116622c813e87eb 0x90209fc45b027d 0x11ac120445b88d2 0x906236824088d3) (w 0x1162204c47b0811 0x11dc22a445988f2 0x118623b846088ab 0x116a09fc475027d)) (q (w 0x11cc231445b88ea 0x11ae239847088c7 0x6a234c47308d1 0x7c400d42498492) (w 0x7b60f6801a83e3 0x6a0f1c1e30035 0x7cc00d41ef83de 0x916122801a83e7)))) (q (q (q (w 0x6a126c24d0035 0x14d400d446d89ba 0x11ce292801a88e3 0x6a23ac5290035) (w 0x150c00d44778a7e 0x11ee296801a88f3 0x6a26ec50f0035 0x14c400d450f8a6e)) (q (w 0x13de27b801a8a4b 0x6a243c4870035 0x64127401b893e 0x127e260824e8033) (w 0x93a007c00f049d 0x134424f4015802a 0xd9e08b8366849f 0x78a08ac1150305))) (q (q (w 0x45c0f94183897e 0x7ce25a846c83c7 0x11ca236c4cb08e1 0x131423a44718986) (w 0x11d6269847688e7 0x11ea23bc4d508f1 0x12ec26e4479898e 0x127e266850e88f7)) (q (w 0x13da260c4c90a49 0x11fc24344c3896e 0x6e24a801a88ff 0x12ba243c1c90b2d) (w 0x13160db84958372 0x131e0e480bd0321 0x132e09783fd06f9 0x165a268c3c7083d))))) (q (q (q (q (w 0x25c15b44d583aa 0x7440e4852089bb 0x143e0b881e089ef 0x6e4292c1bd0931) (w 0x11f60db847c8a53 0xd62296c12f06f1 0x5441cb4531850a 0x14de20584388a6b)) (q (w 0x101229fc1d50321 0xa1412043318662 0xccc1aa42418506 0xcce04982b6850b) (w 0xe5a142c2f30509 0xbdc298426584ca 0x75419d8430880b 0x150e10884248a63))) (q (q (w 0x1fa2cbc31f0b61 0x10b2028c06100a2 0xce41ab41d383a6 0x782120c241085b) (w 0xfe421f462b839a 0x16861f385a08c7b 0x18fe0f481e50565 0x55e0ab815b0861)) (q (w 0x56e1fd821705a9 0xf260c483c9083d 0x10a61c283830851 0xdda1e4c3e10791) (w 0xb40f64641842e 0x6400a846c8c87 0x111c21c446d801e 0x190e08886428c8b)))) (q (q (q (w 0x191e160825f0655 0x164a324c01903dd 0x11e2128c25104aa 0x15b400c800f002a) (w 0x10c41d3842e84ab 0x56e151815a874f 0x82a217c217046d 0x10c615f82c104be)) (q (w 0x82a2c9c0150c85 0xafc160825f001e 0x10ae1f9842a8c87 0xdf2325c39b074d) (w 0x147a326c2df0796 0x864324464f85f2 0xfcc1dc46498422 0x194605281ee8773))) (q (q (w 0xee2329c2a30b41 0x58c09b43b98396 0xd9a09bc37d06ee 0x8c11843678716) (w 0x2941604655846e 0x19660b383a28caf 0x7c232dc0370465 0x5b4315465d8556)) (q (w 0x18ae31f852682db 0xb52105c2610415 0x9e4113465f869a 0x9dc16982248cc3) (w 0x22407142d38086 0xcb412383288cc7 0x7740a281de8653 0x77e18a82bc83bb))))))) (q (q (q (q (q (q (w 0xb2a01cc0390331 0x31416c4199875a 0xeb605d82ca865b 0xd5a332c04b03e1) (w 0xdb2333c0ff066e 0xa8c16d466986ca 0x19b615182ba8cd7 0x16d2337c1fb0575)) (q (w 0x43c0c745b58806 0xfbc0c8410d821a 0xd941e8410f82f2 0xaec01582be8ce3) (w 0xbe41ec863e8ce7 0xb3e1a082ce8ceb 0xeca33bc0850305 0x19e60f581e902f2))) (q (q (w 0x19ee1ec83010c7d 0x17ea33bc0af0ced 0x7f415e45fb81fa 0xf7429940b5816a) (w 0x414079467d8a7a 0x7840b8848500c2 0x35c0c181c901fe 0xadc17d8093093a)) (q (w 0x7a429383d50c56 0xafa33fc2e503ca 0xbac33f86818cee 0x102233ec67d05ca) (w 0x2b40c4467f827e 0x60c0db812109ea 0x6a406c80db093a 0x23408f818881b7)))) (q (q (q (w 0x6dc06e84f5010a 0x79c2ce408d81ca 0x16761f781a983d2 0x1272341c2950a45) (w 0x1a0c1ae8109011a 0x5c426d80db090a 0x16942a081cb03c2 0x14bc17282e90a66)) (q (w 0xd72046c53d0cfa 0x3dc07d84850d06 0x1a0206dc2e505d2 0x232340c2e505d6) (w 0x23633e852f01b6 0x64429580bb05b1 0xbac06dc1c9098e 0x1434174817907de))) (q (q (w 0xed41f084f50323 0x236286853d011a 0x14ca0c8c3b50321 0x6460c884f507ca) (w 0x13d433ec1a109b5 0xbac06d81790d07 0x36e28683ef05d2 0x6a429583f90885)) (q (w 0x19ec24e810706be 0x105c1f782e505d2 0x64406d86810a4e 0x43a06dc08d0a1a) (w 0x19ee05d81918392 0x168c1da84f505b2 0xb9417482eb0d02 0x6a60d4852a8d03))))) (q (q (q (q (w 0x14bc33a85270d02 0x14341f7808d01b6 0x36e02d8484811b 0xfdc1cf821306ed) (w 0x7c430485328d03 0x171625f85c5054e 0xc8c24e81b70d05 0x14322e2c6770b8a)) (q (w 0x6c424e46098b3a 0x1e403e845901d2 0x1214036805908a2 0x8ec1ab828100e6) (w 0x5ac0028539097a 0x3d40ac806b029e 0x3fc0e481e101aa 0x1714293400589b6))) (q (q (w 0x1661e983d50a7a 0x198c0d581a70c89 0xfe415185c50b36 0xecc0aa867e80d7) (w 0x13d40bc85f3035e 0x1ac29386750cfa 0x150402c81e1029e 0x3fc002832f0676)) (q (w 0x14e425e81e90392 0x14bc1f7823f03d6 0x23428686090a56 0x3c03280f280b3) (w 0x19629d818301be 0xd72035c10701bd 0x192036c3470512 0x1b40c180df014e)))) (q (q (q (w 0x1b61fd864080cb 0x136a039c0fb0bc9 0x21404480d300be 0x143a032c52300ca) (w 0x35624280798392 0x19603280f70216 0x2f40f481e7059d 0x3d62ce852a81d3)) (q (w 0x1434046805900ca 0x64007818280cb 0x566178863e811b 0x7fc11941a787aa) (w 0x14f40de849c8363 0x5642938315062e 0x149a0acc05900ca 0xf4c1ea853d062a))) (q (q (w 0x16602c806502b2 0x16aa032c3fb05b5 0xda4161415987f6 0x8ee0fd82c083d7) (w 0xb3e1ef83230845 0xb6a1d9c3df0c6d 0xb02228c2d904ee 0xafa2cec2bf04be)) (q (w 0x3fc1aa45ab8c8e 0xd24243852a8b8b 0x18dc2c785408c6f 0x10c16c4637865e) (w 0x9841cb463f85aa 0x87e10f82d68c8f 0x19de0e480ff03c1 0x10de21b86590871)))))) (q (q (q (q (q (w 0x165a11dc3e30475 0x1966151859787be 0x38620782ed01c1 0xa8c1ef80ab0b31) (w 0x7a419980d285db 0x37a2ccc3d503ca 0xfbc33c40df85d2 0xb5c19780048cf3)) (q (w 0x14ac06185230432 0x1628680590c12 0xf7c18a80e1083d 0x19fe10d823481c3) (w 0x1104074c0e90a81 0x16400880e10d0b 0x14297850d07de 0xf842d280e881c3))) (q (q (w 0x69c1f7809709ea 0x17042978527093a 0x14340f280e10a4e 0x18e416440e1800a) (w 0x14bc1f781e903ce 0x14bc0708107063a 0xfbc342850d000a 0x386002852f0a1a)) (q (w 0x86c1b281310c5d 0x69e1c8853281d3 0x1662317c6330841 0xed41dd82db0076) (w 0x149c06181a70846 0x5418e82ed0356 0xd1c06f806b01c6 0x38e008853b05d2)))) (q (q (q (w 0xb5c0d3c2190a45 0x38429580e30186 0x386002852f00b2 0x38e06181a70899) (w 0x3d20d3c0fb00f1 0x2a427a40e381c6 0x34c16b863701be 0x12c00880c30432)) (q (w 0x14f403583ef0352 0x14bc07080e30022 0x148c2868059000a 0x2ac0df849c800b) (w 0x1ae147835c80b3 0x37e14781f90465 0xaf2070c3ef098d 0x242071c0b103f6))) (q (q (w 0x2fc04f817d0556 0xb742d980148357 0x14ec00a808c85d3 0x87e061821e811b) (w 0x30c10c80df05d1 0x37e29d80f50096 0xdcc07ac1530731 0xa9c0f88125005e)) (q (w 0x2c418a861f0796 0xf94071831303f6 0xdce07a836e85d3 0xbba263c2890471) (w 0xdc41b983c50612 0x60c0568125005e 0x140d582a90686 0x37c263808d07ca))))) (q (q (q (q (w 0x18b42a040ad8a1a 0xf4404883f70176 0x60c04f817d055a 0xdc42f48125081a) (w 0x2b4295822906ca 0x1429d808d046a 0xba429384c707ca 0x24628684bf01be)) (q (w 0x246048828f0471 0x27e0c181ab0351 0xfbc002809103fe 0x8ea048c50d01be) (w 0x15404f40ad854e 0xfbc00280df0122 0xd941b840918a1a 0x37e1a185d2813f))) (q (q (w 0x24629180910a65 0xf5c0f281e90665 0x3ba092c52709ea 0xbc404b849d020e) (w 0x7940f4862b056e 0x149c27a83d7000a 0x1372092c091024a 0x6ae1eb81e503d2)) (q (w 0xc5c00280ab01dd 0x42406a4125824a 0x356286812501ee 0x13d406a81b70939) (w 0x5e429f40918122 0x496155815881ab 0x284124804b0469 0x14cc0fd823b015e)))) (q (q (q (w 0xa8c25f85230422 0x23618f830d011a 0x23604686090a55 0xb5c02582730465) (w 0x2fc0c141598186 0x2bc2ef41838186 0xa8c1fc82d90306 0xfbc19781a907c6)) (q (w 0xf4c33c84030a82 0x36c11c41838a1a 0x60c1a98281050e 0x14bc299852303f6) (w 0x23429e82f10122 0x2c411d8522811b 0xfbc0d485330546 0x23604684f50a1a))) (q (q (w 0xaca06dc22705a9 0xbc4046852707aa 0xaca046c1e503d2 0x164293418385f2) (w 0x14f433e84f50cea 0x14ca02cc0910a5e 0x16404682bd03f6 0x14bc29e86750a4e)) (q (w 0x16fa02cc5230122 0x7ec33641a98162 0x149c0d484f485d3 0x14ac04683d507ae) (w 0x16429983dd0c12 0x10240b6813e8353 0x6bc0da8485084e 0x107c07b8105088a)))))))) (q (q (q (q (q (q (q (w 0x8fc29c84bd01de 0x19e42008417000a 0xadc04981ab093a 0x148c174852703ca) (w 0x1641ee80910a1a 0x234304852b0a66 0x1634181e90352 0x143a02cc2a905b1)) (q (w 0x284056408d8206 0x2b61ff819a8123 0x3be18a83df0575 0x136a081c3ff0c19) (w 0x11ca09fc005033e 0x157c00a800f0032 0xb64111865c82db 0xb320cdc3fb05ae))) (q (q (w 0xfdc1bb41a9853e 0x7961fe844e8357 0x1a0f4c3650995 0x37a003c0950132) (w 0x5204ac3090552 0xba204cc289051e 0xaa432f40df87c6 0x31416b423f87f2)) (q (w 0xba618985b0856f 0xb6a199c26b041d 0xd2415b4373818a 0xf161a082ca856f) (w 0x64a099c1330c41 0x48c3014401817a 0xfbc0e4810c8247 0xd94320410d8972)))) (q (q (q (w 0x102613082088807 0x113e15183170b45 0x132c1bc82790449 0x127612e836a890b) (w 0xe9a25cc2f10c09 0x17c06944bd83a2 0x131e1398362897f 0xd5a099c3fd0265)) (q (w 0x8d226ec32f0502 0x2fc092450d841a 0x148e18c862e824b 0x436259819f0219) (w 0x19ba07ac26701e9 0xfcc298426787c6 0x6a61f681a88967 0x1912128c3d904a1))) (q (q (w 0xefc1bf452787ee 0xbfc128437b86f6 0xdfe041861a84a3 0x10841e483c703d5) (w 0x7ae05b8323083e 0xb0a295c0190b25 0x10841e381510c8e 0xc8c05b85c30792)) (q (w 0x11042f342c387be 0x11b62bf846c8793 0xafc05cc0b90ca1 0xfe415482de8a5f) (w 0x1124229809a8a63 0x3d40174449821a 0xcec19b857088a7 0xfb41f785148a67))))) (q (q (q (q (w 0xd040ea83a88a73 0x131c1af43a9817a 0x10402282d6898f 0xdc01d82d68a77) (w 0xfec10b86188a7b 0xd5c12983548a7f 0x1176086845c84a7 0x116222fc10d08bd)) (q (w 0x4342dd4459821a 0x1e08680068a83 0x147a086c3ab075d 0x116c23743ab833e) (w 0x14b61b2852c875f 0x130219fc33f074d 0x15dc00c800f002a 0x164e12d82328aef))) (q (q (w 0x7dc2ce8673003e 0x4b6089812c8b33 0x16c6061853d01a5 0x30c29d853d0b4d) (w 0x40e06281028a77 0xfec098822306f9 0x20604084488b4f 0xaf2224c2f90b89)) (q (w 0xde22d9c1fd015e 0xff429645bb8252 0x170e17c82b48b7f 0x11862338461041d) (w 0x63207ec0fd06b1 0xfb41d4418d83aa 0x162416784ac8753 0x12b60bc8400859f)))) (q (q (q (w 0x17922efc32f0b1d 0x2140f745e581f2 0x2740f740858056 0x182608280d3014e) (w 0x51c2bf811b06d9 0x46e1c583870296 0xb3a0a3c10d031d 0xe1c1c681b70372)) (q (w 0xdac25c84228297 0x16242af83dd053e 0xe1c1c681b90296 0xf9408d414b8716) (w 0x6d422f411b8afe 0x4a42fa418f835e 0x46e08d84ec859f 0x115a1c3c29506b9))) (q (q (w 0x11721c6c12b08b2 0x15fa0e2c1cf038a 0x46c28383d70296 0x15b403685508237) (w 0xe2c1c485810236 0x46e136854080db 0x3820a5c10106b1 0xcdc070c0bd0762)) (q (w 0x9b62208536839f 0xc0a19fc1c5067d 0xb221c4c45b08de 0xcdc27243338666) (w 0xec6325837a8717 0x74a135c26b0ccd 0x41c26341d3880e 0xbfc17a8466880f)))))) (q (q (q (q (q (w 0x152418e84a088b7 0x119e1c9812688bf 0x17a20a6c06d0299 0x1b40eb446f80da) (w 0x3e036800e83af 0x6200ac06d0029 0x1b4321401980da 0x131e03686488973)) (q (w 0x14aa04cc06d0131 0x1b409644ed80da 0x4b600784c280db 0x141e007801908f5) (w 0x3c00c8015093d 0x6400a812c8a57 0x3c00c81f2825b 0x157e0dc851e8aa3))) (q (q (w 0x11760d781b508b9 0xb320dec1bd092d 0x1202286c0bb0a1a 0x1e607b810b00f2) (w 0x15b61f2811f013d 0x6a2bfc19f0a41 0x16060078019002a 0x14422c4c0bd0b91)) (q (w 0x542a845e9833e 0x141e00a85068aa3 0x71e0e3816f03c1 0x18b230dc4cb093d) (w 0x78c30d461f817a 0x6000809a8c37 0xff40f4843d0a59 0x7a608384be8137)))) (q (q (q (w 0xdba21ec43d06f1 0x95c1c4452d88a6 0x188608e86028713 0x10222e2c3370b89) (w 0xae1b8836d0056 0x12021ecc3d90565 0xfdc1e4440982e2 0x85400a462b873e)) (q (w 0xc2418c812c8c5b 0x18ce1cd837a8c5f 0xdba31bc39f0449 0x7fc229812103fe) (w 0xefc1b846398242 0x4840ff8641876a 0xcce19983528c87 0x5321a9c20d0c65))) (q (q (w 0xcfa0b9c17502e6 0xe24181839d08d6 0xcfe18e85a48607 0xe2608c81f5013d) (w 0xf741b5846706e1 0x119e020837c873b 0xad4199800708c9 0x1e1ea83ed053e)) (q (w 0x27a199c3a106f1 0xdf2232c1ff0242 0x54238443d887a 0x16ba235c019001e) (w 0xcca1c4c5c10712 0xcce1fb814d00da 0x108a2d7c1f90bd9 0xd4a2f6c40d0622))))) (q (q (q (q (w 0x5bc22e46338252 0x4ce1d0813282df 0xc94148806304d1 0x1802134c39103f2) (w 0xbac157445d814e 0x7940d6808f811e 0xd3429842af82fe 0x100e1fd84028a63)) (q (w 0x10620f5c3e503d5 0x42c1c343d387a6 0x3561f980d4870f 0x20220cc3fb0c99) (w 0x15c31c4081827e 0x14be1f3852e80af 0x11820a3c3f3028d 0x33c28641e783ce))) (q (q (w 0x7ae0f582c2819f 0x107a161c27106ed 0x3a1f9c40d0612 0xe9a230c28f0512) (w 0x4cc0a6450d8c4a 0x4ce0eb8365055e 0x25e250809709f1 0x13c420584b50265)) (q (w 0x13a41b2812307c2 0x9ac2f5412389ce 0xbcc0f3426b853e 0xb2c019800705ee) (w 0x17ac13583ed053e 0xe9a003c29f066a 0xcd42f581470c66 0xdac2f684ec84d7)))) (q (q (q (w 0xf7409983930c06 0x1692099c40b06ca 0xf6c27285510612 0xb1c3408133092e) (w 0xd942d784b50562 0x13a427383dd09be 0x10a4003413389ae 0xfd2003c3ed066a)) (q (w 0x6a4106837d0252 0xbce1fb82af817a 0x139c274836509e2 0x72c13542f789b2) (w 0x4cc24384d884d7 0x4fc003413389ae 0xd0428682c8800f 0xe4e14f83fd03a2))) (q (q (w 0xd9409984f107da 0x13621edc4e709d2 0x13c41ed83f58c3e 0x86c0f741338266) (w 0x4cc09182f687b7 0xe4a091c2c70562 0x48c27384e906ca 0x48e09183f507da)) (q (w 0x4ce279826b09fd 0x1402135c19f0245 0x9ac158c519090e 0x26a17bc1230342) (w 0xab42fe409b82ce 0xccc074850708f6 0x148420583f70d02 0x144400384650b5e))))))) (q (q (q (q (q (q (w 0xd9431083dd0976 0x9ac0e782f70246 0x6042258018800f 0x16bc34080e90986) (w 0x102c1fb833308ca 0x12dc099850b09f2 0x188413583dd053e 0x4ce17b812306ca)) (q (w 0x4cc00384870a2d 0x121c28d400784d6 0x9ac00381338a06 0x714231820e800f) (w 0x18a4164810d0066 0x1484181823d067a 0x4640c381b50b4a 0x14741788257013e))) (q (q (w 0x17041c482b503ea 0x1c1a8829f082e 0x6dc1ea83ed000a 0x1617b83dd04d6) (w 0x14840f480bb0789 0xa7c243849b0a22 0x6dc09183ed000e 0x16002809304d6)) (q (w 0xfdc157833f0935 0x1c1ee81b7000a 0x1617b836504d6 0x13cc30f82f30a15) (w 0x9ac17b8365000a 0x48a002c26b0266 0x77a002c0050342 0x7ec2f1839d0052)))) (q (q (q (w 0xc7c2a8400786ca 0xa4012410d861a 0xc8c0fd85e3073a 0xa415e402586ca) (w 0x782014c2050c0e 0xd942f1411982de 0xfc41a081988247 0x4bc1fe848482cf)) (q (w 0xd94090860682df 0x26e04d85be830f 0xc8c1ef84d10b8d 0x5400c81ec8333) (w 0x7161028201049e 0x129a0f4c5d70031 0x67c24b420f836e 0x160211ec0ab036e))) (q (q (w 0x4d41c0804704fe 0x6c025821b03ee 0xe209ac3fd0942 0x12d40f6425787fa) (w 0x4d408380d304ae 0xa9415383cb03be 0x174425041358766 0xc5409a85b30046)) (q (w 0x59c23b413583be 0x16cc0b3855484af 0x4d405d80c104ae 0xa9c18a83ed033e) (w 0x11a060c23d0766 0x6dc060413584fe 0x11140cc820e8183 0xe02060c23d0182))))) (q (q (q (q (w 0x179209ac221026a 0x67c26b41678812 0x126a060c0c10333 0x12c2110c3a9036e) (w 0x2ac110c221036e 0x11ec26a8476847b 0x13dc287847c84af 0x34c07b810b020e)) (q (w 0x984211426b80a6 0x4c40248135002a 0xc541ef826b04ae 0xf2c1e383c103be) (w 0x8f41d982a5054e 0x88209ac0c10346 0xea42794221820e 0x30409a82578a16))) (q (q (w 0xa9c16380c8826b 0x52064c23d0766 0xd72135c25904ea 0x9ac165832f0442) (w 0x32402180410702 0xf0414e83cb054a 0xfb411e83b303be 0x4d405d83150182)) (q (w 0x145a021c0c104ae 0x10c27f857b09aa 0x6dc25140438182 0xa9415d40c1820e) (w 0x76a064c3df061a 0xaea09ac1410286 0xc7c2bb41db878e 0x9d41bb4221861a)))) (q (q (q (w 0x93e12781f0847b 0x199212bc34b0c55 0x16cc15f80d3054e 0x76e0ed841e855f) (w 0x76a15ac29d0759 0x7ec1ef835505e2 0x920edc33509be 0x1a04086402583d6)) (q (w 0x102c274841f06ca 0x139c1ef84f109be 0x4040128496821b 0x137c27481db01ee) (w 0x9627284e7021a 0xaba080c3af0609 0x43608282bf056a 0x7ec07185b30739))) (q (q (w 0x7ae316823283b7 0x76a157c0ab0579 0x7ec1b2836b0836 0xad61ef84df09d2) (w 0xa46148828b0aa1 0x139c1a882b50049 0x73c0db85c8856b 0x153c086849085e7)) (q (w 0x120a086c4cf0956 0x34c0cf85cb020a 0xb2c05d85e900be 0x4fc08681010542) (w 0x2ac2e5410185e2 0xfb414182870202 0xbcc1aa825306ae 0xf7c0028417039e)))))) (q (q (q (q (q (w 0x8e2080c0ff056a 0x402086c1fb00be 0xf2c2d74101866e 0x7ec1ed82348543) (w 0xad60c3805f0122 0xb2e12e825906d5 0xad609181110569 0x8a400a82a10b2d)) (q (w 0x434064823504e2 0x8a60fd83df00be 0x15d204dc1d70135 0xec11841d78202) (w 0xe4421142a18472 0x2641198215002a 0x16cc07184c30096 0xf1c0fd80c907be))) (q (q (w 0x32618a8267054e 0x142a071c1b70951 0x175424383a90342 0x15fa10ac1d709d2) (w 0x8540eb84e90baa 0xea40cf851a83af 0x8920ebc1d709d2 0x8561bb8379008a)) (q (w 0x10a112c1010ae5 0xc5408083df0b4a 0xbce112804383ae 0xf3c058802d0311) (w 0x82c21142f78b46 0x2c40ef83df05ee 0xbcc18a85a3078e 0x14d40c4420b844a)))) (q (q (q (w 0xf3c10581f70846 0x2c42d181df078e 0x894179831507be 0x108c1b481888417) (w 0x4060808548844b 0x77c1e383cf0449 0xc541ef80b10b46 0x10e080820b0086)) (q (w 0x92080c15f0279 0x1c012c1db0836 0xd941ef81fb06d6 0x10c10581d7056a) (w 0xdac0648024800f 0xad41b283df03f6 0x614021820b03ae 0x6bc22c4007800e))) (q (q (w 0xc9a012c12b08ae 0xd2416a404385ca 0x4ae15182d48193 0x11ba0afc3bb05a9) (w 0xba0ebc3b5077e 0x50c0a9815101ce 0xe5c115822f03de 0xed41ee82d50c7e)) (q (w 0x39e044841f0842 0xfca0a8c40d083d 0x52406e415387be 0x107a06ec08901ce) (w 0x25406e82d9076a 0xd6c20682470552 0x376184835f020e 0x141f081b709f9))))) (q (q (q (q (w 0x41c252830902a2 0xc241af80dd000a 0x92c085829881bb 0xc241af835b048e) (w 0x3041af40dd81ba 0xc240a983f30b72 0x1427e40c181ba 0x1423940dd89f6)) (q (w 0x84416a40e7800e 0x140b64149868e 0xf2c1c0415184aa 0xf220a9c3fb05aa) (w 0xd0c060416d87f2 0x57e1da815e83b7 0x6aa064c3f90191 0xb220d5c39f043a))) (q (q (w 0x9b20efc5ad06a6 0x1112105c3f90692 0x89621084230816 0x8ae0e283130575) (w 0x8be0f781f105a9 0x91e28a80050a25 0x9b600280070ab1 0x37627e800701b9)) (q (w 0x5c009800d08e1 0xbce0e4847a8533 0x130a17bc34902d9 0x5c25a81a10372) (w 0x16a2181c013001a 0x134c073847907f6 0x5c08b81130606 0xa642668013001a)))) (q (q (q (w 0x5e18d806a8027 0x6a035c4bf0345 0x9c4113401b837e 0x45c08886108227) (w 0x45e1a4860c8223 0xa6618e838708e1 0x2ec06283b908f5 0xfec24f4303865e)) (q (w 0xa6418182db060b 0x3e407d858108fe 0x91412481ef049a 0x8ba07cc01303e2) (w 0x11dc1fc80fb8692 0xb5207cc01301f2 0x8be0f881ef060a 0xfa42c642998026))) (q (q (w 0x3142c7847a8607 0xd2423b830305b6 0x3e423a8299065e 0x3e600981f103de) (w 0x93407c80ff0aed 0x3e600982450492 0xfe423d81cb08ed 0x74423b429987fe)) (q (w 0x3ec2bb430381f2 0x3e414c830301fe 0x4c1228249049a 0xfe400980fa81f3) (w 0xb5426e823281f7 0x7bc0f6846b00ba 0x23423f83f903e2 0x3ec2bb80f903e6))))))))) (q (q (q (q (q (q (q (q (w 0x4c12682450492 0x7c40f7837280bb 0xdf424f40f98026 0x3ee00981ef03c6) (w 0x1741fc80f905e5 0x1741dc847680bb 0xb6c05d80c508f6 0xcbc00981f103de)) (q (w 0x176009822f060a 0xdf41bb81630749 0x3e61f382ba818b 0x11b20b1c46f08d9) (w 0x6a0b1c16307ca 0xaec1ef8475055e 0x8be00981f103da 0xa661ef81b908e9))) (q (q (w 0x95407380ab0655 0x914124824d00ba 0x11d2157c22f0026 0xabc07783170036) (w 0x8bc0f881ed0582 0x11ea00dc0130532 0x3ec30d8129095a 0x7b423681d707da)) (q (w 0x54412a81f303de 0x914126805d0036 0x58a00dc0130492 0x9540f681e301ce) (w 0x914124824d00ba 0x6e00d84c30026 0x18fa073c3470c7d 0x110406040ef8686)))) (q (q (q (w 0x8c424e846e8183 0x2be05782c081f7 0xb6c17082770389 0x58e1fd82a30336) (w 0x3a0f1c467026d 0x3b20f7c321061e 0x87430b422f8cc6 0x5a41d2425587f6)) (q (w 0xa9c1f3865684ef 0xabe1a180588533 0xafa057c1fd015d 0x29415f42f3861e) (w 0xd62052c3e7054e 0xcaa128c2f904a2 0x3a121c2430496 0x1b2181c4c70422))) (q (q (w 0x18842d484c30be2 0xd9423285a707f6 0x140426b850307ba 0x9cc12d812c860b) (w 0xa34096427385c2 0x29c06943218526 0x5a60b480708647 0x4b2047c08f0c1d)) (q (w 0xf42115c3e30456 0x20c04382d905ce 0x58c04583d08107 0x20c15f82c105c6) (w 0xd941fd83e30546 0x85c13982308107 0x7ec06f850302b6 0x20a043c50109f2))))) (q (q (q (q (w 0x9fc0b4400b8016 0x142c0b384988107 0x9cc0b6831d051a 0xd62045c27501ba) (w 0x13fc178828101fe 0xa040a5408b8116 0x4b4188849905e2 0x22c31784ff04b6)) (q (w 0x37e1ff832c8117 0x164400e80330101 0x1654284401d8592 0x22c0cc84f309fe) (w 0x8fc10b85028067 0x96c193824b052e 0xce019850b0116 0x13fc01985c509f9))) (q (q (w 0xc2c292403385e2 0xcc12d8289025a 0xce27c808b0a12 0x206144853f0259) (w 0x7ec1f1836508dd 0x13e4045825b0a02 0x16d2019c5030066 0xdd4212408b83aa)) (q (w 0x10aa0a5c27504e2 0x5c403941638396 0x59e222841e80e7 0x3720b4c33b0979) (w 0x154332416d860a 0xd84019835e82e3 0x19611180648333 0xbba139c3fb05b1)))) (q (q (q (w 0x782042c2bb010a 0x104421b4297829e 0xb26084835c8583 0x1882038c16500e1) (w 0x98c104416586ca 0xab42ed4209804e 0xab6156841484c7 0x108a173c2a90bed)) (q (w 0x2cc00d4305863e 0x1427140a38146 0x14a428440b389c2 0x7160e2836a864f) (w 0x712196c1b90ac1 0xf8c33841c587c6 0x45e1fc8116866b 0x302110c3150441))) (q (q (w 0x41422e40c1868a 0xcf61ee85ae866f 0x52a077c2a901dd 0xf7c182414b869e) (w 0x26e009809a860b 0x8a2040c28f0101 0x17c11b4229856a 0x11540018000856b)) (q (w 0xc0417a845b03ce 0x3ec0fa82b305fe 0x6a4314820d04de 0x4fc1ea829f000a) (w 0x1427784eb017a 0x67426c836507ca 0x627484e709ae 0x5c106832f0bf1)))))) (q (q (q (q (q (w 0x125c23780fb020e 0x42e0861503ea 0x135c1f2819d09b2 0xd9400284ef053e) (w 0x3ca000c4e709d2 0x19c079400381ea 0x13bc0dc8000802f 0xe8c21f4001800a)) (q (w 0x7a400d80e9026a 0x19a40a083b5076e 0x4cc1588057023a 0xc1af80170886) (w 0x17341788289052a 0x83419782b3056a 0x33c0d4862903ea 0xa7c25f819f0176))) (q (q (w 0x17c1f683d5000a 0x160a001c0010342 0x86c28180178372 0x170400d81f5046a) (w 0xc049809d014e 0x402f80050342 0x12fc0fa80ce8007 0x189c18080930566)) (q (w 0x41f683d5053e 0x24e0d0849880cf 0x19c05ec1a10a11 0xc00080050126) (w 0xe0018005098a 0x8d410685890599 0x6fc18082b303ea 0x17c1f683d5053e)))) (q (q (q (w 0x131404940678002 0x131405e4093820e 0xc083809300ce 0x15b2000c001000a) (w 0x137c0df84f90c0a 0xe180854d0a96 0x67c288820d0b3d 0x6a033c00109be)) (q (w 0x28c0c44093801e 0x5e427c83e5023e 0x10042a584df02ee 0x19c1be81290262) (w 0xc250819f0a22 0x15341b283f70aa6 0x141f684df0a96 0xe000829f07aa))) (q (q (w 0xb1c0b786230a21 0x15342a5836509be 0x77a033c0050aa6 0x155403381310682) (w 0xfb426f854d0aa6 0x4001829f000a 0xfec1b285a88003 0xfe41a4863e8007)) (q (w 0x28e149852a80cf 0x2f600280070ab5 0x2f42b482ed0ab5 0x1d40b981a2819f) (w 0xfc2d880eb0152 0xee16b81130076 0xec06183370499 0xd7406c829501be))))) (q (q (q (q (w 0xd0c04a82eb01ae 0x142b4831d099a 0xa34051403b8212 0x1534134857c8147) (w 0x28c1ae83470a56 0x15a4084831d0076 0x15a201dc0cf000a 0x41c29140a3817a)) (q (w 0x2a4203852a8153 0x2a6051831d03b6 0x161401d8073091d 0x138201dc0a90882) (w 0xc8a039c4ef000e 0xc1c133405580aa 0x73c2bc40a9854a 0x2f627783ab0002))) (q (q (w 0x184a067c1a109dd 0x172206bc0bf0556 0xa1c07e40df839e 0x3bc10f812c81d7) (w 0x4b4113861881eb 0xc84149828d01de 0x3f612e836e81f7 0x1822084c3390a81)) (q (w 0x16e16b821900b6 0x1122089c18b0b91 0xa140d982510212 0x73c279410981fe) (w 0x13fa08fc4ff0226 0x6ec084413381fe 0x141427c816d0a12 0x13cc0e384fb09ea)))) (q (q (q (w 0x47c27e80870226 0x1402084c13309fe 0xcc15282bf07c6 0x42427e800109f6) (w 0x4b414484f8823f 0x13ec15e8259023e 0xcc08484fd0002 0x2ac06e83268067)) (q (w 0x13f400084fb0066 0xc5c16440338212 0x13ec06e85090a52 0xcc08484fd0002) (w 0xcc19780e08067 0xce27e811309e6 0x120408981a709e5 0x13e2019c03301bb))) (q (q (w 0x20601981090102 0xfe4084829501f5 0x1202070c50b0066 0x13cc04080e1034e) (w 0x92c16040818226 0xf2c1b6820681c3 0x57c32a8399005e 0x68c0ba8139084a)) (q (w 0x18403b807f04f6 0x4b4261804d014e 0x14a418d830b01ea 0x21c06b810b06ba) (w 0xfe408483490226 0x20420b850b0066 0x1e40cc402f81ba 0x11041a4811309e6))))))) (q (q (q (q (q (q (w 0x424019802f0a12 0x5b427c402f8a16 0x2ec0c6404d8a12 0x13cc0a982d70252) (w 0x177c1cd802f0226 0x134017811309e6 0x22c01740338066 0x44c2798033009a)) (q (w 0xa9c261402f8a06 0x13ec0c380a90456 0x84c10d84fd0002 0x135c27c8501042e) (w 0xbe281802f0212 0x94c1ab814f0235 0x5a40ab833103a6 0xce0e880ff03c2))) (q (q (w 0x13607780e70029 0x1de1fb84110871 0x6a03cc2fb0ac1 0x30c03240818142) (w 0x15bc05e856080cb 0x22e1a680e0810f 0x10441a685d70b79 0xfe41a6805881bb)) (q (w 0x3be18985b681cf 0x3d62b880010ac5 0x3ee25280010945 0x31c30e82af0605) (w 0xbf425140c787fe 0x7c124410985f2 0x42e1368564803f 0x2b208dc2ad0031)))) (q (q (q (w 0x80c00740ad85a2 0x128c00284a4823f 0x10e02180ec825b 0x8d41bd826b046d) (w 0x53408083788267 0x4a420c410180da 0x4e606a85f50176 0x5420a0c0c30035)) (q (w 0x3c00a801900ba 0x66a02ec319062a 0x2fc0cd41418282 0xa9417941418282) (w 0x54601c81d8829f 0x8d20a9c4610ca9 0x93a01cc21b0072 0x6f42774157801e))) (q (q (w 0xdc020813282d3 0x6400a80928083 0xe7c1a785e68127 0x55e00a81568267) (w 0x5b618883250125 0x5d6186831f0125 0x24a08dc1810235 0xa7c0c14177851e)) (q (w 0xf7c04282be8303 0x179a042c40d061a 0xfe41a7842504f2 0x63605585dc8307) (w 0x1542041c08300e9 0x139c14782890152 0x294093419989be 0x841ca831303e6))))) (q (q (q (q (w 0xd9411c836b08de 0x6641f181fb0246 0x562052c4e709d2 0xcec01941238422) (w 0x29426f403387d6 0x16641bf81f2814b 0x164a093c2a30b3a 0x7dc09382bb006e)) (q (w 0x150c1fc85510cd6 0xba093c23f0546 0x2dc0174159889e 0x5f60be802e816f) (w 0x66e2c380070ab9 0xba058c0b1005d 0xf9c01741898312 0x6860d0802e833b))) (q (q (w 0x4520bdc17b005d 0x18c40174115830a 0x6a62d0802e8347 0xba0d9c653005d) (w 0x2e401741bb8a5e 0x25e0c280968173 0xba035c18500d5 0xa6401740f981f2)) (q (w 0xbe067802e830b 0x622067c28902ed 0xf2c340417782f6 0x5ee10b83fb05aa) (w 0x6f61b283f703c5 0x19aa0dfc2a30a85 0x9120e7c2190cb6 0x73c2d980a10026)))) (q (q (q (w 0x7dc07782e9076a 0x52077c2a3051e 0x5610c82dd089a 0x3bc151804d0035) (w 0x520e7c0a10b66 0xed415d81ed0186 0x16cc0508013039e 0x7b200ac0ef0546)) (q (w 0x13415e81fd0026 0xa8c00a82bf076a 0x224177404d81de 0x13400c834300b2) (w 0xafc1da83b70292 0x5615180ef002a 0xc1c00c80bf05b9 0x7a00cc0150626))) (q (q (w 0x7ec11d82330a7a 0xd1c12a857d0546 0x4c04980cf0606 0x5418983070546) (w 0xc6418140158032 0x1405e40198612 0x1144066822e803f 0xb40c481770786)) (q (w 0x68c21884b9004e 0x67405b814f0546 0x29c04e8244805b 0x166055823a809b) (w 0x4c0b881fb0471 0x96c19540898122 0x97413881568143 0x7ec1f1836b046a)))))) (q (q (q (q (q (w 0x4c0b882a50796 0x7aa044c0890122 0x7ec05483130132 0x24400d804b04ce) (w 0x2661f18089015e 0x8cc0ba82e10141 0x30c10c812305ae 0x47403440a98096)) (q (w 0x6b40b9813d00ea 0x111c07080d103ba 0xb8417282e3079a 0xfc14d81d708de) (w 0x90c12d80a1008a 0x67c114810d046a 0x19fc11d801309d2 0x6c04c80a90096))) (q (q (w 0x99c1f180af0122 0xfe0fd808900b2 0x1ca022c0e502d1 0x5426f404b803e) (w 0x6640fd82a080b3 0x1c05284df09ce 0x139202cc05909c6 0x12a034c05901be)) (q (w 0x13c2025c0690372 0xb2034c3f90b2a 0x2fc0f982050352 0x138c0d182a30186) (w 0x1a4228402d8096 0x154408984d9005a 0x167402c84e5029e 0x12c27182a30162)))) (q (q (q (w 0x105c0b481b9033a 0x136c2758032805b 0x21202cc05909ca 0x49c10c8303069a) (w 0x13bc2cb83df096a 0x138c15184df005a 0x164278402d8096 0x33c1ad402d805a)) (q (w 0x1660e0810e8097 0x6e40c0801d0b85 0x41f684e5008a 0x138c059801f053e) (w 0x7601684e107aa 0x7cc09b81f9018d 0x33c0a981510462 0xfec1b284b50a7e))) (q (q (w 0x187409b4045842e 0xa6a008c3fb0022 0xa4413a802101fa 0x860ff8655046a) (w 0x7cc01c826b02a1 0xfec1b280110042 0x4602282170806 0x8627484df003a)) (q (w 0x5841e883dd0a4d 0x104429881bd032e 0xaa401984f1069a 0x85c02284e50042) (w 0x137c00e83fb0006 0x136c27584e906ca 0xcbc15482d4803b 0x74008821707f6))))) (q (q (q (q (w 0xe2a008c4e909be 0x44271801d0002 0xb12008c02d09c2 0x10a00ec5f30062) (w 0x86194820904be 0x12a008c01109cd 0xb61a484410182 0xb9a018c30900b9)) (q (w 0xb0a01cc095022a 0x99420f404384ea 0x80c1cc4045883a 0x4841b2809f06da) (w 0x41404b82b88097 0x3dc1ac84890a8a 0xa7430780ec80bb 0x15140db82b30942))) (q (q (w 0xac1eb82f100ba 0x61c01381f508ca 0xd9400986210202 0xf74090809f0046) (w 0x15c414f83d880d3 0xfdc04383d30ac6 0x193c289407387f6 0x42403c84ae8113)) (q (w 0x14c053845280f3 0xd941b883dd06de 0xdc41ee80790242 0x2460c3812106ca) (w 0x1e405380570a89 0x154a03cc18705f2 0x1e6048807903fe 0x36404781ab0125)))) (q (q (q (w 0x6dc096409181e2 0xf3c2e940958356 0x85421a8433035a 0x23e207841f011e) (w 0xaa41a681150ba5 0x25408f808f05ce 0xd440c584450122 0x61c232802b0bde)) (q (w 0x103c20f81a1004e 0xd9400686210202 0xf74090809f0046 0x2b2047c07905e2) (w 0x79404d816f02fe 0x2461b284cb025e 0x404207808f0a22 0x11943108009001a))) (q (q (w 0xf7404f802306ca 0x59a047c0790242 0xf7404783bd07ee 0x1e61a882f100f2) (w 0x162b180050ae1 0x1b409e816b0ced 0x61c1b28621048e 0x190401183fd07f6)) (q (w 0x61c039406d8242 0xe3c32081f500f2 0x4841b283b506da 0x174069406d80da) (w 0x1406a80738176 0x50c02581a1048e 0xac0fa802300da 0xff41fb86430c82)))))))) (q (q (q (q (q (q (q (w 0x61c1b283b507f6 0x10f2025c0790242 0xdf2036c005059e 0x64a047c3790c6e) (w 0x1b4047812900e6 0x61c01580790a72 0x103c048814503ea 0x12c04f80230202)) (q (w 0x18840908465001a 0x5e400483dd06ca 0x174c20d85368057 0xaa41a68115034a) (w 0xd940d5811f05ce 0x12c034406d87ba 0xb9c08a82a90ba6 0x103c048802b023e))) (q (q (w 0x12c04f80230202 0x18840908465001a 0x1a600483dd06ca 0x47c03482e102cd) (w 0x244015806d06a2 0x4040048465081e 0xdb4310800d0046 0xd9402583dd013e)) (q (w 0xacc2a240698242 0x65405d82df053a 0xddc13e83d707de 0x1e40c38069043a) (w 0x1b421e812903ea 0x119420780910056 0x4040a2836d0012 0x12c1ee809f0046)))) (q (q (q (w 0xd943108121001a 0x40420780910a22 0x1884232809f0046 0x24006836507ba) (w 0x3ca006c04b0242 0x7d4013805d0042 0x29c02980570a5a 0x4840c381b7095e)) (q (w 0x6e4006807906a2 0x85c064400d8342 0x98412e82328043 0x9e330843e8047) (w 0xae28b80eb0905 0x6a024c0490021 0x214181404b824a 0x15e10c82a30cb2))) (q (q (w 0x1a04199811b08f5 0xd940b280e9067a 0x146426c83f707ba 0x144400684bb0a36) (w 0x3628d851909b2 0x1e28a8007048d 0x1761a6834f0125 0x6d40c782410a81)) (q (w 0x3428b406981fe 0x7240e080070416 0xf4038400d89ee 0x1b600f819a807b) (w 0x4ca038c3f90115 0xd3c0bd407387ee 0x216009814080f3 0x4200ec3ef0039))))) (q (q (q (q (w 0x14c008405f80be 0x13e027801080a7 0x42045c19f0021 0x474008408f8262) (w 0x25609080108123 0x4204bc13b0021 0x17c11a40118342 0x7c415085468133)) (q (w 0xf2c15380290596 0xf8c08882010576 0xc4c10083e30cda 0x1fc01a807a8053) (w 0x1ee11e835c806b 0x130203fc23f0aed 0x2d204dc1b3030a 0x53c2bb409f83de))) (q (q (w 0x2960ce80b70bba 0x27c11f830f01b9 0x6fc2bb409f837e 0x29204fc4c9013e) (w 0x27c08585790372 0x123204fc0ab0bba 0x1aa054c105034e 0x2b628b80ab8cf6)) (q (w 0x2be10d808f06f5 0x2561b280950c0d 0x7dc07c80a10465 0xa8c11f85770cb2) (w 0xd9c13140a1837e 0x8840be85ab042e 0x6ec2de80b9007e 0x6740d480a10432)))) (q (q (q (w 0x6fc15183f90992 0x7dc116807e8143 0xdc335407f837e 0x28403f809b0432) (w 0x6e42bc403787f2 0x1fe00882c70216 0x6a022c1350089 0xaac29d81710362)) (q (w 0x3c12e84208137 0xc404281db06b6 0x20a007c34900e6 0x112004c009009e) (w 0x52c20582b70136 0xbdc018827f0306 0xb400c834902be 0x36a00cc20b0026))) (q (q (w 0xb61fc834900ce 0xe840a680910bfd 0x10ec1db84130126 0xd94009843900ee) (w 0x124029801a808b 0x13e04585108093 0x1592029c08b0abd 0x6bc034407380fe)) (q (w 0x1fe33d80d280ef 0x1f4031806f0125 0x340444035806a 0x414241802b011a) (w 0xa0401a402b8a2e 0xcbc2fd83570906 0x27400d85bd05ae 0x4c03580e700aa)))))) (q (q (q (q (q (w 0x34046403581fe 0xf4197863c80c7 0xa2c03a800906ae 0x6c02880610502) (w 0x17c01a80c3017e 0x340f0400981fe 0x18c241800902d6 0x102c0db849b01fe)) (q (w 0x6dc24d802b0abe 0x26045854d0a2e 0x24c0b680230449 0xb5c16d834f0776) (w 0x27405380e70b7a 0x361fc80130196 0x69c142849100ed 0x62c0554023880a))) (q (q (w 0x4140e380228057 0x160c006802b01ee 0x4fc2a6805f0372 0x15e2011c0e30012) (w 0x2a405681b9001a 0x17c01181b7094e 0x26004818b0a9a 0x1a2011c2830859)) (q (w 0x11a408c81cd0386 0xa1409f84050046 0x6622080188047 0x2ec02d402b80a6) (w 0x7240d3810f0926 0xd2400981b9098a 0x1534004802b0032 0x36006806a8013)))) (q (q (q (w 0x3408281a70915 0x6dc251832d0a26 0x17c04585130cf6 0xcb2006c0090a9a) (w 0x242a6800d0032 0x3607f80228013 0x28c00b40198ad6 0x260088009002f)) (q (w 0x55400e82970049 0x182c07f81c90cee 0x32012c3ef0047 0x62006c5490a9e) (w 0x3a00cc1b9003e 0x29c03f400f8882 0x14c0db8495020e 0x35c042800f0092))) (q (q (w 0x151c00680090692 0x12a000c00d0002 0x23c10b809903fe 0x173404940038006) (w 0x85c02f823f00f2 0x7e0048001001b 0x6600f801900e5 0x54c155804103e1)) (q (w 0x14fc10b80210c6a 0x41c0678362803f 0x110412b80310182 0x6e40db808701f6) (w 0x4c0048001003e 0x144a000c0110032 0x15642ae808b004a 0x121c2ab40198002))))) (q (q (q (q (w 0x22c2898009001e 0x419680010032 0x18fc01340018022 0x2615183f90256) (w 0xc7c15d82610609 0x2ec02c400f87be 0x3c02e82d90012 0x102c00082a307f2)) (q (w 0x240dc85528013 0x4aa004c0110a22 0xfe432c805d00ae 0x634262400f8026) (w 0x1c404981f70346 0x240df800f088e 0x147a004c08b0002 0x45c05d81b90322))) (q (q (w 0x409582790792 0xb4000810307f2 0x18ea007c0010546 0x3c017800102b2) (w 0xb409582790792 0x415183f90012 0x3c00a8008801f 0xe440e2400f8002)) (q (w 0xcd408a85d30126 0x561b2840b02ea 0xa8c08780bb0b35 0x111c02281c10002) (w 0x152c1b281ab002a 0x56c15183f90a22 0x6a00ac001001e 0xa404a80930016)))) (q (q (q (w 0x5403382550a96 0x3c0ad82a3058e 0x408180130002 0x2c42ce400b8022) (w 0x202007c19d0546 0x154c1ef859d0ce6 0x6e4151800d00ca 0x4004835505e2)) (q (w 0xd340498349065e 0x3c07f800b069e 0xd3c1a680930002 0x27c10740098016) (w 0xd241a780010a92 0xda006c0090016 0x242a4800d014a 0x40058349069e))) (q (q (w 0xe0c0b185ce8013 0x173c019400b870a 0x242aa400d827e 0x560058032801f) (w 0x7541cd85bb028d 0xfec1b2833b0966 0x13c007854d0a96 0x6601d8574801f)) (q (w 0x1ea009c0130099 0x7e1fd821d068e 0x24a00ec01d0719 0xd9401c82cb0086) (w 0x24290402187ba 0x242c540258a2a 0x1c28f40278ad6 0x160c00c84a8800f))))))) (q (q (q (q (w 0x72c00e85f48033 0x14fc067842e803b 0x4a419783b08053 0xae0e585f50272) (w 0xa2016c06d0ad5 0x152c2b9856700be 0x176414482368053 0x2bc13b8046805f)) (q (w 0x1ac04e801b0436 0x35409480bb00aa 0x41c017805f0bea 0x407a81b7094a) (w 0x151c28a803f00be 0x6e014808b00e6 0x17bc009809701a5 0x314049822305a6))) (q (q (w 0x8422f835d003e 0x6e42a983dd0072 0xd940db84a1020e 0xc2a4800907f6) (w 0xe04580290036 0xc0db81b90031 0xb1c0dc80068007 0x4e0458487000f)) (q (w 0x22c01240198006 0x1c00c800d801a 0x8c00c40078116 0x4e009802707de) (w 0xa8c139401b800e 0x5741d3832f0a66 0x178400581af003a 0x6408780bb036a)))) (q (q (w 0x1c0e5842702f2 0xcc00240078036 0x4fc0dc8087005a 0x600380190002) (w 0x3c00982170055 0x32002c0190002 0x640028001058e 0x52002c0170003)) (w 0x141638003027e 0x1400480010b0a 0x22 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2506472 : (runProg 5 (evenMask 217) (s2506472,get4 s2506472 0) p2506472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  intro h15 h28 h30 h32 h44 h52 h56 h60 h64 h76 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1755,Z3105,(R u1 Z3 1)⟩,⟨(R u1 Z408 1),Z2011,Z3901,(R u1 Z408 1)⟩,⟨(R u32 Z793 32),Z2348,(R Z4042 u50 50),(R u32 Z793 32)⟩,⟨(R u121 Z1280 121),Z2646,(R Z4149 u51 51),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z64 65),Z1810,(R Z3208 u94 94),(R u65 Z64 65)⟩,⟨(R u76 Z489 76),(R u57 Z2076 57),(R Z3949 u36 36),(R u76 Z489 76)⟩,⟨Z925,Z2373,Z4064,Z925⟩,⟨(R u92 (R u76 Z1434 76) 92),Z2850,(R u92 (R u76 Z1434 76) 92),(R u92 (R u76 Z1434 76) 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 (R Z1888 u5 5) 37),Z3293,(R u65 Z128 65)⟩,⟨(R u76 Z546 76),(R Z2167 u108 108),Z3992,(R u76 Z546 76)⟩,⟨(R u85 Z1060 85),(R u15 Z2401 15),Z4101,(R u85 Z1060 85)⟩,⟨Z1553,(R u121 Z2937 121),Z1553,Z1553⟩⟩,⟨⟨Z284,(R u101 Z1937 101),Z3645,Z284⟩,⟨(R Z669 u69 69),(R u101 Z2304 101),(R Z4023 u20 20),(R Z669 u69 69)⟩,⟨(R u85 Z1166 85),(R Z2486 u108 108),Z4122,(R u85 Z1166 85)⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u121 Z2979 121),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1760,Z3129,(R u65 Z19 65)⟩,⟨(R u65 Z443 65),Z2042,(R Z3906 u36 36),(R u65 Z443 65)⟩,⟨Z818,Z2358,Z4048,Z818⟩,⟨(R Z1339 u94 94),(R u101 (R u85 Z2742 85) 101),Z4159,(R Z1339 u94 94)⟩⟩,⟨⟨(R u65 Z69 65),Z1817,(R (R Z3232 u64 64) u191 191),(R u65 Z69 65)⟩,⟨(R u76 Z497 76),(R u121 Z2102 121),(R Z3954 u51 51),(R u76 Z497 76)⟩,⟨Z936,Z2378,Z4082,Z936⟩,⟨(R u85 Z1490 85),(R u57 Z2921 57),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u101 Z1894 101),Z3317,(R u76 Z175 76)⟩,⟨(R Z564 u79 79),(R (R Z2191 u44 44) u171 171),Z4000,(R Z564 u79 79)⟩,⟨(R u85 Z1069 85),Z2414,(R Z4105 u36 36),(R u85 Z1069 85)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R u121 Z2941 121),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩⟩,⟨⟨(R Z298 u69 69),Z1957,Z3666,(R Z298 u69 69)⟩,⟨Z699,(R u101 Z2317 101),(R (R Z4027 u20 20) u51 51),Z699⟩,⟨(R u85 Z1171 85),Z2586,(R Z4126 u51 51),(R u85 Z1171 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2999,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1796,(R u121 Z3143 121),(R u65 Z25 65)⟩,⟨Z455,Z2050,Z3912,Z455⟩,⟨(R u85 (R u65 Z862 65) 85),Z2365,(R Z4053 u36 36),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1364 u28 28) u155 155),Z2796,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1865 u108 108) u116 116),(R (R Z3236 u64 64) u191 191),(R u1 Z102 1)⟩,⟨(R u76 Z501 76),Z2117,Z3960,(R u76 Z501 76)⟩,⟨Z972,Z2385,Z4086,Z972⟩,⟨(R u32 (R u30 Z1503 30) 32),(R u57 Z2928 57),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩⟩,⟨⟨Z180,(R u37 Z1906 37),Z3384,Z180⟩,⟨(R u92 (R u76 Z603 76) 92),Z2211,Z4008,(R u92 (R u76 Z603 76) 92)⟩,⟨(R u85 Z1109 85),Z2435,(R Z4109 u36 36),(R u85 Z1109 85)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R u121 Z2945 121),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u101 Z1985 101),Z3747,(R (R Z352 u69 69) u79 79)⟩,⟨(R Z722 u94 94),Z2329,(R Z4033 u20 20),(R Z722 u94 94)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2591 u116 116),Z4132,(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u57 Z3011 57),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1800,(R (R Z3179 u64 64) u190 190),(R u65 Z32 65)⟩,⟨Z479,(R Z2060 u120 120),Z3944,Z479⟩,⟨Z883,Z2369,(R Z4057 u50 50),Z883⟩,⟨Z1384,(R Z2803 u120 120),Z1384,Z1384⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1870 u108 108) u116 116),Z3260,(R u65 Z117 65)⟩,⟨Z505,(R (R Z2143 u44 44) u170 170),Z3985,Z505⟩,⟨(R u92 Z1026 92),(R u15 Z2391 15),Z4091,(R u92 Z1026 92)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R u121 Z2932 121),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩⟩,⟨⟨(R u76 Z184 76),(R u101 Z1932 101),Z3519,(R u76 Z184 76)⟩,⟨Z654,(R Z2219 u108 108),(R Z4018 u20 20),Z654⟩,⟨(R u21 Z1132 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4115,(R u21 Z1132 21)⟩,⟨Z1597,(R u57 Z2952 57),Z1597,Z1597⟩⟩,⟨⟨Z402,(R u101 Z1996 101),Z3868,Z402⟩,⟨(R u32 (R u15 Z780 15) 32),Z2341,(R Z4038 u36 36),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u57 Z1239 57),(R Z2642 u116 116),Z4139,(R u57 Z1239 57)⟩,⟨Z1750,(R u121 Z3037 121),Z1750,Z1750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1757,(R u57 Z3106 57),(R u1 Z9 1)⟩,⟨(R u65 Z434 65),(R u56 Z2019 56),Z3902,(R u65 Z434 65)⟩,⟨(R u32 Z797 32),Z2353,(R Z4043 u51 51),(R u32 Z797 32)⟩,⟨Z1282,(R u37 (R u21 Z2716 21) 37),(R Z4152 u51 51),Z1282⟩⟩,⟨⟨(R u65 Z65 65),Z1811,(R Z3209 u94 94),(R u65 Z65 65)⟩,⟨Z491,(R u121 Z2093 121),Z3950,Z491⟩,⟨Z927,Z2374,(R Z4079 u36 36),Z927⟩,⟨(R (R (R u92 Z1442 92) u96 96) u124 124),(R Z2855 u120 120),(R (R (R u92 Z1442 92) u96 96) u124 124),(R (R (R u92 Z1442 92) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1889 101),(R (R (R Z3312 u96 96) u120 120) u124 124),(R u65 Z129 65)⟩,⟨(R u76 Z547 76),Z2168,(R Z3994 u36 36),(R u76 Z547 76)⟩,⟨(R u85 Z1062 85),Z2409,Z4102,(R u85 Z1062 85)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R u121 Z2938 121),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩⟩,⟨⟨Z288,(R u101 Z1938 101),Z3649,Z288⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z2310 101),(R Z4024 u20 20),(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1168 85),(R Z2487 u108 108),Z4123,(R u85 Z1168 85)⟩,⟨Z1659,(R u121 Z2980 121),Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1761,(R u121 Z3132 121),(R u65 Z21 65)⟩,⟨(R u65 Z446 65),Z2044,Z3907,(R u65 Z446 65)⟩,⟨(R u76 Z821 76),Z2359,Z4049,(R u76 Z821 76)⟩,⟨Z1341,(R u101 (R u85 Z2745 85) 101),Z4160,Z1341⟩⟩,⟨⟨(R u65 Z70 65),Z1845,(R (R Z3233 u64 64) u191 191),(R u65 Z70 65)⟩,⟨(R u76 Z498 76),(R u121 Z2106 121),Z3955,(R u76 Z498 76)⟩,⟨(R (R Z959 u20 20) u51 51),Z2379,Z4083,(R (R Z959 u20 20) u51 51)⟩,⟨(R u85 Z1493 85),(R u57 Z2922 57),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u76 Z176 76),(R u101 Z1895 101),Z3318,(R u76 Z176 76)⟩,⟨(R u92 (R u76 Z594 76) 92),(R (R Z2193 u44 44) u171 171),(R Z4002 u50 50),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u85 Z1073 85),Z2416,(R (R Z4106 u36 36) u50 50),(R u85 Z1073 85)⟩,⟨(R u32 Z1560 32),(R u121 Z2942 121),(R u32 Z1560 32),(R u32 Z1560 32)⟩⟩,⟨⟨Z300,(R u37 Z1959 37),Z3668,Z300⟩,⟨Z702,(R u101 Z2320 101),(R Z4028 u20 20),Z702⟩,⟨Z1182,(R Z2588 u116 116),Z4127,Z1182⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u60 (R u57 Z3000 57) 60),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1797,(R u121 Z3144 121),(R u65 Z26 65)⟩,⟨Z459,Z2052,Z3916,Z459⟩,⟨(R u85 (R u65 Z868 65) 85),Z2366,Z4054,(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1365 u28 28) u155 155),Z2797,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1866 u108 108),Z3245,(R u1 Z103 1)⟩,⟨Z502,(R (R Z2138 u44 44) u170 170),(R Z3981 u20 20),Z502⟩,⟨Z980,(R u15 Z2386 15),(R Z4087 u50 50),Z980⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R u57 Z2929 57) u185 185),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩⟩,⟨⟨(R u76 Z181 76),(R u37 Z1907 37),Z3412,(R u76 Z181 76)⟩,⟨(R (R u76 Z613 76) u108 108),Z2214,Z4014,(R (R u76 Z613 76) u108 108)⟩,⟨(R u85 Z1112 85),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4112 u36 36),(R u85 Z1112 85)⟩,⟨(R u15 Z1569 15),(R u60 (R u57 Z2947 57) 60),(R u15 Z1569 15),(R u15 Z1569 15)⟩⟩,⟨⟨Z363,(R u101 Z1986 101),Z3756,Z363⟩,⟨(R Z723 u94 94),Z2330,Z4034,(R Z723 u94 94)⟩,⟨Z1214,Z2592,(R Z4133 u50 50),Z1214⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u57 Z3012 57),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1801,Z3198,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z480 u12 12),(R Z2061 u120 120),Z3945,(R Z480 u12 12)⟩,⟨Z920,Z2370,(R Z4058 u51 51),Z920⟩,⟨Z1393,Z2806,Z1393,Z1393⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1878 37),Z3261,(R u65 Z118 65)⟩,⟨Z512,(R Z2164 u108 108),Z3986,Z512⟩,⟨(R u92 Z1029 92),(R u15 Z2392 15),Z4092,(R u92 Z1029 92)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R u121 Z2933 121),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩⟩,⟨⟨(R u76 Z185 76),(R u101 Z1933 101),Z3522,(R u76 Z185 76)⟩,⟨Z663,(R Z2220 u108 108),(R Z4020 u20 20),Z663⟩,⟨(R u21 Z1133 21),(R Z2482 u108 108),(R Z4117 u51 51),(R u21 Z1133 21)⟩,⟨(R (R Z1600 u79 79) u96 96),(R u57 Z2956 57),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩⟩,⟨⟨Z403,(R u101 Z1997 101),Z3870,Z403⟩,⟨(R u32 (R u15 Z785 15) 32),Z2342,Z4039,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u121 Z1268 121),(R Z2643 u116 116),Z4140,(R u121 Z1268 121)⟩,⟨Z1752,(R u121 Z3039 121),Z1752,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1758,(R u57 Z3117 57),(R u1 Z11 1)⟩,⟨(R u65 Z437 65),(R u56 Z2025 56),Z3904,(R u65 Z437 65)⟩,⟨(R u76 Z814 76),Z2354,Z4044,(R u76 Z814 76)⟩,⟨Z1288,(R u37 (R u21 Z2720 21) 37),(R Z4153 u51 51),Z1288⟩⟩,⟨⟨(R u65 Z67 65),Z1813,(R Z3210 u94 94),(R u65 Z67 65)⟩,⟨Z495,(R u121 Z2096 121),Z3951,Z495⟩,⟨Z929,Z2375,(R Z4080 u36 36),Z929⟩,⟨(R u85 Z1484 85),(R Z2856 u120 120),(R u85 Z1484 85),(R u85 Z1484 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1890 101),(R (R (R Z3315 u96 96) u120 120) u124 124),(R u65 Z130 65)⟩,⟨(R u76 Z548 76),(R Z2169 u108 108),Z3996,(R u76 Z548 76)⟩,⟨(R u85 Z1066 85),Z2411,(R Z4103 u36 36),(R u85 Z1066 85)⟩,⟨(R u32 Z1557 32),(R u121 Z2939 121),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨Z291,(R u101 Z1939 101),Z3651,Z291⟩,⟨Z671,(R u101 Z2311 101),(R Z4025 u20 20),Z671⟩,⟨(R u85 Z1169 85),(R u121 Z2516 121),Z4124,(R u85 Z1169 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2981 121),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1765,(R u121 Z3137 121),(R u65 Z22 65)⟩,⟨(R u65 Z449 65),Z2046,Z3909,(R u65 Z449 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2361,Z4051,(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1362 u28 28) u155 155),(R u101 (R u85 Z2746 85) 101),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩⟩,⟨⟨(R u65 Z71 65),Z1848,(R (R Z3234 u64 64) u191 191),(R u65 Z71 65)⟩,⟨(R u76 Z499 76),(R u121 Z2109 121),Z3956,(R u76 Z499 76)⟩,⟨Z969,Z2381,Z4084,Z969⟩,⟨(R Z1496 u94 94),(R u57 Z2924 57),(R Z1496 u94 94),(R Z1496 u94 94)⟩⟩,⟨⟨(R u76 Z178 76),(R u101 Z1898 101),Z3327,(R u76 Z178 76)⟩,⟨(R u92 (R u76 Z597 76) 92),(R (R Z2194 u44 44) u171 171),(R Z4004 u51 51),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2420,(R (R Z4107 u36 36) u51 51),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R u121 Z2943 121),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩⟩,⟨⟨(R Z323 u5 5),(R u37 Z1961 37),Z3670,(R Z323 u5 5)⟩,⟨(R Z718 u94 94),(R u101 Z2322 101),(R Z4029 u20 20),(R Z718 u94 94)⟩,⟨(R u32 Z1190 32),(R Z2589 u116 116),Z4128,(R u32 Z1190 32)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u60 (R u57 Z3002 57) 60),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1798,(R u121 Z3150 121),(R u65 Z27 65)⟩,⟨Z469,Z2055,Z3942,Z469⟩,⟨(R u85 (R u65 Z873 65) 85),Z2367,Z4055,(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R Z1366 u28 28) u155 155),Z2798,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1868 u108 108) u116 116),Z3246,(R u65 Z115 65)⟩,⟨Z503,(R (R Z2140 u44 44) u170 170),(R Z3982 u20 20),Z503⟩,⟨Z982,Z2388,(R Z4088 u50 50),Z982⟩,⟨(R u32 (R u30 Z1511 30) 32),(R u121 Z2930 121),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩⟩,⟨⟨(R u76 Z182 76),(R u37 Z1908 37),Z3415,(R u76 Z182 76)⟩,⟨Z618,(R Z2217 u108 108),Z4016,Z618⟩,⟨(R u21 Z1130 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4113 u36 36),(R u21 Z1130 21)⟩,⟨(R u15 Z1572 15),(R u60 (R u57 Z2949 57) 60),(R u15 Z1572 15),(R u15 Z1572 15)⟩⟩,⟨⟨Z400,(R u101 Z1987 101),Z3823,Z400⟩,⟨(R (R u15 Z748 15) u143 143),Z2335,Z4036,(R (R u15 Z748 15) u143 143)⟩,⟨Z1220,(R Z2593 u116 116),(R Z4134 u51 51),Z1220⟩,⟨Z1712,(R u57 Z3015 57),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1808,(R Z3206 u94 94),(R u1 Z44 1)⟩,⟨(R u76 Z486 76),Z2064,Z3947,(R u76 Z486 76)⟩,⟨Z922,Z2371,Z4059,Z922⟩,⟨(R u92 (R u76 Z1423 76) 92),(R u56 Z2814 56),(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩⟩,⟨⟨(R u65 Z125 65),(R u37 Z1879 37),Z3262,(R u65 Z125 65)⟩,⟨(R u15 Z531 15),(R Z2165 u108 108),Z3989,(R u15 Z531 15)⟩,⟨(R Z1038 u116 116),Z2394,Z4099,(R Z1038 u116 116)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R u121 Z2935 121),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩⟩,⟨⟨Z186,(R u101 Z1934 101),Z3524,Z186⟩,⟨(R (R Z665 u69 69) u79 79),(R Z2221 u108 108),(R Z4021 u20 20),(R (R Z665 u69 69) u79 79)⟩,⟨(R u21 Z1142 21),(R Z2483 u108 108),Z4118,(R u21 Z1142 21)⟩,⟨(R (R Z1602 u79 79) u96 96),(R u121 Z2977 121),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩⟩,⟨⟨Z404,(R u101 Z1998 101),Z3896,Z404⟩,⟨(R u15 Z786 15),Z2345,Z4040,(R u15 Z786 15)⟩,⟨(R u121 Z1271 121),(R Z2644 u116 116),(R (R Z4141 u50 50) u51 51),(R u121 Z1271 121)⟩,⟨Z1753,(R u121 Z3040 121),Z1753,Z1753⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1759,(R u57 Z3118 57),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z440 65),(R u56 Z2031 56),Z3905,(R u65 Z440 65)⟩,⟨(R u76 Z816 76),Z2356,Z4045,(R u76 Z816 76)⟩,⟨(R (R Z1312 u28 28) u154 154),(R u101 (R u85 Z2736 85) 101),Z4158,(R (R Z1312 u28 28) u154 154)⟩⟩,⟨⟨(R u65 Z68 65),Z1814,Z3211,(R u65 Z68 65)⟩,⟨(R u76 Z496 76),(R u121 Z2100 121),Z3952,(R u76 Z496 76)⟩,⟨Z930,Z2376,Z4081,Z930⟩,⟨(R u85 Z1487 85),(R u57 Z2919 57),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z139,(R u101 Z1891 101),(R (R (R Z3316 u96 96) u120 120) u124 124),Z139⟩,⟨Z554,Z2170,Z3998,Z554⟩,⟨(R u85 Z1068 85),Z2413,(R Z4104 u36 36),(R u85 Z1068 85)⟩,⟨(R u32 Z1558 32),(R u121 Z2940 121),(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1941 101),Z3665,(R Z296 u69 69)⟩,⟨Z698,(R u101 Z2316 101),(R (R Z4026 u20 20) u50 50),Z698⟩,⟨(R u85 Z1170 85),Z2537,(R Z4125 u50 50),(R u85 Z1170 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2982 121),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1788 u36 36) u51 51),(R u121 Z3138 121),(R u65 Z23 65)⟩,⟨(R u65 Z450 65),Z2048,(R Z3911 u51 51),(R u65 Z450 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2362,Z4052,(R u21 (R u1 Z847 1) 21)⟩,⟨(R (R Z1363 u28 28) u155 155),Z2753,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨Z87,Z1851,(R (R Z3235 u64 64) u191 191),Z87⟩,⟨(R u76 Z500 76),Z2112,Z3959,(R u76 Z500 76)⟩,⟨Z971,Z2382,Z4085,Z971⟩,⟨(R u32 (R u30 Z1501 30) 32),(R u57 Z2925 57),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩⟩,⟨⟨Z179,(R u101 (R Z1904 u69 69) 101),Z3328,Z179⟩,⟨(R u92 (R u76 Z599 76) 92),(R Z2196 u171 171),Z4007,(R u92 (R u76 Z599 76) 92)⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2425,(R Z4108 u36 36),(R u30 (R u21 Z1078 21) 30)⟩,⟨(R u32 Z1562 32),(R u121 Z2944 121),(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨Z333,(R u37 Z1969 37),Z3746,Z333⟩,⟨(R Z720 u94 94),Z2325,(R Z4032 u20 20),(R Z720 u94 94)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2590 u116 116),Z4131,(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u60 (R u57 Z3003 57) 60),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1799,Z3158,(R u65 Z31 65)⟩,⟨Z478,(R Z2058 u120 120),(R Z3943 u20 20),Z478⟩,⟨(R u85 (R u65 Z875 65) 85),Z2368,Z4056,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1381,(R Z2802 u120 120),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1869 u108 108) u116 116),Z3258,(R u65 Z116 65)⟩,⟨Z504,(R (R Z2141 u44 44) u170 170),Z3984,Z504⟩,⟨Z983,(R u15 Z2389 15),(R Z4090 u51 51),Z983⟩,⟨(R u32 (R u30 Z1512 30) 32),(R u121 Z2931 121),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩⟩,⟨⟨Z183,(R u37 Z1910 37),Z3500,Z183⟩,⟨Z651,(R Z2218 u108 108),(R Z4017 u20 20),Z651⟩,⟨(R u21 Z1131 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4114,(R u21 Z1131 21)⟩,⟨Z1592,(R u60 (R u57 Z2950 57) 60),Z1592,Z1592⟩⟩,⟨⟨Z401,(R u101 Z1995 101),Z3854,Z401⟩,⟨Z777,Z2340,Z4037,Z777⟩,⟨Z1235,(R Z2641 u116 116),Z4136,Z1235⟩,⟨Z1749,(R u121 Z3036 121),Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1809,(R Z3207 u94 94),(R u65 Z63 65)⟩,⟨(R u76 Z488 76),(R u57 Z2067 57),Z3948,(R u76 Z488 76)⟩,⟨Z924,Z2372,Z4063,Z924⟩,⟨(R u92 (R u76 Z1428 76) 92),Z2849,(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1882 37),Z3263,(R u65 Z127 65)⟩,⟨(R u76 Z542 76),(R Z2166 u108 108),Z3991,(R u76 Z542 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2399,Z4100,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u30 Z1519 30),(R u121 Z2936 121),(R u30 Z1519 30),(R u30 Z1519 30)⟩⟩,⟨⟨(R u76 Z187 76),(R u101 Z1936 101),Z3525,(R u76 Z187 76)⟩,⟨(R (R Z666 u69 69) u79 79),Z2222,(R (R Z4022 u20 20) u36 36),(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1159 85),(R Z2484 u108 108),Z4119,(R u85 Z1159 85)⟩,⟨(R (R Z1604 u79 79) u96 96),(R u121 Z2978 121),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩⟩,⟨⟨Z405,(R u101 Z2000 101),Z3899,Z405⟩,⟨(R u32 (R u15 Z787 15) 32),Z2346,Z4041,(R u32 (R u15 Z787 15) 32)⟩,⟨(R u121 Z1274 121),(R Z2645 u116 116),(R Z4143 u50 50),(R u121 Z1274 121)⟩,⟨Z1754,(R u121 Z3041 121),Z1754,Z1754⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2506472 ok2506472)
