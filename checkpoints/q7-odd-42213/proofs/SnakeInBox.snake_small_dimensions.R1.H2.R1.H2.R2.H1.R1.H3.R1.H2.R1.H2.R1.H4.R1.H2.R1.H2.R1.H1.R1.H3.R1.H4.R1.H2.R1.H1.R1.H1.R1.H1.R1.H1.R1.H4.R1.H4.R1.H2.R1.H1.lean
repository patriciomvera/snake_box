import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2690081 : Store4 := (node (node (node (node (node (lf 57349) (lf 8781505959783715618958) (lf 15101304993) (lf 57349)) (node (lf 7674566190327676371080) (lf 106115288719541) (lf 132507191877809) (lf 7674566190327676371080)) (node (lf 8117288054694580748428) (lf 4228309023) (lf 3227907) (lf 8117288054694580748428)) (node (lf 30239321546759) (lf 1071971074416623758) (lf 125354795368476) (lf 30239321546759))) (node (node (lf 11074117765) (lf 97318390276241) (lf 1108016365720846534) (lf 11074117765)) (node (lf 29139004497941) (lf 12819341499) (lf 2023651) (lf 29139004497941)) (node (lf 18144022437905) (lf 141300197744817) (lf 3326251) (lf 18144022437905)) (node (lf 22542605918217) (lf 132505178579089) (lf 123156577386536) (lf 22542605918217))) (node (node (lf 7305658333200028598407) (lf 12550840499) (lf 68727060930605) (lf 7305658333200028598407)) (node (lf 47832447000599) (lf 68723839311917) (lf 1024123) (lf 47832447000599)) (node (lf 123705863954589) (lf 15503909063) (lf 3178845) (lf 123705863954589)) (node (lf 1417261) (lf 1843353) (lf 125357211287616) (lf 1417261))) (node (node (lf 10268844169) (lf 9002857885867424645268) (lf 7584211047) (lf 10268844169)) (node (lf 17593863946248) (lf 139101174472885) (lf 9445872513899808129212) (lf 17593863946248)) (node (lf 55528894275589) (lf 6241787981) (lf 86871082516496) (lf 55528894275589)) (node (lf 8707709976289488437388) (lf 123709890977949) (lf 131956831289446) (lf 8707709976289488437388)))) (node (node (node (lf 9798992004) (lf 35737416605737) (lf 6913040483) (lf 9798992004)) (node (lf 5570224147) (lf 106115288719513) (lf 1153054011731607728) (lf 5570224147)) (node (lf 8117414157133615890572) (lf 106115691372719) (lf 3350935) (lf 8117414157133615890572)) (node (lf 10847144907794660253702) (lf 62128917192721) (lf 98966650126366) (lf 10847144907794660253702))) (node (node (lf 7231862348606289805445) (lf 106114751733905) (lf 1108016365720617126) (lf 7231862348606289805445)) (node (lf 99516339658901) (lf 16845856923) (lf 2056403) (lf 99516339658901)) (node (lf 18143888220177) (lf 9445602264933595545760) (lf 3211583) (lf 18143888220177)) (node (lf 6789194545579406164104) (lf 132506252353681) (lf 1474612) (lf 6789194545579406164104))) (node (node (lf 13745036271621) (lf 1482805) (lf 132507057823949) (lf 13745036271621)) (node (lf 100615985488019) (lf 68723570810909) (lf 16980599003) (lf 100615985488019)) (node (lf 123708011454623) (lf 1630405) (lf 3342691) (lf 123708011454623)) (node (lf 4094009381) (lf 745555) (lf 1835104) (lf 4094009381))) (node (node (lf 95118293082253) (lf 30239925518358) (lf 13503521126143398363182) (lf 95118293082253)) (node (lf 87421711769747) (lf 103915996946589) (lf 909375) (lf 87421711769747)) (node (lf 125905692598437) (lf 15906513101) (lf 131951059927056) (lf 125905692598437)) (node (lf 7449485359) (lf 139103322218653) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 91882494582086001678942224) (lf 1099008066820260036) (lf 2483101701)) (node (lf 14161191059) (lf 106115288604825) (lf 679987) (lf 14161191059)) (node (lf 87421577519247) (lf 105015642808479) (lf 3227941) (lf 87421577519247)) (node (lf 100616656707719) (lf 14027448465) (lf 117658348077086) (lf 100616656707719))) (node (node (lf 4764803079) (lf 8855301943827497320616) (lf 843817) (lf 4764803079)) (node (lf 810731505810817156) (lf 35738222026781) (lf 1728691) (lf 810731505810817156)) (node (lf 53328528777233) (lf 15369609413) (lf 3244363) (lf 53328528777233)) (node (lf 828759099802173576) (lf 14430134419) (lf 117659958689846) (lf 828759099802173576))) (node (node (lf 92919001325703) (lf 32988905898004) (lf 132507057627309) (lf 92919001325703)) (node (lf 118208171532423) (lf 106115557187765) (lf 2072701) (lf 118208171532423)) (node (lf 123708011454617) (lf 1712265) (lf 3211631) (lf 123708011454617)) (node (lf 12685025453) (lf 68725987057755) (lf 2064508) (lf 12685025453))) (node (node (lf 9961593105864873598982) (lf 101717107859607) (lf 131957436039342) (lf 9961593105864873598982)) (node (lf 981886983952621714) (lf 1564735) (lf 141304224555201) (lf 981886983952621714)) (node (lf 99517413499013) (lf 15906480269) (lf 126454038577176) (lf 99517413499013)) (node (lf 12819243183) (lf 794711) (lf 12819243183) (lf 12819243183)))) (node (node (node (lf 9463472261) (lf 106114751783057) (lf 1099008066820014244) (lf 9463472261)) (node (lf 1220629) (lf 4228358203) (lf 2007267) (lf 1220629)) (node (lf 855771900802187406) (lf 35738289143840) (lf 3195179) (lf 855771900802187406)) (node (lf 819750800968704134) (lf 16174948557) (lf 131951999451166) (lf 819750800968704134))) (node (node (lf 13355786375) (lf 3557187603) (lf 1621357445350457384) (lf 13355786375)) (node (lf 30238650343447) (lf 35738221977645) (lf 16443547829) (lf 30238650343447)) (node (lf 53330676293657) (lf 1630279) (lf 3162451) (lf 53330676293657)) (node (lf 1433773) (lf 47834259308566) (lf 138550679928886) (lf 1433773))) (node (node (lf 9731907717) (lf 9002857885867424759972) (lf 1080994217999302828) (lf 9731907717)) (node (lf 18143619768341) (lf 139100906021045) (lf 68726725247036) (lf 18143619768341)) (node (lf 29140078370853) (lf 1794253) (lf 3252619) (lf 29140078370853)) (node (lf 11611185293) (lf 68725718491165) (lf 131955757547606) (lf 11611185293))) (node (node (lf 927828394321764486) (lf 9076653869361651925142) (lf 7584210993) (lf 927828394321764486)) (node (lf 121506572230797) (lf 4362592303) (lf 141304157438144) (lf 121506572230797)) (node (lf 1026915284316102788) (lf 909391) (lf 105563585773596) (lf 1026915284316102788)) (node (lf 11745419407) (lf 712783) (lf 11745419407) (lf 11745419407))))) (node (node (node (node (lf 141838207991812) (lf 1450033) (lf 17248821457) (lf 141838207991812)) (node (lf 7674638256168252850316) (lf 101717107974313) (lf 1153054011731837136) (lf 7674638256168252850316)) (node (lf 8117414157133615939732) (lf 96111964126363120197550110) (lf 3252619) (lf 8117414157133615939732)) (node (lf 30239724199943) (lf 1712209) (lf 126454307012636) (lf 30239724199943))) (node (node (lf 11074183301) (lf 106114751766673) (lf 1108016365720846502) (lf 11074183301)) (node (lf 29138736029701) (lf 16845873339) (lf 2023635) (lf 29138736029701)) (node (lf 35736342749209) (lf 141300197695665) (lf 3178801) (lf 35736342749209)) (node (lf 26940786647049) (lf 16175079633) (lf 125355600674856) (lf 26940786647049))) (node (node (lf 1122313) (lf 12148170899) (lf 68726792429613) (lf 1122313)) (node (lf 100615582834835) (lf 68723839311901) (lf 8389615707) (lf 100615582834835)) (node (lf 106113677910169) (lf 15503777927) (lf 3293533) (lf 106113677910169)) (node (lf 3288703013) (lf 15034138776) (lf 126456722931776) (lf 3288703013))) (node (node (lf 11342585993) (lf 1499191) (lf 7584210991) (lf 11342585993)) (node (lf 17593863929864) (lf 106115557073053) (lf 9335178535360133824700) (lf 17593863929864)) (node (lf 10773348923201055662084) (lf 7315529805) (lf 1179664) (lf 10773348923201055662084)) (node (lf 1433647) (lf 139103053766813) (lf 1433647) (lf 1433647)))) (node (node (node (lf 1089541) (lf 35737416605713) (lf 194620404039779) (lf 1089541)) (node (lf 10134659219) (lf 106115288703145) (lf 1153054011597390000) (lf 10134659219)) (node (lf 1302559) (lf 106115691372703) (lf 3244303) (lf 1302559)) (node (lf 100617059377319) (lf 12396716465226540220432) (lf 100066161770526) (lf 100617059377319))) (node (node (lf 1105927) (lf 132504104607913) (lf 843877) (lf 1105927)) (node (lf 99516071190661) (lf 9224227824150620029082) (lf 2056371) (lf 99516071190661)) (node (lf 35736342732825) (lf 9445602264933595480224) (lf 3342663) (lf 35736342732825)) (node (lf 828759099802173604) (lf 5839151123) (lf 123157382692916) (lf 828759099802173604))) (node (node (lf 22541666164741) (lf 32988906012708) (lf 132507057823917) (lf 22541666164741)) (node (lf 118208171532435) (lf 68723570745373) (lf 16980598971) (lf 118208171532435)) (node (lf 88521223381137) (lf 1712327) (lf 3228009) (lf 88521223381137)) (node (lf 7315234853) (lf 14698569883) (lf 1867876) (lf 7315234853))) (node (node (lf 112710479126669) (lf 34088551759894) (lf 132507192058063) (lf 112710479126669)) (node (lf 102815008792731) (lf 139100905971885) (lf 8188182590) (lf 102815008792731)) (node (lf 99517145063557) (lf 15906480325) (lf 92369177608216) (lf 99517145063557)) (node (lf 4228243495) (lf 139103053652125) (lf 4228243495) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 106114751783081) (lf 1099008066820260004) (lf 4630585349)) (node (lf 14161207443) (lf 833265998702641304) (lf 67076786634802) (lf 14161207443)) (node (lf 7010483411371519295630) (lf 864796144299262110) (lf 3211559) (lf 7010483411371519295630)) (node (lf 127005875314855) (lf 132506252353743) (lf 123155906297886) (lf 127005875314855))) (node (node (lf 2617434119) (lf 1466419) (lf 925797) (lf 2617434119)) (node (lf 1237015) (lf 68723839311931) (lf 9224480056518695862450) (lf 1237015)) (node (lf 53330676293661) (lf 13758931077) (lf 3293515) (lf 53330676293661)) (node (lf 828759099802157192) (lf 14698569875) (lf 123157516910646) (lf 828759099802157192))) (node (node (lf 11342520455) (lf 103916265447589) (lf 139104127590605) (lf 11342520455)) (node (lf 118209782210711) (lf 106115557187741) (lf 68727664902236) (lf 118209782210711)) (node (lf 123708011454609) (lf 114362498449544) (lf 3244399) (lf 123708011454609)) (node (lf 11879686285) (lf 68725987057741) (lf 123159664394326) (lf 11879686285))) (node (node (lf 87420906365063) (lf 135802505322663) (lf 131407076245678) (lf 87420906365063)) (node (lf 1286173) (lf 4362592315) (lf 141303419248833) (lf 1286173)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 86871887822876) (lf 125906229502117)) (node (lf 11879702671) (lf 794703) (lf 11879702671) (lf 11879702671)))) (node (node (node (lf 10000343173) (lf 132504104607919) (lf 1892455) (lf 10000343173)) (node (lf 15944596496403) (lf 4094124083) (lf 2007251) (lf 15944596496403)) (node (lf 855771900802154638) (lf 35738289045536) (lf 3244331) (lf 855771900802154638)) (node (lf 1035923583082487942) (lf 14027432081) (lf 105564391079976) (lf 1035923583082487942))) (node (node (lf 10134610055) (lf 3959873587) (lf 1941613) (lf 10134610055)) (node (lf 47830836387863) (lf 35738221977629) (lf 16577781975) (lf 47830836387863)) (node (lf 53330676293649) (lf 1468229558850871302) (lf 3227987) (lf 53330676293649)) (node (lf 1532077) (lf 1108003719927611542) (lf 1572928) (lf 1532077))) (node (node (lf 92919001325701) (lf 9002857885867424759956) (lf 1135039063399170220) (lf 92919001325701)) (node (lf 18143619751945) (lf 139100906021021) (lf 9445872513900345131228) (lf 18143619751945)) (node (lf 29139809902597) (lf 1794255) (lf 3187075) (lf 29139809902597)) (node (lf 15906218149) (lf 12839366271999406604316) (lf 125359358771296) (lf 15906218149))) (node (node (lf 927837190414786694) (lf 9076626847213796245654) (lf 62129856716849) (lf 927837190414786694)) (node (lf 121506840682645) (lf 4362592287) (lf 141303352131776) (lf 121506840682645)) (node (lf 1026919682631049348) (lf 16040730831) (lf 1277980) (lf 1026919682631049348)) (node (lf 16040452263) (lf 712735) (lf 16040452263) (lf 16040452263))))) (node (node (node (node (lf 1106053) (lf 35737416622121) (lf 1153045214430625952) (lf 1106053)) (node (lf 7674638256168252850312) (lf 101717107974297) (lf 1153054011731837104) (lf 7674638256168252850312)) (node (lf 8117414157133615939724) (lf 106115691405495) (lf 3293443) (lf 8117414157133615939724)) (node (lf 56628540203047) (lf 62128917192781) (lf 131951865233436) (lf 56628540203047))) (node (node (lf 13221666949) (lf 132504104607917) (lf 1071983720075411622) (lf 13221666949)) (node (lf 99516071190675) (lf 16845889723) (lf 2023603) (lf 99516071190675)) (node (lf 35736342749201) (lf 7121298999747529801888) (lf 3178813) (lf 35736342749201)) (node (lf 2751766537) (lf 15101206673) (lf 126455112319016) (lf 2751766537))) (node (node (lf 13745036271623) (lf 12550856883) (lf 13429734148748914294828) (lf 13745036271623)) (node (lf 100615985504407) (lf 33538661785629) (lf 8389615675) (lf 100615985504407)) (node (lf 106113677910161) (lf 127008023109831) (lf 3342685) (lf 106113677910161)) (node (lf 4094042157) (lf 1794139) (lf 131954281152576) (lf 4094042157))) (node (node (lf 11342651529) (lf 34088551858214) (lf 7449927759) (lf 11342651529)) (node (lf 6789122479188201341064) (lf 139101174472877) (lf 9445872510601273245884) (lf 6789122479188201341064)) (node (lf 99517413531813) (lf 7315628109) (lf 123154966773776) (lf 99517413531813)) (node (lf 3288719399) (lf 139103322218701) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 872488965) (lf 62126769446957) (lf 15504023779) (lf 872488965)) (node (lf 10403094675) (lf 106115288703129) (lf 1007667) (lf 10403094675)) (node (lf 88521357615255) (lf 106115691307167) (lf 3244315) (lf 88521357615255)) (node (lf 96218610196615) (lf 15101206735) (lf 105563719991326) (lf 96218610196615))) (node (node (lf 1543577607) (lf 132503030800529) (lf 925799) (lf 1543577607)) (node (lf 99516339626117) (lf 1548349) (lf 1859795) (lf 99516339626117)) (node (lf 53328528777241) (lf 9445602264933327044768) (lf 3162443) (lf 53328528777241)) (node (lf 792726454291169416) (lf 1522266157846519826) (lf 105565330604086) (lf 792726454291169416))) (node (node (lf 22541666230281) (lf 32988906012692) (lf 139104396091597) (lf 22541666230281)) (node (lf 118209782145171) (lf 95507501207548606221221916) (lf 16846119099) (lf 118209782145171)) (node (lf 123705863938193) (lf 14027382921) (lf 3178861) (lf 123705863938193)) (node (lf 7315365933) (lf 1126020867820241050) (lf 1884262) (lf 7315365933))) (node (node (lf 918828891648401540) (lf 105015777091751) (lf 132507192058031) (lf 918828891648401540)) (node (lf 120407194837147) (lf 139100905971869) (lf 141304224686305) (lf 120407194837147)) (node (lf 125906229469349) (lf 15906611405) (lf 1245208) (lf 125906229469349)) (node (lf 7449468967) (lf 1008927827197264028) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 1409392645) (lf 97318524493969) (lf 1062975421309026468) (lf 1409392645)) (node (lf 14161240211) (lf 864792845495894168) (lf 2023669) (lf 14161240211)) (node (lf 720663361889681550) (lf 1581121) (lf 3227943) (lf 720663361889681550)) (node (lf 127005875364007) (lf 123709085573265) (lf 125354929586206) (lf 127005875364007))) (node (node (lf 10134560903) (lf 3691421747) (lf 827433) (lf 10134560903)) (node (lf 30238247673875) (lf 33539064504349) (lf 16980549861) (lf 30238247673875)) (node (lf 35736342700049) (lf 15369543813) (lf 3342667) (lf 35736342700049)) (node (lf 385069) (lf 119861130453138) (lf 125356540198966) (lf 385069))) (node (node (lf 84122371432581) (lf 101716973625493) (lf 139104127590573) (lf 84122371432581)) (node (lf 118209782145159) (lf 139101174472891) (lf 68727664902204) (lf 118209782145159)) (node (lf 8264866511433774596240) (lf 181425459019852) (lf 3285391) (lf 8264866511433774596240)) (node (lf 15906250925) (lf 53332555702301) (lf 125358687682646) (lf 15906250925))) (node (node (lf 96217938927759) (lf 7010591510958326464662) (lf 1974385) (lf 96217938927759)) (node (lf 86322065875085) (lf 35738356211759) (lf 141304157569248) (lf 86322065875085)) (node (lf 125906229436549) (lf 663631) (lf 92369446043676) (lf 125906229436549)) (node (lf 16040468655) (lf 794655) (lf 16040468655) (lf 16040468655)))) (node (node (node (lf 11074084997) (lf 132503030849681) (lf 56631493189671) (lf 11074084997)) (node (lf 29138736029715) (lf 8254890043) (lf 2007219) (lf 29138736029715)) (node (lf 1318945) (lf 35738154827808) (lf 3260715) (lf 1318945)) (node (lf 1035927981531652230) (lf 132506252353741) (lf 1376296) (lf 1035927981531652230))) (node (node (lf 11208351879) (lf 3691405331) (lf 68727060930661) (lf 11208351879)) (node (lf 30238247673863) (lf 68723839311925) (lf 16577781943) (lf 30238247673863)) (node (lf 88521357631633) (lf 14430101703) (lf 3277139) (lf 88521357631633)) (node (lf 1532079) (lf 1843415) (lf 117660629778496) (lf 1532079))) (node (node (lf 11342520453) (lf 9002839869819446395028) (lf 1135037413527748780) (lf 11342520453)) (node (lf 17593863946260) (lf 106115557138605) (lf 9445872513900345131196) (lf 17593863946260)) (node (lf 55528894308389) (lf 14631420108) (lf 3219847) (lf 55528894308389)) (node (lf 15906349229) (lf 12839492374438441861148) (lf 126458870415456) (lf 15906349229))) (node (node (lf 2951623176328392572936) (lf 9076653869361651826838) (lf 508967238280806448) (lf 2951623176328392572936)) (node (lf 121506572181645) (lf 4228341815) (lf 3162371) (lf 121506572181645)) (node (lf 1368103) (lf 16040714439) (lf 117658213859356) (lf 1368103)) (node (lf 16040583343) (lf 1843297) (lf 16040583343) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 62126769446959) (lf 1859683) (lf 1204357)) (node (lf 7674638256168252833928) (lf 106115288719529) (lf 1085498367919390896) (lf 7674638256168252833928)) (node (lf 8117414155484147122316) (lf 106115691405471) (lf 3326211) (lf 8117414155484147122316)) (node (lf 56628540137479) (lf 53331750395921) (lf 92369580261406) (lf 56628540137479))) (node (node (lf 13221798021) (lf 132503030833297) (lf 1108012517094375590) (lf 13221798021)) (node (lf 99516339626131) (lf 12550824091) (lf 2056419) (lf 99516339626131)) (node (lf 53330676293663) (lf 9445602264933595545776) (lf 3277117) (lf 53330676293663)) (node (lf 101716168335525) (lf 16174948497) (lf 105565196386356) (lf 101716168335525))) (node (node (lf 22541666164743) (lf 12282388627) (lf 139104396091621) (lf 22541666164743)) (node (lf 100615582834823) (lf 68723570810925) (lf 1007675) (lf 100615582834823)) (node (lf 123705863954577) (lf 1035945575865442438) (lf 3318163) (lf 123705863954577)) (node (lf 7315267629) (lf 761947) (lf 1753174) (lf 7315267629))) (node (node (lf 86321394720901) (lf 34088551858198) (lf 7449927727) (lf 86321394720901)) (node (lf 10404368998033204142098) (lf 139101174472861) (lf 1007679) (lf 10404368998033204142098)) (node (lf 95119098552453) (lf 3984911095072614285324) (lf 125353990062096) (lf 95119098552453)) (node (lf 4228259887) (lf 123709890863261) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 62126769446929) (lf 1876069) (lf 1409359877)) (node (lf 12013707411) (lf 101716973658265) (lf 811091) (lf 12013707411)) (node (lf 88521357582479) (lf 105015911309471) (lf 3178789) (lf 88521357582479)) (node (lf 127005338443943) (lf 16174948559) (lf 1294366) (lf 127005338443943))) (node (node (lf 2617319431) (lf 132504104607889) (lf 7584145449) (lf 2617319431)) (node (lf 702645114753925252) (lf 35738222026805) (lf 1859763) (lf 702645114753925252)) (node (lf 35736342732817) (lf 9445602263833815416992) (lf 3195211) (lf 35736342732817)) (node (lf 828755251310133384) (lf 14698602707) (lf 1490998) (lf 828755251310133384))) (node (node (lf 9731907719) (lf 29140413874196) (lf 139104396091565) (lf 9731907719)) (node (lf 100615985488007) (lf 95509714816837451367415836) (lf 138555311210682) (lf 100615985488007)) (node (lf 123708011454621) (lf 1630345) (lf 3309933) (lf 123708011454621)) (node (lf 11879686309) (lf 1810525) (lf 1966192) (lf 11879686309))) (node (node (lf 918828892453707908) (lf 105015777091735) (lf 131957436235982) (lf 918828892453707908)) (node (lf 120409073901723) (lf 139100905906333) (lf 141304224686273) (lf 120409073901723)) (node (lf 125905424130181) (lf 14832738445) (lf 125354526933016) (lf 125905424130181)) (node (lf 11879702695) (lf 794715) (lf 11879702695) (lf 11879702695)))) (node (node (node (lf 2483200005) (lf 132503030849705) (lf 1099004218327990436) (lf 2483200005)) (node (lf 7748434236364146507923) (lf 864792845361676440) (lf 2056437) (lf 7748434236364146507923)) (node (lf 855771900802187414) (lf 35738289143856) (lf 3162411) (lf 855771900802187414)) (node (lf 127005875298439) (lf 132505178595473) (lf 126454441230366) (lf 127005875298439))) (node (node (lf 11208302727) (lf 3959857203) (lf 925737) (lf 11208302727)) (node (lf 47830433718291) (lf 68723570860085) (lf 16980549813) (lf 47830433718291)) (node (lf 53328528744465) (lf 125358017388676) (lf 3293521) (lf 53328528744465)) (node (lf 163831125229612) (lf 1761367) (lf 131953610063926) (lf 163831125229612))) (node (node (lf 92918464454789) (lf 6936804533563976614036) (lf 139104127393965) (lf 92918464454789)) (node (lf 1253401) (lf 103916399665309) (lf 68727664771132) (lf 1253401)) (node (lf 1351717) (lf 1695949) (lf 3342703) (lf 1351717)) (node (lf 12684992677) (lf 68725987057693) (lf 126458199326806) (lf 12684992677))) (node (node (lf 113810124972175) (lf 9076653869361651925158) (lf 62129856946225) (lf 113810124972175)) (node (lf 103914386186381) (lf 4362592311) (lf 141304157569216) (lf 103914386186381)) (node (lf 810742502202318980) (lf 647239) (lf 100066027552796) (lf 810742502202318980)) (node (lf 12819226791) (lf 745559) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 10000375941) (lf 106114751766697) (lf 61029808136231) (lf 10000375941)) (node (lf 15944596496389) (lf 4501284810151336230938) (lf 2056439) (lf 15944596496389)) (node (lf 35736342749213) (lf 106115691323553) (lf 3309867) (lf 35736342749213)) (node (lf 1384489) (lf 123709085556881) (lf 117659019165736) (lf 1384489))) (node (node (lf 11208417415) (lf 12282405043) (lf 68727060930637) (lf 11208417415)) (node (lf 47830433718279) (lf 35738221912093) (lf 16577650871) (lf 47830433718279)) (node (lf 106113677910173) (lf 15503843527) (lf 3342675) (lf 106113677910173)) (node (lf 12483674284) (lf 1761433) (lf 123158187999296) (lf 12483674284))) (node (node (lf 92919001391241) (lf 9002857884217955877012) (lf 1957999) (lf 92919001391241)) (node (lf 13745371906056) (lf 106115557138589) (lf 9445872513900345000124) (lf 13745371906056)) (node (lf 55528894341157) (lf 1679437) (lf 85771570872336) (lf 55528894341157)) (node (lf 15906218125) (lf 139103322218715) (lf 126459138850916) (lf 15906218125))) (node (node (lf 6493974569610265067656) (lf 9076653868811560468630) (lf 141303419363565) (lf 6493974569610265067656)) (node (lf 6936696433977169445004) (lf 4228309039) (lf 3187075) (lf 6936696433977169445004)) (node (lf 30239724216359) (lf 16040714383) (lf 123155772080156) (lf 30239724216359)) (node (lf 16040452239) (lf 53332488618016) (lf 16040452239) (lf 16040452239))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d613a84a504f9 0x95e12b849d04c1 0x5c6056817105d2 0x95a13ec23f04f1) (w 0x13822f1c0ad02d6 0x1062270c4e5092e 0x99220ac4150932 0x58c0db82ff02fe)) (q (w 0x13fc281850f0a36 0x106600184fd0a02 0x108a03dc1ff00f5 0x99a0ffc4a5095e) (w 0x8d413344e5891a 0x3a405380fe8bcb 0x17a6050824c8bcf 0x173c2e884470b95))) (q (q (w 0xc1c18681be8bd7 0x14be2ae852e860f 0x109a2f6c3c10b91 0x16b41a084bb0326) (w 0x166e2de859b0b86 0x15b22d6c235049d 0x130427545c38bda 0x17c621585da8bdf)) (q (w 0x6fa2f9c4a504b5 0xbdc18d45f5843e 0x17e6115832e8bef 0x16a22fdc44709c1) (w 0x151c29945fd896e 0x17fe0db83550a3e 0x96a300c19104f5 0x8ac19346038486)))) (q (q (q (w 0x181e1f885c68c0b 0x1482304c2e109bd 0x15f2290c1b70a12 0x12dc26f460b87e2) (w 0x132c0df460d85da 0x18460e781be8c1f 0x184e1f5844d09c1 0x9d230ac2ed04b5)) (q (w 0x5940d946178316 0x5442dd4619843e 0x5442de461b8b92 0x10ac2e6461d8ba6) (w 0x6da310c5cb0c3f 0x12fc13d451f8a3e 0x8fc25b86148c47 0x189611581b08c2b))) (q (q (w 0x932313c2f70631 0x130426b4629846a 0x18b626084d48c57 0x1542317c4cd0965) (w 0x14be23483550a5e 0xc28d85590a01 0x105c0ed845a8aa3 0xbac0df46318822)) (q (w 0x8d4125463385b2 0x18de02b81b28c6b 0x18e607683e30799 0x99231dc4530821) (w 0xbbc0df463d846a 0x941b942db85b6 0xdce2848506804b 0x6fa283c243012d))))) (q (q (q (q (w 0x97412d830f03ae 0x12ca284c23f04fa 0x29c301463f848a 0x190612281be8c07) (w 0x134a30ac0ad0c29 0xbdc31e46438982 0x191e18283288c8b 0xcbc19682e3060d)) (q (w 0x14040014649827e 0x7bc19545018a06 0xda422e450383ee 0x45a1b4c4850912) (w 0x134070411781d6 0xfc41fa85908c97 0x18be1d7862e8b23 0x654320c64104f1))) (q (q (w 0x193e11f82588c9b 0x6da328c18f037d 0x146c0db45518aa2 0x14c629883548a37) (w 0x6fa329c2d1037d 0x97a32ac2e905ae 0x75c12d46578956 0x196e22a84128cb3)) (q (w 0x13f627f84fd0005 0x38a27fc23504d1 0x123426b465d8146 0x198611380828cbf) (w 0x25a331c3f10b3d 0xa9c259466581d2 0xb1c26a42a78552 0x7e403f42a98882)))) (q (q (q (w 0x194e16e86528ccf 0x19a619683290432 0x962335c08b015d 0x75426e84ab039e) (w 0x19b603a8084839f 0x6fa337c0bb0b1d 0x962169c2d305c6 0xb8e0dd824102f2)) (q (w 0x17fa338c37d08e1 0x108a232c46508ce 0xc241694673881a 0x191a33ac32d065e) (w 0x89410d81bf05a6 0x89418346478cea 0x135233ac329065e 0x2cc13d443d887a))) (q (q (w 0xc1c0f7832c8cef 0xc1a33cc2dd0ca6 0x88e194832f0446 0xc1c10c80750401) (w 0x88c16e86530cf2 0xc2411281be8433 0x19e6194832f060a 0xaaa33dc19504ed)) (q (w 0x7412b467d81d6 0x3ac081467f8036 0x1a0e22384dc8d03 0x11862e784610b99) (w 0x109a308c1f10c21 0x90430840398072 0x986197825b04c2 0x184624c84af04b1)))))) (q (q (q (q (q (w 0xdcc00146858826 0x103425d842686e7 0x1a2610d86528d0f 0x194a345c03704f5) (w 0x1a36197832d0612 0x212347c0750235 0xa84189469180e6 0x12e40ba825c8d27)) (q (w 0x1a5e0fd82768d2b 0x8fc13e81f704f5 0x127c26581bf0d33 0x19ee25e867a8d37) (w 0x1a4a34ec4bd04f9 0x972349c27d0d32 0xea404346598cb2 0x1a6428486928d3f))) (q (q (w 0xe02284c23f04b6 0xc1c196438180ee 0xcc420846938292 0xb540df46a18892) (w 0x103421046a385ca 0x1a3434486788d4b 0xb74112832e8d13 0xb8413083288d1b)) (q (w 0x840ec817884c3 0x1ee1bf807a8d4f 0x196a30cc28b0c31 0xbac0e7465b896a) (w 0x193625e864c839f 0x862111c1450445 0x14140014219828a 0x141628b81b68007)))) (q (q (q (w 0x6da28bc519036d 0x14b41aa41b78a3a 0x147629983548a33 0xeb21aac53506a9) (w 0x14f41d6452d8a76 0x14d629f83ac8a67 0x102a1d6c5390759 0x156c282440b8a92)) (q (w 0x14662ad85188a0b 0x145a1d6c55b0759 0x156428845178aba 0x14562ac85148a23) (w 0x14b229cc5590a95 0x15540db452d8ab2 0x14de2a38536836f 0xa29dc5470a85))) (q (q (w 0x151c28e40038a8e 0x73e25b81ce8a3b 0x154229ec64d04e9 0x109a29fc239046e) (w 0x151e0c98543897a 0x15262da84330b6d 0x152e2e584330b9d 0xcb22aac1930845)) (q (w 0x117c27545598612 0x157601182588ab7 0x6fc171c2e30482 0xcbc19481cf03e2) (w 0x76c22c426184c2 0x137426f825906da 0x183a1b6c49f094a 0x183e27084df03aa))))) (q (q (q (q (w 0x98617084b704c1 0x96c01181db02f1 0x138426f84ab04b2 0x904171825a8c9b) (w 0x1aa605a850085c7 0xebe26483af0c71 0x90c1d880cb012d 0x99a04bc0a701d2)) (q (w 0x9e2065c0b5047a 0x8fc14080d30616 0xa04327423d897e 0x1aae24882668c73) (w 0x149a356c4cb09bd 0xa167c2cf036e 0x1234132409b8136 0x19c02c80868a4f))) (q (q (w 0x1a4602786908d5f 0x21a358c2810649 0x19c02c835d0722 0x1ad614082788d67) (w 0x1aa2358c30b0d61 0x2e413346a9817a 0x1ae6260843c8d6f 0xb3235dc5d10b96)) (q (w 0x8ec24942cd8a4a 0x1af626284d68a4b 0x1afe0f381e909d5 0x95c12f823f0529) (w 0x79429386be852b 0xa0412d452783ce 0x79413546c1847e 0x71426c41e583ce)))) (q (q (q (w 0x1af615986bc8d87 0x1b1625b82e10d81 0xa0425b82e10c9d 0x1b2622783068d8f) (w 0x97c365c4ab09bd 0xd0421046cd896e 0x110c0e284d48d9f 0x1b4617983188887)) (q (w 0x1b0a35ac23f0d69 0xbe418d46c3838e 0x1b560d082688da7 0x1ad236bc4b70ba1) (w 0x34c13f46d9897e 0x1b7626384ea8db7 0x1b7e28e854f0889 0x172a370c55708d1))) (q (q (w 0xacc36846e3886a 0x814104851e8da3 0x11b40ca84228dcb 0x1ba621a85d48dcf) (w 0x1bae11781450655 0x1372376c2a305c5 0xfbc28e46ef8996 0xfbc29846f187e6)) (q (w 0x7f432946f387e6 0x51411182190cd2 0x88e1c383fe8433 0x19a6112821b037d) (w 0x1bd61dd84ad084d 0x8662c782190ac5 0x96a19ec33d06b9 0x1d4041455d8aba))))))) (q (q (q (q (q (q (w 0xdec23846f7843a 0x1bee02181ac8df3 0xbd437ec18504c9 0x1aa40c3826885eb) (w 0x61e28f851b0006 0x6604280190105 0x9da105c20b0639 0x5ac0d946ff8316)) (q (w 0x1c0e15e84d48e03 0x1ba382c54d0889 0x74c00f836f01fa 0x136a00fc081010a) (w 0x111c26d406f89da 0x1a8c334855881fb 0xe20e9c67905aa 0x13bc0e94039806e))) (q (q (w 0x7e425e819a83a7 0x112c0b9841283f3 0x19e6206841286df 0x66a34bc1fd0d2d) (w 0x8f42c3419b807e 0x122a331c66307ea 0x1b0c18e47078746 0x3041dc46c38582)) (q (w 0x17e614585f88e13 0xffa385c2f704cd 0x28406e470d825a 0xcfc210470f825a) (w 0xa7614e85248e23 0x1034292c4bb0d9d 0x1c4e17384e08d9f 0x1c560b6828b04ad)))) (q (q (q (w 0x1ade18082350d6d 0x104a38bc14f0809 0x5f41354719888e 0x1c7618383248e37) (w 0xc6207ec4b501f9 0x134071471f8246 0x6ac0fb832c8e43 0x1bbe22386ee83ef)) (q (w 0x1822391c1df08b5 0x12d4341460989e2 0x1c9617b83168d07 0x1c9e25d83410851) (w 0x304385c2350e15 0xe8403580868e53 0x122c1bd84848743 0x1cb620684108e57))) (q (q (w 0x9ea397c4ed0bf5 0x8cc12647318326 0x8fc25c825c8e67 0x5b4052825c8e6b) (w 0xaf418c47378972 0x29405580088e73 0x1cee0fa8470814b 0x1cf60b6824104b1)) (q (w 0x9da2fac2130be9 0x12f431f473f897a 0xbf417f85fe8c7f 0x9e01381768e83) (w 0xe020bbc40d0a8d 0x49c2b043818722 0xa840df47438276 0x1d1626f84db03ba))))) (q (q (q (q (w 0x39229fc53f0499 0x8840d6474780c2 0x137202bc05702ce 0x1d2624c84a705ce) (w 0x180237fc3090dfd 0x4ac06e460181aa 0x19ce0ca86728e97 0x1372343c3410d0d)) (q (w 0x196a3a6c3e508b2 0x50c194474f82e6 0x1a160b686848ea3 0x1c723a9c1650355) (w 0xb4439e47558286 0x38a39ec28b0972 0x59c0d947578252 0x1d6e12282768eb3))) (q (q (w 0x11661b881df08b1 0x19b23a8c2910ea1 0x12f4339475d842a 0x1d7e122867c8ce7) (w 0x1214245837b08e5 0x11341ce848a86f7 0x11ce1738612889b 0x1c8a3b0c2030909)) (q (w 0x13bc239437186e2 0x1bbe25a86ee88e7 0x1802304c4b70c11 0xa3c39b4601897e) (w 0x1a1625c86848e47 0xdb2344c2810d11 0x12dc326436d892a 0x7de10981f68c9b)))) (q (q (q (w 0x109621284a10851 0x177a214c2430e45 0x16b22efc431086a 0x594363472382ba) (w 0x26e04f809a8e6f 0x138404fc4590211 0x1d8e0b0824e88b3 0x424003814101e1)) (q (w 0x1e3538179020e 0x3c626483e30c19 0x1012083c5370a9d 0xa6c13245378746) (w 0x30406f42658532 0x153e0fa86f88537 0x10123b2c3e909c5 0x14ca1cec39d07ce))) (q (q (w 0x4d410543c98792 0x14ce0a381148417 0xcea272c4e509d5 0xfe42ff433b8a56) (w 0xe541ae452b87ee 0xbec38f4767873e 0x1556206855485f7 0x1c7e1f583e306b9)) (q (w 0x6143b4c2ff0c79 0xe8c223848a830b 0x138426483ec8ed7 0x574127476d89ba) (w 0x6c400e81aa8edf 0x1dce050857a8ee3 0xf6a3bac2850d31 0x193a3bbc5190a82)))))) (q (q (q (q (q (w 0x7a423447798506 0x2ac142869488d3 0x1cc625e87308ef7 0x1df611a80c104cd) (w 0x10923bfc4bd0aa9 0x48407047818672 0x110622085fe8243 0x1e0e13b819b04f1)) (q (w 0x8fc35a819b04ed 0x1e16274826a8337 0x1c2219dc3730675 0x10423c3c2690922) (w 0x124a013c413004e 0xab418e43ab8756 0x30435587088f13 0x1e2e11f82768d57))) (q (q (w 0x1e3615782b90a41 0x1e3e17880b304fd 0x155a3c8c1390635 0xf4423245578a42) (w 0x1e4e0ab825088cb 0x1e56051809d030d 0x66a3cbc6a90a35 0x14142a6419b8502)) (q (w 0x146c0c085008a9b 0x140609c87388303 0x1e1a39cc2870659 0x1e1e0608031005e) (w 0x144a3ccc3a50809 0x147a3cdc1890a2e 0x1ce23cec2f905e6 0x1b408447398616)))) (q (q (q (w 0x13c41f487128f3f 0x88e1e982228e27 0x18f2332c2470cc9 0x2fc06f47a182fa) (w 0x8c0574047808e 0x11623d1c6c50d8e 0x53c27883e90a6e 0x131626284d48f4b)) (q (w 0x1e9e09f814f0b25 0x1e923d4c2f709d5 0xe341ae47a585ce 0x137c20284530992) (w 0xfa438982e7096a 0x9421c6c14f09e2 0x9fa229c2b902be 0xcac24f860f0a06))) (q (q (w 0x140e25a84f109be 0x17ea262c2b30989 0x13c4197471389de 0x65c21347ab85c2) (w 0xc1418481be8f5b 0x1eaa3d8c2790f5f 0x1b2a3d9c28d02a2 0x102281c503096a)) (q (w 0xb14128404180e6 0xf40fc42c582b2 0x7e62738492807b 0x46a273c4f30d11) (w 0xc2c13a8279007a 0xb3201ec23f018a 0x8ac39c42cd8a0a 0xe8c22f84888d97))))) (q (q (q (q (w 0x8ac34686928e73 0x5242b9468d89e6 0x194a3d3c7a70afe 0x7dc32947b58316) (w 0x132c3a641f782da 0x73c2fa860f0e7a 0xb843d585f90426 0xc142fa460f896e)) (q (w 0x15623a6c32f0652 0x1d3416a86a30bea 0x17ce24a85f28ab3 0x1d3615782b90a3d) (w 0x44416d821500fd 0x1fe03381010212 0x1a4080c0eb037d 0x1ede16d81090206))) (q (q (w 0x16360a0814f0b19 0x1de625c816d0ef1 0xc3e188830f037d 0x1ee605380ad0011) (w 0x57e15c815f0495 0x6fa125c0750101 0x622340c2db0d02 0x13c430747bb83d6)) (q (w 0x1cf42fa81b28c1f 0x87c18347bd82da 0x1d463a8832f0f7f 0xb9416a85f50d25) (w 0x324067800885ab 0x118e23184ea8d27 0x1abc04381d902f5 0x19c42aa47c1835a)))) (q (q (q (w 0xc5a2aac4bd02ee 0xaa43ce84eb08ee 0xaa626082bd09aa 0x1f0603183a50f81) (w 0x1f0e27683930809 0x6fa323c4f30c8d 0xc5a08bc30f022e 0x5ec0d547c58d7e)) (q (w 0xe343d247718ee2 0x1e963388422871b 0x194a014c3710051 0xd4a1b8c23f0dfe) (w 0x11b42114347868e 0x1f1e27685368dff 0x6fa07ec4ed01f9 0x195412b47c988aa))) (q (q (w 0x117c21147cb8152 0xcdc1a947cd89d6 0xd4e21f8440866f 0x11061f083e706b9) (w 0x10520f6c1ed09d5 0xd723e7c4490662 0x1f123e8c3df07ca 0xcd420a47c585f2)) (q (w 0x5bc19a802902de 0x15362a684448053 0xc862fa83210eb5 0x15543adc31104fd) (w 0xe6424545558326 0x1f4e09180dc8733 0x1f5609d820f0635 0x6fa3ebc0770109)))))))) (q (q (q (q (q (q (q (w 0x12f42aa47d9842a 0x1f6e1bf811a8aab 0x12bc12286ff037d 0x1f7625e830f04fe) (w 0xc9a3efc01104a1 0xa1c115844f0f5e 0x1f4e05d87d28fc3 0xb5419787bf0651)) (q (w 0x100432642d58292 0xc1a130c2e104c2 0x73e3d58329039e 0x1c82200c1370c95) (w 0x1a9c32b464b826e 0xcfc23584248caf 0xcde01b83368d4f 0x1c8626e86c9064d))) (q (q (w 0x12222d5c3f10b55 0x5d420b47ab88d6 0x1cac1ae4335866a 0x104426486690662) (w 0x168421a85da8e57 0x1c6625a87188bb7 0x6c23dfc2450e7d 0x194403287e38bea)) (q (w 0x1bbc253872a8ca3 0x1cae22384b50d06 0x19423f2c4350add 0x1e9421346518522) (w 0x1cdc3d7873e8f4b 0x1f9e145823f0326 0x1dc23f4c7370f5d 0x19a23b8c2870316)))) (q (q (q (w 0xcc431d46ef8dde 0xe3e1c787aa8c77 0x1c42336c21d0cd9 0x7bc242471188d6) (w 0x1d7e3af81be8f57 0x138a3d5c1fb0f55 0x8c21f1c4c907c6 0x14f20f9c08103e6)) (q (w 0x1acc0584231861e 0x77c082808d01da 0x23609e845703aa 0x1d7a0eac4cb0f91) (w 0x77e2718455061e 0x138222bc2ad08b1 0x75616d84df03aa 0x1d3222cc1950eb5))) (q (q (w 0xfa40ea46b3840e 0x116625e84588eb7 0xaac04a83cb0769 0x1dea04ac2450c7e) (w 0x13b422643b5847e 0xcd625c83348797 0x1b9a226c4ed0ed5 0x12ec37a463f897a)) (q (w 0xdc614583708dcf 0x183a37ac28b0f79 0x53c323460f8516 0xa602e80288c8f) (w 0x7522acc2870ab1 0x12d43ad41d5896a 0xf6144803c8eb7 0x1d42346c28b0d19))))) (q (q (q (q (w 0xc8c19047518286 0xc8e27787e08643 0x9820fbc28b03ed 0x5343e0426189e2) (w 0x77e25a81de8ebf 0x180e25b82ed0c05 0x1a3201ec1430079 0xa443a8468d8292)) (q (w 0xb5627882d48523 0x1fa0efc2db03bd 0x12ac13f407f827a 0x5cc34d4751893e) (w 0x8fc25b868304b2 0xc3c34781168d07 0x3be07782aa8d1f 0x662155c15b049d))) (q (q (w 0x666353838f03de 0xd720e9c28903a5 0x1a0f7c0050332 0x138436684cb03b6) (w 0x504202400781e2 0xe561ca840481e3 0xbb41f480070c19 0x42432b8764800f)) (q (w 0xbb41f484b7013e 0x1652003c00709da 0x169204fc587086a 0x13862ef85a30856) (w 0x16862d084310bb9 0x168e2b584310ae1 0x15d42c0c4350b01 0x15d421885828b4b)))) (q (q (q (w 0x15ae3f2856a8aeb 0x9e21e1c3b70785 0x9a2efc4a1095e 0x75e206867903ae) (w 0x15c22f8c5f10bb9 0x3722b7c56f0856 0x1ab40df4571826a 0x137a32bc4b70c66)) (q (w 0xcea34dc4a70932 0x58429f46ad87f2 0xc620b0c45304a2 0x13c02044538f3a) (w 0x1060cb8343019e 0x65e18e81a304a1 0xabc37286d30e99 0x1d9605d80dc8d9b))) (q (q (w 0x9fa3b5c4370b9d 0x9343d781950466 0x12f415682e50d46 0xc36681968ef7) (w 0x2fc05b804b0b76 0xc6a0cbc59d01c6 0x1ace3ce83190d66 0x65e06e81970b51)) (q (w 0x6e41f481d50dc5 0x163c09582310af6 0x75614b85c90b76 0x7542e484ed0ed5) (w 0x2cc0cb80bb07e2 0x15ec1f4879883ab 0x17242dd85630256 0x1340cb811d07e2)))))) (q (q (q (q (q (w 0xee2366c1d501be 0x1ab624882390d5a 0x1dc058802506b9 0x20407680e9011a) (w 0xbbc03481050212 0x19c0f986ae804b 0x8c406780c90012 0x163c2bd83e9004a)) (q (w 0x13b43e9812b074a 0x4742e485bb0ac6 0x65c14b83f10d9a 0x75406f804d0086) (w 0x4443b38080811b 0x2342ce40b181da 0x1dc08d408d8b5e 0x4443e887988223))) (q (q (w 0x163c0a9830b032f 0x13405980bb0ac6 0x13c42ce80e301ba 0xc2c278819683ab) (w 0x10d428185ca832f 0x4a42bd83e905ce 0x163c18581970ac6 0x13c42ce80b30176)) (q (w 0x69412740bb823a 0x2ec06f804b0d5a 0x16742e4804703aa 0xcea05dc41b0b52) (w 0x8e41dc83770062 0xc6156824d0922 0x16bc04683f10175 0xfc42e4408d8ada)))) (q (q (q (w 0x65e39d81ac8177 0x108a0d2c1f1037d 0x76c0d541d58df2 0x12ac18f87af09ba) (w 0x64c143873104ea 0xc8c24541f18ab2 0x1e3c18c41f38456 0x1bea18fc12b0e96)) (q (w 0xc8e18e80e30406 0xc8a106c20d0f39 0x1ccc18f43238f26 0x13241ae431f8576) (w 0x184c26f87c30677 0xdde2bd83e90282 0x19c226ec3e90af5 0x151c0fe831306ee))) (q (q (w 0x1a6c26587510846 0x13740c984bd09be 0x94187827e86ef 0x93c2b183a50466) (w 0x1acc00180110092 0x12f42bd85cf0282 0x65a281c04309ba 0x93c2a3815706fa)) (q (w 0x64c11984af03fe 0x7fe0c98502832f 0x11ec23b83dd06cd 0x14ac1fb8013001a) (w 0x123429d800309d6 0x166412786b3040e 0x80c0d681ff02ae 0x65c13f82f10636))))) (q (q (q (q (w 0xae4157837709da 0x2fc0218323055a 0x37407180b3016e 0xc7c3e983fd09a2) (w 0x1012006c4bd0326 0x137434d85470696 0x1f3425387448027 0x12f413f845905e2)) (q (w 0x12042a740b78326 0xce40d68405084a 0x124406f83b90086 0x5843bf859483ff) (w 0xc4c18b86bf03fa 0x9fc05b82f10542 0x55c0ff80b3017e 0x9341288233091a))) (q (q (w 0x13743e98013055a 0x4e25e8193063e 0x2de2b384330ad1 0x138c04384a703a9) (w 0x12f40d681db03b2 0xc3c03182210326 0x9fc2aa8459016e 0xc7c26e8193097a)) (q (w 0x22043c4bd0326 0x91c0cb803900ba 0x13aa01cc4bd095e 0x123416d858508f2) (w 0xbc4156824d062e 0xc7c13f8459010e 0x21e01c84bd0326 0x4140d680eb0fb1)))) (q (q (q (w 0x15c03f80670046 0x64c2bd85630012 0xc406480cf09ba 0x37c02180090016) (w 0x21c05980cf0192 0x12f40c9831f0836 0x4d400984ed0b1e 0x16a43e9800d023a)) (q (w 0x4e21985c0801b 0x2ec046800d0b75 0x5043e887c6801b 0x15c43af85628047) (w 0x1cec33884590166 0xc7c2c7857b0046 0x151c2dd837d0fa6 0x127425a85fd0846))) (q (q (w 0x12f405d800d0932 0x2c2006c08d0326 0x147a018c0670282 0xc7202bc2b1057e) (w 0x7c203fc319041a 0x2cc398877b093a 0x156408e828701ba 0x21c3b28588810f)) (q (w 0x156408e828705aa 0x19dc06f40b189e2 0xc840d880430072 0x64c25e808709de) (w 0x3405885ab050e 0x6d43a6400d811a 0xc01cc6b300fe 0x15b400685ae80ff))))))) (q (q (q (q (q (q (w 0x21e11b824c801b 0x139422f87810d55 0x236060871b0182 0x2de2d380b185ee) (w 0x1e1c0e482990f35 0x9a414d862903d6 0x30411a85ad0efa 0x8d42d686d502c3)) (q (w 0x106c14d85a90182 0x70c18e400d801a 0x4620cbc2b904a2 0x342b641018202) (w 0x5dc22b831c801b 0x158c1a58135041e 0x173c0a08799080a 0x8a0bbc3fb0b1e))) (q (q (w 0x163c0a081770f86 0x14dc2e7402387f6 0x504011859d086e 0x15ec26e83fb0b1e) (w 0x2642d785c90b76 0x8e1f8800d0142 0x28c05f80d900fd 0x1d74340407f813a)) (q (w 0x158c012c3a5004a 0x36c01c8003008a 0x27405180990086 0x2842bd814109ba) (w 0x158c03180248073 0x26401c80e1026a 0xfec2c7814109ba 0x173c03f80a10af6)))) (q (q (q (w 0x10dc2ce4025801a 0x13ec2dd85cf004a 0x13b42e440258046 0x8e1f88023004a) (w 0x17aa012c38d0af5 0x9405d4039886a 0x34012c0a10132 0x3a400440238046)) (q (w 0x40c0848067008b 0x8e01185a880ff 0x2dc060870b0b75 0x16a400680250046) (w 0xc6417986e4801b 0x342b64023863a 0x9609e87b6801b 0x2de17f817f0c79))) (q (q (w 0x20206cc5ed0019 0x148437040db80e6 0x6d63d7853c82ef 0x19e20eac76b0b39) (w 0x111c0eb41d9896a 0x8ac145832683af 0xa2c0b2825883b7 0x76c39083070956)) (q (w 0x7ae170822b0516 0x154a0f8c0a10c51 0x132403741ff8a2a 0x122c1c987d106ba) (w 0x12d4223822b0796 0x81e10d86a280df 0xc6a106c3d507fd 0x6fa102c2f9040a))))) (q (q (q (q (w 0xe14106421d843a 0x12e025865c841b 0x1f5a14cc2850a11 0x13bc0f5429b8722) (w 0x1fa427781da83d7 0x1eac31242d585c2 0x58c27e850e8627 0x65c1288239017e)) (q (w 0xaec050824d01ba 0xc7e3ef80e2817f 0x2fe15d80a1017e 0xc863f183050f7d) (w 0x15a009c0130b89 0x4ac05f40578136 0xa0c25e878a8137 0x141429140bf8326))) (q (q (w 0x4ec2af43238422 0x199c0d443278266 0x19c0b587cb042a 0x17e147805f0296) (w 0x1c5a0a5c46b0d49 0x5fc0c041a989e6 0x60627986ca82ff 0x28c0bf86a904d1)) (q (w 0x19f20bfc235013a 0x137a10ac49f094a 0xaec18e428f8f12 0x173c107828f0bfa) (w 0x15ec2dd85630746 0x1732107c3df0992 0x3f42e5428f885a 0x3f6216842b0b9e)))) (q (q (q (w 0x3419cc3bd0b8d 0xf7c30680fd0b9a 0x1e642b1434b8992 0x4a62b6811d0252) (w 0x171c00680fd0b99 0xf3207ec3df0992 0x185c13b810d0946 0xa0c11f830f0316)) (q (w 0x167421b8038821b 0x136c31385af021a 0x137c31982eb055a 0x13241ef84d10dae) (w 0x10143cc820e8073 0x4a41fd858f0072 0x18242dd834b0af6 0x171c26483df01fa))) (q (q (w 0x175a01cc3c1077a 0x4362ea80fd8856 0x1734094c4310b39 0x167a1a5c00d041f) (w 0x1b8c2ce43678dd2 0xe16278855906ef 0x173427885590251 0x1ebc194438d801a)) (q (w 0x1b1c14082e102e6 0xe162788385071a 0xb5439b836d0f61 0x98411f82e10502) (w 0x1b143d182810116 0x9861c2814f09e2 0x172c130800d0c3d 0xa3c3f3800c84c3)))))) (q (q (q (q (q (w 0x984278806f0b9e 0x17321a5c34b00df 0x1a0c0da85cf085e 0xa04170808b02e6) (w 0xd2c36287a30d8e 0x53c130806f0b3a 0x1be19c84f1070a 0x1ba090c04d0241)) (q (w 0xb240f8406f8782 0x38400780dc836b 0x7c61728306801f 0x52e25d833f0295) (w 0x15420f2c1e50635 0x3c070823b005e 0x32c0f2826704d6 0x7960648008801f))) (q (q (w 0x7620c0c1490301 0x117c2f741d9888e 0x9861b287768477 0x133a1a5c2f709c9) (w 0xbf436e436d86b6 0xe3621d8642870b 0x2841dcc3f707b5 0x7ec23843cb8a76)) (q (w 0x13521eac4270842 0xf7629083530596 0x146028805b0011 0xc72027c04f01b5) (w 0x150a02dc1cd038e 0xb241284421881a 0x1bc428f442f8142 0xe66228839888af)))) (q (q (q (w 0xf741a983db09a5 0x8a6114863687b7 0xf7610d86a30ddd 0xeea224c4490e59) (w 0xffa228c0d3097e 0x5407141318262 0x1caa00ac04900fa 0x137a03ec4ef0d46)) (q (w 0xf7222cc4e308fe 0x7ec21343dd89de 0x11c425d8341081a 0x33413d41fb88de) (w 0x20a237c4bf048e 0x7f4238408380e6 0x11e621585ca88e3 0x69615081d10349))) (q (q (w 0x197405180110b59 0x11ee1cd804e83a3 0xd0e25e83430f59 0x96c13684710845) (w 0x11fe11f84bd012a 0x8fc12d82710a0d 0x19cc0fe827e84e3 0x11fa240c4bd032a)) (q (w 0xdf4150835d0d42 0x103425e854304fe 0xec425484b9047e 0x11fe1d980930122) (w 0x8fc150826d04b5 0x116c388835c84db 0xa8620b841306d6 0x25434e82d904a6))))) (q (q (q (q (w 0x6ec25c840d097a 0xecc04983b10952 0x9b423f8422812b 0x103425e8091012a) (w 0x1a841ae40958972 0x150c211837d0ce2 0x8fc04a84b3099a 0x6f425c84bd081a)) (q (w 0x1a7412a82a0837b 0xa940de82710116 0xa9c26582a3099a 0x12f40dd80950966) (w 0x25625c823f081a 0x12cc1b6834907a9 0x774225825f0122 0x5cc3a784170826))) (q (q (w 0x103425e8195037e 0x24604a84b9047e 0x954209844b08e1 0x120413f827b037e) (w 0x25425c823f0116 0x244211854306fa 0x97a0dec4bd081a 0x12e40b9841303ba)) (q (w 0x94e31d833a83bb 0x133c1ac83490c61 0x120404984b304a6 0x6f40ee81bf0dfe) (w 0x2442a1842306fa 0x8fc20684bd012a 0x10341a140918972 0x103419a80910012)))) (q (q (q (w 0x24e25c836e8123 0x18e204ac0ed0a65 0x12e43d7865302e6 0x15940928592837b) (w 0xde41e3852e824b 0xc5c27581e908ee 0x18ac260870306ca 0xd8c2ff41dd857a)) (q (w 0xc7418c84d903ce 0x3a0f4c6c30d7a 0x4ac17b8319057e 0x1f0c309835c84a7) (w 0x15ec26e82ed0282 0xfec2c782530072 0x35c00680c109da 0xb8439786e28073))) (q (q (w 0xcda0a0c60f0b3a 0x1cac0f786a7067e 0x1f441ef83930332 0x98c307814107ca) (w 0x35c00684ed05c2 0x6661fd858e8283 0x16ea0a0c1410292 0x73a01cc1410072)) (q (w 0x5060a482e109e2 0x9a20e7c0a10ead 0x155a0f7c2670f76 0x1352129c4690a4e) (w 0x9561608317038e 0x442133c0eb0231 0x125c3764111828e 0x9c625f86da84db))))))))) (q (q (q (q (q (q (q (q (w 0x1caa0dec3090379 0x12d40eb42a189de 0xa8e09e868e83af 0x7ca152c1b90ee1) (w 0x4f403f41f389de 0x165c215859480ff 0x1ebc2fa8752854f 0x2fe0c980bf060a)) (q (w 0x3c215fc3310891 0xb0410540f187c2 0x18b40e586348417 0x13041ed42d9858e) (w 0xc5e28c854106aa 0xcc626183c709ad 0xcd61f482ed0211 0xcde14087af04ed))) (q (q (w 0x11ea19dc2c90bd1 0x156c243433f80d6 0x1ee4033833486b3 0xdae0a680970012) (w 0xdb607683e10799 0x5b439e85f50355 0x1743ac436f8516 0xe4e0b781b286fb)) (q (w 0xc821d9c23f0c45 0x1a5c3c143218326 0x876113821c878f 0x198202dc05b0c59) (w 0xf5c38643cd80d2 0xe361e7838c87b7 0x1a420f4c1e907fd 0xe4a1efc22f074e)))) (q (q (q (w 0x3043c2439380ba 0xf74171866887cb 0xb843d9860f05c7 0x5460a8828d096e) (w 0x8ac17084b705c5 0x105e2fd864c85c7 0x174c19781430b21 0xb84277815105c6)) (q (w 0x164430e4151851a 0x17e414883150847 0xc540a184228523 0x8ac0fb83688287) (w 0x50c19681fd05ba 0x54414682910ca6 0x194407e41438456 0x1d542c840fd85a2))) (q (q (w 0xa34032861901fa 0x50c27985d30456 0x5b402881b281fb 0x8ac07e85d50852) (w 0xf742264051851a 0x50e32985a881fb 0x61a0a8c2e10b51 0x103404941f7816a)) (q (w 0x46407b86f683fb 0xa6203ac075027a 0x1b7a07bc49b0946 0x13ac1bc85ff08c6) (w 0xb84171832e851b 0xdec1a883128523 0x1bf214cc22b0916 0x60c3b442d185fe))))) (q (q (q (q (w 0xc4e1f985fe8307 0xdba197c0650de9 0x5521a8c7790f6a 0x5ae0b585e30452) (w 0xcec16483d70cbd 0x91e12380088453 0x57427e83650e09 0x11c31582c50c5a)) (q (w 0x16a405082c9085e 0x10bc11c815b008f 0x8e41d5415d8676 0xda61438320858b) (w 0x15ea026c04d0ac5 0xdda1d5c157085e 0xe721d5c3ab0f9e 0x13cc14383ab029e))) (q (q (w 0xd1a0a7c06f0ba2 0xd5c002805d06d2 0x191c1d543338666 0x17441d18333029e) (w 0x158a0a7c06f077a 0x19bc2ce858f0242 0x139c0a481530b8e 0xccc2b6814f0b52)) (q (w 0x4861de83c10746 0x1c1c1be839308b9 0x13cc03782870456 0x54e0cc85c6829f) (w 0x1bac334807b04cd 0x10ec15687070906 0x6a41e7864309ae 0x130400283a309e6)))) (q (q (q (w 0x8e402340058292 0x15ea023c5a90676 0x171c2ce8047000a 0x54c18581490d12) (w 0x17441e0856d029e 0x1bc00583bd0242 0x45a002c5cf09e6 0xcac10d82250d26)) (q (w 0x6a41e784d7055a 0x130427981490616 0x11e1d1806f0ba2 0x171c2ce815d0af5) (w 0x60403785d1008e 0x13cc0a486890b52 0x45e1e0856c808f 0x9d2023c153008e))) (q (q (w 0x173a01ac037006a 0x161de8005008e 0xa0416a82e1082d 0xa1c302404789de) (w 0x18b40e582508243 0xfc4086414f858e 0x240b58324821b 0x180411e86d9019a)) (q (w 0xa9a0a9c281047e 0x2fc1a8810d047a 0x1112086c3f50502 0x41e1b1838b020e) (w 0x26432183ff0c96 0x12e415682cb0d82 0x198c37184d7081e 0x16a409683f3021a)))))) (q (q (q (q (q (w 0x8542af410d8982 0x8bc334819b0ac2 0xffc08e83250436 0x190c32581cd020e) (w 0xab43608099037a 0x135c20780910972 0xa042e786630dc6 0x41e1f983f50982)) (q (w 0x8f435882df0af9 0x18641a783ba82bb 0x243d783b1019a 0x180416f85e302a6) (w 0xa042c88573097e 0x4fc2be4153847e 0x8ac0a9823d02ba 0x173c1fa83f1020e))) (q (q (w 0x1ac2083c0d7000a 0x165a0a9c2df027e 0x161c04f84310122 0x8540cd415d8b52) (w 0xb7c0a9821b0cd2 0x5ae04885750616 0x54c334826d0cf9 0x606185823f0502)) (q (w 0x41e2d4810d020d 0x43608383d70b49 0x173c08682df0301 0x54c2bd410d8b52) (w 0x5ac08641538456 0x16a408383d702a6 0x1de4107410d8b9e 0x2fc31041538122)))) (q (q (q (w 0x54c2e584350b3a 0x15ca0a9c2df0502 0xf5c086815307ea 0x41e2e885a9020e) (w 0xa042b580bf0add 0x2441a885a2821b 0x4362d4810d0b52 0x54e08683bf0b21)) (q (w 0x54c1f880510079 0x173c2d4810d077e 0x1461eb857a807b 0x168201ec1070079) (w 0x17c2083c5db0122 0xa0408380bf065e 0x2fe05f85f0820f 0x43614084b90bb6))) (q (q (w 0xdc4329867b0b41 0x1c020a9c23f0502 0x19fc25c85db0456 0x33400481530aba) (w 0xcdc01f83c30ba6 0x54e11f82810f5e 0x14c12b808b0011 0x89430c816506fa)) (q (w 0x43412d416b85ba 0x22e11f82810116 0xfc13b81bd0bb5 0xfe11f82810012) (w 0xfc2ae84b90bb5 0x54c16e816b0116 0x17c201fc23f0502 0x16a4045c5a106a2))))) (q (q (q (q (w 0xfe2d4803f097a 0x2fa045c4bd0115 0x176c35a81bd0502 0xfc04586b5037a) (w 0x142e7803d020e 0xe643b6403d8b52 0xa8407d8179089e 0xa4417180470aba)) (q (w 0xb5417086c70d8a 0x8fc01e84ef096e 0x142e785a90502 0xfe1fa858e807b) (w 0x1f418580050bb6 0x552023c5cf0612 0x1941a685430e92 0xdec1d383210326))) (q (q (w 0x11c143855903e6 0x143d78669089e 0xc2c18285cf09de 0x11e18486a30612) (w 0x13bc09082a106ed 0x158c0e7857a80cb 0x11c032407d8ada 0xe9c03c40658b9e)) (q (w 0x122413f810f0076 0x6541c784af0402 0xee25e863f08da 0x74c1a0800d06cd) (w 0x11b40ca803b084a 0x138410d84ef0492 0x173c03286a3008e 0x1342b64079807a)))) (q (q (q (w 0xf1c144807d0b3a 0x121425084af074e 0x111c0eb80270916 0xf41248079096a) (w 0xb9c172804709de 0x173c03286a30436 0xec2238298804f 0x9c1438559054a)) (q (w 0x92403286a30436 0x11c2e784ef007a 0xee1e98464804f 0xf628b85290605) (w 0x8e102874d0045 0x1092023c2c10a41 0x15ea026c46b068a 0x5f437340658f72))) (q (q (w 0x1e638586450166 0x6203ec09d01b9 0xb7c2d44019843a 0x2fe2ae85a88117) (w 0x3ee19682070651 0x1e72083c3f90eed 0x2a42d4405b80b6 0x43612185a88153)) (q (w 0x3642c7828b0281 0xf92087c5c907f6 0x117c1a54121883e 0x172427683a30906) (w 0x2ea0a0c0c107e2 0x17ac0a085bb01fa 0x10b421585cf0b96 0x75207ec4d10b9a))))))) (q (q (q (q (q (q (w 0xfc42e4810f0072 0x2c42dd403981fa 0x65a01cc0fd0072 0xb6a07ec12b0142) (w 0xd74309806b0dee 0xea427687c301e2 0x43e07984dd028e 0x173c12480d9051d)) (q (w 0x1ee206cc3fd0b8e 0xef406c4141809e 0x94034814081b3 0xe42d78311061e) (w 0xef41e0856d0b8e 0x9607984dd028e 0x46c20180d90b52 0xdac202807301a2))) (q (q (w 0x13740a383af0ece 0x1fa068c10f01e6 0x2541ae407f8f72 0xe42d780cf0222) (w 0xf0419f856d004a 0x171c03f8073074a 0x51c2d482ed01a2 0x362012c0f309ba)) (q (w 0x16a2012c025021e 0x5942d4407f85d2 0x34612c85a8812b 0x16a206cc25d0b51) (w 0x9f42d4410f82e2 0x51e12f85a88283 0x16a20a9c2570b51 0x2b42d441558bce)))) (q (q (q (w 0x29e05385a8815b 0x16a2055c0ab0b51 0xa2c2d441658972 0x5c614185a882d7) (w 0x16a20bcc2850b51 0x9042d44181847e 0x65e16b85a8832b 0x16a20b6c16d0b51)) (q (w 0x5d42d4417382e6 0x666124829682eb 0x5ea0cdc2490525 0xbb42d4417b8492) (w 0x6f617585a88353 0x16a20e5c64f0b51 0x19542d441cf8c2a 0x75633f85a883a7))) (q (q (w 0x16a20ebc6590b51 0x1a542d441f38d32 0x81e30885a88403 0x16a204bc0970b51) (w 0x1b142d442158dae 0x89614a85a88437 0x16a211ec23d0b51 0x1c542d442198432)) (q (w 0x9062fc85a8847f 0x16a2052c0a50b51 0x1cd42d442438d0a 0x9663ba85a884af) (w 0x16a212dc3b50b51 0x1de42d4425d8dea 0x99e34685a884bf 0x16a2136c5f30b51))))) (q (q (q (q (w 0x1c2d4427d8f96 0x9fe30185a8800f 0x16a2140c6570b51 0x7ac2d441db83b6) (w 0x17e02f85a883d7 0x16a2006c2490019 0x1ee42d440938126 0x24604885a88493)) (q (w 0x16a2141c3350b51 0xdbc2d442858766 0x3de07b85a88513 0x16a2032c0650b51) (w 0x1aa406f41fd83fa 0x9a405b87968517 0x28c1554269846a 0x18f417e82688523))) (q (q (w 0x51a0acc15b02b2 0x90a0adc195032e 0xacc023419782d6 0x13cc1158706808f) (w 0x163c13385ba8487 0x1aaa133c30105ee 0x17bc1de85c70242 0x3ba090c5cf04ce)) (q (w 0xd7c1ae84cd032a 0x1d0423586690336 0x734241848b0652 0x190c26b843b055a) (w 0xfe41fb8405079e 0xbc42dd84f30292 0x98c06b808d0162 0x13041d183fb0b1e)))) (q (q (q (w 0x83a077c0390ba2 0x67c077820f833e 0x3be30385c90b8e 0x3c4134c38f06b9) (w 0x524115857b073a 0x99c2dd81b509e6 0xfec2c7808d0162 0xe8c2e380390ba2)) (q (w 0x14da078c6070b92 0x6d62798243071a 0x6d2121c7290241 0x173412185bb0292) (w 0x11d430385c901e2 0xe42e883fb0b1e 0x11408140f18b8e 0x7bc04c802b0052))) (q (q (w 0xb34289823502c2 0x11f42bd81c50a2e 0xf3c1b083d9055a 0xd4c18b86430c5a) (w 0xbf427483f907ee 0x16742a5808d05fe 0x52406083fd09a2 0x17342dd83fb0b1e)) (q (w 0x17242e385cf085a 0x173421b83f10162 0xa62e38475085a 0x173c07780f10b39) (w 0xfd430d40298052 0x1ce42e4402b862a 0x15b405c83f509ca 0x9042c782f10056)))))) (q (q (q (q (q (w 0x17f411581eb03b6 0x1b8a015c4ef02a2 0xac2ce81510542 0x2360a882a08057) (w 0x13e422f87610f21 0xbdc09087a90b92 0x134423a81970b76 0xec2e440b98982)) (q (w 0x4843d484c50582 0xee32184c109aa 0x6c068808f0011 0x9740b5823f006e) (w 0x10ec01d85bb0512 0x5b40b284750172 0xee11d86ce8037 0xfcc129408f8a96))) (q (q (w 0x4e43c884430da2 0x13041de85ef0b92 0x11d42e582f70052 0x173401482f7011e) (w 0xa417b85cd0076 0xc64156801a8077 0x4e42f784610a02 0xef421885c90b3a)) (q (w 0xec20d82f70052 0x16c200dc03b08f2 0x7ec367403b877a 0x125425280d8811f) (w 0x1c41c380148173 0x142c37983730422 0xeb429685350a46 0x3ec0f88674802b)))) (q (q (q (w 0xe24098407189de 0x16e02d831881b3 0xc4a077c173028d 0xf4c1e881c70da2) (w 0x1c0c09c87c5063a 0x3c626082bd0c56 0x42207dc2af010d 0x18d2090c067015a)) (q (w 0x3341dd41318386 0x1792066c4bf0762 0x171a019c63d0066 0xef408b80398072) (w 0x5263b9856c822f 0x65e17f81ed0c79 0xe02580030045 0x1742011c25f0b39))) (q (q (w 0xd6c1f6404b80a2 0x1afc36941b586ae 0x14741aa805b008e 0x130409d822307de) (w 0x16e0d9859c808f 0x167209dc3bf0b8d 0xf0405d416d82da 0x6bc2ce413b8276)) (q (w 0xbcc1048520835f 0x8143c68319063a 0x5de1bc81768367 0xc6407e81e70a7d) (w 0x38c06e831d005a 0x2207ec0a10576 0x15ea0e1c57300be 0x12540eb405f80be))))) (q (q (q (q (w 0xd401b830f04f6 0x1d0c09241c78302 0x49c02f85da824b 0x24092825b023e) (w 0xf0406280c70186 0x4cc0e1809e80bf 0x96c092805f0b26 0x31406380c30012)) (q (w 0x4bc2bf405f8782 0x96413e83270aca 0x39402a801d0172 0xf040bc811d0156) (w 0x1994004405580be 0x5e43a3409f838e 0x2a41df860a8157 0x18419340a98266))) (q (q (w 0x17b4054811d01ca 0x492030c17900be 0x3dc03080ab013e 0x4742f680a901ca) (w 0x17c1e0831502f2 0x17e2b6805580aa 0xfdc08340618246 0x27e315862d06ca)) (q (w 0x92a030c0610b1d 0x158c3b38067003a 0x4742b681350012 0x7606480cf00aa) (w 0xc3c00e86170251 0x9b405c81d703a6 0x127c1b684950302 0x18425e85cd0946)))) (q (q (q (w 0x3d41cf80da803b 0xdc088811306ba 0x128c24f836d04e6 0xe9402740a980e6) (w 0x9d418780ab80d2 0x15b409a85630152 0x74056869300ca 0x1840798055023a)) (q (w 0x33c34580da803b 0x1fc03481550012 0x3fa054c181021e 0xc603381d50062) (w 0x74c21e86f70b9d 0x19c2e58031055a 0x32403280090402 0x2a41878141019e))) (q (q (w 0x60401285d10982 0x4742b183a501e6 0x15b409a801d00c2 0x4e42e4401d80aa) (w 0x7602a801d0ada 0x15ea012c0910b01 0x1542b6801d0256 0x10c40128582803b)) (q (w 0x7409581710b3a 0xc6048856a804b 0x9602a80250ad9 0x1c12480ab0ac5) (w 0x5cc253865a800f 0x4740dc800703be 0x17c09a801d02e2 0x158a003c02507d2)))))))) (q (q (q (q (q (q (q (w 0x112030c0cf0546 0xa0c11281030042 0xfa40d485fd0492 0x47418a800700c2) (w 0x4d400e817100aa 0x40a003c02500be 0x44a010c0e9014e 0x40c032869300e6)) (q (w 0x20a022c12101e6 0x186079806501ea 0x1ce067811106b9 0x184084806b0012) (w 0x11407680eb043a 0x8601081210752 0x89c08480610209 0xea4010830f00d2))) (q (q (w 0x74c18780748043 0x452022c3a900fe 0x22030c11904de 0x3a407580730032) (w 0x1dc1e68061061e 0x841f083e706ba 0x7401283a9008a 0x17c09a8563023a)) (q (w 0x13c02c80088033 0x18407480f90102 0x861d28077072a 0xe9401084410809) (w 0x6427b8025023a 0x1e18a8007003a 0x6400384370ad1 0x4d400e81710b3a)))) (q (q (q (w 0x2442d0400780be 0x17c09c80070bb6 0x168a003c01d02e2 0x5c40ae81230062) (w 0x1e02a801d000e 0x1f1200cc14507bd 0x87c2ce401d8982 0x96110859c8043)) (q (w 0x1672018c1670b39 0x84c2ce4045812a 0x156115859c809f 0x167202cc2870b39) (w 0x8b42ce405f82d6 0x1ae10b859c80c3 0x1672031c0630b39 0x5c42ce405380a6))) (q (q (w 0x1d60c5859c80e7 0x1672040c18d0b39 0x64c2ce4083831e 0x29e0b4859c812b) (w 0x1672054c16f0b39 0x69c2ce405d80ba 0x2b60c8859c8157 0x167205cc1ab0b39)) (q (w 0x6b42ce40c38362 0x31e0cf8198818b 0x1f2064c19f0335 0x714007407d816a) (w 0x109a067c31b0632 0x9d206dc4bd012a 0xc2c072c09500b2 0xc9403a82d281d3))))) (q (q (q (q (w 0x164069830b04ea 0x4d4105845281d7 0x3ce35f832281db 0xffc1ba833103d1) (w 0x3de01485d081eb 0x19c030814d0d3d 0x37c008824e80cf 0xc43d740f98146)) (q (w 0xc602c81af0e7e 0x28415d831f01f9 0xd241dd40fd8256 0x1c2420e84fe81ff) (w 0x1732081c48f0182 0x8e41274105801a 0x9140184107813a 0x84027817b037e))) (q (q (w 0xc604a80c3035e 0x30a088c16d04ad 0xadc04340c3812a 0x44e04a8420810f) (w 0x45617c84670bdd 0xdc0df804500b5 0x1bc2d740818102 0x1052037c5bb022e)) (q (w 0x20405c411782da 0x1a401281e08103 0x29c2094025814e 0x72a034c4b508aa) (w 0x3541424119808a 0x46206ac073015a 0x4662fe8073037a 0x54a08fc07706b9)))) (q (q (q (w 0x1154012412180ca 0x48e021805a804b 0x3ba092c12d0419 0x18ba03fc16500fe) (w 0x73426940ef832a 0xa2c28d412789ae 0xb0c1eb80f48253 0x174054805a81eb)) (q (w 0x3d609980f48153 0x3ca095c6a909fd 0x212023c6d1008e 0x21609e83a1023e) (w 0xe84042839706b9 0x1902030c13d00c2 0xf8c1ae4085861e 0x92079c447057e))) (q (q (w 0xef42e4402585de 0x1a403a8084823f 0xcaa097c5df04ea 0x402099c13f061a) (w 0x1a40418135860e 0x103434381fb06fe 0x3aa0a0c13f0d9e 0x16432340eb827e)) (q (w 0x840278084829b 0x16425f80eb01a6 0xadc163851a81d7 0x84183832882ab) (w 0x4ba0aec649027e 0x91a097c0d3061e 0xc24027867b0152 0x25420683430f4a)))))) (q (q (q (q (q (w 0xb140c34167897a 0x4fc169832482d3 0x18ac13084d482d7 0x2543ee416f8982) (w 0x57402782d282e3 0x840df415d8c92 0x5e6119833a8043 0x220bdc39106b9)) (q (w 0x672029c05d00a6 0x4aa02ec0c50cda 0x1e6a095c51b0f36 0x19142fb85270066) (w 0x1432019c13905ee 0xfbc2f280e70d52 0xfd426382fd053e 0x2740508635002e))) (q (q (w 0x3a200bc235049a 0x160c2bb857301a6 0x3a6043812881cf 0x82037c06f0ba1) (w 0x9dc1928245009e 0x1aea010c0590616 0x5dc2f74129855a 0xf60a78087007a)) (q (w 0x15fc04a81790e7d 0x78c1f8816b0bba 0x17220b5c30b00b2 0xadc00b417781e2) (w 0x61e11a879482f3 0x5362d7814d0af5 0x62e11a82f503ed 0x4c615c81310e49)))) (q (q (q (w 0x4fc20680690269 0x16e42bb858b0b6a 0x8dc15a824c826b 0x2840928457031b) (w 0x63e03785c8824b 0x1820c8c0950b5d 0x34c373406180c6 0x16dc2cc8341012a)) (q (w 0x11620c9c5e10bb2 0x129c24c82ef0e3e 0x34c0b8804d0e4e 0x15ec2c7809501b6) (w 0x1e82026c3410b5e 0x1062062c0c505fe 0x16b40e8807d0306 0x2840968125031a))) (q (q (w 0x44c2d7407d846a 0x11d403e854b01b7 0x5042bd407d8866 0x1adc2c7854b0b76) (w 0x4961a0807d08ea 0x20c1bf83f50269 0x1b3c08981fb0b36 0x44e1a0840d0d0e)) (q (w 0xc6018846f00a5 0x4c2a4809500b2 0xd0403e81250226 0x4e2e8843308ea) (w 0x10c09580550189 0x38c05e85bb02ae 0x63438785ad03a2 0x9a2029c0a1025a))))) (q (q (q (q (w 0x1542778473075e 0x1f62dd858f0af6 0x16ba029c6b700a6 0x14c013c5bb004e) (w 0x173400985d10b9e 0xcc15780168027 0xce06d85ca802f 0x1342e840538866)) (q (w 0x5c1a080530326 0x173400980fd07ea 0x1742009c5c7023e 0x18a2009c013020a) (w 0x40200bc5ad0392 0x1b3c1ea808306fe 0xd0425d840d0d0e 0x163c183813f0a96))) (q (q (w 0x1adc2dd814900fa 0x70400b80a100f2 0x13600985cd0682 0x9c203ec0e70af1) (w 0x14c01340c5861e 0x312029c5cd0682 0x6442c7815f0466 0xae417d80330b5e)) (q (w 0x17341a081c100a6 0x4e2e8804d0026 0x362e6800d0b8d 0x1daa009c5d10026) (w 0x16b42e5815703b2 0x1c43b540338e46 0x5242dd858f027e 0x1adc13180c90066)))) (q (q (q (w 0x1e2019c0130b9a 0xce2e680330682 0x5ea026c437004d 0x1f6c04740538736) (w 0x7e43c840718d9e 0x2243b781a30816 0xb40018239020e 0x4e40d980dd01c6)) (q (w 0x12d40a580f28007 0xbbc21b85cf0dc6 0x5242c780d30462 0x31c1fa85af0006) (w 0x1734009804d062a 0x342e8811f0066 0x7442a840038ba2 0x63400b80bd016a))) (q (q (w 0x36050870f025a 0xdea009c42d0005 0x4fc099832b0d92 0x15417382a10b2a) (w 0x10ac2bd85bb09de 0xb4435b841b001a 0xc21685cf046a 0x16bc075858e801b)) (q (w 0x340098026802f 0x62a006c0030862 0x1c2c0988319055e 0x4e09c81d105ee) (w 0x1f3c256833d08a1 0x3fc20840278e32 0x2ac06284af0962 0xebc01380a7025e))))))) (q (q (q (q (q (q (w 0x173c25a84bf01a6 0x17ac2d7857b0b1e 0xfd4216842b0b96 0xc006801301fa) (w 0x10c4001400d8c0e 0x1ac3ad400d801a 0x9e006811e8027 0x15ec27680130899)) (q (w 0x172c2e3809b0b9e 0x10ac21680270b92 0x10c4001800d031e 0x22001c5d10006) (w 0x51411780190d5e 0x1aa401784fe801b 0x554043812b01d2 0x1c42c740138c52))) (q (q (w 0xbc42a585cd01ee 0x47421c863d08ea 0x7443b1879b0166 0x4c29c800101f2) (w 0x8d4314819702aa 0x53c04384c109a2 0x1f42be40018006 0x16ec00b85c68027)) (q (w 0x4009c013002f 0x124a000c0030452 0x5f421384070792 0x12ec1a080bd09fe) (w 0x17342e3812b036e 0x8d416c8179032e 0x27405180030982 0xc11480130002)))) (q (q (q (w 0xc07883f107ea 0x74435480dc8003 0x361d3800c8027 0x18c00c83a700b9) (w 0x16ec2c7856300aa 0x55c08e81370b9e 0x146c2d68013085a 0xfd4131841b030e)) (q (w 0x5e416c823505a2 0x5c114857a8027 0xfd400080030026 0x61f8800301e2) (w 0x16c42ea805902cd 0x419c85c88027 0x173407285ae802f 0x58c00880df0166))) (q (q (w 0xa3429882f10a22 0xfe42dd80118982 0x18ac31686b907b2 0x5841fb82c9085e) (w 0x4200cc14f010e 0x944316843f07f2 0x46043814f02c2 0x8604a84bd0041)) (q (w 0xab42e6858f0b5e 0x5841fb84330022 0x462dd80190f4e 0x164c2d9805502d5) (w 0x142d740198b7e 0xf400c80278b76 0x4600885cf02c2 0x4a200cc3b70051))))) (q (q (q (q (w 0x163402c802102ce 0x17342dd858f0b5e 0x13442e480190292 0xc00080170022) (w 0x5342dd402188ea 0x8400c85cf0b92 0x400180110142 0x3e40b44011802e)) (q (w 0x40c0c282d905fa 0x130411a877d0182 0x6401385c88033 0xc00b8011085a) (w 0x108401840118002 0x16cc1a0809500b2 0x662ee85bf0ba6 0xef42de80130bad))) (q (q (w 0x16f2009c4750866 0x4c00c4021877a 0x4e00880010d6e 0x1601080050075) (w 0x400986b70032 0x1adc00240138022 0x4009842d0b92 0x1600883fb0022)) (q (w 0x26c21f853b0771 0x18ac35c862d0552 0x7940b84011857a 0x704031804100ce) (w 0xf2c076879d0ac6 0x163c2d785cf03ba 0x1ca41fd857b0b9a 0xaf4315862d06ca)))) (q (q (q (w 0x15141dc40138022 0x4c07d814f0a42 0x18ac3168365003a 0x140bb80fd057a) (w 0x158a009c0030002 0xf2c1e280ed00c2 0x15ec2c785cf02de 0x53c215854c8033)) (q (w 0x18b41b2811501f6 0x6200ec2bd0c56 0xfe41b2801d0142 0xaf41fd862b0c5a) (w 0x1400080130022 0x562000c0170006 0x2dc2d680e90342 0x1611a829105b2))) (q (q (w 0x46c066800d00f5 0xd0420686cf0686 0x83c185813f01a6 0x16bc2bd85bb0b96) (w 0x173c21a85c70b1e 0x172421b80f10452 0x4619c80030002 0x5e428d817f0009)) (q (w 0x1605b82d90b92 0x44009c3f50b91 0xc19c8001000a 0xaf407e809e800b) (w 0x134407b83fd004e 0x40018437076e 0x15b400280bb000a 0x6fc07780018276)))))) (q (q (q (q (q (w 0x160ad81be8007 0xab421d82070825 0x1e42008c62b0c86 0x4e412a83f3008e) (w 0x1b7a00bc4c105ee 0x69401a401986c6 0x2b403980b9035e 0xefc2b6401d8002)) (q (w 0xa61f880218b8e 0x404984af00fd 0x4e41568318805b 0x2cc07f402f85ee) (w 0xbc0a3809901ba 0x45c25084af095a 0x6c2e885eb0e32 0x4e40b2840f0b8e))) (q (q (w 0x16bc000816d08ea 0x52c107402f8052 0xc61f8802f0b8e 0xafc236800306b9) (w 0x103425d81fd0d9e 0x171c01884310b9a 0x41f8802f02ca 0x196c04182808007)) (q (w 0x10b42e6840d0d0e 0x173c1fe831509f6 0x40b6801b0ba2 0x7c0fa8004805f) (w 0x14c1c080770536 0xfac012813d067a 0x5b40b283af0e3e 0xa3a002c00100c6)))) (q (q (q (w 0x158c00281b5011e 0x173c1fe802f0faa 0x163c00d85d105ee 0x171c2e7843707ea) (w 0xa41f880030b5e 0xf5c04581208007 0xdc008800100a2 0x23405c805b0ba2)) (q (w 0x5940b6805f00aa 0xb43cf40058002 0x192c35480990016 0x1f3c00685630802) (w 0x2e000813f0116 0x42403682bf041d 0x5cc0ba864b0132 0x14c4006800b0ac6))) (q (q (w 0x22c002816507e6 0x163c2e38097027e 0xf4c1e8800107ea 0xf3c2dd85d10096) (w 0x140a88712800b 0x1600085bb079e 0xfcc1ff83ef0031 0x15ec04b800c8017)) (q (w 0x2c09b812d0ac6 0x103c3158643039a 0x41fa858f08ea 0x36000802a8017) (w 0x3dc1f880050015 0xc2dd800d0ba2 0x362002c5af0052 0x57410c857b00a2))))) (q (q (q (q (w 0x173c1fe85d109ea 0x2e000805f0b1e 0xc9409f80a9015d 0x35c18381bf009e) (w 0x3440ca810d02a6 0x402f816502da 0x2c0a8820700d2 0xfd42c7816d00be)) (q (w 0x173c2dd84370002 0xe01480050006 0x408740058b86 0x6600081528023) (w 0x54200fc0010301 0x40e740258002 0xae00081428053 0x25a016c00103e5))) (q (q (w 0x410a402f8002 0xce000821a8063 0x2fa01ac001059d 0x413f40378002) (w 0xf600080908077 0x292020c00100c9 0x411e40478002 0x136000808a8097)) (q (w 0x17a027c00102d9 0x400340538002 0x1660008072800f 0x8a022c0010089) (w 0x408840238002 0x176000811880b7 0x35202fc0010101 0xc2e440018002)))) (q (q (q (w 0xe407b4003877a 0xe2d78003000a 0x13c2b6801d008d 0xc02c805b0046) (w 0x80c09180e2800b 0x8c156804f063a 0x1c02c805b0132 0x2e2002c0050006)) (q (w 0x16ec02a802b00ea 0x8c02c804f0b9e 0xa3a002c0050006 0x10c40028003007a) (w 0xe001803d0b9a 0x38a002c0130b1d 0x148c02b82110092 0x146c28280bd0d52))) (q (q (w 0x149c0e282b1001e 0x3e17b85f70632 0xc09c86e30029 0x102429285cc8027) (w 0x117c009829d080e 0x71401a838507e6 0x32c29383ef017a 0x1e4400780cf0632)) (w 0x172c2d782f70036 0x8409c86e30216 0xac003000a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,118209782013992),(1,229),(2,1835166),(3,12281454625),(5,9298239983169564901406),(6,139104395730999),(7,33852321273659171019137049),(8,101166680875141),(9,83817211248430220400835202251722756437499995389837318),(10,67707778818087640233590849),(11,37783064370514574323286041),(12,103366442385556),(15,1499315),(16,704536),(18,16980123837),(19,123702574841910),(20,1139511873076699269),(22,1107986675685253270),(23,118208171581587),(24,2007164),(25,139101174423700),(26,4575067281746162974748),(27,1098981675520901253),(29,139100570230931),(31,1294433),(32,10000318492),(34,11611185192),(37,118210453495967),(38,12953559197),(40,85770296369245),(41,12953526312),(42,132504104607784),(44,12416639016),(46,139100503253032),(47,6863017554519419576360),(55,15100510272),(66,74355727132373220223869078),(74,127005875298344),(88,1040379347040919577),(97,8523224525002375233576),(101,34088551653395),(103,2398355982997856133142),(122,68725986828317),(123,138552826847257),(147,68727664771117),(157,153),(255,3006759),(306,33539064520742),(334,441397847553171511),(428,8892393607401084764222),(450,7382458423),(493,563003285104205849),(564,13503521126143398363185),(626,60477300727830),(659,3691388975),(677,1966308),(801,8389492828),(821,702645114888167556),(853,391851654649405465),(881,1867817),(910,58337607600936672474431647),(928,3320765255824324354092),(968,436884902143983641),(984,74356059178275094828253334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2690081,get4 s2690081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2690081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x10240c481ff08d1 0xe141f98013053a 0x2f40e2803504ca 0xc64065852707de) (w 0x5c3c8800f019e 0x542d885d505ee 0x8408586e30272 0x17242dd8003000a)) (q (w 0x174407a8040800b 0x11402e82ad0032 0x9e404282f10632 0x1b8c02c8001005a) (w 0x1c00f803f01a6 0x171c0028003097e 0x152a002c5bb0b92 0x16001800508ea))) (q (q (w 0x3e01d80290011 0x4e026813f0e39 0x19aa00ac13b0ad9 0x17401b87b1001e) (w 0x7c25f80010066 0x601280530276 0x42d7800d0a95 0xc00280310ba2)) (q (w 0x4402f80088003 0xbc00981bb008a 0xd62004c05500a6 0xe0c1b1843b0e82) (w 0x190c09383f307de 0x242bd805107b6 0x12c2d7800b00aa 0x134426083f50b1e)))) (q (q (q (w 0x172400280150002 0x1600186e28003 0x17241f885c70002 0x172a004c3bd0003) (w 0x242e340038006 0x10c10180c28013 0x2cc00380e10636 0x25413b82f104f6)) (q (w 0x1e00f8059097a 0x1aac20f80b10b99 0x30417b84e504d6 0x10ac001400b8b5e) (w 0x2400580070b9a 0x134407b8026800f 0xedc000800700de 0x600280150012))) (w 0x84330005 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h28 h42 h44 h47 h52 h58 h59 h60 h63 h64 h100 h106 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690081 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1180,(R u108 Z2474 108),(R u1 Z3 1)⟩,⟨Z401,Z1421,Z2895,Z401⟩,⟨Z719,(R u63 Z1572 63),Z3321,Z719⟩,⟨Z944,(R Z2009 u111 111),Z3953,Z944⟩⟩,⟨⟨(R u65 Z67 65),Z1220,(R Z2641 u116 116),(R u65 Z67 65)⟩,⟨Z471,(R u85 Z1475 85),(R u121 Z2936 121),Z471⟩,⟨Z782,Z1641,Z3525,Z782⟩,⟨Z992,Z2053,Z4025,Z992⟩⟩,⟨⟨Z139,(R u121 Z1268 121),Z2768,Z139⟩,⟨Z522,Z1515,(R u63 (R u57 Z3106 57) 63),Z522⟩,⟨Z807,(R u100 Z1799 100),Z3742,Z807⟩,⟨Z1076,(R u108 (R u100 Z2267 100) 108),Z4071,Z1076⟩⟩,⟨⟨(R u100 Z185 100),Z1340,(R u63 Z2811 63),(R u100 Z185 100)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1539,Z3208,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z903,(R u37 Z1907 37),Z3897,Z903⟩,⟨Z1128,Z2359,Z4150,Z1128⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1193,(R u57 Z2490 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u1 Z421 1),Z1426,(R Z2910 u116 116),(R u1 Z421 1)⟩,⟨Z723,Z1584,Z3328,Z723⟩,⟨(R Z959 u17 17),Z2031,Z3964,(R Z959 u17 17)⟩⟩,⟨⟨Z87,Z1225,(R Z2645 u116 116),Z87⟩,⟨Z497,(R u85 Z1493 85),(R u121 Z2940 121),Z497⟩,⟨Z788,Z1655,Z3608,Z788⟩,⟨Z1036,Z2057,(R (R Z4039 u42 42) u106 106),Z1036⟩⟩,⟨⟨Z152,Z1288,Z2791,Z152⟩,⟨Z550,Z1519,(R u121 Z3137 121),Z550⟩,⟨Z813,(R u108 (R u100 Z1846 100) 108),Z3774,Z813⟩,⟨(R u21 Z1081 21),(R u47 (R u37 Z2287 37) 47),(R (R Z4115 u42 42) u106 106),(R u21 Z1081 21)⟩⟩,⟨⟨Z287,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2829 u53 53),Z287⟩,⟨Z645,Z1543,(R u63 (R u47 Z3231 47) 63),Z645⟩,⟨Z922,(R u101 Z1934 101),Z3914,Z922⟩,⟨(R u21 Z1133 21),Z2371,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1205,(R Z2588 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z441 65),Z1437,(R u57 Z2928 57),(R u65 Z441 65)⟩,⟨Z761,Z1596,Z3491,Z761⟩,⟨Z970,(R u100 Z2044 100),Z3971,Z970⟩⟩,⟨⟨(R u1 Z92 1),Z1230,(R u60 (R u52 Z2656 52) 60),(R u1 Z92 1)⟩,⟨(R Z509 u106 106),Z1503,(R u121 Z2944 121),(R Z509 u106 106)⟩,⟨Z792,(R u100 Z1750 100),Z3665,Z792⟩,⟨(R Z1040 u116 116),(R u121 Z2106 121),Z4055,(R Z1040 u116 116)⟩⟩,⟨⟨Z175,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2795,Z175⟩,⟨Z556,Z1527,Z3158,Z556⟩,⟨Z822,(R u108 (R u100 Z1862 100) 108),Z3820,Z822⟩,⟨(R u85 Z1104 85),Z2332,(R (R Z4122 u42 42) u106 106),(R u85 Z1104 85)⟩⟩,⟨⟨(R Z326 u5 5),Z1375,(R (R Z2856 u117 117) u127 127),(R Z326 u5 5)⟩,⟨(R Z670 u69 69),Z1553,Z3306,(R Z670 u69 69)⟩,⟨Z926,(R u101 Z1941 101),Z3933,Z926⟩,⟨(R u85 Z1157 85),(R u63 (R u47 Z2388 47) 63),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1216,(R Z2593 u116 116),(R u65 Z62 65)⟩,⟨Z459,(R u21 Z1449 21),(R u121 Z2932 121),Z459⟩,⟨(R Z774 u111 111),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3519,(R Z774 u111 111)⟩,⟨(R Z983 u81 81),(R u100 Z2049 100),Z3977,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),(R u52 (R Z2670 u36 36) 52),(R u65 Z118 65)⟩,⟨Z518,Z1511,(R u121 Z2981 121),Z518⟩,⟨Z796,Z1765,Z3697,Z796⟩,⟨(R u85 Z1060 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4063,(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1336,(R Z2802 u117 117),(R u100 Z180 100)⟩,⟨Z566,Z1533,(R (R (R Z3184 u58 58) u64 64) u190 190),Z566⟩,⟨Z894,(R u101 Z1891 101),Z3854,Z894⟩,⟨(R u85 Z1108 85),Z2349,Z4129,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z348 u69 69),Z1390,(R u52 Z2866 52),(R Z348 u69 69)⟩,⟨Z706,(R u63 Z1562 63),(R (R Z3313 u124 124) u127 127),Z706⟩,⟨(R Z932 u81 81),(R u47 (R u37 Z1972 37) 47),Z3946,(R Z932 u81 81)⟩,⟨(R u85 Z1167 85),(R u63 (R u47 Z2399 47) 63),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1182,(R u108 Z2478 108),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z403,Z1422,(R Z2906 u116 116),Z403⟩,⟨Z720,Z1574,Z3322,Z720⟩,⟨Z953,Z2011,Z3954,Z953⟩⟩,⟨⟨(R u65 Z69 65),Z1222,(R Z2642 u116 116),(R u65 Z69 65)⟩,⟨Z473,(R u85 Z1482 85),(R u121 Z2937 121),Z473⟩,⟨Z783,Z1650,Z3545,Z783⟩,⟨Z1001,(R u100 Z2054 100),Z4026,Z1001⟩⟩,⟨⟨Z141,(R u121 Z1271 121),Z2771,Z141⟩,⟨Z541,Z1516,(R u57 Z3111 57),Z541⟩,⟨Z809,(R u100 Z1801 100),Z3747,Z809⟩,⟨(R u21 Z1077 21),(R (R u108 (R Z2272 u106 106) 108) u124 124),Z4072,(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1341,(R u63 Z2815 63),(R u100 Z186 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1540,Z3209,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R Z906 u17 17),(R u37 Z1908 37),(R (R Z3907 u42 42) u106 106),(R Z906 u17 17)⟩,⟨Z1129,Z2365,Z1129,Z1129⟩⟩⟩,⟨⟨⟨Z35,Z1196,(R (R (R Z2511 u17 17) u33 33) u53 53),Z35⟩,⟨(R u65 Z434 65),Z1431,(R Z2911 u116 116),(R u65 Z434 65)⟩,⟨Z724,Z1585,Z3385,Z724⟩,⟨Z967,(R Z2034 u36 36),Z3965,Z967⟩⟩,⟨⟨Z88,Z1226,(R u60 (R u52 Z2649 52) 60),Z88⟩,⟨Z499,Z1496,(R u121 Z2941 121),Z499⟩,⟨Z789,Z1656,Z3651,Z789⟩,⟨(R Z1037 u116 116),(R u57 Z2080 57),Z4041,(R Z1037 u116 116)⟩⟩,⟨⟨Z155,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2792,Z155⟩,⟨Z551,Z1520,(R u121 Z3138 121),Z551⟩,⟨Z814,(R u108 (R u100 Z1849 100) 108),Z3795,Z814⟩,⟨(R u21 Z1083 21),(R u101 Z2320 101),(R (R Z4116 u42 42) u106 106),(R u21 Z1083 21)⟩⟩,⟨⟨Z288,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2838,Z288⟩,⟨Z647,Z1544,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z647⟩,⟨Z923,(R u101 Z1937 101),Z3922,Z923⟩,⟨(R u21 Z1140 21),Z2375,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1213,(R Z2589 u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z447 65),(R Z1444 u124 124),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z447 65)⟩,⟨Z771,(R Z1603 u127 127),Z3500,Z771⟩,⟨Z971,Z2045,Z3972,Z971⟩⟩,⟨⟨(R u1 Z102 1),Z1235,(R u60 (R u52 Z2658 52) 60),(R u1 Z102 1)⟩,⟨Z512,Z1504,(R u121 Z2945 121),Z512⟩,⟨Z793,(R u100 Z1751 100),Z3668,Z793⟩,⟨(R Z1041 u116 116),(R u121 Z2109 121),Z4056,(R Z1041 u116 116)⟩⟩,⟨⟨(R u100 Z177 100),Z1325,Z2796,(R u100 Z177 100)⟩,⟨Z557,Z1529,(R (R (R Z3179 u58 58) u64 64) u190 190),Z557⟩,⟨Z823,(R (R u100 Z1867 100) u116 116),Z3821,Z823⟩,⟨(R u85 Z1105 85),Z2343,Z4124,(R u85 Z1105 85)⟩⟩,⟨⟨Z331,Z1385,(R (R Z2858 u117 117) u127 127),Z331⟩,⟨Z671,(R u63 Z1557 63),Z3310,Z671⟩,⟨Z927,Z1957,Z3940,Z927⟩,⟨(R u85 Z1158 85),(R u63 (R u47 Z2390 47) 63),(R u85 Z1158 85),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1217,Z2594,(R u65 Z63 65)⟩,⟨Z460,(R u21 Z1452 21),(R u121 Z2933 121),Z460⟩,⟨(R Z775 u111 111),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3521,(R Z775 u111 111)⟩,⟨(R Z985 u81 81),(R u100 Z2050 100),Z4019,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1248 57),Z2753,(R u65 Z125 65)⟩,⟨Z519,Z1512,(R u121 Z3039 121),Z519⟩,⟨Z797,(R (R Z1788 u33 33) u36 36),Z3701,Z797⟩,⟨(R u85 Z1062 85),(R Z2222 u111 111),(R (R Z4068 u42 42) u106 106),(R u85 Z1062 85)⟩⟩,⟨⟨Z181,Z1337,(R Z2803 u117 117),Z181⟩,⟨Z576,Z1536,Z3205,Z576⟩,⟨Z897,(R u101 Z1895 101),Z3866,Z897⟩,⟨(R u85 Z1109 85),(R Z2351 u42 42),Z4133,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1391,Z2869,(R Z349 u69 69)⟩,⟨Z710,(R u63 Z1563 63),(R (R Z3315 u124 124) u127 127),Z710⟩,⟨(R Z934 u81 81),(R u101 Z1987 101),(R (R Z3950 u42 42) u106 106),(R Z934 u81 81)⟩,⟨(R u85 Z1168 85),(R u63 (R u47 Z2401 47) 63),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1187,(R Z2485 u111 111),(R u65 Z19 65)⟩,⟨Z404,Z1423,(R Z2907 u116 116),Z404⟩,⟨Z721,Z1580,Z3325,Z721⟩,⟨Z954,Z2025,Z3957,Z954⟩⟩,⟨⟨(R u65 Z70 65),Z1223,(R Z2643 u116 116),(R u65 Z70 65)⟩,⟨Z488,(R u85 Z1488 85),(R u121 Z2938 121),Z488⟩,⟨Z785,Z1653,Z3598,Z785⟩,⟨(R u52 Z1005 52),(R u100 Z2055 100),Z4027,(R u52 Z1005 52)⟩⟩,⟨⟨Z146,(R u121 Z1274 121),(R Z2776 u53 53),Z146⟩,⟨Z544,Z1517,(R u57 Z3112 57),Z544⟩,⟨Z811,Z1808,Z3749,Z811⟩,⟨(R u21 Z1078 21),Z2276,Z4075,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u63 Z2823 63),(R u100 Z187 100)⟩,⟨Z612,Z1541,Z3210,Z612⟩,⟨Z920,(R u37 Z1913 37),Z3909,Z920⟩,⟨(R u21 Z1130 21),Z2369,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1197,(R u121 Z2516 121),(R u1 Z36 1)⟩,⟨(R u65 Z437 65),Z1432,(R u57 Z2925 57),(R u65 Z437 65)⟩,⟨Z751,Z1587,Z3445,Z751⟩,⟨Z968,(R u100 Z2042 100),Z3966,Z968⟩⟩,⟨⟨(R u1 Z90 1),Z1227,(R u60 (R u52 Z2652 52) 60),(R u1 Z90 1)⟩,⟨Z502,Z1500,(R u121 Z2942 121),Z502⟩,⟨Z790,Z1657,Z3661,Z790⟩,⟨(R Z1038 u116 116),(R (R Z2086 u33 33) u42 42),Z4050,(R Z1038 u116 116)⟩⟩,⟨⟨Z158,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2793,Z158⟩,⟨Z554,Z1521,(R u121 Z3150 121),Z554⟩,⟨Z818,(R u100 Z1851 100),Z3810,Z818⟩,⟨(R u21 Z1085 21),(R Z2325 u111 111),(R (R Z4117 u42 42) u106 106),(R u21 Z1085 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1372,Z2839,(R Z296 u69 69)⟩,⟨Z648,Z1545,Z3304,Z648⟩,⟨Z924,(R u101 Z1939 101),(R (R Z3929 u42 42) u106 106),Z924⟩,⟨(R u21 Z1142 21),(R Z2377 u106 106),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1214,(R Z2590 u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z450 65),(R Z1445 u124 124),(R u121 Z2930 121),(R u65 Z450 65)⟩,⟨(R Z772 u111 111),Z1606,Z3501,(R Z772 u111 111)⟩,⟨Z980,Z2046,Z3973,Z980⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1239 57),(R u60 (R u52 Z2662 52) 60),(R u65 Z116 65)⟩,⟨Z515,Z1506,(R u121 Z2977 121),Z515⟩,⟨Z794,(R u100 Z1754 100),Z3670,Z794⟩,⟨(R u21 Z1044 21),(R (R Z2112 u97 97) u106 106),Z4057,(R u21 Z1044 21)⟩⟩,⟨⟨Z178,Z1328,Z2797,Z178⟩,⟨Z558,Z1530,(R (R (R Z3180 u58 58) u64 64) u190 190),Z558⟩,⟨Z825,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3823,Z825⟩,⟨(R u85 Z1106 85),Z2344,Z4125,(R u85 Z1106 85)⟩⟩,⟨⟨Z334,Z1388,Z2859,Z334⟩,⟨Z702,Z1558,(R (R Z3311 u124 124) u127 127),Z702⟩,⟨Z929,(R u47 (R u37 Z1960 37) 47),Z3943,Z929⟩,⟨(R u85 Z1159 85),(R u63 (R u47 Z2392 47) 63),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1218,Z2610,(R u65 Z64 65)⟩,⟨Z462,(R u21 Z1456 21),(R u121 Z2934 121),Z462⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),Z3522,Z777⟩,⟨(R Z988 u81 81),Z2051,(R (R Z4023 u42 42) u106 106),(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),Z2764,(R u65 Z126 65)⟩,⟨Z520,Z1513,(R u121 Z3040 121),Z520⟩,⟨Z805,(R u100 Z1796 100),Z3703,Z805⟩,⟨(R u85 Z1066 85),(R u108 (R u100 Z2254 100) 108),Z4069,(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1338,(R Z2804 u117 117),(R u100 Z183 100)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1537,Z3206,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z898,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3868,Z898⟩,⟨(R u85 Z1111 85),(R Z2352 u42 42),Z4134,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z375 u136 136),Z1392,(R (R Z2883 u64 64) u184 184),(R Z375 u136 136)⟩,⟨Z715,(R u63 Z1566 63),Z3317,Z715⟩,⟨Z936,(R u101 Z1996 101),Z3951,Z936⟩,⟨(R u85 Z1170 85),Z2435,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1191,Z2488,(R u65 Z21 65)⟩,⟨Z405,Z1425,(R Z2908 u116 116),Z405⟩,⟨Z722,Z1582,Z3327,Z722⟩,⟨Z956,Z2026,Z3963,Z956⟩⟩,⟨⟨(R u65 Z71 65),Z1224,(R Z2644 u116 116),(R u65 Z71 65)⟩,⟨Z491,(R u85 Z1490 85),(R u121 Z2939 121),Z491⟩,⟨Z787,Z1654,Z3602,Z787⟩,⟨Z1017,(R u100 Z2056 100),Z4035,Z1017⟩⟩,⟨⟨Z149,(R u121 Z1277 121),Z2790,Z149⟩,⟨Z546,Z1518,(R u63 (R u57 Z3118 57) 63),Z546⟩,⟨Z812,(R Z1817 u97 97),Z3756,Z812⟩,⟨(R u21 Z1080 21),(R u47 (R u37 Z2278 37) 47),(R (R Z4114 u42 42) u106 106),(R u21 Z1080 21)⟩⟩,⟨⟨Z284,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2824 63),Z284⟩,⟨(R Z640 u5 5),Z1542,(R u63 (R u47 Z3227 47) 63),(R Z640 u5 5)⟩,⟨Z921,(R Z1931 u166 166),Z3910,Z921⟩,⟨(R u21 Z1131 21),Z2370,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1202,Z2541,(R u1 Z37 1)⟩,⟨(R u65 Z440 65),Z1434,(R u57 Z2926 57),(R u65 Z440 65)⟩,⟨Z755,Z1591,Z3488,Z755⟩,⟨Z969,(R u100 Z2043 100),(R (R Z3970 u42 42) u106 106),Z969⟩⟩,⟨⟨(R u1 Z91 1),Z1228,(R u52 Z2654 52),(R u1 Z91 1)⟩,⟨(R Z507 u106 106),Z1501,(R u121 Z2943 121),(R Z507 u106 106)⟩,⟨Z791,Z1658,Z3663,Z791⟩,⟨(R Z1039 u116 116),(R u121 Z2102 121),(R (R Z4054 u42 42) u106 106),(R Z1039 u116 116)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2794,(R u100 Z174 100)⟩,⟨Z555,Z1525,(R (R Z3155 u117 117) u127 127),Z555⟩,⟨Z819,(R u108 (R u100 Z1853 100) 108),Z3816,Z819⟩,⟨(R u85 Z1103 85),Z2329,(R (R Z4120 u42 42) u106 106),(R u85 Z1103 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1373,(R (R Z2853 u117 117) u127 127),(R Z298 u69 69)⟩,⟨Z660,Z1546,Z3305,Z660⟩,⟨Z925,(R u101 Z1940 101),Z3932,Z925⟩,⟨(R u85 Z1156 85),(R u63 (R u47 Z2385 47) 63),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1215,(R Z2591 u116 116),(R u1 Z43 1)⟩,⟨Z455,(R Z1446 u124 124),(R u121 Z2931 121),Z455⟩,⟨(R Z773 u111 111),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3517,(R Z773 u111 111)⟩,⟨Z982,Z2047,Z3974,Z982⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),(R u60 (R u52 Z2665 52) 60),(R u65 Z117 65)⟩,⟨Z516,Z1507,(R u121 Z2979 121),Z516⟩,⟨Z795,(R (R Z1763 u97 97) u106 106),Z3694,Z795⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,Z4061,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z179,Z1335,Z2799,Z179⟩,⟨Z565,Z1532,(R (R (R Z3181 u58 58) u64 64) u190 190),Z565⟩,⟨Z883,(R u101 Z1889 101),Z3825,Z883⟩,⟨(R u85 Z1107 85),Z2345,Z4126,(R u85 Z1107 85)⟩⟩,⟨⟨Z335,Z1389,Z2863,Z335⟩,⟨Z705,(R u63 Z1560 63),(R (R Z3312 u124 124) u127 127),Z705⟩,⟨(R Z930 u81 81),(R u47 (R u37 Z1969 37) 47),Z3945,(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),(R u63 (R u47 Z2394 47) 63),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1219,Z2613,(R u65 Z66 65)⟩,⟨Z470,(R Z1470 u157 157),(R u121 Z2935 121),Z470⟩,⟨Z780,Z1640,Z3524,Z780⟩,⟨Z989,Z2052,Z4024,Z989⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),Z2767,(R u65 Z128 65)⟩,⟨Z521,Z1514,(R u121 Z3041 121),Z521⟩,⟨Z806,(R u100 Z1797 100),Z3706,Z806⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u108 (R u100 Z2258 100) 108),Z4070,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z184,Z1339,Z2806,Z184⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1538,Z3207,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z901,Z1905,Z3896,Z901⟩,⟨(R u85 Z1112 85),Z2358,Z4141,(R u85 Z1112 85)⟩⟩,⟨⟨Z400,Z1393,Z2887,Z400⟩,⟨Z718,(R u63 Z1571 63),Z3318,Z718⟩,⟨Z941,(R u101 Z2000 101),Z3952,Z941⟩,⟨(R u85 Z1171 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
