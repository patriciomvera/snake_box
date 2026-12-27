import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 57349) (lf 57349)) (lf 1035927981531652230) (lf 14832738445) (lf 62129722662989)) (node (node (lf 9731956871) (lf 116559507521576) (lf 9731956871) (lf 9731956871)) (lf 62126769446959) (lf 9002984002601856041108) (lf 8892402629997261095088)) (node (node (lf 30238247673863) (lf 131956697071716) (lf 30238247673863) (lf 30238247673863)) (lf 12282290327) (lf 139103322218715) (lf 17114816731)) (node (lf 1318945) (lf 17114325179) (lf 194620404039779) (lf 3260675))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (lf 385069) (lf 16040845519) (lf 139104127590573)) (node (node (lf 6493974569610265067656) (lf 138550545711156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318390276241) (lf 9076798002144061571270) (lf 2056437)) (node (lf 12282159251) (lf 100067639099544) (lf 12913153249393756520526) (lf 9445872513900345131228)) (node (lf 15100813457) (lf 106115557105825) (lf 128108474179749) (lf 3277079))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 132506252353681) (lf 13503584176538181550126)) (node (node (lf 12013723795) (lf 125357211287616) (lf 12013723795) (lf 12013723795)) (lf 11289668611578937106450) (lf 8255152219) (lf 16980549845)) (node (lf 10268876937) (lf 9224227824150620029082) (lf 14967038159) (lf 572022031244836926)) (node (lf 10773348923201055662084) (lf 56630687883271) (lf 4353900032388126785574) (lf 3195179))) (node (node (node (lf 9739988966106397196292) (lf 98966247473176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879702695) (lf 14430134419) (lf 62129856946225)) (node (node (lf 46732801155093) (lf 126458065109076) (lf 46732801155093) (lf 46732801155093)) (lf 12685058197) (lf 68725987057755) (lf 17114783959)) (node (lf 10805797015) (lf 69823216705591) (lf 123709890961617) (lf 141304358904033)) (node (lf 56627600613383) (lf 14631420108) (lf 7584161895) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 6376005711) (lf 68726792429645)) (node (node (lf 113811198713999) (lf 126455112319016) (lf 113811198713999) (lf 113811198713999)) (lf 35737416605713) (lf 52232641470535) (lf 1007735)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 12953510069) (lf 139103322218701) (lf 2072701)) (node (lf 4362346513) (lf 17114325167) (lf 59930162520133) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (lf 1433773) (lf 62128917192783) (lf 1135039063399170220)) (node (node (lf 7674638256168252850312) (lf 116560447045686) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 9076798002144061472918) (lf 2056439)) (node (lf 14429642887) (lf 4228341811) (lf 140202833862875) (lf 9335178535360133824700)) (node (lf 123708011454617) (lf 46734412128261) (lf 8707908163813707907236) (lf 3277083))) (node (node (node (lf 13355786375) (lf 92368640737296) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 1080987069898653840) (lf 140203907735759)) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 8255135771) (lf 16443416757)) (node (lf 1270064576834265106) (lf 106115557138605) (lf 1843297) (lf 140204578824415)) (node (lf 125906229469349) (lf 118211393151111) (lf 128108608413863) (lf 3326251))) (node (node (node (lf 84122371432581) (lf 116558433779736) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 51132995510293) (lf 508967238281003056)) (node (node (lf 46732801122309) (lf 123159664394326) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 8389369947) (lf 16577650871)) (node (lf 12819112087) (lf 11732696719070832541742) (lf 141302345474209) (lf 141304224686273)) (node (lf 10847144907794660253702) (lf 7315529805) (lf 62129454227497) (lf 3293509)))) (node (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (lf 468396903785332744) (lf 7449862223) (lf 13429788191944442740780)) (node (node (lf 927837190414786694) (lf 100067638165556) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695639569) (lf 531476438915366982) (lf 1007715)) (node (node (lf 10268893331) (lf 139654889193596) (lf 10268893331) (lf 10268893331)) (lf 12953510041) (lf 1826911) (lf 68727664902236)) (node (lf 53328528744465) (lf 4362584112) (lf 59930162274341) (lf 3326217))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 62128917192721) (lf 62129856897103)) (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497287824) (lf 123709622509721) (lf 2056419)) (node (lf 18143619768341) (lf 549473243359494170) (lf 15101321431) (lf 69827243663423)) (node (lf 29140078370853) (lf 125908377247941) (lf 1892455) (lf 3227941))) (node (node (node (lf 13355901063) (lf 1179664) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 5704933395) (lf 140203773452463)) (node (node (lf 3556941843) (lf 1867876) (lf 3556941843) (lf 3556941843)) (lf 1482805) (lf 16846135515) (lf 974903)) (node (lf 119859250946194) (lf 864795044787683500) (lf 53332622934096) (lf 9445881521099734106302)) (node (lf 125906229436549) (lf 126457663250566) (lf 8781695141208057757862) (lf 3326257))) (node (node (node (lf 756688309476966532) (lf 126454038577176) (lf 756688309476966532) (lf 756688309476966532)) (lf 16040583343) (lf 50583239688212) (lf 132507192107217)) (node (node (lf 117108257235077) (lf 138552827412566) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 68725987057741) (lf 8389615675)) (node (lf 12819030159) (lf 106115691372719) (lf 9445746397716005191888) (lf 1157564759124213952)) (node (lf 127005875314855) (lf 7315628109) (lf 128108608659625) (lf 3227975)))) (node (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (lf 15637749927) (lf 14027448463) (lf 139104396091597)) (node (node (lf 44532435656713) (lf 123157382692916) (lf 44532435656713) (lf 44532435656713)) (lf 132503030849705) (lf 531476438915268630) (lf 811059)) (node (lf 14429659287) (lf 12148088985) (lf 69825498701911) (lf 139105067180253)) (node (lf 10805780625) (lf 12953575601) (lf 486445941139210276) (lf 3211535))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (lf 3020201997) (lf 123709085573265) (lf 69826438291535)) (node (node (lf 10403094675) (lf 1572928) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 123159866671256) (lf 1859763)) (node (lf 17593863946248) (lf 12819325083) (lf 140202699612375) (lf 572024230805094494)) (node (lf 55528088969221) (lf 116561924366468) (lf 56631493189671) (lf 3211559))) (node (node (node (lf 22541666164743) (lf 131951059927056) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 14430150867) (lf 1144046262788145326)) (node (node (lf 3556974613) (lf 2080894) (lf 3556974613) (lf 3556974613)) (lf 29140413874196) (lf 16846119067) (lf 7986798679)) (node (lf 6241296397) (lf 69823350956091) (lf 53332622835744) (lf 9408965512754617893054)) (node (lf 30239724216359) (lf 181425459019852) (lf 1908841) (lf 3211583))) (node (node (node (lf 95117487743109) (lf 98967321215016) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622121) (lf 121510330671253) (lf 132507057856689)) (node (node (lf 954862087049461892) (lf 131956428636256) (lf 954862087049461892) (lf 954862087049461892)) (lf 531454995955236886) (lf 6241820749) (lf 13946306041455445753914)) (node (lf 999903581619568790) (lf 140200686117039) (lf 9445746397715736690848) (lf 3187075)) (node (lf 127005338427527) (lf 14832738501) (lf 131957033582760) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (lf 1384489) (lf 15906480269) (lf 62129722662957)) (node (node (lf 96216999387271) (lf 117659019165736) (lf 96216999387271) (lf 96216999387271)) (lf 35737416605737) (lf 9003002017000365523092) (lf 9445818464107209818288)) (node (node (lf 47830433718279) (lf 138553766936676) (lf 47830433718279) (lf 47830433718279)) (lf 16577388711) (lf 139103053766869) (lf 17114816699)) (node (lf 2214797329) (lf 12819292335) (lf 15504023779) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 16040714383) (lf 130307497500845)) (node (node (lf 7674566190327676371080) (lf 139650057355316) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833321) (lf 8191327264458147414166) (lf 2007267)) (node (lf 14429642899) (lf 105565331456152) (lf 12913288357932669026382) (lf 9445872513900345131196)) (node (lf 15101075617) (lf 9445602264933595480224) (lf 130307497435301) (lf 3293463))) (node (node (node (lf 4765048839) (lf 3309947) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 1080987069898670284) (lf 140203907735783)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 6376087635) (lf 16980549813)) (node (lf 14563877013) (lf 106115557187765) (lf 17114587351) (lf 141304358985967)) (node (lf 10773348927599370608644) (lf 1468220762757849094) (lf 4353927054535982366758) (lf 3244331))) (node (node (node (lf 9740061023700435124228) (lf 100065759117336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 981902380739747986) (lf 62129856716849)) (node (node (lf 3556941829) (lf 131955623329876) (lf 3556941829) (lf 3556941829)) (lf 12148056213) (lf 6510321755) (lf 17114783927)) (node (lf 10805797007) (lf 69823216672815) (lf 141302345474265) (lf 141304358904001)) (node (lf 56628540203047) (lf 1679437) (lf 62129454243881) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 7449747535) (lf 68726792429613)) (node (node (lf 11745222791) (lf 131952670539816) (lf 11745222791) (lf 11745222791)) (lf 62126769446957) (lf 52232641470487) (lf 974947)) (node (node (lf 10256632912558071889926) (lf 139653412798566) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12282405033) (lf 139103053717709) (lf 68727664902236)) (node (lf 6509830161) (lf 1581121) (lf 55531981545509) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 53331750412305) (lf 1135037413527748780)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 9076798001593970114710) (lf 2023651)) (node (lf 14429905047) (lf 4228341787) (lf 15101321435) (lf 9445872510601273245884)) (node (lf 123708011454609) (lf 55531042021381) (lf 9003056068993060733092) (lf 3211553))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 1728595) (lf 140203907735727)) (node (node (lf 1677893651) (lf 1736788) (lf 1677893651) (lf 1677893651)) (lf 12282388627) (lf 4501428942933745877018) (lf 1040503)) (node (lf 12550627475) (lf 139101174472885) (lf 53332690051153) (lf 140204578824383)) (node (lf 125905424130181) (lf 127007486173319) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 92918464454789) (lf 117657945423896) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 50583239802948) (lf 508967238012370992)) (node (node (lf 117108257235091) (lf 125358687682646) (lf 117108257235091) (lf 117108257235091)) (lf 34638307680295) (lf 53332555767885) (lf 2056315)) (node (lf 14966595735) (lf 106115691405495) (lf 141302345441489) (lf 141304224555201)) (node (lf 10847144912193109417990) (lf 6241755205) (lf 7047258153) (lf 3342661)))) (node (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (lf 468400752277372936) (lf 14027448519) (lf 139104396091621)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 423386199232135190) (lf 1007699)) (node (lf 118207768879251) (lf 12282306713) (lf 53332690034775) (lf 8389492828)) (node (lf 53330676293657) (lf 4362584096) (lf 486445941139456068) (lf 3178765))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 12396644407632502292496) (lf 62129856897071)) (node (node (lf 3422740499) (lf 131953610063926) (lf 3422740499) (lf 3422740499)) (lf 8855301943827363070096) (lf 123709622493337) (lf 2056403)) (node (lf 13745439023113) (lf 12819341499) (lf 140202833862863) (lf 69827243532351)) (node (lf 55528357437477) (lf 117111747289221) (lf 61029942616135) (lf 3309861))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 6107619411) (lf 131407143362735)) (node (node (lf 5704425491) (lf 1884262) (lf 5704425491) (lf 5704425491)) (lf 29140480991253) (lf 14967070931) (lf 8523800679)) (node (lf 2214813717) (lf 1135012671898730668) (lf 436900847076114464) (lf 9445881521099733975230)) (node (lf 810742502202318980) (lf 647245) (lf 9076843046387410583718) (lf 3227955))) (node (node (node (lf 756688309946753158) (lf 131951596797976) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040452239) (lf 117112149942421) (lf 132507192107185)) (node (node (lf 117110136316053) (lf 139652339056726) (lf 117110136316053) (lf 117110136316053)) (lf 279253416822489110) (lf 6510321741) (lf 8523833435)) (node (lf 14966513807) (lf 12953575607) (lf 8302034753247350751392) (lf 1157564758318907584)) (node (lf 127004935774343) (lf 14027432133) (lf 132506789404841) (lf 3260743)))) (node (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (lf 11879653541) (lf 14966972615) (lf 139104396091565)) (node (node (lf 44533509398537) (lf 125356405981236) (lf 44533509398537) (lf 44533509398537)) (lf 106114751783057) (lf 135804250415255) (lf 679987)) (node (lf 100615582834823) (lf 12953395353) (lf 69825498701903) (lf 139105067180221)) (node (lf 12953329817) (lf 17248559295) (lf 130307497681093) (lf 3162391))) (node (node (node (lf 4764803079) (lf 3162491) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 132505178595473) (lf 69826438291503)) (node (node (lf 12013707411) (lf 116561118134336) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 1794139) (lf 1728691)) (node (lf 17593863929864) (lf 16845889723) (lf 14967070935) (lf 572024230805094462)) (node (lf 55528894341157) (lf 125358017388676) (lf 61029808136231) (lf 3227943))) (node (node (node (lf 13745036271621) (lf 138548129792016) (lf 13745036271621) (lf 13745036271621)) (lf 4228243495) (lf 14698586323) (lf 1144045712428351662)) (node (node (lf 5704458261) (lf 117661971955796) (lf 5704458261) (lf 5704458261)) (lf 3557064724) (lf 9224371956933029675162) (lf 7986798647)) (node (lf 17593931038732) (lf 35738356211759) (lf 53332488618016) (lf 141304359002353)) (node (lf 56628003282983) (lf 1695949) (lf 62129454243941) (lf 3244351))) (node (node (node (lf 112161729937549) (lf 100066832859176) (lf 112161729937549) (lf 112161729937549)) (lf 26941189333009) (lf 9003002018649834406084) (lf 132507057660081)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 531458844581478422) (lf 8389369941) (lf 17114833147)) (node (lf 999903581619568782) (lf 17114341567) (lf 9445746396616225063072) (lf 3195139)) (node (lf 127005875298439) (lf 15906480325) (lf 131957033566376) (lf 3195211))))) (node (node (node (node (node (lf 155655) (lf 3178833) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 1695823) (lf 68727060930637)) (node (node (lf 11745239183) (lf 123156577386536) (lf 11745239183) (lf 11745239183)) (lf 26941055115281) (lf 9003002018649834291348) (lf 9445818464106941382832)) (node (node (lf 47832447000599) (lf 139653278580836) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 123709890928845) (lf 16846119099)) (node (lf 4362346521) (lf 140200551833775) (lf 15436906723) (lf 3318163))) (node (node (node (lf 11074084997) (lf 3195245) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 8781650092566125265038) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 105565330604086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766673) (lf 9076798002144061571222) (lf 2007251)) (node (lf 118209782145171) (lf 105565197238424) (lf 12913288357382577635406) (lf 9445872513900345000124)) (node (lf 106113677861009) (lf 1613893) (lf 9003074085041039229124) (lf 3326231))) (node (node (node (lf 10134560903) (lf 3342715) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 1080978823360118928) (lf 132507192058063)) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 8255168603) (lf 16443547861)) (node (lf 7969714099905612644488) (lf 139101174472891) (lf 17114587343) (lf 141304358953199)) (node (lf 99517413531813) (lf 1468229558850871302) (lf 131407277777095) (lf 3260715))) (node (node (node (lf 84122371432583) (lf 105563317338136) (lf 84122371432583) (lf 84122371432583)) (lf 11879702671) (lf 1744981) (lf 62129722499121)) (node (node (lf 5704425477) (lf 138552693194836) (lf 5704425477) (lf 5704425477)) (lf 103915996881045) (lf 68725718605909) (lf 16577781975)) (node (lf 12819112091) (lf 11732417495893935570990) (lf 123709890961569) (lf 141304358772929)) (node (lf 56628540137479) (lf 5436448837) (lf 7047274537) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (lf 57727649128485) (lf 6375989319) (lf 13429734148748914294828)) (node (node (lf 13892706439) (lf 138549740404776) (lf 13892706439) (lf 13892706439)) (lf 35737416572945) (lf 47834326425623) (lf 974931)) (node (node (lf 10256777027746147745798) (lf 138554572243056) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12282405017) (lf 1008927827197329612) (lf 8389607532)) (node (lf 6510092321) (lf 35738356162593) (lf 59930430971973) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 62128917192781) (lf 1957999)) (node (node (lf 1543675923) (lf 123157516910646) (lf 1543675923) (lf 1543675923)) (lf 132504104607889) (lf 123709622509781) (lf 2023635)) (node (lf 118209782145159) (lf 8254906427) (lf 123710025162959) (lf 2089087)) (node (lf 1008911880453030032) (lf 1459212463857246212) (lf 9003074083391570215076) (lf 3178789))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 5839167571) (lf 132507191861423)) (node (node (lf 29138736029715) (lf 1753174) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 14967087323) (lf 974951)) (node (lf 14698111123) (lf 139101174472877) (lf 53332690051105) (lf 140203773386943)) (node (lf 125906229502117) (lf 127008023044231) (lf 9076870068535266394310) (lf 3211569))) (node (node (node (lf 92919001325701) (lf 123155503644696) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 50583239802900) (lf 508966138500743216)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 34638307680279) (lf 68725987057749) (lf 8523849851)) (node (lf 14966841505) (lf 12953575611) (lf 123709622460577) (lf 141303419248833)) (node (lf 100617059377319) (lf 7315497029) (lf 7584161833) (lf 3162439)))) (node (node (node (node (lf 1409359877) (lf 3293535) (lf 1409359877) (lf 1409359877)) (lf 468400752277356552) (lf 14966989007) (lf 132507057823949)) (node (node (lf 26939175837705) (lf 1474612) (lf 26939175837705) (lf 26939175837705)) (lf 91882494582086001678942224) (lf 531476438915366934) (lf 1007667)) (node (lf 10268893319) (lf 12953493673) (lf 69825498701915) (lf 141304224768221)) (node (lf 53330676293649) (lf 35738289045536) (lf 486445941139456036) (lf 3244301))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (lf 3288702989) (lf 12396716465226540220432) (lf 69826572574799)) (node (node (lf 5570224147) (lf 138550679928886) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 119311374647448) (lf 2056371)) (node (lf 17593863946260) (lf 12685107355) (lf 15101321423) (lf 69826975227999)) (node (lf 29139809902597) (lf 125907840311429) (lf 57731273252903) (lf 3326245))) (node (node (node (lf 1122313) (lf 125353990062096) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 5839151123) (lf 140203773255855)) (node (node (lf 46732801122323) (lf 1966192) (lf 46732801122323) (lf 46732801122323)) (lf 3557179428) (lf 16846151899) (lf 8523800663)) (node (lf 6241345557) (lf 1564735) (lf 53332622934048) (lf 9445881521099197104318)) (node (lf 1026915284316102788) (lf 745549) (lf 9076870068535266164902) (lf 3309875))) (node (node (node (lf 756688309946753156) (lf 138548666662936) (lf 756688309946753156) (lf 756688309946753156)) (lf 8781505959783715618958) (lf 121510599237781) (lf 141303419363537)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 531458844581576742) (lf 8389402717) (lf 8523833403)) (node (lf 855771900466610318) (lf 140200686117047) (lf 9445746397716005191840) (lf 1157563658807279808)) (node (lf 100617059360903) (lf 14832771277) (lf 132506789388457) (lf 3293511)))) (node (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (lf 15637749925) (lf 16040714439) (lf 132507057627309)) (node (node (lf 2951623176328392572936) (lf 126455917625396) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 132504104607919) (lf 135804653068487) (lf 549504032302579762)) (node (lf 118207768879239) (lf 105565331554472) (lf 69825364451415) (lf 141304224522429)) (node (lf 15100813465) (lf 12953559217) (lf 130307497681061) (lf 3211543))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (lf 486415151055273996) (lf 132506252353741) (lf 13503521126143398363182)) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (lf 3959873587) (lf 6376104027) (lf 9224480056518695862450)) (node (lf 14563877015) (lf 12550824091) (lf 17114587355) (lf 572024230804963390)) (node (lf 55528894275589) (lf 1630279) (lf 4353927054535982596166) (lf 3309863))) (node (node (node (lf 22541666164741) (lf 139647641436176) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 14295916691) (lf 1974385)) (node (node (lf 29138736029701) (lf 123159530176596) (lf 29138736029701) (lf 29138736029701)) (lf 103915996995749) (lf 1810525) (lf 7986667575)) (node (lf 50579682574356) (lf 69823350956087) (lf 123710025212121) (lf 141304359002337)) (node (lf 30239321546759) (lf 1794253) (lf 7047274597) (lf 3277119))) (node (node (node (lf 112161729912964) (lf 105564391079976) (lf 112161729912964) (lf 112161729912964)) (lf 62125695688745) (lf 8117540287063797563540) (lf 9445818464107210014928)) (node (node (lf 30238247673875) (lf 139653010145376) (lf 30238247673875) (lf 30238247673875)) (lf 12282388647) (lf 8389369933) (lf 16980599003)) (node (lf 999903581619536014) (lf 12819325111) (lf 1859683) (lf 3227907)) (node (lf 819750800968704134) (lf 13758931085) (lf 1941613) (lf 3244363))))) (node (node (node (node (node (lf 141838207991812) (lf 3211601) (lf 141838207991812) (lf 141838207991812)) (lf 22542605918217) (lf 5436465223) (lf 68727060930605)) (node (node (lf 13892722831) (lf 125355600674856) (lf 13892722831) (lf 13892722831)) (lf 62125695672361) (lf 1761367) (lf 9445818463007429755056)) (node (node (lf 47832446984211) (lf 131956831289446) (lf 47832446984211) (lf 47832446984211)) (lf 9076653868811560468630) (lf 139103322218709) (lf 1144052860663316666)) (node (lf 6509830169) (lf 17114325175) (lf 1876069) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (lf 163831125229612) (lf 1712209) (lf 1080994217999302828)) (node (node (lf 7674638256168252850316) (lf 1490998) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607917) (lf 9076770979996205891734) (lf 2007219)) (node (lf 12282159239) (lf 1531963) (lf 123710025195735) (lf 9445872513899808129212)) (node (lf 123705863905425) (lf 55531042086981) (lf 9003074085041039229092) (lf 3244315))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 1080987069898670224) (lf 132507192058031)) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 6376087579) (lf 16443547829)) (node (lf 1269787) (lf 139100906021045) (lf 9371954918371161194702) (lf 141304358887647)) (node (lf 125905692598437) (lf 127008023109831) (lf 131407277777063) (lf 3309867))) (node (node (node (lf 92919001325703) (lf 1245208) (lf 92919001325703) (lf 92919001325703)) (lf 16040468655) (lf 51132995624981) (lf 508967238281003088)) (node (node (lf 5704687637) (lf 139652204838996) (lf 5704687637) (lf 5704687637)) (lf 9002857884217955877012) (lf 6241869909) (lf 16577781943)) (node (lf 10805764239) (lf 11732696719620923932718) (lf 141302345474257) (lf 141304224686305)) (node (lf 10846928735012546469894) (lf 6241787981) (lf 7584161893) (lf 3227973)))) (node (node (node (node (lf 9798992004) (lf 3162451) (lf 9798992004) (lf 9798992004)) (lf 468400752277372964) (lf 7449731143) (lf 13429788193594314162220)) (node (node (lf 13892968591) (lf 139649252048936) (lf 13892968591) (lf 13892968591)) (lf 62126769446953) (lf 52232641372183) (lf 974899)) (node (node (lf 10256777044238822162438) (lf 139654083887216) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12953510057) (lf 1135028616763703500) (lf 8389607516)) (node (lf 35736342700049) (lf 35738289045536) (lf 57731139018789) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (lf 12483674284) (lf 53331750395921) (lf 69826572574823)) (node (node (lf 3422724115) (lf 125356540198966) (lf 3422724115) (lf 3422724115)) (lf 8855301943827497320616) (lf 119311441764505) (lf 2023603)) (node (lf 1253401) (lf 8254873627) (lf 140202833862871) (lf 69827243663455)) (node (lf 1351717) (lf 1459221259950268420) (lf 9003074085041038983332) (lf 3195173))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 6107603027) (lf 140203773452495)) (node (node (lf 46730922074131) (lf 1835104) (lf 46730922074131) (lf 46730922074131)) (lf 837769598330101906) (lf 14832853203) (lf 974935)) (node (lf 14698373275) (lf 139100905971885) (lf 53332689952801) (lf 9445881521099734106334)) (node (lf 125905692565637) (lf 117661570228358) (lf 9076870068535266394278) (lf 3244337))) (node (node (node (lf 92919001391241) (lf 125354526933016) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 46734747664404) (lf 141303419363565)) (node (node (lf 99516071190661) (lf 131955757547606) (lf 99516071190661) (lf 99516071190661)) (lf 30239992635415) (lf 6510321749) (lf 8389615707)) (node (lf 14966841499) (lf 140200686117051) (lf 141302345441441) (lf 1157564759124345024)) (node (lf 127005338443943) (lf 5167947789) (lf 132506789404901) (lf 3211591)))) (node (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (lf 11879653543) (lf 16040730831) (lf 132507057823917)) (node (node (lf 26940249612297) (lf 117659824472116) (lf 26940249612297) (lf 26940249612297)) (lf 91882494649641645491191824) (lf 531472590289027094) (lf 811091)) (node (lf 12282175639) (lf 12953493657) (lf 53332690001999) (lf 141304224768189)) (node (lf 10625756967207516176400) (lf 4362469408) (lf 468429893160960036) (lf 3293453))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 132506252353743) (lf 69826572574767)) (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 123159866687640) (lf 1859795)) (node (lf 13745371906056) (lf 16845873339) (lf 17114603743) (lf 69826438225983)) (node (lf 55528894308389) (lf 125908377182341) (lf 61029808365639) (lf 3162407))) (node (node (node (lf 13745036271623) (lf 126453501706256) (lf 13745036271623) (lf 13745036271623)) (lf 4228259887) (lf 12470404365078758055954) (lf 1080995317645164718)) (node (node (lf 1677893637) (lf 2064508) (lf 1677893637) (lf 1677893637)) (lf 3557179412) (lf 14698569883) (lf 8523800631)) (node (lf 6241394709) (lf 35738356244535) (lf 436900847076114464) (lf 9445881518900173848766)) (node (lf 1368103) (lf 745551) (lf 9076870067985174806694) (lf 3162431))) (node (node (node (lf 9887797121270329483268) (lf 139648178307096) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450033) (lf 119311307415701) (lf 132507057856721)) (node (node (lf 954846693886673028) (lf 126458870415456) (lf 954846693886673028) (lf 954846693886673028)) (lf 531458844581576726) (lf 68725718556749) (lf 8255135803)) (node (lf 999887088542466190) (lf 12953575599) (lf 9445746397716005126304) (lf 3162371)) (node (lf 127005875364007) (lf 15906513101) (lf 128108541542568) (lf 3342663)))) (node (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 13893165199) (lf 139104127590605)) (node (node (lf 2951695233922430500872) (lf 131953475846196) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132503030849681) (lf 122609976533143) (lf 2023669)) (node (lf 118209782161559) (lf 105565331554456) (lf 69825364418639) (lf 139104127525053)) (node (lf 12953329809) (lf 12953559201) (lf 130307766132933) (lf 3227927))) (node (node (node (lf 2617434119) (lf 3195259) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 123709085556881) (lf 13503584177088541343790)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 6241869907) (lf 16980549861)) (node (lf 10805780629) (lf 16845856923) (lf 140202699579599) (lf 572024230268092478)) (node (lf 10773132750418941878276) (lf 56630687948871) (lf 4353927054535982596134) (lf 3162411))) (node (node (node (lf 22541666230281) (lf 92369177608216) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 14698602707) (lf 62129856946257)) (node (node (lf 46730922074117) (lf 125358553464916) (lf 46730922074117) (lf 46730922074117)) (lf 12685058213) (lf 53332555817045) (lf 17114783975)) (node (lf 50579682574348) (lf 69823350956079) (lf 141302345490649) (lf 141304359002305)) (node (lf 56628540153895) (lf 1794255) (lf 57731273498665) (lf 3326271))) (node (node (node (lf 1216014783430647814) (lf 1376296) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 35737416622097) (lf 9003002018649834406036) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 126459138850916) (lf 47830433718291) (lf 47830433718291)) (lf 12819292327) (lf 123709890978005) (lf 16980598971)) (node (lf 999903581216882830) (lf 140200551866551) (lf 6913040483) (lf 3252619)) (node (lf 1035923583082487942) (lf 15906611405) (lf 68727060930661) (lf 3260747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x244e1df85170921 0x245645885e11165 0x1cf248bc0e10269 0x113424a49198dda) (w 0x1c2c349846a9237 0xdbc1bc822e923b 0x1a34349873c923f 0x248e3b2857a9243)) (q (w 0x124e24c868d0925 0x126639586a10e4d 0xadc393c0e105ad 0x1b8429f84a08e57) (w 0x170434c82f8924b 0x16a435185ae924f 0xd8c0ec82f48b53 0x1eb43e181c1044e))) (q (q (w 0x1ddc3be87790efe 0x173a2d7c6d7000e 0x4d2494c6af0d72 0x18bc39d492b820a) (w 0x7240e28626925b 0x1aec23983fb05ce 0x1ab4359874e925f 0x184c01783ba9263)) (q (w 0x1bf4390847b08fe 0xbda499c45b0d82 0x1a6c24a49358d2a 0x1a9423e49378d1e) (w 0x1acc23f447d890a 0xbda242c6c10e42 0x1bec3904939856e 0x1134236493b8d82)))) (q (q (q (w 0x24fe37084a4927b 0x1bb438749418232 0x251608a800e9287 0x1ab425449478222) (w 0x36416b44a38946 0x5424a4c69b0953 0x8024a5c2cb0592 0x226a4a6c26905fe)) (q (w 0x253e44f88a10c26 0x254647d81a3118d 0x254e18c831710f9 0xdb61b68377045d) (w 0x1c924aac57f0b79 0x11fa4abc6fb0ebe 0x184c49d495981e6 0x232446288c112b7))) (q (q (w 0x221a4aec8bb118e 0x222c447888d12b6 0x21043fd495b9102 0x258637d872492bf) (w 0x258e1a586c312ad 0x68c29b87650ae9 0x259e0ce814492cb 0x1d7437d834f0e49)) (q (w 0x25ae1c4822e92d3 0x25b646784b31195 0x23324b7c5e10cd5 0x25ce46789718962) (w 0x22924bac37b0ea5 0x21ea4bbc87d0626 0x25de4bb83110636 0x218c42f830f10c9))))) (q (q (q (q (w 0xcbc0a4497992ee 0x1bb439c432f8992 0x25ee15b82d88993 0x1ce24bec5310949) (w 0x13bc238497f8d26 0x217c18a88649303 0x1bec391498392a6 0x25663648958930b)) (q (w 0x25824c3c35d0e79 0x177447a49898eba 0x2636365873a9317 0xe523cec79d0219) (w 0x17f4394498f86aa 0xae439c83689323 0x3cc44a49938d2a 0x155e2888556932b))) (q (q (w 0x1e8a4cbc6130931 0xc6c43c47858f0a 0x56a3d1c9531126 0x1b2c39e40138026) (w 0x1f1c40b880092a7 0x8ba4ccc22707b2 0xd141a6899b8c96 0x267e325867e933b)) (q (w 0x1b0c4d0c34b0e49 0x89c3c487c89347 0x269622c847e8f93 0x5f24d3c44d08dd) (w 0x1a642cb49a986f6 0x26b637f822e9357 0x1e7a4a0c5431281 0x1e243d2479f9072)))) (q (q (q (w 0x26be30c84988f4b 0x8ba4d8c35d0729 0x6a444949b386fe 0x14c425149b59132) (w 0x26e6379873c936f 0x15c24ddc6fd09b5 0x1a6c23749bd8a12 0x1f1e3e38226937f)) (q (w 0x27060ce85370af1 0x16f24e1c62f0e81 0x26a24e2c57f0c5e 0x12524d4c1a30a6e) (w 0x13d438749c79242 0x272e0c083969393 0xd7417a49cd84ee 0xa4c1cb49cf8dae))) (q (q (w 0x1c1638286bc93a3 0x20ba4e9c69b05ad 0x18f44eac3d912be 0x276637d874e93af) (w 0x1f0c4edc8390ef9 0x92431449dd800e 0x8ba4efc5a50b56 0x1ff24f0c347069e)) (q (w 0x276e1ec800713b6 0xb524f1c6b50eb1 0x20e43fe49e5856e 0x27a6348859493cf) (w 0x27ae36a85190921 0x1b5c4f6c2b705e9 0x1e1e3c4878693df 0x164a3c4c2c7018d)))))) (q (q (q (q (q (w 0x1af24f8c46b0d2e 0xe942d249f38592 0x1bb438549f588d6 0x27be1ae89ee93ef) (w 0x11b24fcc6fd0d79 0x27f627789fb81ce 0x27fe45785ff1165 0x19fc209861d07c1)) (q (w 0x91433e4a018d0a 0x19f43158a038d0a 0x2816381822e8c57 0x1c32503c1050925) (w 0x9dc1cb4a098c0e 0x10c42ac4a0b8d0a 0x283e213855a941b 0x1a508c5fd0e15))) (q (q (w 0x11b23bec77f0efa 0xe8a3bfc2d90d36 0x4e2509c26904c2 0x117c3824a1580be) (w 0x285e3e488368e0b 0x8ba50cc3ed0e15 0x3844bd41ef83de 0x27764ee82269437)) (q (w 0x2876387869505ad 0xbd23e1c7c3044d 0x7c44534a1f8d32 0x1a442c94a2190fe) (w 0x1ff63fe83d89447 0x1c3a1a1c343045d 0x289e2358a258d26 0xb3a514c02500e1)))) (q (q (q (w 0x18842d340c38186 0x28b634a873c9457 0x1dde3bc8777000d 0x15523bcc4ef08d9) (w 0x61c2aa4a2f89de 0x28ce07d84929463 0x1d4251ac1010271 0x1a3c1794a378df6)) (q (w 0x67c42942f385f6 0x18f41ac8a1685f7 0x28e639c873d04be 0x28ee06484dd08fd) (w 0x28f624b869b05f1 0xd4a51fc3b70b55 0x1c2a520c24d066e 0xe1c3ac4a438bfe))) (q (q (w 0x291e06e813a948b 0x223a524c6950e1d 0x1af2525c8830a32 0x1d62526c45d0596) (w 0x13bc49e4a4f8702 0x261a529c0e714a3 0x39c16b49878dae 0x295e22c84a494ab)) (q (w 0xcfe19f833d0d79 0x257e1ec895f1021 0x1c0c5274a598a4a 0x296e1358090949f) (w 0x213252ec28d072d 0x1a4c2484a5f8526 0x5ec088815094c3 0xd0a531c17d0223))))) (q (q (q (q (w 0xe9423e43438692 0x299e209857294cb 0xe5a534c4590901 0x6041c94a6b830a) (w 0x29be27d870e94db 0xb64538c6990b29 0x29d627d893c94e7 0xfdc33f4a7781ce)) (q (w 0x1a5c2de4a798d0a 0x2140544a7b892e 0x29fe317873894fb 0x8ba540c4fb08d9) (w 0x14b42504a838ca2 0x49423084a6950b 0x14bc3a94a878dd2 0x2142544c6e906ea))) (q (q (w 0x14dc3a94a8b80be 0x2a3e2bf85be951b 0x201c3f2c8410fc9 0x2a4e3768a6e9523) (w 0x196254ac50f0ae1 0x1a5c2e04a97883a 0x2a6e2c185ce9533 0x15e254ec6910b79)) (q (w 0x14c42bc4a9f886e 0x10dc29685789543 0x2a962ff870c9547 0x125a553c4dd08f9) (w 0x13744a14a999532 0x2aae36589189553 0x165a556c4ad14ad 0x1d945444aaf874a)))) (q (q (q (w 0x2ac62f288d29513 0x9a4182804f03f9 0x2ace3098722860b 0x174a4e1c6cb1385) (w 0x1b3c48d4ab58092 0x11640798480956f 0xfdc2bd4ab98d92 0x2af6201807c9577)) (q (w 0x24023c3c787000d 0x26ca55fc5ed0bd6 0x14bc49f49b3870a 0x2b0e31786689583) (w 0x2b16147828d10b1 0x1702563c3370d79 0x1bac3944ac98afe 0x2b3650287509597))) (q (q (w 0x2b3e483829110ad 0x2b4646a829110a1 0x8ba569c50708fd 0x2a0256ac34d068a) (w 0x160c2e64ad781ce 0x213c14888c495b3 0x1d4c3258a0495b7 0x279c3f34add8eae)) (q (w 0x2b7e1d789e787b2 0x2b72570c5ed11a9 0x1b7c3218a4f12d6 0x2b9635885ac95c7) (w 0xe043a94ae78e42 0x1d5a574ca05045e 0x296a3aac7550d52 0xcf406147578096))))))) (q (q (q (q (q (q (w 0x290638d8a408187 0x25a252dc4af1571 0x1afc51549698d86 0x28fe3628a3e9457) (w 0x244a496c6d31259 0x1afc57349138db2 0x264e15b89929573 0x1a3c1c783000d)) (q (w 0x1e04003477b8ef6 0x1e063df8226800f 0x89a3dfc7c1044d 0x1f4c16042278f8a) (w 0xb063ea82c08f83 0xf623e2c7f907b1 0x1ffc1ec47d38ff6 0x1fe640083d88fab))) (q (q (w 0x115a1ecc80307b1 0x20742c04457901e 0x1ffe41085808ff7 0x1602400c81b0b01) (w 0x211437c4581903e 0x203e41f86f89007 0x1be240dc8430df1 0x20f43eb46f99076)) (q (w 0x1e6e41e879a8faf 0x1fb23dbc83d0f6d 0x20f441647ed907a 0x1e0641e8780903b) (w 0x115a3e2c83d0f89 0x20f437c4457907a 0x1ebe42087ae8df3 0x1dea40fc8411049)))) (q (q (q (w 0x21043df477b9082 0x1f4e42087d28f7f 0x203a400c8411001 0x20e43c7480f9082) (w 0x1ec641c87b08f1f 0x1f9a3ddc8390f75 0x20e43f847e79072 0x1f0641c87c08fe3)) (q (w 0x1fca3fdc8390ff5 0x20cc00347f39066 0x89e4198226800f 0x1e5a3eac8330fa9) (w 0x205c3f44797902e 0x1fd640b87f48fd3 0x2052405c8171015 0x205c3c14815902e))) (q (q (w 0x1fe640b87f88f07 0x1ed23efc7e10fbd 0x1f843c847b58fc2 0x1f463f087d08f23) (w 0x24ba3f0c3dd1265 0x1a3c4c948178d4a 0x209634c82d89043 0x16b2416c1b714e5)) (q (w 0x137435b87130bfa 0x20ce362847d0902 0xb5241cc1b70b31 0x234241dc1b71356) (w 0xae44ee483d8bd6 0xb5c0da883f8576 0x1b9c2e9484185b6 0x19f2422c1f11087))))) (q (q (q (q (w 0x1c92497c615087a 0x264e3138933849a 0x11fc23e83fb0d66 0x26ae28384850d82) (w 0x11ba539c2b705ad 0x3c40074ae781ce 0xfb44cc4aeb81d6 0x2bb62ca8597046e)) (q (w 0x2bbe44f862f1139 0x22ca578c2930729 0x2342579c8af0bce 0x179c4864af58bce) (w 0x179c4834af79206 0x264c3904af98bba 0x2bee21b85709327 0xfec4c94afd8a66))) (q (q (w 0x1b0449d86fb08f6 0x17c10a4aff8a0e 0x6dc16a4b018522 0x2c161d284829607) (w 0x175c583c62d0e75 0x276a584c6b10dd6 0x156a585c451089e 0x1645854b0d885a)) (q (w 0x26fe4df82d6961f 0x126439282451359 0x76c0f089dc935b 0x2c4e37d87529623) (w 0x2c56152829b045d 0x16fa58bc0fd0ef9 0x2c662bf862f03be 0x83c58dc1b30f8d)))) (q (q (q (w 0x2c761b182f106c2 0xf624dcc5151371 0xf6258fc429085a 0x1564336851b0c02) (w 0x1e0c58e89b9163e 0x17402c80fd0f0e 0x1ce2590c13b026a 0x18043334b238de6)) (q (w 0x2c9e35984a6964b 0x198c58f85151645 0x1cdc59283d89647 0x2c8c2ac851b0a2a) (w 0x1f22592c3610f92 0x198c58f873b0dea 0x35c09d4b299372 0x824596c77d1657))) (q (q (w 0xbdc17a810101fa 0x1fe43fe87c7057a 0x77c5474b2f89e6 0x1c3d0810e9663) (w 0x1efc3ec83689667 0x4e41788212966b 0x2ce607e89da966f 0x155431685110e9d)) (q (w 0x1c942fe84dd0cd2 0x2cee37086fb130a 0x156259ec6eb0e49 0xe5a59fc66b0e6e) (w 0x48c0634b41851e 0x36c2364b4388c2 0x3f43c18b1c968b 0x2cdc09a805d00b2)))))) (q (q (q (q (q (w 0x11b402e8b0e963b 0x2c3e27780db0276 0x156a5a3c42d0852 0x2d1e0c38b4709de) (w 0x2d263fc88290c21 0x1e1a5a5c1010f0d 0x2d3e02e8b4d80b2 0x1e1c15e80fd05ed)) (q (w 0x6cc0ee81d90f92 0x2d4610a82130372 0x3f45a9c2bf05ed 0x2d545a78b5096ab) (w 0x2d460ec87c2969f 0x15525abc4df08d5 0x2d6e26f8b598a2a 0x2c4a5aec1eb041d))) (q (q (w 0x2d863708b5f8a86 0x22da5b1c6e11625 0x189a5b2c37306f6 0xbda5b3c72307fe) (w 0x150c3ac4b698d36 0x2db637f872496d7 0x2c325b7c087014d 0xdec5b14b7189d6)) (q (w 0x2dd63af854316e7 0x2c7c5acc4e316b1 0x17459080cb0f0e 0xff403e4b2180b2) (w 0x236459088d096ef 0x2cfc46c4b21966e 0x2d3c4684b219642 0x2cfe46c89b9163e)))) (q (q (q (w 0x8540ee805d0f0d 0x2d3c5a4823b041e 0x138c279841107b2 0x19b4335855b0ab2) (w 0x1c245908b55167e 0x6e41d64b218da2 0x229a59fc5930b2a 0x61c5908b4f8612)) (q (w 0x1d7c59d4b218bda 0x17b40c386c31642 0x2cee288873c9643 0x2d5607e80cb0269) (w 0x15fc5bcc1df0b81 0x2df61cb88b896f7 0x1d52590c1871642 0x2c844664b7f86f6))) (q (q (w 0x2c6636b8b189643 0x11fa5c0c3ff0e49 0x32c3c14b8381ea 0xd2c0c38b7c970b) (w 0x1a5417a4b219642 0x2e260ee82f8970f 0x199a5c5c75f1625 0xdec1d14b8d8bfa)) (q (w 0x2e46479875f171f 0x2e4e0cf83091099 0x2e562fe84110ccd 0x1da58bc101162d) (w 0x2e5e0ae815f01ae 0x2ca439c832d0f91 0x2e662ac86631646 0x2cb25cdc28f1171))))) (q (q (q (q (w 0xaf417a820903ba 0x13cc1ec87fd0f92 0x9f45928b2e965b 0x156c25e86d1050e) (w 0x2cbe46885590a36 0x2c8c59483610f91 0xa1c13e8b2f1647 0x255c46c4b298da2)) (q (w 0x1b0c2ad8b2f89ba 0x1d7c1bd8b12973b 0x2cbc2aa4b9f91b2 0x2cbe3618b9f0a22) (w 0x1b944828b311215 0x2e743318b2f0dc2 0x2d3c3688b29165f 0x2e7614788b90bda))) (q (q (w 0x2c8c5928b2d0ab5 0x146c18488ab16aa 0x9f43658b9916b2 0x2e4414788bd050e) (w 0x9dc5ce88eb117a 0x61c2f68b21051e 0xa445c98b9a9647 0x2ca62f68b29164b)) (q (w 0x2c943688b2f1171 0x2c962f6828f1652 0x2c8c59282fb1179 0x2c841478291030e) (w 0x2c8e1a588b885f7 0xbee590828f05f6 0x2d5409c80d71695 0x17fc2c94b218276)))) (q (q (q (w 0x2ca63768aa4964b 0x17fc596c4f50e25 0xbec5a388e511be 0x89e11387dc965f) (w 0x279c59f4b4786ce 0x1c2a5a5c6910dde 0x10a42168b4b09ea 0x11fa5a5c5ff0cda)) (q (w 0x1bbc52c4b918192 0x156a5ccc9430e1e 0x61c27a87130cca 0x1a725cdc2fb11ae) (w 0x15042514b9d857a 0x2e86378870e973f 0x23425d1c6e10eb1 0x11945cd88d71696))) (q (q (w 0xbee2f682fb165e 0x2cbe12b82590e75 0x2d2e12b82590e81 0x2c1a5cdc75f1309) (w 0xfc3bb4b078dd6 0x33c2c881390422 0x11b4235805f01be 0x1f14405844f086a)) (q (w 0x102430788231052 0x2e962ad855507d2 0x2e6c30d891f16c5 0x1f4c4034ba78ed2) (w 0xb9c16183229753 0x4e401f82109757 0x2ea421a4bad80b2 0x183c40f87cc975f)))))))) (q (q (q (q (q (q (q (w 0x2ec611b83e9052e 0x2ece3e288230c1d 0x2e925dac23707d2 0xe9c5874ba5846e) (w 0x27c42ad85550812 0x2c3e17d8187174a 0xe8a5d2c05d0421 0x2eca5dbc61b06da)) (q (w 0x2e1c5974bb9846e 0x2e3a5c3c25704aa 0x18f439c4bbb8ec6 0x2bb45dec6910afe) (w 0x20bc14b82230466 0x1f2a5dfc7d30f9a 0x2f0e14b8bc18f02 0x1a0a5e2c01d0b31))) (q (q (w 0xdb430d8723160e 0x22cc3b483a306aa 0x2f1e1b082f4960f 0x1a6411982051786) (w 0x2ebc1f285930b32 0x1a6410282f49793 0x2f225e5c5930b32 0x2c1c5e4cb871762)) (q (w 0x1b2c1c5842704ee 0x2f345e48b92979b 0xd2c1c586c30612 0x8dc3074bc98d96) (w 0x2f1e15e8bc6979b 0x741d687870fd5 0x16640dc89da979f 0x2b40808bb3179e)))) (q (q (q (w 0x1d6c4ec4bb38a2a 0x22dc372864317a3 0x2c4a5e9c8b31162 0x82417c4bd5870e) (w 0x7409d4bd78272 0x6e402e859917b3 0x2f5c07e81010ef6 0x207c5e68b3f0d32)) (q (w 0x1b4421a88070fca 0x1dec408852497b7 0x1b0c5c98b068a4b 0x10245e44b078696) (w 0x2ecc4534bc98a2a 0xa14217813b0272 0x10241848bc900be 0x22dc5d388b29767))) (q (q (w 0x1b0c28883091793 0x10245ed4bdd8696 0xd543b48b6297bf 0xfa45e588d511b2) (w 0x2f743688bdf07ca 0x2e9c46c4bdd8a22 0x2ecc5ee809315a2 0x1554288855b0696)) (q (w 0xf1c1f040938d86 0x15fc35e88d30dfa 0xb0c2c984ab0afa 0x4ac1f183e50dd2) (w 0x2ebc4538bb508b2 0xf625d3c6c31196 0x2ece5d6810f0f4a 0x2e9a5eec1f713c1))))) (q (q (q (q (w 0x1454204851105f6 0xd741f28bca974f 0x1b2c45c8baf176a 0x145420482fb174e) (w 0x2ed614688b8974f 0xb0c35e86430b09 0x1bec370875b13b2 0x232c46c88a708b2)) (q (w 0x2d8a5efc6c311aa 0x1f043e14be18eb6 0x2f744854be38652 0x2f9613689e097bb) (w 0x2e9c28882fb17bd 0xd545e54be7976a 0x1b841f283e90ea6 0x23645ed875b0df6))) (q (q (w 0x230a5e5c6d111aa 0x276431686431662 0x2314464875b0dc2 0x2e9c5e58be697b7) (w 0x2c3c17d8093176a 0x156c2aa84090a22 0x18f439d4093830e 0x1a642e04b0f8dea)) (q (w 0x4b4092800e974f 0x24e04988d69797 0x2f9e12b825505e5 0x1a725f4c25705e9) (w 0x10d25f5c63d0afe 0x2e62404c77d1012 0x67c5dd4b998812 0x2fb65cc855a9777)))) (q (q (q (w 0x18241f28a230e15 0x61c2ad8bed17df 0x2fc6548843497db 0x2322049cbed0125) (w 0x24c5184bed8a86 0x2f4e5e988b48127 0x2a3a5f9c0410b81 0x2f5a5fac25904aa)) (q (w 0x1f3415e877b0202 0x24225fbc2971786 0xd2c1734bf98c86 0x2f6e5ed88c697f7) (w 0x2ff602e80df0275 0x2c2a5ffc57f0b29 0x30062368471074e 0x1034601c4110b79))) (q (q (w 0x2f6602e8bd8980b 0x4ec09c80ad0f0d 0x2fca603c20b0372 0x150c3a94bf3807e) (w 0x229437d83870dc2 0x1f3a604c8c71192 0x2ec42ca47cf8efa 0x2f5c5f3820b0d32)) (q (w 0xf941d64c0b8272 0x303e1f48bcc981b 0x209c3f58c0d0b32 0x2442608c77d0f0e) (w 0xd5417a4c138a86 0x305e1968366982b 0x2f1260cc6430d09 0x301c5d24bc58372)))))) (q (q (q (q (q (w 0x2e96411882b0eee 0x231c36189e105cd 0x32460dc2c30612 0xe1451b4c1d8276) (w 0x231c46288c90c96 0xf821c2cc1b0612 0x2f2426683ff0a7e 0x1b0c1a58957130a)) (q (w 0x306e45a88a5116e 0x22d445287691165 0x1f3427987d2983f 0x82c60e8253052e) (w 0x166260ec1af0466 0x1df2610c3eb07e2 0x1cea611c7fd0196 0xa5c31e822306ca))) (q (q (w 0x1f743e88835165e 0x1f541ec87f90d22 0x30845dc8bff0b2a 0x12f42a686cb183a) (w 0x56404e47d18a36 0x6e4599803d013b 0x30845d9403d815a 0x4e409d80ad007a)) (q (w 0x12f428d87d100be 0x115a01ec54d0a96 0x2c623384bf0162 0x566374812b060d) (w 0x1ce45f1840b17d5 0x2b440e80b10e7a 0x4e409d87cb0dea 0x8cc10582971786)))) (q (q (q (w 0x3032058cb4b05a2 0x2efc41784df0fca 0x2f6439c840b0c7a 0x2ffc2ca85990d22) (w 0x1b2c5a58bb10162 0x2ed2058c55907ce 0x61c05884578612 0xbec0498c1f007a)) (q (w 0x40407e877a88cf 0x6e414b81390f9a 0x2f5a3e5c2330416 0x166434c8bd91672) (w 0x2eb46108bb90b2a 0x1e6403f809c8fa3 0x4ec08080fd0ef6 0x82c0dc87cb0272))) (q (q (w 0x152c25e851b0fa2 0xbc4108409d8a9a 0x20c4205863c8fab 0x1a445ec877d0e72) (w 0x16542cc8bad01fa 0x2ec43e58c0b17fe 0x164a3e5c6cb170e 0x2ef440ecb3f08d2)) (q (w 0x2e943f58837181e 0xf9c3658205180e 0x1f4417889b89673 0x3f43e8cb390422) (w 0x10ac09c813b0202 0x61c2ac87cb00be 0xbec2338b87013a 0x1262233c6cb0126))))) (q (q (q (q (w 0xd2c5c98b39976e 0xf445a88a51166 0x27259fc4dd04ee 0x6bc5d6409d970e) (w 0x1ad45e282e71666 0x1c9406480ad0bfa 0xd2c09c813b0932 0x22d4452805f0d86)) (q (w 0x137404e803d167e 0x1f2c058403d8d96 0x1ad4392409d8ab2 0xd2c3e5c2e70163) (w 0x22d44528b3f8d86 0x17c09d80c908ae 0x16642348c1088af 0x1e6c0874b93978a))) (q (q (w 0x2eb45c98c0f1046 0x2b426e8457035e 0x43e02f81390276 0x2b408781010fa1) (w 0x17c21581390276 0xf45a58559013a 0x119c365809305f6 0xfc45dc403d830e)) (q (w 0xd642798998813b 0xa0c13c81930726 0xf4049851b097a 0x115e3e4882a821f) (w 0x1a4439c4467979a 0x138c4cc840b103a 0xd6423387c90fd6 0x9e4105813b0726)))) (q (q (q (w 0x64c2ac83e70506 0xd644dc479b8d96 0x28e204ec467013a 0x2742ca8bff0d22) (w 0x119c2ca409d8d96 0x1d0439c83590d22 0xf9c365809d0816 0xbec08785590f36)) (q (w 0xa0c13c81930126 0x1bd44a9403d807a 0x1d7c462409d86b2 0x1da4487410f8eb6) (w 0x29623cdc10f1192 0x11a45e747d1897a 0x231c3b18910903b 0x30223cdc79b121a))) (q (q (w 0x28e63cd8c1b0612 0x1b0c37d82e10e49 0xe1418488c71192 0xe163cd8c1b0dd2) (w 0xe125c9c3f10b25 0x1b0c3e5438589ba 0x2ec632187548f97 0x243448889091826)) (q (w 0x2ed65f68bda9767 0x2ecc3aa862d1661 0x2cfc4888c1306f6 0x1b4409d80c9176a) (w 0x13740d7820b070a 0x1b2447243858f36 0x2ede065881c976b 0x1a6415f881d0b2d))))))) (q (q (q (q (q (q (w 0x30845d68bd7026a 0x2f3440e8598977b 0x30845d6877d104e 0x35c09d8bbd01fa) (w 0x2fda40ec6d10276 0xbd412b83670446 0x1f745e685950d32 0x17c1048007174a)) (q (w 0x2ef407e881d00ba 0x28e43688bad1842 0x24c01e8187070a 0x2f7c46b438585f6) (w 0x15fc5f9481d89de 0xe1c5d948278d9a 0x1d6c4594a399222 0x2f945b54bbd916e))) (q (q (w 0x1ba4161830717ba 0x1c5c1c98355177a 0x1c5e1c586c31756 0x2f4a5b5c4590905) (w 0x28da5dec8b70a86 0xd541838bdd17ca 0x28e416187cb0726 0x2ccc4138bbd0dd2)) (q (w 0x304c40e4bbf81f6 0x3ec59988270e2e 0x4bc5df80ad0192 0x24c26e82fb0406) (w 0x3240dc81af007a 0x82c09c813b015a 0x1f4238bc3850326 0x32c5d247d19842)))) (q (q (q (w 0x8245db8599179a 0x30845d68139026a 0x303426f87d2903b 0x1f9440f8bcd0b32) (w 0x1f966108435100e 0x1ee45e68bff03d5 0x2b43c3877b1056 0x156240fc2110276)) (q (w 0x23523e8c7d10fca 0x1f9646b88d90eb6 0xe4a564c6cd1591 0x23645b18ba586aa) (w 0x2b245e987e51472 0x23625dbc511081a 0x2f941834bbf8a86 0x1c941c98355146e))) (q (q (w 0x28e436188d90df6 0x2ef437482c30fca 0x2edc2ac84071592 0x137440f82090fa2) (w 0x207407d8c21175a 0x1f460c9828d04f2 0x15fc41187b703d5 0x8442cc8597179a)) (q (w 0x30843e8805d17b2 0x24c17d8717175a 0xe1413c8193007a 0x1b843ad8b5e807b) (w 0x1f4602e8b2a8e2f 0xf43f2c2e90645 0xe141c58203025e 0xe162fe8720807b))))) (q (q (q (q (w 0x146c2ac840b0e71 0x207e1ac8392903b 0x22da511ca230e19 0xc40074a398a86) (w 0x24c27a803c9657 0x24e076800e807b 0x234251ac0591469 0x6c108403d807a)) (q (w 0x2eb602e878296bf 0x2d606780b508d9 0x1dd25dbc2370e25 0x2ef63a987590c86) (w 0x2f360dc805d0429 0xe5a5e9c6cd151d 0x1b0c5da4bd7807a 0x2f665a788b8976b))) (q (q (w 0x2f625edc3091171 0x2cf440e4bdd97ae 0x235446c87690ffa 0x2ed446b834b12ae) (w 0x2f7e1a588d6967b 0x2d5445c877d1679 0x2f3427a84e309e6 0xbec5ee86d1146a)) (q (w 0x2cf65eb84dd007a 0x2cf25aac1fb060d 0xab459c4b3d89de 0x235c46a88510ed2) (w 0x2cf60c38b3c9673 0x128a5ebc0fb0945 0xf45be4bdd8a22 0x1dec07e88a696fb)))) (q (q (q (w 0x2fae0d7859897c7 0x27c61f283e913e1 0x114402c805f1011 0x27c406d846d0276) (w 0x2ff42ad85550812 0xef45ee480985f6 0x20225eec0fb13e3 0x304c4ba4809967a)) (q (w 0xaa434149759222 0x2174156890e97ef 0x30341f28bf0980f 0x2fbc5cc855497e3) (w 0x2d8c5d94b998ab6 0x1a741aa857f11b2 0x2bc60d86d105ee 0x130c26281350f36))) (q (q (w 0x1dec3e98be30a2a 0x102421a88070a22 0x3f458e8524898b 0x81c17c82f50266) (w 0x164c2cc86990d16 0x16426283d507d2 0x2f34204805f17e2 0xab43458b068a4b)) (q (w 0x22cc42685931792 0x131429283e9116a 0x2ed41c58511084e 0x102402f8bf100b2) (w 0x13165ef8309179a 0x25d2292c6f50e75 0xe2c3cd88d916e6 0x20dc58787c28b33)))))) (q (q (q (q (q (w 0x4ec0568b210efa 0x77c0ec85990272 0x1ad445386d1166e 0x2ed418482e70d5e) (w 0x84c09c803f179a 0x6cc0d7813b0192 0x14442628bdf042a 0x156c2aa8b990812)) (q (w 0x2cf401e82fb16fa 0xbee32489d8807b 0x1b0c1a7861b1309 0xf6404803c898b) (w 0xf22ccc62d17ed 0x1d6c4b0403d830e 0x75c183468b8d86 0xf941f4891c9013))) (q (q (w 0x1fe4414860c92c3 0x2c3e41b863c960f 0xf641e803d11a1 0x233258ec6ef0e1d) (w 0xa0c3e3403d807a 0xd7c1ca4b2184f2 0x191c0fb85ce966f 0x2dce3688b30967b)) (q (w 0xf825bec75b0989 0x12e42524b998a8a 0x2ed635887589767 0x13145e4c9b30ea5) (w 0x12aa5e6c6fb0eb6 0x113c2354bdf88b2 0xdf61be822e97c7 0x1a263a086890e7d)))) (q (q (q (w 0x2b7239fc6ff0e51 0x2b323a0c763123e 0x1d8c153829d123e 0xab40cf83a2959b) (w 0x2cc420785c097e3 0x77c36d857f0bbe 0x2fde37f87229663 0x1636235858d0e15)) (q (w 0x2ba2605c4090aa9 0x13145b189d904e2 0x278430d8722898b 0x13d42aa4c0f845e) (w 0x1d3c35885cc9823 0x146c28a87f89837 0x146c28a87fc983b 0x2d5e2278b569843))) (q (q (w 0xf82612c6d70e75 0x30a629d8c278a82 0x15525bcc6db16f1 0x10bc2ad4c2b89ba) (w 0xa9c14e822e985b 0x3ec1de84aa985f 0x30ce27688b49863 0x174c2e6826d03f9)) (q (w 0x27641388656986b 0x3ec1794c3796c6 0x11840074c398946 0x18ae324862a9877) (w 0x30f630c850b1275 0x1d4261fc085014d 0xb9a620c64b0712 0xc2c457447988f2))))) (q (q (q (q (w 0x36c5404c43910e 0x311e5f38394988b 0x8ba624cbf50729 0xeea625c2a30532) (w 0x30142ac4c4d87f6 0xebc3f48828980b 0xe9c48e4c4f8c1a 0x302c2ad4c518c12)) (q (w 0x314e100821e9817 0x1b6c1ad81e305e9 0x315e0f282f898ab 0x1f1c3e18783162e) (w 0x102c20385bc98b3 0xa241cb4c05980a 0x317629c84a098b7 0x317e1d580df08e1))) (q (q (w 0x16fa62cc6db18b1 0x1bac34887590c5a 0xf42630c6cd0e1e 0x13fc1f04c63883a) (w 0xf3a633c50518cb 0x127e028841b093e 0x42a634c8230c19 0x1f2635c0070f42)) (q (w 0x8605380a90042 0xe4a636c18d145d 0x9bc0484c6f86ba 0x1f2137c17902ee) (w 0x2a412180290802 0x1b8c51b42438146 0x31ce3b3872098e3 0x11f263ac2491309)))) (q (q (q (w 0x184c3904c778a0e 0x1b7c3218acc98f3 0x31f602483d098f7 0x25f6258811912f9) (w 0x16a2023c0471569 0x9451f4ab58c2a 0x31fe08f84a4804b 0x320644385e71115)) (q (w 0x156a641c75f146d 0x106c1e84c858862 0x16840ea4c87894a 0x1bb42c641d58062) (w 0x322636784948b1b 0x322e3bb87e3075d 0x2b0a646c40f0789 0x1bd44cc4ac38bc2))) (q (q (w 0x1a2439e840f0c6e 0x2440be4c8f8922 0x324637a873c8123 0x324e30b81cd0b4d) (w 0x246264ac5830b4d 0x49c0074c978daa 0x129a64dc1211933 0x1b6448d4c9d88b2)) (q (w 0x24e07a8092993f 0x11b2650c2770cd1 0x18d439c4ca381c2 0x29fe3698a7e994b) (w 0x5fa653c45908f5 0x141c24c4ca982a2 0x32b60968c9c9957 0x2632657cbb7072d))))))))) (q (q (q (q (q (q (q (q (w 0x130c236498d8dda 0x41424b44c3897a 0x32ce27d846a9963 0x32d615b86d105ed) (w 0x11fa65bc5830d79 0x4d265cc47b005e 0x32f60c38cbb81b2 0x15524c0c0db1301)) (q (w 0x14646364cbf831a 0x330e32587549983 0x33163aa827302f9 0x2562663c0e7134d) (w 0x11042bb4cc98966 0xb9a666c7671997 0x190c3a74ccf83a2 0x6341c94cd18dbe))) (q (q (w 0x1164257894099a7 0x335621385729283 0x1d52533c52d14cd 0x33663248cd78a66) (w 0x5f266dc2b714a9 0x1b942534cdd8832 0x33862d1848299bf 0x1d52671c5370ea9)) (q (w 0x339e3248ce58a8a 0x1afc37d834d0e45 0xadc2544ce98c42 0x33b63608ad299d7) (w 0x15e2677c6fb1881 0x106c2534cf18872 0x64c2aa4cf3894a 0x11fc1fc848099eb)))) (q (q (q (w 0x33e63e6829499ef 0x261a67dc3c71249 0x141423e4cfd8dda 0x128402884a499ff) (w 0x340e1fd86269a03 0x341609483c90945 0x169a683c1290955 0x41409c4d098c26)) (q (w 0x33f628c8cfc9a17 0xb5c0d780c91065 0x32416b483385aa 0x24d636889349a1b) (w 0x12aa687c1d705e5 0x13640a843c98792 0x1bb44e44d118dfe 0x34560c483949a27))) (q (q (w 0x340263cc6bf18f1 0x126268bc6a90d66 0x6a42ba4abb9576 0x6244e84d198ed6) (w 0x34760c283929a37 0x15da68fc62f1319 0xaac3434d218a6e 0x349602f813a9a47)) (q (w 0x15c2693c19d0af5 0x184c5fb4d298a5e 0x34ae131868297ef 0x16aa696c24f0c51) (w 0x149c4dd4d2f8b06 0x26863b589a09377 0xe42559c6bf1565 0x1c0426d4d3186ba))))) (q (q (q (q (w 0x105c3aa4d338a52 0x34040074d35882a 0x34e635987209a6f 0x1b041f983f708f6) (w 0x34f60d485789a77 0x34fe15b835d05ed 0x34026a0c24d0c51 0xa3c3354d4388be)) (q (w 0x33be3ad8cee9a8b 0x16a2262c75b0989 0x193433f4d47835e 0x352e0c683969a93) (w 0x1a126a6c2030bed 0xf442504d4f8c92 0x354e69a86829aa3 0xbe26aac4ed08d5))) (q (q (w 0x12bc4d24d5781f6 0xd5418349a581e6 0x356e22f84a49ab3 0x357622f853b0949) (w 0xc1a6afc28f0721 0x1d9c4cb4d61870e 0x359637483069ac7 0x1bec309875b0e41)) (q (w 0x1b8c5224d678d7e 0x141c360847a948b 0x141c3ae893a9ad3 0x295e3748a569ad7) (w 0x1ca25aac35516a9 0x14cc17d4d6d89ba 0x35be196839085f7 0x35826b8c32d0725)))) (q (q (q (w 0x18b44f18d618dc6 0x278e2e085bd03ae 0x1d841ed84370c55 0x35ce49b82f88c57) (w 0x128c25283cd1875 0x99c32c4c3b8dca 0x35d6226849684cf 0xf626bbc6df0b99)) (q (w 0x27ca6bcc3f1097a 0xc40e949f38dce 0x170412e81e69af7 0x160c4224d7d8b7a) (w 0x35fe2768a26908b 0x360622e80ed0f11 0x26ee280845f1375 0x31c26c1c33902a1))) (q (q (w 0xccc1174c719366 0x36163928721049a 0x317241fc83f05ad 0x5da62ec6e108be) (w 0x7c6354d879b06 0xb5c16d82b70576 0x12c42514d8988d2 0x188c2d64d8b823e)) (q (w 0x21162f888449b1b 0x1ec40848b890381 0x363e3e387c30f06 0x195a6c8c23b0e25) (w 0xb526c9c2730846 0x10c24b4d919b22 0xf126cac10905f2 0x14644e34d97880e)))))) (q (q (q (q (q (w 0x1fe440d4d9986ba 0x36760c68c109b37 0x4d26cfc9e71819 0x36c53a4da1830a) (w 0x369628884949b47 0x2a6a6d3c6cf0eb2 0x1fc44184a9b83ee 0x35b66b6846a9063)) (q (w 0x26924bfc97f0929 0x28aa6d4c6c30a0e 0x1b7c51b4dab839a 0x6541cb4dad8c86) (w 0x14443aa4daf8526 0xfec1dc4db18c5a 0x36d635984aa9b67 0x1acc2524db78eb2))) (q (q (w 0x1bb428c87389b73 0x36f627a855a9b77 0x4ea6dfc6df0ea5 0x10741e74dc18306) (w 0x29960648a649b87 0x33d26e2c4150af5 0x1a4c4f54cf58a32 0x2a6a6e3c81d080e)) (q (w 0x109c2ac4a9b8dce 0x372e0c983969b93 0xbe2564c5dd1591 0x1b444f64dcd8da2) (w 0x374601883b89b9f 0x374e30c843d0d0d 0x15e255dc5091575 0x2b4a6eac1a70882)))) (q (q (q (w 0x2b4e22c86c1095a 0x25ea6ebc6eb0ea5 0x39c4bd4dd98192 0x34b62018d2c9bb7) (w 0x36b2674c75f19d1 0x1b244d24dad8eb6 0x2bf63b08afc934b 0x209a5e9c5dd17a5)) (q (w 0xab45dd48278bba 0x34ee1fa8d3a9777 0x32b25fbc6bf17ed 0x1b0c4d04cad8dd2) (w 0x2e0e3648b829343 0x2c623f0c5030fc1 0x176c4e24b198bc6 0x27162ee8bfe8bb7))) (q (q (w 0x32c2628c4f718a1 0x1e6c4ae4cb18dba 0x2bfe3ae8afe92bb 0x2e1a5e6c6e31799) (w 0x1b8461b4b878dae 0x29ee36c8a7a986f 0x35d2592c5e71649 0x1b746ca4d758d9e)) (q (w 0x2c263548b089b2b 0x35ca607c6c3181d 0x1b544bf4d738dba 0x2ef636f8bbc92ff) (w 0x1d26ccc6d71b31 0xaca039c0730012 0x111a03ac2b10452 0x1752158c44907b6))))) (q (q (q (q (w 0x2dca159c5d10d56 0x1b4c2ed44478bbe 0x174636a8dba8893 0x25822eac3e717dd) (w 0x1b8426245db89ee 0x17942f588fe898b 0x2dce0db897a92c3 0x2fbe26f84eb07b1)) (q (w 0x36ee2bf81b70b2d 0x33825c2c0d71709 0x1c9424c87cb0d66 0x3776558887e99c3) (w 0x22926efca8b10cd 0x17746dd4de18256 0x378e0db89e49b77 0x27626f2c1bd05b1))) (q (q (w 0x1d846654de78eba 0x37a60ef82f89997 0x1262414c80b1051 0xfe46e84deb87f6) (w 0x115407f84969ba3 0x37be25a85749bdb 0xa525eac6e317a9 0x287c2df47cf8f9e)) (q (w 0x37c612c8257143f 0x33dc01885a10775 0x37d608281369be7 0x36fe37d875f1b7d) (w 0x37de37d86e30d79 0x37e630d834f0931 0x14046fdc50907c1 0x14bc2588dd49bfb)))) (q (q (q (w 0x21d418688b49bab 0x1252700c8a11bff 0x2407c4e0381fe 0xefc4ed4e05801a) (w 0x327c24880ff1c0f 0x1f4c4088522993f 0xf64272846a9c13 0xbe2705c7871916)) (q (w 0x11aa706c107057e 0x70a50cc4f71432 0x4146b94e0f8466 0x384e0c5855a9c23) (w 0x151470ac53d07c1 0x1b2c36888b69c2f 0x386e57a88d49c33 0x1d0e3a287430d79))) (q (q (w 0x1d1636786d11155 0x2a9270ec6510eb1 0x2a0c2eb49e993d2 0x37142ba4a838dbe) (w 0x1b8429784aa9b8b 0x95412e866a9c3f 0x1a4c3468ca49c43 0x388e2568d68994b)) (q (w 0x2d22546c37b1519 0x3896333866b046e 0x43262dc18f18b5 0x389e17b82f5007e) (w 0x11602280490945 0x16541f686031331 0x147439c4e298b2e 0x24d439d4e2b8de6))))))) (q (q (q (q (q (q (w 0x38b63fb83c4926b 0x38be28e851f1331 0xf82393c2b90e4d 0x2f5221fc43f0872) (w 0x18843904e318eba 0x1adc2414e339326 0xf9c2aa4e358d46 0x1a3c5164e378ab2)) (q (w 0x1e0c3de81e88d1f 0x22bc2ee88b0945b 0x1e0c3de81e69c73 0x2ebc14489989c77) (w 0x1e2e3bb878a8513 0x1e0c3d94e3d80c6 0x1eec0f34e3f8382 0x147c3444e418f86))) (q (q (w 0x30042608d9a9c87 0xd5c5904d9b8d3a 0x16fa722c393072e 0x77c723c2f90d32) (w 0x1ba409284a49c93 0xfe46f54e4b88c2 0x39360db82d89bd7 0x242a4cec99d1905)) (q (w 0xaca727c6cb0d9a 0x135c0a84e5183de 0x1140a24e53818a 0x47c52b4045823a) (w 0xb5c00d8e3e94af 0x9141d14e5585aa 0xb5c4514e57849a 0x396638786950dda)))) (q (q (q (w 0x396e114822d06a1 0x40c00b8233107d 0x397609a813b05b6 0x1ff272fc1bb05a9) (w 0x18f2730c5170a26 0x39c50e4e6384b2 0x26cc3ac4e6589f6 0x1b2407a84829ccf)) (q (w 0x1b7408282f69cd3 0x13b42364e6b856e 0x39be28c8c969cdb 0x173a024c049079d) (w 0x14c2e64e718bde 0x1fc41e24e738b9e 0xf346834e758ffa 0x39de1e785d69a0f))) (q (q (w 0x84a73cc1df05e9 0xadc73c4e7b83be 0x4244ed4e798d9a 0x32160c88c849cfb) (w 0x26625d4cba90865 0x1cdc1794e7f8c0e 0x3a0e36f87509d03 0x5f2742c3bd0565)) (q (w 0x60c09c4e878346 0x5ec05f81509d13 0x38b63c38e2c817f 0x28ce18383bd1465) (w 0x32c2745c6e70bae 0x414746c2f90d36 0x169c6bd85a49d1f 0x3a4e22a869c9d23))))) (q (q (q (q (w 0x29ca74ac7330d39 0x41c24a4e978192 0x320e36f8c829d33 0x15d2654c04d1951) (w 0x31ac24b450f8a1e 0x3a7620489da9d37 0x1df427384f90ff9 0x3a860c683949d3f)) (q (w 0x32c2751c68f05e9 0x388a5b4c10516d2 0x116465c4e2388b2 0x3902752c5070d82) (w 0x2abc2414ea79cbe 0x3aa61ad8998955f 0x2b24755c48f05e5 0x3abe12f89989d5b))) (q (q (w 0x3ac615c82bb1621 0x1b4c0ef8ba7139d 0x3ace3c387f6974f 0x8523cec77b0f39) (w 0x3ec1834eb5836a 0x1e2c0304eb786aa 0xf040848a988f17 0x1bbc272870a9533)) (q (w 0x3aee08c84a29d73 0x3a8a75ec1850729 0x77c1794ebf8a22 0x129c63e81449d83) (w 0x3b0e06a8c6a98fb 0x1b4c5d38eab1d45 0xf42755c1df06ba 0x18cc4cc4ec580a6)))) (q (q (q (w 0x3b26376870c9d8f 0xb6a765c7830f79 0x3844df4ecd835e 0x180c3008998937f) (w 0x13602683d09d9f 0x1f0a768c1871b79 0xb40e94ed3962e 0x281e28c8a06805b)) (q (w 0x146e28d86390e71 0x85276ac4e517c5 0x165a76bc1b30506 0x2b2276cc1b90756) (w 0xf6276dc1e10782 0xd642924edd8a3e 0x101c65284909dbf 0x2eb65d6813a9dc3))) (q (q (w 0x1df2771c25b0425 0x24f2772c7c303ba 0x2c7a773cab70262 0x3ba62aa855909c2) (w 0x3bae07f81030f0d 0x1842776c3550ea9 0x1441e74eef87d2 0x19ac11b86669de3)) (q (w 0x3bd61d289a69de7 0x2ada77bc1930725 0x13d45184ef9820a 0x3bee0c180629463) (w 0x3a323c7c7fd0f1e 0x3a36082803b0072 0x10b477ec4f30ab5 0x3c060828cba9dff)))))) (q (q (q (q (q (w 0x199a781c7bf0f71 0xf9e302870b07ce 0x7a2782c12b1559 0x1ba47824f039e06) (w 0xd7c1ac87c69e0b 0x18bc54e892c9e0f 0x3c262268a18953b 0x2102785c6e7060d)) (q (w 0xe4a786c2db0362 0x103c1ec4f0f82ae 0x3c4e22086829e23 0x29fc78ac6910b7d) (w 0x13c46164f178c5e 0x3c660f28a98985b 0x3c6e12d825f0b7d 0xe444f6820505a9))) (q (q (w 0x1c3d04f1d856e 0x1a6c4fe47a19c4e 0x103c3354e2794aa 0x16408181369e3f) (w 0xec02182129e43 0x139c3e94f23878a 0x11342488f230fde 0x21dc39b8d149e4b)) (q (w 0x10cc7918d751dd6 0x1f4c1ec88050fde 0x102c79284c30f8a 0x1b3c14786690cda) (w 0x1134236846f07d6 0x2026404820e9aeb 0x1fbc7758f23092d 0x3c7a793c7d307b2)))) (q (q (q (w 0x11342488f25080e 0x1044204866a9e3f 0x3c7c2618f271e4b 0x11b423783eb051e) (w 0x6145fe4f1f889a 0x2bc60c78af09e4f 0x852718c5371c61 0x3acc6cb4f29803e)) (q (w 0x3cae08487869d67 0x125a796c75d1625 0x3cbe77587870782 0xf641d784bd17c5) (w 0x2e4c2354be38fd6 0xefc6014b93874e 0x4d477583d9193e 0x15fc76d818509ce))) (q (q (w 0xeac23683eb0d9e 0x1322601c44d08de 0x3cc628f8491081e 0x4ea799c18f00c5) (w 0xca434e4f35830a 0x11040d0857a9e6f 0x235c79a87671516 0x233c226846d09ba)) (q (w 0x4bc24384b514ea 0x3c7c46a4f3988ca 0xeac3678c031e72 0x1242601c44d08de) (w 0x29446014f1f9b2e 0x332e29b8cca9807 0x36b2601cc0310fd 0x398c2924f39870e))))) (q (q (q (q (w 0x3cee3678f070a3e 0x139458e4f3d8f86 0x300e06d8c02963b 0x276a79fc60b0e19) (w 0x39d47a0c1df1c1a 0x130c1f583ab1d1a 0x1034236846f1bea 0x41448d844d1962)) (q (w 0x10347164f438d9e 0x229471888c89e8b 0xca41604f47917e 0x85412a81ea8583) (w 0x300c5ec43298422 0x3d267758bee9807 0x11b42a68517026a 0x16409b4f4b889a))) (q (q (w 0x3d3e28f8f469e9b 0x3d0a7a8c0430421 0x21ea7a1cc0301b6 0x3a343c74f538612) (w 0x37d426183eb0756 0x1034236846f1256 0x41448d844d1962 0xdec6df478f8d9e)) (q (w 0x300c06d878e9b7f 0x1b3c7154c039e86 0x3d5607f8c8a9e87 0x1ce27abc3eb0206) (w 0x3d5a7acc7290dd6 0xb0c6b04f279e4e 0x3d76378870c9eb7 0x11b42378f271171)))) (q (q (q (w 0x7aa793cab7089a 0x383c0e182130442 0xda41c74f5f8652 0x383c0e182230442) (w 0x300c06d8f269ec3 0x2adc0828b4e9e4f 0x1f12793cf271ec7 0x18bc7124f659e9e)) (q (w 0x333440288c50866 0x213c7a78f471eca 0x2a040c188bf118e 0x41426e8511030a) (w 0x3d545fe854d0302 0x11bc2618f2107d6 0x3c9c226846d1806 0x22947ad88c8900b))) (q (q (w 0x1f4c28f8185199b 0x3ec40283290f72 0x8440eb8bfd020a 0xfac7aa8019003e) (w 0x3c9c2618f2108da 0x2d3c226846f1806 0x17456f4805820a 0x201424b8137081a)) (q (w 0x11b423784c307d6 0x3c9c601844d0d9e 0x22945ea88c8900b 0x3d3e1f2855a9e4f) (w 0x38b27adc28f0425 0xd7475582f303ba 0x11343678497081a 0x39ec70782109ecb)))))))) (q (q (q (q (q (q (q (w 0x1e0c71687b303be 0x84470782129ecf 0x3dae12f83669ed3 0x322a402c0db1009) (w 0x40c79a8f6d8032 0xfac6018ab701fe 0x3cd6226846d08de 0x4dc206801915bd)) (q (w 0x6409d4f6f892e 0x11b47a5854d1ee3 0x223a7a5c44d08de 0x647188eeb1dba) (w 0x614540813b111a 0x41443d8f4b110a 0x1b3c79a84c31ede 0x11b423783eb1806))) (q (q (w 0x3dba76ec805089a 0x11bc1f5891b0986 0x3d4a79ac44d08da 0x3b7443e8f35020a) (w 0x20164028c030d9e 0x2012601c5bb05e5 0x2c841cb480581b6 0x228a7a5c09d1dbb)) (q (w 0x224445088991c62 0x3dce0db82da9ea7 0x2adc7ab8f75912a 0x36c226846d08de) (w 0x3dde16d88949eaf 0x3de6264840f1331 0x3dda7bdc3bf1331 0x3d5c06f846f003e)))) (q (q (q (w 0x3dba7abc805089a 0xfac2618f211eaa 0x3dd4226846d08de 0x3d567ab88050d9e) (w 0x147c3768f0907b1 0x36c7aa4f578a3a 0xb6c40288949eab 0x3d5406f846f003e)) (q (w 0xf946454805889a 0x3dbe0dd82da9eab 0x254c34484c11e21 0x3dbc77587831e0e) (w 0x3fc1f580e10756 0x201443f4f118206 0x26b450983069eef 0x1dac39283a30d52))) (q (q (w 0x97c7bc4f7d8d7e 0x3cca7bcc4c91556 0x125c09b81350076 0x3cce36787911dd6) (w 0x4dc09a803b1df5 0xf643c88eeb092e 0x11b41f586cf0a3e 0x38423783ab0986)) (q (w 0x7c16d4efb889a 0x3c1a7c0ceeb1eff 0x62403083911dae 0x1fe43c88b211e96) (w 0x21ca7c1c09d07b2 0x1c942fe87671aea 0xeac23684dd1eb2 0x21b4396844d08de))))) (q (q (q (q (w 0x35d636787390dd6 0x218c0fb82c31e15 0xd546ba835d13c2 0x103c1df8e4310e2) (w 0x3ec43a86c31f06 0x1244020846d07d6 0x11bc1d58ab70d9e 0x3cfc7bc4d75889a)) (q (w 0x219404e8d750dda 0xfac367849110c2 0x35d6226846d08de 0x229a785c1b3041d) (w 0x103c721835d061a 0xfac7bb88b91f06 0x113436784910082 0x35d444a83ab156e))) (q (q (w 0x11bc2368f7709ce 0x38c44314d75889a 0x19441c48a369c87 0x1d846f74f798dbe) (w 0x229c71888d89f07 0x27141028a8e9f0b 0x3e1e1478bb90c7e 0x366c112832d0722)) (q (w 0x38042bf8f470d3a 0x20bc08380b3078a 0x1ff43e987870fe2 0x11b41f586cf07b2) (w 0x113423783ab0082 0x190c29b89d89b37 0x1d7446988d50dbe 0x1c842fe86671c03)))) (q (q (q (w 0x1b0c46c875d0df6 0x101c26e88d71f13 0x139c6cd83bf081e 0x3ddc55b8d7508da) (w 0x3e2e22686cf0922 0x1d6c3458c4113c1 0x1bec36f8d4511f2 0x22fc47e88fb11ee)) (q (w 0x101c20783bf1f16 0x124455b8f771b36 0x35d427384dd0d9e 0x227a6bac44d08da) (w 0x35d444a4d9b9a8a 0xc5c44a4d7594ea 0x3ddc7c6c8671f17 0x16dc34e4d759aea))) (q (q (w 0xf5c2608e2b078a 0x3d7c0c480608983 0x130456f83bf1e96 0x1edc3f687b50f22) (w 0x2cc3f187eb0fd2 0x1041f58c8b075e 0x322a715c6cf0922 0xf82715ce2b020e)) (q (w 0x68c5094f4b8a52 0x1ce4438862d0bae 0x1884439822f14fe 0x1bac37f8499132e) (w 0x26843b586a90d62 0x1b3c24883bd0696 0xfac7154f8f889a 0x22e436784910082)))))) (q (q (q (q (q (w 0x3dea715c44d156e 0x1f0c3e081eb0982 0x1a22260c7bf0f72 0x13041ae8eab191a) (w 0x2741418b210fea 0x85410882551172 0x38ac0018019003e 0x1b3c248804107d6)) (q (w 0x2b7a260cab7089a 0x1f061f583bf09ce 0x1be47b0822516b9 0x18434e828d0312) (w 0xf147af858107ae 0x1fa4059844d0f82 0x1f5c0208c8b020e 0x1ed43f187ed0f6e))) (q (q (w 0xfac1d787eb0f22 0x1e7c08540619172 0x1e1408540b38ffa 0x2cc1df83290f7a) (w 0x3802059c04109ce 0x233c46c88d7051e 0x84445c80b303be 0xc00c801f042a)) (q (w 0x12441f58ab700c2 0x29d4260844d0d9e 0x35d4226846d08de 0xc4444840619eee) (w 0x1fa41d740b3862e 0x3e2c030410b8f66 0x2662030cf7710ce 0x1f0a112c3bf03b6)))) (q (q (q (w 0x20d47c344c19e16 0x1be613c87f91cea 0x16523c2cd6f1035 0xcc417a8691040a) (w 0x1e46590838d057a 0x1e4410982f10721 0x3ca2307ced70c1e 0x103c73a47918032)) (q (w 0x11b427780608f67 0x7ec2e94061889a 0xdac1b8822e8f6f 0x1f2c2fe8bea86d7) (w 0x39474f43718932 0x1f2e00a8b5e8f83 0x10405680e518d5 0x1b3c2488f7716bb))) (q (q (w 0x8525afcab7089a 0x12425f5c0150036 0x2adc22686cf16ba 0x1e0c0ab8e4496bb) (w 0xefc3ff4c8d81ca 0x1a743e087c30366 0xbb4178881b041e 0x11341c7835706b6)) (q (w 0x1e1c27d84e702ae 0x2b407287830efa 0x2b464642ed8082 0x2adc22684910082) (w 0x3ddc45c8b5d0d9e 0xdc4437438f80c2 0xd2c4368f8f0ed6 0x101c2078666991b))))) (q (q (q (q (w 0x32418b8c8c9adf 0x13ec46b846909ba 0xb440308f77071e 0x12440208c6a991b) (w 0x2c841c84d758d9e 0x38b2700c09d06ba 0x380445c4e2b83be 0x7405687831aea)) (q (w 0x12440208c8d08d6 0xb440308ab7089a 0x35d2646c6cf1eee 0x218a6bacab7089a) (w 0x219a700c309062e 0x9ec3e14e9f9eee 0x323418b8e9e84f7 0x3b5e0d882da991b))) (q (q (w 0x38b2761c0e91d85 0x1bcc1ec4f0b803a 0x1a2439e840f0de7 0xdf61c1837c9e53) (w 0x35d66ba82bb14a9 0x25ec7afc1b71915 0x1b3c2488041020e 0x11b423783eb156e)) (q (w 0xb6a6bacd75089a 0x22526bacd75036a 0x1afc0584c8d991a 0xaec16b40b19efa) (w 0x3ddc0738d749ec3 0x3dee18888ae9aeb 0x1a227bec3111165 0xd846484f878c6e)))) (q (q (q (w 0xadc0d885ae9f1f 0x32366ba8c8c8b5f 0x22b27c8c6210b59 0x16ba7c9c86d0622) (w 0x2c6421a45af836e 0x101c1f28c8b1b2e 0x203423585510316 0x1e1c2778a2f0fee)) (q (w 0x113436784910082 0x20365ae8ab7015a 0x1fe414388351cc5 0x3ca420786f50f92) (w 0x77c27586890e7a 0x11ac5ab8b4b05e2 0x7400d8beb0422 0x1845ae880d002a))) (q (q (w 0x11342488ab71eee 0x11344fe8c8d0d9e 0x160c6bb480d991a 0x241258cc5ef0c86) (w 0x2d5e45788f51c62 0xb6c1f581b51ebd 0x1244020846d08de 0x323655b844d0d9e)) (q (w 0x3232794c5810d39 0xc1a646c0611ec2 0x9f43e14f5f8dc6 0x13943fe4f61850e) (w 0xa1413d4f9589ee 0x9543c5821084f7 0xa163be87c304f6 0x2d3e45c8b4f1129))))))) (q (q (q (q (q (q (w 0x31aa7cbc283072d 0x2d7c6464f99815a 0x2d465a8820e96bf 0x11b423783eb1915) (w 0x1afc38f85ac991b 0x3a40da897a9f37 0x11345b98c8c9f3b 0xfb43894f9f9f3a)) (q (w 0x3e54705846b1f43 0x39c7cf4f958efa 0x2b8a7cfc109020e 0x241448088ff0a6e) (w 0x1e2c0c4815e9f47 0xf4c1ea8f670292 0x1b3c176846b1916 0x41c3be87a7089a))) (q (q (w 0x3e3445c4fa58212 0x2a3636f8a8c9f4f 0x3e9a7d4c899113a 0x2d7c55b8f9f1eee) (w 0x38b431f84469f57 0x1a727d6c787106e 0x162c7d7c2f5065a 0x22627d8c2bd040a)) (q (w 0x3ece43688bf062e 0x3ed67168bf51f59 0x3e927dbc19702bd 0x11ac1ab8c8b07de) (w 0x113436782ed0722 0x12447d38109020e 0xbb655b844d0d9e 0x3d9c23583d31915)))) (q (q (q (w 0xe2c146878b071e 0x1841768109020e 0x113436784911f3e 0x3ddc4068b5f156e) (w 0xbd4195815e871f 0x1e2c04b827b057a 0xfbc7168f6703be 0x1df42348c8b07a6)) (q (w 0x1bec3b28a8c812f 0xefc451889d1142 0x22e43e08867062e 0xe3c7d9809708d6) (w 0x3ddc084810705da 0x1b3c2488f9f00c2 0x2d7c4068ab7089a 0x322c1e98f94812f))) (q (q (w 0x113404b84fb08d6 0x2d7c55b8109020e 0xd6c1ab84c0812f 0x1df47d3839105e2) (w 0x4247cf809705db 0x3ddc5af8ab7020e 0x1f0c7d889c4871f 0x111c5fa82870cc2)) (q (w 0x13063be8e2d1f6a 0xd5c1c981530c1d 0xa341478b210f16 0x3eac3c3882b0f06) (w 0x3e7c0308097074e 0x2adc08381090d9e 0xe3e1c78f7716be 0x11ac0ab8e451f4d))))) (q (q (q (q (w 0x3e7c0308783071e 0x2adc0838109089a 0xbb21c7cf7716be 0xbb655b81070212) (w 0xbd4307c6950e15 0xa140ec82570b22 0x3d8413d8b211786 0x11ac5d082ed176e)) (q (w 0x1e0c04b838f09f6 0x4240838f770efa 0x2adc22686cf1f3e 0x3e7c03080e516be) (w 0x3ad204bcb5f156e 0x21ba176cc8b1eda 0x25a1c7c8c11ef6 0x747cc4a8d89de))) (q (q (w 0x62c3c54b5f8082 0xf4c1f28f670aa6 0x740208b5f1916 0x2adc056846b0922) (w 0x25c7bb844d0d9e 0x154e5468d7500c2 0x365c3c584c11cf5 0x15542a8818b080e)) (q (w 0xeac3c387f716ba 0x20347bb8a8d08d6 0x1840568553012e 0x1b3c24880411aea) (w 0x2c4a030cab7089a 0x22cc31086e31366 0x1afc37d8c790e42 0x1d743ad88f8812f)))) (q (q (q (w 0x14445ab80970983 0x2c822a9c8d709ba 0x154c236480d8572 0x12c0ff4553889a) (w 0x1ad432586431ebe 0x2a3637187530eaa 0x6d4176880d05b1 0xe56f80030002)) (q (w 0xbb622689fd0aa5 0x1d9c2a9cecd1571 0x184c2a94b5d8c26 0x145c3fc80028aa7) (w 0x24144878b5d11fa 0xfac1d282ed1222 0x11b423784c309ba 0x2a340be4003889a))) (q (q (w 0xf82176c117070e 0x39c0014a8d8dfa 0x2f54456400380c2 0x2d7e01d8f5096bb) (w 0x125c01f80370421 0x39c7b94b5f96be 0xe42001c0031aeb 0x1fe47838a55101a)) (q (w 0x11bc76b83eb101b 0x147422680e708da 0xe00180610a3e 0x235c1c7c553071d) (w 0x243a75ac3a50f36 0x3ad44868901012e 0x1134236846f09ba 0x25e073879b0a22)))))) (q (q (q (q (q (w 0x3ad63b38769117d 0x3df4462438f871e 0x22d21c7c38f10e6 0x3d4646388750622) (w 0x11bc26e83a5071e 0x25c28c80e708da 0x1840018d75089a 0x203429140039eee)) (q (w 0x1f4c33688110a96 0x130c76b83eb1692 0xa3c792846d08de 0xe3e7218876812f) (w 0x25a406cb5d11f9 0xc030844d01ce 0x1b8c1ba8b8a8007 0x2c4658885be812f))) (q (q (w 0x6c434c82bb0572 0xb6c16b88b1036a 0x1d5437186df0c5a 0xc4445b4b5d9716) (w 0x3d1c5b28b5d10ee 0x23f25aecf510a22 0x3d1c3af8e438ed6 0x231c3b288fa9ebf)) (q (w 0x2d765ae8f5f1222 0x3d7e3af875d117d 0x390e7af8e431191 0x22925aec0e716b9) (w 0x27f45ae4f6797aa 0x1847bb844d0d9e 0x68c6f749fd8006 0x1194188886d16bb)))) (q (q (q (w 0x229c28c8511090e 0x1dac7c94f7b9172 0x11b426e8f7b1172 0x14640018f77089a) (w 0x3d4407389fd00c2 0x1e1a001cf770006 0xb641d58d790576 0x6dc236846f105a)) (q (w 0xaec2068e9a93fb 0x11bc16c89fd0756 0x2d7c07381b7089a 0x11343678003036e) (w 0xbe2001c0611eee 0xa4fec48f1c56 0x190c738400399b6 0x1d4a6bcc6df0b06))) (q (q (w 0xa715c6e306ea 0x170a001c44d15ae 0x390c4064e7183be 0x144428b851f11f6) (w 0x1cbc3178f289d37 0xfc0858f688e5f 0x42068497006e 0x3ca60008adf0217)) (q (w 0x38aa059c0b310cd 0x228c44888930df6 0x229418688649ea3 0x2b7a7bece011ef7) (w 0x1ac42d24f93803a 0x3e7e18688669f2b 0x34c3e04fa5914e 0x3e967d288949f57))))) (q (q (q (q (w 0x3e927becf7d1129 0x11aa7d8c0031eee 0x1d7c7a84fb389de 0x379a7a8c8a31126) (w 0x27847dac6df0ca2 0x3e8c63c89071f73 0x1bec3928721049a 0x31e447c4fa38d86)) (q (w 0x1bec2608fa311ea 0x3eee2f785a49f47 0x242c48785830c26 0x3ef63618fa3120a) (w 0x39c47de828f1e49 0x3824288840d0822 0x2d4e0838b529f7b 0xa0c1478f3b1641))) (q (q (w 0x1e1c00f8019042a 0x3ca43fc83d9106a 0x3aac5a9851f0d9e 0xe943678fbd06ba) (w 0x26247dc88c29e77 0x23227dcc6c312c6 0x3ee47dec877062e 0x23f44b188be9f73)) (q (w 0x10342088e711f72 0x2d4a7dcc5111c12 0x231274ac2bf1d2a 0x268c39088c10c26) (w 0xbbc24b4fbf8d86 0x7c00c8211078a 0x160474a869d0f0e 0x8427e0c51f089a)))) (q (q (q (w 0x38343c3801f0032 0x21cc18b88c49f87 0xa1c7dfcfbf1d6a 0x38bc00f8019042a) (w 0x3a5437586f50f0e 0x7640ef85811f82 0x1f4c1ec87ef1f86 0x147c2268f290ff2)) (q (w 0x1b3c44a8f3b1f72 0x11bc1f584dd0986 0x3cee46b844d08da 0x7747dcc03b1ed1) (w 0x7747dc84969f83 0x3ee63d7877b0212 0x22527e2c62103a5 0xa3c3364fc78006))) (q (q (w 0x3f2e0ef83c49f93 0x1f8c7e08fc30fda 0xf545f183af0f6a 0x1fb600e86cf0f6b) (w 0x18b434c8c150ea9 0x2f8e0ef8e710b82 0x125c05681091915 0x113436783d50fda)) (q (w 0x1fb600e800300c2 0x41c7068fcb092d 0x204c7dc87f3000a 0x1b3c3f685231022) (w 0x740018061089a 0x125c0568c8a8fdb 0x3f361e9840d0216 0x1134367801d0fda)))))))))) (q (q (q (q (q (w 0x1840018fb11e76 0x13e470447ed9eee 0x3ee27e7c4bd081a 0x12f4291881101ca) (w 0x11ac7e78497015a 0x3f4679d844d0d9e 0x39c46a28fa311b1 0x3f3c7e884090822)) (q (w 0x1b3c3f6846b09ba 0xc7d88511089a 0x1fb67e38f7700c2 0x1b3c1ae8b531ec9) (w 0x9e41418f3c9ecb 0x357c3be87830722 0x3ee44178f650212 0xd745a9844d003a))) (q (q (w 0x11aa79eceab0d9e 0x11341ae8f3d1e1e 0x1ed42914f3d9e76 0x3f1e7dc88111f47) (w 0x1fac29183d5075d 0x4247dc87871022 0x235a7e7c497015a 0xc7d88f3d0fda)) (q (w 0xf823f6cf7700c2 0x11347e34f3d8c9e 0x3ef67de88a29eef 0x3dde00e80d31eed) (w 0x3cf636f8f3d1bcd 0x742268f771f9d 0x3dde00e844d1f9a 0x1afc7ddc5831f75)))) (q (q (q (w 0x226c44e894f113e 0x9ec1198bc2929f 0x3c8c15e87b117ce 0x3c2c6ca8b5f1f82) (w 0x742268fb90fde 0x3f1e3fa83c49787 0x2f0c0028e950b02 0x1606247851f089a)) (q (w 0x3c8c15e87b11ec1 0x3a563f78d951f82 0x742268fb91e16 0x160428f80d31f9b) (w 0x16063678f3b1eee 0x390c45c89631f51 0x11ac26e8fbd0df6 0xc79d87ed1eee))) (q (q (w 0x3ec4367880500c2 0x3ea622682030e12 0x383454c840d0f81 0x11ac7d481df17c6) (w 0x11347218fbd1eee 0x3cec3f685110d9e 0x18400187091f62 0x1f027bbc203100a)) (q (w 0x1b3c24b8109015a 0x147c40280031e76 0x3ec423580611eee 0x1f0622682030e12) (w 0x1f1c40086f51739 0x2f9c14387ef0fea 0x3ea60008beb078a 0x3ea47dc8e951c59))))) (q (q (q (w 0x1a7417589349d2b 0x200441a86eb0c7a 0x2f9c3f787f51f7e 0x6c5f583c50422) (w 0x1f0a7d4c001002a 0xaf43d88be70466 0x36545af8fc11e46 0x3ea47dc8e2d0fde)) (q (w 0x3ddc28f86cf1d2a 0x123c226846b09ba 0x3ec479d87ed0f82 0x201403080030e12) (w 0xc79d80d30406 0x1843848fb1100a 0x80c00188950406 0x1cbc15e8f608f83))) (q (q (w 0x9ea5f3c6670cda 0x1df43c58209178e 0xcbc13d8fb68413 0x3da4177869d0dea) (w 0x1c3d4877d0412 0x1f1a5e3c7770f5a 0xbd40ec8207047a 0x1e0c34e86f50e66)) (q (w 0x6bc5fd88b8847b 0x1b0c15a82ef041e 0x57c04f819697f7 0xcbc10981d900fe) (w 0x2f1c5fd869d047a 0xf641f283ed07de 0x1ea43c384690192 0x1fe00e80ad000e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6198574430962116370473),(3,220453289377796),(9,144129483069267973),(16,62871669684270893737582734),(18,8560320698775009042565),(22,810742502202318997),(30,8412530502476195242009),(34,67103352950413652806238343),(35,9076843046387410083975),(36,117661570228361),(38,126457663250575),(48,6198574434810541547561),(57,92369178460297),(58,1080969475564830864),(63,293366753750765501926474411707445968917975763650302036145684014042736296275114537731284443142),(72,549707644132965457773498335366),(73,117110136283270),(75,1148557008100139191),(78,69825297129531),(88,348491185207636623302928506920389236228246),(89,106106496385048),(90,414377896640176147),(95,67103426624814251081130126),(97,100067639189659),(133,1315885540795222867401556191796951071764848647),(135,1157565308946219072),(136,549711270910478344856752283790),(172,968378385771675814),(234,1049447026616762533),(247,1040433780048076967),(260,21103887893606985554881182635344838660),(274,2089311044680134223620899460161575),(275,175375997321260),(289,66800826099900788803485832),(307,1144046262788145329),(311,67102983767830900373586054),(317,1783457341564592145),(322,17281140446292341691412265411371122692),(324,2271852729299684337512623165022254),(344,131956429430928),(345,1071984270166769830),(352,14905252968024146075666),(374,633902378027445676620108791961),(377,34088551759894),(381,77380661434359820882550991),(386,105014636109975),(404,727940178934492589958258294790),(407,155039394127890),(415,9076897086833086128283),(417,106115557138606),(437,106115691372716),(438,12953575596),(440,5192923322692562900758818080989252),(446,12819292332),(450,9445872513900345000045),(455,9335065894784531349528),(484,74357129229057803783684231),(492,224306412503116),(499,4612235519711716900941),(543,123709689569425),(547,495452590638030889),(548,572019281996062790),(555,200664764760108),(563,307042983687456031321362907180),(572,604181540181999570305777287332),(574,990910679573102740),(578,77380587570808037050065044),(585,51682885550102),(588,1153060608667254972),(591,14966907031),(593,999917878962077846),(596,3557179417),(608,1157565308946219104),(609,52232909922324),(610,9408979020803647135925),(612,572025880072536158),(647,5192920848324896149784143857287328),(653,4686022498754864357455),(658,572022031244574779),(681,633901773564567414845756317716),(683,1004356049392238624),(704,760195619626853575592976514852516057472722507320499970072),(710,38388006931716396070641746),(716,77380144848943668064821359),(724,1062977070777794724),(727,2576009637333004807194080471728132),(744,572025879535558743),(746,563007134804615245),(749,68725181653069),(775,68726725247027),(789,77078319244940828349309135),(836,69826371108926),(837,9408979020803512697013),(839,69825297104947),(889,1837538475210555468),(892,11510708200813728578863174685981985821720020590598),(898,74357940935341591244529842),(907,1148557009375387838),(915,46733204037657),(917,46732935602201),(919,8194407952312734480611273505128498),(927,9335151509363249086651),(928,9408947495606255362220),(929,77682892848727232232439986),(930,14362787959),(938,1153061708313116862),(939,113260906021007),(955,213856219611140),(956,53332018872340),(957,216055242866692),(958,218254266122244),(959,414377898519330836),(960,213858904293420),(961,222652312633348),(962,122106156919098101251711024),(963,224851335888900),(964,7748447747163028619411),(965,885524789128048197636),(967,30528587061574419704127508),(968,468412297619251205),(971,3318029),(973,1157494381789184064),(974,3172948079714691497988),(975,3252503),(976,2393537277658033766501095275806724),(977,84116934918184),(978,3350807),(983,3219749),(984,3252517),(985,4095636601008636354566),(986,88307583796793063922856492660020708091660535710687236),(987,74357498236005667501957255),(989,3252519),(991,216057927548972),(992,5131707152083342157737018146717737),(993,217707194990636),(994,213861052039244),(995,222105241501740),(996,224854020571180),(997,468396903785209861),(999,2271751207637107473949635981131780),(1000,22542136057861),(1001,216060075294796),(1002,31434395847454167855718408),(1003,3187007),(1007,3350847),(1008,9445872508950864920789),(1010,105564391800887),(1011,3252549),(1012,3318085),(1014,3407751853978984496719812339703849),(1016,3252551),(1017,3285319),(1018,3318087),(1020,222657145061452),(1021,218259904036963),(1022,217709342736460),(1023,224307217989731),(1024,216060880781411),(1025,15053110685878018850874),(1026,6198574430962116272153),(1028,4989943235028163332652132758528036),(1029,3318097),(1030,77380587516765934992490550),(1031,14499708363666732302394),(1034,3318111),(1035,594282855571058041966338416809),(1037,14905536733288342437946),(1038,4686022498754461556768),(1039,69823350923296),(1040,96113661366432238636785710),(1042,54429382639636),(1043,56631627014151),(1044,2990417),(1046,3984965149811403989012),(1048,3006791),(1049,69218973125751843936706610),(1052,3984965149812410720297),(1053,468429891147571241),(1054,15301681193),(1055,1955562061586669551620),(1056,1955562061588078952454),(1057,8560329705973257527462),(1058,1040457421293019305),(1161,463924093772251215),(1162,1080990366620786742),(1163,382835107532316694),(1164,572025880072405054),(1165,531476438915391510),(1166,563009333223923780),(1167,140200686117036),(1168,69825297276990),(1169,77077323026176458423279776),(1170,9408812373322977894598),(1171,35667149065308140458000406),(1172,1071984270166614182),(1173,391843406298685460),(1174,572024230469492798),(1175,77380144857964065217847501),(1176,1153061708313116883),(1177,77380587633871627382128813),(1178,4686004479955556556822),(1179,51682885394454),(1180,531458844581601302),(1181,9445881522748330311893),(1182,50583374045204),(1183,9408839395470833500310),(1184,140202162692249),(1185,8523849820),(1186,84122774159492),(1187,10268893316),(1188,5570469913),(1189,119859049816219),(1190,126456656355462),(1191,626456903884949910397247062068),(1192,1134995625105686592),(1193,69827176415294),(1194,4353927054535982620742),(1195,9408979022452780179644),(1196,8117540287063797440665),(1197,5192841602931646757680385245216808),(1198,544751650374046837663964233792),(1199,192970331111500),(1200,126459138875433),(1201,1148557007965921461),(1202,1148541614803321025),(1203,8302007694811517321352),(1204,9408979012007419617453),(1205,140200551858348),(1206,119307280056404),(1207,508967237945262128),(1208,123709622001750),(1209,119307280056406),(1210,633901471665230462959920070780),(1211,84116934934568),(1212,35187996295192),(1213,30240126828564),(1214,1108009217821393049),(1215,572017632124526614),(1216,53332018757657),(1217,99510097608728),(1218,9445881522748867313852),(1219,572024229194113079),(1220,9408979022453115945148),(1221,1026943867390058592),(1222,69827377872958),(1223,105007722922016),(1224,9335178535359059820653),(1225,633901773896676373164203933900),(1226,117108257234996),(1227,9445872508951536042172),(1228,3320765255823988736044),(1229,1148550412171165868),(1230,77078356160951919358492861),(1231,77380661380311127191584943),(1232,9335178524913699397813),(1233,9445872513898734166197),(1234,990910129817165977),(1235,47834460618772),(1236,1148541612990840974),(1237,633901773527669425848832401556),(1238,77380587606836832189685934),(1239,9445872508950931939516),(1240,571992890495336480),(1241,140200551833772),(1242,6641553030194527731764),(1243,1013428677844189334),(1244,572022030372397118),(1245,1139534415481462938),(1246,77380587521269540660576461),(1247,46733808017433),(1248,9445881507353825247385),(1249,572019281996005438),(1250,59380540940324),(1251,4686004471161141313558),(1252,8389607521),(1253,10805059632),(1254,11879587905),(1255,571992890495352870),(1256,62126769307665),(1257,5570469908),(1258,201766424133708),(1259,33854018585810625662386222),(1260,9445881522749001547998),(1261,3320765255821304053764),(1262,2140029502323630850052),(1263,623995533130310267332200071364),(1264,139100905971886),(1265,347128892523393023435223972341593804652614),(1266,3691421732),(1267,178676679950412),(1268,4612194984565888819236),(1269,572010484829143110),(1270,531458844581601318),(1271,571992890495377446),(1272,972895727079120967),(1273,75566866777478066511241399),(1274,604186074354943536038968729682),(1275,69827377856604),(1276,76473634987712128990462130),(1277,50583239802933),(1278,160629063533895676254990058833229016776708),(1279,8855464076159572877366),(1280,633898146676441616215547707565),(1281,9445818464106941382829),(1282,140204578291884),(1283,4685909891719534927897),(1284,68727664943149),(1285,77380144857964063807250464),(1286,508960090515308561),(1287,114905475416096),(1288,130300517498972),(1289,9445602263833211363488),(1290,184665178586136593),(1291,201764276387884),(1292,563017029335531597),(1293,382836208453320729),(1294,68725651185684),(1295,35667370430758767011749926),(1296,127004800630824),(1297,563009334029361220),(1298,8389361747),(1299,68725651447876),(1300,756695457309204614),(1301,9335097462319832473764),(1302,30829305680793252013326340),(1303,53332622876704),(1304,68725987065881),(1305,609126650398519927660924878935),(1306,247720521641435143),(1307,9445881522749001547966),(1308,1004420926618452022),(1309,9002984002601855197205),(1310,4353823453049633685526),(1311,8560320698775009263749),(1312,138004615659709),(1313,563017031214735452),(1314,1148555359906676919),(1315,238708374114467845),(1316,8389361715),(1317,9371909852130196578344),(1318,75566940623001156706558099),(1319,1148553160883421371),(1320,53332153114644),(1321,53332153114677),(1322,5704687666),(1323,8191327264458348617881),(1324,4649007398023202455628),(1325,968391031027835033),(1326,35736879628305),(1327,6715263423303387627569),(1328,554007631661555782),(1329,67103426624814251081146510),(1330,990910679572062229),(1331,68010194893611054185111712),(1332,9002984003701568995476),(1333,4362469401),(1334,10805059646),(1335,8389607509),(1336,486445941139071012),(1337,3691421716),(1338,68725315903508),(1339,68725315903541),(1340,9445818464106941358256),(1341,4058752127208035762198),(1342,7674638264415596716168),(1343,572024230469492830),(1344,68725181661204),(1345,77077544414117043620905126),(1346,74357239914028594649227462),(1347,972895730301067411),(1348,9408965501208202059959),(1349,79167588868105),(1350,139105066926284),(1351,4353927054535982620710),(1352,2761029),(1353,8523849813),(1354,5192920848324896149784143857320140),(1355,1144046262788087982),(1356,35667149065317486306836487),(1357,8781695141208258961583),(1358,38387748713329811161399358),(1359,77380144799411771631329440),(1360,9445746394417134698656),(1361,77380144799408473029337248),(1362,68727664943205),(1363,972894630654935133),(1364,14832099453),(1365,69827377741886),(1366,9076811516241478590614),(1367,4949452701291341344343972727504932),(1368,15435898921),(1369,9445872513900143747260),(1370,8892375604549394137252),(1371,51682885672982),(1372,77380587570812985120686244),(1373,77380587521266241387331744),(1374,130303671771268),(1375,131956697014313),(1376,9408852906269715611798),(1377,572019282331623472),(1378,1080943079768596521),(1379,74357940935336641697374386),(1380,56631627399206),(1381,9335151509363249086587),(1382,9408947495607329104049),(1383,8855473062466562695209),(1384,131951059410985),(1385,1139534415213011092),(1386,139101174472878),(1387,68725181661237),(1388,9076870068535266418886),(1389,8855301925678172479529),(1390,77380661402831873436532908),(1391,3689754181594427990020),(1392,16106987561),(1393,9445881516150925017260),(1394,9261364533069014925476),(1395,46734747664437),(1396,9445881518899099713708),(1397,117108257235078),(1398,2109620692289712716710386317246500),(1399,8855473082259450224692),(1400,508942496181723153),(1401,1080989267109158966),(1402,15301746793),(1403,1135039062794535017),(1404,131956831232101),(1405,77380144799411771899838671),(1406,9408924968811891458255),(1407,631425893449098665299034153170),(1408,4169432557562009690129),(1409,55528894382121),(1410,9003002017000365129797),(1411,33853944789827131569438764),(1412,75868618468384028733915198),(1413,3136320334185749331972),(1414,508960090381459488),(1415,15053047628335000698926),(1416,19608344260406572436115033634510094340),(1417,9445881522749001416894),(1418,106115355779217),(1419,1787959290313760772),(1420,1148550411634647238),(1421,14905424107008606674981),(1422,8389353557),(1423,1837530776884428881),(1424,1819489987478298665),(1425,139100905971776),(1426,563012082607079492),(1427,9261373529272213880982),(1428,69827377897573),(1429,108312969494662),(1430,8389492833),(1431,572024230804594735),(1432,463926292258414633),(1433,3173083187703512612868),(1434,4648863265240792809516),(1435,571992890025566240),(1436,66498041368781755694055440),(1437,1004372544080232510),(1438,74357830281905344559374511),(1439,77380587498735597255950484),(1440,62126769381408),(1441,968371786755506323),(1442,50583239802905),(1443,4648867771589467684908),(1444,37480722248671019093557292),(1445,572022030170726447),(1446,15089621313624238792708),(1447,4295409716),(1448,980479945325401194999694303268),(1449,531472588946726931),(1450,74357461126318346468384831),(1451,9335079391288017813558),(1452,69825498669088),(1453,572010485097603104),(1454,633893310382813301946464084120),(1455,35667148993257142550298631),(1456,1153061709319692478),(1457,9445881522747390746814),(1458,106115690905654),(1459,5192923331761572848961158693486764),(1460,4353823453050103586841),(1461,9003002018100078477460),(1462,9445872510600199241915),(1463,7674777876553801015436),(1464,508960089911697440),(1465,454893802491289620),(1466,140204712845505),(1467,108313439215748),(1468,3837386691973973729321),(1469,35667149065325183895003177),(1470,1148557009375109293),(1471,1153061708313116865),(1472,77380587633871627382005948),(1473,8117540287063797440645),(1474,222652782518278),(1475,69822679752751),(1476,4353679326865501896711),(1477,9408979023552426025150),(1478,1067415241476603984),(1479,9445881489759759892640),(1480,9003002018649834405909),(1481,3837377684775725842509),(1482,8744265654877200973903),(1483,663563669154918238998336053264),(1484,140202699604172),(1485,9408979022453853921468),(1486,4501537032622733484087),(1487,972895730905170070),(1488,8389361723),(1489,9408965508355497582782),(1490,12818325536),(1491,38387232159441056772317225),(1492,3542180230654153293840),(1493,604172774547398091968487817364),(1494,122405252013124181435760646),(1495,4132476041012858945552),(1496,9445881516150925017278),(1497,609134207365628273693404889238),(1498,9408947493957323702462),(1499,68725651152941),(1500,37480832969667857997201457),(1501,1148550409084174481),(1502,631425591586592153365460287678),(1503,14967038078),(1504,167679415926828),(1505,48548009361724964306609153347083153676936376358763024295078830098),(1506,3984965149810598518789),(1508,77380661420849020725026988),(1509,118209782145156),(1510,9408979020803646873781),(1511,3099395315889445421062),(1512,9408979023553701462238),(1513,60480052568102),(1514,1153061709319749815),(1515,999917878962077719),(1516,12147228726),(1517,12282404928),(1518,972895723387936791),(1519,9076798001594171441302),(1520,9408979020803647135934),(1521,5192928275054600061115000326381609),(1522,1139542110049312935),(1523,36907332063037658548979344743709249078935872266281),(1524,4353679326866038972454),(1525,468400752277233669),(1526,1004420927289540672),(1527,1837521980522930254),(1528,9445818439365111021713),(1529,4353900032388126400519),(1530,4353900032388327940143),(1531,9445872508951535780027),(1532,9408974517205159870566),(1533,42040506849297911494143141917627850775),(1534,382828510462550021),(1535,486445941273698340),(1536,30528771529027799841030148),(1537,4095641094161963606038),(1538,35667149065323536439697440),(1539,9371815281487770419216),(1540,77379185420048368298098742),(1541,53332488609824),(1542,1459212464192790532),(1543,77380587633869974691815598),(1544,68725987065888),(1545,1135029716073300092),(1546,860252403705200678),(1547,11732696752056584101934),(1548,77380661380308928101482672),(1549,633902378211985201893505482950),(1550,1824027674583752780),(1551,9482446177196128600118),(1552,1783495277937418316),(1553,27203708975691972105781252),(1554,572024230267830327),(1555,122610177990860),(1556,14967038156),(1557,121502545199136),(1558,563003284902903825),(1559,132504104681649),(1560,9076798001593969074199),(1561,9297978721614351212598),(1562,609136625549358428175966994566),(1563,633902378470248625024578281678),(1564,67103352950434537419497510),(1565,8523395679932774531204),(1566,9445881522748665798861),(1567,7674638264415596716172),(1568,9445881521099734130863),(1569,1026920227554115624),(1570,68725181661209),(1571,2398355982998862823446),(1572,292185285143143903719556767776),(1573,132503634845865),(1574,130307430326404),(1575,33853944789819434383802372),(1576,68726255427661),(1577,4706088535477877643381044008779910),(1578,463906499438460975),(1579,4353895502396998729735),(1580,2089231806845254059076751080964100),(1581,35737148006417),(1582,1148538315999994054),(1583,454914145603756037),(1584,5172623582532897679568863211782182),(1585,131407076188294),(1586,1013431426489106636),(1587,123709890928846),(1588,14315177864286972772396),(1589,1992356458997280194564),(1590,53332622876737),(1591,69823350890528),(1592,9445881522748464226476),(1593,76473782561672966145056988),(1594,77380661434358717813727397),(1595,9335065929974743072916),(1596,9445872513900143747292),(1597,1148550411634352305),(1598,40878426359450087458638480498427609236),(1599,74357129233564152391721113),(1600,1080989266169634856),(1601,9408979019154983493822),(1602,508960090381033489),(1603,609136020532996765652402487430),(1604,51682885648406),(1605,3689691126247949647876),(1606,30226281806164425760096260),(1607,21103888037221632335520640290787934252),(1608,572022030170832955),(1609,73753367372096930460377261),(1610,9003074085041173471396),(1611,572025878461734974),(1612,100615448576132),(1613,12282159236),(1614,9076770979996407218326),(1615,160630392903898043794177731971886906130436),(1616,797199263834407016),(1617,414377900465627161),(1618,572019281391935567),(1619,9003002018649968648388),(1620,549711271242537766875483488391),(1621,9445872506202488479932),(1622,7969961830873688367239),(1623,563000535318634528),(1624,391858252256043033),(1625,68725181661252),(1626,34088551882774),(1627,75566940623003906559590578),(1628,9003002018649834406021),(1629,29139205824534),(1630,53329870921750),(1631,53332622934081),(1632,572010484829167681),(1633,9445881516150320775343),(1634,77380661294717441678770326),(1635,47834460618805),(1636,8302025742199402438809),(1637,9408924968811890999441),(1638,58035117810536893215408182),(1639,73752924452054386326274181),(1640,9445881521099398504670),(1641,6510092350),(1642,8302034753247350358097),(1643,9445881514501254799550),(1644,9445881516150522241214),(1645,5704704053),(1646,8191295734861366821014),(1647,8523368657784919343254),(1648,5192923329947630627136762545610900),(1649,1153061708313141438),(1650,1153061708312993982),(1651,1153061708514320574),(1652,1148557008569901229),(1653,3691421721),(1654,9335065929974743187604),(1655,1148557009711145135),(1656,77379554490087314904318097),(1657,9076770979996205965462),(1658,4685909894469454929945),(1659,9002984002601856114836),(1660,118478862613607843522478096),(1661,9408879927867479834831),(1662,4686035998007800373303),(1663,8302007727800557535380),(1664,9076798002144061571207),(1665,1080994217999245484),(1666,999917878962151559),(1667,9076838537839242788999),(1668,76473561187228334476247204),(1669,391843406298685448),(1670,9999654962),(1671,91813382119446),(1672,139105066508434),(1673,8523849825),(1674,35738289045521),(1675,1130525566757953671),(1676,76472860125378542650794137),(1677,7583834129),(1678,4362584089),(1679,572025879736934462),(1680,9445881507354093682848),(1681,77380144848956864553558185),(1682,184665178586120209),(1683,9445746396616225063065),(1684,77380661308244735987212496),(1685,77380144857966262831538351),(1686,138554573168781),(1687,9003056070092773687460),(1688,69823350890544),(1689,9408852908469007302810),(1690,1153061706366836926),(1691,74357129233564152391417988),(1692,9445872510601273245907),(1693,9445872495206566863053),(1694,77379554490087314971697305),(1695,4686004455216075153430),(1696,1135039063399170237),(1697,9076798003793396162695),(1698,4169459613797343305769),(1699,1062977070777794597),(1700,77380144848956864486310063),(1701,6510092336),(1702,128108541542441),(1703,77380661380308926557970608),(1704,609136020754362200886062203014),(1705,633902378027517763353822347440),(1706,563003285440184388),(1707,680108418610380838),(1708,9076622340864584368191),(1709,9076798003793396162710),(1710,1108005919353659542),(1711,62126769553449),(1712,1148518522240155798),(1713,9335137994716412084412),(1714,7932955736241568268438),(1715,1148557009375502556),(1716,9335065929974743187652),(1717,1148557009039925461),(1718,626473226745202394264494555204),(1719,508966138500735047),(1720,67624327667744),(1721,423386197419933718),(1722,55531041890345),(1723,9408911461862038323398),(1724,1148550411634647206),(1725,887308094182588581),(1726,5963320608758734235036160794886150),(1727,68725986992196),(1728,959366236768223379),(1729,119859586490514),(1730,77380587633871626241040558),(1731,67103426629303556386209934),(1732,28110661563310171893194758),(1733,8302034750497363517593),(1734,73752924623204367514050724),(1735,160629894301343519389951444589643965808644),(1736,563000534513369133),(1737,131957436235919),(1738,391858251249369095),(1739,1468229559052197894),(1740,4685909891719199383574),(1741,594265624577617304826616905769),(1742,68725987065921),(1743,27203930359167995506892804),(1744,35735805804564),(1745,68725315903513),(1746,1004367593928802326),(1747,631424986976139899957829845014),(1748,9335065929424987136153),(1749,9335097462319832539309),(1750,1148557009375518910),(1751,62128917061649),(1752,1153061705090981983),(1753,130306356584580),(1754,9261373532570748764310),(1755,631423777755100336306609701014),(1756,9261373532570816012438),(1757,463926291520200745),(1758,68725986951200),(1759,1148557008704356545),(1760,13745237663752),(1761,131406002446470),(1762,9445746396616225054880),(1763,38387748641262869798314016),(1764,114905475432480),(1765,53330676416537),(1766,30239925518358),(1767,34088551882790),(1768,121510263562405),(1769,77380587593332632860598448),(1770,77380661380305078736593041),(1771,9445881518899099844731),(1772,81917307691044),(1773,46732935602212),(1774,15436415081),(1775,83572547723273),(1776,968379483134885942),(1777,55529028624425),(1778,454892702778163205),(1779,9408979023553500029150),(1780,4353895502396998885398),(1781,1153060606586691772),(1782,531472589483352083),(1783,633893310382813301946463813784),(1784,35667149065299893718212646),(1785,604185167070210948325298184340),(1786,391843405828882440),(1787,77078356151936474907336882),(1788,9445872508950931742893),(1789,1139534415615705294),(1790,139103322218702),(1791,1135006620221620248),(1792,106115019227160),(1793,4353854987594685947923),(1794,116560313360519),(1795,255042852133805447216663412740),(1796,4649011904371877331020),(1797,2535548814157015163209898149330948),(1798,531472588476825619),(1799,10773348927599706152964),(1800,423386197419933721),(1801,53332488618001),(1802,140202699505868),(1803,17114587340),(1804,17047142519),(1805,16107995241),(1806,77078245480481981489201327),(1807,9408852905719624155286),(1808,508963937866604583),(1809,1139534415213011140),(1810,2515298598550983041090666382344268),(1811,6510256181),(1812,2292169807269803029477903456124964),(1813,9445881521098123124919),(1814,3763487110841554223108),(1815,38386900045993434027507756),(1816,140204712927415),(1817,633901773896676373163666931885),(1818,1022438075987951764),(1819,53332622811168),(1820,1035953270835454006),(1821,16322195845417701916852228),(1822,1475820599486753849348),(1823,30224768984008543076139012),(1824,17531416839961858464342022),(1825,1157564200911634496),(1826,1819489987276906528),(1827,35667370430758766541848598),(1828,35667370430758766541873174),(1829,999917878961954963),(1830,454892702778335252),(1831,17047535735),(1832,71939646596761015184359593),(1833,14161494171),(1834,30225101070441715888963590),(1835,9445800424966601416864),(1836,1144013269787967508),(1837,105565801316527),(1838,26296092152191670418612244),(1839,55528894382125),(1840,1783478785128718412),(1841,13503521126143398363185),(1842,8389304373),(1843,77078245480485829779841196),(1844,8117526774614708363397),(1845,391847256133115929),(1846,563003285440184340),(1847,572025878663061566),(1848,35667370430758767548620841),(1849,9076870068535266394247),(1850,3763541157889266212870),(1851,609138438938087858917432672390),(1852,463904850171043881),(1853,3837386668332997222408),(1854,222855504085979446974875844612),(1855,309519165997544756920166334510),(1856,4685972946511357853718),(1857,9445881521099197178046),(1858,1071984270166507591),(1859,8302034738402198470798),(1860,13745371881480),(1861,4827785482278566801817606686490711),(1862,4353823444801282973703),(1863,4353823453049633685529),(1864,604186074354943536044875022504),(1865,4501537032623068954643),(1867,9999671349),(1868,4353854987594686193683),(1869,67704421118839312410476598),(1870,28715308994614063085436932),(1871,756688307261988949),(1872,53330676531248),(1873,4686004471159463534630),(1874,9335065929974877429893),(1875,2048666987335829961805140569939974),(1876,222852783929048802568889098284),(1877,38387232159450402621153321),(1878,31133566525269388095316006),(1879,33551012259561783922475052),(1880,31131795439656287464644612),(1881,3763500621640436334596),(1882,1157564208629153856),(1883,9076622340864583655447),(1884,68726725238869),(1885,999917878962077849),(1886,35738289045529),(1887,8227819878902483312678),(1888,463904850170945558),(1889,25691666153874806527926278),(1890,126457663250599),(1891,279808000370424894123485380652),(1892,8523849836),(1893,162179173105668),(1894,11073396756),(1895,34156176249234388490338350),(1896,68725986951193),(1897,17531453733450004876681220),(1898,68725584339012),(1899,29140078370836),(1900,3837377684775725506565),(1901,463926292795170823),(1902,1819489987478233120),(1903,572022031244599355),(1904,38387748713324312529608783),(1905,3837206520499544596488),(1906,143617668984422448746939432964),(1907,3468402264857574121497),(1908,15053106176229332729888),(1909,1842020078028251140),(1910,1153061708313116735),(1911,13429788191944442781740),(1912,117661570228375),(1913,508967238012370989),(1914,108307734503444),(1915,53330676531225),(1916,423386199433338905),(1917,314467298860705093116236202009),(1918,53331683287072),(1919,62128917159968),(1920,391843407708028953),(1921,30829748429675369062522886),(1922,1013431976379195575),(1923,1819524072808636460),(1924,563017029469773901),(1925,30830486412042050748956678),(1926,238716071769702406),(1927,51131653275669),(1928,1416234809803246058619917554695154723790725143),(1929,77380144857966263972266129),(1930,4538430527368699109414),(1931,38387748713329811161595942),(1932,4353900032387388465159),(1933,4353900032388126728239),(1934,4353724369459785146409),(1935,807172572689305748030863581190),(1936,391835709247488007),(1937,98531291680769657035685929),(1938,508963938873499696),(1939,77380587507742243063070774),(1940,1315885540795222874830707695464215449885286407),(1941,15089828495700107870212),(1942,9408979023552627589310),(1943,1012670619247540833861540921348),(1944,4686036009552672604239),(1945,1012661249297576467108089462788),(1946,35667001419306201067470868),(1947,4501537032622733516859),(1948,1148557009375518903),(1949,1382787776390835039044319005392266734141112340),(1950,77078356093389130801299660),(1951,68727664844845),(1952,19608202248872189333364267682101248004),(1953,69826371084375),(1954,3763563672035219521540),(1955,9334917261701163778102),(1956,240188478356786131135161884676),(1957,1148541615004565708),(1958,184661330094096391),(1959,436899746557763616),(1960,76472749255711228795732020),(1961,6641395388264651079732),(1962,3689713644246086500356),(1963,15053115190025522962517),(1964,5132053815797784654234915712122974),(1965,4169432570756484874248),(1966,8389492795),(1967,1157565308946088000),(1969,7121258415667326656537),(1970,21103604038919223993110154757191942148),(1971,77380661434346623453364278),(1972,722988418703555085364703068164),(1973,11732696745459514335290),(1974,3689691126247949672454),(1975,55528894341140),(1976,310765968152494085),(1977,55528894308372),(1978,98962824830996),(1979,626435744879093459994681188393),(1980,1153061709319823535),(1981,864790638552858648),(1982,35187996393496),(1983,37936708091909),(1984,123615875099842171600298004),(1985,5172611204040380210000248568021144),(1986,139103321440310),(1987,572019281391763503),(1988,5132006769239149406055679816155216),(1989,12953264180),(1990,12952436760),(1991,572022030170808375),(1992,76473561133181838197891236),(1993,3689754181594427990037),(1994,9261364533069216522436),(1995,35737148137504),(1996,1992356458997481521156),(1997,76473007717346079250292900),(1998,382836208453361669),(1999,12282404888),(2000,68725651382341),(2001,17576657325142886343519248708821324027247637131010670095310852),(2002,3624304664),(2003,4295393304),(2005,418881499824300038),(2006,171520924168810484483171334781911703797764),(2007,35666927609797616454746150),(2008,6198574430962116378665),(2009,53332018872388),(2010,9408979015306290380975),(2012,534943489022271305158343104555215197716484),(2013,9003096605238333579460),(2017,8295797713178085907367099583741958),(2018,76473302878739515617616004),(2019,1824013929413140486),(2020,4169450606598088564777),(2021,98530332310453589293457414),(2022,723422461428327074647773266336300065193548574802017689618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf641f283ed17cd 0x1eac3ff807f129e 0x1e1c3be87830f32 0x125c05681091f72) (w 0x1f041d2801d0b02 0x3ec479d86cf089a 0x1c243f688050006 0x1847bb851f0a3a)) (q (w 0x1cdc738407f8406 0xb9c15a89fd05ea 0x83c0d788b90696 0x3243f686c30412) (w 0x1eb47b48f770a3e 0x1b3c7068a990eee 0x3cec00e807f03be 0x3ec440280610006))) (q (q (w 0xc44a82030e12 0x3eac235409f8406 0x1fc0ef8a99013e 0x113479d8f770a3e) (w 0x201400180610d9e 0x1fe10187091f62 0x1a7204fc2bd1f5d 0x27c401827b17f6)) (q (w 0x1e1c3848f690f16 0x65e3bb87ad0efa 0x62c3c582970429 0xcbc11181c302be) (w 0x764177869d1006 0x1ea43c38709032e 0x65e3bb87ad000e 0x199c33682590c81)))) (q (q (q (w 0xf941f683ef032e 0x3c2c3ff83d9092e 0x144c28c85170f0e 0x11a4064806100fe) (w 0x747dc882f0f9a 0x80c40280031f62 0x2f0a0cbc6cf089a 0x65c08484971f9a)) (q (w 0x3ec400186cf089a 0x80c030807f0a2e 0x228c6df889c832f 0x305c34e42099126) (w 0x1fdc40087df047b 0x125c0ec83c50fde 0x41c0578e0d16a6 0x11341048197000a))) (q (q (w 0x3ec428880030d9e 0x18403f85190a2e 0x97c17a41978406 0x39c42e0863f0d32) (w 0x384c3c5427b83be 0x144c28b83d907ca 0x3f0c234806100fe 0x2a643bb87ad1ed2)) (q (w 0xc40286cf1c1a 0x80c7d8801d03be 0x1fc2268fb3032e 0x65e03f844d0ef2) (w 0x1e1c0c68f4f07b1 0xe347914297803a 0x125c17983e50ab6 0xa5c08481dd1e52))))) (q (q (q (q (w 0x1b3c2268fb90fde 0x144c28b8fb10006 0x1fc0cb820300c2 0x1a72177c01d08d2) (w 0xf12197c801101e 0x125c1ab832f0fde 0x1408380af16a6 0x3ec4367844d05de)) (q (w 0x144c28c85170e12 0x65c101806100fe 0xbae175869c85df 0x1fc22682ef1f65) (w 0x13ac3fc8e4485df 0x1134177846d0a9a 0x18428985171f62 0xbbe03f81970406))) (q (q (w 0x6342358f550ab5 0xf62197c7cb09de 0x11b423784eb1f86 0x77c7068a99065e) (w 0x145c289819705de 0x1b3c2268fb100fe 0x2d4a03fc20300c2 0x1e1c0ec80af047a)) (q (w 0x65e3ef801d1f86 0xf6473087fb1e52 0x8f628985190a2e 0x1fc1f6871311ad) (w 0x1b3c226823d08d2 0x3ec4101800300c2 0x8f62268fb30406 0x3da2177c2031f61)))) (q (q (q (w 0x3c8c24b803f006e 0x125a197cb5f1c1e 0x1ed424b438d878a 0x1b3c22681091e52) (w 0x322c101800300c2 0xfbc0858c8a87df 0xc367844d01a6 0x74177820300c2)) (q (w 0x1fcc19781968217 0x204c40c87af1002 0x65e00e85231022 0xfb40cb89f711ad) (w 0x113408583d307aa 0x80c00180610d9e 0x11a4177823d00fe 0x1fc46b844d1966))) (q (q (w 0x65e3788b9c8217 0x144c28b8fa115bd 0x74276820300c2 0x231a11ec44d1aaa) (w 0x8f44508875062e 0x1fc10188050006 0x66c0d1886c847b 0x80c4028e00865f)) (q (w 0xf4e10188051ef6 0x1d540be82ed1b25 0x228c08b83870eca 0x21844488893136a) (w 0xc40283d31132 0x16c410180610a22 0x3e4a176c23d0216 0x147428f86ed1e12)))))) (q (q (q (q (q (w 0x113427d846b05da 0xd9a176c20300c2 0x9ec5d082f50c66 0x39c42e084110d32) (w 0x10347d1427b83be 0x20443ec823d04f6 0x1e1c7ab8fb9105e 0x1f2c27d846b00c2)) (q (w 0x383454c82030006 0x1b3c176810b03be 0x1fe03f88d7089a 0x1de479d410b94ea) (w 0x184226810b1f62 0x1fc10188050006 0xfb47948c8a80ff 0x13ec2358b1d0e26))) (q (q (w 0x1b3c22680d301ca 0x42e101800300c2 0x1f1a11ec40d1c11 0x42c53a427b86b6) (w 0x34c79482968217 0x156c236846b07ca 0x1b3c226818d09de 0x18428985170006)) (q (w 0x1fc101810b0fda 0x80c0018b4e80ff 0x83c12d87c28217 0x2d7c142877d0722) (w 0x34c07285910c16 0x2e8453a846b0e26 0x2014367844d09f6 0xbb6101810b00fe)))) (q (q (q (w 0x2d421e9c6950e19 0x182c0cb8285850a 0xa120cbc77d0b12 0x1a4438842858efa) (w 0x1b3c5af81970b2a 0xf5627d8712832f 0x34c07281970b22 0x11ac10188051502)) (q (w 0x1fc17684fb089a 0xbb67bd8892832f 0x140838f410719 0x3c8c12b87c6871b) (w 0x125c15e82f30366 0x36540ee8b5f1db6 0x1fc41c6877d0212 0x145c2898e610ff2))) (q (q (w 0x824450438d8d9e 0x27c7b58eac87df 0x1b3c2bf844703be 0x153618b88668a47) (w 0x113429188b907de 0x148e3ed83ef8a22 0x95c3df87d907dd 0xbcc0d9840d1e46)) (q (w 0x2d7c76d8497057a 0x1df40848d9503ba 0x34c36785230fe2 0x1134236846b0756) (w 0xc0cb810b00fe 0xfbe101880500c2 0xbcc0d983631c5d 0x36540ee8b5f057a))))) (q (q (q (q (w 0x147c3fe877d0212 0xe9c06983ef0a3a 0x42c236846b0756 0x80c03086cf089a) (w 0x3d44450410b80fe 0x148e18b887487df 0x3d022c0c4ef0215 0x2cc476d8b931db2)) (q (w 0x1fc367844d0afe 0x20140cb85228b13 0xc5c43645238406 0x182e1018581100a) (w 0x182c3b583171bdd 0x144424384650a46 0x184197810b09ba 0x225410188050b02))) (q (q (w 0x42e45c82030006 0x39d42bf87850d39 0xa5c24b80af0df2 0x2be3fc86cf1f32) (w 0xe4a14bcd711035 0x63414b869d0582 0x2bc0028b5f0b16 0x11ac1d583a70ff2)) (q (w 0xc367844d08da 0x145c0cb807f100a 0x80c03085130a32 0xe32057c4ef0216) (w 0x113423583ab074e 0x2bc101807f00c2 0x1b8c5e440af89de 0x65e0cb88d6852f)))) (q (q (q (w 0x1b7c316844710e1 0x2eaa160cb130eaa 0xe044f0822f18ea 0x1b0c3ae82c10712) (w 0x2014430886d10ee 0x1fc03085110006 0x65c17780af0716 0x42c226846d0192)) (q (w 0x2df4571438d8406 0x10446a288f90982 0x23dc291ce090812 0xbbc03085110b12) (w 0x42c23583a7032e 0xc44c807f089a 0x160605788fd0406 0x162e76d878b1cf5))) (q (q (w 0x194433489e11321 0x23dc36f87590c5a 0xd541cb81890b16 0x1bec361828f0722) (w 0x3eb45f1458b91fa 0x278447b82531db6 0x2df4345860b95c6 0x1b3c2c588f90982)) (q (w 0x1e0c58d458b91fa 0x1be60ef8edb041e 0x16443018b5f0509 0x1b7c3ac862d0cd2) (w 0xd6c1ab86f911ee 0x1b3c147839106aa 0x2df43058984850b 0xffc14288f90982))))))) (q (q (q (q (q (q (w 0x12ec069858b0a1a 0x1b0c37d858107ae 0x1b3c232889911fa 0x18428888050006) (w 0x11b40cb82ef015e 0x80c085846b0756 0x3e22142c07f089a 0x102420882ef0b12)) (q (w 0x113423583a71c12 0x80c03080af00fe 0x65c6fe8285032e 0xe9c7048405050a) (w 0x2bc03f844d08d6 0xc44a820300c2 0x3bb475643d78406 0x144422381df0c5a))) (q (q (w 0x162e79e88d28b03 0x1d74390857707ee 0x14242c5460b8df6 0x1d742c0819d0c16) (w 0x236444a86c30a22 0x18400183d70976 0xe3403f819705de 0x148a142c203050a)) (q (w 0x23f425e851109f2 0x2ba21c6c89911ee 0x25a436f82c10712 0x218443b88710eba) (w 0x1d541c489e08583 0x15dc1fb89930ce2 0x1d743908989033a 0xb0446c86fb0d86)))) (q (q (q (w 0x16242c380af071a 0x65c14284dd097a 0x144403f810b05de 0x80c402800300c2) (w 0x18b43218d9a87af 0x1b7c2bb8de7084e 0x228c44e875d033a 0x16241c682c107ae)) (q (w 0x65c14284dd097a 0x1842888003100a 0x2bc101810b00fe 0x39f47b2400385de) (w 0x147403f83ab074e 0xd745a980610a3e 0xbbc101810b0006 0x3c3c23740618d9e))) (q (q (w 0xc1ae806108d6 0xe226810b05de 0x21fa030c2b71b29 0x36c436407f8636) (w 0x42e06d8876815f 0x65e06d80e710c1 0x16a2142c0e71129 0xb062fa81c70c2e)) (q (w 0x2b72177c0e70f45 0x219a1c6c6e31366 0x113423683d781b6 0x148e1c48cc28977) (w 0x361c0be458193c2 0x35f2046c115011a 0x1a5416a411597e6 0xc341858e9e8b13))))) (q (q (q (q (w 0x182e06d88628b17 0xc43f46f9927a 0x34ba3c2c3190e23 0x8cc1c847998be2) (w 0x7a23d4c2d51caa 0x48400747ab8b72 0x21b407088988f5f 0x1f0607088948f6b)) (q (w 0x16443e6c5890e1d 0x193c6fd8d848fb7 0x1b7c6f38b130ca2 0x16a23f6c75d0df6) (w 0xf823f9c5f50c26 0x1e1425d48018c3e 0x1d546c9817c8977 0x2ba411786df0702))) (q (q (w 0x20161c48cc49007 0x227a407c3890ea9 0x3872408c87301c2 0x11b2409c6df0712) (w 0xa1622684bb050a 0x200a25dc62d0ea9 0x65c49e4803900a 0x1d6c2c0868a9033)) (q (w 0x1a2e27782848b03 0x3cd240dc44d1961 0x8f440d494f8f1e 0x13ec27c88b510ea) (w 0x2e5211ec285097a 0x382439088b30812 0x22b427c875d0b02 0x1b0c37d84bd0a22)))) (q (q (q (w 0x25a614284dd047a 0x1d744398b8d0e41 0x104440d886d0b02 0x13e4704840d0812) (w 0x12f426e851112d2 0x8f436186fb050a 0xc64442423d8d16 0x20144f0481b8006)) (q (w 0x1bec361875d0e4a 0x103424b80fb11ae 0x674288844d0d9e 0x13ec27c8e091036) (w 0x1a2c14284bd09ba 0x7243cc423d847a 0x162c11e48058d8e 0x206e27d8284847b))) (q (q (w 0x218408280db129d 0x22524a7c0030d9e 0x15c09c423d847a 0x1e3c0828f3480af) (w 0xa0472e478f8d9e 0x3a6c2608185072e 0x23ec2888e09101a 0x1ed423783eb0f1e)) (q (w 0xc226868b10da 0x8f41688285097a 0xc4c45644c19036 0x1a2c00188850982) (w 0x702260c23d19b6 0x164411d81c18f5a 0x1a5400f870d0eee 0x3fc4df82d705b6)))))) (q (q (q (q (q (w 0x1a2e00180e10206 0x3d1a1c7c38f10e9 0x20362a489510346 0x2e2c3aa86df1b25) (w 0x22941bd875d1352 0xc3c463481b916a 0x254404b8f4692a3 0x15244068f831036)) (q (w 0x206e13f8396901b 0x56c11c883f00ee 0x1df43ca87a70292 0x61439382db003e) (w 0x3ec08180ff101a 0x11bc704840d092e 0x11342438465071e 0x12f426e85110d9e))) (q (q (w 0x39c74f84c10a92 0xa1427c84fb047a 0x2234718887a8293 0x21ec04b887c8473) (w 0xc11c4795911a 0x1e9e18988a68473 0xa140a484fb0472 0x1eac34e41498982)) (q (w 0x8f466d81488473 0xc54452414991b2 0x3b9c635423d8b16 0x12442aa801d0082) (w 0x2adc49e80ad08d6 0x224a142c6cf089a 0x8f4260c891061e 0x5242778284847b)))) (q (q (q (w 0x1eae77c8866850b 0x24f2142c149050a 0x1a0a177c00305de 0xd1c4f08c4b0c96) (w 0x1864390872307ea 0xa124a8c6c30df6 0x3b0a142c4ef05de 0xa12177c4910082)) (q (w 0x3a7a142c14918da 0x260c4304969847a 0x52400189691df2 0x264600187a292d3) (w 0x26a636189e10e49 0x22c24b4c99112d1 0x278400c8fb5193e 0x1c9429b846f0276))) (q (q (w 0x13e427380db030a 0x22d437d86c30eba 0x124402084dd10c6 0x1be2273c44d0d9e) (w 0x139c5a246f989f6 0x1be443188ad089a 0x3d4a273cab70b16 0x52427388611b46)) (q (w 0x5243d58969050a 0x23d2273c8950f0a 0x233a37cc8f7108a 0x16446464285850a) (w 0x1a5415d801f0e1a 0x113416b82db08de 0x1eae53b84e68f0b 0x3ec24385371019))))) (q (q (q (q (w 0x119423684dd0f56 0x39c0a48ab7089a 0x1eae27382851d3e 0x1eac15b819705ad) (w 0x1e123d5c4e705a2 0x1a2e020868b1d86 0x124402080e11d85 0x2adc22686cf0f0b)) (q (w 0xa12406c4e70292 0x1b3c248868b071e 0x139c2268149156e 0x1f1c40d8062850b) (w 0x1dec3c18f6f0f1a 0xb6c09d801f1eda 0x3fc52a81850572 0x11b423783eb050a))) (q (q (w 0x12440208003101a 0x1eac55b844d0d9e 0x139a142c14909ce 0x139a142c28519b6) (w 0xa8c33f438f81ce 0x3622345c5f30c86 0x11bc2368041025e 0x2adc3678491089a)) (q (w 0x11341c782850292 0xe520a4c8d909ce 0xf62142c35b0502 0x2d6c71b8eeb080e) (w 0x146409880df0ab2 0x139e2fe8594871f 0x8e23d5c0030f1d 0xbdc17c873306c6)))) (q (q (q (w 0x260c06d87aa8473 0x1c4411e894f0006 0x1eae1a0822e847b 0x8f600187a30479) (w 0x20360f48fc70f79 0xbcc2dd825d0086 0x147c2268497126a 0x1b3c001814906ba)) (q (w 0x16ec12e880c9037 0xd743448ea3081e 0x113424880410006 0x20360a48ab70d9e) (w 0x3dc2422c233072d 0xfac1ec8f33030a 0x218c305893d08de 0x147411e8003089a))) (q (q (w 0x162e2c581490a3e 0x8f440d810510cd 0x18dc39d458b8b16 0x1c4418c858a9037) (w 0x24f618588a68b17 0x8f42c5880d0e22 0x162e663823d912a 0x1c4639d8e630721)) (q (w 0x20363b384370aed 0x253e3b68767118d 0x38bc4b4cb2f0721 0x19a24c8cf6f1e0e) (w 0x26441d749bf8c6e 0xb6c34a82b9003e 0x11a411e86cf14aa 0xfac3e287e30ff2)))))))) (q (q (q (q (q (q (q (w 0x26460a4851d0a3e 0x1b3c77d8f811e69 0xf64234823d0006 0x52428f851d07d6) (w 0x162c001899112f2 0x1e9c11e82d11032 0x25dc4c889fa9033 0x11342c588191d3e)) (q (w 0x11ba2c5c23d0006 0x1b3c2268ab70f0a 0x22e23c2c58b047a 0x1afc7ca48198ed6) (w 0x25de63c85f50c26 0x3c4407f8f7f1919 0x36240208469089a 0x124411e81490082))) (q (q (w 0x162c55b844d0d9e 0x264618788b892f3 0x27f63df87d906c9 0x229c3c289791321) (w 0x162c1778ab68f0b 0x113423686cf1946 0xc43f823d0f0a 0x1a742dc83c485df)) (q (w 0xbdc3de87330fea 0x147c247823905f2 0xfac00f89da8473 0x39c2c5c46f05b2) (w 0x147c11c8497020e 0xadc00186cf0a3a 0x8f40a4844d00c2 0x3624573478585de)))) (q (q (q (w 0x1840978785156e 0x1e16177823d089a 0x125c08381970b15 0x1b3c28e851f0472) (w 0xadc16881490006 0x8f4177844d00c2 0x2adc6c48cc68007 0x1843c280031df2)) (q (w 0x27ec177823d089a 0xe8a001c23d089a 0x2a5c2e74061985e 0x16a46968032820f) (w 0x246c1c784908293 0x28aa11cc6d5089a 0x191c2e7423d838e 0xe3e29a880c85df))) (q (q (w 0x264c39083f70aed 0x162e37d875d0a6e 0xa643c2c64d0d05 0x148a3dec9e10e3e) (w 0x1d9c63c491b8a22 0x184c2fa85a692f3 0x276e1fc83b89323 0x27ee2d58db30b4d)) (q (w 0x349a515c77d1cc1 0x29d64c9872107ee 0x16ac2d3802f1b65 0x2a661de8cb094ef) (w 0x19a2573c6051cfd 0x1ef2205c66d0816 0x1b7c6f347bd886e 0xd7c4b44b1b8c9e))))) (q (q (q (q (w 0x2d1614089be92d3 0x1d625a7c62d0565 0x16aa5a8c17d1b26 0x3aa25adc69f0d56) (w 0x13944cc4b8d86ae 0x115c3064b9389ee 0x2e5678f855088af 0xc1a4e8c18f13a1)) (q (w 0x10f42bd4b9d8706 0x2f1e1e08e069787 0x11ba5a7c3bd169d 0x2f2616c8c8d003e) (w 0x3d225f1c7831e0d 0x1134237846d0756 0x9ee1ab827a8757 0x1afc4bc86b11321))) (q (q (w 0x2fee310898497cf 0x10dc60bc43d07c1 0x327e00b82da98eb 0x3612651c28b1c81) (w 0x2c4c3f68fb50a02 0x6d42d747ed8df6 0x3316674891e8b5f 0x10845894cc78ea6)) (q (w 0x2852693c6fb0ea2 0x2d9c4d64a158322 0x2c5414d82a50dfe 0x6446924b678746) (w 0x27845fd8ae88323 0x247a5fdcb130712 0xd346f54d2d8c36 0x169c0188d7b0772)))) (q (q (q (w 0x1afc30985ef0b4a 0x3f142d540318b06 0x19fa697c6bf0b4a 0x31ec3218dad1a5a) (w 0x7446f583b89a5b 0x21fc018883c9ae3 0x22142f588f48063 0x342635f8d089af7)) (q (w 0xb4400184650061 0x320655f8c809afb 0x35f46c4cae110fd 0x3b342d54d7d8006) (w 0x35f26cdc9a7074a 0x35f646988670636 0x368e44785ed121d 0x173a641c6511905))) (q (q (w 0x30bc4cf4db38ca2 0x184c559834515aa 0x17644b085ed120e 0x17ac44d499f8df6) (w 0x21e23d1c3170f46 0x22526dfc89b0bd6 0x184c2d385a51ae2 0x219c3d186bf0b06)) (q (w 0x35f400185d908ca 0x217c2f688728f47 0x227c2f688789ae3 0x1e8c6b883171bf7) (w 0x19fa3d1cd7d0006 0x2b543098c2f0c8e 0xd141a58dbf1bf6 0x35f400185d90f46)))))) (q (q (q (q (q (w 0x260c18d88608f47 0x234c3d182031afa 0x176469688d88f47 0x242c4cf88889307) (w 0x3940208eb2933f 0x27ac55b8551015a 0x13bc28c844d08da 0x368c3b588f91a5b)) (q (w 0x22126b8c7690ebe 0x17b46b84d2d9a5a 0x1d7c6d1876b1a5a 0x17b44834d2d8ed2) (w 0x34b40014d719112 0x294c4304d2d8f46 0xc543d1876b10da 0x1e8e696831b1a5a))) (q (q (w 0xc2f2807f10cd 0x1ac44fa47a38f46 0x184c4cb8ab309ba 0x247c64149f58d7e) (w 0x1ce2529cad5069a 0x27ac1d484df0f66 0x2f24646846d0d2a 0xea6367844d134e)) (q (w 0x80c469803115c1 0x119416880318bca 0x3d8c44a44df8006 0xdb403047b389be) (w 0x160c6d58bf70346 0x1764469883d15c2 0x1ecc28c88cf0bca 0x18600184df112a)))) (q (q (q (w 0x240436f8cc51625 0x1844cf8983121e 0x17ac10187b30a22 0x18600185e50bda) (w 0xc226fc1031e19 0xc23280610696 0x18630c83e08063 0xf823d9c30f114d)) (q (w 0xc5443f4983886e 0x3fc0088c8a933f 0x2adc69783eb0206 0x160c4d383a508da) (w 0x21e44438d7101c2 0x4600185d9089a 0xc821f5c4f908d9 0x1e3c3d94c83812e))) (q (q (w 0x1e8c018887f01b6 0x3c8407f83a88063 0x23e44088519156e 0x17ac2f685e51bf6) (w 0x3236001812f0406 0x161c2f085190021 0xc640888b110a 0xc3c60f4011991a)) (q (w 0x4bc2f388110f1e 0x14643da48118006 0x1e3e097878f1df2 0x16cc1d486f91159) (w 0xef45e486950e72 0x2adc248810301fe 0xea63678003089a 0x22541d48519119d))))) (q (q (q (q (w 0x32343c780110f82 0x1c2464680111022 0xc43b587690f46 0x3be41848c1e8023) (w 0xc2f688f90a32 0x24042f088fe8753 0x441d4899e8b67 0x1dac3b487a30e12)) (q (w 0x1d7c46c40118062 0x154a008c0110062 0x94c786403189ba 0x1be65fb8c2e8753) (w 0x1a2a3c7c64507c1 0x7bc6d9468b8c36 0x22e23d1c6df045e 0x385c66840118022))) (q (q (w 0x1f061c0822e8f6b 0x204630d82410cfd 0x19fa4cfc29f14f9 0x177c5ff4ab784c2) (w 0x2ffe326867c9793 0x169a55bc26d156d 0x2d3a11fce91047e 0xe044b54c1f83ae)) (q (w 0x1bfc59e822e92d7 0x17bc64a4c8d8d62 0x34b632b8a36992b 0x2ac0518265055d) (w 0x17c0c7813a9a5f 0x35f62888bd49ae3 0x3a426d1ce1717a9 0xb526d9c7210d62)))) (q (q (q (w 0x16bc16a4dbf9042 0x38061f48b489bf7 0x2662703c0590271 0xfdc4c94e098572) (w 0x34b66938d2c9c1f 0x3d2a709c33306a1 0x383c3904e1d9a4e 0x2e760fb8b9c9c1f)) (q (w 0x3b1a717c2470b59 0x6c416a4e5d8c62 0x2e763738b9c9cc7 0x31606284d708c5) (w 0x27ce16489f30682 0x39da73ec3cb0ba5 0x9ce047808b04e6 0x295a5bbc02b16ed))) (q (q (w 0x12b47524a57895e 0xbee3ae82fa9cef 0x374a6eac7611ba9 0x1b747064dd38ece) (w 0x39fe36584c89c1b 0x2d4a665c1a11995 0x1afc4c84b538dba 0x34fe36b8d3e9323)) (q (w 0x131259ec6e71679 0x8dc23344c58a86 0x39ee2f28e7a88cf 0x39c2733c6e31ccd) (w 0x1b4c28d4e718db6 0x25463ad89508a37 0x3a8a5b4c6dd16d1 0x1b7478c4e958dae))))))) (q (q (q (q (q (q (w 0x236006808c9d37 0x9ca74fc6d31e2d 0x78c6f8427384d6 0x37c636e8e8c83c7) (w 0x24d23dec7670f79 0x1cd439749358d96 0x1b6636c8f2e8e5f 0x323a39ac4091dc1)) (q (w 0x1b746c74c8f8daa 0x382e5858e0a9b1f 0x232746c03b1ed9 0x1b6c0f1408d87be) (w 0x1cd636a873483c7 0x3a965898fb51b09 0xe24754c381181d 0x14dc5fd4ead8df6))) (q (q (w 0x104c2e64eb390da 0xbec6fe8d669d87 0x3b861aa8e789d8f 0x29d637e850114e9) (w 0x3b9e35486b5060d 0x1602418c8310c79 0x3aa46d64eed8a6e 0x3bee3ad86fb1ef2)) (q (w 0xd025c0cb811309 0x178c1074341829e 0x285e50b86409e17 0x3c463be8e610aa9) (w 0x51278bc2691af1 0x36c42f4f1980d2 0x3c8e6f881389e3f 0x2222794c83d10fd)))) (q (q (q (w 0x25864b088870bba 0x3cbe44285e511ed 0x3cce2f085e51115 0x1a2279acf290005) (w 0x27ac79dce95183e 0x1afc6b64f3d8a32 0xfcc1dc4d6d8c26 0x17640738d9a9e83)) (q (w 0x1aa41774d9b8006 0x137455b8c791e8f 0xe944fa846b13c2 0x184c35f85830b4a) (w 0x3d3e7d988ce9e93 0x11342c185a5074a 0x184c35f80030bb2 0x3d460018ddd1e6a))) (q (q (w 0x3a42787c35d1e1d 0x91e2c18c95048e 0x184c35f85d91bba 0x3a447a48ddc9d23) (w 0x3cd47a8876713ea 0x362400185d9089a 0x1a2c4d949f58006 0x1e8a345c75b1b5a)) (q (w 0x242a748cc4b1402 0xb6a79ac9050bba 0x262c47b458f8b1e 0xc1c1aa86889317) (w 0x174c15986b90c5a 0x27ac24a83bd01f6 0x269a7a4c5190dce 0x225407380030b1e))))) (q (q (q (q (w 0x1774469458f91a2 0x9dc50786869ea3 0x6bc3f94f57872e 0x113423783a505b6) (w 0x22542c780e713ea 0x3d8634588d88b1f 0x31c421084d307c1 0x2df43ad8bcd12a2)) (q (w 0x3d842c28f351bee 0x38b24a8c6c30586 0x32c409c85171be2 0x37c0c98ef9020a) (w 0x163a7b0c44d019e 0x322a7b1c8d91df6 0xec7b083e50bba 0x41465881390ab6))) (q (q (w 0x7400180cf0326 0x3d96226846d08d6 0x3dae43785dd10e1 0x38e42778f650632) (w 0xc4a88f631316 0x25462c789f50022 0x444a88cc1119d 0x3a3420383aa92a3)) (q (w 0x13ac09d89eb0ab2 0x269c09a855501fe 0xeae28c844d0326 0x27844d38cef0215) (w 0xe9418c86ab1ada 0x7244c886b10fe6 0x27d44a8858f089a 0x269c66080ae8217)))) (q (q (q (w 0x7243f983a50216 0x27d400889510632 0xc2c2c740af8b1e 0x2db4117410b93ea) (w 0x23423f9c6c313c2 0x2a6445349519ea2 0x176411686471ca2 0x42c4fa80030fe6)) (q (w 0x113423684dd1bf2 0x219c05787670b1e 0x24aa4c5c86701b6 0x42c71c8011030a) (w 0x36c001898b1ed6 0xc64001898b1ed6 0xf82085c58f13ea 0x14243588ab30f7a))) (q (q (w 0x7245f389910a02 0x163c05787670216 0x2be42d940af93ea 0x1ac435187248217) (w 0x2bc70d80028b1f 0x227c2f0889c8b67 0x1ef618989f48d47 0x1afc2c18d9b1129)) (q (w 0x3b343cc498b8b66 0x27d435f89a7074a 0x22543de81970b66 0x1ef605788d48f33) (w 0x1ef44c8c5e111a5 0x1e6600187990f7b 0x262c3518cdb1229 0x1e663cc80af0006)))))) (q (q (q (q (q (w 0x16cc3cc8ef51009 0xc3de898b93ea 0xe942268f4e934f 0x16cc3cc89f5100a) (w 0x37c36c8bee9533 0x21cc4898f65019e 0x244e22688f9120e 0x178447b8f6110e1)) (q (w 0x245418c80031226 0x444d3830b1532 0x27d43cc80af0006 0x244e185860a815f) (w 0x11aa4d3c0db1315 0xe9422680111e1e 0x1e644c58913100a 0x3aca008c9f50b66))) (q (q (w 0x1afc43b875d0dbe 0x2bc4d380110a92 0x27d418c85b30f32 0x4600187bd0f32) (w 0xb62057c99111a9 0x3fc09a42d98576 0x1e6608181348b67 0x3dbc16d81bd107d)) (q (w 0x365c25f84908f7b 0x12523fac7f50ff2 0x1fe43fa84bf0206 0xe40f544bf8852) (w 0x244e37e872083d7 0xf824c5c4390ae5 0x349a4c8c5030a16 0x146410449a786ea)))) (q (q (q (w 0x146479342098a22 0x62c42349f58a22 0x2be63cb87c69533 0x1a12529ca5312ad) (w 0xa6c4d64b6d8c8e 0x3ce44734be78746 0x35f44874bef91c6 0xe5c10582da9983)) (q (w 0x1bec499893a8417 0xe2c19249338d82 0x27d64fa855499df 0x144428c809711b1) (w 0x23624fac9f50aaa 0x2fbc6b6c6c114a6 0x2f9c53e8ad497df 0x1b041b982ad033e))) (q (q (w 0x109c46588d510a2 0x1545f785190ab2 0x29f600881910276 0x114c5f7c787163d) (w 0x10a471684911b2f 0x365c4f54d9b8ab2 0x14642ac84291c5a 0x365c6b688ca9b2f)) (q (w 0x4ec09a805d01fe 0x16c40088a7d1e42 0x33bc4fa84dd1172 0xea456a49f590fe) (w 0x61c4fa83208753 0x29f604383e093eb 0x33be44f882d1201 0x14643cd842d1e21))))) (q (q (q (q (w 0x366a6b6c5550ab6 0x366e367877d1cc2 0x14641ec8dc70ab1 0x1e6c27184f30f0e) (w 0x13cc6cd4e518d9e 0x17407f8d6d1ca2 0x1c24790813b026a 0x365a6b6c38b0b62)) (q (w 0x4ec09a8037193e 0x21e4445888f0b66 0xc943b4875f1ada 0x2c7a4fac9f50b62) (w 0x2e562a88b9508a6 0x38b26b6c2b5060d 0x61c4fa4d97881e 0x1444615893293eb))) (q (q (w 0x1bec6d68cd11366 0x24842078eae9b37 0x1254249897f08a6 0x1b3c28c809d1c6e) (w 0xdac0fb8d6c9ca3 0x1b9c1a68ad505ae 0x35b60fb822e86d7 0x3abe2fe865f1eb1)) (q (w 0x219a759cb5f18d5 0x9e459b49f593ea 0x1d9c3ad88fc966f 0x4ec10588b89d9b) (w 0x20b2105c89510fe 0x3bd62fe882d8bd6 0x22e2194c1b50651 0x125a105c20b030a)))) (q (q (q (w 0x1a6c15d89371e8a 0x3c46043817c9e1f 0x444654f278a6a 0x187c1d885ac9e8b) (w 0x7dc7734f4f8d82 0x26b61d18725135a 0x26b24fac9f5119d 0x1b0407d837306d6)) (q (w 0x2f9a1b5c76b0a0e 0x26b63b585070d82 0x4dc02e8f0f05ad 0x3c8436785b106d6) (w 0x8cc336436b912a 0xdac43f4f598476 0x82c7a289f50346 0x8ba105c8670642))) (q (q (w 0x3adc1c9426384c6 0xad41b5c1851b42 0xa2c78349f585ae 0x3d8623385949d6f) (w 0x3d8e2c181cb147d 0x18b415989291465 0x1a4c490873906aa 0x28ce37385191e92)) (q (w 0x2c227a4c6b11b09 0xd546c28f49020e 0x2c261e583e0820f 0x27d27a4c35f0f79) (w 0x3d96373820b03e2 0x3ade1c98eb7072d 0xc3c45c8f651129 0x142c70b420b8416))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c5298b8b1ecb 0x3a927b6c8b716ca 0x1bec36f875d0a6e 0x82e10588a69d4b) (w 0x219a7b6c6c11ed9 0xae416b420b8416 0x18b47428b689ee3 0x4146878105126a)) (q (w 0x35cc60f897e9a1f 0x29cc44a4c1f940e 0x211416d420b8416 0x14640828c1e908b) (w 0x14644908f3c983f 0xbe402184929d0b 0x111279ec6dd0212 0x3dde1f98413087e))) (q (q (w 0xf827bdc4170bad 0x12fc75b4f7f8762 0x1b540f88a32897f 0x38dc36a84be9467) (w 0x33d42ac85190326 0x82a25fc1930a32 0x365a67ac89501b2 0x4e4249897f00b2)) (q (w 0x381e0818e069b2f 0x25fc2078453175d 0x1b542498a15092a 0xd747424f818a32) (w 0x6dc0d88d8e9d0b 0x271e36a89c69b1f 0x3dfa6c7c2b71b1d 0x18b45224f838c9e)))) (q (q (q (w 0x31047b28d849f13 0x1bec3ad8dad19a2 0xcd41a84c418dbe 0xac01380a29ecb) (w 0x8642e64f958776 0x114c24a42198bae 0x33d44334fa18a3a 0x2e1c10281e89f47)) (q (w 0x1dec3dc839105aa 0x7a64f7835d056e 0x263a5c3c4551d31 0x2d3c4f5498f8302) (w 0x273c490868903ae 0x27b25a7c35d0a32 0x352a74cc36303b2 0x109c7e44fa9851e))) (q (q (w 0x3eae390857b0bfa 0x23547d6c28f10fd 0x7ec18383550722 0xb5c15a800f0236) (w 0x3ac07883130dce 0x212208dcfa30192 0x222a149c28f0526 0x69c1cb8293158a)) (q (w 0x3443c141a78302 0xd547d683909f5f 0x1b9c00781fb060e 0x5127d8c45d0d76) (w 0x23520d3c027034e 0x45c18981a71f62 0x46c6768c771f46 0x233c7d1801112da))))) (q (q (q (q (w 0x69e18888b88237 0x225408d8fb19f46 0x20604080a28237 0x324051ca73114d) (w 0x12cc03689669f67 0x3c033896680db 0x12cc676845d00da 0x46c18e8fb31f46)) (q (w 0xc6c45c406d8716 0x2827d9cfa312cf 0xe745bb84450106 0x1c947198d6915aa) (w 0x34ec1f086fd08b6 0xc743b5857b1b8a 0x50409f800f1f66 0x3ac25985070d82))) (q (q (w 0x1b408d8fa301e2 0x514013800e80db 0x12cc676845d18ee 0x12143b5831c8107) (w 0x19c02385fb0b3e 0x31dc28381450106 0x12cc67686b70d5a 0x46c7d1806d033a)) (q (w 0x3c44a24067912a 0x86418e406d81d6 0x15cc1f983e1082e 0x125424b8511077a) (w 0x141c0ce838b0d9e 0x112c3568c7701f6 0x1b4676845b0d6e 0xf82041cfa30966)))) (q (q (q (w 0x46c04140eb882e 0x75c7bd408380ce 0xfcc15b82f907c2 0xef468c8573114a) (w 0x3ec24a84970a22 0x1ab463b8507033a 0x33b422d86b70896 0x1b3c041806d0966)) (q (w 0x22540338fa30236 0x1b60848b8880cf 0xbdc39e848b0e5d 0x1e0c1b086f50a4a) (w 0x20e15b806d0b5e 0x233a08dc01112d9 0x1f8460b406780ce 0x141c09fc57b1b8a))) (q (q (w 0x6740a0c7670966 0xe767d180670433 0x122e0db8a711605 0x20ec2cfc0c91609) (w 0x3e8a397c6c11ee6 0x299416d411b8236 0x35ec4a2c1b71076 0x2e42532c88511ea)) (q (w 0x6bc39482db0d66 0x184c2f78c95048e 0x3c3a123c6c114ca 0xaec00e8b5f18d6) (w 0x2c0c41d82db0d36 0x221447a8d7b036e 0x8fc761868094cb 0x29942c186130bde)))))) (q (q (q (q (q (w 0x140c28583e10c8a 0x16c4189811b048e 0x1b9c17486c1025e 0x1f24587411b9f46) (w 0xb5400d81e8847f 0x2d4c08482b714e6 0x22b42d8835d1a7e 0x184c64a41e98236)) (q (w 0xb5458181af11ea 0x7a445f831b110a 0x3e8c08d88ad056e 0x1b3c1ce88fd0d82) (w 0x8647d1411b80ce 0x19e033811b1132 0x325208dc3bb1ad1 0x19c7a241e98d7e))) (q (q (w 0x29961a68db2848f 0x37924d3c6e3134d 0xaec5e74a7181c6 0x187c6774b0f85b6) (w 0x3ccc285893b0bfa 0x22cc1878da31116 0x36416889071e02 0x2e2643988c5030e)) (q (w 0x255a5c8c2b71bd1 0x192456a83e10a06 0x1d52635c6c10c96 0x30f41bd8c6b1c2e) (w 0x35ee28183e098d7 0x24cc392814f06a1 0xf84356850309b6 0x385c3608ce70ea6)))) (q (q (q (w 0x22e2761c6fb187a 0xc3c45b4f0f98d6 0x21dc0c38f011ef7 0x36426f4fb38636) (w 0x217421d868289bf 0x36426f81349f6b 0x2d945f8885c89bf 0x3ede06c8f010322)) (q (w 0x1be44824fb9830e 0xd5424783a31592 0xadc0ef8e7905f2 0x21dc0cd8311116e) (w 0x3ede447890b1f6e 0x2e427dec1871255 0x61c26f4fbf820a 0x20e27e0cad504a6))) (q (q (w 0x1a5c557459f8b3e 0x30342ab4aaf8896 0x3f0c31687eb0eaa 0x6e42c98e9b088e) (w 0x177436781df138a 0x60444581b98afe 0x161c3138e57062a 0x17f44b184dd0022)) (q (w 0x219a2abc6df120e 0x3ec08288030336 0x222c79981df1c8e 0x155c4808ce9062a) (w 0x1d5436f862d120e 0x368c2a28d271166 0x2e6c281850b07c2 0x31ac44f834b12c6))))) (q (q (q (q (w 0x155e36786c106f6 0x16b250ac1051429 0x236223cc1cd08f2 0xe046734ce98aae) (w 0x11fa7e1cc0f07c2 0x247c4ce4fc5896e 0x116c35e499d869a 0x186c12086829f8f)) (q (w 0x21527e6c4151f93 0xe246c24fcf8862 0x313423d4fd18df6 0x3f563588ab29fa7) (w 0x31e44bb86fd1efd 0x264c1fd847c92ef 0x3f5e37d86c11276 0x3c3606c8f211e19))) (q (q (w 0x31ca7ecc1a90281 0x2c0c359869909ce 0x6dc28386c10e5e 0x2b541298f0c89cf) (w 0x3f6e27388d09e1b 0xe7c09f4fdd907a 0x3242a9413f8a0e 0x1a0a2a9c6c10906)) (q (w 0x10dc4068fdf8842 0x16b401684829fc3 0x3f8e0d18fe0805b 0xe867f183a1071d) (w 0xd1456a8c2f0f09 0xb41d08f7e8f0b 0x30be61e8da28743 0x1b8c6388fcd13b1)))) (q (q (q (w 0x14a46684fcd8c92 0x3f966b388d89fc7 0x15142914fe78a0e 0xf840d1838e9fd3) (w 0x120a7f5c9a30dfa 0x1acc3608b3f03aa 0x17c59c41d59346 0x41409a81370302)) (q (w 0x1b0458283709673 0xdc64d186b30696 0xd2c65586191fd5 0x141c7764b058a0e) (w 0xdec6734feb91b2 0xadc254886c9fdb 0x30bc45688991fdf 0x112c6d289309fe3))) (q (q (w 0x121c09a80c91f8a 0x31c445681050d9e 0x3fc43f9864b030a 0x22fc43686c11266) (w 0x36449588ac9fe3 0x22fc0c28899185e 0x23dc20a8cd0985f 0x87410d89c50d0a)) (q (w 0xb142fe82e7035e 0x3fa44f08c0f130a 0x61437d81350192 0x2df463888ad020a) (w 0x26444bb421b8c92 0x312c6a4822e843b 0x184c35886ff047a 0x352456a4ff38bea))))))) (q (q (q (q (q (q (w 0xde466b4d498556 0x3fde06c88669feb 0x1863f080610909 0xd4422d83351a65) (w 0x30f44c4893307c2 0x182242c5070d82 0x18628384b301e6 0x1d527fccfd10ea9)) (q (w 0x192449985331c26 0x236428386c11312 0x3fec77688d89ff7 0x32e408d4eed8a0e) (w 0xd4208dc5070d82 0x31cc39283350c36 0x1b0437e845b09b6 0x3fcc4bb4ffb8a0e))) (q (q (w 0x3ff63168ce49fe7 0x248e25981a91245 0x141c25980f31fad 0x12cc7a58d189faf) (w 0x34666b5861f0a0e 0x346440085291905 0x320e6b5850712c6 0x116c6998cc91ec9)) (q (w 0x34ce36085071312 0x15ec53a8d3b07c1 0x141c36084b30352 0x3d2e06c8f7294eb) (w 0x2ce44594f659202 0xd2c1b883090192 0x24044398f65113e 0x320428387091116)))) (q (q (q (w 0x12cc0d48dc49673 0x2b5432a8ff49ecb 0x3fd636085071312 0x34d44988cc91c25) (w 0x14cc2598571082e 0x2fe05f817c9fff 0x194c0fc83cb0bad 0x248c68c8e0ea003)) (q (w 0x248e37d85070d82 0x29cc74d80d1179d 0x2f3e2bf85930022 0x34664b18ceb1129) (w 0x1fac1d650038a0e 0xaec0de85930db2 0xb6c5ab86990d36 0x22c400880d905ae))) (q (q (w 0x17f43968a53061e 0x141c4c983e31ad6 0x219c80186c10df6 0x258c801830f1122) (w 0x42a1d6c8670a0e 0x141c36083ad14a6 0x25c68c88a6875b 0xeb4400852910ce)) (q (w 0xeb62838d6b1246 0x1ab42258da51625 0x29cc1aa80c90906 0x41436786c11cd6) (w 0x384c32b87548db3 0x3d9453a49239cb6 0x99c2e74a758a0e 0x343423f4d198746))))) (q (q (q (q (w 0x1acc08d4da58d82 0x4fc65587250c32 0x15ea09fc5070d82 0x1c94707839f873e) (w 0x34ec1cf8dea9c1f 0x383c359811b08f6 0x4fe28386c1027e 0xe7e5628ddf0429)) (q (w 0x3dfc4008d391ad1 0x34b269cc5070d82 0x26244998e131cb6 0x2c6a696c5070d82) (w 0x37e43f94b1b8a66 0x2c3e5878b029ad3 0x1f066738fe90f81 0x36c2707cde310fd))) (q (q (w 0x383c4684db186aa 0x27141f68b0e9fd3 0x440db8edb1b76 0x368c4574b0f90fe) (w 0x2c3e61e8fe9161e 0x1ed46d1cb031111 0x23fa7f4cc3d0df6 0x1bec15b8fe90f6a)) (q (w 0x3f344c247b5987a 0x165422d85fd07c2 0x6dc15a86991bee 0x37744448da31162) (w 0x368e61e86c10b0a 0x745908b5f0f05 0xb6c34d82b90576 0x17ac0db8b031076)))) (q (q (q (w 0x3ce443d4fcd8d9e 0x36b41aa83911f9a 0x3c3c58787b51b46 0x22bc0c68d9a9b47) (w 0x1ed46d188f511fe 0x3aa23dacf0f161e 0x18b4587c7550a46 0x21fc22388951c2e)) (q (w 0x3f0a6cdcc3d0df6 0x385c2c085230a06 0x310461e86fb113a 0x1602291c6c11b36) (w 0x339c1f085030a7a 0x148c44d8c419d5a 0x385c5874523987a 0xdfc1a04b0f8df6))) (q (q (w 0x27841f088a70592 0x2c3c3258649181e 0x148c61e88950df6 0x3f047dc43418f6a) (w 0x232445b831110ee 0x30140c88bae86ff 0x61c06c8b590ab2 0x229c45c831110ce)) (q (w 0x15fc32e837f0a32 0x27141f686cf0bba 0x148e43f8dbb036e 0xb444698fb1114d) (w 0xd0470788cf0a46 0x1a6c753452391a2 0x6347e683968f6b 0x2344467852310fe)))))) (q (q (q (q (q (w 0x232432e8ce88a47 0x303e06b8134961f 0xa7e114829f0041 0x126435980f51fa5) (w 0xd2c36089a306e2 0x366e0c3887099d3 0x12dc0c38c2b19d1 0x225445c831710ce)) (q (w 0x1464243887f0bd6 0x233c1a08523161e 0x2d643fc8edc8a47 0x33a606b8eea9857) (w 0x38dc2ac8dc71855 0x236428c809d031a 0x1b3c291834110fe 0x1e1a1a0c8d1119e))) (q (q (w 0x1e641ec8baf00b6 0x2d6406c813b0b66 0x148e28c85591c6e 0x31023ccce170b01) (w 0x33a40c84c41987a 0x8161028bd299d3 0x20c41e24da39792 0x27ac2dd825d081e)) (q (w 0x2484344868f05ea 0x1b3c6cc835d0212 0xb4c4e248318a32 0xb4e1cb87bd08ce) (w 0x30ac233c6cf1b8d 0x2eb26e3c5591c6e 0x365a5d6cb850b66 0x140008edb0206)))) (q (q (q (w 0x2eb604e8edd175a 0xd6439b820515d9 0x147c2bf83970726 0x3d9a102cbad0a3a) (w 0x17bc7db4aed98d6 0xf843c286f90d0e 0x184c3678f0f1192 0x2eb67f2850b0a06)) (q (w 0x2eb444985571145 0x19742aa855b084e 0x242a5d6cfe509ba 0x1e143c783a31dc2) (w 0x301c21d868306fe 0x23241f0818b10ba 0x140c309865d1e1e 0x2eb40c08fe50a16))) (q (q (w 0x224c63588a286ff 0x3104587437f86fe 0x37ea1bfc37f05a2 0xadc0368b8706c2) (w 0x15640c080be8f1f 0x1e142138419082a 0x184c2a98f7f1172 0x265c37e86ff0d66)) (q (w 0x31e4375873d06aa 0x2fe1bf85190d9e 0x265c587c34b1129 0x16ba05fc0bf1172) (w 0x1e3c16a806d1922 0xf823c7c2b7170e 0x2eb628585030f0a 0x1ce431686f90d05))))) (q (q (q (q (w 0x184c5d68ab30dd6 0x82603c519175b 0x5d2648c0a70496 0xaa41a88e13066a) (w 0x1e3c45281171922 0x166439c417585a2 0x2acc5fb86eb045e 0x213c043829f02ea)) (q (w 0xf840c3818b10ca 0x146430986cf180e 0x5d60c0850b0a06 0x1ac435a8479045d) (w 0xa7c4f08ab317ee 0xf840c5884f010e 0x109c0ba8bad1126 0x142c2aa85510302))) (q (q (w 0x1b0405f84dd0a06 0xdfc28c86130d9e 0x1a0a05fc34110fe 0x15641cb842704ee) (w 0x211c4a3817c82eb 0xa7e20c84150876 0x65414f8fc906a1 0x18b40ba81810326)) (q (w 0x14644a9873906aa 0x154c1db8f7f11b2 0x359c1c586cf05a2 0x1bfc37586b30c26) (w 0xa7e4cb8c790dfa 0x1b0455c82e50905 0x9dc1468fb48553 0xaa47bf864d072e)))) (q (q (q (w 0x256c4518d69031a 0x184c2c3865d0e12 0x31e437e86b31ace 0x6340ba42e5932e) (w 0x184c36787390c5a 0xb9428c8c790dd6 0x339a0bac011053e 0x223c4c8818d174a)) (q (w 0x137c0cc8876853f 0x1924211885d1922 0xa34213868307c2 0xe5c2ad827704f2) (w 0x140c309829f031a 0xa7e0ba84dd0a16 0xa7c172c98511b1 0x32fa14fc6130d82))) (q (q (w 0x137414f837f8a32 0xd546a9429f82ea 0x19241cb839304ee 0x106630988a307c2) (w 0x1a0a21dc64d13c1 0x10ec1cb8277141e 0x1374309841907c2 0x5d414f850b0a06)) (q (w 0x184c360818d05ca 0x2fc0ba84dd06fe 0x279a05fc8cf0682 0x15542ac8c0d09c6) (w 0x164c0de87950a22 0x15fc4e28bcf180a 0x223c43c8a531112 0x44384888710fa)))))))) (q (q (q (q (q (q (w 0x17f464086cf0d82 0x5d6126862707c6 0xa7e640848b11a1 0x5d444a82e58bfa) (w 0xd0658a8c3e82eb 0xd1456a818b1092 0x212a1bfc18110fa 0xd1456a818b0682)) (q (w 0xdfc17283419126 0x100c1fb81750302 0x29a0bac24d0c4e 0xb9658a8085033e) (w 0x28341a28ad51092 0x106628c888b10fa 0x7ae10a81eb041d 0xd1456a82e51095))) (q (q (w 0xa7c44f8893141a 0x100c1fb85fd0832 0x5d428c824d0c4e 0x3c34188886e85cb) (w 0x1e3c20cc8c1115e 0xdfc1a085190916 0x100c0ba82e50302 0x17f4126862707ee)) (q (w 0x228a0bacc810d9e 0xb96482888f0e5e 0x173c2e681f9079d 0x2b5444481f98bf6) (w 0x121c445887d14fe 0x1cbc32f89008683 0x320428c8559053e 0x1e3c3978418853f)))) (q (q (q (w 0x2bbc0fc8ad486ff 0x18b41a0837f1126 0x1bac17285190e72 0x1c8435486b10d66) (w 0x1b0424381751276 0x203a0bacc810d9e 0x18bc6d141f98a22 0x2c8c0ba43419586)) (q (w 0x6940104175817e 0x109c1fbcb150112 0xf6c50685591092 0x104c2fd85cc8833) (w 0x10ee58a80890042 0x10640c0818b1092 0xd3456a88891f46 0xf6c445887d14fe))) (q (q (w 0xfdc42544198a32 0x10c41a68ad51f46 0x227c4498aef084e 0x18b420c829f0ab2) (w 0xb9428c86cf0e72 0x1bac37f86fb0d66 0xf6c4c986a90d62 0x212a14fcc810d82)) (q (w 0xd3456a818b0876 0x6041bf889315de 0x1ce43168419053e 0x320436782e50a32) (w 0x1bac35986b10d52 0xf6c4c986fb0dfe 0x2fc0ba8b230d82 0xde432a8ce482eb))))) (q (q (q (q (w 0x2c540448020853f 0x62c213884905cb 0x292c2aa85510302 0xd141a68ad5053e) (w 0x1374243887d1322 0x19543aa43798a16 0xd3456a891f06ff 0xae41298e2887ef)) (q (w 0x6dc5818ad50d32 0xfdc48288a3121e 0xadc7b3441987c2 0x230444988c91606) (w 0x146428b85130832 0x15141fb44198a22 0x24dc0718eb28877 0xb6c34d82b70576))) (q (q (w 0x3f0423cc1b71606 0xf8421d89051146 0x61c23c45538d9e 0x3aca23cc8c11126) (w 0xaec49b8131003a 0x6dc58182db0d36 0x2b522ccc78f1076 0xb961a6834505ca)) (q (w 0x109c44f84311096 0x24041728fce8f2b 0x154c1f087950b32 0x15440c0842708f2) (w 0x106636784190aaa 0x11e632a8e17101d 0x142c1bc8b230831 0x32040ba84dd0a06)))) (q (q (q (w 0x6045c74175817e 0x6960d28be68833 0x3dca2a9c3990151 0x15322cfc6c10b3e) (w 0x32418488b71f7a 0x1acc2cf88a306e2 0x126439289050bfa 0x395a1b8c6c112ae)) (q (w 0x2614313854d86f6 0x155446c81810d82 0x2d7c06887868cab 0x2f141f2869707b2) (w 0x6dc41688390b2a 0x1e5628985170d9e 0xc841bd819b0745 0x25c3138245101f))) (q (q (w 0x21e62888839930a 0x8545b380550aa5 0x21743328087033e 0x228c0db84310f2a) (w 0x21e4482890f07c2 0x2d922a9cc81084e 0x62c42e8b671bc6 0x60441c89051146)) (q (w 0x195428885530ab6 0x142c28184dd0d82 0x154e640887f06e2 0xc5c32ac18710cd) (w 0x20e626e85550f2b 0x32409a8105114d 0x25c5c586af05ce 0x1b044c286270492)))))) (q (q (q (q (q (w 0x21e6288837b0a16 0x219c43c81810a99 0x1b044c28627062e 0xdc42a988390a16) (w 0x1df22a6cc8110fe 0x2d4c51a8fbd01ae 0x10b41aa8b651cc2 0x21742ad819f16ce)) (q (w 0xc5c4338c85030e 0x1374360854d121e 0x21fc1b885531072 0x2dbc42743719902) (w 0x15440c0818b084e 0x342c432454d8aaa 0x29c052819900aa 0x109c218884f010e))) (q (q (w 0x1abc4ec45538ab6 0x199c079862d05ce 0x154c0c3854f10ce 0x224c2a685111ece) (w 0x140c12283e10916 0x189c124824f09ba 0x261439285fd07fe 0x230446288c90df6)) (q (w 0x21fc64086c106e2 0x21540d28fa286e3 0x240453f8a0d11fe 0x153639286eb0a32) (w 0x28347d181a51095 0x15342cf889f15de 0x1ce435984990bfa 0x1b3c640873d06aa)))) (q (q (q (w 0x1b0439286eb0a32 0x33bc53f88fe8a9b 0x50c1058aef0b3e 0x37ac241847b0192) (w 0x15340c08e570c4e 0x1b3c39e873906aa 0x12642fe85191902 0x1b0439286eb0d66)) (q (w 0x21cc50688468287 0x644082884c8417 0x82e28c820b026a 0x82c2a6c19f17cd) (w 0x1b047e2420b8612 0xf6c2a3817a8aa7 0xe8c117862704ca 0x82c0a881811cae))) (q (q (w 0xd542a980c901da 0x1bf40a183170e7a 0x1c9435986eb0dfe 0x1b3c36084870932) (w 0xdc428c872d10fe 0x189a0a1c0bf02ea 0x14642cc42659cae 0x2d9c42545478d9e)) (q (w 0x3f3a2ccc89f0862 0x16642a3890116ce 0x323c44f45478302 0x16542c981b707ca) (w 0x10b464745999242 0x189c11885991202 0x1bac34887230bfa 0x146439e89b91242))))) (q (q (q (q (w 0x18bc0c388728b33 0x151a2cfcfa31b36 0x15542a8859906aa 0x2a622a3c5190d9e) (w 0x29f40534599830e 0x1cf43758723049e 0x2d9c1aa839906da 0x60421383170b32)) (q (w 0x142c2a385550aa2 0x1b040a184dd0a06 0x146443f8c810d9e 0x22e405f817506e2) (w 0x24047e6889e8287 0xe5c43f8175851e 0x29c0b58d6086e3 0x31c45ea808517ca))) (q (q (w 0x100c13d887b0586 0x24ec27189930ff2 0xa2c14984290df6 0x1b04445888f13c2) (w 0x5ae213834f04ee 0xe661cb828f11a9 0x15542ac8e3702d6 0x50c1b883970726)) (q (w 0xf8c5c6416b817e 0x1bec5ea899310f6 0x151e445888f0516 0x17f43168da3120d) (w 0x278449d87551ef2 0x151c1478901121e 0x5ac28885170a26 0xe5c1c9835506e2)))) (q (q (w 0x63405f81430d82 0xd5c43d416b8286 0xa2c2168bd51332 0xdc612b888b111e) (w 0x243c1f0837f13c1 0x144c1b8828f02ea 0x156c1aa85110a2e 0x6341cb83930aaa)) (w 0x5ac26e85030a16 0xb5c0bf0286 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(3,220453289377796),(8,16979255381),(9,144129483069267973),(16,62871669684270893737582734),(18,8560320698775009042565),(22,332154806985943009991273135773549839351976),(24,633901773564567401644704571412),(30,8412530502476195242009),(34,67103352950413652806238343),(35,9076843046387410083975),(36,117661570228361),(38,126457663250575),(43,144128933447737351),(48,633901773564549396599628275865),(51,76776124638478873618284631),(54,4353823444802960957447),(57,92369178460297),(58,1080969475564830864),(63,12953264168),(64,7674566190327542120583),(65,172883050800934466465181422870111929384964),(70,999912927468396679),(72,549707644132965457773498335366),(73,117110136283270),(75,1148557008100139191),(78,69825297129531),(79,4353872999242873102374),(81,12214247444),(87,16108011625),(88,348491185207636623302928506920389236228246),(89,106106496385048),(90,414377896640176147),(95,77380587593328234008477783),(97,100067639189659),(98,117661972979867),(117,131406270963916),(131,191585146768107881388116116961636677443740715203944566),(133,131956832239721),(135,1157565308946219072),(136,549711270910478344856752283790),(138,5963320608758734235036160794886167),(141,76472970819351584565772492),(159,77380587534781988810170561),(160,9335137992516583030937),(161,5192923325111742849687566240374848),(164,5111761501465224958596606862622853),(172,968378385771675814),(181,42540427879315397424735157268605837399),(200,436871705521192977),(203,98966247743509),(210,5192923329947298464133601450729617),(211,12282175552),(220,23386869800939804872904114107892612929811869147168),(224,14315123785353289572356),(234,42540427891693588891787366936845025428),(241,468430989786751023),(244,9335137998565105508516),(245,727940178934492593807220351012),(247,1040433780048076967),(252,1153061708312731743),(258,21103604058730495935831861704725364761),(260,626452065303857769845063417908),(261,12857055422163680010240060093653722127341314495409167532294164),(268,1139543211977121945),(269,191585238111957491811828058299113717161400205195091993),(270,77380587593330982787858601),(274,2089311044680134223620899460161575),(275,175375997321260),(284,38386973864500975383027733),(286,9335097462319832473769),(287,33854018585804027250196524),(289,66800826099900788803485832),(291,9372085527155850346583),(305,105015844151468),(306,633897844408075202315341512864),(307,1144046262788145329),(311,67102983767830900373586054),(313,9076838540038198648975),(317,1819489987813892140),(322,508942495712141344),(324,2271852729299684337512623165022254),(329,756683909819277361),(331,9445881521098123042988),(335,1153061706232504495),(340,42540427899123949468938286470893379765),(344,131956429430928),(345,1071984270166769830),(352,1085493417432424617),(361,1382798665925138372494139963085233298967101446),(364,29139474219027),(370,626460531658893266771336495249),(373,36876591371245432970076199),(374,864726316451528728),(375,74357830281905344559308966),(377,34088551759894),(381,9408979023553701355727),(386,105014636109975),(404,5963285945831363350983996258435077),(407,106113677393944),(415,9076897086833086128283),(416,4685981960860659916841),(417,106115557138606),(437,74355690216362669439655956),(438,12953575596),(444,42540427861980911443197563024274096168),(446,12819292332),(450,9445872513900345000045),(454,9445881516150320717996),(455,9335137992517053178016),(460,131945757745184),(462,76473081499814375340114007),(463,72541157635651683494469668),(464,105324998018365616394627985460791188647099473041992300602869514408),(468,76471679385047216569876486),(469,38386973832974677137629204),(470,348491518001450539732610600796712038301783),(484,74357129229057803783684231),(489,8389492787),(490,8389492821),(491,10201243669),(492,224306412503116),(499,4612235519711716900941),(501,46734747738132),(503,67102024384000181699788852),(507,77380661434346624461054141),(517,508966138500735024),(524,9445881489759759892513),(541,9445881522746383933629),(543,123709689569425),(547,495452590638030889),(548,572019281996062790),(555,33853944789819433645621292),(563,4685909891720273322016),(572,1153061706232594607),(574,990910679573102740),(578,5192928284428313607166546159337652),(581,486445941139087401),(585,51682885550102),(588,1153060608667254972),(591,14966907031),(593,999917878962077846),(596,3557179417),(605,1153061707239112815),(607,38387564196345628800327705),(608,810740845954646068),(609,52232909922324),(610,1148557009375387829),(612,572025880072536158),(623,3209972184897231781913),(627,626470505961028357578044121129),(647,5192920848324896149784143857287328),(653,572024229798355023),(657,314470623480496005793014087705),(658,572022031244574779),(678,633901773675207332047558770833),(681,626465367841832118197282865300),(683,5192928284427280445327697695662132),(704,9408979020803647176885),(708,8254824484),(709,631425893596726662734110490784),(710,38388006931716396070641746),(711,1153060608063275196),(719,5132043895349999864665508802125857),(724,1062977070777794724),(727,314454301432251563378183651334),(729,391830761445163027),(744,572025879535558743),(746,563007134804615245),(749,68725181653069),(773,819738700769837077),(775,68726725247027),(789,77078319244940828349309135),(810,10201341985),(836,69826371108926),(837,9408979020804250853545),(839,69825297104947),(849,1080990366486569012),(876,42540468506030397766556884941295493145),(889,1837538475210555468),(892,77380587593330981445533873),(898,74357940935341591244529842),(904,7423676388583081296061342224490558),(907,1148557009375387838),(915,46733204037657),(917,46732935602201),(919,626464158657740012206965563433),(922,572019280922157135),(927,9335151509363249086651),(928,9408947495606255362220),(929,77682892848727232232439986),(930,14362787959),(938,1153061708313116862),(939,113260906021007),(955,213856219611140),(956,53332018872340),(957,216055242866692),(958,218254266122244),(959,414377898519330836),(960,213858904293420),(961,222652312633348),(962,633901773564598933446817489085),(963,224851335888900),(964,7748447747163028619411),(965,885524789128048197636),(967,38387748627752069171159081),(968,468412297619251205),(970,106115019579425),(971,3318029),(972,9408979020803512828085),(973,1157494381789184064),(974,3172948079714691497988),(975,3252503),(976,2393537277658033766501095275806724),(977,77077581330138582339649705),(978,3350807),(979,11342651446),(980,247607655189279776114624053254),(981,75564874335436931207626906),(983,100615448477828),(984,3252517),(985,12953395254),(986,2048728885546756957432461002072070),(987,74357498236005667501957255),(989,3252519),(990,454892702509727750),(991,216057927548972),(992,1153061708514320556),(993,217707194990636),(994,213861052039244),(995,222105241501740),(996,224854020571180),(997,468396903785209861),(998,68725651185700),(999,2271751207637107473949635981131780),(1000,22542136057861),(1001,216060075294796),(1002,31434395847454167855718408),(1003,3187007),(1005,4612176966318283071541),(1007,3350847),(1008,9445872508950864920789),(1010,105564391800887),(1011,3252549),(1012,3318085),(1014,633902378470275654319527960798),(1016,3252551),(1017,9445872497403442348204),(1018,67294560863512778165330033480385003526),(1020,222657145061452),(1021,218259904036963),(1022,217709342736460),(1023,224307217989731),(1024,1139541013222342862),(1025,77380661375799826956157078),(1026,1040457421158785193),(1028,4989943235028163332652132758528036),(1029,3318097),(1030,76473450434700800018735264),(1031,633902376256405122607710863528),(1032,77380587593335931865112749),(1033,1148555359436914863),(1034,3318111),(1035,594282855571058041966338416809),(1036,141304224555072),(1037,4686022498755535159343),(1038,4686022498754461556768),(1039,69823350923296),(1040,96113661366432238636785710),(1042,54429382639636),(1043,56631627014151),(1044,2990417),(1046,486444288650321940),(1048,4685977451212644556855),(1049,69218973125751843936706610),(1053,468429891147571241),(1054,15301681193),(1055,1955562061586669551620),(1056,1955562061588078952454),(1057,8560329705973257527462),(1058,292763115857379348),(1161,9445872510601273245915),(1162,1080990366620786742),(1163,382835107532316694),(1164,572025880072405054),(1165,1153061708514058335),(1166,563009333223923780),(1169,42540468473846979391772521423254749356),(1170,9408812373322977894598),(1171,35667149065308140458000406),(1172,1071984270166614182),(1173,391843406298685460),(1174,572024230469492798),(1175,77380144857964065217847501),(1176,1153061708313116883),(1177,9445881522747256512685),(1178,572017629976780822),(1179,51682885394454),(1180,531458844581601302),(1181,9445881522748330311893),(1182,12148088886),(1183,9408839395470833500310),(1184,140202162692249),(1185,8523849820),(1186,66498890031568349148127273),(1187,10268893316),(1188,5570469913),(1189,119859049816219),(1190,126456656355462),(1191,1157557610485874752),(1192,15436906601),(1193,69827176415294),(1194,4353927054535982620742),(1195,9408979022452780179644),(1196,8117540287063797440665),(1198,544751650374046837663964233792),(1199,192970331111500),(1200,126459139391593),(1201,1148557007965921461),(1202,1148541614803321025),(1203,11342651456),(1204,572024230804725807),(1205,17114325164),(1206,119307280056404),(1207,508967237945262128),(1208,123709622001750),(1209,119307280056406),(1210,633901471665230462959920070780),(1211,633901773564567414846898421929),(1212,9335178533710396661980),(1213,30240126828564),(1214,1108009217821393049),(1215,572017632124526614),(1216,53332018757657),(1217,1085491219885859020),(1218,9445881522748867313852),(1219,572024229194113079),(1220,9408979022453115945148),(1221,68010268698602297288294545),(1222,69827377872958),(1223,105014165512240),(1224,139103053717710),(1225,633901773896676373164203933900),(1226,117108257234996),(1227,9445872508951536042172),(1228,3320765255823988736044),(1229,1148550412171165868),(1230,9408979023553701093565),(1231,8892267488468502978696),(1232,9335178524913699397813),(1233,9445872513898734166197),(1234,990910129817165977),(1235,9445881522746383933623),(1236,9445872513898734067886),(1237,633901773527669425848832401556),(1238,626465669814938016584607989905),(1239,9445872508950931939516),(1240,571992890495336480),(1241,140200551833772),(1242,6641553030194527731764),(1243,1013428677844189334),(1244,572022030372397118),(1245,1139534415481462938),(1246,77380587521269540660576461),(1247,4685981960860726591535),(1248,9445881507353825247385),(1249,572019281996005438),(1250,59380540940324),(1251,572008835561537558),(1252,8389607521),(1253,10805059632),(1254,11879587905),(1255,571992890495352870),(1256,62126769250321),(1257,5570469908),(1258,201766424133708),(1259,33854018585810625662386222),(1260,9445881522749001547998),(1261,121510263562372),(1262,2140029502323630850052),(1263,623995533130310267332200071364),(1264,139100905971886),(1265,347128892523393023435223972341593804652614),(1266,3691421732),(1268,4612194984565888819236),(1269,572010484829143110),(1270,531458844581601318),(1271,571992890495377446),(1272,972895727079120967),(1273,41543324348218522390642658449754120375),(1274,74355690162263947768700948),(1275,69827377856604),(1276,76473634987712128990462130),(1277,73753035317191154599231620),(1278,2361467000100808409132),(1279,8855464076159572877366),(1280,633898146676441616215547707565),(1281,9445818464106941382829),(1282,140204578291884),(1283,4685909891719534927897),(1284,68727664943149),(1285,77380144857964063807250464),(1286,508960090515308561),(1288,130300517498972),(1289,9445602263833211363488),(1290,3579060193706555678737),(1291,38085258954455229361668140),(1292,563017029335531597),(1293,382836208453320729),(1294,68725651185684),(1295,35667370430758767011749926),(1296,127004800630824),(1297,563009334029361220),(1298,8389361747),(1299,68725651447876),(1300,756695457309204614),(1301,29319956398883712532529156),(1302,30829305680793252013326340),(1303,53332622876704),(1304,68725987065881),(1305,70126220757662195010773079),(1306,247720521641435143),(1307,9445881522749001547966),(1308,1004420926618452022),(1309,9002984002601855197205),(1310,4353823453049633685526),(1311,8560320698775009263749),(1312,138004615659709),(1313,563017031214735452),(1314,1148555359906676919),(1315,238708374114467845),(1316,8389361715),(1317,9371909852130196578344),(1318,75566940623001156706558099),(1319,1148553160883421371),(1320,53332153114644),(1321,9408979022453518598337),(1322,5704687666),(1323,999917329071923353),(1324,4649007398023202455628),(1325,968391031027835033),(1326,35736879628305),(1327,6715263423303387627569),(1328,554007631661555782),(1329,67103426624814251081146510),(1330,348491185511900005666673601173578401087656),(1331,68010194893611054185111712),(1332,9002984003701568995476),(1333,4362469401),(1334,10805059646),(1335,8389607509),(1336,55528894382085),(1337,3691421716),(1338,633901773527669425848630911129),(1339,73753035317191154599231637),(1340,9445818464106941358256),(1341,4058752127208035762198),(1343,572024230469492830),(1344,68725181661204),(1345,77077544414117043620905126),(1346,74357239914028594649227462),(1347,972895730301067411),(1348,9408965501208202059959),(1349,79167588868105),(1350,139105066926284),(1351,4353927054535982620710),(1352,2761029),(1353,8523849813),(1354,5192920848324896149784143857320140),(1355,1144046262788087982),(1357,8781695141208258961583),(1358,38387748713329811161399358),(1359,77380144799411771631329440),(1360,9445746394417134698656),(1361,77380144799408473029337248),(1362,68727664943205),(1363,972894630654935133),(1364,14832099453),(1365,69827377741886),(1366,9076811516241478590614),(1367,604181237950323944081884602404),(1368,15435898921),(1369,9445872513900143747260),(1370,8892375604549394137252),(1371,9445818463007429484711),(1373,77380587521266241387331744),(1374,130303671771268),(1375,131956697014313),(1376,9408852906269715611798),(1377,572019282331623472),(1378,1080943079768596521),(1379,74357940935336641697374386),(1380,56631627399206),(1381,9335151509363249086587),(1382,9408947495607329104049),(1383,8855473062466562695209),(1384,131951059410985),(1385,1139534415213011092),(1386,139101174472878),(1387,68725181661237),(1388,9076870068535266418886),(1389,8855301925678172479529),(1390,77380661402831873436532908),(1391,3689754181594427990020),(1392,16106987561),(1393,9445881516150925017260),(1394,9261364533069014925476),(1395,37783101318059662709833774),(1396,9445881518899099713708),(1397,117108257235078),(1398,633902378470253124225553924150),(1400,508942496181723153),(1401,1080989267109158966),(1402,15301746793),(1403,1135039062794535017),(1404,147888206626860),(1405,77380144799411771899838671),(1406,9408924968811891458255),(1407,631425893449098665299034153170),(1408,4169432557562009690129),(1409,55528894382121),(1410,77380587593328783764496565),(1411,33853944789827131569438764),(1412,1040451374381850759),(1413,3136320334185749331972),(1414,508960090381459488),(1415,139101174472756),(1416,19608344260406572436115033634510094340),(1417,9445881522749001416894),(1418,106115355779217),(1419,1787959290313760772),(1420,1148550411634647238),(1421,1148557008704381135),(1422,8389353557),(1423,1837530776884428881),(1424,1819489987478298665),(1425,139100905971776),(1426,563012082607079492),(1427,9261373529272213880982),(1428,69827377897573),(1429,108312969494662),(1430,8389492833),(1431,572024230804594735),(1432,463926292258414633),(1433,3173083187703512612868),(1434,4648863265240792809516),(1435,571992889958408224),(1436,348491185430750558095227751646494930632791),(1437,1004372544080232510),(1438,8892375605650314944687),(1439,77380587498735597255950484),(1440,62126769381408),(1441,968371786755506323),(1442,4685981960860726730799),(1443,4648867771589467684908),(1444,37480722248671019093557292),(1445,572022030170726447),(1446,15089621313624238792708),(1447,574473998380409084107232305202),(1448,5172633493308612027649046307143830),(1449,47832917008403),(1450,74357461126318346468384831),(1451,9335079391288017813558),(1452,69825498669088),(1453,1112516666678870180),(1454,633893310382813301946464084120),(1456,1153061709319692478),(1457,9445881522747390746814),(1458,106115690905654),(1460,391851654649405465),(1461,9003002018100078477460),(1462,77380144830941916288123055),(1464,508960089911697440),(1465,454893802491289620),(1466,140204712845505),(1467,13221855373),(1468,3837386691973973729321),(1469,35667149065325183895003177),(1470,1148557009375109293),(1471,1153061708313116865),(1472,77380661434362020106969276),(1473,8117540287063797440645),(1474,222652782518278),(1475,531476438915145747),(1476,2854842515467882833868944441967276653288095797),(1477,9408979023552426025150),(1480,4353895502397200211990),(1481,37782363340203724858834988),(1482,67797240142749505151978916912420282374),(1483,663563669154918238998336053264),(1484,140202699604172),(1485,9408979022453853921468),(1486,1040432131183337622),(1487,972895730905170070),(1488,8389361723),(1489,9408965508355497582782),(1490,12818325536),(1491,38387232159441056772317225),(1492,3542180230654153293840),(1493,604172774547398091968487817364),(1495,4132476041012858945552),(1496,9445881516150925017278),(1497,609134207365628273693404889238),(1498,9408947493957323702462),(1499,68725651152941),(1500,37480832969667857997201457),(1501,1148550409084174481),(1502,631425591586592153365460287678),(1503,14967038078),(1504,167679415926828),(1505,77380144799410672119685280),(1507,31133160660864922755940356),(1508,486445391383175204),(1509,118209782145156),(1510,9408979020803646873781),(1512,9408979023553701462238),(1513,60480052568102),(1514,1153061709319749815),(1515,999917878962077719),(1516,12147228726),(1517,12282404928),(1518,972895723387936791),(1519,9076798001594171441302),(1520,9408979020803647135934),(1521,38385793133245025526792196),(1523,5192923329947298464133601450786961),(1524,4353679326866038972454),(1525,468400752277233669),(1526,1004420927289540672),(1527,34155733477832071730741252),(1528,9445818439365111021713),(1529,4353900032388126400519),(1530,4353900032388327940143),(1531,9445872508951535780027),(1532,9408974517205159870566),(1533,633902378470275654319393718453),(1534,382828510462550021),(1535,77380144848956864553672879),(1536,30528771529027799841030148),(1537,4095641094161963606038),(1538,35667149065323536439697440),(1540,77379185420048368298098742),(1541,53332488609824),(1542,1459212464192790532),(1543,17593863946245),(1544,68725987065888),(1545,1135029716073300092),(1546,860252403705200678),(1547,1085491219885859022),(1548,77380661380308928101482672),(1549,633902378211985201893505482950),(1550,1824027674583752780),(1551,70126220505421030774726681),(1552,1783495277937418316),(1553,27203708975691972105781252),(1554,572024230267830327),(1555,122610177990860),(1556,14967038156),(1557,314466089307646629390254940192),(1558,563003284902903825),(1559,348491518001453015310457653596058035085337),(1560,9076798001593969074199),(1561,9297978721614351212598),(1562,609136625549358428175966994566),(1563,633902378470248625024578281678),(1564,67103352950434537419497510),(1565,8523395679932774531204),(1566,9445881522748665798861),(1568,9445881522748665798837),(1569,1026920227554115624),(1570,68725181661209),(1571,2398355982998862823446),(1572,292185285143143903719556767776),(1573,132503634845865),(1574,130307430326404),(1575,33853944789819434383802372),(1576,68726255427661),(1577,4706088535477877643381044008779910),(1578,463906499438460975),(1579,4353895502396998729735),(1580,2089231806845254059076751080964100),(1581,35737148006417),(1582,1148538315999994054),(1583,454914145603756037),(1584,5172623582532897679568863211782182),(1585,131407076188294),(1586,1013431426489106636),(1587,123709890928846),(1588,14315177864286972772396),(1589,9445881522748665798849),(1590,53332622876737),(1591,69823350890528),(1592,9445881522748464226476),(1593,76473782561672966145056988),(1594,132506252427473),(1595,9335065929974743072916),(1596,9445872513900143747292),(1597,1148550411634352305),(1598,40878426359450087458638480498427609236),(1599,74357129233564152391721113),(1600,131956697530473),(1601,631425893043256778280800886952),(1603,609136020532996765652402487430),(1604,51682885648406),(1605,3689691126247949647876),(1606,626473529050466816413817823404),(1608,62871669742819887916654734),(1609,73753367372096930460377261),(1610,9003096605238333579428),(1611,572025878461734974),(1612,100615448576132),(1613,12282159236),(1614,9076770979996407218326),(1615,29138400387077),(1616,797199263834407016),(1617,2292073234949162710815533139550214),(1618,572019281391935567),(1619,9003002018649968648388),(1620,549711271242537766875483488391),(1621,9445872506202488479932),(1622,7969961830873688367239),(1623,563000535318634528),(1624,391858252256043033),(1625,68725181661252),(1626,34088551882774),(1627,75566940623003906559590578),(1628,9003002018649834406021),(1629,29139205824534),(1630,53329870921750),(1632,77380587588802088553807967),(1633,9445881516150320775343),(1634,1148557008569901247),(1635,633902378470293669817414828225),(1636,8302025742199402438809),(1637,1148550411231920273),(1638,58035117810536893215408182),(1639,73752924452054386326274181),(1640,9445881521099398504670),(1641,6510092350),(1642,8302034753247350358097),(1643,9445881514501254799550),(1644,9445881516150522241214),(1645,5704704053),(1646,8191295734861366821014),(1647,8523368657784919343254),(1648,5192923329947630627136762545610900),(1649,1153061708313141438),(1651,1153061708514320574),(1652,123616244115781842014232593),(1653,3691421721),(1654,9335065929974743187604),(1656,77379554490087314904318097),(1657,9076770979996205965462),(1658,9335092931777203462169),(1659,9002984002601856114836),(1660,118478862613607843522478096),(1661,9408879927867479834831),(1662,4686035998007800373303),(1663,8302007727800557535380),(1664,9076798002144061571207),(1665,1080994217999245484),(1666,999917878962151559),(1667,9076838537839242788999),(1668,9335137996365948010660),(1670,9999654962),(1671,70126220505415531538866201),(1672,139105066508434),(1673,8523849825),(1674,35738289045521),(1675,1130525566757953671),(1676,23386858726812390676565952541076002707951215493280),(1677,7583834129),(1678,4362584089),(1679,572025879736934462),(1680,9445881507354093682848),(1681,77380144848956864553558185),(1682,184665178586120209),(1683,9445881522749001294014),(1684,77380661308244735987212496),(1685,77380144857966262831538351),(1686,42540468506038256780661758275484123316),(1687,4868293345967529398097962876371080),(1688,69823350890544),(1689,631425892895655804092420554905),(1690,1153061706366836926),(1691,74357129233564152391417988),(1692,633901773121827541580049457358),(1693,9445872495206566863053),(1694,77379554490087314971697305),(1695,571992890495377430),(1696,1135039063399170237),(1697,9076798003793396162695),(1698,4169459613797343305769),(1699,1062977070777794597),(1700,5192923329041194570882719927476393),(1701,6510092336),(1702,128108541542441),(1703,77380661380308926557970608),(1704,609136020754362200886062203014),(1706,563003285440184388),(1707,680108418610380838),(1708,9076622340864584368191),(1709,9076798003793396162710),(1710,1108005919353659542),(1711,62126769553449),(1712,1148518522240155798),(1713,9335137994716412084412),(1714,7932955736241568268438),(1715,1148557009375502556),(1716,9445872508950931742894),(1717,1148557009039925461),(1718,1040433780786299047),(1719,508966138500735047),(1720,292756517445337105),(1721,423386197419933718),(1722,55531041890345),(1723,9408911461862038323398),(1724,1148550411634647206),(1725,1139532216055480524),(1726,1153061709319430239),(1727,68725986992196),(1728,959366236768223379),(1729,119859586490514),(1730,77380587633871626241040558),(1731,67103426629303556386209934),(1732,16107503721),(1733,8302034750497363517593),(1734,73752924623204367514050724),(1735,1764713253186938012756388855562244),(1736,563000534513369133),(1737,131957436235919),(1738,391858251249369095),(1740,4685909891719199383574),(1741,1035911484024823841),(1742,68725987065921),(1743,27203930359167995506892804),(1744,35735805804564),(1746,76472675630912359096557618),(1747,631424986976139899957829845014),(1748,9335065929424987136153),(1749,9335097462319832539309),(1750,1148557009375518910),(1751,62128917061649),(1752,1153061699789250623),(1753,42540427918933106160482617329886527656),(1754,9261373532570748764310),(1755,631423777755100336306609701014),(1756,9261373532570816012438),(1757,463926291520200745),(1758,68725986951200),(1759,96113661366432238636744740),(1760,13745237663752),(1761,131406002446470),(1762,9445746396616225054880),(1763,314466089897991979344861667360),(1764,114905475432480),(1765,53330676416537),(1766,30239925518358),(1767,34088551882790),(1768,121510263562405),(1769,9335137996365679403184),(1770,9408924968811555397777),(1771,9445881518899099844731),(1772,81917307691044),(1773,46732935602212),(1774,15436415081),(1775,83572547723273),(1776,968379483134885942),(1777,55529028624425),(1778,454892702778163205),(1779,9408979023553500029150),(1780,4353895502396998885398),(1781,1153060606586691772),(1782,531472589483352083),(1783,633893310382813301946463813784),(1784,391843405828792327),(1785,604185167070210948325298184340),(1786,391843405828882440),(1787,77078356151936474907336882),(1788,9445872508950931742893),(1790,139103322218702),(1791,1135006620221620248),(1792,37480722248671019294900268),(1793,4353854987594685947923),(1794,116560313360519),(1795,391835709717291015),(1796,27203708975707367282163756),(1797,309515236103133249538357248004),(1798,47832447107091),(1800,423386197419933721),(1801,864796144500637868),(1802,140202699505868),(1803,17114587340),(1804,17047142519),(1805,16107995241),(1806,633902378470275643873630453950),(1807,9408852905719624155286),(1808,508963937866604583),(1809,1139534415213011140),(1810,2515298598550983041090666382344268),(1811,6510256181),(1813,9445881521098123124919),(1814,3763487110841554223108),(1815,73753182891143743202107565),(1816,140204712927415),(1817,633901773896676373163666931885),(1818,1022438075987951764),(1819,53332622811168),(1820,1035953270835454006),(1821,16322195845417701916852228),(1822,1475820599486753849348),(1823,30224768984008543076139012),(1824,17531416839961858464342022),(1825,1157564200911634496),(1826,1819489987276906528),(1827,35667370430758766541848598),(1828,35667370430758766541873174),(1829,999917878961954963),(1830,454892702778335252),(1831,17047535735),(1832,38386973832963680612122646),(1833,14161494171),(1834,30225101070441715888963590),(1835,9445800424966601416864),(1836,1144013269787967508),(1837,105565801316527),(1838,34156250045217882449068076),(1839,55528894382125),(1840,1783478785128718412),(1841,29140413947945),(1842,8389304373),(1843,9408965508355497320620),(1844,8117526774614708363397),(1845,391847256133115929),(1846,563003285440184340),(1847,572025878663061566),(1848,4058752127206894788649),(1849,9076870068535266394247),(1850,3763541157889266212870),(1851,1139534415213011077),(1852,463904850171043881),(1853,463901001410486280),(1854,74357498236005668105797767),(1855,69827377872990),(1856,4685972946511357853718),(1857,9445881521099197178046),(1858,70126220505421030774808631),(1859,8302034738402198470798),(1860,13745371881480),(1861,4827785482278566801817606686490711),(1862,3689691127350883926025),(1863,4353823453049633685529),(1864,348491517758056674844917771386238482727081),(1865,4501537032623068954643),(1866,572008833883758630),(1867,9999671349),(1868,4686004449718382747689),(1869,468430991934283783),(1870,28715308994614063085436932),(1871,4685981958661636603942),(1872,53330676531248),(1873,4686004471159463534630),(1874,9408979022453518639324),(1875,2048666987335829961805140569939974),(1877,38387232159450402621153321),(1879,42041784819391696973260031545483968593),(1880,31131795439656287464644612),(1882,1157564208629153856),(1883,1819524076029878304),(1884,68726725238869),(1885,999917878962077849),(1886,35738289045529),(1887,8227819878902483312678),(1888,463904850170945558),(1889,633902378470253119276343345332),(1890,126457663250599),(1891,9408979023553701388513),(1892,8523849836),(1893,162179173105668),(1894,1157564208629399648),(1895,34156176249234388490338350),(1896,68725986951193),(1897,17531453733450004876681220),(1898,68725584339012),(1899,29140078370836),(1900,3837377684775725506565),(1903,572022031244599355),(1904,860244157368016937),(1905,3837206520499544596488),(1906,143617668984422448746939432964),(1907,1130507972356915350),(1908,15053106176229332729888),(1909,1842020078028251140),(1910,633901773564549396599695474814),(1911,13429788191944442781740),(1912,117661570228375),(1913,508967238012370989),(1914,1067408640581115924),(1915,53330676531225),(1916,423386199433338905),(1917,1148557009375518901),(1918,53331683287072),(1919,62128917159968),(1920,391843407708028953),(1921,30829748429675369062522886),(1922,1013431976379195575),(1923,1819524072808636460),(1924,563017029469773901),(1925,4169428057811008667684),(1927,9445881522748665798720),(1928,8191286718314249896081),(1929,77380144857966263972266129),(1930,4538430527368699109414),(1931,9408924972111030116527),(1932,65287897906426778783719557),(1933,4353900032388126728239),(1934,4353724369459785146409),(1935,756688305986535445),(1936,391835709247488007),(1937,3209981184398831304711),(1938,508963938873499696),(1939,8301967182756507205777),(1940,15302197353),(1941,15089828495700107870212),(1942,9408979023552627589310),(1943,1035951070872674400),(1944,4686036009552672604239),(1945,131952670482535),(1946,1144040764491153513),(1947,4501537032622733516859),(1949,70126220505419380433600567),(1950,423386197420032007),(1951,68727664844845),(1952,116562259910788),(1953,69826371084375),(1954,16980279383),(1955,75868987556423631027691686),(1956,38387121307835979578638342),(1957,55528894308377),(1958,184661330094096391),(1959,9335083949870810767524),(1960,15435898981),(1961,6641395388264651079732),(1962,3689713644246086500356),(1963,633898146602654573393074462752),(1964,508963937866588197),(1965,4169432570756484874248),(1966,8389492795),(1967,1157565308946088000),(1968,20605305822063862181305002000046735396),(1969,8560329707623531487365),(1970,77379554481078466382405785),(1971,77380661434346623453364278),(1972,722988418703555085364703068164),(1973,1035953268822188056),(1974,76473081445760184829853750),(1975,55528894341140),(1976,3959857172),(1977,55528894308372),(1978,98962824830996),(1979,8855450585157537947845),(1980,1153061709319823535),(1981,1144020419566616630),(1982,35187996393496),(1983,1031444175731146949),(1984,2576143347552223292979815276290070),(1985,77077839584557265688633541),(1986,139103321440310),(1987,572019281391763503),(1988,1148555358832615535),(1989,12953264180),(1990,12952436760),(1991,572022030170808375),(1992,76473561133181838197891236),(1993,3689754181594427990037),(1994,68916446482411162749247630),(1995,35737148137504),(1996,1992356458997481521156),(1997,76473007717346079250292900),(1998,382836208453361669),(1999,12282404888),(2000,572022029969711126),(2001,1139537711398584407),(2002,3624304664),(2003,4295393304),(2004,62128917061673),(2005,2854839792710568085203025478043131206777184297),(2006,92366560567345),(2007,1823986987552522244),(2009,76773910749919017249202229),(2013,9003096605238333579460),(2014,436896996301938708),(2015,35667112099754152529567769),(2019,75566940623001157109457074),(2021,98530332310453589293457414),(2024,9445881522748867182783),(2026,9445872508951536099516),(2027,5192928284428276727195795161784473),(2028,9335137992516583301273),(2029,626470506071762925139414917161),(2030,76473450448213247697264681),(2031,77380144848951916751347888),(2032,5192923329041194539364670300881056),(2033,77380661420846272550281435),(2035,9335137994716412027006),(2037,9335137992516583202942),(2038,1153061708514320577),(2039,1008889885857603637),(2040,348491518001453015310716002595282971525207),(2041,633901773933556344464890044585),(2042,77380661434348274131263681),(2043,10200981525),(2044,77380661434358721169572060),(2045,5192923329040788697483700455604404),(2046,1153061706232479855),(2047,42540468436705755566625186876199633049),(2048,9076838540037728886919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3adc3318f430ff1 0x30ac4454175872e 0x156471b846702ea 0x5ac0c68519013a) (w 0xe4a0b5c0bf0286 0x10b443d87f904f6 0x15542ad8bd50a26 0x1014118818d0a8a)) (q (w 0xffc26e89910c4e 0x1b0437d89850e4a 0x1044f541759116 0x3c1c4cc87f508a6) (w 0x7dc11782311ca2 0x18b4444887b1d16 0x1ce453f898706aa 0x1ad437586ff0e7a))) (q (q (w 0x119c392858f168a 0x156471b84dd1d5e 0x63404e86cf0aaa 0x222c0ba888f1496) (w 0x5d664086c1090e 0x1d4c0dc86df120d 0x144466088b3174a 0x1c942fe84dd0aaa)) (q (w 0x240448786fb130a 0x2d040ba86c10022 0x5d20dcc18d02ea 0x6e428c809d1b8e) (w 0x2fc0a1816b031a 0x5ae05f88d48287 0x29cc03680e30f0d 0x5d63678b87056e)))) (q (q (q (w 0x18b46388b1f114e 0x17f449985590cd2 0x17b42aa84e31276 0x5d60ba8b1e8373) (w 0xd461a883271331 0x218a1b8c311114d 0x14f4400437f89be 0xdc41bf8297134e)) (q (w 0x24ec49986fb06a2 0x6e40ba827d050e 0x138c2ac84291c6e 0x67c64841b98aaa) (w 0x6e60dc889486ff 0x151e4528e17052d 0x6e646c8b230371 0x9641438b7f06a1))) (q (q (w 0x199c33684f30c5a 0x2fba1a8c5ed0ab6 0x29cc03680e301a2 0xdfa2ccc6cf056e) (w 0x1d546c9837f962a 0x2d947b6884d068a 0x109c2188599114a 0xa5c289851706a2)) (q (w 0x391a1a8c5110df6 0x18b43face71091e 0xfbc66281df0eaa 0x1c241a888930412) (w 0x82628885ed0d9e 0x230c31681df0fe9 0x3d9c1178f7903f2 0x187c104834b068e))))) (q (q (q (q (w 0x1b3c499893b0bfa 0x6e446c85110bda 0x2fc0a1887f02d6 0x144c2cc855a8373) (w 0xfdc1f041f98aaa 0x27821a8cf670413 0xfde44983e108f2 0x14441a881f90412)) (q (w 0x21c1bf41f98aaa 0x23241f0885d068a 0x156c213843103f2 0x6e426e85030a16) (w 0x32420dcc87f02d6 0x24ec30f829f0886 0x212458a808506f2 0x223c1a28ad50316))) (q (q (w 0x6040a180bf10fa 0x3c6c3e341f98372 0x2e5434886f71cf2 0x15440ba84530996) (w 0x6c4539815302ae 0x1dec3f787870f06 0x1b416a81b5170e 0x54e36785ed056e)) (q (w 0x9643208ee10ea9 0x20d4333866d0c5a 0x1e0c28885170a9e 0x1b453980d102a6) (w 0xadc16a81b50d9e 0x5d649d85fd0bda 0x229c14b89a71c29 0x5d42a389330df6)))) (q (q (q (w 0x24ec30f89330df6 0x8469a844282eb 0x331456a8b15010a 0x24cc1a2834b1096) (w 0x62c45c893b0c3e 0x36920bac18102ea 0x5f40bd813d1ca6 0x22dc15b81530a22)) (q (w 0x2174042836d0622 0x228c0c3818b10ee 0xd141a6834b15aa 0x4f60c081751192) (w 0xaba0a9c43b1321 0x1b7c46141758482 0x105c1aa89d91cf2 0xd440ba8c911a6a))) (q (q (w 0x62c4278e17010e 0xb440a98e5b07c2 0x142c2818181017e 0xfdc5cc820882a7) (w 0x54e285850302a6 0xb941bb841514c5 0x62c43b885d010a 0xf841a28ad5030e)) (q (w 0x140c28581531192 0x6040a180bf027a 0x4f60fc816b0372 0x67c3168ca10745) (w 0x10c428888490eaa 0x19a20a9c55b0aaa 0x54c20c82771ffa 0x349c36f88891e66)))))) (q (q (q (q (q (w 0x255c2fe84dd1322 0x21f44478cc5130a 0x391a0a9c6c11116 0x5f479981df01f6) (w 0x18b421189070336 0x3c043aa86df10e6 0xf844598cc51a4e 0x203a0bac6cf118a)) (q (w 0x1d54316866904ee 0x144416881b986f6 0x820fcc5ed0aaa 0x21c43282af0332) (w 0x213c4528f0108f2 0x5d421881f907c2 0x156c2888427052e 0x37a20bac6fb0aaa))) (q (q (w 0x200c15b890701f6 0x349c45986df0a8a 0x23141f08cc5134e 0xa5c0dc41f98302) (w 0x187c31085fd1c2e 0x82636086fb130a 0x21c01083811a69 0x11e442782af045e)) (q (w 0x17b410483e10316 0xb440ba818103f2 0x17f405f81530d9e 0x50c4c2861f0c42) (w 0x1bec392850309ba 0x23120bac13d0d82 0x7e60ba80bf0aae 0x21340ef81051c8d)))) (q (q (q (w 0x9dc1d1819f159e 0x18b418b866910ce 0x6e458987550dbe 0x1444218829706f6) (w 0x17f436785550ab6 0x1c9426e89850c42 0x7e42f686c10df6 0x2fc0a1813d02a6)) (q (w 0x1e5410441b99172 0x4f40a981f90bda 0x54e0dc80bf0286 0x200c3578ccf128d) (w 0x219c0798e1717f6 0x6040a98893030e 0x188430f81750372 0x50c05f86c1130a))) (q (q (w 0x21ca09ec8d9027a 0x2b54129831109be 0x1b3c28c878f1166 0x29fc19683648287) (w 0x3e8c43881539386 0x137c1ec87df06e2 0x119c71b878f16b2 0x94c28c86cf0ab2)) (q (w 0x22540a18ad50696 0x21ca0a1c34b10fe 0x5d645981870622 0xb5409881b51f31) (w 0x1a543488bf305ae 0x3e8c6cd873912fe 0xd2c28c83710b3e 0x1b3c3c781750bda))))) (q (q (q (q (w 0x1bac1c241758a32 0x21fc0ba88948373 0x2fc09e81430696 0x14643c741439172) (w 0x69442841758d9e 0x153442b41a58d82 0x32410541f98d82 0x6940fc8fa30aa6)) (q (w 0x1bac53f873d06aa 0x283426e87250d66 0x121c43f816b0aaa 0x146405f86cf0d82) (w 0xdc20a1c143027a 0x3e2c43f81a582ea 0x8260ef8e9e83f3 0x50c09e81f90ca9))) (q (q (w 0x50e0c38864827b 0x1fe209ec13d1171 0x156471b8b5908ce 0xe5c1c982831e0e) (w 0x2d0443f41f98a32 0x4f40c6816b027a 0x5ae3608ce0827b 0x233a105c25f1669)) (q (w 0x6e4561413d827a 0x17e46d941b994fe 0x1b042d88ac30bfa 0x122c3598384852f) (w 0x384214fc6c10e5e 0x18bc72442e59d02 0xdf464d8808868b 0xe4c145827a86a3)))) (q (q (q (w 0x4c09d4379872e 0x2abc24b401381ae 0x4e40648c230076 0x4c77581bf1b42) (w 0xf644cc87b10656 0x145c0c684f31cc2 0xcac5cb41bf8a26 0x4f43b488b88657)) (q (w 0x33a45d7437f8a92 0x156423383d91f02 0x14640c38b591c6e 0xe167c588b88703) (w 0xe063cd838110e5 0x3caa1fbc05d1dd5 0x1745234415970e 0x4e40658b4c8833))) (q (q (w 0xf643e88eeb026a 0x10ee0c38eff0847 0x10ec432447990ee 0x1c243cd84790ebe) (w 0x10ee28c85170a26 0x11e631883bf12a9 0x2362233c4670ab1 0x146446c448b8eb6)) (q (w 0x7e60c681f88997 0x54a26fc51908cd 0x54e74f89c304b6 0x96e39c825f0c79) (w 0x124424a80411ce9 0xc5c0d288948a8f 0x22e40d2c75f11b2 0x10a421188668a9b))))))) (q (q (q (q (q (q (w 0x15542ac838109c6 0x153421d854d0e12 0x21fc2a4813d06fe 0x146477f879a86ff) (w 0x4f4384837f1c6e 0x69443f437f8a92 0x69645c8549027a 0x6960d2865506fd)) (q (w 0xdfe28984e30aa9 0x2d0446a81f90915 0x6942a4813d10fe 0x211413c884083f3) (w 0xcac77b4381872e 0x1e4c140828b1332 0x152c1cb8eff0f8a 0x6940c681f88657))) (q (q (w 0x7e63b48c6a834b 0x2c7a211c31b0349 0x10ee2ac855509c6 0x95c119835713b9) (w 0xb541cb83930036 0x3cf445c82b714e6 0x152e3678b87056e 0x153661e87991129)) (q (w 0x1374211854b11b2 0x22e2245c48b0aaa 0x153e211854b831a 0x20c445c448b8916) (w 0x122e32e84230916 0x154e45b8dad1161 0x27142c981bd1b3d 0x19742bf8c051772)))) (q (q (q (w 0x155e18988ae837b 0x155c0de83130aa5 0xdfc1cb839306aa 0x69436780110e12) (w 0x1564211848b1172 0x108c45c818d1c6e 0x228c3ad854c837b 0x6342aa84dd127a)) (q (w 0x108c0d288b9037a 0x95c14441bd8916 0x2745ac83970726 0x1564233865d1172) (w 0x152c0de84231c6e 0x108c45c41bd8846 0x15363fc83788917 0x15641bf88d50852))) (q (q (w 0x6f424585539c6e 0x155e70482d6837b 0x153c0d281bd0f4d 0x153e3b48d22837b) (w 0x164e2fa86131172 0x19746b3883111b1 0x137424585530b33 0x152a0dec1bd0aaa)) (q (w 0x6f60d281bd0636 0x152e0d285990b25 0x6f60d281bd0f4d 0x1b043ad8fd11d85) (w 0xd6c1ab8f028b27 0x23222ccccb505f2 0x1464384879b1e1e 0x13747ab459f8cba))))) (q (q (q (q (w 0x18c63098d670eb6 0x18f6288875b15d9 0x1f222c9c1f90b25 0xf641ad83570466) (w 0xe5c279839305aa 0x6f42898517056e 0x33e2320c55b0916 0xa2614487bf085e)) (q (w 0x8cc144842d1331 0xe4c16a835b06ae 0x80c32082b7072e 0x6f42898517034a) (w 0x6f6245818d0916 0x1532144c3191129 0xa240d246419dfe 0x6f60d287a7037a))) (q (q (w 0x219473583551d85 0x1c243cd8b8918d6 0x19561688fa30e5a 0x124c20384e31845) (w 0x1abe2ac85551c6e 0x1abc730842f1df9 0x1df43bd878d00c6 0x4e46f880150196)) (q (w 0x61c0828203026a 0x560de81a510ce 0x219a031c37f0c81 0x3ecc464442f837a) (w 0x29ca357c1a50c83 0x103c2dd8e2d01ba 0x25fc32040438086 0x1b3c5c381a50086)))) (q (q (q (w 0x16f2021c1050926 0x2e22244c6970912 0x164e7d1810f0b26 0x4e422a80dd1c79) (w 0x124c1e08c89026a 0x4ec64f8e3c8c83 0x40c37bc20301b2 0x164c218864101fe)) (q (w 0x80c2ac855509ba 0x13040de842f034a 0x148a260c015034a 0x374611446788ce) (w 0x38dc644813508a6 0x130423386ae8b27 0x3d0c3e9472f885e 0x1e360a9862f0fb2))) (q (q (w 0x10a43c68f7b1191 0x6942ac8e370e5e 0x130644a84c1002a 0x54458830f0349) (w 0x3e8c469472f9186 0x229a260c4c1037a 0x349c70a478d802a 0x30f477b83551626)) (q (w 0x1e3e371842f0eb6 0x124c215803b0b25 0x10ae2ac86410272 0x4ec5d7805b178d) (w 0x3fc1df80d906fe 0xefc4a48490877f 0x10bc2ac8e370856 0xefe36781a50406)))))) (q (q (q (q (q (w 0x40c6d786f70349 0x36bc320842f01fe 0xefc0d28203085e 0x20821dfc8950982) (w 0xa0477b82d70fbe 0xe5c06c843b0cc6 0x13043c789070ab2 0x227400a88b1085e)) (q (w 0x10ae0de8fa3077e 0x242c26f84bf0a45 0x13041df889d0856 0xefe0de8fa3085e) (w 0x43e0878d7d1165 0x3bac00b88250229 0x36409a813b091e 0x145c73083d90f76))) (q (q (w 0x3bfc08ac6cf0a26 0x80c31e810f0857 0x1abc2178015034a 0x144400a870907de) (w 0x452087c3bf0a32 0x540d2820309e6 0x1f3a08ac42f077e 0xaec081809b002e)) (q (w 0x4d409d884504ae 0x36477b82db05ae 0x80c08a855b072e 0x10ac217810f034a) (w 0x80c00a842f077e 0x6fc77b409b834a 0x3bfc14582811c4a 0x1b3c2ad896f09ba)))) (q (q (q (w 0x36bc19585130a2e 0x1d643ad862d113e 0x1b8c1c38bd50df6 0x43c04d88911146) (w 0x69410186c10e12 0x1464288842f002a 0x26e1df85130a2e 0x3bfc14582810aad)) (q (w 0x36bc195866b01b2 0x1d643ad862d120e 0xe1c5ea86fb0e5e 0x22c444e890b0dc6) (w 0x146428b85130136 0x6f47d183bf0a22 0x1e3200ac42f002a 0x61c0d280150616))) (q (q (w 0x108c4334015885e 0x43e2f088d48137 0x245204dc09b1171 0x540fc86a31e02) (w 0x45604d812f19ea 0x35ca0dec6af1145 0x119a021c1050086 0x17840de88950a32)) (q (w 0x45608a809b002a 0x4544588ceb1139 0x45604d812f19ea 0x23142cf86550085) (w 0x224c46188a50bc2 0x26c0978cf5022a 0x18c44a84043802a 0x45602180150bb2))))) (q (q (q (q (w 0xe5413b8dc90d09 0x36b466883550a22 0x17643ad81150c86 0x45637d8043002a) (w 0x10a0dec0af0029 0x520dfc8a70aa6 0x18c45341f99c36 0x10c0df851711aa)) (q (w 0x38e208ac11500c7 0x17842d88f351062 0x13742a588a6837f 0x132c2ac8555084e) (w 0x43c00a8043037e 0x2362087c115002a 0x542ec82b7169e 0x45400a8951114e))) (q (q (w 0x20c448541bf8086 0x2794453432b9162 0x184c1958c95035e 0x45402186c1037e) (w 0x22720dfc65d021e 0x6fc44888a31d0a 0x45402180150bb2 0x3102021c063021e)) (q (w 0xc6443340638eb6 0x22e208ac1a5021f 0xc660d281bf862a 0xc640828d9911b1) (w 0x229c0218063022a 0x35cc2da849280c7 0xb1440b86bc822b 0x1bec36f87a3068e)))) (q (q (q (w 0x43c60f88d90633 0x20142c18dab0b4e 0x1b040fc81c9037a 0x229c00a85d9034a) (w 0x52021c04300c6 0x61c04d406392a2 0x10e021818d0086 0x19fc3f08d3b01d5)) (q (w 0x184c15587690a9e 0x18c2ec84b71172 0x6942a484870916 0xa645b6409b802a) (w 0x28cc46441f99ad2 0x17641898fa3062a 0x10c04d868b002a 0x3644fa409b834a))) (q (q (w 0xefe0c686308657 0x1a04119862d1b7d 0x9dc5a58f070fbe 0xe4c1ec87f9084e) (w 0x137c2ac8e37072e 0x1b3c28c818d06fe 0xfbe0c9886686ff 0x22541df837f11b1)) (q (w 0x184c04d80150bb2 0x10c0d2830b00c6 0x176451988d880c7 0x10c031868b002a) (w 0x40c71f4015834a 0x4d442282db0576 0x4ea031c0d905ae 0x364031809b993e)))))))) (q (q (q (q (q (q (q (w 0x5600a81bc80c7 0x5418583131f45 0x230200ac1a50086 0x3f644da887d09ce) (w 0x139c43040438282 0x10e021885f10de 0x8640d2cb0510c9 0x5475a80bf0086)) (q (w 0x10c09783208087 0x1934546404392c2 0x1acc08d856d0d0a 0x22e20dec29d1ba6) (w 0x3ad405f8043160a 0x378c44c4043802a 0x2fe44288ad11ea 0xc8644a8fdb10fd))) (q (q (w 0x2fe4b08015017e 0x282a1bfc015119d 0x50421b864d0302 0xe2c191876700c2) (w 0x1d9c6b480bf06fe 0x10c05f837f0a0e 0x1867558ecc8087 0x229205fc7670349)) (q (w 0x10a0a0c767160a 0x18475a40438bee 0x4f44428f2f115a 0x22e2030c01511ee) (w 0x4f643380611fb2 0x6964618b911125 0x68c016838f1efd 0x41443f81a5069a)))) (q (q (q (w 0x1bf43588cab027a 0x1b043098c730d66 0x1d9c02186cf0a0e 0xd341d0413d80c2) (w 0x32ac09e88a5034b 0x1acc37e86b10ece 0x10c360861318e6 0x32ac59180610a0e)) (q (w 0x18402186130ece 0x3f8460b8576827b 0x34c44c382770a22 0x1d9c1ae83930302) (w 0x184c63986fd0dd6 0x3f9c45385070d82 0x10e09e80610086 0x2c845c285b30f05))) (q (q (w 0x6141c9839706b2 0x21fc7ee889480c3 0x1b040d2413d86fe 0x1ac46b186130ece) (w 0x141c4bc86fd0d66 0x2f6c1bf813d1172 0x3774190413d8086 0xa3442841a586fe)) (q (w 0xe3c0c081a1072e 0x141c4bc86fd1efe 0xc84717802c8643 0x25e435886b310fe) (w 0x1b040d286131ac6 0xb609e837f0a0e 0x8120d2c0431f3e 0x23446b4818504a6))))) (q (q (q (q (w 0x21fc0d28feb11a6 0xb43b3813d0a0e 0x1a0a09ecddd06fe 0xdf4773864d04c2) (w 0x10dc6fc8c9b1ad2 0x1bf415483b71efe 0x184c6b189790d66 0x141c021802d027a)) (q (w 0x3dca016c37f0ece 0x22544688a751fee 0x21fc1bf802d1172 0x4f67fa8c828087) (w 0x199c1f085fd1225 0x12cc2bd84271a76 0x219c31781a91eca 0x362436088d911aa))) (q (q (w 0x89a0d2c13d0a0e 0x54c0ed86f5050e 0x54e74f8a7f0372 0x199c2fe8a651955) (w 0x54c2888577084e 0x18bc44a8fbf0346 0x4f40d288d911aa 0x141c6c486cf0d82)) (q (w 0x3ffc69983e082a7 0x2624499861f034b 0x76e28386c11ad6 0x10c46981531171) (w 0x21fc1bf802d0bf2 0x26b2021c37f1032 0x1cec56883550356 0x21fc46c862f1586)))) (q (q (q (w 0x1bac4b186cf11aa 0x26841a58cab0bfa 0xb41bf80430a0e 0x6842bb404391a6) (w 0x206402188b882a7 0xa7c468404386fe 0x362443f8507112a 0x26aa102c37f005a)) (q (w 0x29aa113c0f30966 0xaa646a829f851e 0x81443f822710ce 0x816021837f005a) (w 0xa3c37d89cb1f55 0x147c1188e008643 0xa5c5618d451e86 0xc8446c862f0372))) (q (q (w 0x2354433828f0966 0x3624360870910fe 0xc920dcc5870a0e 0xdfc01681b9025e) (w 0x6e610280430716 0x116c7bf819d1b89 0x3cc2598cc918ee 0x29ac43342978a0e)) (q (w 0x235414782970643 0xb410281b910fe 0x8920dcc04306fe 0x11242df8f431dbe) (w 0x18bc1a086030c02 0x235446888d90afe 0xb46c486cf10fe 0xdfc0dc875d0086)))))) (q (q (q (q (q (w 0xe5c04c8214840b 0x2d24403823b0866 0x35141f487350fa6 0x18bc1478f431586) (w 0x161c43f88d511b2 0x1c240dc875d040a 0xdfc0168d89002a 0x34b2016c8d30086)) (q (w 0x1d7457f8fd70d5a 0x201c57884328087 0x18043fc87d31e0e 0x266334866b0c06) (w 0x23120dcc76b14e9 0x76c43242059672 0xc1a09ec13d03b7 0x8644334225824e))) (q (q (w 0x6e445c429786fe 0x6e6433837f052e 0x1eca14bc3151129 0xc2444a432399d6) (w 0xc8e19182968683 0xbae49a873305d5 0x1a743dc82bb0ef5 0x79e78d873303ce)) (q (w 0x22e40dc83230059 0xc8e24789348373 0x270a1c7c35d11b1 0x235431784490646) (w 0x864021838f11b2 0xdfc25981b90716 0x1a4424785bc8647 0x24d439d8689071f)))) (q (q (q (w 0x2404482862f06ba 0x12cc19182190086 0x6e41bf838b0d9e 0x264c1ed89228087) (w 0x1d744c489330a6e 0xc8e28386c10df6 0x3fea021c04310cd 0xa2c56143a18ece)) (q (w 0x3d0c1e08e411d9e 0x1b3c2248479151e 0xefe1af83590c5e 0xb402187a710cd) (w 0x42c10c8f6a8087 0x30ba021c37f0086 0x23f47f889910436 0x4bc1c586c11d9a))) (q (q (w 0x24d210dc01511ea 0x4141ae8b691806 0xf0434a8ea68847 0xd6454789550e72) (w 0x209c3da442b86be 0x1b3c2dd84930922 0x390406e8f6e885f 0x255424483c103ce)) (q (w 0xd642bf8737151e 0x3643de41e786be 0x10ac21785c10782 0xd7c185889903ce) (w 0x15fc10186cf06b2 0x119e00a8423115a 0x397c41380ff13b9 0x27434789c70c76))))) (q (q (q (q (w 0x3746f2409d8d12 0x347204ec68f013a 0x5447a821b08ce 0x1d9c24288d88437) (w 0x1d9c1c58eed05a2 0x10c0dc802d0436 0x119c7f5889488cf 0x6e4021802d0436)) (q (w 0x115472f8be288cf 0xb4a242c495126e 0x4c42cb89c507da 0x1a7478387bd0376) (w 0x121407f848d0f06 0x1cc421785c10782 0x15fc21186cf0856 0x3d220ddc35f06b2))) (q (q (w 0x79c0dd800101ba 0x1974000c4230d9e 0x10f41d083e08377 0xe4c0c0880d0aee) (w 0x141c1c5809d0a22 0x1c240dd82d10ece 0x6ee49e8894813b 0x119c2118203013a)) (q (w 0xb402181b90436 0x1e0a04ec95111a2 0xb5c13d80cd01ba 0x79e74d82b71cbe) (w 0x86e22a80ff1b4d 0x2a3c4aa83c11c75 0x114c1968f3684f7 0x1df43ee87fd06d2)))) (q (q (q (w 0xf042494007800e 0xf8c00342d38206 0x151429e821b07c2 0x1b8c1aa86cf0e8e) (w 0x380a003c8fd115a 0x3e2413d421b88aa 0x15fc78d88fd000e 0x1ef2003c8ad0d9e)) (q (w 0x86c003832d81ba 0x15fc78d847905a6 0xb5a003c1e70d9e 0x9ea10dc2bb019a) (w 0x25541e0821b065a 0x1a10dc57f1e36 0x18b451b87590a22 0x79c45686e30436))) (q (q (w 0xd5447e86fb0d9e 0x36845c28378800f 0x41474d81e7830a 0x86c18588ac8437) (w 0x5410180071132 0x1e00a88f91a3a 0x10c13dc21b11a9 0xb4e04e810b0372)) (q (w 0x2740dc838b0645 0x42c00388d905a2 0x10c01681b9013a 0x22cc185889e8647) (w 0xe5c0d08a5e865b 0x3d4c18581850b16 0x141c360832d0e12 0xc2c4514369802a))))))) (q (q (q (q (q (q (w 0xb4c1918369116e 0x274085802d000e 0x2d5a003c1b90086 0x141c482875d0db2) (w 0x22ba169c01511ea 0xb4c44d830b0436 0x2624126862707f6 0x240448285071ad6)) (q (w 0x54360800711ea 0x10c04e810b005a 0xefc00040078372 0x1c241018d1d0846) (w 0x80c1df88d48003 0x2fd4651421b8846 0x2a3c29283c10132 0x18bc23c84491e86))) (q (q (w 0x1b3c000821b065a 0x62118203002a 0x18e101818500c5 0x6e4003802d0002) (w 0x266021809d0216 0x404c8c431135 0x27408580070846 0xb410181b90086)) (q (w 0x25dc6a4895c8003 0x161c38485071ac6 0x1e32e86130bea 0x23f410e8d491735) (w 0x17d43608007117e 0x872003cecd0c26 0x10e76688fd19ce 0x2662838ff312f1)))) (q (q (q (w 0x261432488111c25 0x26447e821d0086 0x184c76680070716 0xb4436080110bea) (w 0x10e7fa83ac800f 0x21da04ec01503b6 0xdfc04e88c90636 0x27600a8e43000e)) (q (w 0x3ffc6998f7f18ed 0x1b044c4875d0966 0x42e6b586210a0e 0x18b472a828b0cd1) (w 0x21cc29b8ff901a2 0x17f453980c90216 0x161c3608d6b0eba 0x3a6c15b85070716))) (q (q (w 0x26243ae81a48217 0x188430f85070d82 0x38743a941a59ad6 0x187c0d288630dc6) (w 0x6e637d8d6b0eba 0x42c0dc89b310c5 0xe2c6b581a50c42 0x80c04e837f11b2)) (q (w 0x540168001000e 0xb400a8007015e 0xbc42e140078002 0x259c016409d94f6) (w 0x2d4c3d4410b90ce 0x2663b380988373 0x18bc496838f1385 0x1b3c1ae8d3f11aa))))) (q (q (q (q (w 0x26408580070f4e 0x219c016800106fe 0x2bc04c88ce800f 0x42c00382888217) (w 0x219c0168001002a 0x18e2c38062800f 0x26400a80431171 0x10e00a8e4311b2)) (q (w 0xbaa085c09911a9 0x2744bf85b90912 0x39ac17c810b0c5e 0x10c3678105056e) (w 0x1ecc45c404386fe 0x1cdc24940438086 0x2760828b6914f6 0x1c02182971171))) (q (q (w 0x264057802d0002 0x10e016800106fe 0x10c01680630001 0x26413d4063800e) (w 0x42e1bf8f8506fe 0x18c08584230375 0x1c021802d0002 0x41bf8099015e)) (q (w 0x79a000c8d3005a 0x28d45c240079e46 0x4140c28da11c8a 0x10e1ae8d0e805b) (w 0xdfc00080150739 0x1acc4d088b880c7 0xdfc03185071992 0x76e10c837e8217)))) (q (q (q (w 0x76c113875d11b1 0x15ca0f3c37f00c6 0xf847bb841b14da 0x12cc00483b3186a) (w 0x332422d86b70d5a 0x124210cc35d0bf6 0x6042b985111e76 0xfcc1ae86cf0726)) (q (w 0x40f382190776 0x12cc0798c77061a 0x18c2838cc90896 0x76c2fd810b06fe) (w 0x42e031830d114e 0x76e1bf8feb00c5 0x268414e81bd0745 0x22e43b385070696))) (q (q (w 0x40ed8d0f06aa 0x2fc28387671ad2 0x2fe031837f0216 0x37e405f81d51171) (w 0x18c1bf85070ece 0x2fc5ed8140817f 0x1f9205fc06306fe 0x2fc0a0c38b0216)) (q (w 0x7560858866837b 0x106c34289cd0aed 0x313400483cf086e 0x2cf41598c731c6a) (w 0x141c3608487191a 0x7dc32386e70ece 0xe0c0b9827483b7 0x9d20b9c1f7173a)))))) (q (q (q (q (q (w 0xe4c1aa830702ce 0x5cc2bb41678302 0x31cc33b867902ce 0x7dc32386e70ece) (w 0xe5c13b827482cf 0x1b9c0c2838304e6 0x76c0b386b103ee 0x121c6b4864703aa)) (q (w 0xb0c0008df90d82 0x1d9c05f81bd114e 0x2fe031837f0a0e 0x22e41bf87671609) (w 0x3a0a0c14100c6 0x1bf430c85d71612 0xb8439284990b1e 0x1b9c6b4864703ee))) (q (q (w 0x3b407a8141114e 0x43608767017e 0x2fe1bf80630a0e 0x1acc3138deb0905) (w 0x2cfc4d084990492 0x141c360876b0696 0x2fc1bf80631172 0x40041bb8d188283)) (q (w 0x14d40bb41679426 0x41c1f083050096 0x59c3f98e570c4a 0x12644b1800f065e) (w 0x1aa43b5834b0b1e 0x35ca083c9a10dfa 0x99c39b85cf03ae 0x99413b83db0cd2)))) (q (q (q (w 0x24ac1aa81810746 0x236408381051a1e 0x163c3548d110bfa 0x258c4d082050932) (w 0x1b3c360876b0696 0x42c2838001002a 0x3b406485fb06fe 0x50445c806301ea)) (q (w 0x41e0318bd9017e 0x2fc0ea82a910fd 0x7ec11240bf820e 0x42e1168d68820f) (w 0x50605f81bf00c5 0xacc02482df043d 0x7e46258647086e 0x17cc36087251ad2))) (q (q (w 0x141c6fc810b03de 0xbbc3f940498ece 0x17cc02486a90d62 0x141c6fc810b03de) (w 0xdfc00084870ece 0x42e05f804980c6 0x43e05f810f00c5 0x1a085c10b11a9)) (q (w 0x5040858105030a 0xd5468e4007821e 0x18c003893c8217 0x12470d4007817e) (w 0xb9a003c0071e52 0x4e2024c7290b46 0x1b0418c40bf830a 0x4bc7af813c821f))))) (q (q (q (q (w 0x400a8fa300ce 0xedc2d6413d800e 0xf8480087f28283 0x3d430f8621001e) (w 0x126435486fd01da 0x1dac1a589a102d6 0x1c2c1813d1172 0x4f61bf85070002)) (q (w 0x547d181a500cd 0x278200ac0070002 0x3dfc024800f2002 0x1aec22e845b076e) (w 0x332463b86ad0d66 0x160c36084b301e6 0x2adc7a340498a0e 0x160c4bc85ef0c26))) (q (q (w 0x7440a040678ece 0x278403382a88283 0xa3c4d8406790fe 0x358c4c488d511b2) (w 0x141c360818500ce 0x59e024886710fe 0x6bc0e681d106a1 0x3ec5aa416b8586)) (q (w 0x6146d0800f072a 0x2eac06480ed01ea 0x362446a828f02d6 0x1b9c16180671ac6) (w 0x21fc4338167114e 0x4f41c580150092 0x141c00380010d82 0x7cc73e401586fe)))) (q (q (q (w 0x117422d800f1efe 0x160c6768c770d5a 0x12cc07985f11ec6 0x219c02181ba8093) (w 0xc5416888b90092 0x7242d3810f11b2 0x8f41bf80990d82 0x5403188050be2)) (q (w 0x600080070b06 0x28b2003cbc10529 0x2d4c17b810914e2 0x195a00ac2b713da) (w 0x12ac13685cb083a 0x1d4c3aa86b31dce 0x280411740498dc6 0x1c043818b3d0b9a))) (q (q (w 0x190c63d8e830d62 0x1c3a031c3750ec6 0x12b4250406789da 0x65452e409988b2) (w 0x4263228ad881e7 0x11b2087c3d10955 0x764772413d93a6 0x14ac27f857282cf)) (q (w 0x5ce29a898a82d7 0x65629a8cdd0ae5 0x19a20d2c3ed0c19 0x7f20ddc5ff0bd2) (w 0x6f62e785cd00a6 0x232a0dfc75d186d 0x76e00881d58002 0x1b947628275045d))))))))) (q (q (q (q (q (q (q (q (w 0x23341ef8d5b0946 0x58c222867b0ce2 0xf7c0a7816102ca 0x15d40d081db07ba) (w 0x1c84392824d0ae2 0x23320b2c6fd0a02 0x5960ed81651376 0x136c0b084a51199)) (q (w 0x76c0b2869f0d4a 0x59628085750dfa 0x76e45d80011179 0x23340b280010969) (w 0x7be5ce8ec483cf 0x5940f384ad1195 0x79e0b2854912da 0x5920c4c18914b9))) (q (q (w 0x7ce0f3801112e2 0x5920fcc0370275 0x79c0f98465096a 0x68c1b98264840b) (w 0x22e210cc61b1172 0x86610c8499069a 0xcac7b98a211d89 0xba4433889511a2)) (q (w 0xf741ef8219032e 0x117c09584ab0a02 0x8660f981e70dd2 0x86463c86bf1c65) (w 0x1bf41ee89a9045e 0x8144dd814f0a02 0x12ac0f78306829f 0x1a9434f83830256)))) (q (q (q (w 0x3a1c19241ef8d4e 0xe0c18381ed04d6 0x8140b08dee840b 0x1a9c36184db03de) (w 0x1bf41ef869f0d4a 0x7cc0f384650a02 0x4ac25a4161829e 0x1cc01941ef88ca)) (q (w 0x3c03d85850b36 0x135c0a681a10d7a 0x7d4135817f02fa 0xc1c5ce82e105be) (w 0xe0c11482c30616 0x5840f787250e42 0x5940f381f3029e 0x1ee1ee86fd0a02))) (q (q (w 0xbba0a6c2d7112d 0x12ac22283d10cee 0xbf4042808b029a 0x396c0d1857702fa) (w 0xad435c86bb032e 0x441ef807b040a 0x7bc39287210706 0x79c0f9814f02c2)) (q (w 0xf7437e850102ca 0x22e5ae8e5a80f7 0x25411a8af900ed 0x5740ad835909f2) (w 0xe5c00983930276 0x22c4d088bd030a 0x21ac479814701b6 0x1ec35686e909b6))))) (q (q (q (q (w 0x53c12981610e4a 0x140437e8e3103e6 0x1ee0f3801108ca 0x21fa045c053060d) (w 0x1ea04ac8511a4a 0x38aa03dc76b0a4e 0x14ac6f7414d8a52 0x53e280876b08ca)) (q (w 0xc440a7852b03cd 0x1ee0d1807b0ed6 0x21ac4418f4b11d5 0x12b409f414f912e) (w 0xc24465814f0ed6 0x392c69b413f83aa 0x12b473b8d390a5a 0x1ec46686e908b2))) (q (q (w 0x75409f88cb0ed6 0x1074341413f861e 0x56e00888cc829f 0x65c7ba415d827e) (w 0x21fc468813f0612 0x35b42eb4161861e 0x81456a41e78b06 0x4ac0bc80b11296)) (q (w 0x1dac29881a306e6 0xc240ae86e900f6 0x137409e407b82c2 0x4fc184807b032e) (w 0x56c46d407b8682 0xc4403d40b19e8a 0x4fe3708de680f7 0x37a20aec41307c1)))) (q (q (q (w 0x3aea0b0c2b70db6 0x6a43b5857902ba 0x7be25885090a02 0x14240f7852d07c1) (w 0xadc6e641ef8a02 0x7bc298857483e7 0x7be3b584b10352 0x592102c52d19e1)) (q (w 0x1aa459341658a4e 0x193c1e38d768433 0x7941e08e8e8437 0x2e843e141e58dba) (w 0x14bc796421d995e 0xdc60042258dc2 0x89e62f81350276 0x126439486fb0ee5))) (q (q (w 0x2a60d580a8846b 0x14e58c80531af1 0xf847bf850508f5 0x1aec67b423d8d8a) (w 0x17f438942538d4e 0x99e27083d884cb 0x11b401b80191615 0x9b609a813b08e2)) (q (w 0x4e401c803b0b81 0x4940634273904e 0x22a213dc4610596 0x22f214ac8ab0022) (w 0x76e0ed82b38006 0xb4e3e4882b0c21 0x2e8438786ef15cd 0x63c52e42eb89ea)))))) (q (q (q (q (q (w 0x4400088dc831f 0xbf629c83e085e3 0x1fbc04fc09f0f7d 0x83a182c3c31616) (w 0x6ce0d98bc9046e 0x20bc17c82bd0f7d 0x1b44182863f17e6 0x184c0f443058006)) (q (w 0xc564af852083d3 0x24d209fc52f027d 0x1374389431986ba 0xc6e1d2859108fa) (w 0x31ba191c01d1d61 0x187c2d6432d831a 0x1bec3ad8ab2865f 0xd3631c83148697))) (q (q (w 0xadc06a80e90f41 0xda6228846c86a3 0x128c137841f02ed 0x1acc324810e82ef) (w 0x9be37087530eaa 0x11b21bbc41307a1 0x1024136437f944a 0x2ab21c7ca2f0ab6)) (q (w 0x68c550439d8a5e 0xeb61fa85748743 0x15d21ddc0db06fd 0x13ec1bf43bf89fe) (w 0xfee0958d608783 0x108e3b281a31a41 0x10ae2588119136d 0x10be06780df0f05)))) (q (q (q (w 0x290a222c0db026d 0x822224c4ed0dda 0x12b423d42098bc6 0x11e60648aa688cf) (w 0x2872242c5ff1059 0x122e26e848981b2 0x23629a819d0119 0x35da246c5271a01)) (q (w 0x1ac438087031d22 0x1d8466886430be6 0x1af426c83e0891f 0x3502248c583078e) (w 0xc245d585ab0bde 0xc2c1db81d10282 0x29042d644bf8b06 0x117419f44c185be))) (q (q (w 0x1c047e344cb9b02 0x3c9431a8e7e89af 0x1a4032800e89bf 0x15fc78d8c4880cb) (w 0x13ce5248b0289cf 0x422291c4f10ab5 0x37cc2404109878e 0x152e30a85a48a4b)) (q (w 0x3a2a7c28f1e15 0x3dfa2a9c1230252 0x30ec25384cd0836 0x128a20dc6e508b2) (w 0x2a12266c41d0842 0x2f0a2abc6e5078e 0x8dc1cb456d8a0a 0x163e06c82da8b17))))) (q (q (q (q (w 0x10d22c9c6070e25 0x165e2ad85550812 0x11bc23683a50061 0x166e2938d5a8063) (w 0x1b2422e80ed08fd 0x16ce3b08c188b3f 0x16d627685db0ab5 0x33fa253c113094d)) (q (w 0x9c411745b98762 0x1786091800e8bb7 0x31d22a9c5531875 0x15ee2ba857b0a4e) (w 0x1a1c342824d0bb5 0x107c02645db8666 0x2a8c2b68c64809b 0x68c2bdc4ad0af6))) (q (q (w 0xf3465645e98eda 0x17ee15e81668bef 0xcfc35e84d90e0d 0xa7456a86f88c03) (w 0x129426a86bc853b 0x1af205dc0b70176 0x1204268841b0182 0x1b1422c80bb08fe)) (q (w 0x42205dc5830dca 0x18547dd41098dca 0x2ea240cf7f0837 0x350c1e840bb8016) (w 0x1ba425544d598ba 0x1ba463f46038256 0x2c6402983ce8c23 0x189e3b18cd08c4b)))) (q (q (q (w 0x105c20989311249 0x18c62bf8b24882f 0x1c9231ecbf318ad 0xa72320c7290cde) (w 0x3314693429d8ed2 0x214648464d8dc2 0x331a32ac29b033e 0x11b232bc75f0dc2)) (q (w 0x1932331c46b1f26 0x2e143e3464d8ebe 0x6fe29781be8cef 0x2f42198c2bd0661) (w 0x192429f86798dc2 0x4262f781088cf7 0x11aa12dc25b0e79 0x196a33fc0df1616))) (q (q (w 0x196e34086870ec6 0x337a342c6e10e81 0x64c6374689879a 0xab43b68f128d17) (w 0x1a9e1d88c288d47 0x52c5a146ad88f6 0x1b141db8b6a8297 0x1ade3b18bb08d5f)) (q (w 0x276235cc75b1879 0x1bec3a98d8504e2 0x1bde360875b0db3 0xf2237cc99b1ccd) (w 0x3c5461243c98252 0x1c9636d835d0c5e 0xee2397c2710cb1 0x98a1fec02b07fa))))))) (q (q (q (q (q (q (w 0x25ea131c3330482 0x5e52380dd002e 0x1e22199c4b310cd 0x7344fd47318602) (w 0xc1a399c6c70b06 0x7dc54d827184e2 0x370c42147358dce 0x1cde230800d0b06)) (q (w 0x160c4f982df13f5 0x1174359800b0d8e 0x1cdc2e7473988c2 0x160c373873905fe) (w 0x107409283ce85ff 0x3442185cf060e 0xb0c17f86bd0676 0x1cde36386e70b06))) (q (q (w 0x1cc407682e314ed 0x1b9c17f833f0e6e 0x1cca17fc6c70b06 0x169c12682e701da) (w 0x160c0fb822f039a 0xbfc00586c70586 0x169c30b872e8e63 0x1af411782e30e96)) (q (w 0x2dc05e8735060e 0x107417f86c70586 0x160c39885cf1086 0x93417340b78dce) (w 0x2f636381cd0b4e 0x2f411781210e69 0xb0c2c182ff016e 0x8bc2318ac6816f)))) (q (q (q (w 0x29dc30b83df05ce 0x240e885a7079e 0x276c2d242ff8d8e 0x27843098c8d0c82) (w 0x1441e587350cb2 0x1b9c0fd88430b9e 0x160c6d586c70586 0x233a1e5c0b7001e)) (q (w 0x19c47446418ba2 0x2364376864111b6 0x194c1e788428c83 0xb9c4f081f71536) (w 0xf2c00481d114ee 0xf2e36382c30b06 0x14646ff82390755 0x239447888c711f6))) (q (q (w 0xc2432083cb1222 0xd1c117423985d2 0xed405e82e70c52 0xbfc2d585a714ee) (w 0x2a6c0fd800f03a2 0x160c37385cf0b9a 0xbfe05b86c70586 0x26cc06289e10f55)) (q (w 0xf2c6fb86fb0ca2 0x1b1c16185831b56 0x7441dc40c585fe 0xf7431489df0b4e) (w 0x1b9c50286bd08c6 0x2dc36382c30b06 0xeae17f8643018a 0x160c0e68a770179))))) (q (q (q (q (w 0x15c21e5c6c70586 0xee42d2866f0ce2 0x118c26984cf07ba 0x12d411c833b0d7a) (w 0x14454b830d060e 0x160c37381fb1086 0x18b405b86c70586 0x8bc05b800f05fe)) (q (w 0x15c2231c3cb0756 0x1af41f084d3099e 0xcdc322866f0ce2 0xb9c11c84b50c52) (w 0x16ac2d38a77076a 0xeac231830d03a2 0xb0c2c186e7045e 0x31417f862d0d8e))) (q (q (w 0x3bc442140c58796 0x3140fb86530e6a 0x31617f82c30b06 0xf8211cc6c71925) (w 0x1af422d8f7f0a96 0xf3c02883070676 0x8bc36382c30b96 0x3142c18b3d0472)) (q (w 0x3a17fc6450dce 0x118e0fd83ab83a2 0x118c267ca3f001d 0xbfc2e9846383f6) (w 0x1b9c0628583016e 0x3c0e884ce85ff 0x160c23185ce899f 0x118e37380c5016e)))) (q (q (q (w 0x73405e84730b55 0x2a5c3a589b30d7a 0x210c0288735060e 0xb0c2c184cf03f6) (w 0x1b9c06280b70d8e 0x2f623182ff08c6 0x3162c180b7099d 0xbfe37383cd0f6d)) (q (w 0xf841a386450c51 0x2cac1da82e70b4e 0x1b1c2c1800f005e 0xbc1d585aa805f) (w 0x7dc1e5822f0e0a 0xb0c37385d30b9a 0xbfc06280b70d8e 0x18a2017c583017a))) (q (q (w 0x1af40fb82ef0e36 0xf84382845f045e 0x169c53b83b505ce 0xf2c00781d10b56) (w 0x2dc36382c30dce 0xf1c2c182ff018a 0x1c1a017c0bd005e 0xcec311861f1366)) (q (w 0x17bc46a40b787ba 0x117c4fc40bd805e 0xf841da832e818b 0xdaa177c6c703a2) (w 0xb0c43388b907ae 0xbc2e486e70612 0x233217fc30d1196 0x1443d7432f8006)))))) (q (q (q (q (q (w 0x7440e6837d060e 0x68425b436b8586 0x3e6c0a8847d02f6 0x48400783b7097e) (w 0xf7c20f827500ea 0x127c02883cf07b6 0xe0c18382e105be 0x17c41618583045a)) (q (w 0xc3417f83090b8a 0xbc2f785c90dce 0x12fc3d740758d8e 0xb8402883cf07b6) (w 0xc3417f82c3060e 0x278436385c90dce 0x217a03ac02f00ea 0xd541c8828f1a3a))) (q (q (w 0xbc18685f100ea 0x17c47d64075817a 0x217a13ac0bd005e 0x34ba170c30d14d6) (w 0xe7c241856500fa 0x16840e68a29096e 0xb9c29284bf035e 0x24c22583db0826)) (q (w 0x3ec0288497079e 0x1b1c18483bd0586 0x176417086cf0002 0xbfc03a8275061a) (w 0x1d601785f10bde 0x1d418383550721 0x1b9c01785c90586 0x16b203ac8cd04ea)))) (q (q (q (w 0x1d445c407d86d6 0xffc1f040758612 0x1b1c357814109a2 0xec405b807c84eb) (w 0x4946c08d650922 0x24c35e8275001e 0x1d41e683c708b2 0x160c37385c905fe)) (q (w 0x1d601786c70586 0x120c28585430e0d 0x309c26c84590762 0x360426584ab09b2) (w 0x116435e8075024a 0x1b1c37385830586 0x1c641ff8d4080fb 0x1abc0e8814105ce))) (q (q (w 0x1d2439740b78d8e 0x12ac2eb8d650842 0x9d6373812d03f6 0x1f205bc0f5016d) (w 0x9d405b800f01da 0x160c37384590d7a 0xbc2f786c70586 0xd3c173407d80ea)) (q (w 0x9c205bc6c7039a 0x1b9c11781e703ee 0xc82138c0750586 0x1c3c46342758526) (w 0x9d4387890c8527 0x159c2b480ab0526 0x2162149c77509ba 0x63e44588c5031e))))) (q (q (q (q (w 0xccc0c782751171 0x167c2b5856f0156 0x15143aa87750526 0x16b47bf83870c9e) (w 0x934120824b00e2 0xb9c184830d0e0e 0x136413881cd016e 0x17bc1618d810996)) (q (w 0x34005802f0be2 0x1b1c52686eb01da 0x2e09085830dce 0x1962090c7031505) (w 0x3e0a0c7c70707be 0x7ec2eb818f0e02 0x9342608141001e 0x8a411581cd05ce))) (q (q (w 0x1b1c16185830dce 0x2c03a802f0bde 0xf7425f8c98831f 0x1af400582710e0e) (w 0x1b1c37385830586 0x9060e88c988457 0xcdc19d82e7060e 0x2c03a81210456)) (q (w 0x1b9c2c182c30d7a 0xeac17341218d8e 0x171c0fd81e7066e 0x1d4017818f0242) (w 0x160c16186bd0016 0x48618686c70dce 0x3dfc1f0850b0905 0x2dc0f3822f0ca6)))) (q (q (q (w 0x1d409086fd0dfe 0x1b9c2c182c30d7a 0x3d3c1f041218d8e 0x63e22d82df06a6) (w 0x194c0c7824105cd 0x1b9c0f38271045e 0x1d436382c30b06 0x2cd20c7c1210016)) (q (w 0x29ac1c98f9704f2 0xa2c59a41e7830a 0x61453583930502 0x235c76481e71116) (w 0x1b1c2c185ad0bfa 0x79e00083b1064e 0x23ba083c6e7020d 0x21ca115c8831eb6))) (q (q (w 0x8ac0f3885f1eb6 0x231c76488c883cf 0x5e40eb853703ce 0xbbc37382e9060e) (w 0xcd42fe845b07b6 0x1cc0d0805505ce 0x17c40e884030066 0xffc23e807d096e)) (q (w 0xb0c083800f0282 0x160c2f781210016 0xbc2ec83b10d8e 0x1b1c0e68d8c80e7) (w 0x19644d981068243 0x1b9c0fd85d703cf 0x1d401785ef0586 0x4840c7822d07b6)))))))) (q (q (q (q (q (q (w 0x8ae18485830762 0x217c439828f0cd1 0x175c5ed862d017e 0x1cc02a80fb0602) (w 0x17f4201837d0066 0x3c18681d10282 0x1b9c184818f0456 0x17bc2f885d90d8e)) (q (w 0x4840058075005e 0x79a019c5830762 0x9c2039c2c3045a 0x7ec2eb8073024e) (w 0x1b9c01980f5001e 0x2c03a802f0bde 0x160c1d8812107b6 0x1d2c7e383e08067))) (q (q (w 0x231c4c688c90c9e 0x1ce1aa862d03b6 0x2fe1f084d70e5d 0x49e447829f121d) (w 0x49e093898d11ad 0x49c0f3c0011199 0xc2403980bf0c9e 0x176436382c306aa)) (q (w 0x18b401985ef0be2 0x160c37381fb0bae 0x41c017807d00ea 0x135c1f040738586) (w 0xd5408340bf8c9e 0x21dc0008875131a 0x18b403e807310d6 0x1d40fd85d7017e)))) (q (q (q (w 0x160c16186c70066 0x63a039c30d0dce 0xc241738621068e 0xc340e88141097e) (w 0xcc039800f01ea 0x2c36382c30b06 0xa3c18683208017 0x3c7c1e04033817a)) (q (w 0xc34446802f0be2 0xce019802f0be2 0xa3c1868a6b10d1 0x2f400580331102) (w 0x2332019c02f0be2 0x13ec1dd40738256 0xce0198bda80fb 0x21aa039cf4500e5))) (q (q (w 0x1ca05ec8690022 0x232a039c0330016 0x37ac09040bf865e 0x14b413883e1069e) (w 0x12ac25c86ff0abe 0x3142308a870d7a 0x2c039830d017e 0xcc01785d900ea)) (q (w 0x1b9c2c182c30d8e 0x175c3978306820f 0x314177800f03f6 0x1d40058073017e) (w 0xcc01785d90bde 0x1b9c2c182c30d8e 0x7347c84127820e 0x158c394418f8d8e))))) (q (q (q (q (w 0x18841be422b8e46 0x194c18389e10456 0x12ac35982c30b8e 0x49c29684a30dce) (w 0x2c0198073017e 0xbc2ec80750d8e 0x84c5628ada8483 0x10e4052424b9bbe)) (q (w 0x92c43f424d810e 0xabc0148023049a 0x8ac0e8862105ce 0x7dc0fd89e1001e) (w 0x1acc12085d703ae 0x2fc29684ab0946 0x2c1848073061a 0x17642f785f100ea))) (q (q (w 0xb0c3638033005e 0x49c08386e70b06 0x7dc28689a88053 0x12e410c84cd0bae) (w 0x49c1ed80290ee6 0x1cc18680bf018a 0x17bc03a800b0612 0x1b1c019802f0bb2)) (q (w 0xa637385830586 0x7ec2eb874d060d 0x31429f82ef001e 0x1d40058073017e) (w 0x1b1c019802f0bb2 0x41c37385830586 0x3dc05b41278052 0x89458d89b305de)))) (q (q (q (w 0xa409384a30972 0xc3405f80c5020e 0x1d4005803300e6 0xb0c363802f0bb2) (w 0x1692005c5830dce 0x295446540299efe 0xa63628028805f 0x198420884bd13ad)) (q (w 0xe444a9873b04b2 0x1bb438683f10d96 0xfa44cc40339286 0xe5c1c9871304ae) (w 0x28f2039ccaf1742 0xe636e803b0072 0x370201dc1ab0409 0x37440f4407581b2))) (q (q (w 0x273a062c6131f76 0xfc44ea41078d2a 0x1b2c4a1870d0e22 0x1bb438784bd0dda) (w 0x49e4c68aab0822 0xe720f4c6c5196d 0x19fc23841f78dc2 0x8162cd843e83f7)) (q (w 0x8661c882370e19 0x8ae64b825f0991 0x3c12120c7631fd9 0xb340a5424b8a62) (w 0x9360d08f268297 0x5320a0c6c70281 0x1b5c7c7414d8e02 0x9c622f848c84b3)))))) (q (q (q (q (w 0x105a13ac461094d 0x1b7403642818a7e 0x18e371806280db 0x1e12131c2630bb5) (w 0x179473842938ed2 0xb3636e8414855f 0x2a720d9c5df0365 0x33416c42df8da6)) (q (w 0xb6636d8e46819b 0x18f2170c35b188d 0x33cc63e42ff8db6 0xc862f183448603) (w 0x9ca00ac6dd0029 0x1b5c04142738bba 0x21d407088a08107 0x1f342fe8d46864f))) (q (q (w 0xcce1d284690e26 0x32ca19ac05f00e9 0xa3468a4337889a 0x173c13081bc8677) (w 0x1c047f141bd8d02 0x17f476443458ec2 0xdae784866286a7 0x173a1cec58d0cc5)) (q (w 0x1b7c3588a0504c2 0xd1463a8a02873f 0xeae3b085d90c86 0x8044a683030ea5) (w 0x9c3808529043e 0x10f41dc800907c2 0xb040e38687086e 0x37744a882a30c2e)))) (w 0x1d842ec82290756 0x403 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980287575),(1,6980034645),(3,33852062992223840661471248),(5,127008962437301),(8,16979255381),(9,17593931079685),(10,252570296601175567708568535080),(11,247727118711201797),(16,62871669684270893737582734),(18,8560320698775009042565),(20,71335183677961896652873934),(22,391848905400459289),(23,14227513394),(24,633901773564567340621071032340),(25,572025878998425662),(28,391843405627465735),(29,77379554463065167384551569),(30,8412530502476195242009),(33,70126220505415531740192793),(34,67103352950413652806238343),(35,9076843046387410083975),(36,633902377990552206066352316566),(38,15436669071),(41,1148550411634647175),(43,144128933447737351),(48,38386604798989819204124676),(49,9408924972660920164535),(50,84122438606985),(51,68727664812117),(54,391843407506776071),(57,37782326469235226186358816),(58,29138735996936),(61,139103321989303),(62,8389304345),(63,12953264168),(64,7674566190327542120583),(65,21103786592985056144139077716493352964),(69,74356280566225577106915463),(70,123708950913159),(72,549707644132965457773498335366),(73,117110136283270),(74,756683904383131668),(75,1148557008100139191),(76,9076811516241478590662),(77,238708374114566149),(78,38387232159450402956697625),(79,973056537805918691487539101734),(81,12214247444),(84,68009752068149049088393352),(87,16108011625),(88,16980295892),(89,106106496385048),(90,414377896640176147),(91,9335083925129450070164),(93,69823915677937673894011027),(94,1139528367697231896),(95,14363033704),(97,100067639189659),(98,76473561187227784720392404),(102,29139474259987),(117,131406270963916),(121,53330676359185),(131,572024777003687974),(132,1085494519158989007),(133,12818325529),(135,609136020754357694537386868870),(136,549711270910478344856752283790),(138,3874280177923510427670),(141,76472970819351584565772492),(144,8449626711987857039533),(147,4686036006255144214590),(158,50583239565332),(159,1148557009174143191),(160,8707894651364685815941),(161,864774697848930337),(164,5111761501465224958596606862622853),(165,118210050556051),(166,9445881507354026451127),(167,77380144848943670346965168),(169,9445746397716005126289),(172,968378385771675814),(173,16980295765),(174,119860794851527),(176,463901001746030614),(178,9445872500154771898583),(179,17531453724441157293981700),(181,8302021240249244057760),(185,8302025743848468381841),(186,4685909891718528278569),(187,549710667369788644338594611334),(196,4362412049),(199,9335083949869669720237),(200,436871705521192977),(202,68010194893606654997430422),(203,98966247743509),(210,13429734148748914237484),(211,12282175552),(217,463926289976598566),(220,2028456381579334911292541568876550),(221,4612194985665198686249),(222,40878649520431437027892218338399928488),(223,77078356133924276428005582),(224,14315123785353289572356),(234,16979255380),(237,1139528366354661440),(241,468430989786751023),(242,463918594066161671),(243,16980295893),(244,75566940564456010818404530),(245,727940178934492593807220351012),(247,1139534415212847257),(249,30240126844950),(251,1148541614467752086),(252,144128933514870791),(253,27808430148951558582378502),(256,9408924968811354234985),(258,74357239914028594581651601),(260,4685981958111276490793),(261,4649079440771954163756),(268,563017027993190445),(269,9408884439714182652111),(270,14610384306913283522592),(274,1148557008301646014),(275,30528771529027800646492180),(277,4686036009553142407215),(282,626471413208899039531325980860),(284,8892375604550803300525),(286,69219305189674169868632270),(287,33854018585804027250196524),(288,140203907473601),(289,66800826099900788803485832),(291,9372085527155850346583),(293,123709488275639),(294,1013423728363749521),(297,972894631259168916),(300,69825297080375),(301,906210496653208166023113195598),(305,9445818460806795747517),(306,15905824860),(307,15053106167432971141196),(310,27808430148951556166459412),(311,5192928280801130306443336580513926),(312,9076811514592278274183),(313,35667112162828185403334663),(314,9076770979995400216723),(317,968374535534575763),(320,9445881502405955821775),(322,508942495712141344),(324,11342651444),(329,76473450484232698465886397),(330,1139528367697477686),(331,12953395252),(334,1139543212245393585),(335,62126769381401),(340,131945757745177),(343,495452588557656105),(344,131956429430928),(345,963875880353570880),(358,15089860038491833032708),(361,37480722248663321169739820),(364,4058752127205888016406),(367,4685981958661636407358),(368,292764215503224854),(370,38387490341792246518718486),(373,4612194985115174682670),(374,864726316451528728),(375,76473007717344430653874309),(376,139103254085719),(377,34088551759894),(381,9408979023553701355727),(382,1148540514956067020),(383,3837386691972967055367),(384,4990042280206309504203040901742740),(386,772461571086626475855630899801196590480888147507484606468),(394,3542202753600629358668),(396,572017630178107414),(397,65289853238766846809251877),(400,38387748713329258184122390),(401,255036504018761268568699232277),(403,9297969744653746610197),(404,5963285945831363350983996258435077),(405,9076622334260735811609),(406,69825498456119),(407,14362148949),(408,549473243359535130),(409,70126146709430938404036629),(410,29139809804305),(411,68725315903556),(413,35738288988177),(415,9076897086833086128283),(416,12953509940),(417,106115557138606),(418,1148550411634614491),(421,1148557009375502524),(422,314470321470442572765213671500),(424,2393537284609615506236186422321158),(425,15905841277),(436,50583239294995),(437,2535603288052584532427574646292558),(438,12953575596),(440,12953264182),(443,126457864577158),(444,1819516376227176480),(446,12819292332),(447,68725651447828),(448,2398315442904628363270),(450,10268180532),(454,9445881516150320717996),(455,29319845709412071960158228),(460,131945757745184),(462,2576175536411280860074305299005516),(463,77078282337941882249027756),(464,9445746394417134698689),(468,76471679385047216569876486),(470,77379554490087315038904480),(479,77379554490088964776173728),(480,8389304340),(484,9076798001593970188423),(489,8389492787),(490,8389492821),(491,10201243669),(492,224306412503116),(499,4612235519711716900941),(501,46734747738132),(503,83569393803297),(507,15089828488003660734473),(509,1148536114761842854),(510,14228693133),(517,508966138500735024),(524,238713322386694149),(525,9003096602489420095684),(529,1148541614803255489),(533,123709488152729),(535,1824004580007124998),(541,1837530776884461600),(543,123709689569425),(546,46730922082312),(547,495452590638030889),(548,4686036006804833181781),(555,33853944789819433645621292),(563,73752777022235678772707524),(572,972894630654484501),(576,604187585475324561788092661965),(578,4612194980714175078420),(580,68725651185689),(581,121504423911449),(583,9408924972110761935017),(585,51682885550102),(588,1153060608667254972),(593,999917878962077846),(596,3557179417),(605,1153061707239112815),(609,52232909922324),(610,1148557009375387829),(614,1076479072627450006),(618,631423777459952433327488295118),(623,4686036006805034360880),(627,35667149065325183559393312),(633,563005484932964393),(647,5192920848324896149784143857287328),(653,572024229798355023),(657,563003285104599072),(675,292184680348143175578266746956),(678,34155475169369098644021280),(679,4169428067156857503780),(681,1040453574210543748),(683,8523409190731657134287),(694,77380144799408472895103136),(701,9445818456958974992544),(704,9408979020803647176885),(708,8254824484),(709,59927746158624),(711,3557064729),(713,68727060791341),(715,101553901355201108105232400),(716,19608181904555911388413609633325957126),(717,9076811514592278274198),(719,990910679572979859),(724,1062977070777794724),(727,314454301432251563378183651334),(729,77077913376038260135559344),(730,563003285440143392),(732,8449622214436684669076),(744,572025879535558743),(746,563007134804615245),(752,118207634522244),(756,1085491219684565185),(763,8523368657785120546951),(765,16624611785777595736539140),(768,628949711360505988119847649435),(769,999917328870719671),(773,819738700769837077),(775,68726725247027),(776,8191327264458147291289),(786,9408924972111030304974),(787,9408965510005369061569),(789,77078319244940828349309135),(792,563012082741321796),(806,9408979014206107541697),(810,7674764375102714142865),(811,77078356178959722744570049),(813,4888645092304779248445423617441966),(827,2140029502324100734982),(828,9408979020804720935127),(829,1148557009375387855),(834,9408924967162288283820),(836,8523368657784918950023),(837,572010483352526873),(839,69825297104947),(849,8892402629996791210129),(851,1031446924644491461),(854,604183958402677279225192030418),(859,9408924972110560370878),(860,1148557009375371469),(876,77380661434359821083853020),(889,1837538475210555468),(891,77078356160951921304895701),(892,77078245457959033134047404),(907,1148557009375387838),(914,38387564205356125113475110),(915,46733204037657),(917,46732935602201),(927,9335151509363249086651),(928,9408947495606255362220),(929,77682892848727232232439986),(930,14362787959),(938,1153061708313116862),(939,113260906021007),(955,213856219611140),(956,53332018872340),(957,216055242866692),(958,218254266122244),(959,414377898519330836),(960,213858904293420),(961,222652312633348),(963,224851335888900),(965,885524789128048197636),(968,468412297619251205),(971,3318029),(973,1157494381789184064),(974,3172948079714691497988),(975,3252503),(976,2393537277658033766501095275806724),(978,3350807),(980,247607655189279776114624053254),(984,3252517),(989,3252519),(991,216057927548972),(992,1153061708514320556),(993,217707194990636),(995,222105241501740),(996,224854020571180),(997,468396903785209861),(998,68725651185700),(1000,22542136057861),(1002,31434395847454167855718408),(1003,3187007),(1005,4612176966318283071541),(1007,3350847),(1008,9445872508950864920789),(1011,3252549),(1012,3318085),(1014,633902378470275654319527960798),(1016,3252551),(1021,218259904036963),(1022,217709342736460),(1023,224307217989731),(1026,1040457421158785193),(1029,3318097),(1033,1148555359436914863),(1034,3318111),(1037,4686022498755535159343),(1038,4686022498754461556768),(1039,69823350923296),(1044,2990417),(1049,69218973125751843936706610),(1053,468429891147571241),(1054,15301681193),(1055,1955562061586669551620),(1056,1955562061588078952454),(1058,292763115857379348),(1163,382835107532316694),(1164,572025880072405054),(1165,1153061708514058335),(1166,563009333223923780),(1171,35667149065308140458000406),(1172,1071984270166614182),(1175,77380144857964065217847501),(1176,1153061708313116883),(1178,572017629976780822),(1180,531458844581601302),(1183,9408839395470833500310),(1184,140202162692249),(1185,8523849820),(1186,66498890031568349148127273),(1187,10268893316),(1191,1157557610485874752),(1192,15436906601),(1194,4353927054535982620742),(1196,8117540287063797440665),(1201,1148557007965921461),(1202,1148541614803321025),(1204,572024230804725807),(1205,17114325164),(1206,119307280056404),(1209,119307280056406),(1210,633901471665230462959920070780),(1213,30240126828564),(1214,1108009217821393049),(1215,572017632124526614),(1216,53332018757657),(1217,1085491219885859020),(1222,69827377872958),(1223,105014165512240),(1224,139103053717710),(1226,117108257234996),(1227,9445872508951536042172),(1228,3320765255823988736044),(1230,9408979023553701093565),(1231,8892267488468502978696),(1233,9445872513898734166197),(1234,990910129817165977),(1239,9445872508950931939516),(1241,140200551833772),(1244,572022030372397118),(1245,1139534415481462938),(1246,77380587521269540660576461),(1247,4685981960860726591535),(1248,9445881507353825247385),(1249,572019281996005438),(1252,8389607521),(1255,571992890495352870),(1256,62126769250321),(1259,33854018585810625662386222),(1260,9445881522749001547998),(1263,623995533130310267332200071364),(1264,139100905971886),(1265,347128892523393023435223972341593804652614),(1266,3691421732),(1268,4612194984565888819236),(1270,531458844581601318),(1271,571992890495377446),(1272,972895727079120967),(1275,69827377856604),(1278,2361467000100808409132),(1279,8855464076159572877366),(1280,633898146676441616215547707565),(1281,9445818464106941382829),(1282,140204578291884),(1283,4685909891719534927897),(1284,68727664943149),(1288,130300517498972),(1290,3579060193706555678737),(1291,38085258954455229361668140),(1292,563017029335531597),(1293,382836208453320729),(1294,68725651185684),(1295,35667370430758767011749926),(1297,563009334029361220),(1298,8389361747),(1299,68725651447876),(1301,29319956398883712532529156),(1302,30829305680793252013326340),(1303,53332622876704),(1304,68725987065881),(1306,247720521641435143),(1308,1004420926618452022),(1309,9002984002601855197205),(1311,8560320698775009263749),(1313,563017031214735452),(1314,1148555359906676919),(1316,8389361715),(1318,75566940623001156706558099),(1319,1148553160883421371),(1320,53332153114644),(1321,9408979022453518598337),(1322,5704687666),(1323,999917329071923353),(1324,4649007398023202455628),(1325,968391031027835033),(1328,554007631661555782),(1331,68010194893611054185111712),(1332,9002984003701568995476),(1333,4362469401),(1334,10805059646),(1335,8389607509),(1337,3691421716),(1340,9445818464106941358256),(1344,68725181661204),(1348,9408965501208202059959),(1349,79167588868105),(1352,2761029),(1353,8523849813),(1354,5192920848324896149784143857320140),(1359,77380144799411771631329440),(1360,9445746394417134698656),(1362,68727664943205),(1364,14832099453),(1365,69827377741886),(1368,15435898921),(1369,9445872513900143747260),(1370,8892375604549394137252),(1373,77380587521266241387331744),(1374,130303671771268),(1375,131956697014313),(1376,9408852906269715611798),(1380,56631627399206),(1381,9335151509363249086587),(1382,9408947495607329104049),(1385,1139534415213011092),(1386,139101174472878),(1387,68725181661237),(1390,77380661402831873436532908),(1391,3689754181594427990020),(1392,16106987561),(1393,9445881516150925017260),(1394,9261364533069014925476),(1395,37783101318059662709833774),(1396,9445881518899099713708),(1397,117108257235078),(1401,1080989267109158966),(1402,15301746793),(1403,1135039062794535017),(1405,77380144799411771899838671),(1406,9408924968811891458255),(1408,4169432557562009690129),(1409,55528894382121),(1411,33853944789827131569438764),(1414,508960090381459488),(1415,139101174472756),(1416,19608344260406572436115033634510094340),(1418,106115355779217),(1419,1787959290313760772),(1421,1148557008704381135),(1422,8389353557),(1423,1837530776884428881),(1424,1819489987478298665),(1428,69827377897573),(1430,8389492833),(1431,572024230804594735),(1432,463926292258414633),(1433,3173083187703512612868),(1435,571992889958408224),(1437,1004372544080232510),(1440,62126769381408),(1443,4648867771589467684908),(1444,37480722248671019093557292),(1448,5172633493308612027649046307143830),(1449,47832917008403),(1452,69825498669088),(1453,1112516666678870180),(1456,1153061709319692478),(1457,9445881522747390746814),(1458,106115690905654),(1460,391851654649405465),(1461,9003002018100078477460),(1464,508960089911697440),(1465,454893802491289620),(1466,140204712845505),(1467,13221855373),(1468,3837386691973973729321),(1469,35667149065325183895003177),(1470,1148557009375109293),(1472,77380661434362020106969276),(1473,8117540287063797440645),(1474,222652782518278),(1477,9408979023552426025150),(1480,4353895502397200211990),(1481,37782363340203724858834988),(1486,1040432131183337622),(1487,972895730905170070),(1488,8389361723),(1489,9408965508355497582782),(1491,38387232159441056772317225),(1492,3542180230654153293840),(1497,609134207365628273693404889238),(1498,9408947493957323702462),(1499,68725651152941),(1501,1148550409084174481),(1502,631425591586592153365460287678),(1503,14967038078),(1509,118209782145156),(1510,9408979020803646873781),(1513,60480052568102),(1514,1153061709319749815),(1515,999917878962077719),(1518,972895723387936791),(1519,9076798001594171441302),(1520,9408979020803647135934),(1523,5192923329947298464133601450786961),(1524,4353679326866038972454),(1525,468400752277233669),(1526,1004420927289540672),(1528,9445818439365111021713),(1529,4353900032388126400519),(1531,9445872508951535780027),(1532,9408974517205159870566),(1534,382828510462550021),(1535,77380144848956864553672879),(1536,30528771529027799841030148),(1540,77379185420048368298098742),(1541,53332488609824),(1542,1459212464192790532),(1543,17593863946245),(1544,68725987065888),(1545,1135029716073300092),(1546,860252403705200678),(1547,1085491219885859022),(1549,633902378211985201893505482950),(1550,1824027674583752780),(1552,1783495277937418316),(1554,572024230267830327),(1556,14967038156),(1558,563003284902903825),(1560,9076798001593969074199),(1561,9297978721614351212598),(1563,633902378470248625024578281678),(1564,67103352950434537419497510),(1565,8523395679932774531204),(1570,68725181661209),(1575,33853944789819434383802372),(1576,68726255427661),(1577,4706088535477877643381044008779910),(1578,463906499438460975),(1580,2089231806845254059076751080964100),(1581,35737148006417),(1583,454914145603756037),(1584,5172623582532897679568863211782182),(1585,131407076188294),(1586,1013431426489106636),(1587,123709890928846),(1588,14315177864286972772396),(1590,53332622876737),(1591,69823350890528),(1596,9445872513900143747292),(1603,609136020532996765652402487430),(1605,3689691126247949647876),(1610,9003096605238333579428),(1611,572025878461734974),(1614,9076770979996407218326),(1618,572019281391935567),(1619,9003002018649968648388),(1620,549711271242537766875483488391),(1623,563000535318634528),(1624,391858252256043033),(1626,34088551882774),(1628,9003002018649834406021),(1629,29139205824534),(1630,53329870921750),(1633,9445881516150320775343),(1636,8302025742199402438809),(1637,1148550411231920273),(1638,58035117810536893215408182),(1640,9445881521099398504670),(1641,6510092350),(1642,8302034753247350358097),(1643,9445881514501254799550),(1644,9445881516150522241214),(1645,5704704053),(1649,1153061708313141438),(1653,3691421721),(1657,9076770979996205965462),(1659,9002984002601856114836),(1661,9408879927867479834831),(1662,4686035998007800373303),(1664,9076798002144061571207),(1665,1080994217999245484),(1666,999917878962151559),(1667,9076838537839242788999),(1668,9335137996365948010660),(1670,9999654962),(1673,8523849825),(1675,1130525566757953671),(1677,7583834129),(1678,4362584089),(1679,572025879736934462),(1682,184665178586120209),(1684,77380661308244735987212496),(1685,77380144857966262831538351),(1688,69823350890544),(1692,633901773121827541580049457358),(1694,77379554490087314971697305),(1698,4169459613797343305769),(1701,6510092336),(1702,128108541542441),(1703,77380661380308926557970608),(1704,609136020754362200886062203014),(1706,563003285440184388),(1707,680108418610380838),(1708,9076622340864584368191),(1710,1108005919353659542),(1711,62126769553449),(1713,9335137994716412084412),(1714,7932955736241568268438),(1715,1148557009375502556),(1719,508966138500735047),(1720,292756517445337105),(1721,423386197419933718),(1722,55531041890345),(1724,1148550411634647206),(1725,1139532216055480524),(1727,68725986992196),(1729,119859586490514),(1731,67103426629303556386209934),(1732,16107503721),(1733,8302034750497363517593),(1735,1764713253186938012756388855562244),(1736,563000534513369133),(1738,391858251249369095),(1742,68725987065921),(1744,35735805804564),(1748,9335065929424987136153),(1750,1148557009375518910),(1751,62128917061649),(1752,1153061699789250623),(1754,9261373532570748764310),(1755,631423777755100336306609701014),(1756,9261373532570816012438),(1757,463926291520200745),(1758,68725986951200),(1762,9445746396616225054880),(1765,53330676416537),(1767,34088551882790),(1770,9408924968811555397777),(1771,9445881518899099844731),(1772,81917307691044),(1773,46732935602212),(1774,15436415081),(1775,83572547723273),(1776,968379483134885942),(1777,55529028624425),(1779,9408979023553500029150),(1782,531472589483352083),(1784,391843405828792327),(1786,391843405828882440),(1790,139103322218702),(1794,116560313360519),(1795,391835709717291015),(1797,309515236103133249538357248004),(1798,47832447107091),(1800,423386197419933721),(1804,17047142519),(1805,16107995241),(1807,9408852905719624155286),(1808,508963937866604583),(1809,1139534415213011140),(1811,6510256181),(1813,9445881521098123124919),(1816,140204712927415),(1822,1475820599486753849348),(1829,999917878961954963),(1830,454892702778335252),(1831,17047535735),(1834,30225101070441715888963590),(1836,1144013269787967508),(1838,34156250045217882449068076),(1840,1783478785128718412),(1841,29140413947945),(1842,8389304373),(1844,8117526774614708363397),(1846,563003285440184340),(1847,572025878663061566),(1848,4058752127206894788649),(1849,9076870068535266394247),(1851,1139534415213011077),(1852,463904850171043881),(1853,463901001410486280),(1855,69827377872990),(1860,13745371881480),(1862,3689691127350883926025),(1865,4501537032623068954643),(1866,572008833883758630),(1867,9999671349),(1868,4686004449718382747689),(1869,468430991934283783),(1870,28715308994614063085436932),(1872,53330676531248),(1873,4686004471159463534630),(1874,9408979022453518639324),(1877,38387232159450402621153321),(1884,68726725238869),(1886,35738289045529),(1887,8227819878902483312678),(1888,463904850170945558),(1890,126457663250599),(1891,9408979023553701388513),(1892,8523849836),(1893,162179173105668),(1894,1157564208629399648),(1896,68725986951193),(1897,17531453733450004876681220),(1898,68725584339012),(1899,29140078370836),(1900,3837377684775725506565),(1905,3837206520499544596488),(1907,1130507972356915350),(1908,15053106176229332729888),(1909,1842020078028251140),(1911,13429788191944442781740),(1913,508967238012370989),(1914,1067408640581115924),(1915,53330676531225),(1916,423386199433338905),(1917,1148557009375518901),(1919,62128917159968),(1923,1819524072808636460),(1924,563017029469773901),(1928,8191286718314249896081),(1931,9408924972111030116527),(1932,65287897906426778783719557),(1934,4353724369459785146409),(1936,391835709247488007),(1940,15302197353),(1944,4686036009552672604239),(1951,68727664844845),(1952,116562259910788),(1958,184661330094096391),(1959,9335083949870810767524),(1960,15435898981),(1962,3689713644246086500356),(1964,508963937866588197),(1966,8389492795),(1968,20605305822063862181305002000046735396),(1972,722988418703555085364703068164),(1976,3959857172),(1977,55528894308372),(1982,35187996393496),(1983,1031444175731146949),(1986,139103321440310),(1987,572019281391763503),(1989,12953264180),(1990,12952436760),(1994,68916446482411162749247630),(1995,35737148137504),(1998,382836208453361669),(2000,572022029969711126),(2001,1139537711398584407),(2002,3624304664),(2003,4295393304),(2004,62128917061673),(2007,1823986987552522244),(2013,9003096605238333579460),(2014,436896996301938708),(2021,98530332310453589293457414),(2026,9445872508951536099516),(2031,77380144848951916751347888),(2039,1008889885857603637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8043b085370719 0x281210fc4650006 0x33443aa8f291e2e 0xb063b08643091e) (w 0x14dc3b0896b0ea9 0xc0e00184650402 0xc232820112d5 0x7246ed88948757)) (q (w 0x25446ee83bb835e 0x804160821f114e 0xf2e001853708ca 0x9c339800918a5) (w 0xf2c5ad85a70772 0xeac56e869f0d56 0x377410f87610bb2 0x80429b82c112a2))) (q (q (w 0xc0c325800308ca 0x15c40ce84b48607 0x1d8421e84870aee 0xeae23285370606) (w 0xeac1fc83bb0b51 0x254445383030c2a 0x87c29b82c11bba 0xc2ec84650402)) (q (w 0x225456b88d68403 0x2bc008844d100a 0xc1008d891c36 0x4419b88d68403) (w 0x235a100c201074a 0x2c44a421f8022 0xf62181c8a70583 0x96e41b825b0a3a)))) (q (q (q (w 0x3c2458e84fb0739 0x80446c8f310dda 0x1134008800311ae 0x1bcc12d42018d9e) (w 0x23d46dd88f684b7 0x1bbc25e870e866f 0x23ac00888de873b 0xee611985948757)) (q (w 0x1ba40068125021d 0x22ec10088bc821f 0xeee5f4820e824b 0x34021e5c11d001d) (w 0x6f21e6c6e10a5e 0x1b940e881c91e82 0x17bc7dd8c950b06 0x37c09b41bd8d8e))) (q (q (w 0xeb455043cf80ba 0x447043ad8a62 0x130c18a43dd8022 0xf761ee88ec87f3) (w 0xffe206840f1cfd 0xefa201c1571285 0xa042bc43bf8a56 0x15d41fa85788823)) (q (w 0x105e3288a04882b 0x10862f181df0e49 0x1b342f281df124d 0x14642dd897e8873) (w 0x1d4a04ec105013a 0x29a231c7010a7a 0xdc01c40a78802 0x1006730843a8073))))) (q (q (q (q (w 0x3322239c77d0f0e 0x30e223ec45b09fe 0x2b02241cba7077a 0x1236258811308c2) (w 0xfde09a83f70275 0x144c1ec8b1f0a45 0x8aa247cee90a2e 0xdec35b44918a32)) (q (w 0x129e2a1874e893f 0x27da25ac6d51e61 0x100c09c44b789ba 0xf643068eb88807) (w 0x14b46c543d99056 0x1d940a644bf878e 0x12609580488983 0x942264c6fb0ee9))) (q (q (w 0x14646ce425187fa 0x13d4039855a87fb 0x132e37189e280e7 0x13c42a883e90e15) (w 0xbe461885c0899f 0x134634d844b0d2e 0xcc2269c35b0f01 0x1892198c6f506c2)) (q (w 0x2746b942418482 0x1854340409d822a 0x10a428b8550822b 0x1ce0c6807289af) (w 0x120a127c24f1579 0x120e1ae81df0bca 0x21aa172c10505c9 0x155445e8187062e)))) (q (q (q (w 0xc5e47484ef18da 0x2a7a1ddc1d90775 0xa4c39144d98a66 0xd0e1a188948527) (w 0x260a286cdad11d9 0x41c612451389fe 0x235a083c35d03be 0x4cc10845238002)) (q (w 0x151607e8c588a4b 0x8e62c185ef0471 0xe8a2a5c1df05b1 0x1d4a152c349054a) (w 0x26f22afc6df0e02 0x1bc18e45638ece 0x2c460406f828a 0x474344400b912a))) (q (q (w 0x15a615f85fa8acf 0x151e28c8f310a8d 0x25ea2b5cb171841 0x3f408085af0a4a) (w 0x1b444f6816106c2 0x6bc6ec416183be 0x124e1ff84928a4b 0x313a2b7c4dd09e5)) (q (w 0x32c515457187da 0xf940808e9c8b1b 0x4ec228844f0032 0x260451781350ab6) (w 0x61c27780db0ef2 0xf96204855a8033 0x2922113cc0b044d 0x180a227c4a909ea)))))) (q (q (q (q (q (w 0xfc463445958a82 0x3b5c76481b70eee 0x3642c78f211cb2 0xaec74945a1912a) (w 0x171e297838c8b8b 0x174e43a8e6510d1 0x176e36786cd11d9 0x239a2efce6511b5)) (q (w 0x16822f1c8f30402 0x6d444a84a90576 0x80447044a98b1e 0xab4054458f91da) (w 0x21446ef80748153 0x1d41a986a280eb 0x219c46c8e7f0c5a 0x12cc44a85110a6e))) (q (q (w 0x21fc2b683090aee 0x235c3b6830f0346 0x2354282843d00f6 0x53466c83e080eb) (w 0x12a443f414d8eda 0xdcc0a688d9061e 0x233403d88d710ce 0x235403a8309112a)) (q (w 0x235a03ac24b0622 0x232c0a6c07b1cca 0x2b5203ac0750682 0x2540cf8bf1133e) (w 0x36409d8055061e 0xc2444a88670ed2 0xdcc0c3855b084e 0x2342156c8cf10ce)))) (q (q (q (w 0x21fc4cb84991dea 0xc3c3b4887f0752 0x61c09a813b006e 0x1374184889501b2) (w 0xab64678867055a 0xb6a184c6c516d5 0xdce76483538476 0x235c1d4c44f10cd)) (q (w 0x233c46a8311055a 0x1832156c34100ea 0x10d61f484351052 0x89a254c2f111d1) (w 0xed41f0422789de 0x14a6294855e8b43 0x15ca1e9c3d305ad 0x816298812b040a))) (q (q (w 0x123a2afc56f1289 0xf444a43f787ee 0x123e2ff89e8807b 0x15be46b8fa31199) (w 0xb1e16380ed05cd 0x522fdc3570725 0xfc1a8461f84aa 0xd4615b82f705ea)) (q (w 0xbde17b856905e5 0x3c722b4c64f19ad 0xf2c61d463d8dae 0xf2c0898c3a8797) (w 0x190608c8b9e8797 0x17fc511831b091d 0x123e1ae863c8637 0x116c0f482dd0e51))))) (q (q (q (q (w 0x276216ec6fd0a06 0x7ea31ec64f0a7e 0x61c11341fb9916 0x19164c88a52844f) (w 0x84a32cc1a30759 0x55c16b46618cca 0x198e15b8c6f1286 0x19be1ef83db1529)) (q (w 0x19c645989d11099 0x153a339c44d1aa9 0xd5c269454f83be 0x19fe7bf847a89a7) (w 0x1df472a86090ff9 0x1bbc06880e31b2a 0x1c3c53987130d26 0x2982340c2b71b22))) (q (q (w 0x1b44340870f080e 0x1a0c3758a10880f 0x10f42b146938e9e 0x192c69587508ac7) (w 0x1a8e0cc8f188d3f 0xf7e1ef853909a9 0x2b9226ac4e10aa9 0x1b1424044e18d42)) (q (w 0x18dc597866a8903 0x61406c88448d5f 0x1c3411985888de7 0x2252119c58b072e) (w 0xb4416741c5838a 0xd261a48894859f 0x3e2173c2e71129 0x3b444a40f985a2)))) (q (q (q (w 0x3be077889481db 0x225207ac0f51129 0x1b0c44a42e385c6 0x162e36488948b13) (w 0x2252361c6c71129 0xc3444a430b8616 0xb0e1618894861b 0x2252162c2c51129)) (q (w 0x72444a4347868e 0x7360e688948393 0xc920e8c1d11129 0xb4418f432585a2) (w 0xc76168831c863f 0x22520e9c2d103a5 0x256444a434f869e 0x30e16880c28d8f))) (q (q (w 0x2252364ca5b1129 0x2f3444a46f593c2 0x1c1e5be88948e0b 0x2252262c4c51129) (w 0x268c44a471192c6 0x1c6e5c188948e33 0x2252392cda91129 0x24c44a472f934a)) (q (w 0x1cc61688e048127 0x2252399ce691129 0x160444a4735999a 0x65e16881968b03) (w 0x91a39bcefb1129 0x50444a424785a2 0x167e2cf88948283 0x2252193c2d1064d))))))) (q (q (q (q (q (q (w 0xbbc44a41218242 0x2de05b889485df 0x22520c7c18f1129 0x6f444a447d88fa) (w 0xc5e18b8894837b 0x1ba152c2a51129 0xb1c44a406f85a2 0xb46168856e858f)) (q (w 0x225211cc2391129 0x12c41ef42dd85ba 0x1ce60808f4c8adf 0xf3c02e801f0fa9) (w 0x4de58b8136879f 0xadc17c8e991da5 0x1a1c1f985a88e7b 0xd8439e43f38c2a))) (q (q (w 0x1cf60da81b113da 0x1dac55d8dc507c1 0x1d6426487548e8f 0x13d434044c98dbe) (w 0x145c20385508d03 0x19fa203c4f50d02 0x1a0625684590d8a 0x2f7a32ac6550685)) (q (w 0xd7468e47498dc2 0x2aac274834c8e97 0x250a1a6c943131a 0xb621a6c34d09fa) (w 0x27da16cc1df05ca 0x1a645bc42e589fa 0x8dc1dc474d85ea 0x1c0429c874e846f)))) (q (q (q (w 0x1ec45343b98dc2 0x33cc2cd8f7e8e9f 0x1d4622c84ad1c46 0x10423b9c2c10079) (w 0x62c61644118a5e 0xbe417f879c8317 0x1d323bcc69b08a2 0x39c23a6c1df0db6)) (q (w 0x12ee3a683550976 0x27ba3c2c1190955 0x16410a478983be 0x70626981c08f1b) (w 0x3a6074835113ca 0x13b450e83331afd 0x97412f89ec8667 0x17b413e866b0da2))) (q (q (w 0x10415f810c84bb 0x17943a689cf05e6 0x1f0c11f879f03be 0x1bac4e4423f86ba) (w 0x116e22d83e08f1f 0xb62028c0510115 0x2ed2045c1050bca 0x9942d442d98d56)) (q (w 0x16762ce82e684cb 0x16a638e8bff0de9 0x195414d8085014d 0x11ca042c19f0686) (w 0x8c12140a78196 0x1d8466c429b810e 0x125408283648cab 0x275c12d84530fbe))))) (q (q (q (q (w 0x1cc2048d9c84b7 0x1ce38786ef0ab6 0x3e1a0a9c44102a5 0xd5465a436586be) (w 0x1d8449783e088a7 0x1aae2f78643068a 0xd42308c4b10c21 0x39c09e435181c2)) (q (w 0x295434d80308ddf 0x1340be403181ce 0x27b401f89388e3b 0xadc6c880e8807f) (w 0x3642074ca1d0da2 0x11341b547938d2a 0x1f6c6bf436b843e 0x1c8a3cac4ed0e26))) (q (q (w 0x162431081cd09c2 0x2142310cb0f06da 0x26ba04ac0950306 0x68c6e241838a12) (w 0x79a3ccc76b0a0e 0x1e663cc879d895a 0x1e64058c1ef0161 0x1cac465479f90ce)) (q (w 0x1962395c79f0f32 0x65c43447998ed6 0x2c60588a7301b2 0x59469c87990235) (w 0x44668459095a 0x2c6395876b0162 0x1e743a3411b9f16 0x141c38c86fd161e)))) (q (q (q (w 0x232c05881a30ed6 0x2c3c0d18746832f 0x1cae3b581650162 0x3ec6ef844510cd) (w 0xa5c209887f0946 0x46c0cb80b10742 0x5941f0803b0a5a 0xee3b5872b0a12)) (q (w 0x8ba1d0c0b1052d 0x861ed80210112 0x840e68251031d 0x1c8c35886ff162a) (w 0x3da010c589161e 0x252044c0b90536 0x300204ac86707ae 0x219c1eb8c5f0e72))) (q (q (w 0xe8443f811b11a2 0x2e620284dd032e 0xcf4044859d067d 0xe8c0bd849b162a) (w 0x18840438021049a 0x11b41d2844b012a 0x15742b284dd08e2 0x162423283d70ac2)) (q (w 0x2c405c876b161e 0xe8401d81970236 0x86284850107c2 0x2cea01dc1ab0129) (w 0x10fc5f3857706aa 0x2c3c2c4803b012a 0x1dac38c86fd0dd6 0x1b44010871111b2)))))) (q (q (q (q (q (w 0x65c08d80b10742 0x1662010c19702b6 0x1b4415b8005015a 0x7d41c18d64800b) (w 0x28ec387403b825a 0x256185887e8113 0x1dda058c35d0065 0x22a205cc0fd0202)) (q (w 0x4447940f79866 0x399445440fd91ce 0x22a410088aa8237 0x168455a417b915a) (w 0x1ec455419787c2 0x137405a41f58042 0x2e842c987c6816b 0x21fa128c0d30f06))) (q (q (w 0xab445341c98392 0xc2e339821e8537 0xa19ec2011195 0x135c175433f8bda) (w 0xa175c4f50e26 0x22453943838bca 0x86c35886268113 0x150c24f43a18a7e)) (q (w 0x111630f89ec880b 0x126e37d86e1094d 0xe4c3798257107d 0x4ec09a8397006e) (w 0xc34433403781b2 0x61443644a7830a 0x39dc46744d7831a 0x140622c8d01001e)))) (q (q (q (w 0x2e020c1c7670305 0x414a45098df6 0x138439442959156 0x15763b08d288a7f) (w 0x35621cec39d09a9 0x162c16344d58dd2 0x15862a08d04858f 0x2a22b2c6d71d31)) (q (w 0xf6c24040a98882 0x120636f863c8883 0x5ca1efc6e107bd 0x1afc06241738342) (w 0x15de37d8656818b 0x43a115c6d50455 0x1b54248410f88c2 0x12463b085c688c3))) (q (q (w 0x15ba224c449043d 0x1b4401f456f8dc2 0x164e58e821e807f 0xc822ccc6db124d) (w 0x1bb44b443218da6 0x81637482048b3b 0xb72149c7690525 0x1c7c2d442dd8b12)) (q (w 0x171e0da8d8e8b53 0x1342139c57f04e5 0xa8443f44d18d1a 0xa8e151887e8543) (w 0x21fa0e2c1c510fd 0x17d443f42ab8556 0x17c62f8887e8beb 0x21fa2f9c5f310fd))))) (q (q (q (q (w 0xa5c43f430f861e 0xa6614c887e852f 0x21fa10bc21710fd 0xc4c43f406b80d6) (w 0x7b60f6887e8627 0x21fa0f8c1f110fd 0x72c43f41c7838e 0xa26144887e8397)) (q (w 0x7fa0fec20303f9 0x80c0e941ff8406 0x17e610185f883a7 0xc92038c20300e1) (w 0x80c18e43258406 0x89e06d82268407 0x8fa18ec6d50a8d 0x17f4307423f857a))) (q (q (w 0x169412481d28a8f 0x14942d541d38b56 0x149613481fc8493 0x27f22d2c6c50b59) (w 0x1adc137437386e6 0x2cbc003426f86f6 0x16b627a8072800f 0x9cc273877d0439)) (q (w 0x964207825a843b 0x11842e88a07099e 0x1bb428c8cfd1cde 0x96e30482e484b3) (w 0x1e4150806b0155 0x9ce2c582e68157 0xde06c809b006d 0x7f42f9409b830a)))) (q (q (q (w 0x190c35885cd0bae 0x194426441fd99a2 0xda43c142e78712 0xa641174389885e) (w 0x1343c242998546 0x150c5a8817d0d66 0x133e276871288c3 0x119a2e6c53111b5)) (q (w 0xec436288cd08b2 0x105c3a944678a0a 0x13a457344178eaa 0x17462f5855e89d3) (w 0x2e8a2ccc1df0b31 0x2de43168699182a 0x18260ef86db1ce2 0x187e53980c90635))) (q (q (w 0x28fa310cc871939 0x17c42c181cb8396 0x18f61db8a688c4f 0xb7a328c71d0945) (w 0x1b2216fc9c313e2 0x144474a4657876e 0x1882339c1df0906 0xbc447d462188b2)) (q (w 0x117430080c685e3 0x315422287a8818f 0x3c7401f839116a6 0x1116367835b056e) (w 0x117624b840d0929 0x23da24ac4a71681 0x23e447e88bf080a 0x125e5ba84a8880b)))))))) (q (q (q (q (q (q (q (w 0x12aa0a7c413029d 0x1b844ce46019fbe 0x303c51a877a8d1b 0x18fc1d1882f0302) (w 0x97c15f8355159a 0xbe4179862d081e 0x1b3432e84390a96 0x1314254425f83be)) (q (w 0xfd434f440f91f6 0x186428487210dea 0x3dca21cc5890df6 0xcdc5818bd30646) (w 0x2372191c8f711ea 0xc8c6b380310a06 0x39e4456838d0462 0x3344316835511ee))) (q (q (w 0x12a429c83b916c6 0xc447a43238df6 0x237407382db036e 0x19ec19183e10d72) (w 0xc647d840f0952 0x1bd41f0864b0771 0xc8e33d86e10872 0x140c207c6ef1175)) (q (w 0xc8c3468d6709ba 0x1ae420745098696 0x359c26e850907c2 0xd2c191868d0cf6) (w 0x1d2425c84a28647 0xba460443d187a2 0x126e321849a881f 0x4a43818ca90e91)))) (q (q (q (w 0x25d4609837b08c6 0x9ba006c6e1001a 0x127a094c0fb1826 0xef45bc426f9826) (w 0x127e0a7860088c7 0x14262c48b0f0e45 0x120636084810c89 0x3e12300c1df143d)) (q (w 0xef470f80fb196a 0x234446986cd12aa 0x4fc316822506aa 0x14b457d461992a2) (w 0x1a7e010874e8c8b 0x22ec010807b1151 0x1b4e7ea8d088d93 0x1b6e2fa81c90b52))) (q (q (w 0x1bce30982c10379 0x15bc2ae8afd182d 0xa8c343455d8962 0x19ba151c5f50c2e) (w 0xf346a8466f886e 0xe7a343c6e10a5e 0xe7e32185b31406 0x13820d5c1ab0549)) (q (w 0x73e31181cf076a 0x2643aa841d0d0d 0xa962978459095a 0x11fc1daccf718c9) (w 0x14a41f044e18126 0x24c470f45298ad2 0xbcc1de862d01f6 0x14bc0ef84bb0c02))))) (q (q (q (q (w 0x175c0278e1e8b67 0x190c49886df03fa 0x13e2978cd10d62 0xf8421e861d0d05) (w 0x34f2027c04f078e 0x14470f41fd8966 0x35340e7800f025a 0x1ad4248861d0cb6)) (q (w 0x2a24661810f0d66 0xf8421e86e30a5e 0x43e26083750caa 0x7f42b685130ae9) (w 0xf82096c4b30352 0x4b42b683bf0a6a 0x73e0d484b3025b 0x22a43058d251099))) (q (q (w 0x389c454449190c6 0x71c2d34513915a 0xa241898512838f 0x107402883d08a27) (w 0x129452284a30d76 0x18763718543070e 0x1dd409584b90df6 0xda311c513114e)) (q (w 0x76c05e865b8326 0x1dd405786230952 0x76e45380950a26 0x22ea05fc0af017d) (w 0xc45542b38566 0xe1c02445139152 0x229c0ed80498a86 0xcbe19788da83b7)))) (q (q (q (w 0xd4205fc1db017d 0x13b407441db86aa 0x336c46e40e98f2a 0x188e71388ca86a3) (w 0x219a341c289119e 0x2fc34186b58032 0x26642068954817f 0x199c77983f105a6)) (q (w 0xd5c1ad87590c5a 0xb4e25e851106aa 0x128205fc0bf1195 0x1d543598d1718c6) (w 0x233a25ec6e10ea6 0x13b403940bf817e 0x1a0e713828880e7 0xf7c371c43907c1))) (q (q (w 0x1bf63ad86e10cf6 0x12e405f8e27119a 0x187237fc6830006 0x1b8409585431b72) (w 0x315442285448c3b 0xc9c3938917002e 0xadc03988751212 0x64c0748874802f)) (q (w 0xcba00bc003002e 0x12e400b88a70c3a 0x5e37f86830006 0x21d2074c095114d) (w 0x8742b843278032 0x3b5475c80cf01be 0x234c4338a5904da 0x32bc2ad85550812)))))) (q (q (q (q (q (w 0x1b44001865d0b6a 0x3a419384d709da 0x2fc37f80170e5a 0x144456e40178d06) (w 0xfd4151826318da 0x359c1a5867b07c2 0x1b844a885d90eb6 0x235c10f88cd07be)) (q (w 0x37e4a885d90666 0x1bf446b84d700e5 0x183a039c4b901be 0x9fc12a82f5086a) (w 0xf643e4835b072a 0x16d4657855b0812 0xfbc2768ba10aaa 0x56c46b8095114e))) (q (q (w 0x3d4406f80730bb6 0x197434184b9002e 0x233c45c88cb017e 0x1ce18988b4802f) (w 0x1d740df82811381 0x39c53984b100e6 0x37e0858224817f 0x2332073c09b10e9)) (q (w 0x219a05fc201017e 0xd5445c80bf1a3a 0x80446688d7044a 0x387a05fc0171cca) (w 0x2d440be86b3009a 0x942085c6e10a5e 0x1a543488c5505fe 0x1f446b40e581ca)))) (q (q (q (w 0xa2443380df02b7 0x80446688b9017e 0x37f205fc8cb002e 0x186206fc6d905f6) (w 0x37f46b386d90d4a 0x14bc37088d705f6 0x5c05f87610e5a 0x87600b8201119a)) (q (w 0x19ec30d8dfd0931 0xce44dd42518ec2 0x94432583e1045e 0x89409f867b0306) (w 0x876732821c8307 0x235a128c4c51169 0x87405f8255898a 0xf845368414843b))) (q (q (w 0x15bc25e866f06aa 0x14bc05f87610962 0x2fe10e8709002e 0xfcc1f084371a9d) (w 0x98e3b085f50392 0x87413fc07d10cd 0x5c10088cd017e 0x2fe6fe86d8802f)) (q (w 0x1b84297876101bd 0x22e400b88ca81bf 0xdec08c8460802f 0x87600b86e10336) (w 0x229a140cb7510e9 0xbfe00b82a3861e 0x233a193cb7511ad 0x87417f832f8d6a))))) (q (q (q (q (w 0xbfe03f8016843b 0x12e41bd85430979 0x5c10e876305fe 0x1c3c1bd8dd6843b) (w 0xbe15b802e85ff 0x5c14b814d114e 0x1a340c1414d843a 0x8763168ba28307)) (q (w 0x12820a6c14d1195 0x294446743338d66 0x233403f886701c2 0xce6465814d002e) (w 0xce41adc33d1199 0x5e00b8297029a 0x1974396879b081d 0xce633d8dfc829b))) (q (q (w 0xf4a024c7750091 0x144a1efcf7108ae 0x21c21f7c8d71c62 0x3941e043f38032) (w 0xf02072c4fb14de 0xf521fac2510c16 0x6445a440f8bfe 0x2894736441591f6)) (q (w 0xe94132443589da 0x118627d8265944e 0x4c0af828b00ed 0x1e5c0c68eff1b96) (w 0x2332009c18d06f2 0x1b4445840778402 0x13c4586415f8d9a 0xde60c38efe8517)))) (q (q (q (w 0x233a24cccdb114d 0xfc72a44a19c4e 0xc4c43344c58382 0xb5c15a83fa89af) (w 0x5c0f884d701c2 0x128410088cd0932 0x135e0628d668933 0xfee0f8892907f5)) (q (w 0x1cb4463879b0935 0x86c60b449b8cba 0x14bc66886b1073e 0xf8210dc3450ec2) (w 0x190c3b183b90742 0x3a624c80e88743 0x24722a2c313114d 0x169c2d585fd074a))) (q (q (w 0x15be2c181c90d86 0x1d6c21c83b907c1 0x126414443b98cf6 0x1532074c0e9065e) (w 0x2dc42778c6d07ca 0x13ec2f8856e865f 0x306a1f2c499002e 0x1f4436456f8dbe)) (q (w 0x16d61dc88d68b57 0x29e41d045db8c86 0xaac3b186430be6 0x14bc3ae80be8557) (w 0x1d742c487ec817f 0x235c305c52f0dbe 0x186600b849901d2 0x126430c828904fd))))))) (q (q (q (q (q (q (w 0x2c6c6fe8ea48c33 0x3a424c80170b12 0x18741f288d68c3b 0xf9420788ea87cb) (w 0x186430e88d711de 0x1b8a1f2c0e90402 0x98a17dc76105f6 0x85e1a28d79042e)) (q (w 0x10f433e85fd07a9 0x85c31583e10ec2 0x17cc1a282fb11ae 0x5c36f83e50c86) (w 0x5e46580e90932 0x3a62f9864307f5 0x2b8c2b782991401 0x190c36f8537149e))) (q (q (w 0x85e3b083450be6 0x3ec1de8db50ea5 0x39e45c884bb06aa 0x2dd446142638dc2) (w 0xbee02488a48533 0x128c35983bd0c11 0xda21eac6e1094a 0x125c45f40d581aa)) (q (w 0x1d6426683d087cb 0x128c35986bb00a2 0xf521e8c6e1127e 0x9ac0ff43fb81f6) (w 0x1d7420881be84d7 0x35147778668837f 0x25ea207c62d1046 0x1bc40334411840e)))) (q (q (q (w 0x2a2401088a680cf 0x8941aa8d5f1172 0x235c00b84a10df6 0xcfc46688d51cca) (w 0x2d4224bc8d5002e 0x2d046af818106aa 0x12867d480168933 0xd54269840f1745)) (q (w 0xe5614783951f2e 0x872207c4a1119d 0x77c179854b06aa 0x3e2c20788b8843b) (w 0xa7c436440f892e 0x133600b840f0942 0xe3a269cc130ea9 0x13bc0c38eff01b6))) (q (q (w 0x13341f2840f10ce 0x231c1a08414871f 0x103c2668867071e 0x125c1c2438f892e) (w 0x28d417d43e58942 0x9b45fe80cf1c16 0x156c2c38429085a 0x1c242438865007a)) (q (w 0x16433042fb89da 0x29647058eb903c2 0x9b45fe8587019e 0x121c39680b3007a) (w 0x15542ad842d0852 0x22c20f0c4ed0bda 0x39720f0c1e10682 0x290c5e981b30de2))))) (q (q (q (q (w 0x4cc3c5440f95be 0x39c473d80ad0082 0x3ae432f86650a96 0x39b423587cb081e) (w 0x13b42f681df09a2 0x7ea020c431085a 0x2ff451a80cf0b0e 0x104438803d04da)) (q (w 0x15542ad8409085a 0x1b8424382fb03c2 0x2b60a1804189da 0x2b402081870165) (w 0x125c1c784a107ca 0xdec6304143802e 0x17b4370887103be 0x2b40a1818709da))) (q (q (w 0x125c00b83e50082 0x1062a184a1071e 0x3e2c056cb411171 0x50e4338017092e) (w 0x33c7058a35114d 0x10a42168bfd04da 0x1dcc01e855b0b0e 0x5c24384970286)) (q (w 0x106020838f09da 0x102067c3e510cd 0x10646780cf030e 0x182c112898f037d) (w 0xc347c588a511ae 0x1a442640cf8962 0x1140a28189001e 0x67408c83c10192)))) (q (q (q (w 0x5c452828f019e 0xc342468f8b0a5e 0x1a624b80410962 0x1262067c11907a9) (w 0x14bc3708ac10d66 0x230a0a1c4b10232 0x12c42978143019e 0x204c04840cf8bda)) (q (w 0xf1c359845f1b06 0x25f408c86a302ee 0xf2c00480ef0856 0x14bc3708017019e) (w 0x12c4034848d1f16 0x1040ce84970082 0x1a61bd84168013 0x33e431849510c9))) (q (q (w 0x12540a1c3411171 0x125c00b88a7037f 0x8941aa85b283c3 0x219407288d70eba) (w 0x3962f686d110e2 0x8941aa85b311a5 0x56c2f686d10eba 0x3ec2a540e581ca)) (q (w 0xd543aa862d0216 0x234c368852f0b66 0x78400480e50eca 0x39600b80410bda) (w 0x394433860b02b5 0x2624b80410012 0x5c00481810159 0x235400480410346)))))) (q (q (q (q (q (w 0x17941fd821c8013 0x1041de83328083 0x1062f286e10976 0x2332056c1190d45) (w 0x39600b8009067e 0x145c22e82cd0fd5 0x741f18adf075e 0x11ac1d28a5113be)) (q (w 0x160c16088b30b26 0x2afc27689070d86 0x23e42ec85e50bd6 0xc10f844d0022) (w 0x39447786cf0402 0x2600b84970012 0x232a008c4b907a1 0x1eb47b440098012))) (q (q (w 0x2e63e580b90266 0x84a072c1b50f15 0xaf45a3410b8f16 0x9aa099c2f305f2) (w 0x2fac6fa404b8096 0x1754219415b80ba 0x7861d7846e836b 0x233a0fdc50d11ad)) (q (w 0x534452421d9a96 0x30220a6c21f119a 0x874466879b064e 0x2432e872d043e) (w 0xe5a135ce65043b 0x9b613588a7094e 0x17ac47b82c111e9 0x18c45c42cd8bca)))) (q (q (q (w 0x22947c5886285f7 0xab417d88c2864f 0x17642f282fb914e 0xbfe3b182fe8667) (w 0x2439688a51472 0x75c630433f8dc2 0x2fb43b987351186 0xcfc1a082ed1bc2)) (q (w 0x121c176c0170e5a 0x5c13583330dc2 0x9b41aa80090cba 0x230a135c21d09da) (w 0x399445382ad0016 0x233400185e50bd6 0x2432e801704d6 0x876467826d043a))) (q (q (w 0xbf2135c7171211 0x1d6c5f0867b0872 0x115a136c8d70dc2 0x133c6bf8e6307da) (w 0x1c4a17ec2b70f2a 0x6962768d7f034a 0x2b240d98ed90609 0x77c2238b310afe)) (q (w 0x9b466d821c860b 0xd54004821f119a 0x1c4c5f585708667 0xe3e276837f1afe) (w 0xf063c88beb08e1 0x1bc42c883bb168d 0x1c3c6bf87130d2a 0xe3e1c786d109da))))) (q (q (q (q (w 0xd9c3ec80d30ef5 0x1c4c11d820f03ba 0x88c27683c106fe 0x15c20eec38f0442) (w 0x10d46bf8713003a 0x7742f5823b89da 0x1f8c3eb836686ff 0x35fc38983ed075e)) (q (w 0x5c2f584ed0e5a 0x35fa111c2210446 0xdfc1118435003a 0x2432e872d03ba) (w 0xccc6a5821d002e 0xa9c087401d919e 0x1d8400b88b5118e 0x174c059410f8012))) (q (q (w 0x1d445c40b390ca 0x1d4c3758a6e83bb 0x804466852f0dc2 0x235c10ec0090ec2) (w 0x7410088cd044a 0x86c558401d86aa 0x176400480170447 0x14bc56e4225919a)) (q (w 0x233a199c7610dc2 0x235a1b3c01d1d42 0x1974396879b16c2 0xd9c45c437f8012) (w 0x39941a0833e871f 0xdfc1c788cf09da 0x3ec6db438f86ce 0x1d34179862d077a)))) (q (q (q (w 0xebe37081df0c02 0x1d521e8c01d0721 0xf565f083af17f2 0x1974396879b0a86) (w 0xf9636880170012 0x373c03380d502cd 0xbfc46143ed89da 0x22e217fc6e10012)) (q (w 0x101427682ff0d6e 0x2432e872d075e 0xf441f286d1002e 0x10121c7c01d071e) (w 0xebe7ce8e7907da 0x22ba1c7c543071d 0xdd446343fb97aa 0x5340044405916a))) (q (q (w 0x22920a6c72d16ca 0x103e5b28409870e 0x741c884158e5a 0x14c2924391871e) (w 0x1d6c47d40539af2 0xa6448440318062 0x126a14cc0171cf2 0xa6432189d904de)) (q (w 0x1974396879b0dc2 0x18b4300426f8012 0x3e3446b88c30cf2 0xc8c1bd88c68533) (w 0x1b4400b8299007a 0x2432e872d0f36 0xc004826f0bb6 0x3a32137c5430dc2))))))))) (q (q (q (q (q (q (q (q (w 0x183c50c846b0b22 0x134454080d30d2a 0x77c3a682f5041e 0x34e27686d11cf6) (w 0x2eca107c37b1185 0x1b843b18f8b1262 0x34c10786431172 0x7413786e10012)) (q (w 0x2fb2069c0fb002e 0xf0417b80d306f6 0x1cb413784ed075e 0xe3c00e80090cba) (w 0xd9c1c886d1002e 0x34e00188cd119e 0x23340a6c14d06fd 0x13b43e642998006))) (q (q (w 0xbde00b81b10532 0xbdc27686e105d9 0xc46688cf0532 0xf4420a80d307a2) (w 0x233413783e485db 0xadc731426f8006 0x1a145de82fe85ef 0xbfe3848009119a)) (q (w 0x25ac27688cd0a86 0x1a5437582f503be 0x7413784ed0e1e 0xc1e880d30462) (w 0x233c17686d1002e 0x1d54321810e81a7 0x243b08be10666 0x60c45c410f8a5e)))) (q (q (q (w 0x60c202810e8307 0xbb6732810f8012 0xc8e097830d064d 0xf041b486971621) (w 0x13ec6228ba101b6 0x8c408788c30d9a 0xc8c059862d0666 0x1d843aa864305da)) (q (w 0xc46681830a5e 0x34c1e880170012 0xe8c0c084908167 0xd0415383490356) (w 0x5c17683230166 0xf4446687610666 0x2ce00480d30006 0x1cb45b283d10812))) (q (q (w 0x8741ea40b38166 0x1b4400188cd0a5e 0x60e0048761002e 0x60c1bd83d11171) (w 0x2ce00e80d30166 0x2441e84d711ad 0x197417d40d3802e 0x5c2f285d90012)) (q (w 0x2e031800a8307 0x18e05983670305 0x60e3078a1908ad 0x2ca0d5cf8b07e5) (w 0x20f2153c0171562 0x744f681d71af2 0x18c36880170166 0xe82176c009054e))))) (q (q (q (q (w 0x6f445c82fb8c2a 0x3e2c43743238c86 0xc8c460803d0667 0x17ac2ec8009090e) (w 0x151c17a4323802e 0x35e436181d71f76 0xc2c27683a5107a 0xbb419188cd043e)) (q (w 0x1b444678367054e 0x74004806305d2 0x89200ec0170166 0x7600e80b30402) (w 0xc2031cab1002d 0x399400480171c4e 0x896004826d0167 0xc4112835519a5))) (q (q (w 0x692112c0170012 0x13b45d087811046 0xa9e18685aa834b 0x161c13c8283034a) (w 0x7400b80090cba 0x2cc11281a5115a 0x197400b82790506 0x2ce2c3801d0012)) (q (w 0xd045f68de10021 0x3994396833f061a 0x103c059814d09da 0x4646780b30e5a) (w 0x1a6415c83a71ec1 0x2ce0db8b031076 0x5c0188e2704a9 0x6342cb42258012)))) (q (q (q (w 0x2e846288b211016 0x9e414684ed034a 0x11a416d41a58506 0x23d419b81b709e6) (w 0x8940d288ad054e 0x74004865d002e 0xf47be42258022 0xc00b8e65054f)) (q (w 0x44112814d119e 0x31b428887048023 0x53646b80091c4e 0x2ac400180111199) (w 0x192c37a4011802e 0x896370834b0772 0xae60048cdb11ae 0x2dca131c54304c5))) (q (q (w 0x98c47f826b03b6 0x5c00186d10012 0x1d6c6f1890283b7 0x76e00b800903b6) (w 0x95600482b904aa 0x334c28883551985 0xd2c66d86f5062e 0x98e004875b0006)) (q (w 0x3b644178779013d 0x111c2bf803d0c7e 0x98c4758b311bc6 0x95447688d703be) (w 0x1cb413c82830062 0x1b4400e80090cba 0x27e00180170022 0xd541368cdb0021)))))) (q (q (q (q (q (w 0x27c466801104de 0x27e46780030012 0x19c1f6825705f9 0x9562768bb71f3a) (w 0x2432e81a50039 0xaf40c14263802e 0x2d1a0c1c6950d36 0x78c0c182f500ce)) (q (w 0x1b442768bb703be 0x60e0d588c280cf 0x78c0338c510609 0x1cb412a82630306) (w 0x5c00e80090cba 0x46008809f119e 0x242447689e50449 0x18c0084067843e))) (q (q (w 0x1b7c71385b48023 0x18e00480110c86 0xc4031814d0a25 0xc600480170532) (w 0x36b41dc83551e39 0x2446b86430dbe 0x5c01886d10022 0xeac6f1873680c7)) (q (w 0x18c0fd88d700a6 0xc00885b10012 0x18e00b803105d2 0x23341aa8dad09a5) (w 0x1cb4031879b04de 0x2400886430cba 0xc646780310006 0x15441f084270229)))) (q (q (q (w 0xc2031c5110a72 0xbec452409f9cca 0x17bc04f800b037a 0x233400886430b0e) (w 0x5c00e8031034a 0x2e00180090cba 0x694005809f054d 0x74004865d002e)) (q (w 0x1c2a005c0310006 0x18c2fe82ff0dd6 0x4240298239037a 0x190c2d882770bde) (w 0x233417484ed0022 0xc40058255034a 0x2432e8017003a 0xccc46040638006))) (q (q (w 0x18c01e8fa6813f 0x5c0058255034a 0xc00e80090cba 0x1f0a005c8cf0062) (w 0x34c0084031826e 0x2edc11d40118016 0x2432e801109da 0x5c00e800b0bd6)) (q (w 0x3b1c457400b919e 0x15740734011916a 0x137437740639ace 0x18e005800900c6) (w 0x1d8403183fb1205 0x18e004800b0a5e 0x24073c70511ad 0x24370801100c6))))) (q (q (q (q (w 0x240a008c00b0a5e 0x190c10d813f0bde 0x233400580090022 0x942008c00b0402) (w 0x197405940639aea 0x2403180e704f2 0x14bc008801d002e 0x4fc46b40118016)) (q (w 0x441f740638c86 0x43c46640118016 0x359a059c00b0402 0x24242c788ff0672) (w 0x442f285eb01a6 0x2c00480170166 0x359c0ed85888023 0x2c004833901be))) (q (q (w 0x2c03188d70022 0x19c47f40638012 0x17942f5820d0436 0x2c00480630bb2) (w 0x233400e80170022 0x13a008c00b0402 0x8a43b08643068a 0x18e7328010809f)) (q (w 0x19e4268dd507e9 0x19c186827f0021 0x740058017051a 0x215a031c0630012) (w 0x1d846ea84b10082 0x9fc29780170012 0x18c00e828d0022 0x1a4a020c0170016)))) (q (q (q (w 0xf1c1f0843d09f6 0x1ac450282690bae 0xd14668804f0eaa 0x1d8413b80410c86) (w 0x1b8400e80110012 0x18c174800b0a5e 0x10403b800a8083 0x18e0ee88a68083)) (q (w 0x2c004865d0082 0x16cc1aa821c80cf 0x2446680110ec2 0x1b4400b800b0402) (w 0x1dc107821c80ef 0x19c00580410022 0xdd402786848023 0x1d8429786430eaa))) (q (q (w 0x233400e82771172 0x2c10080090082 0x2455880108013 0x338a004c8cb002e) (w 0x3ec229400b86f6 0x116437084bd094a 0x250400440118012 0x229432d8862802f)) (q (w 0xb4c2ad401d915a 0x131c00940418ab2 0x10a42a684e30aaa 0x1c243708eff0082) (w 0x235437d8daf0326 0x234c4338ef70027 0x5c3ba88a702be 0x10645c88cf015e))))))) (q (q (q (q (q (q (w 0x64c46980130725 0x4e0af80af114e 0x1f246de839d163d 0xd5c3a986eb1412) (w 0x1cb45df86e106aa 0x3bdc46a88d7050a 0x229c43381930026 0x22e446780170082)) (q (w 0x10667588ac8027 0x24027ca5710cd 0x1de009854300cf 0x291420e8ec50655) (w 0x1bec22c86e10c06 0x1dc00980950012 0x22e42a180130092 0x19ec6bd86f68027))) (q (q (w 0x219a024c6e10d72 0x1240044077802e 0x64c2d6801311ae 0x30da059c8cf00ee) (w 0x33ac45a40d38ebe 0x19c4245817281cf 0x1bac044410f914a 0x24e41aa8ba30d42)) (q (w 0x57c0fb80fb021e 0x26420e8de701ce 0x12b422c86870dc2 0x92c00480770026) (w 0x3e52044c0130012 0x3c1db88550342 0x235c3188d1b0246 0x29a41d288d31172)))) (q (q (q (w 0x24c46a858b095a 0x104c20e8de70112 0xf3404c83db009a 0x4c0fb84ad0d0e) (w 0x4e00484590dc2 0x226467844f11ad 0x39e00980d300ee 0x1af425580c1059d)) (q (w 0x27642c2836f083a 0x1934360875f1716 0x30622c86e10df6 0x4c00480e70112) (w 0x445b2408980ee 0x2242568765097a 0x4600980090e5a 0xa5c008830f0025))) (q (q (w 0x32f414040118026 0x33ec4c88cb88027 0x1b0422c84af0796 0x33ac01b88a48113) (w 0x240448867030e 0x22443380410022 0x16b201bc0090022 0x21b44328041831a)) (q (w 0x1bac552408990ea 0x8cc073cbbd0382 0x29cc0c9835501ba 0x235c45c89e51dee) (w 0x4404488a711aa 0x32d2087c037002e 0x39a08ac3930262 0x2ba4118811506aa))))) (q (q (q (q (w 0x279453980dd05ce 0x23e445f88ad11f6 0x1b8400b8089021e 0xde01b87750022) (w 0xda044c75f0901 0x92418440dd80fe 0x235a073c5f11efe 0x4400480898112)) (q (w 0x37401b8867089e 0x43e7f788ac806f 0xf2a01bc0dd006e 0x30c0f440dd895e) (w 0x1b84073870109b6 0x160c00486c508b2 0x1b8436080be8187 0x30c30f886e817f))) (q (q (w 0x2fc43a887318ce 0x4422c84ad0aae 0x5c4538009006e 0x3a05fc8a719d6) (w 0x119c31383e10176 0xf342ab80bf1c36 0x11642438037095a 0x13c01bc0090022)) (q (w 0x1b84195404f8012 0x4401b804f03e2 0xde01b830f1172 0x8ba027c0c907a5) (w 0x3b40a582c7038a 0x2ac0b180a4817f 0x233c6d788508157 0x91426d80ab11aa)))) (q (q (q (w 0x9c68183e10886 0x189c39983b30056 0x1bd411a80bf001e 0x116437082e71a0e) (w 0x1bec01b858b0022 0x9e45c80091322 0x233c015c04111ad 0x282013c0271172)) (q (w 0xac403580790542 0x25ac0918425001e 0x193c1e4816902e2 0x132437083c70956) (w 0x4422c80270c9e 0xdc14b40278012 0x155c2704027804e 0x162c22c84ad079a))) (q (q (w 0x240088037004e 0x9e05988be8023 0x1dc059844f118d 0x240088049004e) (w 0x340948012804f 0x27243b180090e5a 0x25041bd87530dd6 0x1b843b180090092)) (q (w 0x3601388cf0022 0x341558941063d 0x22e2009c0090022 0x4e00982970166) (w 0x235c013c0411171 0x4402480130556 0x2f2a009c8cf0012 0x1be416c8ee70396)))))) (q (q (q (q (q (w 0x17d4116864b03da 0x1d0c2be85bc806f 0x8bc3ac82c90c5a 0x26cc1c68037140a) (w 0x1b3400884590dc2 0x38aa01bc0090d8a 0x1ae43287630f1e 0x17d401b8617038d)) (q (w 0x15f42bf89030d8a 0x12448486cd0996 0x180c1de83870022 0xde00484590256) (w 0x44020844f00d5 0x233c01b800914ae 0x4c00880e90026 0xd5477b88ce806f))) (q (q (w 0x173c45c886705b2 0x3432182ab03e2 0x4437080370bb2 0x254004801314ae) (w 0x5a4152400d8026 0x4c2f9821a8027 0x343b081f70af6 0x3600486e10022)) (q (w 0x1b845c88c310c11 0x116437d801d11a6 0x340af8ab10012 0x34a008c8d7002e) (w 0x2400888d70182 0x441d4810e8023 0x1b1431e4011802e 0x22400b831e8027)))) (q (q (q (w 0x5c1d480110012 0xc92008c017021e 0x34004801114ae 0x7404b88d6803b) (w 0x113c033401d8022 0x464678011003a 0x24008804911ad 0x4c2e888d08023)) (q (w 0x3404089800f01e2 0x1b8443384af094a 0x44006800908b2 0x464678011089e) (w 0xf40c985870729 0x2b8446a894110ce 0x235c45c86fb0092 0x340048487114e))) (q (q (w 0x129c1cc401d8022 0x7446b88b90e0a 0x235a00ec011001a 0x3e34243803d0aee) (w 0x76008801d001a 0xe7452c4037804e 0xa2c7688a310852 0x121c43388d50e5a)) (q (w 0x3e2c43381871f16 0x12600e8011006e 0x234c12f8c310975 0x1d041a482391562) (w 0x219c01e80370ec6 0x121c02488a7002e 0x2422c86e10e5a 0x50a01bc011001a))))) (q (q (q (q (w 0x4400e80370082 0x88c5704011919e 0x76008800d0bb2 0x319c2ab859911a5) (w 0x33ac2c5809308fe 0x34453801710ce 0x3ec2568459079a 0x1b8404c83bd03ee)) (q (w 0x92c00e80090022 0x362a180110012 0x4655884411079 0x22e200bc4ef11cd) (w 0x3446c401d80fe 0x12600e8866806f 0x19e6a2820b1abd 0x1ae15a84d50d1d))) (q (q (w 0x169a03bcf7106e5 0x19141f040798be2 0x2263b3856302ca 0x1a0204bc6e51a0d) (w 0x21a204cc5270a5a 0x12c6b240a189f6 0x12e02686030d76 0x12b428380990111)) (q (w 0x35744c8867e8157 0x1ab2059c45919e6 0x116432084a31322 0x12c0be40bf8232) (w 0x30e07880128183 0x166c0ce8d870181 0x12c472586e9023e 0x143a069cd8b009a)))) (q (q (q (w 0x14c408c86591aba 0x39e0d481ef0962 0xadc06880e30f41 0x30609580c081d3) (w 0x43e29883550ca1 0x10ac55083ad02b9 0x4041e14113833a 0x325c11589fc8203)) (q (w 0x1b1403c41158a3a 0x4a62fe80798b06 0x11fa02dc05b0f05 0x1df4200413188b6) (w 0x3bfc08180ff1dd6 0x27628c809c826f 0x4fe63c86b11a11 0x26ca0a6c59d1081))) (q (q (w 0x57e32a86491406 0x206a094c1291d91 0x24220b1c27d1dc6 0x340f3416987ba) (w 0x3dc423c8ba082e3 0x6960fa88bc8307 0x2392018cf710061 0x69447841ab8d92)) (q (w 0x8403d88b6834b 0x1eec194877c8383 0x2e3b2800a838b 0x71e260843f0845) (w 0x1d420e5c097001d 0x76e3748e771796 0x776485800d11d9 0x78e004862311f9)))))))) (q (q (q (q (q (q (q (w 0x7a6455800d116d 0xf820f6c44107c1 0x3447841f18a4e 0x3445e41f59222) (w 0x3447e41f79192 0x17d436941fb91d2 0x12b428380888417 0x83614a88b48113)) (q (w 0x302107c35307a5 0x18e41ec421b8a62 0x5560aa8330843b 0x10dc2b4815f00a5) (w 0x14e3b086250bde 0x1f243e38c1d0875 0x3640c383791ee2 0x3640fc8cba82bf))) (q (q (w 0x7e60fc81348447 0x23720d2c1a511d1 0x70447e42298356 0x7060fa81a5001a) (w 0x8ce482800d11d5 0x8d667582a31171 0x156c06a801f1ea9 0x13bc4c082230efe)) (q (w 0x7e0708187044e 0xdc46640d591ce 0x8ee04d8234844f 0x916477800d121d) (w 0x92645d82ad1151 0x1a7c128c09b1171 0x14c40444255919e 0x97e16881688113)))) (q (q (q (w 0x3c42131c37d02b1 0x39345a442698a82 0x19ac59984290576 0x106413e8637137e) (w 0x57c77f822316b2 0x57e2f68cbd030e 0x1ec46782ad090e 0x33ac11d80d9114e)) (q (w 0x3b2a03dc03704a2 0x8540f5878d00ba 0x6c411082870bda 0x7ac156825083d7) (w 0x8ec0d880cd114e 0x97c46b807b19d6 0x7cc2088df480f7 0x106409b40cd820a))) (q (q (w 0x75209bccbd030e 0x58446c41b1843e 0x3b5c0af41eb8bca 0x5c40f5815f81b2) (w 0x7ce000807b046a 0x7cc10ac29b1171 0x1ec11a817103d6 0x3520b8c17111b2)) (q (w 0x58600485e502c2 0x5c40b0848702bd 0x9220f5c07b046a 0x5c40b081eb003e) (w 0x57a00fc07b046a 0x35209bc13702c2 0x7e0b88009003e 0x83407e81370559))))) (q (q (q (q (w 0x240b0801f0566 0x1ec11a85e502e2 0x87c465401f8136 0x3f206ac8cd00f7) (w 0x1a7c46741378012 0x40d5415f9172 0x58625481a50402 0x16a0b8c1c103ed)) (q (w 0x4d409d81f901fe 0x15e081805680b7 0x234200fc01f04a9 0x3fe46588a703b6) (w 0x235a081c1d51199 0x24473401f803e 0x6ae2788266834b 0x232a0e0c7930e1d))) (q (q (w 0x233a0eac8b90bd2 0x85c46a41db80c6 0x28a0f5c8d311b2 0x28e46680d90496) (w 0x2e4c2f6828f09bd 0xb6c2ce81b707be 0x287427b820f1ee2 0x1cf20f9c6cb01c2)) (q (w 0xc63658031040e 0x205426186350a41 0x27f43e38919131a 0xf9c1fc42078d96) (w 0x9f431b84df1cfe 0x1bb40ed85ed040e 0x286a103cf71041e 0x83c7ce85650062)))) (q (q (q (w 0x3840f9820701c2 0x8ec2a480a31196 0x113c4674031803e 0xc600f80310147) (w 0xf7a070c6cb0299 0x1740e2414d841e 0x347c3ff85c50f06 0x1dc3e387c90f86)) (q (w 0x3847b885ed0d96 0x1de3768a091e42 0x147c02f83e71751 0x8ac0b186370d5e) (w 0x3dc4070811500ee 0x28242f686cb1e42 0x83c07040778dda 0x121403b40e19e42))) (q (q (w 0x147c65284b480ef 0x3340708062822b 0x7c11d803101b2 0x1524066807680c7) (w 0x8ec018806301b2 0xc600f80a3003e 0x18e73186951411 0x22e442884dd038d)) (q (w 0x26c19a8489114e 0x8ec00f80d914e6 0x7c051803111b2 0x13c18d401f90ce) (w 0x2f7473840318bfe 0x4a2027c2091722 0x1de15b82d5035e 0x238204dc39f19a1)))))) (q (q (q (q (q (w 0x59408940a39cca 0x3663b681ce819b 0xb5a070c545003d 0xadc00f812f01d2) (w 0x2292074c35d007e 0x7a089c8b503de 0x1b2c07441298626 0x2ca4460416381c2)) (q (w 0x7c0b1801c82cb 0x14cc04d4163844e 0x14262409b886e 0x6c03c86290462) (w 0x3242dc89e5035e 0x12cc2c3870914e6 0x52002c2b7003e 0xd740588903088a))) (q (q (w 0x4b203cc1630002 0x12cc45c81a90eda 0x233c03c801f025b 0x235a03cc8d501c2) (w 0x58c05881a9848e 0x1fc09241c58e5a 0x121c0708079038a 0x1e60b1801f119e)) (q (w 0x7c764831313fd 0x58c00080730cba 0x6742bc4073803e 0x38841b284270a22) (w 0x2bdc481801513de 0x1dbc039835d0162 0x432e872d0716 0x7c0b188cf0966)))) (q (q (q (w 0x1fc0b288c6802b 0x5400f81630002 0x2ca40d4401580f2 0x5446f81630e5a) (w 0x58c467820100f2 0x1ce46781eb002b 0x8344578af30061 0x2342018c65d090e)) (q (w 0x8040d284b30c3e 0x235c00f8163119e 0x1cc094803115ea 0x540d280010966) (w 0x58c00f88cf0402 0xec40648130802b 0x251c7dd814d032a 0x1c342fe83f1033a))) (q (q (w 0xcc26e835506be 0x121c10686ed1286 0x7c25986c50b0e 0xfc0dc40318cba) (w 0x4a401882b706ba 0x189c0b18587119e 0x37140144031802a 0x13742fe819d077e)) (q (w 0x121c10689431d92 0x43b7801f0966 0x235a014c38b0e5a 0xc4189802900ee) (w 0x5400085830be2 0x22e400f8163119e 0x1aaa014c01f00fe 0x2364018c7610136))))) (q (q (q (q (w 0xa407080050be2 0x446b88cf002a 0x232c00f801d02c6 0x234c0b188cf0402) (w 0x560cc806e800b 0x446b84070009 0x89c00ec0e10b62 0x16c419680048053)) (q (w 0x187a019c02901c2 0x101c46b403f8bce 0x14689802880df 0x46467940298b62) (w 0x159c575847f1322 0x1b0425784590dca 0xcc00f88c7117a 0x7c03f8029003a))) (q (q (w 0xa667e88b8803b 0x742d886230009 0xce000806e803b 0xfc7ac80d11ca9) (w 0x15d4213876111aa 0x29cc25982b70ae6 0xfe29b801f033a 0x7045d08faf0f8d)) (q (w 0x315474d803f09ba 0x2794539801b056e 0x136463385748037 0x14dc00d80af0ec2) (w 0x7445c88d9033a 0x235c00f84b3000a 0x13641f040058002 0x12cc0ce83bf0ada)))) (q (q (q (w 0x14467401b8ec2 0x89c00f807f0066 0x198c45c400581c2 0x446b8005114e) (w 0xce20388a6800b 0xc4c00f807f0009 0x233a002c8cd003e 0x1406a8033067a)) (q (w 0x177a019c01f0626 0x352019c033000a 0xdc002c033000a 0x393c07488b88067) (w 0x121c019801d001a 0x7c03f88a7000a 0x3a2002c01f0626 0x3470c88a7090e))) (q (q (w 0x46400a401d9172 0x29cc07980c910ba 0x7c00e81e903ee 0x56002800d090e) (w 0x22b40fd80e9117d 0x760068e19090e 0x54019c4af0c45 0x14200ac01f003a)) (q (w 0x295c180825302da 0x35741f08621193a 0x1ba408f845919e6 0x3274762806b1a1a) (w 0x1ba408f845919e6 0x7600f8a570a22 0x66401fcd1310b5 0x2804480406b803e))))))) (q (q (q (q (q (w 0x84c0db8277051e 0x75c2e485cb0422 0x9ec117816f060e 0x2e7437480050296) (w 0xfa037c01f023e 0x154037800f015a 0x1dc4079806b028a 0x33dc12986c10d8a)) (q (w 0x17dc5758d5d07c2 0x295c002800d003a 0x47c22c8cf3193a 0x22e400a86e9003e) (w 0x7d200ec8cf0c46 0x1bba01fc6c11822 0x4f2035c8e7002e 0x33da00bc8e7002e))) (q (q (w 0x33cc28883e1007e 0x1ba4243845914ae 0x634035801f023e 0x7dc6ae800d11fa) (w 0x7c08f801d090e 0xe0200ac0150dd2 0x7c0028aeb006a 0x3240c680170192)) (q (w 0x740fb88fd002a 0x7a00ac00d090e 0x544b980150066 0x1dba00ac487003e) (w 0x15d42b983e1087a 0x10ac258800d14ce 0x1200bc531003e 0x80c002401d8312)))) (q (q (q (w 0x250c37788e48067 0x92c2cd801709ba 0x46425880330dd2 0x5e00f8015033a) (w 0x360c25f8b9d0121 0x114032817701a6 0x392c0ce8005028a 0x12c408c86e90b36)) (q (w 0x7c29886110d76 0x56420f8756806b 0x392c0bb8d8302fa 0x90c0438dfc807f) (w 0x8c01f8205087e 0x1aec01a873101f2 0x92c72586110b36 0x12c400b80330dd2))) (q (q (w 0x7c0ce81190856 0x7d200bc0150a62 0x13740438dfd143a 0x8c102843f0486) (w 0x32439880f9007e 0x184401a859b0d76 0xcc374824b1c96 0x4640ce8531002e)) (q (w 0x5425884870856 0x1a245584015803e 0x7c08e800508b2 0x1a942d0841a802f) (w 0x233c298897d1876 0x35741f080110c46 0x2b84558883d0212 0x47c3748005002a))))) (q (q (q (w 0x25ca008c01f0066 0x8e25780158c46 0x46243801f0022 0xd6317804f0009) (w 0x11fa01fc0a31211 0xa4a022c6c11d2e 0x1944354836d0c36 0x19042a08cf302ba)) (q (w 0x1f84022850b1322 0x116446b87690d82 0x4400f819b0232 0x23ec0878e78808b) (w 0x46400286231212 0x13e008801f0336 0x7c0f7862306a1 0x8c0088045009e))) (w 0x11c487003e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980287575),(1,6980034645),(2,434216),(3,2576168112700791787168167268515856),(4,2089172),(5,140203706294465),(6,2089175),(8,14429978677),(9,8449581681490282053765),(10,977397677640302645),(11,7969961830869459869749),(12,53332018651161),(13,1148550411231862937),(14,4362510353),(15,1245237),(16,139103321989175),(17,8892366589648121028661),(18,8560320698775009042565),(19,12885925985),(20,7084121750183130882103),(21,16912228417),(22,391848905400459289),(23,14227529781),(24,9408924972660920459489),(25,12886392885),(26,4381532826993402238420624062472245),(27,1761406),(28,47832446869511),(29,968374537145409671),(30,8412152194057900466201),(31,1135033564162474037),(32,8389402689),(33,70126220505415531740192793),(35,9076843046387410083975),(36,4295295000),(37,569519521387219274612482367529),(38,15436669071),(40,9076694405056833142919),(41,77077913371533560996610089),(43,391830761445138439),(45,14942254530466181971985),(48,38386604798989819204124676),(49,563012079385419817),(51,2555863415944012051157498175258665),(52,77380661402826375878418604),(54,391843407506776071),(56,684622468900487209),(58,123708011634800),(61,14228095063),(62,8389304345),(64,7674566190327542120583),(65,21103786592985056144139077716493352964),(66,8154397735417671721012),(68,1139543211977138389),(69,4685936913316292403225),(70,123708950913159),(73,117107988676660),(74,12281348136),(75,1040453574143393927),(76,8449622218285445210325),(78,38387195238940656766492694),(79,1026875694917255192),(80,954846692275626008),(83,2292152471877200747525691607662596),(84,8892344059556766269576),(85,9335137994716412043477),(86,7969961797884983779461),(87,16108011625),(89,626472017819351269839816269974),(90,995342248570970131),(91,9335083923479846879284),(92,2109618203412279465898788025196565),(93,69823915677937673894011027),(94,1139528367697231896),(95,626471412802980592968896397465),(96,69521425950588290358050857),(97,8449581681490282094725),(98,9335137995816192155860),(99,42208100642531451327933982405200871571),(102,9445872500154570563737),(103,58034047660637056286400536),(106,14363033724),(108,1085491219550183577),(110,8523395679382884524164),(111,9408979022454189727959),(114,131234037019068516830590083078),(115,77380329266848660167598233),(117,131406270963916),(118,117107988783156),(119,84122639835188),(122,117107988668468),(123,9298113876332685008950),(126,1144053407936053374),(127,9335065929417403039798),(128,98530627489892763070308375),(129,16980295764),(131,4685968447310448222249),(132,1085494519158989007),(133,2109489453416436832292743151665156),(136,549711270910478344856752283790),(137,68010010273013839327395894),(138,572025879736803407),(141,954863184949723189),(144,8449626711987856973876),(146,1013427578131185728),(147,4686036006255144214590),(150,1085491219549855808),(152,73752592536779443186270356),(153,311996555573025425541281660950),(155,139102583947390),(159,77380587593332633129156772),(160,8707894651364685422644),(161,12281446452),(164,5111761501465224958596606862622853),(166,37783064384031420385181716),(167,9445818463005751959728),(169,9445818456959444811921),(170,572008283926618133),(172,968378385771675814),(173,31435281291173554540453893),(175,16979329088),(176,1139528361791193152),(179,17531453724441157293981700),(180,126458199507046),(181,8302021240249244057760),(184,567521729212760128),(185,1013430876934627473),(186,4685909891718528278569),(189,963886880704430134),(193,7969952814323684827189),(196,4362412049),(197,68725986926609),(199,9335083949869669654580),(200,436871705521192977),(203,72846340952475784269037701),(210,14228111444),(211,12282175552),(213,1837537373954220110),(216,16979558487),(217,463926289976598566),(218,831933489169016185569866792976),(221,4612194985665198686249),(222,4888650045273899197649841059971124),(223,100612897669161),(228,125905154768936),(229,8523395679382683140228),(230,125905692565556),(232,125905155432500),(233,604184865318429929678664278057),(234,1085491219683508288),(237,61579094130742),(238,126452293746774),(240,97926681120450758465191940),(241,123159530422325),(242,463918594066161671),(243,16980295893),(244,100064014549046),(246,8892371100950639321294),(247,1139534415212847257),(248,1013432526134952140),(250,138546921832534),(251,105561572687936),(252,17593863929863),(253,123153758814294),(254,77379554490085665704255641),(255,1035923583015108649),(256,15100207189),(260,4685981958111276490793),(261,77380587593330981109792808),(262,117659959001142),(266,7516717110),(268,563017027993190445),(269,69521536631052732615360553),(270,67793203960569237120173389823309611052),(271,8322211925),(274,9408979020804116897844),(275,1032278),(276,954831297166606400),(281,125352782102614),(283,468429893160804397),(284,1085494519158644788),(286,69219305189674169868632270),(287,1416249785051858071799064684793700401908359192),(288,9408924972111030304961),(290,131949851967574),(291,9372085527150213128245),(293,123709488275639),(294,1013423728363749521),(295,15905955972),(300,2576175540341027697634591432433689),(301,69827377799245),(302,4169324478868675223593),(305,968374537145385126),(306,8560320664684242632789),(308,7933032301282316173457),(312,9076811514592278274183),(313,7859159749997756579892),(314,9076770979995400216723),(324,10268082216),(330,139102583701558),(331,12952436776),(333,12952928310),(334,1139543212245393585),(335,62126769381401),(340,131945757745177),(342,12953510000),(343,495452588557656105),(352,127008962437172),(353,12282388532),(354,12550823988),(355,959370085729984564),(358,8264965561484491259945),(366,5132058767558347808823805551616052),(367,534855082268683806469490794558),(368,292764215503224854),(369,11074183220),(370,69827377856589),(373,563012082338553902),(375,76473007717344430653481012),(376,123153624596567),(377,34088551759894),(379,30240126902313),(385,127008961380404),(388,8449599695888791928980),(390,12282175540),(394,3542202753600629358668),(396,572017630178107414),(397,65289853238766847614845029),(398,314474552673922236670552981580),(400,4685981958108659130390),(403,819690320177823768),(406,69825498456119),(407,34155733477834273908514848),(408,69822948237338),(413,35738288988177),(416,12953509940),(417,106115557081140),(419,139100906020916),(422,4686036001306939408446),(423,139100905906228),(429,15101247700),(436,50583239294995),(437,36875927261441581319364686),(438,12953575596),(440,12953264182),(443,126457864577158),(444,62128917159961),(446,12819292332),(449,56630687997993),(450,10268180532),(452,14942277077601376845828),(474,604182749403052672253066592404),(477,35667148849124362691092516),(479,9445746396066469290144),(484,9076798001593970188423),(485,8523395679932774555780),(487,257517220390960347236744241157),(491,10201243669),(494,139103657705574),(501,46734747738132),(507,309519165554809368008336810004),(508,29017724939481407440912404),(510,572025878663061569),(511,69827377619015),(513,4686035958421019336712),(517,508966138500735024),(528,4685981958109330333737),(529,1148541614803255489),(533,123709488152729),(535,1824004580007124998),(547,495452590638030889),(548,4685981957011966451797),(555,33853944789819433645621292),(558,531472590289100822),(560,1044961018638213205),(561,7342272572329074024489),(569,279803768539697356875224891396),(574,1013430326977044532),(577,549710667369639997507639894057),(583,571992890495377449),(585,4686035996358533046294),(586,824220858578272297),(591,42540285934638239735802494555430191254),(595,100609676443681),(602,572025877991931983),(603,121504558719084),(609,52232909922324),(623,4686036006805034360880),(627,35667149065325183559393312),(628,37783101318061311977275438),(640,626472017007635983251549601888),(644,9445872513899807907892),(649,963886880704495670),(653,572024229798355023),(657,14295203927),(660,9445881510652964077758),(671,626471413061293559543624073380),(677,4058752127205888040982),(679,4169428067157797052452),(681,1040453574210543748),(683,8523409190731657134287),(687,65289853135172510507507753),(688,118761685901447),(690,571987392802971689),(691,8523368657784918974599),(693,314466089934835922396606816260),(701,9445818456958974992544),(704,9408979020803647176756),(709,16443416628),(710,240189082819655376915776192516),(713,6107619413),(714,968389382498730167),(717,9076811514592278274198),(718,572025880072167471),(719,990910679572701236),(722,8707894651364685938852),(724,626470506219318860588716105780),(727,314454301432251563378183651334),(732,8449622214436684669076),(739,215419098289421144135301373970),(742,1013432525932642388),(746,563007134804615245),(751,963886876879142965),(752,118207634522244),(753,1144038014773264510),(756,1085491219684565185),(761,132506789404712),(762,132506789388328),(764,131957033582633),(765,35738087776288),(769,999917328870719671),(785,14227873845),(800,972895730905170073),(808,69521425955105634350530710),(810,1148550411231813822),(811,8449577176787116400692),(812,9445746394417134674113),(825,534855081420025466296696496169),(827,2140029502324100734982),(837,572010483352526873),(851,1031446924644491461),(859,9408924972110560370878),(860,1148557009375371469),(865,16443547700),(867,8117540287063797211188),(877,5192923329040936266926642786893864),(889,626470506440724837014913581108),(890,139100905914420),(899,1148557009375043636),(909,8117540287063797047348),(914,9335065929424986906676),(919,990910129816936500),(924,247720521171632135),(927,9335151509363249086651),(930,14362787959),(933,69823350890521),(957,216055242866692),(958,218254266122244),(961,222652312633348),(963,224851335888900),(964,4685936901221664596009),(966,3837138962656105013255),(978,3350807),(984,3252517),(991,216057927548972),(992,1153061708514320556),(993,217707194990636),(995,222105241501740),(996,224854020571180),(1000,22542136057861),(1011,3252549),(1012,3318085),(1016,3252551),(1021,218259904036963),(1022,217709342736460),(1029,3318097),(1038,4686022498754461556768),(1039,69823350923296),(1049,69218973125751843936706610),(1054,15301681193),(1165,1153061708514058335),(1178,572017629976780822),(1185,8523849820),(1187,10268893316),(1191,1157557610485874752),(1202,1148541614803321025),(1206,119307280056404),(1209,119307280056406),(1214,1108009217821393049),(1222,69827377872958),(1224,139103053717710),(1226,117108257234996),(1227,9445872508951536042172),(1244,572022030372397118),(1252,8389607521),(1255,571992890495352870),(1266,3691421732),(1275,69827377856604),(1284,68727664943149),(1290,3579060193706555678737),(1291,38085258954455229361668140),(1292,563017029335531597),(1297,563009334029361220),(1302,30829305680793252013326340),(1304,68725987065881),(1318,75566940623001156706558099),(1319,1148553160883421371),(1333,4362469401),(1334,10805059646),(1335,8389607509),(1337,3691421716),(1349,79167588868105),(1352,2761029),(1353,8523849813),(1364,14832099453),(1365,69827377741886),(1368,15435898921),(1369,9445872513900143747260),(1381,9335151509363249086587),(1385,1139534415213011092),(1392,16106987561),(1397,117108257235078),(1408,4169432557562009690129),(1411,33853944789827131569438764),(1415,139101174472756),(1424,1819489987478298665),(1428,69827377897573),(1430,8389492833),(1433,3173083187703512612868),(1435,571992889958408224),(1440,62126769381408),(1443,4648867771589467684908),(1460,391851654649405465),(1461,9003002018100078477460),(1467,13221855373),(1469,35667149065325183895003177),(1474,222652782518278),(1480,4353895502397200211990),(1481,37782363340203724858834988),(1488,8389361723),(1491,38387232159441056772317225),(1501,1148550409084174481),(1515,999917878962077719),(1529,4353900032388126400519),(1531,9445872508951535780027),(1534,382828510462550021),(1542,1459212464192790532),(1543,17593863946245),(1556,14967038156),(1581,35737148006417),(1587,123709890928846),(1605,3689691126247949647876),(1610,9003096605238333579428),(1619,9003002018649968648388),(1624,391858252256043033),(1637,1148550411231920273),(1642,8302034753247350358097),(1645,5704704053),(1657,9076770979996205965462),(1659,9002984002601856114836),(1662,4686035998007800373303),(1664,9076798002144061571207),(1673,8523849825),(1678,4362584089),(1679,572025879736934462),(1688,69823350890544),(1707,680108418610380838),(1710,1108005919353659542),(1711,62126769553449),(1713,9335137994716412084412),(1719,508966138500735047),(1720,292756517445337105),(1744,35735805804564),(1752,1153061699789250623),(1767,34088551882790),(1777,55529028624425),(1782,531472589483352083),(1784,391843405828792327),(1786,391843405828882440),(1790,139103322218702),(1795,391835709717291015),(1798,47832447107091),(1800,423386197419933721),(1804,17047142519),(1822,1475820599486753849348),(1842,8389304373),(1849,9076870068535266394247),(1852,463904850171043881),(1853,463901001410486280),(1855,69827377872990),(1860,13745371881480),(1873,4686004471159463534630),(1877,38387232159450402621153321),(1886,35738289045529),(1887,8227819878902483312678),(1888,463904850170945558),(1892,8523849836),(1894,1157564208629399648),(1916,423386199433338905),(1923,1819524072808636460),(1951,68727664844845),(1959,9335083949870810767524),(1966,8389492795),(1972,722988418703555085364703068164),(1976,3959857172),(1983,1031444175731146949),(1989,12953264180),(1990,12952436760),(1995,35737148137504),(2000,572022029969711126),(2002,3624304664),(2003,4295393304),(2014,436896996301938708),(2021,98530332310453589293457414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf844fb83e308ad 0x1f242a0853b0356 0x146c1aa83610ca2 0x159417b8e791bc6) (w 0x66c08c86ed000a 0x12da022c011003e 0xf8c362847b08ae 0x14ec61488f51efe)) (q (w 0xd8432885310a82 0xbdc73c8de306aa 0x66c08c80050aca 0x344c22c8011003e) (w 0x13c2f488f6809f 0x19632e80111a26 0x39fc46e83e30439 0x1f2428885311852))) (q (q (w 0x378c1aa83610ca2 0x142b282f71cf2 0x4400f819b0232 0x194311803f00d7) (w 0x25ca01fc7090cba 0x121c00f803f1a26 0x3dfc419403f8046 0x14c42a0853b03c6)) (q (w 0x4400f819b0ca2 0x12c425781e280cb 0xd54119806580ca 0x2e4473c8de301f6) (w 0x7c011803f1216 0x140068e19090e 0xec46534023856e 0x23e41f086230a16)))) (q (q (q (w 0x1afc0f785410a76 0xd54480890d0ca2 0x1473c8de3006a 0x4400f819b0232) (w 0x8c0068e1911a6 0x114027806a8047 0x386401188d3006a 0x13e41fc4023801a)) (q (w 0x121c00a403588da 0x56011801f095e 0x2fc328849d0165 0x7d431186bf095e) (w 0x66c1c5848702e2 0x8cc0328011003e 0x39e46f180fb06aa 0xadc00a890b1722))) (q (q (w 0x3470c8487003e 0x22da00ac8a7000a 0x1b0446b40239a26 0x357467983e119ee) (w 0x159c57586e50232 0x7c257801508b2 0x1161e38640807f 0x1b146898de30465)) (q (w 0x357467983e119ee 0x14243803f0232 0x11642b38aeb0dca 0xfe00f84af002a) (w 0x33dc3628de311e9 0x35744be8cf307c2 0x159c575803f0232 0x1400f84af08b2))))) (q (q (q (q (w 0x188c01fc0150dca 0x1963b680e6809f 0xe2c035c15f11ad 0x238a037c04f0022) (w 0xf82032c8dd00ca 0x4643728d5d008a 0x39940324073803e 0x13c01f80150dca)) (q (w 0x196008801f00de 0x1fec0a383310f85 0x1a741cd8b2902f2 0x25f4039844b0cb2) (w 0x17342b286ed0962 0x121c00288e711ba 0xadc37285b1001a 0x4400f819b0232))) (q (q (w 0x1bc17b80651cca 0x3470c803f009e 0x1ca01fc015000a 0x1b042b38aeb19ee) (w 0x22b431184af08b2 0xe2c00f8113116a 0x13e01f80150022 0x30c2dc81f101b9)) (q (w 0x159c2ab88af15d6 0x5400284590abe 0xfc00f84b1009e 0x3401f8022802b) (w 0x5408d4023809e 0xfc0278023115a 0x44188801e802b 0x2ec7bf4015802a)))) (q (q (q (w 0x30c362800f03a6 0x176400f84af002e 0x2b8441e81090b06 0xbc00280151562) (w 0x4600f801106e2 0x235a00ac1750009 0x8e008801783ce 0x8a017c16111ad)) (q (w 0x44466403f9a26 0x95c0c5810a809f 0x59c4158dcf0c1a 0x38c5d085c70f0e) (w 0x13d459689e501a2 0x7c0978de314e6 0xadc027806d05ee 0x38340724065800a))) (q (q (w 0x7641dd82130862 0x7c097827d04ba 0xbac00282b700da 0x2352032c04f00ca) (w 0x194467801f01b2 0x344071808280df 0x157c0028a7313ca 0x7c46784b3000a)) (q (w 0x1be027806500de 0x141427f80eb03f9 0x259429b800b0eca 0x233c03784b311b2) (w 0x443a2803300ca 0xce4538023003e 0x13741d881730261 0x3dc45d081830192)))))) (q (q (q (q (q (w 0x196362801f0966 0x144c0088cdb11b5 0x3f400a80330022 0x233c289800911ae) (w 0x177c00ac0110066 0x239a037c0110066 0x5403780031a26 0x560198009119e)) (q (w 0x1e241ee8247009d 0x144c00288d702c2 0x2400a85e30a92 0x16ba037c0110066) (w 0x2794068894302aa 0x13c15b806d14e6 0x242f180050a26 0xcc008801500de))) (q (q (w 0xce000802a802b 0x69c00f406d809e 0x1b6467806d002a 0x55c7cb881f08ad) (w 0x250c2ce84fd029a 0x1402786cf1d92 0x1bc00d88d880df 0x12cc2af80751172)) (q (w 0x7c002802300da 0x13a2037c8d5002a 0x250c2ce84df06b2 0x13c3678d5f1d92) (w 0x3352039c005051e 0x194126806718ce 0x236429b88d110a2 0xd540c0811700e6)))) (q (q (q (w 0xba400e8d5f1682 0x1b4259855f002a 0x8c0378063003e 0x7c00a81a7000a) (w 0x760088102802b 0x13c00180151195 0x76232801c802b 0xfc46c8241004d)) (q (w 0x235c0088ae11562 0x20f40028015003a 0x4b2011c015000a 0x2ac402988d9091e) (w 0x233c002801515c2 0x20f400f80110046 0x31a01fc005002a 0x11c012800f0596))) (q (q (w 0x25b400e85d9028a 0x2b8402986c508ca 0x45c55886e70b06 0x540ce803f114e) (w 0x4401188cf000a 0x19d41df401d803e 0x2347398f7f02d6 0x740788aeb03a6)) (q (w 0x2ac42c186e7033a 0x233c2ec86c515c2 0x229c232802312da 0x1400a801f007e) (w 0x760028015107a 0x1bb450c831d119d 0x236422682010b26 0x179406a88cd1196))))) (q (q (q (q (w 0x740048005002a 0x144424140058022 0x561ae86728023 0x234c5d383bd0c81) (w 0x1cbc4c884af114e 0x2364558800511ae 0xa2200ec8b9001a 0x9d4007401f800a)) (q (w 0x8e3728567078e 0x7c0028f8b0039 0x235c39789910046 0x1425784590cae) (w 0x7600b8005061a 0xb7a011c005052d 0x18bc1ae831901f6 0xfe00e8866804b))) (q (q (w 0x1a2c023c2971171 0x89c01f80ab119e 0x13e00288d70002 0x4113868b119d) (w 0x2bc01288d280a7 0x3b404c85010dca 0x15245698507095a 0x2354000822700a6)) (q (w 0x235c0278047000a 0x252023c005007e 0x14e453804f800a 0x11e46b81e7008e) (w 0x15041e485e10955 0x1ac44c88141029e 0x2c3c28489970d52 0x1a2c45c8769053a)))) (q (q (q (w 0x2ac30988d9119e 0x18e002800d08b2 0x196000868b044d 0x19e190856b0411) (w 0x11641db86a70395 0x194c213842480db 0x156c1e38541011e 0x2dac26e8991045e)) (q (w 0x1be0028273058a 0x67c04085410885 0x93c4288055012e 0x3d40c8813b001e) (w 0x16940c7806f0192 0x234c2c18f4f00da 0x61c1bc87d100ce 0x152422c86c3058e))) (q (q (w 0x140008227161e 0x48c13483e080df 0xec42d1806d05ba 0x1782036c0050dca) (w 0x1ce2a08269012e 0x1cc4c882e30611 0x1f4403388d300da 0x21440cf818706f2)) (q (w 0x7340e88b0106da 0x89c45c806f035e 0x1164000806511aa 0x196002806315c2) (w 0x26446986e50a01 0x141c256802501da 0x2354467815f15a6 0x18c5708065006e))))))) (q (q (q (q (q (q (w 0x1402388d7007e 0x2ddc05281ac807f 0xddc03881ff04c2 0x180c060804b00a2) (w 0x1ba422c83b70d4e 0xb0c131837d0256 0x1c54526404b800a 0x9842be8151093e)) (q (w 0x7fc2e0817f045a 0xf2421383bd009a 0x26442ad85950a82 0x12c5b584dd0a06) (w 0x2dc1be826303ae 0xb0c37484590d86 0x1409586131562 0x11dc3538d008097))) (q (q (w 0x3b407a800f08b2 0x11d42b0404d800a 0x3b407a800f1322 0xb8c29f4051800a) (w 0xec37a804d00a2 0x12c07680f5001e 0x184c10a82ad094e 0x89c36586c30cba)) (q (w 0x1ba446988cf0002 0x161c07f88a70586 0xfc00e830308ca 0x7600288d7008e) (w 0x235201dc0050929 0xfc453801d037e 0x5e00b8005008e 0x4fa009c0f50025)))) (q (q (q (w 0x140e487670bea 0x141a38bf6803b 0x11e00f8866807f 0x1400b8aa90e5d) (w 0x344c00b404b919a 0xd747558126809b 0x14d4554857280a3 0x11f41f08437033a)) (q (w 0x5c25989950b72 0xa3c6984063800a 0x18c570805100cb 0x22e400b804d119e) (w 0x12e43380470096 0x7b2031c0051f19 0x12a033c5350a56 0x9c467404b80c6))) (q (q (w 0x5c7c5802680db 0x10400b406f800a 0x251c1db814880e3 0x6bc02a819d028a) (w 0x16c42a78e7b0bf2 0xa3c25989950e12 0x5c7c588b911aa 0x4441264073800a)) (q (w 0x357c4288355010e 0x193c0ce8a4f0312 0x235403988d30dbe 0x236445c85330036) (w 0x12cc2dc83e11f16 0x233c002847d132a 0x219c00f804b00de 0x1be01188b88097))))) (q (q (q (q (w 0x414368809d04b1 0x32c6f8847280e7 0xde47de80d70272 0x89a03ac105030e) (w 0x12c03780778e96 0x4e002801280df 0x1e0c3e38c5b1c79 0x17ec17080cb1be2)) (q (w 0x6146d08139181e 0x1bc08280231172 0x1084469406f8096 0x1dc0254079844e) (w 0x37b422e8fca80ef 0x1fc43be84551c1a 0x3e5c3e1807f820a 0xb842fd8c0f1c0e))) (q (q (w 0x12c01680768103 0xfa4583407780de 0x7544e488ce8107 0x5c46a86ed08ca) (w 0x355a046c8cd044e 0xd542df86510d32 0x347c31785310346 0x233c25688d303be)) (q (w 0x2342f688b9009a 0x402047c0170da2 0x1a643df82f90fde 0x170c2df860707fe) (w 0x18bc1b083631d92 0x17b447681df1a3e 0x5c046808f0da2 0x9c4007408d844e)))) (q (q (q (w 0x4c633823d0b3e 0x13446784ad0aae 0x1404684590dca 0x12c0378077119a) (w 0x100c6fa400f844e 0x319a026c1050027 0x2a2c0548153010e 0x19c009876d00aa)) (q (w 0x22e44698259119e 0x5c08286d111aa 0x181417240138116 0x17403f87fd00ab) (w 0x4147d0804d00b2 0x5c00981150da2 0x12c007807700de 0x152c6d88e108027))) (q (q (w 0x2ac446981df1d82 0x236445c82410ec6 0x1bc082848711aa 0x4c025800f00ee) (w 0x12c03a800e80cf 0x2824099408780ce 0x152c17c86330d2a 0x17b408286d103be)) (q (w 0x1a41d881208117 0x1d941bd85370a52 0x233c45c88d90dbe 0x21c04588d30b06) (w 0x5c025800f00ee 0x1403780670026 0x4e0028fa4801f 0x218c0f48aa90d8d)))))) (q (q (q (q (q (w 0x14186404b800a 0x229a034c86700cf 0x3c009406f801e 0x381c2c683f6801f) (w 0x61c51883790fa2 0x3b2427e84568027 0x92c46640779286 0xab445c8041119e)) (q (w 0x50a00bc0170cba 0x1400b804f0552 0x332a00bc00f00de 0x18446c865518ce) (w 0x6243e8835510a2 0x1c470388cf1a3a 0x13c253829f11aa 0x5c0078143000a))) (q (q (w 0x21da007c00500de 0xa244318009065a 0xcba00bc005001e 0x2aaa020c8d5031a) (w 0x120a008c35d0022 0x1be1ae81df1d7e 0xf0c08687a50fed 0x18e42db82bf17e6)) (q (w 0x41c5d389cf05e6 0x8ba038c35d03be 0x1c411340878e7e 0x1b0c64a80719562) (w 0x325446980050c26 0x23600286130d86 0x21a038c07111a5 0x31437986470dea)))) (q (q (q (w 0x184c04681cd00e2 0x2470c86c30056 0x5c4538005001e 0x3c4654017919a) (w 0xd744dc804100e3 0x5c00780091c32 0xe1200bc8a7044e 0x147d34041800a)) (q (w 0x219c00b8040810f 0x3c67e80d4802f 0x12d41b5408d890e 0x3dc22686ed0b26) (w 0x234454820d052a 0x236243800f0b0e 0x121c04681370055 0x87a015c017001e))) (q (q (w 0x3e2c45d88c90052 0x219c002800f0012 0x140158327002e 0x156c28a8082802f) (w 0x1c2014c81d0aaa 0x5e45380170032 0x746fe84370db5 0x5c00f886d0ece)) (q (w 0x141a04019800a 0x20e00280ee8057 0x1b0a046c0050b15 0x14161408f800a) (w 0x25600281c28123 0xd3a04cc00503a1 0x141a1409b800a 0x28e00286f4813b))))) (q (q (q (q (w 0xf2052c0050e0d 0x1438d403d800a 0x2ae0028f688153 0xbba058c0050b01) (w 0x1404940b3800a 0x2de00282c08127 0x8e205dc0050379 0x1439240bf800a)) (q (w 0x30e00289948183 0x16a2042c0050109 0x140e440c7800a 0x3460028f8a8193) (w 0x1bca069c005094d 0x1411240d5800a 0x27e002809e81af 0xb32067c005019d))) (q (q (w 0x1405c40d9800a 0x235c00c88d4800b 0x233c25880148033 0x5c038821f119a) (w 0x12c406640b98032 0x2e445f894f019b 0x235c00b80d1119a 0x2e64338071043e)) (q (w 0x8425880151189 0x2e447c887311de 0x87c46b80170032 0x33447e401580e2) (w 0x3b3410f88cd01ae 0x37c43b4019802e 0x23c00c886d017a 0x1c446b8017001e)))) (q (q (q (w 0x87c00a8245002a 0x2c1c7ae401580e2 0x99427b84e51726 0x263431d86390432) (w 0x2443b86ed0b0e 0x21dc064835d001e 0x7c00785f50012 0x660248071002a)) (q (w 0x10aa024c017119d 0x13ec387869108c6 0x86411f40b98bca 0x41c31d8639139e) (w 0x178c09286ed06ba 0x2f60ef80090402 0x12405c800f01a2 0x219c03880150032))) (q (q (w 0x28c565401591aa 0x31431686470e76 0x3c047861301aa 0x23e3b380cc8033) (w 0x191c11740a391ae 0x2e600780bf0176 0xfc05c80a310e1 0x87c3098767119a)) (q (w 0xd74093403f91ae 0x154c04c81968147 0x12c408c85311aba 0x26637281090bde) (w 0x5402480a3007d 0x2640ee40b980e2 0x1c410080150172 0x26446140b98092)))))))) (q (q (q (q (q (q (q (w 0x12406880150172 0x178c549803e8133 0x1c404c800f0012 0x1c3a04cc0150092) (w 0x21dc050c6ed0142 0x26443885ef0062 0x54038800f007e 0x2cc1e540318092)) (q (w 0x160c08c85310b36 0xfe02286e50962 0x12410088ef0962 0x54483807110e6) (w 0x28c46b40458062 0x23141008245008a 0x124018887301a2 0x31a00ac071002a))) (q (q (w 0x741058dfd086e 0x762fa80c90ece 0x54243874b03e9 0x5200ec049003a) (w 0x11840d240318e96 0xc42fa80c9001e 0xd4465401d803a 0xbcc4e780050d36)) (q (w 0x41c2f286391d46 0x121c00b800f0b0e 0xd60ef835d0dae 0x1b5c469801911ad) (w 0x121c113803506ba 0x3c03e81a48033 0xc400a801d0032 0x66007835a802b)))) (q (q (q (w 0x5600a801d8092 0x12445c802111ad 0x29bc0384015802a 0x121c11380150dda) (w 0x229c46a80490032 0x1a5c1f58314802b 0xabc2df84c3081a 0x17b436b862f0412)) (q (w 0x160ef8321000a 0x219c45c89730049 0x2bc0248021090e 0x5c00a865d11ae) (w 0x1d2c45c401991a6 0x1e2012c0470046 0xc60128015090e 0x1448480211185))) (q (q (w 0x17b400c80310452 0x5400b800f0b0e 0x160248025090e 0x5c4338973007d) (w 0x235c0028049090e 0xa3c1ae8ebc800b 0x160128005002a 0x66143827d0f8d)) (q (w 0x1600b800500d5 0x8600a80650049 0x2634555863507f1 0x11c41e78c8a8063) (w 0x154018403586d2 0x344243801707ae 0x3c46580211172 0xd2018c015000a))))) (q (q (q (q (w 0x36c27d80550e72 0x22e406888670062 0x8400785871196 0x5401280050bda) (w 0x561138005803a 0x54004820111f9 0x3c00281a5002e 0x5604180ac800b)) (q (w 0x229a00bc00910ed 0x541e54005800a 0x760278004802b 0x8600e803b0009) (w 0x1da012c02913ed 0x207c59b85871f2e 0xc603380048053 0x11440f0403590ce))) (q (q (w 0x10bc1c4878309d6 0x164055403b8fd2 0x2c843e1803b0f62 0x1c400e85870506) (w 0xd640ac81d7072e 0x2ff459b809106aa 0x179400280d300e2 0x34c1c9403b803a)) (q (w 0x233c01a803b000a 0xdc00280b711a6 0x1acc21b849e806b 0x1ba46b18ab31bfa) (w 0xee3098767000a 0xdf410d81a110a1 0x9dc146803b0136 0x14095801d016e)))) (q (q (q (w 0x1406988d7072e 0xd6010803511aa 0x9637684ed0049 0x7400280d30051) (w 0x114427b81e08053 0xee21787830712 0xba40148031019d 0xfe00e80050716)) (q (w 0x17b43c685870075 0x1f9c04a8029051e 0x2ff43e187c70f62 0xfc7cb881f166e) (w 0x1403880d30b0e 0x1f400b4029803a 0xa400780710062 0xe0c4854017806a))) (q (q (w 0x69400e8005016e 0x2332014c009001e 0x9406c4017802e 0x34c2c380031f2e) (w 0x87c00e80050d9e 0x1c4100801700e2 0x5c0078029002e 0x1401588b90042)) (q (w 0x1619688a68007 0x3e034803d009d 0x234200bc06710d5 0x14467401d8006) (w 0x233c001800f1172 0x18a007c023000b 0x3c0018005007a 0x6c446b4005919e)))))) (q (q (q (q (q (w 0x22e2010c005001f 0x86002802107fa 0x231a012c5230009 0x344c01240298002) (w 0x9403d8004804b 0x18c039829a8063 0xd601080050062 0xe2c04f844910d1)) (q (w 0x237a01dc00301a2 0x232a01fc0031df2 0xfe28c803f0892 0x2ca4001802b115d) (w 0x94018803b007e 0x233c00280350042 0x8622e83c4800b 0xd32012c08f0009))) (q (q (w 0x92c00240318a92 0x2334536857a806b 0x304439403b8ece 0xee01d803f91de) (w 0x49c1ae80310009 0x141ae803b11ae 0xfc04488cc8063 0x12b4025403b91ae)) (q (w 0x5a01fc8ab08b2 0xc401d803f006a 0x14c400a4017800a 0x23c483833b10b2) (w 0xd7400284b100de 0x235c02388670d96 0x19c4594015919a 0x233400a8867004a)))) (q (q (q (w 0x44093401591ae 0x229a008c01506ba 0x14258801100ce 0x2f40934011803e) (w 0x541c5800506ba 0x5c00888db003e 0x94033817a804b 0x5c00285490022)) (q (w 0x5400b80a08023 0x4643380410022 0x22445440158e96 0x9600a8052802f) (w 0x5c018c24b1195 0x2d40a9401791ae 0x4d40fc88511666 0x2ff409783d71ae2))) (q (q (w 0x5c45380d30a62 0x1401288d70ece 0x229a00bc0150022 0x4403e80050062) (w 0x1aa008c017002a 0x4400280158a92 0x440ea8004802f 0x233400b86ed14de)) (q (w 0xed4054401191aa 0x25c2a985570126 0x12b422c808d0a62 0x5a42f98042802f) (w 0x24d41798b690b76 0x121c106810506ba 0x16c02b8b84804b 0x29ac1ac8f07000e))))) (q (q (q (q (w 0x3cfc36a8d1d030a 0x9400e80110dda 0x8c45c804f0022 0x15240174007808e) (w 0x3c0084025890e 0x742f58050801f 0x3c03488a70022 0x1f44030400f800e)) (q (w 0x1c00781851c0e 0x94002400f8022 0x21a012c00f0022 0x147c249402f801e) (w 0x16402e807f0ffa 0x4147d0804d04b6 0x76c00886d5003a 0x9401780050a92))) (q (q (w 0x1e46a8007001e 0x229c433801f00ca 0x229c3a5886700ce 0x1c5a0804e801f) (w 0x1400a800f01a6 0x745948006800b 0x1e1138005800a 0x26441f0853d0161)) (q (w 0x1ae43ad80a50f82 0x17ec11b8676801f 0x6145358da109ce 0x4140f285dd0afe) (w 0x1b3c00e8047114e 0x1446c4011800e 0x460278010802b 0xbe434d80211961)))) (q (q (q (w 0xe43bd8a2d0fde 0x4e41708c0f0196 0x4408281851b42 0x54003800d0e8a) (w 0x22e402788a7008e 0x17fc51140118046 0x400788ee803f 0x600a88d7001a)) (q (w 0x2007c0050349 0x6031800f00da 0x54000801b11a9 0x202000c00f10ce) (w 0xf436e81050326 0x28c200dc0030022 0x1d8c5dd809d1236 0x6c50a88b910a2))) (q (q (w 0x6e0028011044e 0x6c45382ad004d 0x4006810311ae 0x6e46788d5002a) (w 0x44453802d044d 0x234a000c001000a 0xdec35b862d088e 0x4446885370016)) (q (w 0x229c00088b90006 0x646a801b002a 0x6246338ccb10a1 0xba40ed83870caa) (w 0x6c2a488d50002 0x140d28011002a 0x233c01980068003 0x6e2f68010800f))))))) (q (q (q (q (q (w 0x1e00280070349 0x30c259831b11ad 0xdc46888670206 0x1400380010036) (w 0x7ea003c00f0006 0x44001800f807a 0xa7c0004021800a 0x8ca003c0070022)) (q (w 0x199a011c0050006 0x6450b880b036a 0x17fc00d827d0522 0x21a00cc011000a) (w 0x381c0534025800e 0x61c7de87d106f2 0x121c106800105e2 0x9e00880250042))) (q (q (w 0xc002800f0049 0xac014400f8022 0x6940038027001e 0x4c47a4027800a) (w 0xc01280210002 0x17c74440038022 0x35bc5b440298022 0xa1c13e8019168e)) (q (w 0x42ff80070036 0x303200cc011000a 0x56c2ea84331522 0x7c00c840b0cda) (w 0x22c7ae801f8052 0x1c00185ff00ea 0x41401380010036 0x1400880250042)))) (q (q (q (w 0xc00988ac8007 0x9401080270002 0x4c01240038022 0x22fa009c0110002) (w 0x9c00380130056 0x1aa001c00f0006 0x3e0018549000e 0x6cc1de8bd70265)) (q (w 0x77c2238b7b0c66 0x12b429880171216 0x1c000801b11e6 0x140118003034a) (w 0x21421140138022 0xa4421383a310a6 0x18b40dd866704ee 0x343b2800b06f6))) (q (q (w 0x17fc36881a30026 0x6c0fb802303d2 0x3c00180070002 0x22e2006c0050022) (w 0x22c00f4013800e 0x152400388b7020a 0x6c0128f5d0006 0x400e85ff001a)) (q (w 0x5e0028011001e 0x64005862d0375 0x4c00b88a70116 0x1c00e85ff1eba) (w 0x401280030a92 0x14008800d001e 0x401580128003 0x2400a400188ca))))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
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
  intro h14 h15 h28 h30 h36 h44 h58 h60 h64 h79 h92 h100 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z988 u81 81),(R u101 Z1940 101),Z2765⟩,⟨⟨(R u79 Z331 79),Z4023,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1191,Z2167,Z2908⟩,⟨⟨Z520,Z4144,Z520,Z520⟩,(R u92 Z1375 92),Z2358,(R u121 Z3143 121)⟩,⟨Z777,(R u79 Z1595 79),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3323⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1044 21),(R u101 Z1998 101),Z2797⟩,⟨⟨Z400,Z4048,Z400,Z400⟩,Z1220,Z2217,(R u121 Z2931 121)⟩,⟨(R u79 Z550 79),(R (R u92 Z1444 92) u124 124),(R Z2404 u15 15),Z3205⟩,⟨(R u79 Z812 79),Z1646,Z2583,Z3427⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),Z2057,(R Z2832 u53 53)⟩,⟨⟨(R u65 Z446 65),Z4071,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1256 u17 17),(R u37 Z2284 37),(R u121 Z2978 121)⟩,⟨(R u92 Z605 92),Z1496,(R u79 Z2426 79),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z906 u17 17),Z1785,(R Z2618 u179 179),Z3519⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3923,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1156 85),(R u121 Z2106 121),Z2863⟩,⟨⟨Z475,Z4117,Z475,Z475⟩,(R u92 Z1326 92),Z2332,(R u121 Z3037 121)⟩,⟨(R u79 Z751 79),Z1566,Z2472,Z3298⟩,⟨Z946,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u60 Z2652 60),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,(R u37 Z1960 37),Z2770⟩,⟨⟨Z336,Z4027,Z336,Z336⟩,Z1196,Z2181,(R u57 Z2919 57)⟩,⟨⟨Z532,Z4152,Z532,Z532⟩,(R u92 Z1421 92),Z2369,Z3158⟩,⟨(R u14 Z791 14),(R u79 Z1599 79),Z2547,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1060 85),Z2019,(R Z2803 u117 117)⟩,⟨⟨Z404,Z4054,Z404,Z404⟩,Z1224,Z2221,(R u121 Z2935 121)⟩,⟨(R u79 Z556 79),(R u21 Z1458 21),Z2411,Z3209⟩,⟨Z822,Z1730,Z2590,Z3446⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R Z2063 u100 100),Z2840⟩,⟨⟨Z459,Z4078,Z459,Z459⟩,(R u121 Z1274 121),(R u37 Z2296 37),(R u121 Z2982 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1537,Z2435,Z3251⟩,⟨Z924,Z1809,Z2630,Z3525⟩⟩,⟨⟨⟨Z178,Z3929,Z178,Z178⟩,(R u85 Z1166 85),Z2135,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z479,Z4124,Z479,Z479⟩,Z1341,(R u14 Z2339 14),(R u121 Z3041 121)⟩,⟨(R u79 Z756 79),(R Z1579 u15 15),Z2477,Z3305⟩,⟨(R Z959 u17 17),(R u37 Z1908 37),Z2660,Z3639⟩⟩⟩,⟨⟨⟨⟨Z35,Z3752,Z35,Z35⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1972 37),(R Z2778 u53 53)⟩,⟨⟨(R Z349 u69 69),Z4034,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1201,(R (R Z2191 u44 44) u171 171),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z539 79),Z4167,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u92 Z1426 92),Z2382,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z795,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2560,Z3359⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z2031,Z2812⟩,⟨⟨(R u1 Z415 1),Z4058,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1233,Z2256,(R u121 Z2939 121)⟩,⟨Z566,(R (R Z1470 u30 30) u157 157),(R u79 Z2415 79),Z3226⟩,⟨Z894,Z1755,Z2594,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3906 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,(R u57 Z2074 57),Z2850⟩,⟨⟨(R u14 Z465 14),(R (R Z4106 u36 36) u100 100),(R u14 Z465 14),(R u14 Z465 14)⟩,Z1288,(R u101 Z2310 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1547 u78 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3259⟩,⟨Z929,(R (R Z1814 u97 97) u100 100),Z2643,Z3551⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3933,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1170 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2888⟩,⟨⟨Z500,Z4131,Z500,Z500⟩,Z1358,Z2343,(R u57 Z3112 57)⟩,⟨(R u79 Z767 79),Z1584,Z2482,(R Z3313 u124 124)⟩,⟨Z971,(R u37 Z1913 37),Z2677,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1024 92),(R u101 Z1988 101),Z2793⟩,⟨⟨Z371,Z4041,Z371,Z371⟩,Z1215,(R (R Z2195 u44 44) u171 171),(R u57 Z2927 57)⟩,⟨(R u79 Z545 79),(R u92 Z1434 92),Z2388,Z3192⟩,⟨(R u79 Z808 79),(R u92 Z1637 92),(R (R Z2567 u58 58) u178 178),Z3384⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1082 21),Z2046,Z2823⟩,⟨⟨(R u65 Z437 65),(R (R Z4067 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),(R (R Z2275 u100 100) u124 124),(R u121 Z2943 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2420,(R (R Z3232 u64 64) u191 191)⟩,⟨Z899,(R (R Z1760 u97 97) u100 100),Z2610,Z3500⟩⟩,⟨⟨⟨Z149,Z3914,Z149,Z149⟩,(R u21 Z1133 21),(R u121 Z2093 121),(R Z2856 u117 117)⟩,⟨⟨(R u14 Z471 14),(R (R Z4113 u36 36) u100 100),(R u14 Z471 14),(R u14 Z471 14)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2322 101),(R u57 Z3013 57)⟩,⟨(R u14 Z689 14),Z1557,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3263⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2647,Z3608⟩⟩,⟨⟨⟨Z285,Z4017,Z285,Z285⟩,Z1187,Z2161,Z2898⟩,⟨⟨(R Z510 u78 78),Z4137,(R Z510 u78 78),(R Z510 u78 78)⟩,(R (R Z1365 u28 28) u155 155),(R u14 Z2347 14),(R Z3129 u53 53)⟩,⟨(R u79 Z773 79),Z1588,Z2486,Z3318⟩,⟨Z981,(R u101 Z1936 101),(R (R Z2698 u100 100) u124 124),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,(R u101 Z1941 101),Z2766⟩,⟨⟨Z332,Z4024,Z332,Z332⟩,Z1193,Z2168,Z2909⟩,⟨⟨Z521,Z4146,Z521,Z521⟩,(R u92 Z1376 92),Z2361,(R u121 Z3144 121)⟩,⟨(R u14 Z788 14),(R u79 Z1596 79),(R u121 Z2516 121),Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),(R u101 Z2000 101),Z2798⟩,⟨⟨Z401,Z4049,Z401,Z401⟩,Z1221,Z2218,(R u121 Z2932 121)⟩,⟨(R u79 Z551 79),(R (R u92 Z1445 92) u124 124),(R Z2406 u15 15),Z3206⟩,⟨(R u79 Z813 79),Z1656,Z2586,Z3428⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3871,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),(R Z2058 u100 100),Z2837⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),(R u37 Z2287 37),(R u121 Z2979 121)⟩,⟨(R u92 Z607 92),Z1527,(R u79 Z2427 79),Z3239⟩,⟨(R Z908 u17 17),(R (R Z1787 u33 33) u36 36),(R Z2619 u179 179),Z3521⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3924,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1157 85),(R Z2112 u97 97),Z2869⟩,⟨⟨(R u14 Z476 14),Z4120,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u92 Z1328 92),(R u14 Z2333 14),(R u121 Z3038 121)⟩,⟨(R u79 Z752 79),Z1571,Z2473,Z3299⟩,⟨Z954,Z1905,Z2654,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,(R u37 Z1961 37),Z2771⟩,⟨⟨(R u79 Z343 79),Z4030,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1197,Z2183,(R u57 Z2920 57)⟩,⟨⟨(R Z533 u15 15),Z4153,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u92 Z1422 92),Z2372,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z792 14),Z1606,Z2551,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),Z2020,(R Z2804 u117 117)⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,Z1226,Z2222,(R u121 Z2936 121)⟩,⟨(R u79 Z557 79),(R u21 Z1461 21),(R u79 Z2412 79),Z3210⟩,⟨Z823,Z1732,Z2591,Z3470⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3901,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),Z2064,Z2841⟩,⟨⟨(R u14 Z460 14),(R (R Z4103 u36 36) u100 100),(R u14 Z460 14),(R u14 Z460 14)⟩,(R u121 Z1277 121),(R Z2299 u173 173),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u79 Z656 79),Z1539,Z2437,Z3252⟩,⟨Z925,Z1810,Z2639,Z3545⟩⟩,⟨⟨⟨Z179,Z3930,Z179,Z179⟩,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z489,Z4125,Z489,Z489⟩,Z1352,Z2340,Z3105⟩,⟨(R u79 Z757 79),Z1580,Z2478,Z3306⟩,⟨(R Z962 u17 17),(R u37 Z1910 37),(R u60 Z2662 60),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1985 101),Z2790⟩,⟨⟨Z353,Z4035,Z353,Z353⟩,Z1202,(R (R Z2192 u44 44) u171 171),(R u57 Z2924 57)⟩,⟨Z542,(R u92 Z1428 92),Z2383,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z796,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3372⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,(R u21 Z1077 21),(R Z2033 u36 36),Z2813⟩,⟨⟨(R u1 Z420 1),Z4061,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1234,Z2262,(R u121 Z2940 121)⟩,⟨Z567,(R u85 Z1475 85),Z2416,Z3227⟩,⟨Z896,Z1756,Z2600,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u57 Z2076 57),Z2851⟩,⟨⟨(R u14 Z466 14),(R (R Z4107 u36 36) u100 100),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1296,(R u101 Z2313 101),(R u57 Z3010 57)⟩,⟨(R u14 Z672 14),(R Z1550 u78 78),(R (R Z2457 u44 44) u176 176),Z3260⟩,⟨(R Z930 u81 81),(R u37 Z1873 37),Z2644,Z3557⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3936,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1171 85),Z2152,Z2889⟩,⟨⟨Z501,Z4132,Z501,Z501⟩,(R (R Z1362 u28 28) u155 155),(R u14 Z2344 14),(R u57 Z3117 57)⟩,⟨(R u79 Z768 79),(R u79 Z1585 79),Z2483,(R Z3315 u124 124)⟩,⟨Z972,(R u101 Z1932 101),Z2680,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1026 92),(R u101 Z1995 101),Z2794⟩,⟨⟨Z372,Z4042,Z372,Z372⟩,Z1216,Z2206,(R u57 Z2928 57)⟩,⟨Z546,(R u92 Z1437 92),Z2390,Z3193⟩,⟨(R u79 Z809 79),(R u92 Z1639 92),Z2573,Z3422⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3865,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),Z2047,Z2824⟩,⟨⟨(R u65 Z440 65),Z4068,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),Z2276,(R u121 Z2944 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1488 85),(R u79 Z2421 79),(R (R Z3233 u64 64) u191 191)⟩,⟨Z901,(R (R Z1761 u97 97) u100 100),Z2613,Z3501⟩⟩,⟨⟨⟨Z152,Z3916,Z152,Z152⟩,(R u21 Z1140 21),(R u121 Z2096 121),(R Z2858 u117 117)⟩,⟨⟨(R u14 Z472 14),Z4114,(R u14 Z472 14),(R u14 Z472 14)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2325,(R u57 Z3014 57)⟩,⟨(R (R (R u14 Z692 14) u30 30) u142 142),Z1558,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3292⟩,⟨Z943,(R u101 Z1889 101),Z2648,Z3609⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4018,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1188,Z2164,Z2901⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,(R (R Z1366 u28 28) u155 155),(R u14 Z2348 14),(R u121 Z3132 121)⟩,⟨(R u79 Z774 79),(R u79 Z1589 79),Z2487,Z3319⟩,⟨Z982,(R u101 Z1937 101),(R (R Z2699 u100 100) u124 124),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,Z1958,Z2767⟩,⟨⟨(R u79 Z334 79),Z4025,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1194,Z2169,Z2910⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1384,Z2366,(R u121 Z3150 121)⟩,⟨(R u14 Z789 14),Z1597,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3326⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),Z2009,Z2799⟩,⟨⟨Z402,Z4050,Z402,Z402⟩,Z1222,Z2219,(R u121 Z2933 121)⟩,⟨Z554,(R (R u92 Z1446 92) u124 124),(R Z2408 u15 15),Z3207⟩,⟨Z820,Z1712,Z2588,Z3430⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3872,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R Z2060 u100 100),Z2838⟩,⟨⟨(R u65 Z450 65),Z4075,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),(R u37 Z2290 37),(R u121 Z2980 121)⟩,⟨Z613,Z1530,(R u79 Z2428 79),Z3242⟩,⟨Z920,(R (R Z1788 u33 33) u36 36),Z2626,Z3522⟩⟩,⟨⟨⟨Z172,Z3925,Z172,Z172⟩,(R u85 Z1158 85),Z2117,Z2875⟩,⟨⟨(R u14 Z477 14),Z4122,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1331,Z2335,(R u121 Z3039 121)⟩,⟨(R u79 Z753 79),(R Z1574 u15 15),Z2474,Z3300⟩,⟨Z956,(R u37 Z1906 37),(R u60 Z2656 60),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1002,(R u37 Z1969 37),(R Z2776 u53 53)⟩,⟨⟨(R u79 Z344 79),Z4032,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1199,Z2185,(R u57 Z2921 57)⟩,⟨⟨(R Z534 u15 15),Z4163,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u92 Z1423 92),(R Z2377 u78 78),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z793 14),Z1614,Z2553,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),Z2025,Z2806⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1228,Z2250,(R u121 Z2937 121)⟩,⟨Z558,(R u21 Z1462 21),Z2413,Z3211⟩,⟨(R Z829 u78 78),(R (R Z1734 u33 33) u36 36),Z2592,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3902,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u57 Z2067 57),Z2842⟩,⟨⟨Z462,(R (R Z4104 u36 36) u100 100),Z462,Z462⟩,(R u121 Z1280 121),(R u101 Z2304 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u79 Z657 79),Z1541,Z2439,Z3257⟩,⟨Z927,Z1811,Z2641,Z3546⟩⟩,⟨⟨⟨Z181,Z3931,Z181,Z181⟩,(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,Z1353,Z2341,(R u57 Z3106 57)⟩,⟨(R u79 Z760 79),(R u79 Z1582 79),Z2479,Z3310⟩,⟨Z967,(R u37 Z1911 37),(R u60 Z2665 60),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3755,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1986 101),Z2791⟩,⟨⟨Z365,(R (R Z4038 u36 36) u100 100),Z365,Z365⟩,Z1205,(R (R Z2193 u44 44) u171 171),(R u57 Z2925 57)⟩,⟨(R u79 Z543 79),(R u92 Z1431 92),Z2385,Z3187⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3375⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,(R u21 Z1079 21),(R Z2034 u36 36),Z2814⟩,⟨⟨(R u1 Z421 1),Z4063,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R (R Z2273 u100 100) u124 124),(R u121 Z2941 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1481 85),(R u79 Z2417 79),Z3228⟩,⟨Z897,Z1757,Z2604,Z3496⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,(R u21 Z1130 21),(R u57 Z2080 57),Z2852⟩,⟨⟨Z469,(R (R Z4110 u36 36) u100 100),Z469,Z469⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2316 101),(R u57 Z3011 57)⟩,⟨(R u14 Z678 14),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3261⟩,⟨(R Z932 u81 81),(R u37 Z1875 37),Z2645,Z3560⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3938,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1180,Z2156,Z2893⟩,⟨⟨Z505,Z4133,Z505,Z505⟩,(R (R Z1363 u28 28) u155 155),(R u14 Z2345 14),(R u57 Z3118 57)⟩,⟨(R u79 Z771 79),Z1586,Z2484,(R Z3316 u124 124)⟩,⟨Z979,(R u101 Z1933 101),Z2686,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1030 92),(R u101 Z1996 101),Z2795⟩,⟨⟨(R Z375 u136 136),Z4043,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1217,Z2213,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z547,(R (R u92 Z1442 92) u124 124),Z2394,Z3200⟩,⟨(R u79 Z810 79),(R u92 Z1643 92),Z2574,Z3424⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1102 u30 30) u150 150),Z2051,(R Z2829 u53 53)⟩,⟨⟨(R u65 Z441 65),Z4069,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1248 57),(R u37 Z2278 37),(R u121 Z2945 121)⟩,⟨(R u92 Z601 92),(R u85 Z1490 85),(R u79 Z2424 79),(R (R Z3234 u64 64) u191 191)⟩,⟨Z903,Z1765,(R Z2615 u179 179),Z3505⟩⟩,⟨⟨⟨Z155,Z3917,Z155,Z155⟩,(R u21 Z1142 21),(R u121 Z2100 121),Z2859⟩,⟨⟨Z473,Z4115,Z473,Z473⟩,Z1319,Z2329,(R u57 Z3015 57)⟩,⟨(R (R (R u14 Z694 14) u30 30) u142 142),Z1560,Z2462,Z3293⟩,⟨Z944,(R u101 Z1891 101),(R u60 Z2649 60),Z3610⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4019,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1189,Z2165,Z2906⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,(R u92 Z1369 92),(R u14 Z2349 14),(R u121 Z3137 121)⟩,⟨(R u79 Z775 79),(R u79 Z1591 79),Z2488,Z3321⟩,⟨(R Z983 u81 81),(R u101 Z1938 101),Z2753,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3690,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z992,(R u37 Z1959 37),Z2768⟩,⟨⟨(R u79 Z335 79),Z4026,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1195,Z2170,Z2911⟩,⟨⟨Z528,Z4150,Z528,Z528⟩,Z1393,Z2367,(R Z3155 u117 117)⟩,⟨(R u14 Z790 14),(R u79 Z1598 79),Z2541,Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2011,(R Z2802 u117 117)⟩,⟨⟨Z403,(R (R Z4053 u36 36) u100 100),Z403,Z403⟩,Z1223,Z2220,(R u121 Z2934 121)⟩,⟨(R u79 Z555 79),Z1447,Z2409,Z3208⟩,⟨Z821,Z1729,Z2589,Z3445⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R Z2062 u100 100),Z2839⟩,⟨⟨Z455,Z4077,Z455,Z455⟩,(R u121 Z1271 121),(R u37 Z2291 37),(R u121 Z2981 121)⟩,⟨Z618,Z1533,Z2429,Z3245⟩,⟨Z922,Z1808,Z2627,Z3524⟩⟩,⟨⟨⟨Z175,(R (R Z3928 u36 36) u100 100),Z175,Z175⟩,(R u85 Z1159 85),Z2124,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u14 Z478 14),Z4123,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1339,(R u14 Z2336 14),(R u121 Z3040 121)⟩,⟨(R u79 Z755 79),(R Z1577 u15 15),Z2475,Z3304⟩,⟨(R Z957 u17 17),(R u37 Z1907 37),(R u60 Z2658 60),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3697,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1970 37),(R Z2777 u53 53)⟩,⟨⟨(R u79 Z346 79),Z4033,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1200,Z2188,(R u57 Z2922 57)⟩,⟨⟨(R Z538 u15 15),Z4164,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u92 Z1425 92),(R Z2380 u78 78),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z794,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2557,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2026,Z2811⟩,⟨⟨(R u1 Z414 1),Z4057,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1230,Z2253,(R u121 Z2938 121)⟩,⟨Z565,(R u21 Z1467 21),Z2414,Z3225⟩,⟨Z883,(R (R Z1735 u33 33) u36 36),Z2593,Z3489⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u57 Z2070 57),Z2849⟩,⟨⟨Z463,(R (R Z4105 u36 36) u100 100),Z463,Z463⟩,(R Z1282 u81 81),(R u101 Z2307 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u79 Z660 79),Z1544,Z2444,Z3258⟩,⟨Z928,(R (R Z1813 u97 97) u100 100),Z2642,Z3547⟩⟩,⟨⟨⟨Z184,Z3932,Z184,Z184⟩,(R u85 Z1169 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2887⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,Z1355,(R u14 Z2342 14),(R u57 Z3111 57)⟩,⟨(R u79 Z766 79),Z1583,Z2480,(R Z3312 u124 124)⟩,⟨Z969,(R u37 Z1912 37),Z2674,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1020 92),(R u101 Z1987 101),Z2792⟩,⟨⟨Z370,Z4040,Z370,Z370⟩,Z1206,(R (R Z2194 u44 44) u171 171),(R u57 Z2926 57)⟩,⟨(R u79 Z544 79),(R u92 Z1432 92),Z2387,Z3188⟩,⟨(R Z802 u15 15),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3378⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),Z2045,Z2815⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),(R (R Z2274 u100 100) u124 124),(R u121 Z2942 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1482 85),(R u79 Z2418 79),Z3231⟩,⟨Z898,Z1758,Z2606,Z3498⟩⟩,⟨⟨⟨Z146,Z3911,Z146,Z146⟩,(R u21 Z1131 21),(R Z2086 u33 33),(R Z2855 u117 117)⟩,⟨⟨(R u14 Z470 14),(R (R Z4112 u36 36) u100 100),(R u14 Z470 14),(R u14 Z470 14)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2320 101),(R u57 Z3012 57)⟩,⟨(R u14 Z684 14),Z1554,(R (R Z2459 u64 64) u176 176),Z3262⟩,⟨Z936,(R u37 Z1879 37),Z2646,Z3606⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3939,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1182,Z2158,Z2897⟩,⟨⟨(R Z507 u78 78),Z4134,(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1364 u28 28) u155 155),Z2346,(R u57 Z3124 57)⟩,⟨(R u79 Z772 79),(R u79 Z1587 79),Z2485,Z3317⟩,⟨Z980,(R u101 Z1934 101),(R (R Z2697 u100 100) u124 124),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u101 Z1997 101),Z2796⟩,⟨⟨(R Z376 u136 136),Z4046,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1218,Z2214,(R u121 Z2930 121)⟩,⟨Z548,(R (R u92 Z1443 92) u124 124),Z2399,Z3204⟩,⟨(R u79 Z811 79),(R u92 Z1644 92),Z2579,Z3425⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3867,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),Z2052,(R Z2830 u53 53)⟩,⟨⟨(R u65 Z443 65),Z4070,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1251 57),(R u37 Z2281 37),(R u121 Z2977 121)⟩,⟨(R u92 Z603 92),(R u85 Z1493 85),Z2425,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z904 u17 17),Z1782,(R Z2616 u179 179),Z3517⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,(R u21 Z1144 21),(R u121 Z2102 121),Z2862⟩,⟨⟨Z474,Z4116,Z474,Z474⟩,(R u92 Z1325 92),Z2330,(R u121 Z3036 121)⟩,⟨(R (R (R u14 Z695 14) u30 30) u142 142),Z1562,Z2467,Z3294⟩,⟨Z945,(R u101 Z1895 101),Z2651,Z3612⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z4022 u36 36) u100 100),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1190,Z2166,Z2907⟩,⟨⟨Z516,Z4141,Z516,Z516⟩,(R u92 Z1372 92),Z2356,(R u121 Z3138 121)⟩,⟨(R u79 Z776 79),Z1592,(R u57 Z2490 57),Z3322⟩,⟨(R Z985 u81 81),(R u101 Z1939 101),Z2764,Z3666⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
