import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2512676 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 14698602707) (lf 141838207991812) (lf 141838207991812)) (node (lf 15100813457) (lf 9445746397716005126304) (lf 15100813457) (lf 15100813457)) (node (lf 106114751783057) (lf 508966138500743216) (lf 106114751783057) (lf 106114751783057)) (node (lf 140200551866551) (lf 3309867) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 2751537159) (lf 9076770979996205891734) (lf 2751537159) (lf 2751537159)) (node (lf 10847144907794660253702) (lf 131407143297191) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12684927125) (lf 17114783959) (lf 12684927125) (lf 12684927125)) (node (lf 1679557) (lf 3187075) (lf 1679557) (lf 1679557))) (node (node (lf 10134659219) (lf 15101305051) (lf 10134659219) (lf 10134659219)) (node (lf 8560081976655523119240) (lf 15638257833) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953526455) (lf 140754267504828) (lf 12953526455) (lf 12953526455)) (node (lf 1794255) (lf 126455112319016) (lf 1794255) (lf 1794255))) (node (node (lf 118209782145159) (lf 140202833862871) (lf 118209782145159) (lf 118209782145159)) (node (lf 11745419407) (lf 69826572574799) (lf 11745419407) (lf 11745419407)) (node (lf 1581245) (lf 9408965512754617893054) (lf 1581245) (lf 1581245)) (lf 1712209))) (node (node (node (lf 4630814725) (lf 120960776290500) (lf 4630814725) (lf 4630814725)) (node (lf 11611218085) (lf 15906414757) (lf 11611218085) (lf 11611218085)) (node (lf 106114751733905) (lf 9445818464107209818288) (lf 106114751733905) (lf 106114751733905)) (node (lf 17114325175) (lf 3162443) (lf 17114325175) (lf 17114325175))) (node (node (lf 112161729912964) (lf 6376104027) (lf 112161729912964) (lf 112161729912964)) (node (lf 127005338443943) (lf 9076843046387410583718) (lf 127005338443943) (lf 127005338443943)) (node (lf 103366039732372) (lf 16577650871) (lf 103366039732372) (lf 103366039732372)) (node (lf 6912925767) (lf 139647641436176) (lf 6912925767) (lf 6912925767))) (node (node (lf 1220755) (lf 1810637) (lf 1220755) (lf 1220755)) (node (lf 12483674284) (lf 1941613) (lf 12483674284) (lf 12483674284)) (node (lf 12819341499) (lf 2089087) (lf 12819341499) (lf 12819341499)) (node (lf 7315628109) (lf 123158187999296) (lf 7315628109) (lf 7315628109))) (node (node (lf 6241624097) (lf 17114587355) (lf 6241624097) (lf 6241624097)) (node (lf 8781505959783715618958) (lf 132507192058031) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 69823350956091) (lf 17248952545) (lf 69823350956091) (lf 69823350956091)) (lf 7583965261))) (node (node (node (lf 2617319431) (lf 1761367) (lf 2617319431) (lf 2617319431)) (node (lf 11342749829) (lf 129757540286628) (lf 11342749829) (lf 11342749829)) (node (lf 1532083) (lf 2023603) (lf 1532083) (lf 1532083)) (node (lf 35738289143840) (lf 3342667) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 11745222791) (lf 14698569883) (lf 11745222791) (lf 11745222791)) (node (lf 127005875364007) (lf 7584161895) (lf 127005875364007) (lf 127005875364007)) (node (lf 4161200166) (lf 17114816731) (lf 4161200166) (lf 4161200166)) (node (lf 127008023044231) (lf 1753174) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 47832446984199) (lf 53332690001999) (lf 47832446984199) (lf 47832446984199)) (node (lf 15906250925) (lf 16175177901) (lf 15906250925) (lf 15906250925)) (node (lf 16845856923) (lf 69826371108926) (lf 16845856923) (lf 16845856923)) (node (lf 6376005711) (lf 139653010145376) (lf 6376005711) (lf 6376005711))) (node (node (lf 12819112091) (lf 17114587343) (lf 12819112091) (lf 12819112091)) (node (lf 62126769446959) (lf 140203773452495) (lf 62126769446959) (lf 62126769446959)) (node (lf 69823216705591) (lf 3195139) (lf 69823216705591) (lf 69823216705591)) (lf 62128917192721))) (node (node (node (lf 13355786375) (lf 51682885550102) (lf 13355786375) (lf 13355786375)) (node (lf 30239724216359) (lf 60480119693350) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685041813) (lf 1859763) (lf 12685041813) (lf 12685041813)) (node (lf 9445602264933595545776) (lf 3309933) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 7674638256168252850312) (lf 6510321755) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 468400752277372964) (lf 7584161833) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 9076653869361651925158) (lf 16846266589) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57179973926920) (lf 2080894) (lf 57179973926920) (lf 57179973926920))) (node (node (lf 118209782145171) (lf 69825364418639) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449485359) (lf 1941677) (lf 7449485359) (lf 7449485359)) (node (lf 12953559227) (lf 9445881521099734106302) (lf 12953559227) (lf 12953559227)) (lf 4058707078566841466894)) (node (node (lf 4362346513) (lf 53332622835744) (lf 4362346513) (lf 4362346513)) (node (lf 62126769446953) (lf 1974385) (lf 62126769446953) (lf 62126769446953)) (node (lf 12953575607) (lf 3326231) (lf 12953575607) (lf 12953575607)) (lf 1080978823360118928)))) (node (node (node (node (lf 1204359) (lf 14161584277) (lf 1204359) (lf 1204359)) (node (lf 15101075617) (lf 9445746396616225063072) (lf 15101075617) (lf 15101075617)) (node (lf 132504104607919) (lf 132507192107217) (lf 132504104607919) (lf 132504104607919)) (node (lf 17114325179) (lf 3326251) (lf 17114325179) (lf 17114325179))) (node (node (lf 2751537157) (lf 9076798002144061472918) (lf 2751537157) (lf 2751537157)) (node (lf 10847144912193109417990) (lf 9076870068535266394310) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 103366442500260) (lf 17114783927) (lf 103366442500260) (lf 103366442500260)) (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957))) (node (node (lf 14161191059) (lf 1810651) (lf 14161191059) (lf 14161191059)) (node (lf 8560118009301034123400) (lf 132506789404841) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12416639145) (lf 140754267373756) (lf 12416639145) (lf 12416639145)) (node (lf 14631420108) (lf 131952670539816) (lf 14631420108) (lf 14631420108))) (node (node (lf 14698373275) (lf 15101321431) (lf 14698373275) (lf 14698373275)) (node (lf 16040452263) (lf 69826572574767) (lf 16040452263) (lf 16040452263)) (node (lf 1548461) (lf 17249067249) (lf 1548461) (lf 1548461)) (lf 7583965263))) (node (node (node (lf 9463472261) (lf 120960776290452) (lf 9463472261) (lf 9463472261)) (node (lf 11611218085) (lf 129757943185604) (lf 11611218085) (lf 11611218085)) (node (lf 132504104607913) (lf 2056439) (lf 132504104607913) (lf 132504104607913)) (node (lf 17114325167) (lf 3195211) (lf 17114325167) (lf 17114325167))) (node (node (lf 9731956871) (lf 51683221266458) (lf 9731956871) (lf 9731956871)) (node (lf 100616656707719) (lf 9076870068535266164902) (lf 100616656707719) (lf 100616656707719)) (node (lf 103366442385556) (lf 2089211) (lf 103366442385556) (lf 103366442385556)) (node (lf 5839052807) (lf 1376296) (lf 5839052807) (lf 5839052807))) (node (node (lf 1220741) (lf 1826911) (lf 1220741) (lf 1220741)) (node (lf 7315267629) (lf 200118431744044) (lf 7315267629) (lf 7315267629)) (node (lf 16845873339) (lf 8523726942) (lf 16845873339) (lf 16845873339)) (node (lf 15906513101) (lf 139650862661696) (lf 15906513101) (lf 15906513101))) (node (node (lf 414364152811913228) (lf 140202699579599) (lf 414364152811913228) (lf 414364152811913228)) (node (lf 1450033) (lf 140203907735759) (lf 1450033) (lf 1450033)) (node (lf 35738356211759) (lf 17248952513) (lf 35738356211759) (lf 35738356211759)) (lf 62128917192781))) (node (node (node (lf 4765048839) (lf 6308945990) (lf 4765048839) (lf 4765048839)) (node (lf 1417381) (lf 129757942939812) (lf 1417381) (lf 1417381)) (node (lf 1466515) (lf 2056419) (lf 1466515) (lf 1466515)) (node (lf 35738289045536) (lf 3277149) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 113811198697607) (lf 16846119067) (lf 113811198697607) (lf 113811198697607)) (node (lf 127005338427527) (lf 860263) (lf 127005338427527) (lf 127005338427527)) (node (lf 4161200150) (lf 16846119099) (lf 4161200150) (lf 4161200150)) (node (lf 117661570228358) (lf 1835104) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 1252030384766599174) (lf 69825498701911) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 15906349229) (lf 16175177933) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 140204578824415) (lf 1548349) (lf 1548349)) (node (lf 7449747535) (lf 131956831289446) (lf 7449747535) (lf 7449747535))) (node (node (lf 855771900466610318) (lf 1843297) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 35737416605737) (lf 140203773452463) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115691405495) (lf 3293443) (lf 106115691405495) (lf 106115691405495)) (lf 132506252353743))) (node (node (node (lf 13355901063) (lf 9076798002144061571270) (lf 13355901063) (lf 13355901063)) (node (lf 56628540153895) (lf 57181517430822) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685090981) (lf 1728691) (lf 12685090981) (lf 12685090981)) (node (lf 9445602264933595480224) (lf 3342701) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 1204243) (lf 6510321741) (lf 1204243) (lf 1204243)) (node (lf 468396903785332744) (lf 7584161833) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 9076653869361651925142) (lf 16846266557) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 57179973910536) (lf 100066832859176) (lf 57179973910536) (lf 57179973910536))) (node (node (lf 12282159239) (lf 12913288357382577635406) (lf 12282159239) (lf 12282159239)) (node (lf 7449600047) (lf 1957999) (lf 7449600047) (lf 7449600047)) (node (lf 12953559227) (lf 9445881521099733975230) (lf 12953559227) (lf 12953559227)) (lf 14966989007)) (node (node (lf 6509830161) (lf 53332488618016) (lf 6509830161) (lf 6509830161)) (node (lf 62125695639569) (lf 508967238281003088) (lf 62125695639569) (lf 62125695639569)) (node (lf 12953575599) (lf 3211559) (lf 12953575599) (lf 12953575599)) (lf 1761491)))) (node (node (node (node (lf 9798992004) (lf 14832836757) (lf 9798992004) (lf 9798992004)) (node (lf 123708011454609) (lf 1892579) (lf 123708011454609) (lf 123708011454609)) (node (lf 132503030833321) (lf 132507057660081) (lf 132503030833321) (lf 132503030833321)) (node (lf 12819292335) (lf 3178801) (lf 12819292335) (lf 12819292335))) (node (node (lf 2751602697) (lf 9076798001593970114710) (lf 2751602697) (lf 2751602697)) (node (lf 100617059377319) (lf 9076870068535266394278) (lf 100617059377319) (lf 100617059377319)) (node (lf 103366442500244) (lf 16577781975) (lf 103366442500244) (lf 103366442500244)) (node (lf 1630279) (lf 1179664) (lf 1630279) (lf 1630279))) (node (node (lf 14161240211) (lf 1843421) (lf 14161240211) (lf 14161240211)) (node (lf 385069) (lf 16175145129) (lf 385069) (lf 385069)) (node (lf 12953526441) (lf 137454792966332) (lf 12953526441) (lf 12953526441)) (node (lf 6241787981) (lf 139649252048936) (lf 6241787981) (lf 6241787981))) (node (node (lf 119859250946194) (lf 17114603743) (lf 119859250946194) (lf 119859250946194)) (node (lf 16040583343) (lf 13503584176538181550126) (lf 16040583343) (lf 16040583343)) (node (lf 1564735) (lf 17249067233) (lf 1564735) (lf 1564735)) (lf 62128917192783))) (node (node (node (lf 11074183301) (lf 118761350267028) (lf 11074183301) (lf 11074183301)) (node (lf 11342749829) (lf 129757943185572) (lf 11342749829) (lf 11342749829)) (node (lf 132504104607889) (lf 2023651) (lf 132504104607889) (lf 132504104607889)) (node (lf 1581121) (lf 3260747) (lf 1581121) (lf 1581121))) (node (node (lf 11745239183) (lf 14967087323) (lf 11745239183) (lf 11745239183)) (node (lf 127005875314855) (lf 9076870067985174806694) (lf 127005875314855) (lf 127005875314855)) (node (lf 1499191) (lf 2056411) (lf 1499191) (lf 1499191)) (node (lf 127008023109831) (lf 1490998) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1237015) (lf 53332690034775) (lf 1237015) (lf 1237015)) (node (lf 7315365933) (lf 1974509) (lf 7315365933) (lf 7315365933)) (node (lf 16845889723) (lf 8523726910) (lf 16845889723) (lf 16845889723)) (node (lf 14832738501) (lf 131955757547606) (lf 14832738501) (lf 14832738501))) (node (node (lf 10805797015) (lf 14967038159) (lf 10805797015) (lf 10805797015)) (node (lf 35737416622121) (lf 140203907735727) (lf 35737416622121) (lf 35737416622121)) (node (lf 69823350956087) (lf 17248821441) (lf 69823350956087) (lf 69823350956087)) (lf 7584096337))) (node (node (node (lf 10134560903) (lf 6308945942) (lf 10134560903) (lf 10134560903)) (node (lf 1351813) (lf 1892455) (lf 1351813) (lf 1351813)) (node (lf 12282388627) (lf 2056403) (lf 12282388627) (lf 12282388627)) (node (lf 35738154827808) (lf 3211615) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 13892968591) (lf 9224371956933029675162) (lf 13892968591) (lf 13892968591)) (node (lf 127005875298439) (lf 7047274537) (lf 127005875298439) (lf 127005875298439)) (node (lf 3691298838) (lf 17249034477) (lf 3691298838) (lf 3691298838)) (node (lf 126457663250566) (lf 1884262) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 12282159251) (lf 69825498701903) (lf 12282159251) (lf 12282159251)) (node (lf 1433647) (lf 16175177901) (lf 1433647) (lf 1433647)) (node (lf 4362575931) (lf 140204578824383) (lf 4362575931) (lf 4362575931)) (lf 6375989319)) (node (node (lf 999903581619568782) (lf 53332622934096) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 62126769446957) (lf 131407143362735) (lf 62126769446957) (lf 62126769446957)) (node (lf 12953575611) (lf 3326211) (lf 12953575611) (lf 12953575611)) (lf 132505178595473))) (node (node (node (lf 13356032135) (lf 8191327264458147414166) (lf 13356032135) (lf 13356032135)) (node (lf 56627600613383) (lf 495453140528185382) (lf 56627600613383) (lf 56627600613383)) (node (lf 12685090965) (lf 1126035161941164210) (lf 12685090965) (lf 12685090965)) (node (lf 1613893) (lf 3211631) (lf 1613893) (lf 1613893))) (node (node (lf 1543675923) (lf 1567305453124927564) (lf 1543675923) (lf 1543675923)) (node (lf 468400752277356552) (lf 860201) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 9076626847213796245654) (lf 17248919741) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 181425459019852) (lf 105564391079976) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 14429642887) (lf 123710025195735) (lf 14429642887) (lf 14429642887)) (node (lf 11879702695) (lf 69826572574823) (lf 11879702695) (lf 11879702695)) (node (lf 1548475) (lf 9445881521099197104318) (lf 1548475) (lf 1548475)) (lf 16040714439)) (node (node (lf 6510092321) (lf 9445746397716005191888) (lf 6510092321) (lf 6510092321)) (node (lf 91880723694654925561987088) (lf 508967238281003056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 17114341567) (lf 3162411) (lf 17114341567) (lf 17114341567)) (lf 1794259)))) (node (node (node (node (lf 4630585349) (lf 14832672917) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 15906709669) (lf 1351717) (lf 1351717)) (node (lf 132504104607917) (lf 9445818464107210014896) (lf 132504104607917) (lf 132504104607917)) (node (lf 140200551833775) (lf 3178821) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 92918464454791) (lf 15101272279) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218610196615) (lf 8781695141208057757862) (lf 96218610196615) (lf 96218610196615)) (node (lf 101167016476820) (lf 16577781943) (lf 101167016476820) (lf 101167016476820)) (node (lf 5839118407) (lf 117657408552976) (lf 5839118407) (lf 5839118407))) (node (node (lf 7748434236364146507923) (lf 15101305037) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 163831125229612) (lf 131957033582760) (lf 163831125229612) (lf 163831125229612)) (node (lf 105565532897448) (lf 140753327849660) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315529805) (lf 123157516910646) (lf 7315529805) (lf 7315529805))) (node (node (lf 4093911067) (lf 14967070935) (lf 4093911067) (lf 4093911067)) (node (lf 16040452239) (lf 132507192058063) (lf 16040452239) (lf 16040452239)) (node (lf 35738356244535) (lf 17249067201) (lf 35738356244535) (lf 35738356244535)) (lf 6510223437))) (node (node (node (lf 1105927) (lf 120960373522580) (lf 1105927) (lf 1105927)) (node (lf 1384613) (lf 127558517031076) (lf 1384613) (lf 1384613)) (node (lf 1499315) (lf 2023635) (lf 1499315) (lf 1499315)) (node (lf 35738289143856) (lf 3293515) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 13892722831) (lf 16846135515) (lf 13892722831) (lf 13892722831)) (node (lf 127004935774343) (lf 1908841) (lf 127004935774343) (lf 127004935774343)) (node (lf 34638307581975) (lf 2056379) (lf 34638307581975) (lf 34638307581975)) (node (lf 127007486173319) (lf 1572928) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 47832446984211) (lf 69825498701915) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315234829) (lf 16175177933) (lf 7315234829) (lf 7315234829)) (node (lf 12550824091) (lf 8523595838) (lf 12550824091) (lf 12550824091)) (node (lf 15906611405) (lf 126458870415456) (lf 15906611405) (lf 15906611405))) (node (node (lf 10805797007) (lf 17114587351) (lf 10805797007) (lf 10805797007)) (node (lf 62125695688745) (lf 132507191861423) (lf 62125695688745) (lf 62125695688745)) (node (lf 69823350956079) (lf 1157564758318907584) (lf 69823350956079) (lf 69823350956079)) (lf 7583965201))) (node (node (node (lf 11208302727) (lf 5839044630) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 60480119693382) (lf 1368103) (lf 1368103)) (node (lf 12685041829) (lf 2056371) (lf 12685041829) (lf 12685041829)) (node (lf 7121298999747529801888) (lf 3318163) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 7674638256168252850316) (lf 1810525) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1384489) (lf 925801) (lf 1384489) (lf 1384489)) (node (lf 101717107859607) (lf 17249034429) (lf 101717107859607) (lf 101717107859607)) (node (lf 57179973926980) (lf 1966192) (lf 57179973926980) (lf 57179973926980))) (node (node (lf 14429642899) (lf 69825364451415) (lf 14429642899) (lf 14429642899)) (node (lf 4228259887) (lf 1941709) (lf 4228259887) (lf 4228259887)) (node (lf 4362575917) (lf 9445881521099734106334) (lf 4362575917) (lf 4362575917)) (lf 5302181903)) (node (node (lf 1318945) (lf 53332622934048) (lf 1318945) (lf 1318945)) (node (lf 35737416572945) (lf 1144046262788145326) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115691372719) (lf 3350935) (lf 106115691372719) (lf 106115691372719)) (lf 132506252353741))) (node (node (node (lf 1122313) (lf 9076798002144061571222) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 128108608413863) (lf 56628540203047) (lf 56628540203047)) (node (lf 12416491669) (lf 17114783975) (lf 12416491669) (lf 12416491669)) (node (lf 178125984538628) (lf 3285391) (lf 178125984538628) (lf 178125984538628))) (node (node (lf 1812127763) (lf 15101305051) (lf 1812127763) (lf 1812127763)) (node (lf 6789194545579406164104) (lf 16175145191) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9076653868811560468630) (lf 140754267504860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794253) (lf 123156577386536) (lf 1794253) (lf 1794253))) (node (node (lf 14429905047) (lf 123710025162959) (lf 14429905047) (lf 14429905047)) (node (lf 16040468655) (lf 62129856897103) (lf 16040468655) (lf 16040468655)) (node (lf 12953559213) (lf 9445881518900173848766) (lf 12953559213) (lf 12953559213)) (lf 16040845519)) (node (node (lf 12953329809) (lf 9445746397716005191840) (lf 12953329809) (lf 12953329809)) (node (lf 132503030849705) (lf 508967238012370992) (lf 132503030849705) (lf 132503030849705)) (node (lf 12819325111) (lf 3195179) (lf 12819325111) (lf 12819325111)) (lf 1728659)))))
set_option maxRecDepth 65536 in
private def p2512676 : Prog := (q (q (q (q (q (q (q (q (w 0x4ea1eac1a90425 0xc6415243d7821e 0x23c09443d98622 0xcfa1edc31b0406) (w 0xc3c11143dd8656 0x5ec064421d843a 0xd9c1a1417582ea 0xb341ee417b8656)) (q (w 0xe2a111c3c3078a 0xcac1a1430f8746 0x5ee0b0817a87bf 0xd0a1f0c3af0772) (w 0xf8e1b2832b02c6 0xf961d58145075d 0xd3a1f3c32b0681 0xd941ef43e982da))) (q (q (w 0x8dc164834487d7 0xfbe166834687db 0xe3a1f8c3170681 0x31c0de8381072e) (w 0x75e0eb821287e7 0xe0a1fac1610685 0x4ea1c1c0c706ee 0xcbc06443f78646)) (q (w 0xde61bb837887f3 0x8d20c0c1810191 0x91c13e4235865a 0xe061c080c687f7) (w 0x6521fec3290279 0x5b409843ff80ee 0xcce199831c8263 0xe921abc32b06ad)))) (q (q (q (w 0x58c0644401804a 0x94c109440382ba 0xdd61bb83748427 0x9ea023c113008d) (w 0x7c413c437783da 0xcce100833283e3 0x322202c10f0245 0xaec0dc44078152)) (q (w 0x7b40db41b983da 0x5660ac80c88577 0xd62204c2d90519 0x68c14743598656) (w 0x7fc08a831c8817 0x103e0fd821e881b 0x53e0a8814f0639 0x96c0de830f0729))) (q (q (w 0x5660af815882a3 0x86a0afc2dd0695 0x7409e425b84be 0x77417b430f8036) (w 0x104614282a4872b 0xd02207c227081d 0x641544413859a 0x105e18c8122882b)) (q (w 0x20e5c1cb0505 0x940dd437586ea 0x106e0f783008833 0x4e20c0c1870301) (w 0xc9c1eb418781c6 0x107616e82fc87af 0x107e1d280fb076d 0x82a210c1ef0749))))) (q (q (q (q (w 0xa141514423848a 0xcfc1898290884b 0xd74185835e884f 0x75e12c81d686bb) (w 0x21afc3730001 0xdf4063400186e2 0x31e1bf80c686e3 0x6f21b9c3890379)) (q (w 0xe340de437d8716 0xe261c781bc86ff 0xdc20dec3910379 0xe841b943718742) (w 0x61d1800086e7 0xdf2063c3a3018d 0xe7c1bf437d8746 0xd7e1cb835e86ff))) (q (q (w 0xaa21c4c3970711 0x6041fb438b864e 0xe3e0f9827c871b 0xd321c8c2b70835) (w 0xe5e18982ad05b6 0x6ea006c00d0245 0x3441fc439f83da 0xd6a068c3470686)) (q (w 0xb6c17e43a18656 0xfde127834e8747 0xfe60f281eb0379 0xc0220dc3170689) (w 0x6521f6c27b07da 0xe64165442981f2 0x93c13b43998712 0x10ae0a08404849f)))) (q (q (q (w 0x93a216c32f0685 0x55c0ca424f8472 0x10c616482fa885f 0xd3209dc1410275) (w 0xf9a219c0d701b2 0x43c0a3443586ce 0xe1221bc12b0252 0x504092437186e2)) (q (w 0xd8c1ab4385821e 0x6260c483a08873 0x10ee03080590009 0xd0a1c2c1610709) (w 0x83a21ec129062e 0x74c1a5443f83f6 0x4ea0e9c25504f2 0x4fa09dc329021e))) (q (q (w 0xd8c1ef4441816a 0x110e0b7819287bf 0x111617480b10549 0x111e1f98169069d) (w 0x436086807f0335 0xd02224c32f0681 0x112e064840305aa 0x41e08381030191)) (q (w 0x492226c0490009 0x9241ee400d801a 0x81c09442d385a6 0x113e0528138840f) (w 0x282228c23f0385 0x2c01440a180a2 0x642005c0370072 0xda419f402982da)))))) (q (q (q (q (q (w 0xe6166833e806f 0xd6200bc0170829 0x7b413c435986ce 0x114e16c8344882b) (w 0xa3220ec2b10839 0x9d222ac2d10126 0xa14146445783da 0x61e072818688b3)) (q (w 0x116e02a805b0009 0x1132110c1fb0441 0x3ac17e444d8096 0x69c0eb81d888bb) (w 0x9141a341a785c2 0x766142831c83af 0xd7222fc07d04ed 0x1f40c842ed85da))) (q (q (w 0x118e144820e88c3 0xd72232c26506b9 0x832233c2eb04e2 0x87a0e6c20b039a) (w 0x892106c21b0036 0x72c1a3446980ba 0x112616684488397 0x8d2235c285051d)) (q (w 0xdb41fa423584ba 0x11be0b6818e88db 0xc1a238c0f905fd 0x6d410d447385de) (w 0x87e100821e88eb 0x4fa23bc36907dd 0xd8c19f44798652 0xf7223dc32b059a)))) (q (q (q (w 0x4f223ec24506ca 0x43c093447f815a 0x120e0a1808f0903 0x11a151c31f0545) (w 0x8d2242c1ff0092 0x322100c2410402 0x6140bf840308a6 0xacc15b83d2846b)) (q (w 0x34c0a480c887a7 0x10420a4c343067e 0x92c1ae44118162 0x76c141445385b6) (w 0xa0e193841083b7 0x108a0e5c2470395 0xe5a123c1fb044e 0x9640d343978616))) (q (q (w 0xa9c18682aa834f 0x69e0f181a684b3 0xd1c21e831508c5 0xd941ab42a78686) (w 0x62619181888557 0xa5a06cc0d90531 0x58c1a342978352 0x13c09a430d85aa)) (q (w 0x76e0ed827e8823 0xbec17f80cb0731 0x10f612b834a8847 0x71613c81c504ed) (w 0x121e11681df0385 0xe84178822d0385 0x73c1b3831f06b2 0x12260b0843502f6))))) (q (q (q (q (w 0xd9c1ac84870741 0x58421a817b039e 0xcac1b3841286b3 0xb2422e43a182c2) (w 0x26c14c445d876e 0xb6c22e819907ca 0x58421a8367031a 0xedc1588323075a)) (q (w 0x12241da83590742 0xe8613881c286b3 0xd9c1ac835d045a 0x58421a817b039e) (w 0x10841db417d82fa 0x1141188064845b 0x8c60a18404808b 0x11fa1acc1b10551))) (q (q (w 0xc3c1564421864e 0x10d60d88468861f 0x85222ec1b30559 0x26c0984469809e) (w 0x11960b2846488ff 0x6d2243c3110245 0x94c20a401d803a 0x7b41298274836b)) (q (w 0x7a60f483f28913 0x122e17f80cb05f5 0x7ac246c23b04f5 0x7440ea81b6891f) (w 0xca402f840e83a3 0x5bc0b4838080bf 0x5be075819a82d3 0xaa20eac17d0771)))) (q (q (q (w 0x5dc064440f816a 0xe141d6417382e6 0x124616c8290870b 0x10ba249c1f70385) (w 0xdac1e4442f81e6 0xc4c14543c986d2 0x125e15f828a892b 0x2ea027c04f0265)) (q (w 0x10441ba8009000e 0x261428496800f 0xc020a0c1410759 0x3be17d82e501de) (w 0x11c2208c16b0701 0x62c176449785ba 0x11aa24cc40305db 0x1f41bb446b8582))) (q (q (w 0xd8c24c83de86ef 0x11ae047846a87bf 0x322227c181089d 0x8c207fc0ff020a) (w 0x5fc0644105811e 0x7541d74231830a 0x9a613483a08933 0x10820ddc1e10375)) (q (w 0x3c40c943a1821e 0xe141d7442182d6 0x126e02a8004870b 0x12761b481f30501) (w 0x125224fc2e305f9 0x125601c82c5059a 0xa92045c08b0811 0xbbc18442e985d2))))))) (q (q (q (q (q (q (w 0x12861b480388813 0x106e09182c90835 0xa92078c0f1093d 0x61409f43a38746) (w 0x10460b38410830b 0xd040cc82d502e9 0xd0602683d685ab 0xeda179c2f30549)) (q (w 0xeda15cc3ab0572 0x112408343d7856e 0x32420382f28893 0x37418342f3863e) (w 0xafc22c40e381c6 0xc9c0588184860f 0xc4073845c830b 0x50c1d04031806a))) (q (q (w 0x39e1938444806b 0x362018c0e10061 0x60c225409f813e 0xc2c18b813e81b3) (w 0xac415a83c281c3 0xe8618582e88563 0xb6c09f816506a1 0x13415482590632)) (q (w 0xc9c1098215034a 0x10b4064421384a6 0x4405142598806 0x90c12481c28023) (w 0xc6603d83a48147 0x3460cd810101a1 0xf42076c0ed0885 0xa42080c36906c6)))) (q (q (q (w 0x102a1e8c2d70342 0xe02048c2850122 0x8aa216c15502ae 0x16c0c2422b84ae) (w 0x4d4009821884af 0x7740e1401380a2 0x101c0d082a9054a 0xc54197832d041e)) (q (w 0x14616082850616 0x70a09ac04d0429 0x2b410942198342 0x6bc10c42138586) (w 0x3221cbc32d072e 0xb6418b832f030a 0x70a221c3470686 0x7d418444458486))) (q (q (w 0x5140cc41f58752 0x22409143a98216 0x81c1484459828a 0x5d418b8458840f) (w 0x42c0a283a905aa 0x60c23342d582c2 0x8620c1c44b0386 0xea601c8495065a)) (q (w 0x7cc24e81df0611 0x564083840888b3 0x11ec1dc410782b6 0x9c4176415b848a) (w 0x3fc23980c884e3 0xb34189832f0116 0xab207fc3a9058a 0x2ce17a80b3035e))))) (q (q (q (q (w 0x60a0d7c30d04b1 0x9a41ef82ed0486 0xf2a0c1c2d30656 0x79c246426983aa) (w 0x119c13880d883cf 0x60c13440d98656 0xebc0b083ee8307 0x90c08381c284d3)) (q (w 0x112418441078492 0xb34083834b05b6 0x9d40f083af04a6 0x60c1298269046e) (w 0x7840758308820f 0x83a0c1c279032a 0x7d2090c4270242 0xbbc0ca80eb01ee))) (q (q (w 0x6bc03e81210432 0x11ec16682f90446 0x54c01c832d062a 0x1f40c1403987de) (w 0x54c166834b05b6 0xe601c825307de 0xc240e182eb0771 0x65413d80eb03c2)) (q (w 0x90c166807d02a6 0x3de01c82370492 0xb3407b83e70771 0x3dc129845e81ef) (w 0xecc0838039046e 0x3de0b083ae8073 0x41e1db81f10749 0x6241f981670775)))) (q (q (q (w 0xf0c1e280f503d6 0x36c17e40d781ae 0x60e01c83b681b7 0x62624c8253082a) (w 0xb64180817502dd 0x122411b83470592 0xedc03b82b703da 0x62407b84990072)) (q (w 0x74c1c4416f875e 0x5a40e28189849e 0x94c0ca819101e6 0xac421883dc81e7) (w 0xb6c13d83c1046e 0xd6c1ae80d7063e 0x10541258251049a 0xcac0ca819102ca))) (q (q (w 0x54c0b78039078a 0x5bc21481b50306 0x5bc03e818302a6 0xd0c11b837681af) (w 0x9da0f8c3c50656 0xb2411b82fd08a6 0xee419583e70686 0x1f407c819302ca)) (q (w 0x60c06b816f03e2 0x6d201cc0390572 0x5bc0c1803900fa 0x8ac0f440398766) (w 0x19e0ab815500ce 0x6540c880f50821 0x11a4009837481af 0x7ac11d82748027)))))) (q (q (q (q (q (w 0x3b4127844681eb 0x94c07981d302ae 0x8c0cf40f380fa 0x5be0f681b9036e) (w 0x3bc17280c50731 0xe1c1ce816f0352 0x7b4211837306fa 0x1c097834e818b)) (q (w 0x6f40098023073e 0xb1a003c1a7042a 0x21c1488293050a 0xc0405e819d0592) (w 0x4e07d80250832 0x9cc01c836b076d 0x8540bc8340804b 0x6ac00383ad0282))) (q (q (w 0xed41b9838702de 0x69c0af80f50472 0xeac1dc82530912 0x9cc01c8367004a) (w 0xdac15c4007875e 0xef2012c2730072 0x1e0038025057a 0x96126823904ed)) (q (w 0x5541c1839901b5 0xfe40f2819302ae 0x71413c80f90852 0xeac07983b881b7) (w 0xe40e283b706c6 0xee2077c00704e6 0x3bc1db825306c6 0xeaa077c2730072)))) (q (q (q (w 0xeaa06dc02501b6 0xd2406d8251018a 0x3bc17c848f06de 0x6341398039004a) (w 0x1e003807d000e 0x1e00382bd0755 0xe2406b84210859 0x35e0b2834e818b)) (q (w 0x1262062c48f0189 0x9406240db8692 0x11ec1db81e5004b 0x36c13c8277046e) (w 0xf7c06c844481df 0xeda06cc36305a6 0x92c12880d9004a 0x36c03e80db01de))) (q (q (w 0x3661b582d4804b 0x35e08480d7032d 0xf9406c810700fe 0xebc00380b702c2) (w 0x36601283b904a6 0x5841f280d70631 0x36403b8007016e 0x941dc8253075e)) (q (w 0xee412983e881af 0x100a012c0d7004a 0x43c0a18163089e 0x1c06bc1050646) (w 0xed206cc025075a 0x1c1db83d50426 0x3641dc8025075a 0xed409a803481b7))))) (q (q (q (q (w 0x3641dc80db02be 0xd601283ad000e 0xd412980d70771 0x1e01283ad000e) (w 0x57408883db0639 0x96195831f05e6 0x40201ac2b30769 0xefc1e383c908fe)) (q (w 0xe600383cf0072 0xb341b480f703ad 0x124c14040d78072 0xfa4075824b08b2) (w 0x5b40c8807708de 0xcb41b481d702a6 0xeb412282cd006e 0xde06b803902b6))) (q (q (w 0x10b201cc0070765 0x37418440d786be 0x6bc11880e105de 0x8640f9830d08b6) (w 0xc5419681210346 0xdc16684770942 0xde01c8369048a 0xeba06cc0830779)) (q (w 0x59403a40db86da 0xcc1a6824b01b2 0x113412c82dd02be 0xce12283c50386) (w 0x107c0b280850335 0xb7420e834d01d6 0x124032803307c2 0xa9c16b82d9076e)))) (q (q (q (w 0xb24196832f02f6 0x914236816103ae 0xce1da80370072 0xeba042c0810501) (w 0xce01c80db0066 0xbf40c782db08c9 0x11f41f582c902a6 0x36607c82450772)) (q (w 0xe6414080cd07fd 0x10f412581c703c2 0x69c0af841d08e2 0xedc07c80d905ba) (w 0xdc15c82450756 0xa5a06ec0330072 0xf0c1e280e185ba 0xf401f806a81df))) (q (q (w 0x3340678053047a 0xdfc1cc83790726 0x11c40e3809d037a 0x107410b829d087a) (w 0xedc07c81a705ba 0x6a407783b908fe 0x3741b282b9000e 0xed40198039006e)) (q (w 0x91407f84a0800f 0x214116403386d2 0xd7416d82fb03c2 0x9641db818b04ca) (w 0x11f41b283e30592 0x38401bc2450772 0xacc01c8033076e 0x4ca003c3b5000e)))))))) (q (q (q (q (q (q (q (w 0x11ba01ec1310142 0x2cc0e1403f81f2 0x1ae22d818480a7 0xedc1dc836501b1) (w 0x46c06140858756 0x5b401e409d8182 0xc040348066807b 0xd12033c0f108de)) (q (w 0x1a618b831b08c6 0x2861a282890251 0x2f404c802301ad 0x26615e846f0172) (w 0xe412280f7054d 0x10dc03481248167 0xe406d80b280d3 0x32402980048167))) (q (q (w 0xcbc19682d705b2 0x58423683470616 0x12402583af06da 0xe412282850166) (w 0x68c1484053800e 0xe5c19a82908167 0xe82061c165046a 0x128415f82cd01c6)) (q (w 0xfc1db40cd850a 0x14c15c83ab006e 0xda406640378072 0x1c0a98403006e) (w 0x1a401bc039048a 0x634122812d028e 0x1d201fc03900a6 0x854107824b008a)))) (q (q (q (w 0x15402d80050346 0x5940188185009a 0x43c0ca818f00ee 0xedc1d680f9064e) (w 0x3341d582850422 0x14c0038039048a 0x100c0ae8153007e 0x11604a80b28063)) (q (w 0x1a61dd810f00d5 0x1034035c2570009 0xa141d68327021e 0xcf419b8045000e) (w 0x1c14284030062 0x11040024031807e 0xcbc0bf845b081a 0x1a4193810f0192))) (q (q (w 0x1a600382850776 0xdec000803b00d5 0xeb414a80d50022 0xb2414383a28003) (w 0x4064832f068a 0x2e40118021012e 0x3e4193810f017a 0x1c14283b7075a)) (q (w 0x1a4043824508ee 0xae4000c093012a 0xfc0188477086e 0xe4029818d048a) (w 0x21c20d80668023 0x3e40d380990326 0xeac00283b7001e 0xae4042816d009e))))) (q (q (q (q (w 0x4b40a3803708ee 0x440258049048a 0x3e01c8053031a 0xc9c0588187061d) (w 0x47420183ad000a 0x12400382850232 0x30c09f40218096 0x43c05a805b0886)) (q (w 0xeb40008005064e 0x2140258049050a 0x3c01084770572 0x91402980070022) (w 0x7c0dd40018072 0xf6406f80c0801f 0x4620380c9002e 0xb404e800f0015))) (q (q (w 0x1e40c783a501d6 0xee40b6819100ee 0x11ac0ce815307ae 0xb04045815d080e) (w 0x2e20183ad050a 0x44c08880110009 0x2c050400f8622 0xf44122848300a2)) (q (w 0xe4019802500a6 0x22c047846b001e 0xa1400082c10122 0xc9c18e4011800e) (w 0x3c146833b0016 0xa14160808b011e 0xe9401380c08017 0x6440c7807901d6)))) (q (q (q (w 0x31c1bd803c801f 0x3c4007815702aa 0xf5c1db83b902da 0xb0414a808f016e) (w 0x2c08283ad015e 0x440248203000a 0x22c0488033004a 0xa3416483d108d6)) (q (w 0x41608285011e 0x602980070072 0x1e0fd82270435 0x322005c2e70849) (w 0x874192801d01d2 0xc0c1d881c1043e 0x1c403781f9060a 0x6fc0e0806300da))) (q (q (w 0x9f413f80810002 0x90419f834301a6 0x8041d8400f865a 0xec2007c001001e) (w 0x97400740118002 0x9541708350801f 0xbc40d682a2802f 0xd14195836e803b)) (q (w 0x7bc009401f868e 0xe0c1cd82ca8027 0x8e16683068043 0x542012c16d0699) (w 0x1f4014402783a2 0xb61b880fc8053 0x70a018c1710699 0xa140d6831d0466)))))) (q (q (q (q (q (w 0x2e0d6800a8067 0x96a01bc2cf0515 0x86201cc325035a 0x564224403b84ce) (w 0xc94005403d8206 0xf61b5803c8017 0xbac13583210871 0x2e15f800a807f)) (q (w 0xca408a80590279 0x1460d1843e809f 0xd5a029c36305a5 0xcac1ad814901ca) (w 0x39417b405b86c6 0x49409b804680c7 0x39409f4047821e 0x19e19380b10506))) (q (q (w 0x4fc0ee80590365 0x534001838b054a 0xa1408781ff063a 0x1240234003864e) (w 0xc740a7814b0006 0x43c142832703fe 0x11e02481288007 0x324049828d01a6)) (q (w 0xc08782850162 0xa34168806280d3 0xc74064811f06aa 0x10c033813f027a) (w 0x774001810f0082 0xa1403482a50716 0x34c0944041864e 0x19a021c093051a)))) (q (q (q (w 0x10402180c900aa 0xe08782850006 0x7f410c80370385 0x6c09f814d063a) (w 0x32408782a10366 0xc9c14280e708aa 0x254002403785ce 0x102c0024041816a)) (q (w 0x10605a804100ab 0xa1400180370552 0x25402a4037864e 0x1041524055800a) (w 0x1061938003050a 0x24c0218203051d 0xe541aa8181063a 0xe2c00d8067027e))) (q (q (w 0x43c1428055016a 0xdc02083270006 0xc02a40378082 0x6c42074003850a) (w 0xa1401b8003064e 0x4fc00d849a8007 0x43c04a80930462 0x73c0e1401b8522)) (q (w 0xde0288045045e 0xcc0d082d70035 0xdc0028059090a 0x6b40fd844d063a) (w 0xc9c14f80110362 0x6e001810f050a 0x7ec0d08249041d 0xcc13681c28067))))) (q (q (q (q (w 0x16424282250466 0x43c0fd831d0036 0x112019c327050a 0x18a01bc0510672) (w 0xab423c81df06a6 0xc9c03080b5044a 0xde02580368083 0xdc00280490065)) (q (w 0xc9c0fd831d0082 0xc15f810f050a 0x24c21540038036 0x4200dc17302b2) (w 0x54c21440038006 0xde16083aa8067 0x17a020c0930921 0x5dc00d404384c6))) (q (q (w 0x4e05b80128037 0x11619082610419 0x14615a809b0535 0xb202ac10f07f9) (w 0xb617d82ff0196 0x1660b0824507dd 0x17e14282bf08a9 0x11a031c36907f5)) (q (w 0x45c1a240478226 0xcb412181fd03b2 0x1a610c820880cf 0x22031c1f700c5) (w 0xbfa004c2cd0432 0xe9a035c2e30866 0x4a036c3cd0722 0x76c0e1401385f2)))) (q (q (q (w 0xd82037c36d0396 0x1a2038c31f0656 0x4ea034c22703f6 0x78c17d40798876) (w 0x2160b484608103 0xdb40b082d903ad 0x3ac000806c8117 0x22c0ba819b01a2)) (q (w 0x75c164806f044e 0x9141fa832d02c2 0xdb402c808306da 0x1b6216808480b3) (w 0xeaa00dc01b00f1 0x1f41d9406f811e 0x1e4021801080f3 0x20e04483aa8023))) (q (q (w 0xeaa042c10b0755 0xb0c1d54089858a 0x23e0a283aa8117 0xeaa046c08d0755) (w 0x2941d540918286 0x25e05383aa812b 0xeaa04cc0a90755 0x2b41d5409d815e)) (q (w 0x29605583aa8143 0xa3a053c0bf0755 0x202044c08900de 0x234205408185be) (w 0x882054c037050a 0x120200ac0150032 0x54053401980de 0xd0c2258097040a))))))) (q (q (q (q (q (q (w 0x12c18b8111000a 0x11c243812b0246 0x560428161011e 0x11e045809905d1) (w 0x11d2042c25f071d 0x22e1908261008a 0x113410581cd08a1 0x20e0418404812f)) (q (w 0x152046c08d024d 0x18604880a500c2 0x20e04881630105 0xbec24581c90041) (w 0x59c0b5836105b6 0x100a010c24b02ca 0x10ec09c800d012a 0x244041838d0302))) (q (q (w 0xcca006c321021e 0x20406240838222 0x6440a9801f0592 0x9ec11b82290042) (w 0x1e40f6832b082a 0xed41db83d30642 0x27c216401f875a 0xebc00f83b28043)) (q (w 0x111402d400d801a 0x7e1908053007e 0x10ec08780910119 0x1c0ee82aa807f) (w 0xc8400682270116 0x361a481d503f6 0x123c0ce8229004d 0x1e421f841504f6)))) (q (q (q (w 0xebc0f68435089a 0x84405183b3076e 0x340fd83210692 0x5940268132804f) (w 0xbc40d68071044a 0x7ec19083ad004e 0xfa013c17d001a 0x13c02a80050096)) (q (w 0xfe050809100c2 0x89c0228039012d 0x2741ac404d83f6 0x7640898005009f) (w 0x7414782190662 0xabc054806f050a 0x3401f804d004e 0x3600f81fb0642))) (q (q (w 0x3e403c803307d9 0xcac1db849903da 0x7c00682bd0692 0x1441da401d8766) (w 0x70c01c81a5075a 0x1134105823f039a 0x89c1908007008a 0x10c006801d03f6)) (q (w 0x125a003c26f003a 0x9b401d400d83da 0x3c04281c2803b 0x10d2007c36900c6) (w 0x97c034401f864a 0x15c112402784ba 0x914013800e8067 0x7c002400f844e))))) (q (q (q (q (w 0xe60f38188800b 0x2c004403b80fa 0xb403d80388013 0xb6018848b0702) (w 0x22410c80830191 0xa1402f800b008e 0x840c9400b864a 0x5b403c803b0052)) (q (w 0xebc1b580148043 0xecc01a83b50042 0xee4037800f0016 0x2e00083b1000e) (w 0x31200ac2dd0049 0xecc00b83f700f2 0xee41d7816d076e 0x5e00083b1000e))) (q (q (w 0x5410683250769 0x914113844d004e 0x7ec1d78017048e 0x41d880070772) (w 0x1ac0164015876e 0x13a00bc1ed05ba 0x113400b83b5006e 0xecc0958417090e)) (q (w 0x63402c8161011e 0x2c1db83d7002a 0xec400383b900de 0x113400c400b8002) (w 0x2c1d6809100c2 0x8a005c0010762 0xb34192800900ce 0x68c00e80048013)))) (q (q (q (w 0x12c00d400583f6 0x5d40868400802f 0x81c04380930176 0xfbc20983f10626) (w 0x11fc1d7836b02c2 0xb3400483b50136 0x2615e80070772 0xed404d82dd0531)) (q (w 0x241db80070772 0x740194019857a 0x67415d81a5000a 0x192002c32503f6) (w 0x1d402b801b829e 0x1dc1128175005e 0x115c13d81ad0496 0x7ec11b82430146))) (q (q (w 0x6a00ec32503da 0x17400f807304ce 0x113403f81750056 0x10400e843f0092) (w 0x641928285000a 0xedc00a8013074a 0x1615e81fb0012 0xf40b081410331)) (q (w 0x261d6817906d6 0x3b401d842f00d9 0xee400483af0022 0x2600283ad000e) (w 0x341d780170709 0xc1da8009076e 0x2c15e8005075a 0xeb2001c0070772)))))) (w 0x164021800f002a 0x41d880030766 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2512676 : (runProg 5 (evenMask 217) (s2512676,get4 s2512676 0) p2512676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h12 h14 h15 h28 h36 h44 h58 h60 h64 h76 h79 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u90 := (R (R (R Z3923 u12 12) u26 26) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u106 := (R (R (R Z3929 u12 12) u42 42) u76 76)
  have u114 := (R (R (R Z3932 u12 12) u50 50) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u126 := (R (R (R Z3938 u12 12) u62 62) u76 76)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2512676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z2102 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z812 79),Z2485,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1216,(R (R Z2885 u64 64) u184 184),Z1216,Z1216⟩,⟨Z1592,Z3524,Z1592,Z1592⟩⟩,⟨⟨(R u36 Z151 36),Z2220,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R Z959 u17 17),Z2639,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u90 Z1331 90),(R u121 Z3037 121),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z3866,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩⟩,⟨⟨(R u65 Z434 65),(R u126 Z2358 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1038,(R u114 Z2677 114),Z1038,Z1038⟩,⟨(R u90 Z1421 90),(R u126 (R Z3206 u122 122) 126),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u101 Z1895 101),Z4027,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z558,Z2414,Z558,Z558⟩,⟨(R u85 Z1167 85),Z2814,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u126 (R u90 Z1539 90) 126),Z3263,(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩,Z2011⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u106 Z2164 106) u122 122),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z920 90),(R u114 Z2586 114),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1225,Z2909,Z1225,Z1225⟩,⟨(R u79 Z1598 79),Z3661,(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u37 Z2278 37),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z969,Z2644,Z969,Z969⟩,⟨(R (R u90 Z1339 90) u122 122),(R u121 Z3041 121),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u36 Z1773 36),Z3917,(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R u126 (R u106 Z2372 106) 126),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2753,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1475 85),Z3211,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z1913 37),Z4070,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u14 Z687 14),(R u79 Z2424 79),(R u14 Z687 14),(R u14 Z687 14)⟩,⟨Z1180,Z2839,Z1180,Z1180⟩,⟨Z1557,(R u126 Z3304 126),Z1557,Z1557⟩,(R u36 Z2023 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2170,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u114 Z925 114),(R (R u114 Z2592 114) u122 122),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u121 Z2938 121),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3670,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z2320 101),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z980,(R u60 Z2652 60),Z980,Z980⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R u121 Z3143 121),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩,⟨Z1811,(R (R Z3930 u12 12) u76 76),Z1811,Z1811⟩⟩,⟨⟨Z532,Z2387,Z532,Z532⟩,⟨(R u85 Z1106 85),(R u114 Z2792 114),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u85 Z1493 85),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u37 Z1960 37),Z4140,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u79 Z753 79),(R u79 Z2428 79),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1191,Z2849,Z1191,Z1191⟩,⟨Z1566,Z3319,Z1566,Z1566⟩,Z2031⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z941,(R (R (R Z2616 u49 49) u59 59) u179 179),Z941,Z941⟩,⟨(R u90 Z1320 90),(R u121 Z2943 121),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z1654,Z3816,Z1654,Z1654⟩⟩,⟨⟨Z404,(R u14 Z2333 14),Z404,Z404⟩,⟨(R (R Z1011 u28 28) u148 148),(R u60 Z2665 60),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1389,(R u126 Z3192 126),Z1389,Z1389⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z3939 u12 12) u76 76),(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩⟩,⟨⟨Z554,Z2399,Z554,Z554⟩,⟨(R u21 Z1133 21),(R u126 (R u114 Z2797 114) 126),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u90 Z1527 90),Z3259,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R Z1983 u167 167)⟩,⟨⟨(R u14 Z791 14),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u14 Z791 14),(R u14 Z791 14)⟩,⟨Z1200,Z2859,Z1200,Z1200⟩,⟨(R u79 Z1585 79),Z3430,(R u79 Z1585 79),(R u79 Z1585 79)⟩,(R Z2060 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u106 Z2152 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z813 79),Z2487,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1217,Z2888,Z1217,Z1217⟩,⟨(R u79 Z1595 79),Z3525,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩,⟨⟨(R u36 Z157 36),Z2221,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R Z962 u17 17),Z2641,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R u90 Z1336 90) u122 122),(R u121 Z3038 121),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u114 (R u106 Z1758 106) 114),Z3868,(R u114 (R u106 Z1758 106) 114),(R u114 (R u106 Z1758 106) 114)⟩⟩,⟨⟨(R u65 Z441 65),(R u126 (R u106 Z2361 106) 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1040,Z2680,Z1040,Z1040⟩,⟨(R u90 Z1422 90),(R u126 (R Z3207 u122 122) 126),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z4030,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u79 Z660 79),(R u79 Z2415 79),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u85 Z1168 85),Z2815,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u126 (R u90 Z1544 90) 126),(R u126 Z3292 126),(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩,(R u36 Z2017 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u106 Z2166 106) u122 122),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z922 114),(R (R u114 Z2588 114) u122 122),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1226,(R u121 Z2935 121),Z1226,Z1226⟩,⟨(R u79 Z1599 79),Z3663,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z2299 u41 41) u61 61) u173 173),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z970,Z2645,Z970,Z970⟩,⟨(R (R u90 Z1340 90) u122 122),(R u126 (R u121 Z3132 121) 126),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u36 Z1774 36),(R (R Z3922 u12 12) u76 76),(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z2382,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u21 Z1080 21),(R (R (R Z2778 u50 50) u53 53) u62 62),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u85 Z1482 85),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z1934 101),Z4078,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R (R u14 Z696 14) u142 142),Z2425,(R (R u14 Z696 14) u142 142),(R (R u14 Z696 14) u142 142)⟩,⟨Z1182,Z2840,Z1182,Z1182⟩,⟨Z1558,(R u126 Z3305 126),Z1558,Z1558⟩,Z2025⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u114 (R u90 Z927 90) 114),(R (R u114 Z2593 114) u122 122),(R u114 (R u90 Z927 90) 114),(R u114 (R u90 Z927 90) 114)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u121 Z2939 121),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3746,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z345,(R u101 Z2322 101),Z345,Z345⟩,⟨Z981,(R u60 (R u36 Z2655 36) 60),Z981,Z981⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u121 Z3150 121),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z3931 u12 12) u76 76),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z2388,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u85 Z1111 85),(R u126 Z2793 126),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1500,Z3251,Z1500,Z1500⟩,⟨(R u37 Z1961 37),Z4150,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u79 Z771 79),Z2435,(R u79 Z771 79),(R u79 Z771 79)⟩,⟨Z1193,Z2850,Z1193,Z1193⟩,⟨Z1580,Z3325,Z1580,Z1580⟩,Z2045⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2217,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z945,(R (R (R Z2618 u49 49) u59 59) u179 179),Z945,Z945⟩,⟨(R u90 Z1325 90),(R u121 Z2944 121),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z1656,Z3817,Z1656,Z1656⟩⟩,⟨⟨Z406,(R u14 Z2344 14),Z406,Z406⟩,⟨(R (R Z1013 u28 28) u148 148),(R u36 Z2666 36),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1390,(R u126 Z3193 126),Z1390,Z1390⟩,⟨(R (R (R u36 Z1844 36) u44 44) u164 164),Z4018,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u36 Z1844 36) u44 44) u164 164)⟩⟩,⟨⟨(R u79 Z555 79),(R Z2408 u15 15),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u21 Z1144 21),Z2806,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u126 Z1530 126),Z3260,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u101 Z1986 101)⟩,⟨⟨(R u14 Z792 14),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨Z1201,(R (R Z2880 u64 64) u184 184),Z1201,Z1201⟩,⟨(R u79 Z1587 79),Z3500,(R u79 Z1587 79),(R u79 Z1587 79)⟩,(R u121 (R u106 Z2093 106) 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u106 Z2156 106),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z823,(R u121 (R u114 Z2516 114) 121),Z823,Z823⟩,⟨Z1221,Z2901,Z1221,Z1221⟩,⟨(R u79 Z1596 79),Z3545,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨(R u36 Z160 36),Z2222,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z967,Z2642,Z967,Z967⟩,⟨(R (R u90 Z1337 90) u122 122),(R u121 Z3039 121),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z1765,(R (R Z3895 u12 12) u76 76),Z1765,Z1765⟩⟩,⟨⟨(R u65 Z450 65),(R u126 (R u106 Z2367 106) 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1044 21),(R u114 Z2686 114),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u90 Z1431 90),(R u126 (R Z3209 u122 122) 126),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u37 Z1907 37),Z4033,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R u79 Z2418 79),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1170 85),(R Z2832 u53 53),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1553,(R u126 Z3293 126),Z1553,Z1553⟩,Z2019⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u106 Z2167 106) u122 122),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z923 90),(R (R u114 Z2589 114) u122 122),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1228,(R u121 Z2936 121),Z1228,Z1228⟩,⟨Z1606,Z3666,Z1606,Z1606⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z2304 101),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z971,Z2646,Z971,Z971⟩,⟨Z1341,(R u126 (R u121 Z3137 121) 126),Z1341,Z1341⟩,⟨Z1808,(R (R Z3924 u12 12) u76 76),Z1808,Z1808⟩⟩,⟨⟨Z512,Z2383,Z512,Z512⟩,⟨(R u21 Z1085 21),(R u126 (R u114 Z2790 114) 126),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u85 Z1488 85),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z1936 101),Z4129,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u79 Z751 79),(R u79 Z2426 79),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1187,Z2841,Z1187,Z1187⟩,⟨Z1560,(R u126 Z3306 126),Z1560,Z1560⟩,(R u36 Z2028 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u114 (R u90 Z929 90) 114),Z2594,(R u114 (R u90 Z929 90) 114),(R u114 (R u90 Z929 90) 114)⟩,⟨(R u121 Z1277 121),(R u121 Z2940 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3752,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u79 Z346 79),Z2325,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z982,(R u60 Z2656 60),Z982,Z982⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u126 Z3186 126),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z3933 u12 12) u76 76),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩,⟨⟨(R u79 Z550 79),Z2390,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1129,(R u126 Z2794 126),Z1129,Z1129⟩,⟨(R u14 Z1503 14),Z3252,(R u14 Z1503 14),(R u14 Z1503 14)⟩,(R u37 Z1969 37)⟩,⟨⟨(R u79 Z774 79),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u79 Z774 79),(R u79 Z774 79)⟩,⟨Z1197,Z2851,Z1197,Z1197⟩,⟨(R u79 Z1582 79),Z3327,(R u79 Z1582 79),(R u79 Z1582 79)⟩,Z2047⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2218,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z946,(R (R Z2619 u59 59) u179 179),Z946,Z946⟩,⟨(R u90 Z1326 90),(R (R u121 Z2945 121) u122 122),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z1712,Z3820,Z1712,Z1712⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2350 u42 42) u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u60 (R u36 Z2667 36) 60),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1391,(R u126 Z3199 126),Z1391,Z1391⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z4019,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u79 Z556 79),Z2409,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u85 Z1156 85),Z2811,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u126 (R u90 Z1533 90) 126),Z3261,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,(R u101 Z1996 101)⟩,⟨⟨(R u14 Z793 14),Z2482,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1203,(R (R Z2881 u64 64) u184 184),Z1203,Z1203⟩,⟨(R u79 Z1589 79),Z3517,(R u79 Z1589 79),(R u79 Z1589 79)⟩,(R u121 (R u106 Z2096 106) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u106 Z2161 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R u114 Z2580 114),Z883,Z883⟩,⟨Z1223,Z2907,Z1223,Z1223⟩,⟨Z1597,Z3632,Z1597,Z1597⟩⟩,⟨⟨Z173,(R u106 Z2250 106),Z173,Z173⟩,⟨Z968,Z2643,Z968,Z968⟩,⟨(R (R u90 Z1338 90) u122 122),(R u121 Z3040 121),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u36 Z1770 36),Z3908,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨Z455,(R u126 Z2369 126),Z455,Z455⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2698 u100 100) u124 124),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1445 u76 76) u124 124),(R u126 (R Z3210 u122 122) 126),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u37 Z1908 37),Z4056,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u14 Z674 14),(R u79 Z2421 79),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u85 Z1171 85),Z2838,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1554,(R u126 Z3294 126),Z1554,Z1554⟩,(R u36 Z2022 36)⟩⟩,⟨⟨⟨Z88,(R (R u106 Z2168 106) u122 122),Z88,Z88⟩,⟨(R u114 (R u90 Z924 90) 114),(R (R u114 Z2591 114) u122 122),(R u114 (R u90 Z924 90) 114),(R u114 (R u90 Z924 90) 114)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u121 Z2937 121),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3668,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z2310 101),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z972,Z2647,Z972,Z972⟩,⟨Z1358,(R u126 (R u121 Z3138 121) 126),Z1358,Z1358⟩,⟨Z1810,(R (R Z3925 u12 12) u76 76),Z1810,Z1810⟩⟩,⟨⟨Z528,Z2385,Z528,Z528⟩,⟨(R u21 Z1086 21),(R u114 Z2791 114),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u85 Z1490 85),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u101 Z1939 101),Z4134,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u79 Z752 79),(R u79 Z2427 79),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1189,Z2842,Z1189,Z1189⟩,⟨Z1562,(R Z3315 u124 124),Z1562,Z1562⟩,(R u36 Z2030 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R (R (R Z2615 u49 49) u59 59) u179 179),Z936,Z936⟩,⟨(R u90 Z1319 90),(R u121 Z2941 121),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z1653,Z3756,Z1653,Z1653⟩⟩,⟨⟨Z403,Z2329,Z403,Z403⟩,⟨Z989,(R u60 (R u36 Z2664 36) 60),Z989,Z989⟩,⟨Z1375,(R u126 Z3188 126),Z1375,Z1375⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R Z3936 u12 12) u76 76),(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩⟩,⟨⟨(R u79 Z551 79),Z2394,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u21 Z1131 21),(R u126 (R u114 Z2796 114) 126),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u14 Z1514 14),Z3258,(R u14 Z1514 14),(R u14 Z1514 14)⟩,(R u37 Z1971 37)⟩,⟨⟨Z777,(R (R (R Z2458 u44 44) u64 64) u176 176),Z777,Z777⟩,⟨Z1199,(R Z2856 u117 117),Z1199,Z1199⟩,⟨Z1584,Z3328,Z1584,Z1584⟩,Z2051⟩⟩,⟨⟨⟨Z141,Z2219,Z141,Z141⟩,⟨Z954,Z2630,Z954,Z954⟩,⟨(R u90 Z1328 90),(R u121 Z3036 121),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R (R Z1737 u33 33) u42 42) u50 50),Z3823,(R (R (R Z1737 u33 33) u42 42) u50 50),(R (R (R Z1737 u33 33) u42 42) u50 50)⟩⟩,⟨⟨(R u1 Z417 1),(R u106 Z2356 106),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1036,(R u114 Z2674 114),Z1036,Z1036⟩,⟨Z1393,(R u126 (R Z3205 u122 122) 126),Z1393,Z1393⟩,⟨(R u101 Z1891 101),Z4025,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u79 Z557 79),Z2413,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u85 Z1159 85),Z2812,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u90 Z1537 90),Z3262,(R u90 Z1537 90),(R u90 Z1537 90)⟩,(R u101 Z1998 101)⟩,⟨⟨(R u79 Z811 79),Z2484,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1215,(R (R Z2884 u64 64) u184 184),Z1215,Z1215⟩,⟨(R u79 Z1591 79),Z3519,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u121 (R u106 Z2100 106) 121)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2512676 ok2512676)
