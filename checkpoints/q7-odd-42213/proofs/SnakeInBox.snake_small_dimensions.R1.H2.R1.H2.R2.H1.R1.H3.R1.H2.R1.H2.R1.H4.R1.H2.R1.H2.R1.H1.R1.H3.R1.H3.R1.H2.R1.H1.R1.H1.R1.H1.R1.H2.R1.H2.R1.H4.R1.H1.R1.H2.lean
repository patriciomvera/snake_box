import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 855784546461073558) (lf 69825364451359) (lf 3252619)) (node (lf 12013756563) (lf 140200551768223) (lf 15638257865) (lf 12214255651)) (node (lf 532509) (lf 8560262142083443769540) (lf 8892402629997261095088) (lf 131953610063926)) (node (lf 7315267629) (lf 14295916691) (lf 3506473) (lf 138553901154406))) (node (node (lf 13221601413) (lf 16845889723) (lf 140202699612319) (lf 109960827043856)) (node (lf 117110136348821) (lf 1614019) (lf 893035) (lf 1925155)) (node (lf 11611218085) (lf 7315628109) (lf 16980599003) (lf 13423370312)) (node (lf 16040452263) (lf 1761367) (lf 3375425) (lf 16040452263))) (node (node (lf 13356032135) (lf 139100906021021) (lf 1892579) (lf 13087506460)) (node (lf 100615985488007) (lf 7822338331541218279556) (lf 16980484269) (lf 117659019165736)) (node (lf 127005875314855) (lf 14966972615) (lf 1720444884026638398) (lf 116561655005256)) (node (lf 132503030849681) (lf 14564384981) (lf 3375445) (lf 132503030849681))) (node (node (lf 87420906365063) (lf 69823350956063) (lf 131407277777095) (lf 105563719991326)) (node (lf 103364630364300) (lf 8486430125394151096454) (lf 140203773452463) (lf 126455917625396)) (node (lf 11342766217) (lf 114912858284177) (lf 3482023) (lf 139652204838996)) (node (lf 12685058227) (lf 68725987057755) (lf 3514795) (lf 12685058227)))) (node (node (node (lf 1597573) (lf 1581237) (lf 105784551419033653416149022) (lf 3359103)) (node (lf 3556941843) (lf 9371810785588483047582) (lf 132506789404841) (lf 1335363)) (node (lf 794689) (lf 12175328519692063703106) (lf 2056403) (lf 13087801408)) (node (lf 15906250925) (lf 8043744303020015894674) (lf 3309867) (lf 17047576702))) (node (node (lf 1105927) (lf 1548349) (lf 140202699514015) (lf 126453501706256)) (node (lf 3691175955) (lf 1613893) (lf 2056427) (lf 16107462768)) (node (lf 11611185285) (lf 15906480325) (lf 16846119099) (lf 14362894422)) (node (lf 1450033) (lf 1540282755446259734) (lf 3342663) (lf 1450033))) (node (node (lf 4899020805) (lf 139101174472861) (lf 15906414757) (lf 123155772080156)) (node (lf 819742003734659206) (lf 56630687899719) (lf 1957999) (lf 15771959336)) (node (lf 127005338427527) (lf 16040714383) (lf 140204511707326) (lf 13422649416)) (node (lf 132503030833297) (lf 123709622493385) (lf 3408215) (lf 132503030833297))) (node (node (lf 927837190414786694) (lf 106115691405471) (lf 1071984270166999238) (lf 116558836432926)) (node (lf 122606218076303) (lf 44535120437257) (lf 9372026984762365821102) (lf 138550545711156)) (node (lf 10994736881380318609442) (lf 123709085556937) (lf 3375385) (lf 15772336214)) (node (lf 12148056213) (lf 68725987057741) (lf 3457383) (lf 12148056213)))) (node (node (node (lf 1335443) (lf 4228358203) (lf 123710025162959) (lf 3506559)) (node (lf 3556941829) (lf 1441187619047702576) (lf 16175145161) (lf 14227767331)) (node (lf 1368227) (lf 1695939) (lf 1728691) (lf 123158187999296)) (node (lf 15906349229) (lf 119311307530437) (lf 3522869) (lf 15906349229))) (node (node (lf 4765048839) (lf 68723839311925) (lf 1585320401457348688) (lf 86871887822876)) (node (lf 3691175943) (lf 117111747322053) (lf 13429788191944845393964) (lf 17046986878)) (node (lf 30239724216359) (lf 1695823) (lf 139105000063164) (lf 15436636262)) (node (lf 35737416572945) (lf 119311441649815) (lf 3457353) (lf 35737416572945))) (node (node (lf 4899282953) (lf 139100905906333) (lf 129757540286628) (lf 131951865233436)) (node (lf 10404368998033204142098) (lf 98531217785703672605851654) (lf 69826438291503) (lf 100067638165556)) (node (lf 57727112241161) (lf 62127843434569) (lf 3162371) (lf 139651399532616)) (node (lf 8855301943827497320616) (lf 1008925627905638600) (lf 3539287) (lf 8855301943827497320616))) (node (node (lf 936828446616682632) (lf 140200686117039) (lf 1071983720075411622) (lf 15771877406)) (node (lf 999903581552459918) (lf 12101532526851584983048) (lf 62129856716849) (lf 13087719478)) (node (lf 1925293) (lf 123709085556881) (lf 3244315) (lf 126458870415456)) (node (lf 170428463505430) (lf 69825498701915) (lf 3285391) (lf 170428463505430)))) (node (node (node (lf 4630814725) (lf 12685107355) (lf 123710025097375) (lf 92368640737296)) (node (lf 117108525670547) (lf 106115624304816) (lf 16175145161) (lf 15033172003)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 696373) (lf 131954281152576)) (node (lf 11879702695) (lf 118761551708308) (lf 3506487) (lf 11879702695))) (node (node (lf 11208351879) (lf 106115557187741) (lf 15101313240) (lf 98966515908636)) (node (lf 47832447049751) (lf 13490495621) (lf 139104396091597) (lf 11274838056)) (node (lf 56628540203047) (lf 14027448519) (lf 2089087) (lf 16912449603)) (node (lf 97318524493969) (lf 999917878962077846) (lf 3260747) (lf 97318524493969))) (node (node (lf 95118293082253) (lf 69823350956091) (lf 1612349146718330950) (lf 10940039198)) (node (lf 120407060603027) (lf 127008023109831) (lf 140203907735759) (lf 109963242962996)) (node (lf 10920940892388331913224) (lf 62127843385361) (lf 3293443) (lf 14227955796)) (node (lf 12550824083) (lf 14967070875) (lf 3375457) (lf 12550824083))) (node (node (lf 10134659219) (lf 140200551866527) (lf 57731273269289) (lf 11274616867)) (node (lf 253969) (lf 119310502125765) (lf 13577312604388730732592) (lf 123157516910646)) (node (lf 1532067) (lf 132506252353681) (lf 3375401) (lf 138553498501216)) (node (lf 12282388631) (lf 69825498701903) (lf 3457393) (lf 12282388631))))) (node (node (node (node (lf 1106053) (lf 1499317) (lf 69825364418639) (lf 3449251)) (node (lf 14161240211) (lf 7084410014100092207262) (lf 15638257833) (lf 12215148598)) (node (lf 794653) (lf 8560262138234951729288) (lf 1085498367650955440) (lf 138550679928886)) (node (lf 4094009381) (lf 14698602707) (lf 3522857) (lf 139653412798566))) (node (node (lf 11074183301) (lf 12550824091) (lf 140202699579599) (lf 116557896908816)) (node (lf 117110136283269) (lf 1630403) (lf 1941739) (lf 1335403)) (node (lf 12148088997) (lf 14027432133) (lf 16980598971) (lf 14227767363)) (node (lf 16040583343) (lf 188022797295686) (lf 3473729) (lf 16040583343))) (node (node (lf 1122313) (lf 139101174472885) (lf 15906709701) (lf 109961632350236)) (node (lf 118208171532423) (lf 1630279) (lf 15906480301) (lf 123156577386536)) (node (lf 127004935774343) (lf 16040714439) (lf 1720444884026638398) (lf 117661166649416)) (node (lf 132503030833321) (lf 123709622509769) (lf 3391829) (lf 132503030833321))) (node (node (lf 96217938927759) (lf 69823216705591) (lf 128108608413863) (lf 10603749406)) (node (lf 846763051944411276) (lf 8486466154191170060422) (lf 131407143362735) (lf 12080472116)) (node (lf 11879653541) (lf 132506252353743) (lf 3514795) (lf 123159664394326)) (node (lf 12148170917) (lf 53332555767885) (lf 3539297) (lf 12148170917)))) (node (node (node (lf 1204359) (lf 1482921) (lf 123710025195735) (lf 3383707)) (node (lf 5704425491) (lf 9371806279240076607646) (lf 15638257865) (lf 1597603)) (node (lf 303139) (lf 1695949) (lf 2056371) (lf 109964048269376)) (node (lf 12684992677) (lf 1744981) (lf 3375413) (lf 138554572243056))) (node (node (lf 1543577607) (lf 35738222026805) (lf 9371954918371161194702) (lf 131951059927056)) (node (lf 5838659603) (lf 46734412161093) (lf 1941613) (lf 16912449571)) (node (lf 12148056197) (lf 13758931085) (lf 9372081034554964132026) (lf 15033172035)) (node (lf 62125695688745) (lf 1540282755446259734) (lf 3375433) (lf 62125695688745))) (node (node (lf 2751602697) (lf 103915996946589) (lf 129757943185604) (lf 126454307012636)) (node (lf 188437) (lf 47833655336967) (lf 69826572574823) (lf 131952670539816)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 140204511576254) (lf 15772221512)) (node (lf 132503030800529) (lf 15101272277) (lf 3424599) (lf 132503030800529))) (node (node (lf 927837191354310790) (lf 140200686117051) (lf 1071984270166999206) (lf 117658348077086)) (node (lf 855771350710796430) (lf 12101532530700077023300) (lf 9372022478413690945710) (lf 139650057355316)) (node (lf 1433773) (lf 132505178579145) (lf 3473689) (lf 131955757547606)) (node (lf 846776247694688404) (lf 68725987057693) (lf 3506535) (lf 846776247694688404)))) (node (node (node (lf 1597587) (lf 1414164371881811994) (lf 140202833862871) (lf 3539327)) (node (lf 5704425477) (lf 12953575613) (lf 16175145129) (lf 14228414548)) (node (lf 1466531) (lf 1794255) (lf 137454121795762) (lf 126456722931776)) (node (lf 15906218125) (lf 119311307530389) (lf 3359031) (lf 15906218125))) (node (node (lf 10134560903) (lf 68723839311901) (lf 123710025179345) (lf 10469269532)) (node (lf 5838659591) (lf 13758963909) (lf 16980517101) (lf 98967321215016)) (node (lf 56628003282983) (lf 6375989319) (lf 16980590780) (lf 1925187)) (node (lf 62126769446953) (lf 999917878962176198) (lf 3490121) (lf 62126769446953))) (node (node (lf 92918464454791) (lf 9298023808194401697964) (lf 129757942939812) (lf 138548935098396)) (node (lf 87421711769747) (lf 127007486189767) (lf 140203907735783) (lf 105565196386356)) (node (lf 10920940892388331929636) (lf 62127843418185) (lf 3187075) (lf 117661971955796)) (node (lf 12550840499) (lf 1794139) (lf 3277149) (lf 12550840499))) (node (node (lf 936845489248256140) (lf 140200686117023) (lf 1908841) (lf 131951999451166)) (node (lf 999903581552427150) (lf 12101532530700077023240) (lf 13577312605488510992464) (lf 109963377180726)) (node (lf 1433763) (lf 132505178579089) (lf 3178789) (lf 15033262176)) (node (lf 170427993604118) (lf 53332690034719) (lf 3375473) (lf 170427993604118)))) (node (node (node (lf 11074084997) (lf 16845873339) (lf 140202833862815) (lf 98965710602256)) (node (lf 117110136283283) (lf 1597507) (lf 16175145129) (lf 15033720928)) (node (lf 29139809902597) (lf 1679437) (lf 1908953) (lf 138551351017536)) (node (lf 16040468655) (lf 972894631594852500) (lf 3522871) (lf 16040468655))) (node (node (lf 13355835527) (lf 139101174472891) (lf 15101313232) (lf 100066027552796)) (node (lf 47832446984199) (lf 14295867589) (lf 139104396091565) (lf 13087604776)) (node (lf 56628540137479) (lf 14966989007) (lf 210015244632158) (lf 16913031292)) (node (lf 132503030849705) (lf 999917328870719638) (lf 3293515) (lf 132503030849705))) (node (node (lf 112710479126669) (lf 35738356211743) (lf 1612349146718330918) (lf 92369580261406)) (node (lf 1286173) (lf 127007486173319) (lf 140203907735727) (lf 116560312827956)) (node (lf 11342766245) (lf 62128917192721) (lf 3326211) (lf 15772319828)) (node (lf 6863008549520194945170) (lf 14698569883) (lf 3408225) (lf 6863008549520194945170))) (node (node (lf 10403094675) (lf 105015642808479) (lf 62129453998121) (lf 11275624488)) (node (lf 532511) (lf 110514274869385) (lf 132507192107185) (lf 126456051843126)) (node (lf 1925307) (lf 8855446076609906966728) (lf 3408169) (lf 139653010145376)) (node (lf 12819292327) (lf 53332689936415) (lf 3482023) (lf 12819292327))))) (node (node (node (node (lf 1204357) (lf 1581239) (lf 69825364418591) (lf 3219847)) (node (lf 7748434236364146507923) (lf 9371810785588751548590) (lf 16175145191) (lf 12885426211)) (node (lf 532497) (lf 8560262142083443769480) (lf 1085497268139327664) (lf 139650191573046)) (node (lf 11879686309) (lf 14430134419) (lf 3195179) (lf 16108052592))) (node (node (lf 13221666949) (lf 16845856923) (lf 122609976598687) (lf 117657408552976)) (node (lf 810733704834072708) (lf 1728707) (lf 1958123) (lf 1925283)) (node (lf 11342749829) (lf 15906513101) (lf 17114816731) (lf 14228676692)) (node (lf 16040452239) (lf 188022797295638) (lf 3178821) (lf 16040452239))) (node (node (lf 4899020807) (lf 106115557073053) (lf 15906709669) (lf 116558702215196)) (node (lf 118209782210711) (lf 47834058006599) (lf 139104127393965) (lf 126455112319016)) (node (lf 100617059360903) (lf 13893165199) (lf 140203773386943) (lf 123158724870216)) (node (lf 106114751766673) (lf 15101272279) (lf 3539285) (lf 106114751766673))) (node (node (lf 113810124972175) (lf 69823216672815) (lf 127008828350631) (lf 13087522846)) (node (lf 103364630315148) (lf 1646665) (lf 140203773255855) (lf 15772057652)) (node (lf 15637815465) (lf 123709085573265) (lf 3547567) (lf 126458199326806)) (node (lf 12685058213) (lf 68725987057749) (lf 3359079) (lf 12685058213)))) (node (node (node (lf 1335431) (lf 1581225) (lf 140202833862875) (lf 3441023)) (node (lf 3557007381) (lf 1581121) (lf 15638257833) (lf 13422362659)) (node (lf 319523) (lf 1679555) (lf 1859795) (lf 116561118134336)) (node (lf 11611185293) (lf 6241820741) (lf 3391797) (lf 139654083887216))) (node (node (lf 4764803079) (lf 33539064504349) (lf 8265145767599913156766) (lf 138548129792016)) (node (lf 3691241495) (lf 46734143692805) (lf 68727060930637) (lf 16912769148)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 2072701) (lf 15033983072)) (node (lf 62126769446959) (lf 119311441748167) (lf 3408201) (lf 62126769446959))) (node (node (lf 4899086345) (lf 139100905971885) (lf 129757943185572) (lf 10469859356)) (node (lf 172041) (lf 56629748359175) (lf 62129856897071) (lf 138549740404776)) (node (lf 8486285992611741450374) (lf 1712209) (lf 140203706269886) (lf 131954818023496)) (node (lf 132504104607889) (lf 14564368585) (lf 3473751) (lf 132504104607889))) (node (node (lf 114910844559503) (lf 106115691372703) (lf 1044962122311188646) (lf 123155906297886)) (node (lf 999886538786652302) (lf 12101424440460528091144) (lf 1974385) (lf 105565330604086)) (node (lf 1417379) (lf 114912724066449) (lf 3490073) (lf 138552827412566)) (node (lf 1499191) (lf 105181121531399715726917660) (lf 3539303) (lf 1499191)))) (node (node (node (lf 873787397950718084) (lf 12819341499) (lf 123710025162911) (lf 85771570872336)) (node (lf 5704687637) (lf 12953575601) (lf 1908937) (lf 14362001443)) (node (lf 1859747) (lf 1925327) (lf 1024085) (lf 12885778496)) (node (lf 8707709976289488437388) (lf 119311307415701) (lf 3424567) (lf 8707709976289488437388))) (node (node (lf 11208302727) (lf 33538661785629) (lf 123709958062288) (lf 10940022812)) (node (lf 5838921751) (lf 14295834821) (lf 16175177933) (lf 100066832859176)) (node (lf 56628540153895) (lf 5302181903) (lf 139105000063164) (lf 16107044931)) (node (lf 62125695639569) (lf 999917878962176150) (lf 3539273) (lf 62125695639569))) (node (node (lf 900812293645844612) (lf 9298023808194401632412) (lf 1892455) (lf 139648446742556)) (node (lf 102815008792731) (lf 127008023060679) (lf 132507192058063) (lf 12080144436)) (node (lf 10920940888539839889416) (lf 62128917192781) (lf 3227907) (lf 123159530176596)) (node (lf 12148170899) (lf 6376104027) (lf 3211615) (lf 12148170899))) (node (node (lf 936845489248256136) (lf 105015911309471) (lf 62129454243913) (lf 138549069316126)) (node (lf 8191210140077751713934) (lf 12101532530700077006856) (lf 13577312605488510992432) (lf 116560447045686)) (node (lf 1532079) (lf 132506252353737) (lf 3309861) (lf 15772418144)) (node (lf 1396149973036613654) (lf 69825498701911) (lf 3408241) (lf 1396149973036613654)))) (node (node (node (lf 13221568645) (lf 12819325107) (lf 140202699612375) (lf 105562780467216)) (node (lf 99516339626117) (lf 565315) (lf 15638012073) (lf 15435874339)) (node (lf 10773096719422698307588) (lf 5436448837) (lf 1900760) (lf 139650862661696)) (node (lf 12819226791) (lf 117112082825364) (lf 3391803) (lf 12819226791))) (node (node (lf 11208417415) (lf 103916399665309) (lf 123709958062288) (lf 105563585773596)) (node (lf 100615985488019) (lf 13758931077) (lf 132507057627309) (lf 109962437656616)) (node (lf 88859811084653856798556166) (lf 16040730831) (lf 210015244632126) (lf 17046683715)) (node (lf 106114751783057) (lf 123709622509781) (lf 3342667) (lf 106114751783057))) (node (node (lf 112711552966797) (lf 69823350956087) (lf 1612345848116068390) (lf 98966650126366)) (node (lf 86321998758028) (lf 127008023044231) (lf 132507191861423) (lf 117659824472116)) (node (lf 11879653543) (lf 123709085573321) (lf 3350935) (lf 131955623329876)) (node (lf 1482805) (lf 1126021967331868826) (lf 3440993) (lf 1482805))) (node (node (lf 12013707411) (lf 140200551833775) (lf 16175145191) (lf 12080021539)) (node (lf 794655) (lf 119311039013063) (lf 1085498367919587536) (lf 12214689846)) (node (lf 1053944579064430754) (lf 14430150867) (lf 3424553) (lf 15772467302)) (node (lf 12819292311) (lf 69825498701855) (lf 3506545) (lf 12819292311))))) (node (node (node (node (lf 1335429) (lf 1499305) (lf 69825364353055) (lf 3416479)) (node (lf 1220629) (lf 9371810785588751548574) (lf 132506789404873) (lf 12886237248)) (node (lf 794641) (lf 8560262142083443753096) (lf 2056419) (lf 12885450816)) (node (lf 12685025453) (lf 14698569875) (lf 3244331) (lf 16913358972))) (node (node (lf 13221798021) (lf 9224227824150620029082) (lf 140202699579551) (lf 123154966773776)) (node (lf 1237015) (lf 1859779) (lf 1925347) (lf 16107044899)) (node (lf 12148121765) (lf 14027432077) (lf 17114816699) (lf 14362001475)) (node (lf 8781505959783715618958) (lf 188022327394326) (lf 3227973) (lf 8781505959783715618958))) (node (node (lf 2751537157) (lf 139101174472877) (lf 15637979301) (lf 117658213859356)) (node (lf 118209782145159) (lf 56630151028807) (lf 9298240007368015970476) (lf 11275165736)) (node (lf 127005875364007) (lf 16040845519) (lf 140204511707358) (lf 126457259802696)) (node (lf 132504104607917) (lf 14564384969) (lf 3359063) (lf 132504104607917))) (node (node (lf 113811198828687) (lf 69823216672799) (lf 131407143297191) (lf 109961766567966)) (node (lf 1302559) (lf 40136939708425) (lf 8855513644349823500462) (lf 131953475846196)) (node (lf 8560081976655523119240) (lf 132505178595473) (lf 3383707) (lf 14362173526)) (node (lf 12685058197) (lf 53332555767837) (lf 3424615) (lf 12685058197)))) (node (node (node (lf 1597575) (lf 105565331554472) (lf 123710025195679) (lf 3473791)) (node (lf 5704491029) (lf 4362592317) (lf 1974505) (lf 13423108168)) (node (lf 1351843) (lf 1794253) (lf 1859763) (lf 117660629778496)) (node (lf 15906218149) (lf 1531274456545656852) (lf 3473717) (lf 139654889193596))) (node (node (lf 2617434119) (lf 35738221977645) (lf 1843297) (lf 139647641436176)) (node (lf 5838725143) (lf 11953868503918561476612) (lf 68727060930605) (lf 17046683683)) (node (lf 1368103) (lf 1062963875027648652) (lf 16980590828) (lf 15435874371)) (node (lf 62125695672361) (lf 122610110881991) (lf 3424585) (lf 62125695672361))) (node (node (lf 40134926016521) (lf 139100905971869) (lf 127558517031076) (lf 15771861020)) (node (lf 153933104447496) (lf 56630687883271) (lf 69826572574799) (lf 139649252048936)) (node (lf 1384489) (lf 53331750412361) (lf 1148555359906676926) (lf 138551887888456)) (node (lf 7084346957107568115856) (lf 15101272265) (lf 3490135) (lf 7084346957107568115856))) (node (node (lf 792713258540826760) (lf 106115691307167) (lf 1071984270166769830) (lf 126454441230366)) (node (lf 999903581552459926) (lf 99135754491495030974873608) (lf 62129856913457) (lf 12214362166)) (node (lf 1532077) (lf 132506252353741) (lf 3522841) (lf 139652339056726)) (node (lf 170428463505446) (lf 1826911) (lf 3309933) (lf 170428463505446)))) (node (node (node (lf 1089541) (lf 12685107379) (lf 140202833862863) (lf 86871082516496)) (node (lf 99516339626131) (lf 12953559217) (lf 1908905) (lf 14362632278)) (node (lf 1351717) (lf 1794243) (lf 1024053) (lf 15772155968)) (node (lf 1433647) (lf 118761551708356) (lf 3473719) (lf 1433647))) (node (node (lf 13355786375) (lf 95509714830349899516968988) (lf 123709958062288) (lf 92369446043676)) (node (lf 47832446984211) (lf 117111478853765) (lf 16175177901) (lf 105564391079976)) (node (lf 56627600613383) (lf 100949364644900102929432590) (lf 16980476092) (lf 16107724912)) (node (lf 62126769446929) (lf 972895731106496662) (lf 3244363) (lf 62126769446929))) (node (node (lf 86321394720901) (lf 1564735) (lf 61029808136231) (lf 10603487262)) (node (lf 120407194837147) (lf 127007083520135) (lf 132507192058031) (lf 13087703092)) (node (lf 10920940892388331929608) (lf 62128917192777) (lf 3252619) (lf 126458065109076)) (node (lf 12550856883) (lf 14967070931) (lf 3318163) (lf 12550856883))) (node (node (lf 936845489248239752) (lf 140200551866551) (lf 62129454243881) (lf 139648580960286)) (node (lf 253981) (lf 114912455614661) (lf 13577312605488242360368) (lf 117659958689846)) (node (lf 1925295) (lf 132505178546321) (lf 3309863) (lf 131956428636256)) (node (lf 12282388647) (lf 53332690001951) (lf 3441009) (lf 12282388647)))) (node (node (node (lf 11074117765) (lf 12819325083) (lf 122610245099679) (lf 9664225296)) (node (lf 117108525670533) (lf 581699) (lf 1925227) (lf 15436374118)) (node (lf 10773132750418740527108) (lf 6241755205) (lf 17114833147) (lf 13422362691)) (node (lf 11745419407) (lf 118761551593620) (lf 3309885) (lf 11745419407))) (node (node (lf 13355901063) (lf 139100906021045) (lf 15101264080) (lf 10469531676)) (node (lf 118208171532435) (lf 14295801989) (lf 16980484301) (lf 116559507521576)) (node (lf 127005338443943) (lf 14027448463) (lf 210015244501054) (lf 17047249022)) (node (lf 132504104607919) (lf 119311441764553) (lf 3359055) (lf 132504104607919))) (node (node (lf 918828891648401540) (lf 69823350956079) (lf 13208364209916567142438) (lf 100066161770526)) (node (lf 103364630364308) (lf 7896134315035445444742) (lf 140203773452495) (lf 123157382692916)) (node (lf 97318121824393) (lf 132505178595529) (lf 3449251) (lf 138552693194836)) (node (lf 1387141674136010772) (lf 53332555817045) (lf 3490145) (lf 1387141674136010772))) (node (node (lf 12013723795) (lf 140200551833759) (lf 1908967) (lf 12080930868)) (node (lf 6510092319) (lf 119311039013061) (lf 1085498367919587504) (lf 15772074038)) (node (lf 1417261) (lf 14698586323) (lf 3457321) (lf 131956831289446)) (node (lf 12282290327) (lf 69825364451415) (lf 3539313) (lf 12282290327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fa3c8c2c90745 0x9c40be479384ce 0xcac02f427184d6 0x1e561fb83a880bf) (w 0x171a3cbc4230765 0x1e6e2d587998c16 0x17342b085e908b9 0x11e409a83a90ac3)) (q (w 0x182c2c9479d8592 0x1e860f885690f3f 0x4c6132813103dd 0x15cc2c3811d02d2) (w 0x15442aa85530aae 0x143c235411d8002 0x1e8e265853c8ae7 0x14ba3d2c5090a8d))) (q (q (w 0x1ea629087a78966 0x14fa3d5c7990ad1 0x157e2e5855f0c1a 0x1eb620c840f0631) (w 0xe6401280990029 0x14241cc47af872e 0x2e40f847b18a5e 0x1ed628f852e8f67)) (q (w 0xe923dbc60b0c11 0x2e420287b98abe 0x1e5605787948f77 0x1ef637487b50dd5) (w 0x1efe37384b30dd1 0x1f063ae84b30ebd 0x9a6134826f02f9 0x1f0e36c83cd0db5)))) (q (q (q (w 0x1f1638583cd0e19 0x1ed23e3c51f0a65 0x9cc2a547c98966 0x17a42fd85cc8f97) (w 0x1f3e30385c28f9b 0x112a3e8c2b50605 0x17842ef47d38966 0x1f5616a83b68bbf)) (q (w 0x14fa3ebc51f0a61 0x182c2d047d984ba 0x1f76158839e8fb7 0x17943efc60b0be5) (w 0x1f8e25985368fc3 0xc242c485d70b75 0x26c00a47e582d2 0xcd619a83a28fcf))) (q (q (w 0x14ca3f4c37d0731 0x148c0be47eb849e 0xc0c19183048fdb 0x1fbe25c85368607) (w 0x5f23f8c51f0fd5 0x1f6c304427784ee 0x1fce30585e48fb7 0x13fa3fac52107b9)) (q (w 0x16240b447f78966 0x18263ef86088b13 0x3661c380d907b9 0xe1e2b385c70749) (w 0x199632c86650029 0x1f7e16c82d30e85 0x8240a5817503b5 0x1f9a3fcc111041a))))) (q (q (q (q (w 0x1f7418c47e78146 0x1f763f3839906fe 0x112a3fdc2b50735 0xdec19187fd864a) (w 0x200612e81ee8fff 0x15ee2c686070af5 0x3ac1a083d90855 0x15942e840eb81e6)) (q (w 0x113a1ecc59b0756 0x14a4289442b856a 0xf3408887dc8b1b 0x158c2e783a28fbb) (w 0x9741fa81ef0b32 0x201608b844c9007 0x18342e5c6030b95 0x16ba404c3a3100f))) (q (q (w 0x147c2a3480b8c06 0x18343018594901b 0x203e29f81ef0b2b 0x112c227818f098d) (w 0x204e126817c9023 0x17dc2bec6030af9 0x204e11f8812902b 0x205e2b3859303e5)) (q (w 0x16b240cc3f50745 0xf722e1c5c30c0e 0x12fc22643dd81ae 0x904128817c9037) (w 0x1314012832e903b 0x1ec18c817d002a 0x39407080d701aa 0x148406c44c5903a)))) (q (q (q (w 0x16c02b8319002a 0x8c0ca44c5898a 0x148c03d817d002a 0x1b429a80e501c2) (w 0x13141bd8325064e 0x67c034806b103a 0x87c14240698222 0x16aa035c0f301da)) (q (w 0x15742ad406d8f3e 0x6560c5817c80f7 0x10c2193c1d70a25 0x173a262c6110bbe) (w 0x7dc107455b8bc2 0x1484289455d83c6 0xff4133880e8bbf 0x41c03a861c903f))) (q (q (w 0x140c0c484fc9043 0x20961d7851c9047 0x20942a348278a9a 0x20a61e0851c904b) (w 0x20a4415c5170db5 0x6740fd814b0416 0x20b60208111104e 0x52c10585170db9)) (q (w 0xd042a6819d03f6 0x1d4c28e83cd05be 0x10408882a3105a 0x5840848820905b) (w 0x7ec139814b02ba 0xce41a0854d033a 0x44415182df068a 0x58641683a10082)))))) (q (q (q (q (q (w 0x16642b185cf074d 0x2d4097882183ea 0x158c2cc81f2905f 0x20c61d485cf8b9e) (w 0x20bc12b854d07de 0x20be09786f5016a 0x20bc10185170f85 0x14740b082e5079a)) (q (w 0x118c233882d0586 0xd04292842c82c3 0x10b2417c54d0a92 0x151c289834107ae) (w 0x8341418221043a 0x20bc0ce81fb0296 0x10bc41683a102c2 0x119c23180410222))) (q (q (w 0x140c3ae416188ca 0x52a110c3cd05fa 0x58217ec19902ba 0x149c0be41618a2a) (w 0x20be084870e905b 0x20ce088814b041a 0x20ce4198205105d 0x158c2c0880502a9)) (q (w 0x11ec1ab82f30b66 0x1b043b584c700a2 0x5ac0cc813f0a06 0x1d0c18583391066) (w 0x1d4c3b483cd05be 0x10409782c30546 0x1474296846508ce 0x3ac32f480588c6)))) (q (q (q (w 0x1e541d480a7016a 0xbcc2d585670b8e 0xb0c1ab805108f6 0x2d44184795885e) (w 0x1bd41e686f29063 0x20c4419c6b50f2a 0x16d241ac2c307ea 0x11ec2cd82f30aca)) (q (w 0x1d440f9835700a2 0x1d8438283cd016a 0x20d616188350d9e 0x1c0441bc3f51061) (w 0xb7c19c85030f1a 0x6740cc88350442 0xa8c102814b033e 0x10409781110586))) (q (q (w 0x1c0440187189073 0x88416f83390a06 0x1ada41dc2c30546 0x20ca3cac7c50f2a) (w 0x66441d87951006 0xb0c0a5819f033a 0xfd4020812f0222 0x3f407586608f2b)) (q (w 0xf3416f8345085e 0x147415188338e1a 0x1e540fd81ff0212 0x147440288390082) (w 0x1baa41dc46308ce 0x6640a582030a2e 0x16ca41ec1110a06 0xbcc2c0883f8bc2))))) (q (q (q (q (w 0x6cc23d835702ae 0x210441e878c9083 0xb7c3a8833900a2 0x1b3c3b0871d079a) (w 0xb0c15188391076 0x14742338041025e 0x1b4241cc80508c6 0x1bb241dc8030a2e)) (q (w 0xfd441d883d9062 0x20ec084871c9077 0x20e40a0820b041a 0x201609782c3100a) (w 0x15ba41cc1090e19 0x824415456f8aca 0x201441481090e1a 0x18e20b0c16108c6))) (q (q (w 0x15540004805811e 0x6740a545558aae 0x6740cc82988aaf 0x210e06a80ee9077) (w 0xb02422c51502c1 0x1632423c0270646 0x15942c1458d8706 0x166e2b2859a8b07)) (q (w 0xbca424c13f02f9 0x144425c35708f6 0x15962b28590909b 0x5a22c8c1070c39) (w 0x14417845878b0e 0x16de2db8308909f 0x8f6125823d02f9 0x17e2428c7170c7a)))) (q (q (q (w 0x147c41245f98bf6 0x214e3a8874f104b 0x5f40a58523064d 0x140c411819902ba) (w 0x10841ee43278222 0x14442048238a4a 0x5f4261844c9083 0x1494293815b0632)) (q (w 0x6740fd85470296 0xa8c28e8827075e 0x1e3c42ac0410222 0x119423384630f0e) (w 0x1464375485785b2 0x1fe242dc20b10b3 0x1438e8513040a 0xc6416088410a42))) (q (q (w 0x113c25984bf0f1a 0x4bc16182a3089a 0x216242ec7890082 0x211c225485f8412) (w 0x21043c683270966 0x1b3c42e885f0e3a 0x20941d6878910b6 0xa8c42b88530a3a)) (q (w 0x118c020812f0586 0xb541c5846508ce 0x62c096432785b2 0x112c013853703ca) (w 0x15760ad855c904b 0x20960ad81111049 0x157409680050ff1 0x148428981f703c6))))))) (q (q (q (q (q (q (w 0x128c0c784bf0632 0x10408882a3104a 0x118c28e83ad02b6 0x5522aec2d908ca) (w 0x11ec42585b50b06 0x1c2c35b871900a2 0x209628c86b28ff3 0x1fe2423c5190db1)) (q (w 0x23c32147f98212 0x215e28c86e690a7 0x119c42b815d0fed 0x1aa0aec20b08c6) (w 0x1c5c31e866100d2 0x10bc084810301fa 0x16c62fd85b080d3 0x254402485b8ad6))) (q (q (w 0x20604081da900b 0xc6242ec5190da5 0x3f4330485f9036 0x1b42431c10910c3) (w 0xec403448658a32 0x574276851d075e 0xa8c0a0813f041a 0xb6416a84630082)) (q (w 0x1a628a83270a72 0x57608481030c79 0x74010837b00ed 0x1874227881b0582) (w 0xa8c0ab81070352 0x11ec276838b085e 0x212c2d985630b02 0x42416186b700a2)))) (q (q (q (w 0xb542328463025e 0xc9e034855d05b2 0x20ec07982490c61 0x67c0ce810301fa) (w 0xebc1d882050296 0x10408883270a3a 0x199a193c06908c6 0x67c0ce80fd01e6)) (q (w 0xebc1d882050296 0x219e02081110a3a 0x113242fc52110bd 0x2b40fa48698982) (w 0x219c084870a90d7 0x1a416a8463064e 0x144c254885e864f 0x119423182a303ee))) (q (q (w 0xeb428e485f85b2 0x1c6242fc46310be 0x46c08e48678212 0x219c104885690db) (w 0x52c0cc84670fee 0xc9c42f80410222 0x1a6231855d00d2 0xc9e2a985510001)) (q (w 0x1c6a2a8c5190dd1 0x15760848553840a 0x21aa3fbc0fd0ce9 0x8242a8485f84ce) (w 0x219c084871a90cf 0xe9a034c51500d2 0x21c605a886f8b9e 0x4bc16188738e06))))) (q (q (q (q (w 0x21d6034876d0406 0x15422bfc5fb0afd 0x12a4416487590ea 0x21d628a8874905b) (w 0x217243bc0b503e5 0x35c18c48798406 0x21f6438870490f7 0x152243fc25b03e9)) (q (w 0x146436e48818a3e 0xbf608882fc9107 0x1dbc10685571101 0x4440f688710e1e) (w 0x81437b4557825e 0x67444048858e1e 0x834102814b0e0a 0x7ec44048878222))) (q (q (w 0x155c443871d0dda 0x21e643c86ec8aaf 0x21e4104820510c9 0x220c097883690f3) (w 0xfd441e48838412 0x21e40f688830e1e 0x1a443a81090aae 0x119c020812f0586)) (q (w 0xf043ca870e80d3 0xb7a2abc70d0e3a 0x21043b54875879a 0xb643ef85030d82) (w 0x1d423efc2c30672 0xb0c3ca86cf1082 0x155a3cac3a1025e 0x4fc0a388810212)))) (q (q (q (w 0x14740348467033a 0x424419484188c6 0xe8428e80690546 0x52c0fd888103fe) (w 0x118c02081111082 0x614434483388ce 0x88419c82de9083 0x21e615184ed0a06)) (q (w 0x20c440683f50f19 0x88438082df0682 0xe8443c82c30546 0x42441e42218a3a) (w 0xd04406887d07ea 0xe8416182a305be 0xfbc4068760907b 0x1f1437a88311006))) (q (q (w 0x50441e82e5079a 0x10409782c31066 0x118c28e806908ce 0xb541e687528283) (w 0x20ce03488389007 0x50441983c1105d 0x1daa0a0c4630a3a 0x88628e822110f2)) (q (w 0x2c413181af10d9 0x7bc0ab81550152 0x158c2c9858103e6 0x212c2d585b30ace) (w 0x1dbc2b1c05108f6 0x1b0437b86dd0e86 0x20d439386950ece 0xb0c1e083cd0442)))))) (q (q (q (q (q (w 0x13fa110c8810a3a 0x1d042b1875d0f82 0x1b6c3b088371006 0x1c8c3ac86bf0dea) (w 0x67444082210d22 0x81417e814b033e 0x14740a0820d0412 0x10409781110586)) (q (w 0x14b4034846708c6 0x8861be83b48283 0x1f722b1c8710edd 0x159e02082a305a6) (w 0x1ada3e0c2030295 0x153429547dd8212 0xd04189814108ce 0x200e02082a305be))) (q (q (w 0x1e2a419c2bf089d 0x20cc00a47958f2a 0x200c2898381106b 0x119423181e103ca) (w 0xa8c0ce81750222 0x200e02081770ace 0x95241ac1d51069 0xf041be87af0412)) (q (w 0x10408882a31006 0x9560ba816b0282 0x1f9c3d7c3c10fd1 0x200e15181110082) (w 0x155c3ef88790f29 0x118c09781610a9a 0xd040a0806908ce 0x58602082a305be)))) (q (q (q (w 0x1fe22abc1e31069 0xe041cd84490a02 0x7ac08b812b002a 0x4bc16181610aae) (w 0x1f9c232846708c6 0x6640ce820b0222 0xb7c19c8255028e 0x5dc2b382a31006)) (q (w 0x82c3e082090082 0x1c320b0c0410222 0x1a40b081090412 0x1a40a0875f1056) (w 0x58628b870280d3 0x1db212ac0d301bd 0x145c38d450190e2 0x159e15f839e8aaf))) (q (q (w 0x1b4a3cac2b5072d 0x4bc43947c18212 0xb64422855d0eda 0x21d20a0c1410586) (w 0x1576151851d1052 0x15723efc1030c71 0x10423180690282 0x50630585aa80d3)) (q (w 0x15e23f3c5190ebd 0x164e2c987f98c16 0xe62401c5190e19 0x99c3dd48358702) (w 0x20de28c87608f77 0x37a41cc5190ea5 0x88c289483d81ae 0x8641294225844a))))) (q (q (q (q (w 0x94e28a86da8433 0x1d8a422c60909e9 0xf3c436c6f91062 0xfbc1a0851d05be) (w 0x52c0ce88270a9a 0xa8c1618111025e 0x145c36f48718082 0xf2c28a882a90e7)) (q (w 0x1c0a415c51d10e6 0x4bc28f882b0a02 0xf3c28e45018586 0x151c1a082df1057) (w 0x1a4438820b0a02 0x104151846708c6 0x14042a383ef10da 0x21c410582c3025e))) (q (q (w 0x1406231846700d2 0x21b633680fb0e21 0x2152439c4270826 0xb6443985470952) (w 0x118c438820d0a02 0x1406034846708ca 0xb7c17c84c30895 0x20b41a0851d0632)) (q (w 0x15242a684a90a4a 0x14040a381fb104e 0x118c02082a30222 0x158a0fdc46708ca) (w 0x1c14161851d078a 0x1a40fd812f0ef6 0xf2c41b42f988c6 0xbe410186eb0a3a)))) (q (q (q (w 0x1a423181fb0ef6 0x3bc1a2887a83f7 0x3be15187ad01e6 0x1e3a17cc415086d) (w 0xca422643458a2e 0x1e3a232c44f08c7 0x20540ab44678a2a 0x158e079866c8a03)) (q (w 0x209e20282610a7d 0x20de16c82d307a1 0x11ec42ac05102ad 0xb2420283a890e3) (w 0x21d6047863a90e7 0x14ea43cc06300e9 0x180c306487b8996 0x11fc220846c90fb))) (q (q (w 0x170e2e182f49107 0x221e1c1840b0765 0x18822e3c7f90b8d 0x17aa444c0510096) (w 0x9140be488b8bc2 0x106c2a542398472 0x223e24786e6911b 0x1f3622f87cd074d)) (q (w 0x13a22d9c88b0b65 0x634072488b8686 0x13d43f08458831b 0x22463cd82f08fc3) (w 0x17da449c44108d5 0x17cc27b48958c06 0x1e4e2028792912f 0x179c301860d0a85)))))))) (q (q (q (q (q (q (q (w 0xda421f454388b6 0x21f643e85e69133 0x1b5c37287ad0cb9 0x17a62fd85e88f5b) (w 0x10f22fdc3630879 0x10e244dc3630822 0x1fe42f2489d8816 0x227e223839a8ff3)) (q (w 0x69a2d7c8950b5d 0xb0c236489580c6 0x35411348a1825e 0x201e40383a49147) (w 0x14c2110c3bd0441 0x201c3c948a58966 0xdc2364793880a 0x229e2838548900f))) (q (q (w 0x2454c325087d 0x104c1dc407b80f6 0x22b616488209157 0x9da457c06301e5) (w 0x13242a4427784fa 0x13dc2d782f29163 0xed2459c3590996 0x132c27a48b58826)) (q (w 0x6cc0d8862a916f 0x22e621985468363 0x1f3245dc0650695 0x15223e6c4cb0592) (w 0x6d43c548bd905a 0x6d43ae48bf8c5a 0x50417848c18c46 0x180c2f341418bca)))) (q (q (q (w 0x91c11d817c8bcb 0x180e22084688bcf 0x1c62461c79b05e5 0x14ba462c61d036a) (w 0x136c41648c78886 0x1142464c54d0a96 0x233629788cb8a0e 0x20b40be82790a95)) (q (w 0x17e010805e919f 0x14aa0edc11303b5 0x1294275452b8952 0x139e25284e689d7) (w 0xb7a170c2a305c1 0xa941c442df8546 0xb0615082c08713 0x5320a5c1110295))) (q (q (w 0xa8c171414d8222 0x13a625284e885c7 0x4b2263c4a3098d 0x88c040412d821e) (w 0x88e252888a8103 0x4f2258c4a10961 0xa74157413d821a 0xb4614f82d0855f)) (q (w 0x214208fc10b023d 0x2bc43948518d0e 0xcd6201833490e7 0x22ca3e6c4750f99) (w 0x42c08e488b88ea 0x62ac8000823b 0x84a0b4c58502d1 0x16e418442138b3a))))) (q (q (q (q (w 0x16162dd83088ab3 0xcda184c5bd0611 0x84a19bc60b0b7e 0x17842b642138c0e) (w 0x5a630281688adb 0x15622cec6010b4d 0x175c00045598be2 0x16162eb85848003)) (q (w 0x52188c3110029 0xa8400a42a5854a 0xa6e14d80148543 0x52151c2a30029) (w 0xc3400a42a7854e 0xc5e18b8014861b 0x522d3c6bb0029 0x1c9400a45b98e42))) (q (q (w 0x16f638480148b77 0x522dfc73b0029 0x1cdc00a45d78e7e 0x17c639480148bc3) (w 0x52300c6f10029 0x1cb400a46058e62 0x182e36b80148c0f 0xc6200ac6410029)) (q (w 0x1a2c18c40138026 0x2600483188c83 0x1902007c00f0631 0x44c04043198d4a) (w 0xa6e344829a8103 0x169a153c115054d 0x1a3c2dc45a78cf6 0x16ee34985ba8b73)))) (q (q (q (w 0x16fa2dec6870b79 0x1ac42eb45bf8d5a 0x178635485e08baf 0x18022f8c6970be1) (w 0x1a7c30246018d06 0x181e34d86068c0b 0x52305c67f0c15 0x166c0f840158c6a)) (q (w 0x3a345c6130c83 0x14ca352c40d082e 0x99c3d946bb8322 0x1b6416486e08daf) (w 0x152c0d182828de3 0x1b82384c51f101a 0x13e2390c6e70996 0x12c1ad8159102a))) (q (q (w 0xd5c17a435b836a 0x14cc0c487ec8e4b 0x147c2a547298a6e 0x1cc626484f48e5b) (w 0x1cde0e281bd02f9 0xeda39dc0a90aa9 0x74c451473f8a12 0x43408581528fdb)) (q (w 0x107c1c183dc902b 0x2fc04248b38a42 0x25c06981d5070a 0x16142f784b083ab) (w 0x161605481f08963 0x7aa2f7c4270e59 0x148c29948d1822e 0x109c139872c91a7)))))) (q (q (q (q (q (w 0x235e09a845c91ab 0x236613383fd0a81 0x16f246dc0a10731 0x2376004800f0026) (w 0x1e24004800f0bad 0x238625584f291bf 0x7c239dc0b10e75 0x21c1cc48e3815a)) (q (w 0x225613d889491cb 0x204a473c27f0e59 0x23a608884a50342 0x23ae086810b02a9) (w 0x23b633084270e39 0x9a2477c05102a9 0x142c29948f18976 0x14417948f383d6))) (q (q (w 0x23de01382a091eb 0x1f5247cc1470401 0x23da3eac37d077e 0x31410048f7821e) (w 0x23f61f783b891f7 0x23f246ec71711b9 0x7ca47ec0a70586 0x12ec3eb48ff815a)) (q (w 0x1ca126c24d1203 0xa62481c06506ce 0x241613988c9038e 0x23c614c88f10a09) (w 0x241e26b814708d5 0x4c004800f0be1 0x148c29a49098ed2 0x242e3cf81f08a6b)))) (q (q (q (w 0x71c0df82711179 0x2436139854c917b 0xa62487c13502a9 0xddc4784911839a) (w 0x132429d48f1839a 0x20340d188ce9227 0x14c2126c24d0e5a 0x24560be88130976)) (q (w 0x23da48bc2a905e1 0x166c2f64919801e 0x2476309853c9237 0x237e3c4801311bd) (w 0x5f23f7c24f0fdd 0x1e220dfc1c7037e 0x247e25284a90a8e 0x248605080a30029))) (q (q (w 0x1e14009800f0bc1 0x242e48585a09247 0x2482492c09b0545 0x177c18c49218136) (w 0x249e15382a30226 0x11b423481a10295 0x26e04d839a9253 0x2034495c1a309cd)) (q (w 0xe14152492d8e5a 0x136c1408548925f 0x24ce2c981549263 0x1c7a49ac33d09d1) (w 0x24de14f829d05d6 0x11aa43fc0ad10fd 0x14e40fdc46903f6 0x11841a182e09273))))) (q (q (q (q (w 0x24f61ae843c9277 0x5d4144493f8832 0x134c45e4287850e 0x222e164888a8513) (w 0x1e42403c035100d 0xd0417048bd8f32 0xe141db8941876a 0x12dc093844c9287)) (q (w 0x1126224839c928b 0x11aa4a3c4c90c05 0x1132034c46900d2 0x110422549498882) (w 0xaa4255894b88fe 0x253e1618882929b 0xe7a4a8c37d076d 0x21f422d4953856a))) (q (q (w 0x255e12487c692ab 0x256623f844100d1 0x133c1628335066d 0x182427943358f32) (w 0xe5a19bc4cb10f6 0xf243ca460986fa 0x2576026888a92b7 0x1fa21e4c3c912a5)) (q (w 0x1e641d347e9877a 0x257e2d582f292a7 0x25424b0c3ef0749 0xdd421e4963818e) (w 0x259e08681ee92cb 0x187a4b4c0b5074d 0xd341bc82ed009a 0x144a4b5c29d053e)))) (q (q (q (w 0x1454391496d8882 0xe5c012839892df 0x25ce080863e92e3 0x1b524bac5150e71) (w 0xf9c1c749778a32 0x9742af4979811e 0x125428e497b87ea 0x1cbc46b86b892fb)) (q (w 0xd5c39a84850936 0xa7414f847305d6 0x1c8a4bfc5e90b62 0x13244ac498192ee) (w 0x261614f89689307 0x3ca4c3c6410ba1 0xe7a4c4c54d034a 0x10ea4c5c09f056e))) (q (q (w 0xdd438f498d86f2 0x264609581ea931f 0x3ca4c9c2d308d1 0x2414d406780ce) (w 0xcfc079429b8026 0x63c096433f887a 0x265e1248536932b 0x14ca46bc29f11ad)) (q (w 0x12cc3eb49998492 0x19e20c80669337 0x130428f82470a61 0x25ae4b5898e933b) (w 0x276127809d1321 0x2232498c51f1261 0x25da4c7c51f0502 0xd9421e4991849e))))))) (q (q (q (q (q (q (w 0xed41a083b6933f 0x268e1e083b49343 0x19024d2c4990a39 0x166c3d949a7816a) (w 0x1ae24d4c3ab0ba2 0x122c28e49ab892e 0x25e63e78978935b 0xe624b9c99112e5)) (q (w 0x42438349918796 0x26c623c88d6935f 0x26a612d80b91351 0x14724d9c3cb12dd) (w 0x26cc39c49b5890a 0x26de23f851c9367 0x238a1d5c0b50755 0x11fc39748e384ce))) (q (q (w 0x1b5428b87389373 0x26f62ad89689377 0x26fe1d9803f0769 0x26fa4bbc20b12ed) (w 0x14724e0c37d0782 0xb7444149c3878e 0xcec1c1800e938b 0xc1418183b70772)) (q (w 0xc0e01a803d078e 0x11324e3c3c50a39 0xf41db49c98966 0x2736261812c9397) (w 0x1e6e178879b12d1 0x82c35c847b00a2 0x1c1a4e7c29d053e 0x1b5410481f104ba)))) (q (q (q (w 0x26142e8859b0a32 0x27463938723016a 0x1cd24e9c209135d 0x18fc42682490fc6) (w 0x1c1c10681030d72 0x145c0f8873904ba 0x166c2d889d30daa 0x206405a85d10b9a)) (q (w 0x1c7c4e883cb0e56 0x26ba40cc727053e 0x141c49c49af841a 0x1cd24eac54913a3) (w 0x79422649cf939e 0x2766247851c93af 0x1ec41cf84430a39 0x151c495854a8f63))) (q (q (w 0x276e27d82989257 0x14da4eec509137d 0x3c14d48a99152 0x14d625985348537) (w 0x131a14dc7330535 0x110422749df8326 0x278e20c843693c3 0x279620584110535)) (q (w 0xf6605c83d90dad 0x1b5e1cb85090a5d 0x14724f3c323064a 0x26c439749e9892e) (w 0x27ae24c84850e3e 0x2d44f6c25d03e1 0x198c20d843c93df 0x235c2f6859b10fe))))) (q (q (q (q (w 0x82435c8707026a 0x223433149f18416 0x95c4dd88ff0a3e 0x235c2f6859b03de) (w 0x147423989f1026a 0x147439e89ab0dde 0x2d417c872691af 0x7bc0f982670cc6)) (q (w 0x166c4f486b9026a 0x235c26584590bda 0x1bbc14f851d08e6 0x6dc1ac84f691af) (w 0x147446b89b886b3 0x1cf41ec866291af 0x1cd2331c40d081e 0xa6a46bc8d713b2))) (q (q (w 0x279419d87270cc6 0x1bbc14f843907de 0x20fc49b429b91ae 0x11d422c85eb8bd6) (w 0x26c44a5872e8cc7 0x13c17785ab0fe6 0x1ae423d829d053e 0xc8c1a686ef13d2)) (q (w 0x1cd41b4871f064a 0xa6c1b8861f06de 0xa6e4d9804f91ae 0x14c40be85071081) (w 0x14140cd88130a6a 0x25ac259848f09fa 0xa6c4e787330d12 0x17342d885190daa)))) (q (q (q (w 0x1c9c391871f12d2 0x13c1e283cb079e 0x26c2027c6ef053e 0x1bbc23f872f0bd6) (w 0x125438f835708e6 0xa6e4d5804f0e56 0x1caa177c7991309 0x1b522f5c04f135e)) (q (w 0xf34391851913a6 0xa6c027872b0a3a 0x24dc17785aa8c3f 0x187c38f835708f6) (w 0x1cac37785eb0d72 0x6cc27b42ef809e 0x256438384c90c3f 0x26c436a872f0412))) (q (q (w 0x20fc3f985fd0a32 0xa7c23d884d0b56 0xf1c38f83570dde 0x1ae2420c04f0e56) (w 0x1474391884112ee 0xa6c17787271052 0x220c18189288537 0xbbe220848b05aa)) (q (w 0x1c7c14f84cb0cc5 0x198e12e853c8607 0x210614d89a50e69 0xf344b748d7878e) (w 0x24de14d8735134a 0x25cc4bd899b0e79 0x21041e68723130a 0x1cac37789370e72)))))) (q (q (q (q (q (w 0x1c9c14d8735009e 0x8244c048d791ae 0x235c3838841079a 0xdcc02d80769083) (w 0x134c40c873c91af 0x26c439789590a3a 0x17a44bf85eb0d72 0x1bbc1d089850b9a)) (q (w 0x210438f829b0e6a 0x1f8a397c04f0e56 0x93c4ba473d849e 0x112c04e82c09033) (w 0x1fbc45285070a16 0x206428a87390966 0xa6c39a85190daa 0x20a439181030c7e))) (q (q (w 0x13c395872f0e4e 0x93c452404f9082 0x5044f5409d8a3e 0xa7c028804f08e6) (w 0xa6c39a86ef053a 0x1ae2027c8410e3e 0x140a027c04f0bd6 0x137427f414186be)) (q (w 0x17ae17083b28537 0xed2304c2b50c11 0x2654225463f8706 0x1c7e28686ef889e) (w 0x151a397c1a90521 0x4c2dd47358826 0x1ce63ad800f0012 0x24ba3f6c2790fd9)))) (q (q (q (w 0x20661dc83b505ba 0x13a2420c05b01b9 0x6ec27f492f8336 0x24de29b881d09ae) (w 0x25ae13182650fc9 0x6524b7c3cb0a39 0x68429787e30a46 0x220c2598469089a)) (q (w 0x4b20cac4850882 0x112c0c58973804e 0x14bc283844d12eb 0x18f24bbc4b30fc6) (w 0xd8445d497f849e 0xd741b4800e86c3 0x260613b88809177 0x1e7c4c2c0b503e1))) (q (q (w 0x64410a817c932b 0x248a10ac5330a5e 0xe92491c7850012 0x1fe440a499b87ea) (w 0x1a9c16481b308ba 0x11cc23f848f0d3a 0x156c1d249ab821a 0x1ecc05c89af8b32)) (q (w 0x26c628b867c8f67 0x1e8a4d9c4970cf1 0x116a4dcc59b0c26 0xb2422e47f98ff2) (w 0x132c22d49bb821a 0x42c08688ee939f 0x224e0a3889291df 0x14124e9c3f50a75))))) (q (q (q (q (w 0x12cc4a449e586ee 0x27c6209872c93d7 0x27ce2cb85e908b5 0x27d634684990d4d) (w 0x1a3423d87e30d4d 0x11cc415820b0cf2 0x27e6239882a93ef 0x11ec34e89eb0d4d)) (q (w 0x7944fc868d08f2 0x11cc105867913ee 0x1fac080863293d7 0x1e7c40086af0a3e) (w 0x434319c1550af2 0x82c33c89eb0216 0x80c34082090d0a 0x144415868c93ef))) (q (q (w 0x27de105867913ee 0x14431949f9892a 0x4344f589f90d1a 0x18ce10186810216) (w 0x26cc31982090d09 0x166c0f9463393ee 0x27ae2e783a49367 0x21a24fbc3cd0a39)) (q (w 0x42434249f9824e 0x18cc4fdc6990412 0x27f60d482988c67 0x259c32b82570bdd) (w 0x116a2f7c10d11fe 0x132c4aa46578bca 0x42434c49678f46 0x27fe1e289b68d33)))) (q (q (q (w 0x29c35782c31155 0x1fcc0f9880108ba 0x27d222ec10d0f3e 0x200640a80510366) (w 0x11cc22e857902aa 0xf144ff869d0a3a 0x80c340810b021a 0x824342820b0cf2)) (q (w 0x27d62ca853c88bb 0x824342845d0d31 0x280619482c088bb 0x14426587f911d5) (w 0x125c23f86790d3a 0x1a42501c473021a 0x1aac28a8a0592de 0x200447546338c66))) (q (q (w 0x165c2bf863308e6 0x19e434280b503e6 0x1a04086820b0412 0x117622e86950406) (w 0x273a319c10d10ed 0x26cc309410d821a 0x117622e89fa9003 0x26c243bc4b50581)) (q (w 0xd0c16f48eb88ba 0x5024d9c46b1363 0xf343ca414189b2 0x1abc086869c89b3) (w 0x27ee2698938821b 0x281e22e85190cf9 0x28124d5c9ab0d19 0x25dc3534a05940e))))))))) (q (q (q (q (q (q (q (q (w 0xf3434688ef08f6 0x18cc2cb857f0a3a 0x81410686810cf2 0x1aac503869108ba) (w 0x8a42994a0991d6 0x1a1450286989417 0x25ec4cd46999412 0x1a62504c0b5140b)) (q (w 0x12544d54a0d892e 0x81434249ab8d32 0x26ae50686791356 0x26ec2f6859b0c65) (w 0x11fc24a869d0d1a 0x1a6423989ab0d02 0x1a6626d85e68c67 0x10fa0dcc1b910f1))) (q (q (w 0x12144fd433b8676 0x26ae247882890f3 0x18cc34a8a070d22 0xf041be88e49377) (w 0x17ba472c6330d2a 0x280c2bc86af0f3e 0x1aac24a868d11de 0x1a5441484730a2e)) (q (w 0x19f44dd86a70c66 0x17be102868108ba 0x282c28f847f0219 0x42c41488e503be) (w 0x23ac35586330d2a 0x19f440a85790fe6 0x26ec35381b308ba 0x20a2085c5ef0d0a)))) (q (q (q (w 0x18cc34a810b08e6 0x43624a89f68217 0x163c2bf88ef0d1a 0x7fc441410b8216) (w 0x1a743ea82d505de 0x42c23d84770d1a 0x18cc34a86a1029e 0x1a52085c9bb0d4e)) (q (w 0x19e424b86331052 0x1464348410b8216 0x42e22e867d0216 0x13fc282833d09d5) (w 0xb5601382c083ff 0x117625c836f0a09 0x268a275c32d13bd 0xefc30445ef86fa))) (q (q (w 0x18260058942877f 0xcd2258c4a10961 0x122449b43358806 0x19e624789768c67) (w 0x38219ac3510669 0x1424224467d8656 0x93c299853711e6 0x4c48c44498142)) (q (w 0x12ec0e485048d03 0x1c7412686608393 0x1a1c1f783f507ee 0x4d40f9424d8e2e) (w 0x1c4c09186b70d0b 0xaa4259894b08a6 0x1f3c2e8859b071e 0x1bb405a83a50b92))))) (q (q (q (q (w 0x140c0e0861c8b93 0xd7c0be84dd020e 0x148c29b88dd0976 0x1fac3f7824f0a42) (w 0x1a1c2e483e70c7a 0xf3c388824d0e2e 0xf1c38784990406 0x1faa2e4c2e50f8a)) (q (w 0xbfc27e468d8a42 0x1a5619485368d23 0x25bc388873d02b9 0x1eac4b4469d891e) (w 0x144350c2c9019e 0x2d42e746a7816a 0x9344b287108b9f 0x17242e783a507de))) (q (q (w 0x23c09a86a70e16 0x82c35b873d0c7a 0x1c3410186ed016a 0xb0c0ca424d8d3a) (w 0x33c2b4879912d2 0x14742e4870b00a2 0x1a1c05a824d0e26 0x1c3404786ed0e2e)) (q (w 0x1adc39e863d0d3a 0x65624782030416 0x1c3c4e381030e21 0x123c39e863d032a) (w 0xb2405583a6832b 0x84610881ee849b 0x33a22cc2c908b1 0xb241d345c9816a)))) (q (q (q (w 0x28e05189248b9f 0x1a7605c84050749 0xe5a19dc33b0871 0x9cc44646ab877a) (w 0x97448582908d5f 0xb462d482d08f57 0x16a61b883650011 0xe723e7c4c10a5d)) (q (w 0x42c19347d58a1a 0x1ee085807a864f 0x22aac10b0aa9 0x42c2c440018216) (w 0x161e08585868b13 0x1f920b4c10b02d1 0x42c39d47e58216 0x42e085896a8e77))) (q (q (w 0x4f600085770279 0x181a2bbc35709ed 0x1dd40098009001e 0x239603d8308902b) (w 0x7ba475c7f308b5 0x4e4268826513ea 0x134634c88808273 0x39234cc50b0a5d)) (q (w 0x21220c8c1930322 0xb7423648498222 0xaac47248ef8286 0x24662be860c9217) (w 0x11dc09a853d02a6 0x12a429849258996 0xb5422645318946 0x250e23e846a926f)))))) (q (q (q (q (q (w 0x2596235804108d1 0x1d6a4b5c4a7094a 0x4d40f7475b8a2a 0x21ae09a886a92ef) (w 0x45c3a584950899 0x129c251815310e2 0x113410489729347 0x128c0b8848f0896)) (q (w 0x25406749bb894e 0x27d62b780ce93bf 0x17ae4e0837d0bd5 0xd544fdc4af0fc9) (w 0x13d4131833307e2 0x25dc22f853b09ee 0x1e7c3f987b70bfe 0x4e44d185790b06))) (q (q (w 0x6a410286ff026a 0x1b2423b8733093e 0x4e64dd87850996 0x7cc22f88fd0a75) (w 0x15e43cf87f30f6e 0x81437f81351346 0xcce2658477078a 0x4d40f985931345)) (q (w 0x11dc10286ff016a 0x4e43ba83330ed2 0x26ec3c286c90352 0x12a4251852e8273) (w 0x1e1c14b85308667 0x15243c441398272 0x12942548139052f 0x4d40ab4139852a)))) (q (q (q (w 0x58e0b1844c86ab 0x4e425384a302ca 0x59610282fc8273 0x127e09c847f0ef9) (w 0x127c235896b02c9 0x4e43be84a7094a 0x59605a88168273 0x112a168c07b05a1)) (q (w 0x5c424fc44d12e6 0x212a399c4a70946 0xde427e48178586 0x73c0e884a3094a) (w 0x73e09c817702e2 0xde61fa897b0751 0x4e447ec1090e2d 0x1aaa0e7c1cf0eea))) (q (q (w 0xdf44b846ab86fa 0x1294254873492f7 0x129c25181628e6b 0x128c2264163839e) (w 0x7420e7c117094e 0x4e40bb8171091e 0x4e60b1849702c6 0x5320b1c05102b1)) (q (w 0x272a01ac03502be 0x81c399414d8082 0x25ac0a5415f8406 0x834399417188d6) (w 0x12a429787868e67 0x12940b8496b8946 0x1cca0b8c4a702ee 0x97414b41778412))))) (q (q (q (q (w 0xa5e25284a904ae 0x82c372c5170dc9 0x106c2a3473392d6 0x24924b5c4a50952) (w 0x19c44b58789039e 0x1df4084877501f6 0x1ccc36481710366 0x1e140bb8717052e)) (q (w 0x128c252813909fe 0x116209cc15f0dfe 0x1a2c2a0415f8fe6 0x5c61fa80b504ba) (w 0xfd41bc8457101d 0x5c605a825d02e2 0x77a0bbc47f0271 0x2d43e641cf822e))) (q (q (w 0x172c3c84297826a 0xde61fa89d30c1a 0x115e09c848f0f09 0x128e1ab83f50861) (w 0x97405a868b0fb1 0x1506404887a89ff 0x15023c2c5af11e9 0x3f43ba45418592)) (q (w 0x1e242a482730ce2 0x1d2a3e6c4a50952 0x11fc24a877d0f3a 0x2b43e687350ed2) (w 0x9cc36486ff0ce2 0x247c1f7820d040a 0x12a409c87890a92 0x1cd647e84a5894a)))) (q (q (q (w 0x1dd44b580fb0ce1 0x129438b87890e6a 0x924081864e894b 0x26e44bb45318a62) (w 0x76c03f86088c9f 0x144c1be875a80ff 0x1e1c1bc876900fe 0x129c0bd84a90a62)) (q (w 0x12543a582090a36 0x1df425284570996 0x1fe102813908fe 0xb240f9891b08bd) (w 0x17ac3ad417b816a 0x19c40bd8769082a 0xccc3c3864f04ce 0x132c09a807f0eea))) (q (q (w 0x11fc24a877d0e96 0x83410286c90dfe 0x4e428d8473062a 0x21c203fc457094a) (w 0x97409a87a31232 0x1f6c148417b8366 0x80c37243158f46 0x12543a5817b0dfe)) (q (w 0x1b240bb877d0272 0x115c19987870e66 0x1fe03f8717094a 0x4b209cc73b0b0d) (w 0xfd41d541778046 0xcce02882f482f7 0xde627b818109e5 0x159a1d5c7b710f5))))))) (q (q (q (q (q (q (w 0x4bc22f4457813e 0x129e20d88e6894b 0x192c3c087f10f05 0x15642e983ec8953) (w 0x21604b808487db 0x55204bc24312fd 0x129c37540318062 0x1b4432e86e90dbe)) (q (w 0x241412288c88a63 0x1bac3e486e6848b 0xb1447245598dd2 0x46408e4567855a) (w 0x11f42698602823b 0x18ec12486ec8ba7 0x6bc0d585868c13 0xaac16585668b0f))) (q (q (w 0xb601680308acf 0xe9c017802b02a9 0x8d40ef402b805a 0x134c4a1402d8232) (w 0x4d422f402f8882 0x466283844a8063 0x7c2327c4e11019 0x130409640b7816e)) (q (w 0x1b260d984f88ce3 0x5f2138c07f04e1 0x1fc134417d80fe 0x1b9603f881c84d3) (w 0x204211ec07f0479 0x1fc11c46ff80fe 0x3be03f80ee8473 0x179a13bc07f04ed)))) (q (q (q (w 0x1fc40945e780fe 0x1cce03f88ce8e2f 0x1ca2004c07f0011 0x1fc39b472980fe) (w 0x3e03f800e8e6b 0x1a92009c07f0025 0x1fc47846a580fe 0x1cee03f89148e6f)) (q (w 0xa220dfc07f037d 0x1fc10a428980fe 0x1d2e03f8980842b 0xbba319c07f0c65) (w 0x1fc45d42ef80fe 0x16a603f85a88eb7 0x2122340c07f0d01 0x1fc268476980fe))) (q (q (w 0x1aa4017869e80ff 0x182a268c1110d62 0x4c30047758012 0x135c44a477d8012) (w 0x16fa0e0c1470382 0x1d6c00487878026 0x237a3c4c36906ba 0x18123cec36906ba)) (q (w 0x1f260048013001e 0x1f36009800f0ee9 0x1f6600480130b4d 0x1f5a3edc28102f9) (w 0x25436848098982 0x204604a865c901f 0x1e1a409c48313c1 0x16223c3c009001e))))) (q (q (q (q (w 0xe9a115c22b045e 0xa044c4422f8596 0x212604a86e6903b 0x1f1a117c0bb045d) (w 0x48c40948958dca 0x6ec0e1817c9027 0x16406a817c9177 0x232637280e501be)) (q (w 0x9d613d827502f9 0x14c2467c18b0a6d 0x1c5c2994531815e 0x1f6600787d891cb) (w 0x13da3bec00f0ef9 0x12cc31944cd899a 0x239e12b80f28c67 0x1ea156c2ad1215))) (q (q (w 0x1f3203dc08b0126 0x10ea478c40f0832 0x210c0be436386c6 0x12cc08c484384ea) (w 0x23f63d384930233 0x11b2482c1bf0531 0x2456246890b9366 0x195248cc22308d5)) (q (w 0x23c324491b811e 0x156c06583a4923f 0x250e0478630924b 0x21ec29d89830dc1) (w 0x486090886892d7 0x1fb24bfc4d708d5 0x25a23f6c17d105a 0x10641b145618ac2)))) (q (q (q (w 0xcd4162895e86c7 0x12cc249844c9303 0x268e260817c9313 0x26ce24684e11271) (w 0xb024ddc4c908d5 0x27d42e849cb9036 0x11340128a0093c3 0x145438149f5889e)) (q (w 0xb3c09d88209403 0x181c0148000859f 0x280e16189689043 0x1de2256c4ad13f5) (w 0x145438d49fb8a2a 0x282e4038914940f 0x1b8437888910b9d 0x166c2c24a0d8db2))) (q (q (w 0x173c16785d1055a 0x13a42344585816a 0x283e48a82df027e 0x1ba23e5c7cb0cb9) (w 0x1c8422c4a118a2a 0x18444b544598dc2 0x9243694a138ab6 0x25ac3734a158c72)) (q (w 0x33c1738968942f 0x286628f888c85cf 0x2242272c4e50a9d 0x1e6a448c22f0596) (w 0x224403d8309058a 0x224616086fe858b 0x17f427981431375 0x110441f86e7141e)))))) (q (q (q (q (q (w 0x283417a898d06ca 0xe8408280cd0c36 0x14e421d82e5092e 0x26ee10686d3016a) (w 0x13cc22c82c3128d 0x16c42f485f905d6 0x263437389850b2e 0xfb430d834d0642)) (q (w 0x145408081050876 0x100c1ea83ef0dbe 0x68c10a42eb871a 0xc8628f872d101a) (w 0x19fc1f782eb0dd6 0x1cca175c5150dd2 0x1974260841b131e 0x1ee407d86eb0f7a))) (q (q (w 0x1ba405a867f05d6 0x83436984970a2a 0x1b7c103804f0da2 0x20ac36c42eb8416) (w 0x1b7c24b82eb071b 0x286432e42eb8416 0x95c12e825b0dd6 0x1b4428a86e905d6)) (q (w 0x1b7c10686d3040e 0x49416042eb8416 0x141c225844d0646 0x230a1eac4970a5e) (w 0x159c1568969008a 0xd341ea84ab1376 0xb94027808b0876 0x1ee41f783ff0806)))) (q (q (q (w 0xe2c10386d1016a 0x82c36f85150dd2 0xe3c4d385c4808b 0x166416189bc87db) (w 0x113c0ad81f11106 0xaa42c286e10882 0xffc2018497009e 0x81c36880b50f72)) (q (w 0x1b4402283ed0416 0x116175820b040e 0x4bc16188830de1 0x166c3cc81f512d2) (w 0xfb605a85c50b82 0x106c22cc0fb0cb9 0x20340d188948acf 0x159c28a86e90e5a))) (q (q (w 0x834369867f100a 0x156c17345678dd6 0xe3c0f885990ada 0xb9402283ed0ace) (w 0x1b7c10386d1016a 0x18e2022c2eb0416 0x1141c642e78202 0x11610584970dbe)) (q (w 0x1974446851f1421 0x95c12e825b0dd6 0x81c36886df008a 0x424105820d0da6) (w 0x116105820d0da6 0x1f2a175c7171149 0x21e21c6c3ef07ee 0x1da44bf43ed8882))))) (q (q (q (q (w 0x159e283852302fa 0x1122c2c9870b9d 0x4bc0f945c18a32 0x1ece12d87b28b8b) (w 0x1f2e164895312bd 0x1502446c94d09e5 0x244c4ac48c387ea 0x253607e8676928f)) (q (w 0x10fa4afc27b0401 0xdac282498786de 0x263620d843886d7 0x269e27082811101) (w 0x143c0eb897f02f9 0x25624bfc2750402 0x1b9429949bb8446 0x43c4c486a8937b))) (q (q (w 0x283648980689313 0x26da08ec11b0239 0x20ec2354a0f87a2 0xb0c4374a1189c6) (w 0x21be2358469025e 0x28661a083390875 0x138c1a3834900d5 0x69407588829437)) (q (w 0x287627481a10346 0x9c250fc47f0df5 0x13842a44a21933a 0x192c31a85e704e2) (w 0x288e28f82470492 0x147c2a483470e59 0x287650d8a1c944b 0x220a4d8c9b11251)))) (q (q (q (w 0x289e27482df0342 0xbfc4b981c70a09 0x12cc220844b089a 0x215c2e081c78916) (w 0x2d450983a485ff 0xbfc28c86d110af 0x824102851d07ea 0xe841c58a0f0916)) (q (w 0x27941e842ff885e 0x4d44f549e58a3a 0x1b843688a13816a 0x1aca514c3f50412) (w 0x8145148a2b8412 0xbfe2e082ff0a32 0x220a514c9e10749 0x20aa516c2c3025e))) (q (q (w 0xf3c4be4a2f8916 0x173e4f085ce9463 0x278605784051451 0x1b7a14ec29d0559) (w 0xab628c8a310412 0x11ac0cd81a30531 0x148c260817d1076 0x20141248533132e)) (q (w 0x11fc22082090cfe 0xe447381f49077 0x220c494812f007a 0x1e7c3cc83a70586) (w 0x33c32e83ef0ad2 0x11fc22089e11452 0x1b4436c80b500a2 0x265a01cc83b0412)))))))) (q (q (q (q (q (q (q (w 0x1b6440282970f7e 0x82429686e10da2 0x1b4435386d89077 0x20ec10488e78dc2) (w 0x28ac28c82ad0072 0x170417f82050a32 0x22644788438855b 0x82437542ff879e)) (q (w 0x8243e386ea9077 0x92412187de93c3 0x28ae28c82ad13c2 0x18e2519c2050da1) (w 0x1abc4cc865d01ee 0x824357c51f0dbe 0x146451582ad1076 0x20ee1048a32855b))) (q (q (w 0x2252515c87b0e25 0x28ce343895909c2 0x251a51ac48f09cd 0x24943088a2b07ea) (w 0x1b4c0ca871907ea 0x25a2492c2ad0a32 0x4bc16181550b8e 0x1c4c271846b08d2)) (q (w 0x1c2c46e8051052e 0x1bb45188445097e 0x45c0c7817d0406 0x23cc29b85070a46) (w 0x170435b87110fd6 0x21c0ca87190d0e 0x23c31e868d012e 0x249415685190da6)))) (q (q (q (w 0x14ec4c187128b8f 0xe942ad861110f6 0x1714441453b87ea 0xe9c10182c30dda) (w 0x15a4389879f0f32 0x1c2c02880cf0b9e 0x171c29d87111462 0x65438c85c10d6e)) (q (w 0x171615685190da6 0x2d42e3c2030dd9 0x146436985c5124b 0x1c5c3e345c5855a) (w 0x1c5c4048732928f 0x572404c72d0502 0x147c28c86d30fd6 0x260e15685c50e3a))) (q (q (w 0x1c4c1f7864f128d 0x1c2c02885cf1452 0x1fac31e808f1462 0x170435b89830e22) (w 0x147c28c86d30d0e 0x249415685c50e3a 0xab615685190da6 0x14ee0ca853b0e31)) (q (w 0x1c5428c82090dc5 0x146437142ad855a 0x249641b892e8b8b 0x14741e881c7142d) (w 0x83421783a10716 0x2d41d2855b0c22 0x71e10483f51076 0x217c37387371021))))) (q (q (q (q (w 0x71c370813508ee 0x166c33f88050492 0xe942e881070c36 0x1acc41d80b507ea) (w 0xe2c28e83d1041a 0x11cc104842f0742 0x28a40a889ea838f 0x1acc41d80b5038e)) (q (w 0x83410483f50a32 0x288c4f04151855a 0x71e10486eb0206 0x1b9c3df81cd13c9) (w 0x41c30d81c708ee 0x8340a885190d66 0x14b41d0838b0412 0x54621782ad08e6))) (q (q (w 0x146436980b50a75 0x146436985c702a2 0x1c5c42e41c782a2 0x1a1c4ac84e10f8e) (w 0x171e105885c8a77 0x11dc38c819510b9 0x14ec38985c70d6e 0xab40a881c70e3a)) (q (w 0x1be41e786f282a3 0x1b841e78038838f 0x147428c86df0d66 0x544102820d0412) (w 0x1b6201cc2ad08e6 0x11e428c86df079e 0x82428e8039104a 0xab42398151041a)))) (q (q (q (w 0x146435786ea8073 0xe601c81510412 0x11ec38c81950cf1 0x1ada29dc70b029e) (w 0x1c441e7853b0b8e 0xab40a884730a3a 0x146437040398072 0x91c121897282a3)) (q (w 0x4b2121c44b089a 0x65436942ad8316 0x13842f387c6832b 0x14ee4ce82711102) (w 0x7c22e3c1a501d5 0x19c422746af8b26 0x4ac22746718896 0xf423642b98572))) (q (q (w 0x1a041af85049023 0x112c29081bf0566 0x229429a8507089a 0x138444048258966) (w 0x21ea42eca210bce 0x2464236485f8c26 0x260e1fa87b89233 0x11b2394c1bd0e51)) (q (w 0x7dc2b9817d0b8e 0x2d44c141d783ae 0x171e248882483ef 0x2412412c9f303e5) (w 0x3c2dc490584d2 0x1ee24c1c0130012 0x106419f499d816a 0x278605380f4867f)))))) (q (q (q (q (q (w 0x5f24f2c4b90a09 0x1a426b84d50632 0x12ec28385210a46 0x135446f44b98972) (w 0x12ec0be49f389a6 0x148c4838537142f 0xb7a483c5330a0e 0xd8c237897f0182)) (q (w 0x264a1b1c6e5028e 0xf3c3bd446f89aa 0xf3c3b8497f8ea2 0x40432449938e8e) (w 0x28ae001812c9447 0x28c451bc1090dbd 0x28e601c85190db2 0x28ee24f81850899))) (q (q (w 0xd8a3edc2790fb5 0xd8e372825109ae 0x112c226869505a9 0x123c25988a50a0e) (w 0x252623e8948947b 0x283247cc27511f1 0x13843a54a0d8a0e 0x29062738880947f)) (q (w 0x75e13a850f03ad 0x14ba4d1c5231345 0xb0c4944a43897e 0x291e0848038948b) (w 0x1b92524c0031361 0x1c7a525c533134e 0x44c003896d0582 0x290c4de8a4d88fe)))) (q (q (q (w 0x110449c84e10a3e 0x268c29b4a4f88fe 0x29024d1c6e50a66 0x12ac3644a41944a) (w 0x289c01f80ee94a3 0x51c44984e31106 0x29343e786e504ea 0x3be23f8a430a66)) (q (w 0x80427180c1144d 0x11fc0a3827b1126 0x43c4e58670828f 0xb0433847cf800e) (w 0x21a24e5c0031127 0x1142467c4c1119e 0x133c44b4a278316 0x19c219ac351066a))) (q (q (w 0xe8450744cf8552 0x29443de4a4d885e 0x11ec1d185cd0bf2 0xe8e17286f106ae) (w 0x1b442f987f30061 0x1974264827f0c3e 0xfbc1fb880d0e5a 0x14b437086f10746)) (q (w 0xd5c375847b05ca 0xb941c58a4c8747 0x173601c83a38746 0x239c2e781ed0a61) (w 0x14b437082e500a2 0x14c452782e68a63 0x1b9c172838b0b9a 0x146437586b30072))))) (q (q (q (q (w 0x1b9a298c6791472 0x11621d1c0390746 0xe44028895131e 0x14c41d186df0cfe) (w 0x19e428c86b30dd6 0x142c0a343a39472 0xb9c077c0ef1346 0xe2c10780fb0cba)) (q (w 0xb9401c828d0742 0x291c36f85390cfe 0x1e1430f45318a32 0x15041f7843b069a) (w 0x14c439086e10de2 0x11ec1d18a470dbe 0xb9428c86e70d66 0xe8e33c80391472))) (q (q (w 0xacc1b6805b065d 0x75c47c436d897e 0x75e22088cf1346 0x20e04183db0711) (w 0x25ea01ac1990069 0x4544c44199877a 0x11be243846e87b7 0xb42243c3c10bd5)) (q (w 0x8f43f6429f853e 0x12e624284b885a3 0x12b2298c4df1435 0x2ec16744a18942) (w 0x91613982448177 0xe8a167c3511301 0x193c10a43518406 0x4243bd44ad8e5a)))) (q (q (q (w 0xe43a88a2f0b9b 0x115426888e48bd7 0x1a0c47244d18a3e 0x1a6c38b464f8a3e) (w 0x24e427087c7148e 0x251a378c47f0882 0x13843788a2f0d1e 0x11fc22085eb1272)) (q (w 0x1e7c12b81f08bd7 0x1bc61f785690e5a 0x17223c2c1090d85 0x6cc43845c980a2) (w 0x4bc4748a3d0f1a 0x25a4161888308d2 0x15a42b587990afe 0x110423f82e50b92))) (q (q (w 0x17ac01c838b0e0a 0x25a451688708fdb 0x15a42b587990afe 0x134432781b30b92) (w 0x11fc220893909c2 0x13462f580390fda 0x110449c84e1128d 0x1b3c33d85eb88fe)) (q (w 0x13461d1835109a2 0x193e346879d087d 0x193c3cec1010ca9 0x1d4401c85cd079e) (w 0x1e0c36787050d4e 0x291c51886f88c9f 0x4243b846a78de6 0x2032472c0390fdb))))))) (q (q (q (q (q (q (w 0x284c41283ef0992 0xbaa473c135016a 0x11dc406877709b6 0x147c50988e707de) (w 0x1c22175ca470d36 0xbac47248e79012 0x28c4080864285d7 0x147c01c82eb0fd6)) (q (w 0x28c436142eb8d4e 0x193c17586bd148e 0xbae1d184d106a2 0x1be4404c41b1011) (w 0x173c057865f148e 0x239637d868300a2 0x2d42e486f11451 0x1bc632788e500a2))) (q (q (w 0xe408087eb0c6d 0x193c17586f10a3e 0xbae1d184d106a2 0x2292268c1090df1) (w 0x1a02327c4b313ae 0x252c4a485210566 0x122c259864f08de 0xf450e42b38882)) (q (w 0xb4c1b088831252 0x3b21b0c4410916 0xb5c0308883007a 0x148406b80d9062e) (w 0x1a6c1b68361102a 0xfbc511803d945e 0xacc08287b90c4e 0x28bc33684410572)))) (q (q (q (w 0x14e414683a10916 0x2d450280fb04ba 0x5f206cc0390d4e 0xace28284fd0336) (w 0xddc0e4824f0a6a 0x1ddc31386490966 0x184c3d181050202 0x1a6c09a81f50b36)) (q (w 0x2d4502825d0ee2 0x36451884950072 0xd944c140d98d4e 0x18841f7843b064a) (w 0x1a3429b81050f72 0x1d1412e8643049e 0x40401c80b5140a 0x36601c86a701b2))) (q (q (w 0x141c1af89f90565 0xace26585428393 0xe8c175835101b1 0xc96080863681b3) (w 0x1b0c1f783cf0871 0x97405a8a050f72 0x1af401c82030d6a 0x36617583a301b2)) (q (w 0x1cf41a8c1010c75 0x13421afc0390406 0x11a21b0c0390406 0x1064271843b0672) (w 0x268c29b84bf0efa 0x1104341824f0d1a 0xd4623f835106db 0xa74178815f0b55))))) (q (q (q (q (w 0x132c1ff80ab0166 0x1bec16485410b9e 0x1c0423d82cf06a2 0xd8410186fd0cbe) (w 0xe407d805106be 0x2d43d085c88157 0x2ae01c80ab04ba 0x1e6405b802b0539)) (q (w 0x17fc2f9859b0b06 0x2dc117829c8057 0x5642bc879f0f32 0x45c01586c905d2) (w 0xaa4225844f0956 0x1dfa015c1b308f6 0x1ad2059c47b08f2 0x1e1205bc0ab0406))) (q (q (w 0x1f62117c0390156 0x10ec25f82e986ca 0xd46127868d0a6e 0x4141f78619064a) (w 0x8bc12e80b50f72 0x36405580b70072 0x2192055c3a305d6 0x1d242e040b7840e)) (q (w 0x42428c86de81b3 0x127406c422f8072 0xf3c42340d988e6 0x8bc06cc0d90a3a) (w 0x148c50b42eb8156 0xc9637285330a6e 0xbae055820b05d5 0x11044d9889505cd)))) (q (q (q (w 0x19fc2ac84750dc2 0x216429685c10a32 0x2ac17585c50072 0xf540dd850485cf) (w 0x6e421980f286bf 0x11ac403803f0346 0x4fc03189151106 0x2d42c240f38882)) (q (w 0x166c264891c8373 0x1b8422081f110de 0x2d428c825d0372 0xb9c01c8497016e) (w 0x2ac10580ab05d6 0x9d445788428157 0x13f426b8716816f 0x4ac160836f0d2a))) (q (q (w 0x11f422089490896 0x80c51c41b98966 0x28243be427585ca 0x282432a42e791be) (w 0x722175c08f0c76 0x72645284b30a6a 0x93c3f7868d05ce 0xb9e24c803905d6)) (q (w 0x1fbc34681c91029 0x1264173891f049e 0x1ac450486828393 0x72601c81c90d36) (w 0xae401e81050c4d 0x47a173c28d0882 0x16840a982910306 0x165c3cf85750afe)))))) (q (q (q (q (q (w 0x11dc05d81f50002 0xb9c05dc771026a 0x13c0ee83a10a36 0x19b43bb86c30366) (w 0x9743dc83ef0f76 0xe417281c7016a 0x247c049808b0ef6 0x28e413a81c9148e)) (q (w 0xf208fc2e50156 0x2ec24a84410572 0x19b41f781050c4e 0x1ddc3dd87b90366) (w 0x22c12e80b5134a 0x1b0c3bd86f90126 0x7740278a47123e 0xb9408f8a3904ea))) (q (q (w 0xe414680ab0742 0x2ee1c58a3c807b 0xd4c19986410b69 0x1104015c02b058a) (w 0xb3c1ff877108fe 0x1ddc3dc847b052e 0x93c12e80b50176 0x1b0c3bd86f900a2)) (q (w 0x291c3a28773123e 0xf41d18203009e 0x18d201ec0ab0072 0x136c34840bb811e) (w 0x2ec39d845307a2 0x27411f81e50a3a 0xe2c25988a5091e 0xa04272409d8a3e)))) (q (q (q (w 0x137c49c411f8852 0x23420c1c44108fe 0x15fc473815303a6 0x7d44f5859707de) (w 0x60c3b8813508ee 0x290c40a8a2504ae 0x247c05a824f0d1a 0xa3434d851f010e)) (q (w 0x2743bb81b30df2 0xe8c10180390742 0xf452386c30156 0x2760478636807b) (w 0x197c265836d0df5 0x1edc2ff882709ea 0x11ec0ac85790b06 0x1ad438080510366))) (q (q (w 0x12ac22286f30e0a 0x14dc08b8a310406 0x71e39e824f11e6 0x21c0e3820310e9) (w 0x138c0fd41c78072 0x286423441c991be 0x249c494423f89c6 0x7b411f800f0026)) (q (w 0x4d41648560847f 0x25fc25480b304eb 0x1e8c2ca81f48503 0x9744c9874d026a) (w 0xae649981f4852f 0xfbc162c3650875 0x1f2408287b90c52 0x14405982b9026a))))) (q (q (q (w 0x8fc140825d052e 0xe4217852d016a 0x1424283868d01b6 0xd4211fc7eb0a3a) (w 0x4143dc861907de 0x2d411f86cf04ba 0x28c425f84451346 0x14dc08781170256)) (q (w 0xe439e824f11e6 0xa0609a88ac847f 0x1ee416783ff0055 0x110423f865108f6) (w 0x144140864b0372 0x2d43268a3110a6 0x7b4027838b011e 0x27401c825d0176))) (q (w 0x21c0e3823f1236 0xae1d1803d0156 0xa042f5808f0951 0x20244a1825b0172) (w 0x2ec04e887510a6 0x1fac29c80390a5a 0xac1018a310a3e 0xae01e80ab0746))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(21,139099495915605),(22,11363433064927097757716),(23,140203907670182),(24,108202919607636518030991401),(26,126455716831369),(28,139094060081216),(34,6235476935654773530676),(39,1491011),(47,108313439240333),(51,8301967182757513912470),(52,1071984270166999137),(53,628940642424331266672783704206),(54,2695479),(61,1842018981268070406),(63,77078356138407532741238946),(64,100067639189659),(65,117661972979867),(66,63475284052849770200481939),(75,1139514621720789020),(77,7969952822025031950483),(81,7859209291242790887558),(85,139094060081172),(89,1080990361453142057),(91,549700692145365843257385468049),(108,8301845574016796631112),(117,628941247698974383220349649038),(119,190088477602653439728534967069000934411870937923444893),(121,38552297671519613650320833592283095185),(133,2576128490155799620174094440783916),(134,1745097),(140,1139548710609158340),(142,421971238626495623837783361260723659489286),(143,1148555357825917087),(144,1139538264241578153),(150,810742502202318980),(152,1396185707164590121),(156,262463237744594295481530769412),(158,252559716987521837668862312452),(160,9408924972659309617328),(163,5152326320369743460243478668501151),(165,819750800968704134),(166,972895731106242695),(168,126455917625429),(174,12886179937),(175,15237506058024617959497),(176,138550679355445),(177,10920940906132697063460),(178,227054990057510),(180,1769972931565568044),(184,4685936918815998222391),(187,810742502202318997),(189,12618144956902162350135),(190,102266259734690),(193,17114652879),(198,846771848775704724),(200,130303739011220),(202,1139543209761308724),(204,123709488275589),(216,1080943079768596521),(223,1085473625552068770),(224,8892371075658985758865),(228,628943666177924523570945712254),(231,1387199398966370324),(234,968373436358566035),(235,345768926333131200896348497222307956367510),(237,837769598330101906),(251,572010484828979255),(253,1071984270166999166),(255,76775681939149551442460846),(264,1396149423549374502),(265,1878035133500973082),(266,1139548157497426082),(268,9298023808193998979227),(272,1013431976379195542),(273,1144046262788087982),(274,124258908332187),(277,14905446628856040955950),(279,1139533863107354709),(284,869298643609600157),(286,851279847053607069),(289,76473265998787457525981352),(290,77077913330981368912666781),(294,1540287703248609299),(297,116560313163828),(298,846764151657365651),(308,869299742987010207),(312,1148524020670759074),(314,3837386685926861103145),(315,1148522920622260386),(323,1144019871287656606),(324,9408924972108614082722),(333,8892393620597305114799),(334,262470492295739760873408970758),(335,30830486416546749686530052),(336,887298196832829572),(337,896305396087570564),(338,950348591616016516),(339,124804368744580),(342,851279296895164548),(343,1459212463857246212),(345,38387564205356127059689510),(352,954875284611965060),(354,123709957988497),(359,38387564205347329960124424),(360,77075699505508196780597405),(362,954875284611965093),(367,963883583378350214),(368,1035941177416278150),(369,1035945575462789254),(372,68010121075103512023670824),(375,1040449724912943272),(380,1013428677844271263),(382,100067437764742),(383,1013420429157851188),(385,7379269648765816537155),(388,15053020595190753755202),(390,923326993851793540),(392,932334193106534532),(394,38387564200831634563891248),(395,986377388634980484),(396,119860593524899),(400,140204712902818),(402,1139543208554152093),(403,1751936540138848260),(409,12101532530700077006889),(410,38387564205347329960124464),(411,38387564223371075929227344),(413,15101264079),(415,8302007724501015715990),(418,139654889193525),(426,89464348038150891925479432),(428,111225344864159680946511889),(429,34156139369260885760835601),(431,626470506366942354972846973097),(433,2821372338368133283601753494009335313272660125),(437,8892393620597171101872),(444,13577312605488242360365),(451,227055460081686),(452,981902380739747986),(454,631424985020523768239476105268),(469,1860056472676524126),(479,14430150857),(484,123709353959572),(492,4685896380920652816415),(493,139099563647088),(494,9224371956382669463709),(502,17114734823),(533,1044959372659728548),(548,139102516584605),(555,118761551274117),(556,98966650232884),(558,9335137996365679403184),(561,1044959372122824868),(562,127558517104804),(563,139654889193557),(579,8486502191235465855176),(591,8707908162161353261224),(592,309519165997544756919495245870),(593,106390158108042179981795401),(594,13208620918393929523270),(595,1148557008301383839),(598,9408979025752053498018),(600,37480722203628425615786028),(604,9335183037310560952417),(610,1724931989905834064),(611,1135039063399170220),(614,111225344837137533896097839),(615,76473118397787979639717957),(616,123157516656694),(620,14295908553),(627,1080995317645164718),(628,1144046262788145326),(629,138554573168781),(639,572008835561562167),(640,13614165527149926465544),(661,1144052860663316666),(664,72241841050086835198615702),(669,1148557008704118946),(672,4685981958111276752969),(680,138550545711189),(681,138550747037760),(682,1787965337157812228),(683,138551350526005),(685,3514711),(686,1044952225364369542),(687,188574767759422),(688,3837386685926659776550),(689,67708037108554362927185950),(690,3547445),(691,626473528865958842726360621218),(694,3514649),(695,3547417),(697,1071984270166614182),(699,111225344864159682557190192),(701,2531625),(702,3449129),(703,3481897),(705,3547433),(706,3800421132488084480022),(707,14610330271413866733609),(708,1819512527466643500),(710,1017933926738911410),(712,105562780737600),(713,2548009),(717,3547447),(718,3252549),(723,756685010740740136),(724,1013429776952729733),(727,3023177),(728,3481929),(729,2941257),(731,14610298737421724516418),(732,900800198816596040),(733,954843394345042004),(734,864771401797632064),(735,1134987379439861884),(737,12581147876616525348872),(739,9335137979321101549730),(740,10330568534580795875348),(741,3449175),(742,139653010145345),(745,140203907670214),(747,1143994578694602878),(751,1139534965237235890),(752,1080944183911415920),(754,3449191),(755,1139516821281816738),(756,3481959),(759,122060220833942),(760,963850593599782998),(764,3481969),(765,1085491220154351823),(768,819735405523927094),(769,130857454854342),(770,1035908187637710950),(771,1008886589873487968),(772,9334903781686459678748),(773,810728206269186100),(783,111225344864159681416273961),(793,9335137995812165140637),(799,999919528296767638),(811,1896075923242672166),(817,1720444884026400823),(818,711649014467035166),(824,76473118397796776538341508),(828,139104395624616),(830,923346238124040346),(834,1396172513025007638),(837,210560637919254),(842,139101979844796),(844,16980476083),(846,1540300897387995167),(848,31133049917338537555034120),(850,1148541615004549255),(853,123709488275652),(855,163281637924886),(861,139105000071341),(875,1139540462594072772),(887,8560307171481238175876),(895,9298240004618700030148),(900,77078356052838589796892830),(907,1139514621721690274),(911,8560239617486827618436),(912,8855473082259450224692),(914,99136086640987943144554504),(916,9334921799391088230545),(918,140204712902846),(919,1441249191900201020),(920,13577880060690827116592),(921,9408839372378203242655),(922,869296994543485073),(923,5132046386947922168615372374401169),(924,981901280825409620),(926,139104395632797),(927,1130522268155822230),(933,9408979019151762096290),(941,1013429776953188487),(948,1040433780048076967),(954,65894058146388948185825332),(958,981897982156128310),(962,123156577132584),(963,1135026966690889852),(964,9298172442926567202940),(968,1540287703718486089),(969,572004985123102742),(970,118761551708361),(971,9408812373322977894598),(972,3383639),(973,31435281372250444273213448),(974,139648446742593),(975,3383607),(977,1720444884228038718),(978,140203706269907),(979,16980590833),(980,16980517083),(981,4685765761687045406742),(982,8302039248048467902494),(983,14430150804),(984,139102718173332),(985,423386198091161631),(986,17114833132),(987,3383679),(989,69824827285535),(990,1062948476562669620),(991,1067452076055724084),(992,105565196656692),(993,977380080823631924),(994,977386677893398592),(995,17114833084),(996,1035947774888738918),(997,31435871731116695655464968),(998,981897982156111924),(999,626467785914823261992053440675),(1000,8560262144832222838920),(1001,1139543212446990532),(1002,124808865546388),(1003,140204713017532),(1004,981897982156013608),(1005,1148522919883980959),(1006,105564391350312),(1007,98966516277300),(1008,34156213174255431560249392),(1009,16980517052),(1010,262470492037476332793191841836),(1011,138552693194805),(1012,123709488275604),(1014,126458870415425),(1016,140204712566941),(1017,3383655),(1018,1139532766213980314),(1019,138549069316193),(1020,1337629569448730662),(1021,972894631594893460),(1022,1044959372391325892),(1023,72544109484064626829803720),(1024,210560168017942),(1025,116561117970485),(1026,98966516178965),(1027,1044962122310688903),(1028,9408979012004802216095),(1029,3449161),(1030,140204713033950),(1031,819754093932625941),(1032,8560329705973257265287),(1033,127006747828393),(1034,1008926177124515936),(1035,99139259521501017833545736),(1036,69823657410009289765077124),(1037,1139538264241840292),(1038,1148539962515513494),(1039,572010482681298975),(1040,1002799137054100239357063610372),(1041,1148538315596882077),(1042,4058752127205888016406),(1043,1720444882482896927),(1044,15571017941),(1045,15571099849),(1046,1148555905367113890),(1047,117660629868630),(1048,423386198426705958),(1049,1044959372659425413),(1050,118761551200403),(1051,8523404687681584226503),(1052,117661971955765),(1053,12952453172),(1054,986391683158745236),(1055,3514697),(1056,923324245609709713),(1058,14130714927699797540912),(1060,1080962874132307989),(1061,99136086609449551411879944),(1062,12101573072442572193833),(1063,12101532526851584983081),(1064,7084401004151520624668),(1066,10920940906132697063462),(1067,445696801706910724945080672308),(1069,2695449),(1070,9408979015304142626978),(1071,1945624865596563550),(1072,105563720261696),(1073,12886196321),(1075,138551418126421),(1076,1139538264241578148),(1077,11437445230550092947487),(1078,123158188507232),(1079,71939646596776401702412310),(1080,10920981438529343397926),(1081,12618144960200697258015),(1083,8892398113201346617476),(1084,140203907670242),(1085,1720444884228038750),(1086,3137895),(1087,1396151622304055327),(1088,140204713033918),(1089,15503769766),(1090,117653516058678),(1091,1013430327178879174),(1092,109960826789897),(1093,314470925933311835585707646984),(1094,111229698309275175898185797),(1095,128105185148980),(1096,623994323909315716578583052420),(1097,5132024102214232180264296217116804),(1098,1148557004878659741),(1099,15200626083974682902576),(1100,123709555318985),(1101,1085491219751690447),(1102,123709756735703),(1103,8597155632980245651604),(1104,1044962122310148135),(1105,75564874335441879278280861),(1106,139105000104124),(1107,140203706310846),(1108,1139534415280054460),(1109,9408852906269715513494),(1112,140204511314031),(1113,1139531116677685405),(1114,9408852906269715611798),(1115,111225861386506744800010288),(1116,9408965508355698925777),(1117,1085469776657326242),(1118,1860043277261791305),(1119,9298239956233342033961),(1120,8855391997672062066729),(1121,4685981958111478079561),(1122,8855301925678172479529),(1123,139105000038597),(1124,76470978287233507569860753),(1125,138004548583588),(1126,139104060211364),(1127,139103792021677),(1129,16980082875),(1130,1148557007630377119),(1131,8892253978219175354504),(1132,14093884489946423025695),(1133,972894631594729629),(1134,981897982156210240),(1135,1144034165945630846),(1136,13577871053491706593360),(1137,170432825581599),(1141,1860047126223708198),(1142,8228216236355917185054),(1143,8560329705974398263431),(1144,8302039248048468779060),(1146,12101532530700077023273),(1147,108312969494662),(1149,7932955736241568268447),(1150,139104395755689),(1151,170427993604127),(1152,1148557009375166637),(1153,8892262985418564313228),(1154,72844901921772855734059167),(1155,76473450466230943064973474),(1156,981902380337037398),(1157,70126220951341722898841734),(1158,1148548761762930847),(1159,89464348038150891455676424),(1160,1085473625820594321),(1161,210022760964190),(1162,69823804974946434319433862),(1163,12101951378659562012680),(1164,76775645027646455489609894),(1168,959366236432547868),(1169,1080983771162443888),(1170,5152326322788222396876328179130545),(1171,626461136084909589234153734276),(1172,70126220951332925597876358),(1173,9408965509455546138830),(1174,9408979020254428250318),(1175,1144046262788145329),(1176,1148557009375060127),(1178,1144046262788169902),(1179,71335183664443400249737413),(1180,1148548762434330850),(1181,1076488417469587590),(1182,1013431976446255305),(1183,1013428677307343007),(1184,569517707998579934010404946054),(1186,1085495068713197741),(1188,132506990731428),(1189,15839584452),(1190,139648580960353),(1191,15503507527),(1192,972895731307823254),(1193,227054990180374),(1194,1724939137402593318),(1195,140204712665245),(1196,15973802081),(1197,123709354033353),(1198,38387564200843729929895953),(1199,6752310067929776644246),(1200,188031454339094),(1201,7969961830873688367239),(1202,1071984270166999175),(1203,4685981958661636341798),(1204,188022327394359),(1205,115459057173082903216373812),(1206,137454457340082),(1207,15571099861),(1208,118761551708293),(1209,887308094182588581),(1210,71335183664430754255143077),(1211,1396172513494884393),(1212,1878054376632254493),(1213,118761685950597),(1214,1769673),(1217,981897982156275784),(1218,170430141284407),(1219,132506252411085),(1221,972894630990553221),(1222,140202833805471),(1223,1148557008301318303),(1224,123709354033300),(1226,227054990114871),(1227,139104060186781),(1228,139104999710877),(1229,1540300898059345942),(1230,572008835561537591),(1231,1013431976446255249),(1232,972895731106570390),(1233,139099899183261),(1234,16175005897),(1235,1148557008703971487),(1236,3468379737512246435871),(1237,16174997717),(1238,15503917257),(1239,170980367065110),(1240,4848070369274782622717381442863238),(1241,1148544913740521641),(1242,16175128792),(1243,1892568),(1244,1400689310684733502),(1245,9372026980361970237537),(1246,1139548156356477085),(1247,999917878962176135),(1248,122060220833927),(1249,15571017929),(1250,127008022773895),(1251,15571099863),(1252,1139543212446990500),(1253,5132024102214232180264296217116807),(1254,8744680027829260558468),(1255,13208440776058102145062),(1256,1148555909662572775),(1257,1720444884026662999),(1258,1148548762434330814),(1259,1062977070576410805),(1260,1974488),(1261,8892407134144026886332),(1262,1130525566757953671),(1263,1261054628464869384),(1264,8191210140077751648279),(1265,1013428677374501023),(1266,9335137996364538552496),(1267,1139529467276435661),(1268,1769641),(1269,423386197419933718),(1270,1396185707835744278),(1271,1396185709312221239),(1272,1148557008301646014),(1273,8892407130847169839230),(1274,8560307180278673342613),(1275,15571001545),(1276,1139538264241643693),(1277,138553498271829),(1278,106115624304689),(1279,15503990999),(1280,138550679609398),(1281,188029843726391),(1282,4685909891719199383574),(1283,138551350698048),(1285,574474002033391393987513073801),(1286,115461677083684204045934686),(1287,1040454673587929288),(1288,70126220951337874138562735),(1290,9334903780586948034588),(1292,15101190343),(1295,128105319284790),(1296,1148557006153965730),(1297,123155772080193),(1298,140204712779966),(1299,1062973770028261549),(1301,810742502202318983),(1302,15502729255),(1303,15503990985),(1304,1843401),(1305,77078356093370984496373824),(1306,1076488419482910894),(1307,123157382438964),(1309,8707908162161353302184),(1310,1139543211104600252),(1311,77078356093366037902622882),(1312,9408979020254427988142),(1313,16980590797),(1314,70126220951324128565051463),(1316,4848070369274782622717381442863237),(1317,77078356178960818229207197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36201ec3ef0a81 0x23e117802b05ca 0x103435280130ee9 0x263c38484bf082e) (w 0x5d429686eb0f7a 0x21243df835e813b 0x19fc4d1838b0a5a 0x3cc30d40b9900a)) (q (w 0x1eec08289b70cba 0x27405c84750dc2 0x203c04786d91346 0x19fc0228473040e) (w 0xac1d080950dc6 0x20141178039051a 0xae015820b0156 0x252201cc40f0871))) (q (q (w 0x5f2022c44112ea 0x14ca047c71711a6 0x25bc3a2409d8a0e 0x241a05cc7410157) (w 0x1d54334864506c6 0x19240e083248177 0x2ec4b7866d0c4e 0x2ee07d81050202)) (q (w 0x1dda06cca2f0ea9 0x1b0a0dcc75d12de 0x22520e0c6bf12de 0x19b432481c7934e) (w 0x27dc06c422f8d36 0xb0c48b423f88fe 0x191425380ee84b7 0x1bd43aa87cf0cd2)))) (q (q (q (w 0x51a077c47f0882 0x11fc4d181d703f2 0x1a6c3368649028f 0xe8407d81010df2) (w 0x404077896f045e 0x42411f867901f6 0x75e23f802b0742 0xe7a0fcc23f0171)) (q (w 0x1143f142818046 0x28da022c47d0966 0x814386429792de 0x122c4fb42b98dea) (w 0xbae04c883485cf 0x1be41a8c2050e21 0x51a1afc2b912de 0x3f40ae86611466))) (q (q (w 0x1a1c15c896f0742 0xac23f835f0dda 0xac23f82b913ee 0x148425f877c86c3) (w 0x268c299853709c6 0x1a0c081863b0c12 0x256433c8361040a 0x75c015847f06be)) (q (w 0xd86394829883af 0xd8e28f86bb0f69 0xdb602b809f01c9 0xdbe22084810855) (w 0x14ca1d1c20703ad 0x42437643d58972 0xe8e1d186f90867 0x1bd4229c48d12dd))))) (q (q (q (q (w 0x75c01583a3040e 0x20ca0ebc1d7041a 0x28fa1d1c441024a 0x12b2237c89506c6) (w 0x1b7a240c51f0836 0x26412a44a78206 0x191407989a284ab 0x3ec080851d0cd2)) (q (w 0x1c343498623091a 0xe84067804d08a6 0xb940eb802b016a 0x12b6229870c8953) (w 0x12a42b4879f13da 0x12a60eb80b50056 0x14f4264844110dd 0x9742cd8613091a))) (q (q (w 0xe1a25cc0b513da 0xec0754387816a 0x220c12b8915007e 0x27ac2af812f0882) (w 0xfd407e8661074a 0x14e41d084b90e22 0x75c25482e5016a 0x1d8424086688077)) (q (w 0x3ec241896f0d26 0x3ae01584ad0056 0x1a6c33681c70ef5 0x3ec08081090c92) (w 0x12a601d848181d6 0x57407e8a4b0cc1 0x1c4438e851f0d0e 0xee01d80eb0952)))) (q (q (q (w 0x3ae24084b903ad 0x14721c3c3f5070d 0x3ac3e28481891a 0x15a201dc02b0076) (w 0x83401d40eb870e 0x12a60f6820e8077 0x70225cc03b03ae 0x10bc01585c908fe)) (q (w 0x13961e589b68383 0x4bc3cc8a031105 0x2d42b4879f03e6 0x11fc05c44fd83ae) (w 0xac0eb84fd0382 0x2e6517842f0076 0x9241b082571339 0x13408186190c6e))) (q (q (w 0xfd433d80b5019e 0x40c31b40eb81d6 0x13f636789570383 0x133a075c6c301d6) (w 0xb7c23d82f10006 0x6e423582c30686 0x110423f86791106 0x205c3c641b985ca)) (q (w 0xea2267c6791106 0x133c39683ef129e 0x95c09781b91336 0x1e642d8898503e6) (w 0x1442b4856b0f3e 0x2d41d080eb0b92 0x12e40eb803b0056 0xb9c35e40eb8172)))))) (q (q (q (q (q (w 0x8fc3a244cf8d7e 0x1840c9806e847f 0xdb414a85b904d2 0x9244cb825506c2) (w 0x1a3c44486430cce 0x220a037c04305ce 0x95c0978299124a 0x26bc05a898503e6)) (q (w 0x92428e873712b2 0x19a431186450916 0x3f403786930e82 0xac067804b0206) (w 0x12e1fa8539016a 0x15a4037c7991335 0x12e05a804b0327 0x1416349853b0ec1))) (q (q (w 0xb9c347853b0ea1 0x133c11f804b0a0a 0x75c01d802b01d6 0x1b6a01dc0b90972) (w 0x4c150404b89ca 0xafc15d8319001e 0x3ae15487d48173 0xc9c18f85a5055d)) (q (w 0xc7e065803a83af 0xf7225cc0fd0cb9 0x266a1eec52106fe 0x81c37c44cf816a) (w 0x10ca282c48d12de 0x14161068505040e 0xac28282070de9 0xe8434d81468a0b)))) (q (q (q (w 0x51e272808d0c92 0xe9c3038029053d 0xf34175839f056e 0x1154201814705ca) (w 0x139404686490a72 0xe9404380910112 0x1e6427288270cda 0x4bc0dc41478f6e)) (q (w 0x7e40dcc6c310e2 0x15e42d580cd08fe 0x1b0c0d9831f028e 0x139437c87770e22) (w 0x141401d802b0742 0x1ba0a3c5050cf2 0xc6415140cb8196 0xadc158838106fe))) (q (q (w 0xc1c1cc82d305ae 0x7e624583cd060a 0x1c9425182cb03ad 0x16ac028847b109a) (w 0xb9c38541d78bb2 0x1c1c38c86b703ae 0x224048802b0212 0x44415240cb8196)) (q (w 0x14341c0846d100e 0xe641cf801d05f6 0x7e624583cd03f2 0x51c28280cb0075) (w 0x1be2065c5050cf2 0xa7e2728147840a 0x18242998a1f1419 0xfd41468455040a))))) (q (q (q (q (w 0xade046829f0f6e 0x81402781d70d69 0x81438041d78056 0x1bca0ebc1d705a7) (w 0xa7c15b81d7040a 0x75e17380890122 0x182414fc3d5132d 0x1214102835f0c76)) (q (w 0xac065828d03ae 0x32e282803b011a 0xe8406c80fb01dd 0x3be084802b011a) (w 0x1a4c1d080d90175 0x3bc24281090056 0xac06586f50572 0xbca05dc5050076))) (q (q (w 0x13bc29e40cb929e 0x32c278853c81df 0x95441040cb81de 0x1dcc114822b06da) (w 0x1eac06680ca81df 0x23240cb813f01de 0x24404381050c4e 0x1a6c0f6804f0112)) (q (w 0x165c2d8808d0c92 0x166c309869d0cda 0x9744f685990ab6 0x32e05a820d0e22) (w 0xac4437833d1029 0x7e41cc839f0a1a 0xf740658745079a 0x1a7433683a507de)))) (q (q (q (w 0x1c444f685990ab6 0x2d4043848d041a 0x6e2065c08d0c92 0x6cc2cb857f0b62) (w 0x3be361805113da 0x644134836100bd 0x92434d866d01ca 0x14241ce87930c92)) (q (w 0x1c4412489970a66 0x21c01583a101de 0x32c0468649016a 0x1ddc11f803b0176) (w 0x5ea02fc4e50056 0x3ac17640cb929e 0x4f401482cb122a 0x32c2e8859b03e6))) (q (q (w 0x19844648197027e 0x42407e86870c3a 0xe841ab80cd02ba 0x7b402780b5010e) (w 0x41c17285ab041a 0xa622a814f070e 0x2440148a050e31 0xa610680b50112)) (q (w 0x11a446e84e31269 0xbdc286837f0562 0x1f140fc8399073e 0x83401480cb8e16) (w 0x14e4043802b091a 0x562014c0b5140a 0x166c131811d0b0e 0xe942aa85d10abe))))))) (q (q (q (q (q (q (w 0x11ec075c84d0596 0x1adc2bc85ab00a2 0x24438a871900de 0xfd40f6804f0112) (w 0x1be01480b5140a 0x2d42bc85ab01d5 0x11ec1fa81ed009e 0x18dc326838700a2)) (q (w 0x138c33d89a281d7 0x1c944ac80b908f6 0xaa41c385ab019a 0x14cc2848521073a) (w 0x23404380eb0492 0x1bc01480890122 0x64413486728053 0x41c31580fd06c2))) (q (q (w 0x1aa43288249132e 0x234043806f0052 0x32c245870a8053 0xa2c0d1895880df) (w 0x18841b0819104d2 0x265c2998523020e 0xb9c34786430492 0x17c502802900de)) (q (w 0x23429c80870056 0x2ec05a81ed0076 0x1a6c31986788053 0x17e4da83cb0c92) (w 0x83434386330c79 0x226124829e80df 0x17c502806f0cf1 0x2d401d808d0052)))) (q (q (q (w 0x3cc46440298176 0x188c2ad869d0cd2 0x14744f681050b32 0xe84246820d095a) (w 0x17e0158693016a 0x268c25f8a110e71 0x265c04e852108fe 0x17c25482491332)) (q (w 0x2ec043875501b2 0xec04686450d26 0x283a02fc0290056 0x1be21783a105ca) (w 0xd8403481a31345 0x41c3118249013a 0x1c3403787410916 0x2ec05a805f140a))) (q (q (w 0xac01486450d26 0x188a014c03b011a 0x11ec199405f820a 0x2324137836080df) (w 0x1b4c32e861b0492 0x18e408480fd020e 0x1b6c27286df0cfe 0x1b7c08180870056)) (q (w 0xec01586db09ca 0x1c32014c0290177 0x81438e40cb81f6 0x13943bd80cd8212) (w 0x173438e40d98052 0x3be272820d01d7 0xcb423f81c91345 0x14cc04e80e50a42))))) (q (q (q (q (w 0x1ac438e8249132e 0x274146820e813b 0x23432a808701de 0x27601480d90076) (w 0x4243e3885d0c79 0x1a1a06cc08d0c6a 0x255c23780ef8212 0x39c11780d901e7)) (q (w 0x11ba073c4e5011a 0x18c209ec6490d36 0x234079813f81fa 0x139404680e7027a) (w 0x192434d81c681cf 0x255c07781c681e7 0x23427280f301b2 0x3be09f864881b3))) (q (q (w 0x26f43b4800d1229 0x11044ac84e1041e 0x9041b1895705ce 0x255c436851f0a66) (w 0x27407380d901de 0xec04683a109ca 0x147c3498a4a813b 0xac4cc80ca81b3)) (q (w 0x191406c86690a3e 0xa4015809d0ec2 0x2ec014c03b011a 0x27607e86de8077) (w 0x86010801d00e1 0x241205dc33b0171 0x14cc29b85230976 0x5642bd81de8197)))) (q (q (q (w 0x39e1bf839881b3 0x2892077c37f072d 0x9c403f40f39442 0xdfc289407f848e) (w 0x1fc4808270827b 0x65e10686b2827f 0x6e613c827f03b5 0x3c15280a50739)) (q (w 0x2e418c80130012 0x1f40ed41c7897e 0x27da03ec513073a 0x148405c41c98932) (w 0x2e20ebc7a711fa 0x25644a584d50f52 0x64c2e4422b8966 0x21e434f4193816a))) (q (q (w 0x13844ac422f822a 0x9062848396847f 0x5de22881770739 0x48445d829b02f9) (w 0x124c25985070a46 0x9e620283d884ab 0x75a145c2e30695 0x75e1ed87a704aa)) (q (w 0x29212ac1350ac1 0x141c4eb429b80f2 0x12cc3d387e30cf2 0x123c4b7429f891e) (w 0xade1e587b08563 0xae629088c701dd 0x14dc29984430481 0x2e40e386d68483)))))) (q (q (q (q (q (w 0x3c18c82a4838f 0xbac22b85091486 0x71e05c81c7072e 0x9061e5824112dd) (w 0x2cc3a684770e8d 0x1af423a86c48167 0x1c4a165c0b30d96 0xb5e38c870b08ea)) (q (w 0xb02171c47904e9 0xc27486710616 0x220c23489290342 0x32a176c44108fe) (w 0x1e4435e40cb8492 0xbee081864a85ef 0x90a182c1030c75 0x12cc3d387e30a0e))) (q (q (w 0x1b7c2248a228487 0x25e04b8a14863f 0x19520c3c18703a1 0x4d441241d18206) (w 0xc9e19385a48697 0x5da1afc2c9109d 0x132c0af4177944e 0xe9e1bf882282bf)) (q (w 0x75a1eac3ef0755 0x66c0b341d789da 0x1b3c12e86b48337 0xf6e26a860287b3) (w 0x1aaa201c47f08d1 0x2e41cb44058172 0x1f82237c37d08af 0x1b32245c1b308ee)))) (q (q (q (w 0x11ec2bb44ad8a2e 0xedc21282e089df 0x1040a544f1876a 0xa12282c46b08d2) (w 0x45428942858346 0x3ec30b45358226 0x3e430e4543820a 0x80207cc5430cc2)) (q (w 0x91c29b45598082 0xac36e42478976 0xf2c19d44bb8db6 0x66405283988ad7) (w 0xc620ccc37d077a 0x66412486950676 0x1a5c34983bd0d56 0x104449e41998022))) (q (q (w 0x15ee25f89088aeb 0x161e32180f70ccd 0x1ce22bac3c30ae9 0xb822cac9090056) (w 0x1aaa2d2c339001e 0x3c00983190542 0x17061b885a90e72 0x14ba2e2c411133d)) (q (w 0x1464305452f8e7e 0x17ae00180c88b9f 0xba201c4410805 0x159a017c5d30082) (w 0x2843f444898912 0xa8c15283b28acf 0x1bdc01586f48c07 0x182623f844e8c0f))))) (q (q (q (q (w 0x185e211841d0f99 0x1ab2319c48f0ddd 0x26ec44146358a2e 0x252231bc1730222) (w 0xdf429a46418966 0x193e28a86928c9b 0x454088800d1215 0x193628f864c8d03)) (q (w 0xc62346c371086d 0x12cc22843198706 0x117a348c115021e 0x10aa09dc13b059a) (w 0x124608a810f0922 0xb8234ec4970cf5 0x145435646a58672 0x193e32786ac8d4f))) (q (q (w 0xfec39682730cb1 0xc434e43fb87de 0x43c232469d88e6 0x11342638465822a) (w 0xb6418c89268d77 0xfd434f85f108e2 0x132440686b10996 0x44400680070022)) (q (w 0x169a18cc3ef022a 0x11fc340447184ea 0x1b5e10186008d93 0x1a1a372c0fd0cc9) (w 0x1c3008109040a 0xb7a377c011001a 0x3431b88830306 0x83433d46f18222)))) (q (q (q (w 0x11d416482550dfb 0x4427686f10c0a 0x1a1c172800d000e 0x1c1e1d086ef0212) (w 0x454087816d0d75 0x1aee1d086f082db 0x42434382090cfd 0x4405287ae8de3)) (q (w 0x92431a4709800e 0x4428c85bb0e12 0x1c260ee800d000e 0x4d412b89fd10e1) (w 0x125c30285a712ee 0x44276816d08fe 0x290238bc00d000e 0xeac4bb86b104ae))) (q (q (w 0x213416188830c0a 0x34003801109da 0x1c5c37e81730222 0x166c2c1880b0e12) (w 0x10c42f185d90bba 0x1bbc084868706ae 0x4400387070be2 0x1812088c6f1001a)) (q (w 0x1ac431b84ab066e 0x4427687c70a6e 0x1c5a19bc00d000e 0x1c942da859b0b06) (w 0xdf402883970552 0x125c2dd85a70782 0xcdc356816d07ca 0x424343835709da)))))))) (q (q (q (q (q (q (q (w 0x1c38385f10dde 0x1bc219bc00d0022 0x1ebc2dd43ab8c6a 0x92400a80a507ce) (w 0x42434383370756 0x4400387070be2 0x44437881dd001a 0x113c41482c08223)) (q (w 0x43c003847308ca 0x44419bc2e5022a 0x4400387070be2 0x92434a4111801a) (w 0x19fc49081ea8757 0x32449d890c87cf 0x442f783c10766 0x17c42dac37d001a))) (q (q (w 0xb9400680070022 0x1bbc0f681090d0e 0x13b40b6811107de 0x125c23886048bbb) (w 0x1c00885dd08fe 0x5b423986ef001a 0xc4c295447189da 0xdf40bc84870a6a)) (q (w 0x17c431b82e50bbb 0x13b423886b107ea 0xfbc00680070022 0x13b431b44718222) (w 0x1a742d9884c8bc7 0xecc24b82c30b4e 0x181426583c11052 0xfd42f8837d0bc6)))) (q (q (q (w 0x3400380110d62 0x178e08883ef0dde 0x1aec32c82731481 0x5cc326869707ee) (w 0xb9427684710bc6 0x11c608881090d0e 0x1ac22f1c0510df9 0x19621fdc3f907f6)) (q (w 0xfc41f986b111aa 0x4242f1868687e7 0x1ec05480ce8bc7 0x202c09d82f5053a) (w 0x17cc2fb856f0fe6 0x12fc18c84f30bfe 0x45408784510956 0x1bbc1ab86a30d12))) (q (q (w 0xcdc2f184710d26 0x1c1c2f883fb07e6 0x4440068011000e 0x5203dc1090d0e) (w 0x1c941d585ad12f2 0x1a4c17282a90582 0x42434385e308e2 0x1c38385f1066e)) (q (w 0xbd209dc00d0022 0x17dc184880b0556 0x1a8c34484f300f6 0x178c238869306ae) (w 0x17c41fd83f3066e 0x12ac08486870e0e 0x44422884bf0632 0x4ec227847f0c0a))))) (q (q (q (q (w 0x1c0088115021e 0x11c434986a7001a 0x44624a816c80f7 0x1a4c01589c30be1) (w 0x3400380110856 0x44424a8115021e 0x1ec34784ed022b 0x97452086b080f7)) (q (w 0x16f209dc17304ae 0x102c29541738212 0xdf429a81790bba 0x81420985b482f3) (w 0x22740cc42f59052 0x17c410482f502f2 0x11d410685a704ea 0x26dc10286050c02))) (q (q (w 0x1ec34d838b0796 0x1c27681150b72 0x173a08ac011001a 0x4400680070412) (w 0x1a6a08ac1150d26 0x1b220ccc07b13fe 0x1ec34d89b7079e 0x149449541998332)) (q (w 0x8c411983e685eb 0x43c00681130452 0x263407d86648227 0x1c00883cb0b7a) (w 0x1a6c3278115001a 0x40400a423380f6 0xffc250848a802b 0x150412c825f066a)))) (q (q (q (w 0x1a5c26583150592 0x44c11981790d62 0x125c2d381b30c9e 0x4440b685b908e6) (w 0x1a6c34484ed0d5a 0x181408a85bd00f6 0x3400380110332 0xae419d81c68223)) (q (w 0x44e1e5820312de 0x5b615b81e70481 0x27a201ec03d0871 0x1ec34d81798796) (w 0x8cc089820e8467 0x1a6c088811502da 0x173c349411380f6 0x3400880070226))) (q (q (w 0x12ac265884482db 0x1f1c29b86b10f46 0x14742398605049e 0xf1410186010276) (w 0x44c349802b0be2 0x169c0d984ed0332 0x1a6c088816d0416 0x4408a85bd00f6)) (q (w 0x16f400a800d000e 0x340038011022a 0x1aac44e80ba802b 0x286416f407b877a) (w 0x4461e283b28177 0xa8c07d8665082a 0x2052089c015054a 0xc4418b81130212)))))) (q (q (q (q (q (w 0x16ea089c015061a 0x4ee2df81158a2a 0x20b6c5190b75 0x13a2000c08b0126) (w 0x66623684690342 0x6620d0c3c10735 0xa9c276823388fe 0x14e400a83110546)) (q (w 0x44c10488dc8613 0x5418b830d0622 0xc241ea8604862b 0x4d410685a68633) (w 0xc641dd80a703e6 0x237415282a30f3e 0xc4418486050226 0x180400a830d062e))) (q (q (w 0x44c10688dc8633 0x5418683170622 0xe6e2cd885e866f 0x29c1db83c102d9) (w 0x1444ef416d83e6 0xf042dc85bb07ab 0xeec30180a7078e 0xe6a1ddc2a50546)) (q (w 0x4d40b683bb07de 0xc642b483370b4e 0x181415282a30c02 0x5418a860b0612) (w 0xc4408988dd040a 0x5b600a830d062e 0x14fa184c20511b9 0x8cc30243158d16)))) (q (q (q (w 0xc6640985a68467 0x324494851b076d 0x152c2a4842709ce 0x8140ed817504d6) (w 0x13b42898209041a 0x237415282a3054e 0xc3418b83110226 0x3260b685d7002a)) (q (w 0x1bfa089c4270dc9 0x13b408983b30a36 0xa9415182a1054e 0x32428f8015061a) (w 0x442064c16d0bae 0x32440a41138826 0xc4415282a30226 0x175c00a830d062e))) (q (q (w 0x11fc49440c982da 0x13b424a86fe82db 0xc5c4c182a1054e 0x14b400a830d0622) (w 0xcde1e6839684d7 0xa8413585bf0b2a 0xc5c4c180c9054a 0x9ae00a830d0622)) (q (w 0x11d423d83190c09 0xc6613580150542 0x1b5a1ddc4970dfd 0x5b213ac5a704ea) (w 0xa9c13a86050406 0x9ac10583190546 0xc3418880c91212 0x173c0b6c015062e))))) (q (q (q (q (w 0x6360c5818c84eb 0xa9c276852d0775 0xc6600a830d0542 0x290428f817500f9) (w 0x26144f782570bae 0x18044b485d10b36 0x13b410682070b7a 0xb2415282a1054e)) (q (w 0xc642df803b0c0a 0x9ac0b682750b76 0xc3418880c91212 0x16fa03ec015062e) (w 0xf2c1cb43198a2e 0x5415282a10777 0x8ca13ac2750b76 0xa9c27685d71186))) (q (q (w 0x205406489090546 0xc5c186831104ea 0x1802119c26b002a 0xb2412a81090612) (w 0x14b437f847f0c0a 0x11ec15082a709da 0x3244848275102a 0xc3403e85a704d6)) (q (w 0x9ae00a83170622 0x5d40ed820502e5 0x24ac21681b91482 0x147c338851308fe) (w 0x2054119826b0b7e 0x13b40b6807d04ea 0x32415282a1054e 0x5418b830d0622)))) (q (q (q (w 0x32620589be80fb 0x1bfa09ec5250279 0x5ce180816d8ffa 0x6e6491800900f9) (w 0x8ce1b4875b0026 0x10e419d843f081a 0xdc446f426b879e 0x1214281427586ca)) (q (w 0xc26104871c854b 0xf2c3bd830d8212 0xb6616c83da8623 0x5ac0c2818f03fd) (w 0x7fe1718750830b 0x278a186c30d0dd5 0x37c06b80b904ea 0x19dc31780a1073e))) (q (q (w 0x40407d81050caa 0xc44186877b0612 0xc363b086eb03ca 0x1dbc171847f0f05) (w 0xf2c4b7889f06fa 0x14dc1a243118d9e 0x8c09684450316 0xc460ee896f0622)) (q (w 0x1e3411881b301b1 0x11cc247871d0f1e 0x62c4b782050a6e 0x21c011812d031e) (w 0x36636781dd022e 0x3644b78447073d 0x1b3c02883110e0a 0x1c7c4ad40d98796))))))) (q (q (q (q (q (q (w 0xf240118495056a 0x3660ee80d90ea2 0xec1a2418b8b9a 0x1472118c2e30f06) (w 0xc461be8397088e 0x77418882310edd 0x33438242318d9e 0x3643bd8231019b)) (q (w 0xa0601382808463 0x1e5424a82b50e3d 0x8c43a842818502 0x332118c1dd0502) (w 0x63c4a5878305c6 0x7740118395025a 0xf043b780d90ef6 0x33636783cd0ea2))) (q (q (w 0x1bfa0c5c18b0e39 0x256423f844113e6 0xb8c10287048503 0xdfc14083118f06) (w 0xf343a886cf073a 0x25ca140c3c10ede 0x6363bd8281031a 0xa0624784b50895)) (q (w 0xdb403b81bd0471 0x7c255835b0c5e 0x1c7c22587ff0036 0x11ec3bd81170d62) (w 0x146c3a886cf0f1a 0xaec1ce87d50502 0x19541e6818d0616 0x3643bd81dd0206)))) (q (q (q (w 0xc4200dc18b019a 0x1dbc0c5801b0076 0x8c41e683c10ea2 0x1c7200dc6cf03ba) (w 0x336084801f841a 0x9d43178105003d 0xf2c21c843f081e 0x682066c0cd0ef6)) (q (w 0x8c0d040d986fa 0x6a011c37d004e 0x3363b0830d019a 0x7a0c5c16b09d1) (w 0x33433b801b01f6 0xee200dc761061a 0x243a00fc343068e 0x204449440cd80a2))) (q (q (w 0x26e1c0809a831b 0x37606e821901c9 0x18fa0d0c31d055d 0x110430441bd8816) (w 0x8c620f80b88433 0x2692157c5c71479 0x11040fd430d878e 0xc464bb878083f7)) (q (w 0x151c0fe84611155 0x153218bc4130a96 0x22d4089893b03fa 0x28bc18b850913ba) (w 0x24ea18bc413078a 0x44c0fe854d092a 0xf1428489dd116a 0x7c51a41138826))))) (q (q (q (q (w 0x152c2a3827d03fa 0x104c1e283170226 0x12f41b5401f938e 0x7f610687c08227) (w 0x1e640b288a10751 0x22341994165816a 0x20ec0b285ab0be6 0x7f435981090da6)) (q (w 0x13241ab847f0882 0xd943e6416592b2 0xc4c17a427d86e2 0x55c09a86e085eb) (w 0xc7624e89f6862f 0xb8c3598497052d 0xec08686e10db2 0x107422b43458dd2))) (q (q (w 0xf04374872d144a 0x7c51b436986fa 0xda451086d3041e 0x1ba4414867f092e) (w 0x1b643e1879486d3 0x1acc3e682e307ae 0x2884106872d144a 0x1ef425f83450da6)) (q (w 0x1b841c585390cfe 0x1ba41b486dd0076 0x108425c86de868b 0x1cb451287cd081a) (w 0x1ef41b184bf04ee 0x14e433f83450da2 0x14e43de42778dd2 0x1ccc07f865c868b)))) (q (q (q (w 0x203451081a30da6 0x12fc26086170e5a 0x1ba413b84bb0cfe 0x125c10740ff868a) (w 0x27c44e3801f1442 0x12ec33f80ff0dbe 0x25f200fc6e904ee 0x1edc3d140ff878e)) (q (w 0xe2c07f84ba84ef 0xa5a1a2c6d90dd2 0xd1436d86d9092a 0x3fc36c42978da6) (w 0x4d41cd81f286d3 0xdac4ec86e686d7 0x1bac17f86df07ea 0xb9c37087c3003e))) (q (q (w 0x1acc36c83450db6 0x20ec1b486dd016a 0x1eec32e42e7852e 0x20ec1b486dd05ce) (w 0xa5e00f86eb052e 0x12741a2896f0db5 0x1b4a173c6d9052e 0x1bac17fc20d02e2)) (q (w 0x1b8410386d1003e 0x1ba41b486dd0076 0xa5e17386df052e 0x1bac461829f0dcd) (w 0xb9e14b86e9003e 0x1ba4173803b0dc1 0x1b4417f86e085cf 0x1ba417382070076)))))) (q (q (q (q (q (w 0x2792173c01f0dd6 0x2fc30142ff86e6 0x2921a2c8190186 0x2243ef40a58006) (w 0x22637481090da6 0x20fc24f85fd11c1 0xb0c111884b02d6 0x11fc414820505da)) (q (w 0xd5c4ac84c90882 0x14404486e708f6 0xb9400f81090da6 0xb9c36e81fd0d66) (w 0x20ea044c6e9052e 0xbb614c81a906aa 0x1b4430681350cad 0x9b612b826d0a7a))) (q (q (w 0x6a42c185ff09dd 0x1974136829905da 0xabc373872101fa 0x11e400f86eb0cfe) (w 0x1f7c12480890dc2 0x1acc14b86e900a2 0x110c4cb408983fa 0xdf41cb81a99052)) (q (w 0x1b7437480890782 0x2263e087df05ce 0x10e20dbc1b712b9 0xf437341fd87de) (w 0x1b7425d83cb0562 0x1ba414b801f0dd6 0x197200fc0890dbe 0x22a420a809701ee)))) (q (q (q (w 0xa3444e87cd0872 0x1b7c00f83c50dd2 0x7c1e2833b0112 0x197201ec0890dbe) (w 0x1b4c07d8439082a 0x1b7c00f83c5007a 0x27fc36e401f8112 0x1b7c00f86e10076)) (q (w 0x10f200fc6e90112 0x41430d403d869a 0x9b64db87208113 0x17fc2c189b7062d) (w 0x26dc170429789ee 0x9f41c180c90222 0x6d430d85c5087a 0x11ec02882e5052e))) (q (q (w 0x834359883b04da 0x10e2136c6e7007a 0x26dc37042978826 0x99c32e42af85c6) (w 0x9b41f784150566 0x81436c86d1026a 0x11dc27683c51462 0x1972136c6b30dc2)) (q (w 0xace12b827310d6 0x223a14bc3c5052d 0xf14106851d04da 0xb9e51886d884db) (w 0x1b84359883b05c6 0x9b6106826d0dba 0x25aa110c0c50441 0x128c176c5d90f6e))))) (q (q (q (q (w 0x21342d9845e862f 0x594370435588f2 0x1b620b2c47b05c6 0x1acc36d8165021a) (w 0x186a0b2c83b041a 0xa640e28369820e 0x1b8427082390e66 0x153408686d905c6)) (q (w 0xfbc1fb865d04e6 0x1acc33f86db02ca 0x59641d86dd041a 0xa620e2c8a700d1) (w 0x145400f436d8472 0x3920b2c16506e7 0xe06275818f13ea 0x4a416083230875))) (q (q (w 0x15141c0844d1296 0x28c400f852d04e2 0x26dc1e5844108fe 0x4a633f84e10472) (w 0x384041c0830449 0x28ec275818902fa 0x138411c81290532 0x11fc22083cb03f6)) (q (w 0x1b6417186e1136e 0x7c296867f1462 0x1acc41d86dd0a72 0x13b40b286df041a) (w 0xf3c1ba843e8253 0x141c45c82a482cb 0x21e42698289136a 0x59436c82e30dc2)))) (q (q (q (w 0x1acc41d86dd0cfe 0x62609486e7041a 0xdb2138c37706d1 0x186c2a481cd09b6) (w 0x17442cd81070566 0x2d433f838d074a 0x6241f686e10dbe 0x20ec36e81290dce)) (q (w 0x20b2144c20d0d66 0x140c3e684db0226 0x149c29281bf0282 0x126413882890cfe) (w 0xfb437082e30db2 0x4a437381890dbe 0x1b74106883b0d66 0x12e421382448227))) (q (q (w 0x44c14b86df0cfe 0x152c21384b88253 0x41c30d87350a4e 0x44c14b86df0cfe) (w 0xa5c04e4141852a 0x11dc1a5409d8226 0x207427080a70dc2 0xa6441d84c90472)) (q (w 0x197413984270a9a 0x4a4373867f013a 0x2760cb81410226 0x44e14b86df0fbe) (w 0x129a094c253003d 0x4a404e86390796 0x44c15786dc8283 0x834359883b0282))))))))) (q (q (q (q (q (q (q (q (w 0x18e408186df05ce 0x20044e9409d813a 0x7341bb85030992 0x1b9c24c81070c36) (w 0x26b4370813506d6 0x1bac1fa820d0d66 0x44e41d80b5013a 0x20ec08982af0db1)) (q (w 0x116a089c20d0d66 0x1c8409a814188ee 0x179436c82ef0dc2 0x25ac218860d06ae) (w 0x8144ec86e705da 0x1bac41d820d0d66 0x62608986dd013a 0x19740cbc4250461))) (q (q (w 0x1b820dfc135103e 0x5344e081bf138a 0xe5c4b880990c16 0x1b6c31c837d0f5e) (w 0x53600f83e507d6 0x94c01182bf0431 0xff432e83ef068a 0x20ec0a681890cfe)) (q (w 0x83435981130dba 0x8e00f809d0dd6 0x1b6a0dfc9550a79 0x209428a80a70bde) (w 0x1b9c3908477003e 0x8c370813513b2 0x1b740a6818907de 0x83441d86b30226)))) (q (q (q (w 0x1f0a011c09d0dd6 0x135c4ac41138a2a 0x95c14c8239029b 0x186c31c81cd062a) (w 0xb8c37081070206 0x1b741fa883b016a 0x274375867f0782 0x62610686b30046)) (q (w 0x94a06bc0d701e1 0x7c089801f0312 0xfd442b40f18046 0x44e36c83c70dba) (w 0x12840c4c1af09f1 0x98c132810b0be6 0xfa41f08315070e 0xfd418b80b5059e))) (q (q (w 0xdcc36d83c10dba 0x44c1ab847b00a2 0x1b54106883b0d66 0x7c04e86eb0dc6) (w 0x8e07886e70046 0x2ea078c47b0311 0x1104201846b0082 0xbf205dca3108fe)) (q (w 0x106234846b0082 0x1b7c13683730095 0x8e04e86eb0046 0xb7a025c40b08ad) (w 0x1e5a017c5d3005e 0x27619e83390f4a 0xeca089c0230f81 0x121a0c4c3c106fa))))) (q (q (q (q (w 0xdea118c3130816 0xdfc187831309b2 0x1eb421c424589da 0x9141e5830f01f6) (w 0x104c49642458db6 0x99623e82d884a7 0x9b61fc834f0861 0x9c6220848311dd)) (q (w 0x27042f780790545 0x2c05240798312 0xbcc0d082f0814b 0x25c403c87ae8313) (w 0x259a03cc37d0782 0x68c27441a184ba 0x110424181208513 0xa5604686468243))) (q (q (w 0x144416184a511f5 0xa9606283b50772 0x43c00a86410d51 0x113c41982a0855f) (w 0xafe03e85e08567 0x1aa2159c2b30256 0xe0c2ef42d9802a 0xbb60f2853685cf)) (q (w 0x18c2177c1010ca5 0x3a179c10101f6 0x1b0209ec4df027a 0x231217ec6bf0056) (w 0x6c644481570362 0x130c189c0b90895 0xce628b876c862f 0x1e2a19ec5170e9d)))) (q (q (q (w 0x273410c434b8a2a 0x11fc22080b90626 0xcb4195894a869f 0x88c0ba852a8657) (w 0x7ee23f81fa865b 0x5600a84910d51 0xb62117c22f05b1 0x120c1d143698d22)) (q (w 0x88620a822086db 0x3221b9c47d07b5 0x108c04e40c98706 0xdde1b285c0813b) (w 0x57a1afc47906bd 0x11e4066415f88ea 0xdee23a87ca819b 0x376275819101b9))) (q (q (w 0x22920c8c4130641 0xdca1c0c4b31196 0x1104140800f05b6 0xdce1e5898c85b7) (w 0x10e21c1c48f138d 0x22741bb438d882a 0x3ec3894377887e 0x148420789990cde)) (q (w 0xf2c19d84390f92 0x279c3b2802b0eae 0x1d9401587570796 0xac3ab83cb087e) (w 0x279c21f43958eca 0x1a7c03c84110f92 0xe6e1ca83c5113a 0x15d421a85a50221)))))) (q (q (q (q (q (w 0x542088c7c90822 0x5461cd8757049e 0x142425f83c50221 0x22740a885330a6e) (w 0x19d2088c395078a 0x27bc471876d082a 0x16642ad896082a3 0x19d20a8c151016a)) (q (w 0xe6e20a839581f6 0x21c21cec499138d 0x1e2c45f8781026a 0xe7e1e28383136e) (w 0x1d3a04ec09d0879 0x9742c243a39462 0xe6c3568078874b 0x1f9c366820d0e36))) (q (q (w 0xe6e366820b0dd2 0x5441d9c3cb0871 0x81c381839b0eda 0x1f9c366820d0e36) (w 0x546366820b0dd2 0xf26366820b0aa1 0xdcc33a81fd1351 0x1d3c24687810592)) (q (w 0x1d7c1e5831d12de 0x1c6c0a8878f0792 0x1c0c1cd876d041a 0x19d20a8c6cd040e) (w 0x7f61f7841b0f66 0x3a4114872f00e5 0xdc402d884101ca 0x4043c3862d0ca6)))) (q (q (q (w 0x103c20c8087020a 0x16842b486750b92 0x1e3c12e899501f6 0x10ec074c15103fa) (w 0xdc4082862c83fb 0xc52241fd83fa 0x1bfc15482c10f36 0x1840a4806a863b)) (q (w 0x18b4494818d1106 0x156c4b481050586 0x11fc220828d03da 0x1842cc81f080c3) (w 0x19d405a825d0a72 0x53c171878101f6 0x20b2030c0e902a2 0x11ec18e406b89c2))) (q (q (w 0x11fc017878b03fa 0x1443c081830882 0xe840a8814f05c6 0x1843c782e503da) (w 0x4d40d0402f8716 0x7c63c081a188ee 0x7e41cc837f0f11 0x7a41b741f98796)) (q (w 0x7b4146820f03f2 0x1843a78151029e 0xbba0f8c15103e2 0x83c0f8876d0ace) (w 0x5440a781ed051a 0xe74118878683e3 0x1e2c4da89871136 0x1841d141f98796))))) (q (q (q (q (w 0x1860f881f90eda 0x26943c082e30e9d 0x3a421c41f1936a 0x1e3c14b876d0796) (w 0x9ac3a740e980c2 0xa5c3b681f101d2 0xf2c0a880610f1e 0x3a60c6853080c3)) (q (w 0x1d3c01783830ed9 0x1e2c030875f1462 0x864095820e83e3 0x4d44b341f9868a) (w 0xbc415481f90f02 0x19d420a83b90586 0x53c35680a7015a 0xf14028828d03da))) (q (q (w 0x5440f8847b04ba 0x1db414b878f107e 0x1d7c518874f005e 0x164c0fa41fd80c2) (w 0x96c441426b90e2 0x4bc09a878103f2 0x3ec33a841504d6 0x7c40d9847b03fa)) (q (w 0x7b40a786ad107e 0x9741e28051051a 0xbc3b682970f1e 0x1843af8a310e9e) (w 0x27fc3b641f182a2 0x1d7c518874f005e 0x7c42cc831100c2 0x1db414b878f04ba)))) (q (q (q (w 0x1d7c518874f005e 0x19d2017c15100c2 0x11ba030c0ad071a 0xe7c3af85c50462) (w 0x16642bf856d07aa 0x1ba403081f30b2e 0xb8c3b683c50412 0x1154017871b05ca)) (q (w 0x1861d18151026a 0x18603089b70f01 0x1d7c28c8209003d 0xbc38d80610796) (w 0x7e101801e805f 0x1d7c28c802f0e06 0xd3444b40618796 0x15041f7843702be))) (q (q (w 0x11ec4db87810996 0x54403085530366 0x2b601787030e9e 0x2b605683730f1d) (w 0xe520f8c3270311 0xbc3818553015a 0x1db41108394815b 0xbc3818553015a)) (q (w 0x1d7c28c801e815b 0x2b60178703015a 0x18405689d90f15 0x2b623b88b680c3) (w 0xbbc1dd898b0e3d 0x7740a8814f056a 0x125401787030aa6 0x7c3f38061079e))))))) (q (q (q (q (q (q (w 0x256a00fc02f0e06 0x4243bc402f86fe 0x219c38d4061803e 0xc448415180c2) (w 0x11040cc89290616 0x7f616f892883f3 0x88605a83f506d5 0x152a0e2c4d30389)) (q (w 0x542118c5250842 0x91413e426b8a2a 0x1b4c1c583cb086e 0xdc421f42458046) (w 0xbbe1e588f104fb 0xbbc01184590da5 0x22601186d30112 0x22408282450c35))) (q (q (w 0x862011c0230da6 0x4bc08b888304b6 0x202c2be815702c6 0x8c094408980a2) (w 0x55e16181988047 0x123c28e83cb0251 0x1b7a011c0230dce 0x17da011c0230226)) (q (w 0x132430f81138112 0x11ec0d9835712b2 0x3c625780f08253 0x19aa113c529044d) (w 0x91612b827310d6 0x242212dc5170045 0x2512177c40d082e 0xb12188c44108fa)))) (q (q (q (w 0x98c10942c58832 0xc76015826a8427 0x5443af43278eba 0xdae1048022868b) (w 0x1d721cac41d05e9 0xe6e4be83cd0a32 0x26604f8099057d 0xe6e1b5839b0e99)) (q (w 0x1f5a1cec5170689 0x4fc03f888113b6 0x1914124839c827f 0x41c311439f8206) (w 0xc5412b89110747 0x1d4c1cf83f5016a 0x1d8409f839c873f 0x146434986f5073e))) (q (q (w 0xdac1cd81c9040a 0xdaa09fc39b061a 0x13ec51d439f8a2e 0xf2626981fa8777) (w 0x1d021eac48f0485 0x8341ea43d78a32 0xe6c09f839f0e9e 0xf6e28c836a827f)) (q (w 0x7a1f2c5190ea9 0xac4fd43e78a2e 0xf341f5c7630eaa 0x4fc0b289d9078e) (w 0xf5419e413f8736 0xdac1cd813f041a 0x59628c86be827f 0x8a19ec5150ea9))))) (q (q (q (q (w 0xaec263416182c2 0x11fc2208219089a 0xf56105825a8737 0x1bd21f9c12d0735) (w 0x44c2bb43f79402 0x82c09486b48227 0x1bdc01d822b0e02 0x1bb21fcc9b70782)) (q (w 0x1bdc01d83f90412 0xb9a1fcc9b70782 0x88c3be817503b6 0x140018929106e) (w 0xfee30384411126 0x12fc274816b093d 0xfee22083fb0616 0xfea1fec6830a75))) (q (q (w 0x83410483fd008a 0x11fc2208069085e 0x1164db86f307f2 0x48609084890f4d) (w 0x1bd41fdc5190045 0x1c021fcc6f307f2 0x1ad414f86ed0252 0x1bcc02283f90416)) (q (w 0xf341e38606808b 0xf2c1e2860687f3 0x26dc1fc80450df2 0xf2c37a8a01008b) (w 0x140a1fcc9b70df2 0x4ac24f40418082 0x1bfc26382c1089a 0x5ac0a482df0616)))) (q (q (q (w 0x1104282846b08d2 0x11602281608293 0x114104843307f1 0x11ec4468724808b) (w 0x110403484c906ae 0x80c12d406988fe 0xb7e01d883882c3 0xfe6386820307f5)) (q (w 0x80c01d825b0e35 0x149418b88dc84b7 0x17e40344317905a 0x1834307880b00d3) (w 0x1a62d8806887f7 0x20a408483f90089 0x11fc022825b0e1e 0x814022425b8212))) (q (q (w 0xf1444e425b84b6 0xff607d866c87f3 0xf9215ec2bd0011 0x8c4db83c50782) (w 0x107e022825b0406 0x1c32210c5150d7d 0x7c3bc44258a2a 0x11412d81610857)) (q (w 0x1d8c1e5883882c3 0x10ce0158762885b 0x26dc0b0803b0859 0x96c1018023083e) (w 0x145c2154045808a 0x96e1b887d882c3 0x107e322802b0c8d 0x272a216c31d0edd)))))) (q (q (q (q (q (w 0x88c27489290616 0x27fc21644438882 0x1dec094878c888b 0x8f451e8466888f) (w 0xe2c358844709ae 0x146401181fb0ea2 0x14640118309088a 0x111e10580228613)) (q (w 0xc2436784518a32 0x3fc222877b03a2 0x6c1b741d1885a 0x12a2184c1d10ec2) (w 0x10fa1b7c045029e 0xdfc082862f04ea 0x7443b083cb0732 0x9d4050879c84eb))) (q (q (w 0x7443b080eb0e3a 0x114c367427586de 0x3ac0e8876104ea 0x744272876081d7) (w 0x13cc2d7806e84eb 0x7ec22684c90956 0x74400d844108fe 0xc243a8835708f6)) (q (w 0xaa43c682750ef6 0x9d410686ce84eb 0x85c14c427581d6 0x5f42948513043a) (w 0x12dc4f983bb029a 0x11040fd844d0576 0x1474106877b0722 0x9d4242820912de)))) (q (q (q (w 0x7443b0801b0d62 0xf041cb40eb81d6 0x3ac10c41fb86fa 0x153a00dc1d10036) (w 0x85c07040eb93a2 0x5f41c980d50a26 0x204c195818f01ba 0x2e446e83130432)) (q (w 0xf240c189b3062e 0x123422a822f0882 0x82c01d801b074e 0xf4407e815d0cc2) (w 0x1f1206ac42f0742 0x120406a82e5063a 0x137c21480ea81ab 0x17602e80e481bb))) (q (q (w 0x356106810901a9 0x1ebc175809f00f9 0xb9c10e872c80fb 0x7644b6409f883a) (w 0x66c23540e18a46 0x1d52075c76902fa 0x1454215419b8866 0x4f4187834e83a3)) (q (w 0xee104803a83b3 0x7b40c184e30885 0x83a10ec47f008a 0x118c10c427583ba) (w 0x7b44d889388533 0x19e40c542eb808a 0x694039418b893e 0x1c42184c92f09d2))))) (q (q (q (q (w 0x34c33043179446 0x34e08480fd02ba 0xd3e26a80b905b5 0xdbe32381010e1d) (w 0xe4e2e4885b0665 0x4c0dcc00f0371 0x9f444e85c5072f 0x52452488908777)) (q (w 0xaf410c41498882 0x4243a243c98256 0xc22216c70b0853 0x11043ff81b90656) (w 0xc2608486608373 0x25a2219c1e913e9 0x166c2e581f5145a 0x97433186130c1a))) (q (q (w 0x1094221c045016a 0x5f404180df06de 0xc4434084c909ae 0x11fc21988790036) (w 0x862041c0230882 0xc0f2844d10ee 0x10ac05d89b10106 0x1140f6820b053e)) (q (w 0xf4423f84410046 0x110414c4083936e 0xcb40fc40df88fe 0x49c0f1896d00d6) (w 0x524187838901be 0x82c4d8800b0d02 0x1140f6847f0882 0x206c25f82ec80d7)))) (q (q (q (w 0x138c2908594824f 0x8640f2808f0a66 0x1ac4fc81270582 0x1140f689b10006) (w 0x82c23f86810882 0x1c34015870e80d7 0xf4403580ba811f 0x1ae0418023136e)) (q (w 0x26dc1e7826b0ea9 0x26dc03583cf0336 0x26dc1e2833c80d7 0x55c17840838856) (w 0x1604185883f0f6a 0x45c09581590582 0x8c4a5844d0552 0x2ee028847f0882))) (q (q (w 0x3ec0ce819f0ac5 0x11ac28283b1075e 0x12ac27a84c90806 0x6cc04485f70176) (w 0x20c14f877708f6 0x82c3a287110d86 0x11fc03583c5078e 0x8c02281ed0882)) (q (w 0xd9c2ae406b936e 0x1104020896508d2 0x414313848503da 0x1ac1e580450e22) (w 0x13242214041936e 0x1c441f6801b0082 0x1ac1e583c10ec6 0x1ac1e58777136e)))))))) (q (q (q (q (q (q (w 0xc7c3884041936e 0x20e4db806b0796 0x58c044c28f0d5d 0x6cc23d8045016a) (w 0x205402e82d08177 0x110c00d83a709c2 0x11b423583430992 0x143c0448871025e)) (q (w 0x8a405d811703d6 0x6cc436851b0d36 0x1b0c08086490142 0xf343a287110416) (w 0xf043b180b50082 0x1ac4db83cb008a 0x37c40a40898046 0x15cc236883d0686))) (q (q (w 0x2ee050850f03c2 0x2ec0f5824b0735 0x58c4388117025e 0x6cc3a2847b09da) (w 0x2ee050820b0d86 0x39411e84e113a9 0xe9c06e881500b6 0xa4412b825d0036)) (q (w 0x189c05d857f0b46 0x19240508089020a 0x1b0c43681b30202 0x104041820b0a36) (w 0xf2c1e6869b0e22 0x26dc011804500d6 0x2142020c0230412 0x237402d80e5047e)))) (q (q (q (w 0x36c02080dd074e 0x42a035c0230142 0x128c07883e907c2 0xb3c18a85d90be6) (w 0x1ac00d83f5070e 0x11405a81ed009e 0x10bc4db83a107a2 0x41c30e871505ca)) (q (w 0xd5c02880fd0cc2 0x10408486b708f6 0x42438c847f06d6 0x20f2035c04106d6) (w 0x26c426b834f047a 0x1ac242844112b2 0x1a1c050804503da 0x112438d80fd0cc2))) (q (q (w 0xb9421783a107a2 0x1040848023136e 0x89a035c44706d6 0x5f41bf81d3044a) (w 0x26c426b834f047a 0x1a5c220831112b2 0x8c02281ed0782 0x20e2428041136e)) (q (w 0xb6c11e82250cf9 0x74c2c68265001e 0x135c011831102fa 0x10bc4db83d112b2) (w 0x22622082e50082 0x1424451881f0611 0xb74441812f0112 0x74c11e804506d6))))) (q (q (q (q (w 0x26dc035808307a2 0xc440be82e5085e 0x1044ac84d70046 0xa8c11280848113) (w 0x22449483ad0762 0x5f40e9858d0792 0x1104242804503da 0xf4413280230622)) (q (w 0x10bc4db806b0106 0x1044ac84d705ca 0x11941608218810b 0x12140428007021e) (w 0x20e172806b0106 0x44a042c1090081 0x1044ac84c908f6 0x6e441b80e88113))) (q (q (w 0x22cc04481b50c3a 0x132446c866103aa 0x110423f895907f6 0x21435b871900a2) (w 0x26dc011844907a2 0x1140f682e5085e 0x226020836b0a72 0x1c6c38783c10849)) (q (w 0x4241b580bb936e 0xf0421040dd8082 0x20c04480dc81d3 0x1fc4366408380d6) (w 0x1b041e086bf0a2a 0xd2a044c9b70046 0x1dac1e0875d0f8e 0x2564270823d0252)))) (q (q (q (w 0x1044db80230112 0x20c00d822f00d6 0xdac03580bb08aa 0x1044ac84e11346) (w 0x1154041801b045e 0x1ac24281c480d7 0x111c02080830036 0x20e4ac804080d7)) (q (w 0x1f6c1d3805d072d 0xcac071408985b2 0xa0c0e9821f027a 0xf0405082eb0112) (w 0xb944db804503da 0x68c11e844706d6 0x137c22082d90046 0x281a044c08300d6))) (q (q (w 0x224042870d0642 0x1ac16c836b0a8a 0x63407640858106 0x88c10f8349068e) (w 0x21414382850512 0x1ac04181a30882 0x1140f6836b088e 0x2161f6808388fe)) (q (w 0x163446e867d0501 0xa1411e81d3043e 0x11044ac826509ae 0x42434381f70e1e) (w 0x7b412b80410046 0x20c042801b008a 0xdac0ae836b00d6 0xdac0ae406b8082)))))) (q (q (q (q (w 0x145408487c48107 0x824020806b136e 0x82438540858046 0xf043a140898046) (w 0xf1c36040bb879a 0xf1c3a940dd8d7a 0x10b205dc0bb0e82 0x1ac020842f06d6)) (q (w 0x20ba071c9b7078e 0xac01180e30412 0x104042838b068a 0x3b61e6874e81c7) (w 0xec3e240f18ebe 0x38c05d80f10212 0x2140358041136e 0x10607683448077))) (q (q (w 0x77401485190175 0x95c4f0406b8076 0x238c0f781f30cd6 0xc8425f82ee810b) (w 0xb7a071c6970f6a 0x252a076c03b03ba 0x3c623f8441126e 0x220c0ad8a2b0295)) (q (w 0x1140f6834309c6 0x7f2087c03b03ba 0x44e220800306da 0x1f1c25f82170279) (w 0x233c0be84e90f6a 0x25b2093c47f0882 0xc4a095c37f0a42 0x5d40ed812b0af6)))) (q (q (q (w 0x56c48a800b024e 0x233c0878113025a 0xa434b804503da 0x11fc220803b03ba) (w 0x8ac4ac806b05ca 0xa407683cb0ec6 0x1b02087c03b03ba 0x165c0a185b100de)) (q (w 0x89407080850542 0x6c441817d025e 0xd1c1a1834909c6 0x256434b80450306) (w 0x1ac115876b06ae 0x77401483cb0ec6 0x11fc43488330076 0x8641c882a90882))) (q (q (w 0x14ca037c0ed021e 0x2c38781db0476 0x7b436081fd0252 0xec0ee8029008a) (w 0x21623f844105ca 0x5d410b87c709d1 0x1da450580ea8227 0x148409580850226)) (q (w 0x37c434806f1212 0x2564115876b021e 0x11fc07683cb0ec6 0x77401486970882) (w 0xa603582e50076 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1824004582758588422),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,14295834787),(13,17047543934),(15,16913277052),(16,936857034120347781),(17,1474612),(20,139103724839126),(21,16979255381),(22,11363433064927097757716),(23,123709756711113),(24,108202919607636518030991401),(26,126455716831369),(28,123709756735647),(29,1892404),(30,123709958062161),(32,138553028739144),(34,1892406),(37,68010305574075496845164750),(39,1491011),(46,923341289315082388),(47,116557896908865),(48,16912449601),(51,8301967182757513912470),(52,128456891238776492731473928),(53,139103724838984),(54,2695479),(60,122060220833954),(61,15101255893),(62,7969961830870936502385),(63,9408979020801700765858),(64,100067639189659),(65,10469777460),(68,109955995140148),(71,1139528367697559616),(75,1139514613868953628),(76,1080981019094589574),(77,972894630655205523),(78,9408852909568317645007),(79,9408979012557108601019),(81,7859209291242790887558),(82,98966516703367),(85,1044952224960872520),(86,111225861386506744732450857),(89,1080990367828746281),(91,549700692145365843257385468049),(92,119861063303365),(93,119302783664200),(100,1013430327178879111),(101,9335137974920974426269),(102,10920936402533539455012),(105,105563519344737),(106,1040424431111643223),(107,8191340761509711290510),(108,118211795779732),(110,977373483888082984),(111,15503827108),(112,1139537713412137107),(113,1148557008301637718),(115,120411020501140),(116,977399327914696744),(119,120411020501188),(120,1062976519881195720),(121,1148557007093506210),(124,12886196368),(127,1761481),(133,2576128490155799620174094440783916),(134,1745097),(136,1139537164662710374),(138,954843394345042045),(140,1139548710609158340),(142,421971238626495623837783361260723659489286),(143,1148555357825917087),(144,1139543212379414690),(150,810742502202318980),(152,1396185707164590121),(156,262463237744594295481530769412),(157,1135023664128901252),(159,12952928328),(160,13208377724013983899686),(163,123158255108150),(166,132506654728289),(168,16912449621),(174,12886179937),(175,15237582624166085582921),(176,16912220213),(178,116559507267624),(180,1769972931565568044),(182,9298240004618700071108),(184,4685936918815998222391),(185,623994323909315718777404965060),(187,584376010710766555387598897320),(188,15101239465),(189,12618144956902162350135),(190,102266259734690),(194,9372031484513433788581),(195,8855301950424768430248),(196,812186592599899355134134648836),(197,5152358509229428320237957070356648),(200,1148557008301645986),(201,38386973832968079396904980),(202,1139543209761308724),(203,1004420928699408543),(204,76775645027646455489872070),(208,4685981958109330333737),(212,9335020892328128159901),(216,732933046185684400274856550438),(219,38387564200843729930035217),(222,1013430327178879126),(223,4685968447862754230310),(224,92369446510632),(226,9408924972660920139873),(227,9335034404777351561396),(228,16174981321),(231,1387199398966370324),(232,16912220245),(235,139104395894953),(236,347127729631527538818538724415571527524484),(237,837769598330101906),(248,54500457405776322641773450942004379652),(251,572010484828979255),(253,14430150852),(255,76774168810668620150923305),(264,1396149423549374502),(265,15385156547615750807578),(266,1139548157497426082),(270,5132043913184570672403687035797672),(272,38387564200849228427616297),(280,140202430939295),(281,8855450585157538005193),(284,869298643609600157),(288,139103322153148),(289,1139543212446720168),(290,6288178391236706028203118634131497),(291,139104395731117),(294,1540287703248609299),(297,77078356133924276428005582),(298,3837386685926659776553),(301,68010121075104611535298600),(308,869299742987010207),(310,12987079838376689000521),(312,127008022798471),(314,105565331456053),(315,1860056472676524094),(316,572004986129932319),(318,123709555318929),(324,1144046262788145343),(325,4827783005190447967763901656973446),(330,963856087936049173),(331,17114603735),(333,810733704968315012),(334,262470492295739760873408970758),(335,16980517032),(336,887298196832829572),(338,59487456041162079727955041471888687207),(339,124804368744580),(342,851279296895164548),(343,16980435107),(344,16175079637),(345,594281344893407867997734977670),(347,139103322153108),(348,1139538813527982293),(350,119860593467525),(351,131951194325124),(354,123708950962321),(357,1080990367829262441),(361,131954348261430),(362,954875284611965093),(363,8855473093258928529472),(364,1966243),(368,1035941177416278150),(369,463918595274367017),(371,1139534965237276850),(372,68010121075103512023670824),(377,10604478529),(378,1148549861811667163),(379,103370537031341646814044200),(380,1013428677844271263),(381,126454307012705),(382,1139528367697362984),(383,9335137996364336988305),(385,7379269648765816537155),(386,100066027905078),(390,16174997705),(394,572008833883758614),(395,123158188490848),(396,1134987379439861813),(398,712789),(400,140204712902818),(402,1139543208554152093),(403,131955623329879),(409,12101532530700077006889),(410,38387564205347329960124464),(411,117112082866372),(412,138552827101237),(413,15101264079),(414,123159530414176),(415,8302007724501015715990),(418,16913170556),(424,123157584019520),(426,279807698139001512914401435686),(428,111225344864159680946511889),(429,34156139369260885760835601),(431,12101528030948740333609),(432,9334921800491338055825),(433,17114833069),(436,16980148387),(437,1581108),(441,140202833780895),(443,1013428677843755092),(444,13577312605488242360365),(445,34155954825249611298553864),(448,1139543210030760100),(449,16175079639),(454,123709555400863),(457,257517825259743567316980670484),(458,1148549861811642583),(459,131956026753228),(462,16913170485),(463,1581181),(465,116557897015380),(466,38387195193896964582727702),(469,1139523418888609949),(473,15101313237),(477,1080987620124319889),(479,14430150857),(490,1384573),(491,116561654906933),(492,9371765736939972976680),(493,1581141),(494,9335052420825128099997),(498,123159530176565),(499,16913276981),(501,123159665344608),(505,623994323872363664041674342532),(507,138552693669942),(508,15101288663),(510,123155906297921),(514,1013429777355940046),(527,1139528367697264668),(528,116559507857448),(530,116561118470208),(532,123158724673601),(533,16912449632),(547,1384500),(548,139102516584605),(552,1384533),(558,9335137996365679403184),(591,8707908162161353261224),(598,138549739823144),(600,37480722203628425615786028),(610,1724931989905834064),(614,111225344837137533896097839),(615,1540300898059345975),(616,123157516656694),(628,1144046262788145326),(631,111225344864155832655675433),(632,569517707998579934007720591494),(638,9334921788392548868136),(639,572008835561562167),(640,13614165527149926465544),(642,71939646596776408078729384),(663,9335115469570778382486),(672,4685981958111276752969),(673,10604380225),(682,1787965337157812228),(683,138551350526005),(684,7342659925882862485639),(685,3514711),(687,188574767759422),(688,3837386685926659776550),(690,3547445),(691,1013428127954018461),(693,15101239503),(699,111225344864159682557190192),(702,3449129),(703,3481897),(705,3547433),(707,109961767256136),(708,1819512527466643500),(712,105562780737600),(717,3547447),(718,3252549),(724,1013429776952729733),(731,14610298737421724516418),(732,900800198816596040),(733,954843394345042004),(734,864771401797632064),(735,1134987379439861884),(737,12581147876616525348872),(738,1013428677844263057),(741,3449175),(742,139653010145345),(755,1139516821281816738),(756,3481959),(757,819742003734659205),(760,963850593599782998),(764,3481969),(765,1085491220154351823),(768,819735405523927094),(770,1035908187637710950),(771,1139528367697477686),(783,111225344864159681416273961),(793,8892348564808010104964),(828,139104395624616),(834,1396172513025007638),(838,1013431976446238865),(842,139101979844796),(844,16980476083),(848,31133049917338537555034120),(850,1035942826683719814),(853,123709488275652),(914,99136086640987943144554504),(918,140204712902846),(920,13577880060690827116592),(926,139104395632797),(933,9408979019151762096290),(948,1040433780048076967),(962,123156577132584),(963,1135026966690889852),(975,3383607),(977,1720444884228038718),(979,16980590833),(983,14430150804),(986,17114833132),(989,69824827285535),(994,977386677893398592),(995,17114833084),(1000,8560262144832222838920),(1001,1139543212446990532),(1003,140204713017532),(1004,981897982156013608),(1005,1148522919883980959),(1006,105564391350312),(1009,16980517052),(1010,262470492037476332793191841836),(1014,126458870415425),(1017,3383655),(1018,1139532766213980314),(1019,138549069316193),(1020,1337629569448730662),(1021,972894631594893460),(1025,116561117970485),(1028,9408979012004802216095),(1029,3449161),(1039,572010482681298975),(1042,4058752127205888016406),(1044,15571017941),(1045,15571099849),(1047,117660629868630),(1048,423386198426705958),(1051,8523404687681584226503),(1052,117661971955765),(1054,986391683158745236),(1066,10920940906132697063462),(1072,105563720261696),(1073,12886196321),(1080,10920981438529343397926),(1081,12618144960200697258015),(1085,1720444884228038750),(1086,3137895),(1087,1396151622304055327),(1088,140204713033918),(1089,15503769766),(1090,117653516058678),(1091,1013430327178879174),(1093,314470925933311835585707646984),(1097,5132024102214232180264296217116804),(1100,123709555318985),(1102,123709756735703),(1106,139105000104124),(1108,1139534415280054460),(1112,140204511314031),(1118,1860043277261791305),(1120,8855391997672062066729),(1121,4685981958111478079561),(1124,76470978287233507569860753),(1126,139104060211364),(1131,8892253978219175354504),(1132,14093884489946423025695),(1133,972894631594729629),(1137,170432825581599),(1141,1860047126223708198),(1142,8228216236355917185054),(1146,12101532530700077023273),(1147,108312969494662),(1151,170427993604127),(1153,8892262985418564313228),(1156,981902380337037398),(1160,1085473625820594321),(1161,210022760964190),(1164,76775645027646455489609894),(1176,1148557009375060127),(1183,1013428677307343007),(1184,569517707998579934010404946054),(1189,15839584452),(1190,139648580960353),(1192,972895731307823254),(1193,227054990180374),(1195,140204712665245),(1196,15973802081),(1199,6752310067929776644246),(1201,7969961830873688367239),(1207,15571099861),(1208,118761551708293),(1211,1396172513494884393),(1213,118761685950597),(1214,1769673),(1219,132506252411085),(1221,972894630990553221),(1224,123709354033300),(1228,139104999710877),(1232,972895731106570390),(1233,139099899183261),(1237,16174997717),(1240,4848070369274782622717381442863238),(1243,1892568),(1244,1400689310684733502),(1246,1139548156356477085),(1248,122060220833927),(1251,15571099863),(1252,1139543212446990500),(1255,13208440776058102145062),(1260,1974488),(1271,1396185709312221239),(1275,15571001545),(1277,138553498271829),(1280,138550679609398),(1282,4685909891719199383574),(1296,1148557006153965730),(1297,123155772080193),(1298,140204712779966),(1304,1843401),(1310,1139543211104600252),(1313,16980590797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xebc26087691105 0xc3c3fa80f11126 0xa41e0806b05ca 0x204288847f0882) (w 0xec0ee81db000a 0xe5a037c04503da 0x142c03780819486 0x34c07a886280df)) (q (w 0x6941d883af057e 0xa240cc820d04e2 0x1ed40c582bd09d2 0xb9c1cb84bf1296) (w 0x256401d81dd00de 0x1be014847f0882 0xa7a042c1091005 0xf92069c2af0242))) (q (q (w 0xf141e080d300de 0xe5a037c03b0052 0x141425f84e9013e 0x77402281ed093e) (w 0x5bc23f84410076 0x25641f240eb82ea 0xf1401d809f09d2 0x1bc0ba84410782)) (q (w 0x38204fc02901a6 0x252c09282a1070a 0x27c1cb84bf01be 0xa403780eb04e2) (w 0xf92037c0d3055e 0x11a410e820d010a 0x11fc22083c5106e 0xf04069806b05ca)))) (q (q (q (w 0xa4037803b03ba 0x184c2cd88e28053 0xa601489b680d7 0x102037c5190075) (w 0xec17289b70a2e 0x4fc38540418052 0x27e28b803a810b 0x1d7a069c3c1136d)) (q (w 0x145c01480d300de 0xec01483390076 0x24641a181d880df 0x5bc0ed816b1106) (w 0x774014800307e6 0x11fc4d8800b0076 0x110403783a10082 0xe5a005c04503da))) (q (q (w 0x9f421c833b081a 0x7cc034859681a7 0x53c028800b025e 0x1d3c2768045016a) (w 0x256403783450082 0x2e014809f0856 0x354502820d0e35 0x11405a800b0d9a)) (q (w 0xa404f842b00de 0x83c13987f68017 0x7b429c81c501aa 0x1bc022803b03ba) (w 0x2c3c584850856 0x240c3c340698052 0x20f4134805d00b2 0x7340a682391222))))) (q (q (q (q (w 0x194c3fb81070c5a 0x1b340c98087011a 0x6c502871b041a 0x1ab43a7878b00d2) (w 0x104014803b0856 0x2c022806f016a 0x94a005c03b0a2e 0x1d5a00dc413013a)) (q (w 0x2fc1da40298a2a 0x99c4dc403b870a 0x30c2de404191c6 0x3ec35b4045817e) (w 0x150436040598cb6 0x39202ec3ef082a 0x8403b8063030e 0x7602b8025003a))) (q (q (w 0x861cf829f0d99 0x1b3a012c5150d99 0xf2c21c841b00ba 0x1b14104802302ca) (w 0x15e01086cb0016 0x1b3202ec3db0d7d 0x22643ec4069873e 0x1af41e7893f0072)) (q (w 0x103417a405780ae 0x104367406f8016 0x84365800b0d8a 0x81435a80570cb6) (w 0x12b407981c68083 0x10403782090046 0x15e010867b0796 0xf1400d40778842)))) (q (q (q (w 0x2c03b86cd05fa 0x6e02080570042 0x1082020c5410d79 0x21ea02bc6bd079a) (w 0x3a43604077898a 0x2c36280571186 0x84365801b0d86 0x1b041e0805c80af)) (q (w 0x1b1400d86c31186 0x17601086cb0016 0x3741e6802b0d7d 0x15c366805d0d7a) (w 0x1a400d86c309fa 0x1764be86bc80af 0x7ea034c06b11b1 0x3cc35f806b8172))) (q (q (w 0x2c33d839507b6 0x2761cf86cd0042 0x2684061807d0381 0x14741be82b900d6) (w 0x1a432d81650d96 0x1ad400586c50996 0x1b2c04e86cf040a 0x8c010801b0d86)) (q (w 0xe7c36680570412 0x1b14461805c80d3 0x1b0c01086cb0016 0x1a436080570036) (w 0x1b0c1cf86cd09fa 0x244067401b8036 0xa9432d40218092 0x15e2b380228093)))))) (q (q (q (q (q (w 0x1f7202ec0a10045 0xc7436040698036 0x246101802280fb 0x8a04ec1e70045) (w 0x48c011409f83d2 0x3560ee812c8143 0x8a06fc24f0045 0x77433c40e191b6)) (q (w 0x3a639e802281cb 0x8a075c4490045 0x202401140a38146 0x3c60ee817681db) (w 0x18ca07ac1dd038d 0x77414d410f83ba 0x4860ee82ac8227 0x8a04dc09b0045))) (q (q (w 0x77405240238566 0x48e0058756814b 0x2f606080bd0be1 0x3060f981310271) (w 0x1dac092c477139d 0x4d408b8381024f 0x834360828d110a 0x165c2f4800b0eca)) (q (w 0x334092813e822f 0x2c3b28135022e 0x834360828d110a 0x45e2cb85e90afe) (w 0x552092c7c70edd 0x4a623b84cb0ff2 0xe04247818501a9 0x46c02381290ed6)))) (q (q (q (w 0x2c3b28135002e 0xa3444281250a72 0x5e10686c106d6 0x46624781191149) (w 0x1d9c11681170181 0x2c3b281350e4e 0xa344428125005a 0x5c10686c106d6)) (q (w 0xb610880c0802f 0x9243e381170edd 0x18941ad8762822f 0x2c408e836100ce) (w 0x98c33580a70152 0x7bc47f81f304ae 0x1dbc39386970ece 0x92429b84ab0f8e))) (q (q (w 0x242423b811700cf 0x4644d184bf0ed6 0x1a5c29b85330a42 0xa34442813506d6) (w 0x2c3b2820d0d82 0x1b439241178492 0xb2c028876b00ce 0xf3405d89a301ca)) (q (w 0x26441cc89090ec6 0xeac4cc85090a42 0x21c04a82950ea6 0x221409a836b0d2e) (w 0x1d9410686c1051a 0x49a036c2a90016 0x1b04005876501ca 0x4d409285970bd2))))) (q (q (q (q (w 0x1b04146888506d6 0x2560058765041a 0x132426588810edd 0x11dc04a829308b6) (w 0x165c2f480e50ed6 0xa34442836b026a 0x2c3b2820d0d82 0x8c41948396812b)) (q (w 0x1dbc3da851f023e 0x6bc02380c08177 0x15fc060c15302aa 0x98c08e81df0b1e) (w 0x1d9c11485e70176 0x7bc12b87270d2e 0x2c405488ff0cd6 0x11dc09a809503e6))) (q (q (w 0xdac03680e50ed6 0x2c3b2828d110a 0x162a05dc20d0d82 0x46609a81df11d6) (w 0x8d401680470251 0x242403386470232 0x1304290852302fa 0x14cc2658263023a)) (q (w 0x2ec34a81250a6e 0x1d9c072876b08ee 0x7bc03687270d2e 0x2540f980b10152) (w 0x834360813506d6 0xa34442800b0eca 0x11e25f87b4805b 0x19ac51282311212)))) (q (q (q (w 0x221409a88ff048a 0x1d9410686c1051a 0x502033c76f0016 0x1fc440876b0992) (w 0x165c2f481251442 0x4d434b876f00ce 0x834360828d110a 0x5a033c00b0eca)) (q (w 0x191c14a81df0452 0x98c08e802d022e 0x1d9c054806703de 0x2540f980b10e4e) (w 0x834360813506d6 0xa34442800b0eca 0x4fc23b80c0802f 0x5c2c7857f019a))) (q (q (w 0x98c05480b1023a 0x19c04a81ef03e6 0x4d41b587270ece 0x834360828d110a) (w 0xdac19c800b0eca 0x7b40bc8274802f 0x1d92016c7631072 0x8ca033c1230056)) (q (w 0x14343fd406d86ba 0xc1c01b80a30046 0x1c62011c09b0602 0xac0a84037827e) (w 0x26840de80b880ff 0x2561be83bd0d56 0x133204dc0170e1d 0xcc10040a38356))))))) (q (q (q (q (q (q (w 0xfe01f85588067 0x1e2025c4110095 0xf041be804b0cf6 0x1b0a025c0690d86) (w 0x2ee1d980b180d2 0x30603482b10d85 0x18342e58a3105ed 0x1b1406086cb10f6)) (q (w 0xfbc02586c10016 0x1b3c03486c30176 0x12c20d80588097 0x1a436180bb0036) (w 0xf3c02086c08097 0x12c2104041878a 0x13b402083ba80b3 0x1adc36081050c32))) (q (q (w 0x12c35f807f0036 0x6c35b878500b2 0x1afc14f80248083 0x10602086cb0096) (w 0xbf202cc3830161 0x94025867b0322 0x1b3c02586bf004b 0x10603486c30082)) (q (w 0x106020800b0d89 0xb8205dc2770be5 0x3061e288870192 0x9dc12b82a507b1) (w 0x32626585390fe6 0x17cc1ac868d0c31 0x196c06087d90192 0xb941f78331080e)))) (q (q (q (w 0xf1436284cb08ea 0x96a064c01b0d6e 0x10241e984370b8a 0x33636183a107de) (w 0xc6c1fc82e90869 0x175406684010fca 0x13cc30c818102d2 0x1ae4363835909ee)) (q (w 0x1adc36183c507de 0x1241ec40cd8036 0x1fcc05d825704c2 0xf1426585390be6) (w 0x332024c01b0d6e 0xf140648049007a 0x1041f780690d86 0x2c36284cb08ea))) (q (q (w 0xd9406087d88193 0xd6430c843706e2 0x17e400d83c50d6e 0x11d4172853d0c1e) (w 0x1ada060c6c50996 0x2c406082590036 0x2ec2bb40b187de 0x6c35b825f035a)) (q (w 0x2ee36284cb08ea 0x1240d6803d09ed 0xfbc00d83c50d6e 0x1b0c36284cb08ea) (w 0x2c05880c90176 0x164365401b8082 0x3744be401b8036 0x6e00d86bd0742))))) (q (q (q (q (w 0x1b3c03480250d85 0x1f402586bf0036 0x25f200dc04b0d7e 0x142f540258786) (w 0xf61718740800b 0x5c106802b0036 0xcfa020c56b1462 0x7cc3348257014e)) (q (w 0x15e43cf88e312ee 0x1d74460876110e2 0xf142e28519026a 0xb6400d80f307ae) (w 0x15ac5188383041a 0x146409140418082 0x3d2020c56b0082 0xb2a024c3bd113a))) (q (q (w 0x12e518800b041a 0x12c10684730485 0x1d0417181228097 0x2e407840598056) (w 0x1e9c28385090a42 0x6c02c84b30fc6 0x8340208a31002e 0xf2c07a40598706)) (q (w 0x161a034c041061e 0x6c154834d0726 0x8340778039087e 0x266415b83cb010e) (w 0x5c03483970a42 0x16402580411462 0x14ba024c0410092 0x484001800505c2)))) (q (q (q (w 0x12fc21f8323119a 0xfe410683971152 0x28c40f6800b078a 0xe32001c0590082) (w 0xe0018005878a 0xb8c020c20d0035 0x28c43a987410246 0x5a025c0490006)) (q (w 0xdac02580030056 0x12e05a83a48007 0x1a6063814512bd 0x1dba03ec5150245) (w 0x1daa015c7610056 0x2c600587650342 0x1d4a05cc14f053d 0x2e400d81d708a2))) (q (q (w 0x2ee08487628173 0x20ba050c0a10035 0x16a405e40c1802e 0x1a5c21d80b701ae) (w 0x2f613d806302d6 0x7401a803300a9 0x1a64197807100e6 0xe5c25f805b06e2)) (q (w 0x18c13d80bd081e 0x2c34b8a311346 0x40432382c50172 0x41431280fb0cd6) (w 0x3043b180170e1e 0x2c4071876e803b 0x5c387801b0172 0x1c3c05d801d0dee)))))) (q (q (q (q (q (w 0x8c4040401d802e 0x1bda019c51f144a 0x111c00e4035840e 0x304016803480ab) (w 0x5e00e8055002e 0x1d1431381b51115 0x763bb877b0ee2 0xc2016c4470035)) (q (w 0x132c23b887b10fa 0xd624b801a8063 0xe5a02ac1091445 0x1f4a02dc41d0846) (w 0xf5400d40718926 0x16e4005860508f2 0x27242df82a1002a 0xafc15388f708e6))) (q (q (w 0x23dc4e4813a80e7 0x11cc03982bf054e 0x123c4e4831880e7 0x20615f82a711ee) (w 0x18042b081350035 0xb240398091088e 0xafc24788290be2 0x542dc800b0c0a)) (q (w 0x16fc08a80810542 0xa9c15f848f1392 0x16fc1b4801591ee 0xafc223829e80e7) (w 0x1c408740818b7e 0x5415382bf0102 0xdd403640718b7e 0x1ce008807280db)))) (q (q (q (w 0x6a040c4770145 0x70c00d40a38936 0x2f624e801a8173 0x6a060c2070035) (w 0x6ec00d40c78396 0x14e029801a8193 0x35200dc1670035 0x53c13a40cd829e)) (q (w 0x35e24782be81ab 0x1c2050c0a1089d 0x145403840dd8a2e 0xa9c06e80a080e3) (w 0x362050c0d7002a 0x33403885bb013e 0x112c227818f0142 0x5606b8015054e))) (q (q (w 0x112c227818f0199 0x5600a85f0813f 0x28417181c90b71 0x16ec0058605057e) (w 0xb8c016407180e2 0x1c404886008143 0x5f200ac01501ba 0x7c2038c0b90192)) (q (w 0x21540ac81370032 0xb242e5857d049a 0x66405835f00a2 0x1c4205cc00b0e25) (w 0x25044a840c986d6 0xedc161803081af 0xdf44e080c307de 0x27e286809e8063))))) (q (q (q (q (w 0x12c2061c37d01ad 0x11e405684f706a6 0x27c19b40ad8996 0x1d1204fc495056a) (w 0x3403940d78392 0x4c00a4073800e 0xb52004c009001e 0x1c422589c908ba)) (q (w 0x1f8c3d3821b0a0e 0x28c259852d00e6 0xc10286f4801f 0x9c06640138e1a) (w 0x1e041718702804f 0xe420c800880e3 0x33620b800880e7 0x52032c0650011))) (q (q (w 0x1e0088007001a 0x19a2006c1010c89 0x2fc00a401181fa 0x235c0328074817f) (w 0x1941b3800880cb 0x30a032c0c711ae 0x25c408980a5077e 0x1d61be83c10f5e)) (q (w 0x112a02dc9d900b5 0x1e9c28389c9004e 0x5ac013c48f0966 0x2c03a40a5864a) (w 0x29600380a480eb 0x1d52061c1110ee1 0x2940518829138e 0x1ac1a0896281b3)))) (q (q (q (w 0xf0441482b901aa 0xa3403c87af0132 0xddc02f406b800e 0x17e0358755078a) (w 0xf0401ac0350a39 0xd61e2803480d7 0x36402f806b0eaa 0x146408481610212)) (q (w 0xd941b8800880bf 0x3603a800c80d7 0x1a9401f80690429 0xee403685090a22) (w 0x10540628435076a 0x1c1fc83c50016 0x17c28c800c807f 0x17e1238026801b))) (q (q (w 0x1e4388819710c1 0x1d40d4800703f6 0xe8a034c00d03f6 0x9244d1826f06c2) (w 0x40c3224075800e 0x26403a80108133 0x3403488030a32 0x1fda006c06907ca)) (q (w 0x1e40fd81970a2e 0x340b0800d000e 0x18ea006c00d073a 0x2532008c70512ae) (w 0xf0415d819700b6 0x16e00381fb00f2 0x1a620584110809 0x18ea01ac0350019)))))))) (q (q (q (q (q (q (q (w 0x10e420a865f01ee 0x1d61028003078a 0x2403a82491151 0xf141fc84390822) (w 0x3e203ac00d07ce 0x35401f80798776 0x145c1e2842f0856 0xe0c006803500ea)) (q (w 0x1c3a5400d801a 0xfe00380ec806b 0xc9203ac0071345 0x1c05b4099800e) (w 0x31600389bc816f 0xd8206cc0071191 0x1c06540dd800e 0x38e00387da8197))) (q (q (w 0xc82011c0070045 0x14042774007800e 0x39623d84cb026a 0x2040d581330a01) (w 0xaac1f884b08103 0x9b4218837909e6 0x16b42ed85f50666 0x170c1c740ed86ae)) (q (w 0x3c626080e281df 0x1bb2079c06b0879 0x2f428e40f78182 0x43e020870c81f3) (w 0x1c4a088c28d01a9 0x17da089c00b0082 0x660d9861f0032 0x45600580b50df5)))) (q (q (q (w 0x18bc31388c30c41 0x45e312862b0c52 0x1c6438988c30e15 0x46e02586f88233) (w 0x18ea08cc1190e39 0x104171811d840a 0x2c081864b02ba 0x190a08fc00d002e)) (q (w 0x47e08f81218206 0x404092c0410e21 0x49e005877105c6 0x49c37c810106a1) (w 0x5c08f87450c92 0x145c329411f801a 0x4a608f8103024f 0x47e094811f02c1))) (q (q (w 0x4a600680170671 0x40c28c810d0c89 0x1a14020412b823e 0x2c3b885690f3e) (w 0x1f42096c0b50e22 0x11dc12a82c3092a 0x1fc3aa8041079a 0x145c388800b0ee2)) (q (w 0x2d409680cf0086 0x1543888147011a 0x4ac3bb87630c92 0x3d2067c00d023e) (w 0xf2c4b782b90676 0x1fc215801301eb 0x33c0948517085e 0x12408e411f8202))))) (q (q (q (q (w 0x1260068127083e 0x147415c806b087d 0x18f41e581050c2a 0x34217842b083e) (w 0x145c08f80cf0092 0x5e00b876c8093 0x2c02081190e21 0x38c45840cf802e)) (q (w 0x3f42f9866109e6 0x147c164835712a6 0x47405a80f6823b 0xb5c3da83630956) (w 0x104388870b0e36 0x5c0058113019e 0x2f44fb40cf801a 0x1fc08780cf017b))) (q (q (w 0x45a067c00d002e 0xc54083825701ba 0xfd410286fb022a 0x1e0412489570f06) (w 0x5c024800b0ee2 0x230c00840dd801a 0x1bca008c2e30df2 0x443a287510442)) (q (w 0x4606d8957040a 0x443a7820500e1 0x33c00680170092 0x16aa008c0dd0016) (w 0xfbc16488f5117a 0x1c6c08c8357000e 0x44388870b0e26 0x3400b800b0166)))) (q (q (q (w 0x181a008c10d019e 0x2c0338221040a 0x19c4ab802a80cf 0x443af87550e1a) (w 0x5c03f8049019e 0xb8c1694011801a 0x1dfc01b87190082 0x3400b800b0022)) (q (w 0x19e00587ec8023 0x5c446180c10de5 0x1d14060811a819f 0x42033c067019e) (w 0x38c01940cf8212 0x1dec1b180fb0cda 0x5c0088067019e 0x2f40088061001a))) (q (q (w 0x27e4c5809e80cf 0x16dc010859d0311 0xffc1a985690b56 0x150419a837b12a6) (w 0x8602882c908ee 0x12ac01a85f30e61 0x1dec3da836312a6 0xb2417186f90042)) (q (w 0x1dc423b87730e56 0xf3404f40358016 0x1fc01a809f8e8a 0x10ac00680170366) (w 0x57c2f980ac806b 0xfbc1ff80b702fe 0x14e42a08335003a 0x1dc423b872b0366)))))) (q (q (q (q (q (w 0xca00ec05105ca 0x2c00e877b04fe 0x1be4336809f0856 0xd405380b5015e) (w 0x3400b8049019e 0x1d5200ec01100ce 0x5c03f801d019e 0x4243bb401d801a)) (q (w 0x7a008c01d0022 0x33200ec01101ea 0xac0378007008e 0x30437a804b0067) (w 0x3e201ac0130e82 0x10bc0618035079e 0x4400f80490016 0x3400b807f003a))) (q (q (w 0x188c05b8668806b 0x6dc07d80a707de 0x1c8c3ac80210a82 0x1d40b580330366) (w 0x30c3a082e30c0e 0x4c024800b085e 0x743ae8011003e 0xd4006801700fe)) (q (w 0x1e0a008c0111462 0xc0c00c401d83fe 0x15041f78437069a 0x145c00840198996) (w 0x8605a86a08023 0x6a019c0410c39 0x17440978565039e 0x4941fa817b1062)))) (q (q (q (w 0x10c0268033018e 0xb2400880a30042 0x1bb200dc1290226 0x6e00d80218082) (w 0xce02085910e21 0x184412b8913034d 0x156c2af8063025e 0xfd40bd80d91062)) (q (w 0x104388871b0c7a 0x4406381290592 0xd40208660806b 0x4a416482790066) (w 0x6c010808d010e 0x1c6a00dc1130182 0x6c11480410fc6 0x24c4430401b8022))) (q (q (w 0x147c008815d018a 0x104388871b0e3a 0x724386401b8036 0x6c09f870b0043) (w 0x4a00dc01109da 0x28c00d801f12de 0x4e28c85170022 0x14c26e83670515)) (q (w 0x264032800900c6 0x10ac06382ff07ba 0x1924336862707de 0x21cc08283a90a2e) (w 0x3417282c90202 0x1dc405a80110146 0x16642ad84cf0016 0x35c009812913de))))) (q (q (q (q (w 0x16642ad84cf0eaa 0x4a4009801113de 0x7e2e680128037 0x147c062893107f9) (w 0x7c084842b0c92 0x6c00981010022 0x4e00984d10a2e 0x44051896f001d)) (q (w 0x4c217816105ca 0x44051896e801f 0x6c41587408037 0x3c00980110146) (w 0xc74094400f8182 0x32c337400f801e 0x197a009c71305f6 0xb8c376863b0196))) (q (q (w 0x4e08180fd0026 0x4c00dc51700e1 0x4a400780110016 0x1c2c28c80208027) (w 0x442768013027e 0x1c4c02c86fa8027 0x7e008800b0ee2 0x7c171805f0dd9)) (q (w 0x7e00781290022 0xe403985fb0011 0x6a004c3cb130e 0x2c094800f003e) (w 0x4fc06a40138026 0x3c00884ed0026 0xfda009c00f0222 0x814009401b8c0e)))) (q (q (q (w 0x861288026803f 0x574013c0a50021 0x155a019c01f001e 0x1c42019c033003e) (w 0x44019801f0562 0x9c4b78648803f 0x404008800f091e 0x4240b0801f0212)) (q (w 0x123c055401f803e 0x81404740278392 0x3400f8013073a 0x1912009c109001b) (w 0x28f408080110042 0xb94006800f0022 0x146400f839d003e 0x1d045188754801b))) (q (q (w 0xc740068013003e 0x30c325400d8252 0xc74387400f8f02 0x3401640118e1a) (w 0x7e030871a8027 0x7c010c00d06d5 0x1cb407887d6803f 0xdf4070815c805b)) (q (w 0xc5a019c00d0782 0xf04070803300f6 0x341b5800d06fa 0xadc04e82408067) (w 0x5c43794035801a 0x48201cc7470e8a 0x106006810d01d6 0x10401a810d0e89))))))) (q (q (q (q (q (q (w 0x10e00680a08083 0x10c04880eb0609 0xcc00b801f0082 0x28437c4043801a) (w 0x10401a80430122 0x340198017003e 0x1dc407582fa8067 0x2c00f80350066)) (q (w 0x2fc278401f801a 0xdf407040318062 0x4043248033801a 0xbca01ac3c10212) (w 0x1a44e080150076 0xf044bd803500ae 0xdcc3354015801a 0x21542bc879f10fe))) (q (q (w 0x4243b18a310e86 0x2c40d984770ede 0x4c09a89d90ed6 0x2c00a87650dee) (w 0xd41e580ba806b 0xdac3874015802a 0x3400a89ab006b 0x10600680888077)) (q (w 0x18c2019c3c10065 0x40c32840438206 0x207c01980430062 0xf044bd800b06fa) (w 0x19b2021c135077e 0x132c0df82670062 0xdf409a80430eee 0xefc05983c112f6)))) (q (q (q (w 0xcc17d40318016 0xc600580310ee2 0x132c3308267037d 0x2e438c8045026a) (w 0x25ec018836b012a 0x2c1df80b30782 0x322018c05b001a 0xdac3894033801a)) (q (w 0x1ec01880328087 0xc600a80130076 0xc401dc36b0dd9 0x5401a800d002a) (w 0x243374015801a 0x9c17187710f76 0x5400981f70016 0xb8c3b8403184ba))) (q (q (w 0xbc03640358072 0x3415a84950046 0x1e8c3a68777005f 0x4d40fa859b0c26) (w 0xe60fb80b505c6 0x18a402e80e701e5 0x40408283ef0c96 0x2c01c877109fe)) (q (w 0xe6006825d03ee 0xe41e583cd0069 0x2c12e803103ee 0x9a018c013002a) (w 0x5400982e30212 0x9e00582b10fda 0x8c0b6850d066d 0x7c29682b5092a))))) (q (q (q (q (w 0x34c2a14023801a 0x8c00e874506e6 0x9c018800b0212 0x76009801505c6) (w 0x741e583cd0851 0x7600a801305c6 0x1dc407d83730cdd 0x7401887830212)) (q (w 0x2437c401d8016 0x7407d865f0212 0x8e02e87fa8013 0x197c1b980190e09) (w 0xf2c01786f301f6 0x1c0423b81090df2 0x4c00e86fb0012 0x2600a800b0716))) (q (q (w 0x4c04282e30085 0x6600584ed0392 0x7600680150012 0xdac286802302b9) (w 0xf3415a849502e6 0x224006801f0a5a 0xdc23b82550586 0x7400a800905c6)) (q (w 0x2c021800d0026 0x6200ec00d0012 0xbc3884019801a 0xdac1c5870b0f8a) (w 0x4c00a801905c6 0x10c0068009003a 0xec00680090016 0x34048800d0012)))) (q (q (q (w 0x4240ca871a8013 0x109200ac00d06d6 0x5408480090042 0x4241b58718802b) (w 0x5a00ac015001a 0x6628a801780fe 0xdac386401d8eae 0x1c4a00fc00d0012)) (q (w 0x3fc00b40238042 0x9e00f8515003e 0xf7c1f1810b037d 0xa740548824805f) (w 0x344109403181de 0x167c2c48571046e 0x24c04580010aaa 0x3b403b83f10062))) (q (q (w 0xb1c16681af005e 0xd5407e808101ca 0x1c54385835700a2 0xdac00684cb026a) (w 0x9c00580b301b6 0x1454006801f09da 0x20c0058023003e 0x25c0164001801a)) (q (w 0x1454006871d0e36 0x1c3c07e88ed0cc2 0x9c00f870b05c6 0x601080db0002) (w 0x10c000802102b9 0x54005804f0026 0x42401d800d0212 0x3406f4001801a)))))) (q (q (q (q (q (w 0x7e0068090802b 0xfa011c00d01d1 0x2c3b8400d801a 0x28f400a8054804f) (w 0x843888009061a 0x24000875513f6 0xcf200ac0010eee 0x5400b80090002)) (q (w 0x5600080090eaa 0x40420f40178706 0x8e00483450046 0xb628a803d0ea5) (w 0x4c518807d0012 0x5400480170046 0x8400480108047 0x19ca008c023002e))) (q (q (w 0x4400a80fb000a 0x540108718802b 0x2419340158022 0x4600880150ed6) (w 0x4437c83830e01 0x181c50040158002 0x4400486f5002a 0x440d080268023)) (q (w 0x401980010026 0x684080800e802b 0x3e00980110002 0x160c0d8806b05f1) (w 0xfe41e2845b0bda 0x11dc03c8003026a 0x1c4c1e280250996 0x4007842b0006)))) (q (q (q (w 0x54009801109da 0x68403e40038016 0x4400180130012 0x56010870c801f) (w 0x3c00a85150005 0x68400a40038012 0x4c00c80090246 0xca001c0110006)) (q (w 0x27ea007c00101f6 0x109c0048755000e 0xc3bd800f0cda 0xe3433b40078002) (w 0xf14010871d01f6 0x1a007c0070006 0xfaa003c00f052e 0x3e00380010012))) (q (q (w 0x2401581d10ec1 0xe00380030002 0x3ec33582e30ccd 0x4407d866e8023) (w 0x34016842a8023 0x2c0038a310022 0x3c00180090026 0x3421580290002)) (q (w 0x1c00080090022 0x4c00780031462 0xb8c04d40038016 0x28c4004801d0082) (w 0x1c00780030016 0x3ec37640038026 0x197a003c0030042 0xc37c8007000a))))) (w 0xc004801b0002 0x3e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h44 h58 h59 h64 h92 h110 h114 h123 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1393 u123 123),Z2398,Z3854⟩,⟨(R u65 Z449 65),Z1599,(R u114 Z2676 114),Z3985⟩,⟨(R u16 (R u12 Z789 12) 16),Z1865,Z2908,Z4061⟩,⟨(R u21 Z1080 21),(R u121 Z2100 121),Z3514,Z4152⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1488 85),Z2424,Z3906⟩,⟨Z504,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z4006⟩,⟨(R u114 Z922 114),(R u37 Z1913 37),(R u121 Z3137 121),Z4080⟩,⟨(R u85 Z1168 85),Z2170,Z3614,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1536,(R u121 (R u114 Z2516 114) 121),Z3948⟩,⟨Z555,Z1760,(R u114 Z2797 114),Z4024⟩,⟨Z971,(R u101 Z1995 101),(R (R Z3236 u59 59) u64 64),Z4103⟩,⟨Z1218,(R u124 Z2252 124),Z3707,Z1218⟩⟩,⟨⟨Z331,Z1563,Z2626,Z3966⟩,⟨(R (R Z721 u80 80) u110 110),Z1814,Z2850,Z4043⟩,⟨(R u92 Z1023 92),Z2044,Z3335,Z4123⟩,⟨(R u92 Z1315 92),Z2332,Z3763,(R u92 Z1315 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u124 (R u92 Z1433 92) 124),Z2404,Z3880⟩,⟨(R u12 Z462 12),Z1604,Z2680,Z3991⟩,⟨(R u16 (R u12 Z796 12) 16),(R u37 (R Z1888 u5 5) 37),(R u121 Z2940 121),Z4066⟩,⟨(R u85 Z1106 85),Z2112,Z3524,Z4161⟩⟩,⟨⟨Z88,Z1500,Z2428,Z3911⟩,⟨(R u12 Z515 12),Z1712,(R u101 (R u85 Z2746 85) 101),Z4010⟩,⟨(R u114 Z928 114),(R u101 Z1937 101),(R u121 Z3150 121),Z4084⟩,⟨Z1182,(R (R Z2195 u44 44) u59 59),Z3651,Z1182⟩⟩,⟨⟨(R u12 Z156 12),Z1542,(R u114 Z2586 114),Z3952⟩,⟨(R Z559 u76 76),Z1773,Z2806,Z4029⟩,⟨Z981,(R u101 Z2000 101),(R (R Z3259 u123 123) u128 128),Z4108⟩,⟨Z1224,Z2260,Z3718,Z1224⟩⟩,⟨⟨(R Z349 u69 69),Z1582,(R Z2641 u123 123),Z3970⟩,⟨Z765,Z1831,Z2856,Z4048⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2048,Z3432,Z4128⟩,⟨(R u92 Z1328 92),Z2343,Z3789,(R u92 Z1328 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1449 21),Z2413,Z3885⟩,⟨(R u12 Z473 12),(R (R Z1628 u28 28) u64 64),(R u114 Z2685 114),Z3995⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R u121 Z2944 121),Z4070⟩,⟨(R u85 Z1111 85),Z2145,Z3570,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1513,(R (R Z2456 u44 44) u64 64),Z3940⟩,⟨(R u12 Z520 12),Z1749,(R Z2778 u50 50),Z4016⟩,⟨Z941,Z1958,(R (R Z3206 u122 122) u128 128),Z4090⟩,⟨Z1199,Z2205,Z3656,Z1199⟩⟩,⟨⟨(R u12 Z161 12),Z1546,(R (R u114 Z2592 114) u122 122),Z3957⟩,⟨(R Z640 u5 5),Z1788,Z2824,Z4034⟩,⟨Z999,Z2017,Z3317,Z4113⟩,⟨Z1230,(R Z2271 u76 76),Z3724,Z1230⟩⟩,⟨⟨(R Z401 u80 80),Z1588,(R Z2646 u123 123),Z3976⟩,⟨(R Z774 u80 80),(R Z1842 u44 44),Z2869,Z4052⟩,⟨(R u85 Z1064 85),Z2052,Z3445,Z4134⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2385,Z3823,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1481 85),Z2417,Z3900⟩,⟨Z492,(R (R Z1656 u80 80) u128 128),(R u124 Z2690 124),Z3999⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2956 57) 58),Z4075⟩,⟨(R u85 Z1156 85),(R (R Z2166 u110 110) u122 122),Z3578,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1529,(R (R (R Z2484 u80 80) u110 110) u128 128),Z3944⟩,⟨Z531,(R u114 Z1754 114),Z2793,Z4020⟩,⟨Z954,(R u101 Z1985 101),Z3211,Z4099⟩,⟨Z1214,(R Z2221 u123 123),Z3666,Z1214⟩⟩,⟨⟨Z287,Z1557,(R (R Z2615 u49 49) u59 59),Z3962⟩,⟨Z651,Z1808,Z2840,Z4038⟩,⟨(R Z1015 u28 28),Z2030,Z3325,Z4118⟩,⟨(R u121 Z1280 121),(R u101 Z2317 101),Z3758,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1595,Z2657,Z3981⟩,⟨(R u16 (R u12 Z782 12) 16),Z1846,(R Z2885 u64 64),Z4056⟩,⟨(R u85 Z1069 85),Z2057,Z3508,Z4139⟩,⟨(R u92 Z1370 92),Z2390,Z3829,(R u92 Z1370 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 (R u92 Z1424 92) 124),Z2399,Z3861⟩,⟨(R u65 Z450 65),Z1600,(R u114 Z2677 114),Z3986⟩,⟨(R u16 (R u12 Z790 12) 16),Z1868,(R Z2910 u128 128),Z4063⟩,⟨(R u21 Z1081 21),(R u121 Z2102 121),Z3515,Z4153⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1490 85),Z2425,Z3907⟩,⟨Z505,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨(R u114 Z924 114),(R u101 Z1932 101),(R u121 Z3138 121),Z4081⟩,⟨(R u85 Z1170 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3617,(R u85 Z1170 85)⟩⟩,⟨⟨Z141,Z1539,(R u114 Z2579 114),Z3949⟩,⟨Z556,Z1765,(R u114 Z2798 114),Z4025⟩,⟨Z972,(R u101 Z1996 101),(R (R Z3237 u59 59) u61 61),Z4104⟩,⟨Z1221,Z2254,Z3708,Z1221⟩⟩,⟨⟨Z334,Z1566,Z2630,Z3967⟩,⟨(R Z722 u110 110),Z1815,Z2851,Z4044⟩,⟨(R u92 Z1026 92),Z2045,Z3337,Z4124⟩,⟨(R u92 Z1316 92),Z2340,Z3764,(R u92 Z1316 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 (R u92 Z1435 92) 124),Z2409,Z3881⟩,⟨(R u12 Z463 12),Z1605,(R u124 Z2681 124),Z3992⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),(R u121 Z2941 121),Z4067⟩,⟨(R u85 Z1107 85),Z2117,Z3563,Z4163⟩⟩,⟨⟨(R u1 Z90 1),Z1501,Z2429,Z3914⟩,⟨(R u12 Z516 12),Z1723,Z2753,Z4013⟩,⟨(R u114 Z929 114),(R u101 Z1938 101),Z3155,Z4085⟩,⟨Z1189,(R (R Z2196 u41 41) u59 59),Z3652,Z1189⟩⟩,⟨⟨(R u12 Z158 12),Z1543,(R (R u114 Z2588 114) u122 122),Z3954⟩,⟨(R u16 (R u12 Z566 12) 16),Z1774,Z2811,Z4030⟩,⟨Z983,Z2009,(R (R Z3260 u123 123) u128 128),Z4109⟩,⟨Z1227,(R u124 Z2261 124),Z3719,Z1227⟩⟩,⟨⟨(R Z352 u69 69),Z1583,(R Z2642 u123 123),Z3971⟩,⟨(R Z771 u80 80),(R Z1839 u44 44),Z2858,Z4049⟩,⟨(R u85 Z1060 85),Z2049,Z3436,Z4129⟩,⟨(R Z1339 u122 122),Z2345,Z3791,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1470 u25 25) u61 61),Z2414,Z3886⟩,⟨(R u12 Z474 12),(R u92 Z1633 92),(R u114 Z2686 114),Z3996⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4072⟩,⟨(R u85 Z1112 85),Z2147,Z3572,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1516,Z2466,Z3941⟩,⟨(R u12 Z521 12),(R u114 Z1750 114),(R u114 Z2790 114),Z4017⟩,⟨Z943,(R u37 Z1969 37),(R (R (R Z3207 u110 110) u122 122) u128 128),Z4092⟩,⟨Z1200,(R Z2217 u123 123),Z3658,Z1200⟩⟩,⟨⟨Z173,Z1548,(R (R u114 Z2593 114) u122 122),Z3959⟩,⟨Z645,Z1797,Z2837,Z4035⟩,⟨(R Z1011 u28 28),Z2023,Z3318,Z4114⟩,⟨(R u121 Z1268 121),Z2276,Z3746,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z403 u80 80),Z1589,Z2647,Z3977⟩,⟨(R Z775 u80 80),(R Z1843 u44 44),(R Z2880 u64 64),Z4053⟩,⟨(R u85 Z1065 85),Z2053,Z3488,Z4135⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2386,Z3826,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1482 85),Z2418,Z3901⟩,⟨Z495,Z1659,(R u124 Z2691 124),Z4000⟩,⟨Z897,Z1905,(R u124 (R u92 Z3098 92) 124),Z4077⟩,⟨(R u85 Z1159 85),(R Z2167 u122 122),Z3579,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1530,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3945⟩,⟨Z532,(R u114 Z1755 114),Z2794,Z4021⟩,⟨Z956,(R u101 Z1986 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4100⟩,⟨Z1215,(R Z2222 u123 123),Z3668,Z1215⟩⟩,⟨⟨Z288,Z1559,(R (R Z2616 u49 49) u59 59),Z3963⟩,⟨Z671,Z1810,Z2841,Z4039⟩,⟨(R u92 Z1017 92),Z2031,Z3327,Z4119⟩,⟨Z1282,(R u101 Z2320 101),Z3759,Z1282⟩⟩,⟨⟨(R u65 Z437 65),Z1596,Z2666,Z3982⟩,⟨(R u16 (R u12 Z783 12) 16),Z1848,Z2889,Z4058⟩,⟨(R u85 Z1073 85),Z2058,Z3509,Z4140⟩,⟨(R u92 Z1372 92),Z2391,Z3830,(R u92 Z1372 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R u92 Z1427 92) 124),Z2401,Z3868⟩,⟨Z455,Z1601,(R u124 Z2678 124),Z3987⟩,⟨(R u16 (R u12 Z794 12) 16),Z1869,(R Z2911 u128 128),Z4064⟩,⟨(R u85 Z1103 85),(R u121 Z2106 121),Z3519,Z4155⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1493 85),Z2426,Z3908⟩,⟨(R Z506 u76 76),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨(R u114 Z925 114),(R u101 Z1934 101),(R u121 Z3143 121),Z4082⟩,⟨(R u85 Z1171 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3632,(R u85 Z1171 85)⟩⟩,⟨⟨(R u12 Z150 12),Z1540,(R u114 Z2580 114),Z3950⟩,⟨Z557,Z1770,Z2799,Z4027⟩,⟨Z979,(R u101 Z1997 101),Z3257,Z4105⟩,⟨Z1222,(R u124 Z2255 124),Z3715,Z1222⟩⟩,⟨⟨Z335,Z1571,Z2636,Z3968⟩,⟨(R (R Z723 u80 80) u110 110),Z1818,Z2852,Z4045⟩,⟨(R u92 Z1033 92),Z2046,Z3339,Z4126⟩,⟨(R u92 Z1325 92),Z2341,Z3784,(R u92 Z1325 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 (R u92 Z1438 92) 124),Z2411,Z3883⟩,⟨(R u12 Z471 12),Z1606,(R u124 Z2682 124),Z3993⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R u121 Z2942 121),Z4068⟩,⟨(R u85 Z1108 85),(R u58 Z2134 58),Z3564,Z4164⟩⟩,⟨⟨(R u1 Z92 1),Z1506,Z2430,Z3916⟩,⟨(R u12 Z518 12),Z1727,Z2767,Z4014⟩,⟨Z930,(R u101 Z1941 101),Z3158,Z4086⟩,⟨Z1191,Z2198,Z3653,Z1191⟩⟩,⟨⟨(R u12 Z159 12),Z1544,(R (R u114 Z2589 114) u122 122),Z3955⟩,⟨(R u16 (R u12 Z576 12) 16),Z1775,Z2813,Z4032⟩,⟨Z985,Z2011,(R (R Z3262 u123 123) u128 128),Z4110⟩,⟨Z1228,(R u124 Z2263 124),Z3721,Z1228⟩⟩,⟨⟨Z389,Z1585,(R Z2644 u123 123),Z3972⟩,⟨(R Z772 u80 80),(R Z1840 u44 44),Z2859,Z4050⟩,⟨(R u85 Z1061 85),Z2050,Z3437,Z4131⟩,⟨Z1341,Z2353,Z3792,Z1341⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1475 85),Z2415,Z3896⟩,⟨(R u12 Z475 12),(R u92 Z1637 92),(R u124 (R u114 Z2687 114) 124),Z3997⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),(R u58 (R u57 Z2952 57) 58),Z4073⟩,⟨Z1128,Z2158,Z3575,Z1128⟩⟩,⟨⟨(R u65 Z117 65),Z1517,(R (R Z2482 u110 110) u128 128),Z3942⟩,⟨(R u12 Z522 12),(R u114 Z1752 114),(R u114 Z2791 114),Z4018⟩,⟨Z945,(R u37 Z1971 37),(R (R Z3209 u110 110) u122 122),Z4095⟩,⟨Z1201,(R Z2219 u123 123),Z3660,Z1201⟩⟩,⟨⟨(R Z191 u76 76),Z1550,Z2594,Z3960⟩,⟨Z647,Z1799,Z2838,Z4036⟩,⟨(R Z1013 u28 28),Z2025,Z3321,Z4115⟩,⟨(R u121 Z1271 121),(R u37 Z2278 37),Z3752,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z404 u80 80),Z1591,Z2653,Z3979⟩,⟨Z776,(R Z1844 u44 44),(R Z2881 u64 64),Z4054⟩,⟨(R u85 Z1066 85),Z2054,Z3495,Z4136⟩,⟨(R (R Z1366 u28 28) u59 59),Z2388,Z3827,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1484 85),Z2420,Z3903⟩,⟨Z502,(R u37 (R u1 Z1666 1) 37),(R u124 Z2693 124),Z4003⟩,⟨(R Z906 u50 50),(R u37 Z1906 37),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4078⟩,⟨(R u85 Z1166 85),(R (R Z2168 u110 110) u122 122),Z3591,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1532,(R (R Z2486 u80 80) u128 128),Z3946⟩,⟨Z550,(R u114 Z1757 114),Z2795,Z4022⟩,⟨Z959,(R u101 Z1987 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4101⟩,⟨Z1216,Z2250,Z3670,Z1216⟩⟩,⟨⟨Z293,Z1560,(R (R Z2618 u49 49) u59 59),Z3964⟩,⟨(R (R Z719 u80 80) u110 110),Z1811,Z2842,Z4040⟩,⟨(R u92 Z1020 92),Z2042,Z3328,Z4120⟩,⟨Z1288,(R Z2325 u110 110),Z3760,Z1288⟩⟩,⟨⟨(R u65 Z440 65),Z1597,(R u114 Z2674 114),Z3983⟩,⟨(R u16 (R u12 Z784 12) 16),Z1849,(R Z2906 u128 128),Z4059⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),Z3510,Z4149⟩,⟨(R u92 Z1373 92),Z2392,Z3831,(R u92 Z1373 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 (R u92 Z1429 92) 124),Z2402,Z3875⟩,⟨Z459,Z1602,Z2679,Z3988⟩,⟨(R u16 (R u12 Z795 12) 16),Z1870,(R u121 Z2939 121),Z4065⟩,⟨(R u85 Z1104 85),(R u121 Z2109 121),Z3521,Z4159⟩⟩,⟨⟨(R u65 Z71 65),Z1496,Z2427,Z3909⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z4009⟩,⟨(R u114 Z927 114),(R u101 Z1935 101),(R u121 Z3144 121),Z4083⟩,⟨Z1180,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3635,Z1180⟩⟩,⟨⟨(R u12 Z155 12),Z1541,(R u114 Z2583 114),Z3951⟩,⟨Z558,Z1771,Z2803,Z4028⟩,⟨Z980,(R u101 Z1998 101),(R (R Z3258 u123 123) u128 128),Z4107⟩,⟨Z1223,(R u124 Z2257 124),Z3716,Z1223⟩⟩,⟨⟨Z346,Z1572,Z2639,Z3969⟩,⟨Z724,Z1822,Z2855,Z4046⟩,⟨Z1038,Z2047,Z3341,Z4127⟩,⟨(R u92 Z1326 92),Z2342,Z3787,(R u92 Z1326 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 (R Z1441 u76 76) 92),Z2412,Z3884⟩,⟨(R u12 Z472 12),(R u16 Z1609 16),(R u124 (R u114 Z2684 114) 124),Z3994⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R u121 Z2943 121),Z4069⟩,⟨(R u85 Z1109 85),(R (R Z2139 u41 41) u44 44),Z3568,Z4167⟩⟩,⟨⟨(R u1 Z102 1),Z1511,Z2435,Z3917⟩,⟨(R u12 Z519 12),(R Z1737 u50 50),Z2768,Z4015⟩,⟨Z936,(R Z1957 u110 110),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4089⟩,⟨Z1195,Z2201,Z3654,Z1195⟩⟩,⟨⟨Z160,Z1545,(R (R u114 Z2591 114) u122 122),Z3956⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1785,Z2814,Z4033⟩,⟨Z989,Z2016,(R Z3263 u123 123),Z4112⟩,⟨Z1229,(R u124 Z2266 124),Z3722,Z1229⟩⟩,⟨⟨(R Z400 u80 80),Z1587,(R Z2645 u123 123),Z3974⟩,⟨(R Z773 u80 80),Z1841,Z2866,Z4051⟩,⟨(R u85 Z1062 85),Z2051,Z3439,Z4132⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2382,Z3816,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1478 85),Z2416,Z3897⟩,⟨Z491,(R u92 Z1643 92),(R u124 (R u114 Z2688 114) 124),Z3998⟩,⟨Z883,(R u101 Z1898 101),(R u58 (R u57 Z2953 57) 58),Z4074⟩,⟨Z1129,(R (R Z2164 u110 110) u122 122),Z3577,Z1129⟩⟩,⟨⟨(R u65 Z118 65),Z1526,(R (R Z2483 u80 80) u110 110),Z3943⟩,⟨Z528,Z1753,(R u114 Z2792 114),Z4019⟩,⟨Z946,Z1983,(R (R (R Z3210 u110 110) u122 122) u128 128),Z4096⟩,⟨Z1202,(R Z2220 u123 123),Z3665,Z1202⟩⟩,⟨⟨Z284,Z1553,Z2613,Z3961⟩,⟨Z648,Z1801,Z2839,Z4037⟩,⟨(R Z1014 u28 28),Z2028,Z3322,Z4117⟩,⟨(R u121 Z1274 121),(R u101 Z2313 101),Z3756,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z405 u80 80),Z1592,Z2654,Z3980⟩,⟨(R u16 (R u12 Z778 12) 16),Z1845,(R Z2884 u64 64),Z4055⟩,⟨(R u85 Z1068 85),Z2056,Z3505,Z4137⟩,⟨(R u92 Z1369 92),Z2389,Z3828,(R u92 Z1369 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1487 85),Z2421,Z3904⟩,⟨Z503,(R u37 (R u1 Z1672 1) 37),Z2700,Z4004⟩,⟨(R Z908 u50 50),(R u37 Z1910 37),(R u121 Z3132 121),Z4079⟩,⟨(R u85 Z1167 85),(R (R Z2169 u110 110) u122 122),Z3603,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1533,(R (R (R Z2487 u80 80) u110 110) u128 128),Z3947⟩,⟨Z551,(R u114 Z1758 114),(R u114 Z2796 114),Z4023⟩,⟨Z969,(R u101 Z1988 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4102⟩,⟨Z1217,Z2251,Z3680,Z1217⟩⟩,⟨⟨(R Z296 u69 69),Z1562,(R Z2619 u59 59),Z3965⟩,⟨(R (R Z720 u80 80) u110 110),Z1813,Z2849,Z4041⟩,⟨Z1021,Z2043,Z3333,Z4122⟩,⟨(R (R Z1309 u25 25) u28 28),Z2330,Z3762,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨(R u65 Z446 65),Z1598,(R u124 (R u114 Z2675 114) 124),Z3984⟩,⟨(R u16 Z787 16),Z1855,(R Z2907 u128 128),Z4060⟩,⟨Z1076,(R u121 Z2096 121),Z3512,Z4150⟩,⟨(R u92 Z1375 92),Z2394,Z3832,(R u92 Z1375 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
