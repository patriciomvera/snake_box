import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 2039977) (lf 12986944728738600452128) (lf 3547567)) (node (lf 5704425477) (lf 811075) (lf 68727060930661) (lf 3211631)) (node (lf 56628540137479) (lf 14832771277) (lf 1728691) (lf 15436374118)) (node (lf 26941055115281) (lf 1540282755446358038) (lf 3252619) (lf 13422362691))) (node (node (lf 4630683653) (lf 68723839311925) (lf 1603336999258325028) (lf 3244363)) (node (lf 4093861909) (lf 125907840344261) (lf 139104127590573) (lf 3449251)) (node (lf 15637815465) (lf 16040730831) (lf 16712114409) (lf 126455112319016)) (node (lf 132503030800529) (lf 16711950537) (lf 3490065) (lf 16912449603))) (node (node (lf 108862792384647) (lf 35738356211759) (lf 131407143297191) (lf 3539287)) (node (lf 53330676293663) (lf 7896134315035445444742) (lf 1974385) (lf 10939924496)) (node (lf 7315365933) (lf 62128917192777) (lf 14020088513050138345532) (lf 12080472116)) (node (lf 33538661834773) (lf 53332555767885) (lf 3326247) (lf 123159664394326))) (node (node (lf 96766755192972) (lf 35738356260897) (lf 136904835899593) (lf 3342691)) (node (lf 55528894308389) (lf 1794253) (lf 1007699) (lf 16644292638)) (node (lf 91277957943850287122137102) (lf 5839151123) (lf 210014103650366) (lf 131953610063926)) (node (lf 1107989974220161190) (lf 6510338139) (lf 3473717) (lf 131956697071716)))) (node (node (node (lf 1204359) (lf 12819341499) (lf 15101321437) (lf 3342661)) (node (lf 30238650327047) (lf 1613893) (lf 62129722466349) (lf 3375473)) (node (lf 127005875364007) (lf 13758931085) (lf 16712114389) (lf 2031779)) (node (lf 62126769446953) (lf 16711868629) (lf 3326211) (lf 14362001475))) (node (node (lf 13221798021) (lf 4094074925) (lf 8707908163813707907236) (lf 3359055)) (node (lf 6241624097) (lf 7822338331541218279556) (lf 62129856897103) (lf 3391869)) (node (lf 1417379) (lf 13893165199) (lf 8389615707) (lf 16644374568)) (node (lf 1466419) (lf 6376104027) (lf 3227927) (lf 15772221512))) (node (node (lf 9740061023700435124228) (lf 4362592287) (lf 9076843046387410583718) (lf 3490139)) (node (lf 53330676293649) (lf 40136939708425) (lf 1657386792662171728) (lf 116557896908816)) (node (lf 11611185293) (lf 132505178595529) (lf 9445872513900345131228) (lf 138550545711156)) (node (lf 1387141674136010772) (lf 8389402717) (lf 3457321) (lf 15772336214))) (node (node (lf 114361021636748) (lf 11806208975238779502624) (lf 9150666052579047833768) (lf 3457381)) (node (lf 88253503491431971867082756) (lf 1925339) (lf 679987) (lf 12214255651)) (node (lf 16040468655) (lf 8043744303020015894674) (lf 141304224751809) (lf 13087801408)) (node (lf 16711688375) (lf 6510338127) (lf 3408183) (lf 15772467302)))) (node (node (node (lf 1597587) (lf 9224227824150620029082) (lf 1153045214564942032) (lf 3375433)) (node (lf 10256777031044682629126) (lf 55531042054213) (lf 110016382146554406048989228) (lf 3482023)) (node (lf 1384489) (lf 6376005711) (lf 16980549813) (lf 105564391079976)) (node (lf 132504104607919) (lf 16711868617) (lf 3482023) (lf 15301640259))) (node (node (lf 4764803079) (lf 139100906021045) (lf 1892455) (lf 3473749)) (node (lf 86441664369572614550798350) (lf 56630687899719) (lf 7449927727) (lf 3539325)) (node (lf 1925307) (lf 1712209) (lf 8255135803) (lf 12080144436)) (node (lf 3959873587) (lf 14967070875) (lf 3359007) (lf 123159530176596))) (node (node (lf 87420906365063) (lf 106115691405471) (lf 136904835916005) (lf 3440993)) (node (lf 811043) (lf 1477220814650114056) (lf 141303419314385) (lf 16644177936)) (node (lf 1433647) (lf 132506252353681) (lf 9335178535360133824700) (lf 109963377180726)) (node (lf 34638307680279) (lf 139103322218715) (lf 3195179) (lf 125359358771296))) (node (node (lf 82814444134824463330082835) (lf 12953575601) (lf 909419) (lf 3408231)) (node (lf 125906229436549) (lf 6241787981) (lf 2007219) (lf 1335363)) (node (lf 16040583343) (lf 1531274456545771540) (lf 141303956250849) (lf 123158187999296)) (node (lf 1581237) (lf 6376054815) (lf 3522871) (lf 16108052592)))) (node (node (node (lf 2483101701) (lf 4094124085) (lf 15504023779) (lf 3490121)) (node (lf 6107127827) (lf 55531042021381) (lf 132507057823917) (lf 3391859)) (node (lf 1333091880732508196) (lf 7449731087) (lf 16712130791) (lf 116559507521576)) (node (lf 132504104607917) (lf 1843413) (lf 3383707) (lf 1925187))) (node (node (lf 4764917767) (lf 864795044787683500) (lf 1612345298024710182) (lf 3408215)) (node (lf 122058542669978) (lf 56630687883271) (lf 132507191861423) (lf 3441023)) (node (lf 4094042157) (lf 53331750395977) (lf 2072701) (lf 117659824472116)) (node (lf 12282388627) (lf 6510321755) (lf 3227941) (lf 15772319828))) (node (node (lf 113810124955783) (lf 105015642808479) (lf 136904835915945) (lf 3539297)) (node (lf 1351717) (lf 14027399367) (lf 9445818464107209818288) (lf 116558836432926)) (node (lf 4228243495) (lf 5839167571) (lf 7449862207) (lf 125356540198966)) (node (lf 1396149973036711958) (lf 139103053717709) (lf 3359023) (lf 131956428636256))) (node (node (lf 3556941843) (lf 1153027620231151792) (lf 1958123) (lf 3539303)) (node (lf 56628003282983) (lf 7315628109) (lf 2056419) (lf 14228414548)) (node (lf 26941189333009) (lf 1098999269653364932) (lf 3162371) (lf 15772155968)) (node (lf 2039989) (lf 1843297) (lf 3440961) (lf 16913358972))))) (node (node (node (node (lf 1106053) (lf 4228358203) (lf 1585320401457348640) (lf 3178821)) (node (lf 5704687637) (lf 1614019) (lf 62129722662989) (lf 3244399)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 9224480056518695862450) (lf 1925283)) (node (lf 62125695672361) (lf 1540278906820018198) (lf 3260675) (lf 13423370312))) (node (node (lf 4630814725) (lf 4362575917) (lf 1603340847750348836) (lf 3293515)) (node (lf 6241345557) (lf 125908377215173) (lf 9298240007368015970476) (lf 3187075)) (node (lf 385069) (lf 14027448463) (lf 17249018089) (lf 11275165736)) (node (lf 132504104607889) (lf 1843401) (lf 3522835) (lf 116561655005256))) (node (node (lf 40134925950983) (lf 35738356211743) (lf 9076870068535266394310) (lf 3359067)) (node (lf 4362346513) (lf 8486430125394151096454) (lf 62129856946257) (lf 100065222246416)) (node (lf 11879686309) (lf 53331750363153) (lf 14020088513050138345532) (lf 15772057652)) (node (lf 1387141674136125476) (lf 68725987057749) (lf 3375401) (lf 125358687682646))) (node (node (lf 114358941237388) (lf 11806208975238779502624) (lf 136904835899561) (lf 3375461)) (node (lf 55528088969221) (lf 1925325) (lf 1007667) (lf 11275624488)) (node (lf 11879702695) (lf 6107586579) (lf 1720442135247568958) (lf 16644489270)) (node (lf 1499317) (lf 53332690001999) (lf 3506485) (lf 16644866148)))) (node (node (node (lf 1335431) (lf 12819325083) (lf 15101321425) (lf 3227975)) (node (lf 47832447049751) (lf 46734412161093) (lf 68726792429645) (lf 3408241)) (node (lf 127005338427527) (lf 15906480269) (lf 16712114357) (lf 16912769148)) (node (lf 62125695639569) (lf 1761493) (lf 3350935) (lf 14362894422))) (node (node (lf 1105927) (lf 68723570810925) (lf 9003056068993060733092) (lf 3375445)) (node (lf 4093812749) (lf 1630279) (lf 7584211023) (lf 3416479)) (node (lf 1925293) (lf 16040845519) (lf 8389615675) (lf 138549740404776)) (node (lf 3691421747) (lf 6376087635) (lf 3277079) (lf 16644636744))) (node (node (lf 9740205138888510980100) (lf 4228341815) (lf 9076870068535266164902) (lf 3318163)) (node (lf 303139) (lf 44535120453641) (lf 1657386792662171696) (lf 117657408552976)) (node (lf 15906218149) (lf 132506252353743) (lf 9445872513900345131196) (lf 105565330604086)) (node (lf 12685058213) (lf 68725718556749) (lf 3506473) (lf 131955757547606))) (node (node (lf 1204243) (lf 1441187619047604256) (lf 9150666052578913616040) (lf 3506533)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 1666398938913718322) (lf 12215148598)) (node (lf 12819226791) (lf 1744981) (lf 141304224686305) (lf 109964048269376)) (node (lf 1499305) (lf 6510338079) (lf 3424567) (lf 131956831289446)))) (node (node (node (lf 873787397950718084) (lf 1548349) (lf 1859683) (lf 3408201)) (node (lf 1269787) (lf 46734143692805) (lf 110016824881924623630434348) (lf 3506545)) (node (lf 22542605918217) (lf 7449747535) (lf 16443547861) (lf 11274838056)) (node (lf 132503030849681) (lf 1761481) (lf 3514795) (lf 15302418532))) (node (node (lf 1543626759) (lf 139101174472885) (lf 61029808365607) (lf 3490133)) (node (lf 86441664369572614550765582) (lf 47833655336967) (lf 110620845065368920025317422) (lf 3359103)) (node (lf 1053944579064430754) (lf 53331750412361) (lf 16980599003) (lf 13087703092)) (node (lf 3691405331) (lf 14698569883) (lf 3440927) (lf 125358553464916))) (node (node (lf 96217938927759) (lf 106115691372703) (lf 128108608659625) (lf 3473761)) (node (lf 1351843) (lf 1477224663142154248) (lf 9445818464107210014928) (lf 92369580261406)) (node (lf 3288719399) (lf 8855446076609906966728) (lf 9445872510601273245884) (lf 116560447045686)) (node (lf 30239992635415) (lf 139103053766869) (lf 3244331) (lf 126458870415456))) (node (node (lf 12013756563) (lf 17248559295) (lf 876643) (lf 3424615)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 2056439) (lf 1597603)) (node (lf 16040452239) (lf 1531270608053633044) (lf 141303956250817) (lf 125357211287616)) (node (lf 16711688373) (lf 123710025195679) (lf 3350935) (lf 2031723)))) (node (node (node (lf 4630585349) (lf 68723570860085) (lf 1876069) (lf 3539273)) (node (lf 120407194820755) (lf 97926090784102505085681668) (lf 139104396091597) (lf 3506547)) (node (lf 1333088032240467976) (lf 100949364644900102929432590) (lf 16577781975) (lf 117659019165736)) (node (lf 132503030833297) (lf 16711852233) (lf 3178761) (lf 16107044931))) (node (node (lf 4765048839) (lf 1564735) (lf 1612349146650951718) (lf 3424599)) (node (lf 122058542669966) (lf 98531217821735768159698950) (lf 131407143362735) (lf 3506559)) (node (lf 7315267629) (lf 62127843418185) (lf 1711436586065690716) (lf 123157382692916)) (node (lf 6863008549520194945170) (lf 68725718605909) (lf 3309861) (lf 131955623329876))) (node (node (lf 113811198828687) (lf 864796144299327662) (lf 136905372803301) (lf 3195235)) (node (lf 29140078370853) (lf 14027399365) (lf 9445818464106941382832) (lf 123155906297886)) (node (lf 7449468967) (lf 6107603027) (lf 210014909087838) (lf 126456051843126)) (node (lf 1396146124410372118) (lf 1008927827197329612) (lf 3375413) (lf 16644833376))) (node (node (lf 5704425491) (lf 565315) (lf 1925347) (lf 3178861)) (node (lf 30239321546759) (lf 7315496973) (lf 2056403) (lf 14362632278)) (node (lf 62125695688745) (lf 1761367) (lf 3187075) (lf 131954281152576)) (node (lf 1581225) (lf 53332690051153) (lf 3473729) (lf 16644964464))))) (node (node (node (node (lf 1335429) (lf 4094124059) (lf 1585320401457250336) (lf 3227973)) (node (lf 46732801122309) (lf 1630403) (lf 62129722662957) (lf 3285391)) (node (lf 88859811120685952352403462) (lf 14832738501) (lf 16980582645) (lf 16107462768)) (node (lf 62126769446957) (lf 1540282755446259734) (lf 3293443) (lf 14227767363))) (node (node (lf 78582687194285503361908741) (lf 68723839311917) (lf 9003074085041039229124) (lf 3342667)) (node (lf 4093911061) (lf 125908377247941) (lf 1957999) (lf 3219847)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 2056315) (lf 15771959336)) (node (lf 7084346957107568115856) (lf 2040033) (lf 3162391) (lf 117661166649416))) (node (node (lf 40134925950981) (lf 4362592311) (lf 9076870068535266394278) (lf 3391835)) (node (lf 6509830161) (lf 1646665) (lf 62129856946225) (lf 13087408144)) (node (lf 15906250925) (lf 62127843385361) (lf 139105067049149) (lf 131953475846196)) (node (lf 1387141674136125460) (lf 6510321749) (lf 3408169) (lf 126458199326806))) (node (node (lf 936845489248256140) (lf 1441187619047702576) (lf 136905372803273) (lf 3391845)) (node (lf 55528894341157) (lf 1794255) (lf 811091) (lf 12080021539)) (node (lf 12819243183) (lf 14295916691) (lf 141304224751857) (lf 138550679928886)) (node (lf 16711606453) (lf 6510338135) (lf 3522869) (lf 138553766936676)))) (node (node (node (lf 1597575) (lf 12550824091) (lf 17248821471) (lf 3293511)) (node (lf 47832446984199) (lf 55530505183301) (lf 68726792429613) (lf 3441009)) (node (lf 127005875298439) (lf 1695823) (lf 16980549861) (lf 98967321215016)) (node (lf 132503030849705) (lf 16711950551) (lf 3416479) (lf 15033172035))) (node (node (lf 1543577607) (lf 8389107765) (lf 9003074083391570215076) (lf 3391829)) (node (lf 10478020867438598586380) (lf 47834058006599) (lf 7584210991) (lf 3441021)) (node (lf 1433763) (lf 16040714383) (lf 1007707) (lf 100067638165556)) (node (lf 3959857203) (lf 104576584825608357357961242) (lf 3293463) (lf 138551887888456))) (node (node (lf 112161729912964) (lf 4228309039) (lf 9076870067985174806694) (lf 3375457)) (node (lf 319523) (lf 44535120437257) (lf 1657386792661942320) (lf 15771762704)) (node (lf 15906349229) (lf 132505178595473) (lf 9445872513900345000124) (lf 12214362166)) (node (lf 1098981675319574692) (lf 6241820749) (lf 3522857) (lf 16644751446))) (node (node (lf 1543675923) (lf 1441187618913386528) (lf 1925227) (lf 3539301)) (node (lf 125906229469349) (lf 1679437) (lf 2056437) (lf 12885426211)) (node (lf 11745419407) (lf 51132995510293) (lf 141304224686273) (lf 116561118134336)) (node (lf 16711606441) (lf 6376087639) (lf 3473719) (lf 16644882534)))) (node (node (node (lf 1089541) (lf 35738222026805) (lf 6913040483) (lf 3424585)) (node (lf 2080595987) (lf 55530236715013) (lf 110016824868412175078228012) (lf 3539313)) (node (lf 26940786663433) (lf 7449731143) (lf 16443547829) (lf 13087604776)) (node (lf 132503030833321) (lf 2040023) (lf 3522821) (lf 15435874371))) (node (node (lf 4764852231) (lf 139101174472877) (lf 1612349146651181126) (lf 3539285)) (node (lf 104464276209806) (lf 56629748359175) (lf 132507192058063) (lf 3383707)) (node (lf 1417261) (lf 62127843434569) (lf 16980598971) (lf 109963242962996)) (node (lf 12550840499) (lf 1810525) (lf 3490079) (lf 126458065109076))) (node (node (lf 113810124972175) (lf 106115691307167) (lf 136905372803303) (lf 3490145)) (node (lf 1368227) (lf 1477224663142137864) (lf 9445818464107210014896) (lf 105563719991326)) (node (lf 4228259887) (lf 8265082710607389065360) (lf 8255299647) (lf 117659958689846)) (node (lf 34638307581975) (lf 139103322218709) (lf 3309867) (lf 15033262176))) (node (node (lf 14161240211) (lf 12953559217) (lf 1007723) (lf 3457383)) (node (lf 1368103) (lf 6241755205) (lf 2023651) (lf 13423108168)) (node (lf 1450033) (lf 1531274456545656852) (lf 141303956119745) (lf 126456722931776)) (node (lf 1482921) (lf 123710025097375) (lf 3375425) (lf 2031851)))) (node (node (node (lf 2483134469) (lf 35738221977645) (lf 1603340847750594628) (lf 3162443)) (node (lf 120409073901723) (lf 97926681079912863791333380) (lf 139104396091565) (lf 3539315)) (node (lf 1333091880732508168) (lf 14027448519) (lf 16577781943) (lf 123156577386536)) (node (lf 106114751733905) (lf 1745097) (lf 3326217) (lf 2031683))) (node (node (lf 13355835527) (lf 35738356244535) (lf 128108608413863) (lf 3473751)) (node (lf 4362346527) (lf 127007486189767) (lf 1080995317913600174) (lf 3539327)) (node (lf 4094009381) (lf 44535388905489) (lf 1711436586065690684) (lf 125356405981236)) (node (lf 1482805) (lf 6241869909) (lf 3211559) (lf 16644735060))) (node (node (lf 82208726765350394861289480) (lf 1581121) (lf 132506789388489) (lf 3228003)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 9445818463007429755056) (lf 125354929586206)) (node (lf 7449600047) (lf 5704933395) (lf 210014909087806) (lf 12214689846)) (node (lf 1396149973036613654) (lf 1826911) (lf 3391797) (lf 138553498501216))) (node (node (lf 46732801122323) (lf 581699) (lf 2056427) (lf 3195245)) (node (lf 56628540153895) (lf 100344827939109294114897932) (lf 2056371) (lf 15033720928)) (node (lf 62126769446959) (lf 52232641372183) (lf 3195139) (lf 16644571200)) (node (lf 16711688361) (lf 53332689952801) (lf 3506497) (lf 138554572243056))))) (node (node (node (node (lf 1597573) (lf 8254890043) (lf 1585320401323032608) (lf 3293509)) (node (lf 47832446984211) (lf 1728707) (lf 68727060930605) (lf 3342703)) (node (lf 127005338443943) (lf 15906480325) (lf 16712114405) (lf 2031651)) (node (lf 35737416572945) (lf 1108007568553951430) (lf 3318163) (lf 14228676692))) (node (node (lf 13221601413) (lf 8389140541) (lf 9003074085041039229092) (lf 3391821)) (node (lf 6241394709) (lf 125908377182341) (lf 7584211047) (lf 3375485)) (node (lf 1433773) (lf 16040714439) (lf 1024123) (lf 131952670539816)) (node (lf 8855301943827497320616) (lf 2040009) (lf 3211543) (lf 123158724870216))) (node (node (lf 40134926016521) (lf 4362592303) (lf 8781695141208057757862) (lf 3440987)) (node (lf 6510092321) (lf 44535120453701) (lf 62129722499121) (lf 109960827043856)) (node (lf 12684992677) (lf 62128917192721) (lf 139104127525053) (lf 16644472884)) (node (lf 1387137825643986964) (lf 6510321741) (lf 3424553) (lf 14362173526))) (node (node (lf 114361021636750) (lf 1441187619047702560) (lf 136905372803241) (lf 3424613)) (node (lf 55528894275589) (lf 1925327) (lf 811059) (lf 12080930868)) (node (lf 11879702671) (lf 14698602707) (lf 141304224751841) (lf 12885450816)) (node (lf 1581239) (lf 53332690001951) (lf 3359031) (lf 15435915366)))) (node (node (node (lf 1335443) (lf 16845856923) (lf 15101305041) (lf 3342663)) (node (lf 10256632915856606773254) (lf 42336097181701) (lf 110016824881924623630630956) (lf 3457393)) (node (lf 6715398561535624495238) (lf 5436465223) (lf 16980549845) (lf 100066832859176)) (node (lf 106114751783057) (lf 1843415) (lf 3449251) (lf 15033983072))) (node (node (lf 2617319431) (lf 139101174472891) (lf 9003074085041038983332) (lf 3424597)) (node (lf 86441664369572614550798358) (lf 56630151028807) (lf 7449927759) (lf 3506557)) (node (lf 1925295) (lf 8781650092566125265038) (lf 1007675) (lf 105565196386356)) (node (lf 3557187603) (lf 14832853147) (lf 3391773) (lf 117661971955796))) (node (node (lf 1171471) (lf 4228309023) (lf 132506789404901) (lf 3408225)) (node (lf 417827) (lf 1477224663142154308) (lf 1657386792527724592) (lf 131951059927056)) (node (lf 15906218125) (lf 132506252353741) (lf 9445872513899808129212) (lf 13087719478)) (node (lf 1499191) (lf 8389369941) (lf 3162411) (lf 138552827412566))) (node (node (lf 1812111379) (lf 12953575613) (lf 893035) (lf 3359079)) (node (lf 125906229502117) (lf 5436448837) (lf 2007267) (lf 12886237248)) (node (lf 16040452263) (lf 1531274456545771588) (lf 141304224555201) (lf 117660629778496)) (node (lf 2039991) (lf 6376054863) (lf 3506487) (lf 138553901154406)))) (node (node (node (lf 1409359877) (lf 4362575931) (lf 106993846205060452603936802) (lf 3457353)) (node (lf 3959676955) (lf 55531042086981) (lf 139104396091621) (lf 3359091)) (node (lf 26940786647049) (lf 5302181903) (lf 16443416757) (lf 109962437656616)) (node (lf 106114751766673) (lf 16711950549) (lf 3547567) (lf 15436636262))) (node (node (lf 2617434119) (lf 139100905971885) (lf 1612349146651181094) (lf 3359063)) (node (lf 122056462254222) (lf 56630687948871) (lf 132507192058031) (lf 3408255)) (node (lf 3288703013) (lf 62128917192783) (lf 1135045110511911098) (lf 116560312827956)) (node (lf 12550856883) (lf 53332555817045) (lf 3178789) (lf 14227955796))) (node (node (lf 96217938911367) (lf 105015911309471) (lf 136904835915977) (lf 3514795)) (node (lf 1859747) (lf 114912455614661) (lf 8892402629997261095088) (lf 109961766567966)) (node (lf 7449485359) (lf 1728595) (lf 8255168575) (lf 123157516910646)) (node (lf 1396149973036711974) (lf 139103322218701) (lf 3326251) (lf 15772418144))) (node (node (lf 115460667555987) (lf 17248559281) (lf 1941739) (lf 3506535)) (node (lf 30239724216359) (lf 7315497029) (lf 2023603) (lf 14227767331)) (node (lf 35737416622121) (lf 14832804037) (lf 1157561459784024256) (lf 12885778496)) (node (lf 16711590057) (lf 1008928926708973774) (lf 3408193) (lf 16912449643)))) (node (node (node (lf 2483200005) (lf 4362575925) (lf 1603340847750594596) (lf 3195211)) (node (lf 119859250946194) (lf 97926681115943859833552900) (lf 139104127590605) (lf 3252619)) (node (lf 1333091880732491784) (lf 14966989007) (lf 17249018101) (lf 125355600674856)) (node (lf 132504104607913) (lf 2040021) (lf 3408145) (lf 2031811))) (node (node (lf 13356032135) (lf 4362592315) (lf 127008828350631) (lf 3490135)) (node (lf 6509830175) (lf 127008023109831) (lf 1076488969238724782) (lf 86871082516496)) (node (lf 7315234853) (lf 62128917192781) (lf 1711436586065559612) (lf 126455917625396)) (node (lf 33538661834789) (lf 8389369947) (lf 3227943) (lf 138552693194836))) (node (node (lf 82209907429036952849055752) (lf 35738356260913) (lf 132506789388457) (lf 3309923)) (node (lf 29139809902597) (lf 1695949) (lf 1007715) (lf 131951999451166)) (node (lf 7449468943) (lf 6107619411) (lf 210014908956734) (lf 15772074038)) (node (lf 11437260579116744491030) (lf 53332690034775) (lf 3424565) (lf 15772450916))) (node (node (lf 3556941829) (lf 680003) (lf 1941613) (lf 3309933)) (node (lf 56627600613383) (lf 14027432133) (lf 1859763) (lf 15302156388)) (node (lf 35737416605737) (lf 1540282755446358086) (lf 3227907) (lf 138551351017536)) (node (lf 2040001) (lf 1585320401457348688) (lf 3522881) (lf 16913465468))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1942400c2b106fd 0x149c2af48038d42 0x201e1ac8380900b 0x1992404c4e10abd) (w 0x13b42a7480b8d56 0x1ad431b44ed8aa6 0x76a2a9c6110a9f 0x19d42f7843909ce)) (q (w 0x18f431f85910b26 0x164615880fd070a 0x1aa2406c6b50bcd 0x2046327880f8d56) (w 0x13bc21748138a76 0x3dc0eb44298852 0x174c0758125049a 0x15fc2bd85810b6e))) (q (q (w 0x1112217c0010af2 0x157240ac4f709fe 0x138c0ec4817894e 0x1ae42f788198abe) (w 0x18ec31f858f0b26 0x207627483809037 0x207e04581ab03b1 0x1aca410c35906e1)) (q (w 0x209635388238d6a 0xe02413c53f0abe 0xd6404583f11036 0x20ae26f85629053) (w 0x20b63be82010e21 0x20be2cc86b30ac1 0x20c62b485670ee1 0x94612882550265)))) (q (q (q (w 0x20ce1cf83a70f45 0x1eac41ac39d0f79 0xe943d348339066 0xe8c3d54837874e) (w 0x20de41b87db1073 0x18aa2d7c6ab0b5d 0x10d241dc6370d6a 0x1aac2fb482b9056)) (q (w 0x20fe0ff882c907b 0x1ca2420c6a50c3d 0x20b6416883f03f6 0x1acc421c6b50c99) (w 0x13aa423c405108b 0x1ca234bc5990d2e 0x157a424c1f503f2 0x212e2fa85990d66))) (q (q (w 0x213633a86910c79 0x1082427c80d0bb5 0x1aac316485189ca 0x18da42ac64f10a7) (w 0x215e1bf88439086 0x1952417c82f0c99 0x21662fe86558cae 0x20f42ee485b880a)) (q (w 0x217e293855a90bb 0x18ba430c017038d 0x178c0e348638d42 0x156a432c6330b26) (w 0x21a61bf886789c2 0x101a435c5930d75 0x21b6316858d0c9e 0x1d1a437c5270ab9))))) (q (q (q (q (w 0x2126424870d0402 0x157a438c85b04d9 0x21d62938873848a 0x9aa43bc6b50be9) (w 0x21e635985990bea 0x17d22d3c5a7011d 0xe9c3a3487b901a 0x179c0eb487d8e6a)) (q (w 0x220635a868890ff 0x220e28585050e91 0x16b2442c49709d9 0x13f42a545878b0e) (w 0x143c3de44f189e2 0x192c31145ad8a0a 0x221e09282dd0baa 0xc6618b831910d1))) (q (q (w 0x175a434c2130a99 0xdfa2ebc1250b16 0x139c21048899012 0x223629a81329117) (w 0x16a2447c85b04d5 0x129c2b045a98d3e 0x224e35585dc9123 0x1e7e384879f0025)) (q (w 0x22560f582010ec5 0x225e31986570bc5 0x6ac432c86506e5 0xe4c1d387cc9133) (w 0x1eac1ca87a49137 0x1a44318489d9136 0x10841b9889f8cd2 0x21de43b86b29143)))) (q (q (q (w 0x9b243cc8790ac1 0x21b41ba48a390ba 0x229e32b8632914b 0x198c454c6b50cdd) (w 0x22b6296855e9157 0xdca457c4e30abd 0x175409248b189d2 0x220644086b28bab)) (q (w 0x22d62b088b3899a 0x1e9245bc8090701 0x99a15ec2bf057a 0x1a8435648b990f6) (w 0x22f612282669177 0x7142ee858d0bee 0xf2429f48bf8356 0x230e293853e9183))) (q (q (w 0x14fc0eb880d0d4d 0x1cda462c527048a 0x7e439648c783f2 0x149c41348c983de) (w 0x232e12281d6904f 0x75a466c5990bce 0x1aa245cc2451172 0x171241ec267107a)) (q (w 0x4642eec5dd0d56 0x233e07081890386 0x23462e386a10bf1 0xc941d8c3b107ed) (w 0xdfa1fbc0bb016a 0x166431b88d387ca 0x235e27481c491ab 0x12cc16e88410d01)))))) (q (q (q (q (q (w 0x222246cc2471083 0x163c2c986b90c7e 0xf940eb85eb0bde 0x1a8431d4889848a) (w 0xdfc46ec6b911b7 0x138c274887311bf 0x9aa444c3e51112 0x1852470c0c10492)) (q (w 0x238e32886158d42 0x17aa472c40505a6 0x75c2f5c6b90d42 0x1a7c2bf48e78abe) (w 0x23ae00085d311d3 0x1094215814b0945 0x23b611b81328297 0x1a34477c6a10b8d))) (q (q (w 0x11fc06c84cf0232 0x23b2478c4250856 0x23a431042318462 0xffa474c2dd0002) (w 0x1aa429f48139026 0x204429f48ed8b1a 0x23ce0d581c29023 0x184a47ac8d50c55)) (q (w 0x21fa47bc62d0d56 0x139c0eb487f8b32 0x23ee0d581d691f3 0x108247ec0c704d5) (w 0x21142af48ff81c2 0x2dc105825a9203 0x162c2c4425b8176 0xdbc272841c8b13)))) (q (q (q (w 0x162e2c6862d0cca 0xffa332c1b70a05 0x153c35349038caa 0x241e32b863e920b) (w 0x38408c49098bde 0x14fc13088049217 0x193435386b90806 0x18dc31d85990b1e)) (q (w 0xf0c293835906fe 0x243612288fa84c3 0x243e1e2808306e1 0xdfc31b85990c56) (w 0xd642ccc2ab07ca 0xfac12788e69223 0x38421148e78a4e 0x100c42c82669227))) (q (q (w 0x215e42b8402922b 0xdfa48bc4e906dd 0x20f429f491986b2 0x246e42e8266907b) (w 0x2044201491d838a 0xb6426d87ba9023 0x24240ed42d98736 0x247e1e484028737)) (q (w 0x172c490c6570c31 0xd0408e82d31247 0xd1c20249258312 0x24a6148836e924f) (w 0xdc2431c8630d59 0x1ab4319853f09c2 0x177c2f1858f0b26 0x16042bf80008b27))))) (q (q (q (q (w 0x163c31783708aff 0x14fc0e286ad09d2 0x141c21245818b26 0xd6447a83708b1f) (w 0xd561aa84d28b27 0x177e39a82910e79 0x14ea317c5d70d0d 0x200c2e3463385ee)) (q (w 0x17362cb85cc8b8f 0xb4a2f8c5970be1 0x165c2f247358682 0x200e47581248bcb) (w 0x492475c8e3080d 0x188416e45d38ba6 0xdbc270853e8c43 0x23d62c6862d0d52))) (q (q (w 0x194c347c6910d1d 0xb3a496c4cf1257 0x24c61a0892f8522 0x242a499c0290551) (w 0x165c34a49358312 0x185a2cbc5ff099e 0x1cc0dd46178d22 0x6ee47b837280e7)) (q (w 0x24de2c6862d06e9 0x100a49cc4a1084d 0xf041b7493b878a 0x15ec2bc8000927b) (w 0x220c07087e48af3 0xf142c9457b8a0e 0x24fe34885c89107 0x21ae31f886b0ab5)))) (q (q (q (w 0x19324a0c35911a5 0xe6c1c1494391aa 0x9861f28260928b 0x1aa446149478e5e) (w 0x22f42c6c5f70b1a 0x25261f288568d53 0x574259823f0c5d 0xb024a5c55b0abe)) (q (w 0x130426d82d9063a 0xd043e542d9850a 0x253e444871a929b 0x46a4a8c507084d) (w 0x253415e495381c2 0x94c1fb42bd857e 0xe14421840484a7 0x210e444872e857f))) (q (q (w 0x101a2a0c5270a81 0x1ce24a6c26b10b2 0x23240fc81ff1086 0xaac07a83951087) (w 0x255e03a836892ab 0x1f3c441c0831105 0x256e308892e92b3 0x24924acc39512b1)) (q (w 0x1f2c3b786cb008e 0x1d4244ec71b113a 0x17b430c890d1262 0x17242e586910cae) (w 0x1ad42e145c9926a 0x253c38745e78bce 0x1f2c44487608c33 0x11c03386c29263))))))) (q (q (q (q (q (q (w 0x1b0e4448751124a 0x19447880270551 0x11c2e486cb0f86 0xaf4492839f0f5e) (w 0x24c40c486c30f4a 0xc7416f82850556 0x159426d42bd8652 0x43c30c8163057a)) (q (w 0xaac06a80f50402 0x2554220843f087a 0xe54160831d03de 0x20a215ec03f050a) (w 0x1db405d86d5049e 0x7fc1cf876f0e96 0x354088810f02d6 0xa141608329064a))) (q (q (w 0x7bc15e883f007e 0x1efa0b5c3a7072a 0x2554155839f12b2 0x16644aa416b82d6) (w 0x14243df87cf06b2 0x5ae1ca816b0a0a 0x160215ec1ab11cd 0x246c0e145098106)) (q (w 0x1726240853a8b33 0x5ac1e1822d0a11 0x14dc4ab85028a13 0xfdc05b820b00e6) (w 0x149c2844073850a 0x344317450982d6 0xc4c0ae84eb0966 0x504261821b0382)))) (q (q (q (w 0xffc2ad880508de 0x1ae434d853b0a7e 0x1a8432b86a70c9a 0x18dc31d863f0d6a) (w 0x149c1ac89410b26 0x94c3b641c18786 0xf241168811018e 0xe541d382c10652)) (q (w 0xfc142839f0db2 0x1ca129c16b07f2 0xe9c16082e50652 0xe7c3dc86d9072a) (w 0xfe401f828501aa 0xe9c1604073837a 0xc9401f8285072a 0x130e1cf87b8864b))) (q (q (w 0x1464129832500e5 0x149c28f8539087e 0x1eba039c50902d6 0xc961cf8253872a) (w 0x1ce284807307ca 0x836107820d0a05 0x1d4a107c3e50381 0xe7c15e87550382)) (q (w 0x5ac155843101ea 0xffa039c07307d6 0x7bc03941c18672 0x61c1364073872a) (w 0x77c4848382857b 0xaac07a884283bf 0x1722039c39500e6 0xf2440945098d5e))))) (q (q (q (q (w 0xd0428fc4810a4e 0x1e8c3d987bb07ca 0x80408745378f5e 0x14da2e4c03f01aa) (w 0x109a29bc37b0836 0x1ecc283814b1266 0xb0416f84a30a6e 0xb641bd8539050a)) (q (w 0xe7c01f837b074e 0x251a129c39f04a6 0x7fc033889d041e 0xc7426d839503f2) (w 0x10c41ca83a70582 0x5b407a82850556 0x58c083803f04a6 0x7bc2e48127025e))) (q (q (w 0x10f421f844100e6 0x248c168407382d6 0x5ae431836e820f 0x157a107c6b50cc5) (w 0x1602129c3f10492 0x107a16cc22d079e 0x218c29f443d89ce 0x20c1e78821087f)) (q (w 0x139421a4441845a 0x10fc1b844db8706 0x129c2ad443f879e 0x83e10786b28a6f) (w 0x1ae22c0c8b30ab5 0x106422445c98d42 0xb5230cc51908a2 0x22ec333462f91ee)))) (q (q (q (w 0x201c41d83708d67 0x1b5635586708d87 0x221a3ddc3270979 0x10e2409c4af0962) (w 0x154c168482989ca 0x132c350868c907f 0xfb444348438ce6 0xbcc243824b049a)) (q (w 0x132c2ae855b0622 0x1a8434486b9099a 0x10ec33786730d6a 0xc46253852701fa) (w 0x10da243c6890999 0xe0a337c4811086 0xd6415888211076 0x1054253866e9087))) (q (q (w 0x195c33b84388cdf 0xe0c0ef863f09ce 0x18fe350866683bf 0x11963d484650fe1) (w 0x19ca333c89f0839 0x149c2c045c98b92 0x19d634886748b03 0xdca316c6d50c59)) (q (w 0x177e16283590bbe 0x150a36ac4810a79 0x19a22a1c4230d66 0x125c2a546698d22) (w 0x1ace2a587f88d23 0xb522c4c5890001 0xac40ef489d808e 0xdbc05180ae913f)))))) (q (q (q (q (q (w 0x1a8431585b306e6 0xe0431b863b0d6a 0x10da2d9c3590522 0x6ec1684637882a) (w 0x6240c386ce8c77 0x17fe30085fe8d9f 0x105421c426984d2 0x61c36848b38562)) (q (w 0x19ce35086729177 0x1a8611a822f0265 0x1102361c3590d85 0x13e421648e78a4e) (w 0xa443f248f18a92 0x11e425f49098f5a 0xb0e14282c2897f 0xda2142c2850581))) (q (q (w 0xa0c1544287850e 0x43e06a810e8553 0x128a160c4790979 0x34c079436988ee) (w 0x128e282857a81e7 0x125225ec4790f75 0x11bc249449588de 0x124623784908927)) (q (w 0x412247c46f091d 0x3340814105819a 0xa7e13d829e8207 0xaea14ec27b0539) (w 0x32c07442bb84fa 0xa6e13d829a81d3 0x105a259c4710965 0x32c075441788e6)))) (q (q (q (w 0x15ee286893881d7 0xb623ddc50d11e1 0xfbc18c42d98106 0x204e23888128633) (w 0x2217c0cb085d 0x15f400045858b0a 0x62c180008afb 0x1c2012c5950049)) (q (w 0x173c09240718b46 0x4962e881248b07 0xb720b0c5d902c1 0x187c16e45958c3a) (w 0x173e31182dc8b47 0xbf216ec62505b9 0x18a418d42fd8c4e 0x174632183ac8637))) (q (q (w 0xeb22ecc6450759 0x191c1d6461d8c92 0x187e32e8416875b 0x105a311c661082d) (w 0x197c20b46258cb6 0x189e34c84ea882f 0x13aa314c69d09d5 0x1ad42d844eb8d36)) (q (w 0x58635a81608b63 0x174218dc6b50635 0x1aac17e45d18d6a 0x176635585d885fb) (w 0x1682313c6ab0c4d 0x195c2da45a18cae 0x187632b861c8b6b 0x1c2012c6010049))))) (q (q (q (q (w 0x1a8c2d240718c02 0x160e35185828b4b 0x19f22cac6a30b29 0x1a942be46018d4a) (w 0x49635281248afb 0x18922d1c6a50b45 0x1a7c2dc46258d4a 0x16fe34f85be8b73)) (q (w 0x182a302c69f0c09 0x1a7c30f460b8d3e 0x634280008c3f 0x1832303c64b0c0d) (w 0x192c2c2460d8c96 0x173e32585ce8b0b 0x16722e0c5f30b81 0xa0c009459d8be6))) (q (q (w 0x17ce38a80128507 0x4a321c7930025 0x1e1c00946458f06 0x19263b480128c8f) (w 0x4a325c78b0025 0x1e5c00946578e9e 0x19763c780128cb7 0x4a32fc7330025)) (q (w 0x4417540138d8a 0x198637982ea8023 0xbaa003c00705d5 0x1c0c330400d801a) (w 0x188e068862285d7 0x189220bc0d1082d 0x34430f462581a2 0x17ce37185f281a3)))) (q (q (q (w 0x191230fc6ff0c85 0x1be432346438dea 0x191e37786488c8b 0x195a324c6fb0c95) (w 0x1c0432d464b8dd6 0x196e37e865c8caf 0x4a32ec6e70cbd 0x222c0e140138d82)) (q (w 0x6b4401465f81c2 0x71406f8661835e 0x202c32f467d8392 0x443cf465f9126) (w 0x1a163fa8007001a 0x18fc21ec43d0385 0x14f435886ad0bca 0x76231fc0e10902))) (q (q (w 0x1a6e35e86998be2 0x11bc09d82f7110d 0x15fa34ec41f0842 0xe041c283610566) (w 0x1a8e40d88068d3f 0x137c2f08669083d 0x1204070863f0386 0x1aae45181c28d4b)) (q (w 0x1a92356c28906f1 0x157231fc63f09c6 0x13e4292844d094a 0x1ad6301829a8d4b) (w 0x1b061ae835b11d1 0xb52362c34105a9 0x22c40e246e791d6 0x2232375c89310a6)))))))) (q (q (q (q (q (q (q (w 0x516276854d028a 0x3e607c80ff1005 0x65e0cb818f0265 0xb72377c3e11159) (w 0x18da19bc337067e 0x11c4265433f81fa 0x19fc24a46f388de 0x211420144958b9e)) (q (w 0x1c561db83e10dde 0x100a399c1b303b1 0x14d42a6474f87c2 0x1d3e1dc874e8ed3) (w 0x75a3c1c0fd0871 0xf04443478789c6 0x157c1ff84ab0a5e 0x76a3c5c6ef0ac2))) (q (q (w 0x208c40c478f81f6 0x1e4e32c864d0be2 0x15723cbc4750a75 0xdba40cc15502ae) (w 0x124a446c27f04f6 0xbcc2cac5950cf6 0x1652451c46f0276 0x22b609d859588de)) (q (w 0x124a458c24b03ad 0x6c445848e98276 0x23ae239841e9163 0x75a478c4e70871) (w 0x11bc3cb491b82aa 0x248e01c84388f2f 0x18de0ab81530c6d 0x1082491c0371245)))) (q (q (q (w 0xccc31049318042 0x73427e854c9267 0x11d4238855a9273 0x251e297855e9283) (w 0xbe420e494f847e 0x24e6288893885f3 0x248a4aac5170f7d 0x11fc2a44957882a)) (q (w 0x1014189855a92b3 0x11bc475495d87d2 0x257e014828291d7 0x187a4b0c01f0235) (w 0x187e0038011001a 0x257a4aac51112a9 0x364211495f81a6 0xbbc179858a92c7))) (q (q (w 0x1a0e34184b292cb 0x12424b3c3e90abd 0x12ca33fc5cf0cfe 0x5fc2ea49698d0e) (w 0x34324496b82ee 0x25b63e48011000e 0x10144b7c8e305a9 0x9ac468811c92e3)) (q (w 0x25ce113881091a3 0x99a4bac5ff04cd 0x253c443484b9096 0x25de29a8550929f) (w 0x9e24bcc5330d09 0xc5421c497b8346 0x25f607e8415067e 0x156a4bfc24d0ba9))))) (q (q (q (q (w 0x14d42a54981894a 0x89424685429307 0x149c408422581ba 0x150e006895e891b) (w 0x20f24afc5f10cf1 0x173a41ec3c9044e 0x18824c2c3e907c2 0x170a4c3c3e907c2)) (q (w 0x23342e1487f90fe 0x262642c8402919b 0x6660cc81910265 0x7624b7c96f07fd) (w 0x43a4c5c5f5101a 0x2636224844302de 0x21e24c7c85506e9 0xdc24c8c24907d6))) (q (q (w 0x2656201899390aa 0x156a4cbc6550805 0x10724ccc403108a 0x1e124cdc28d0916) (w 0xaec167488d911a 0x19ac453836e933b 0x268608081da933f 0x9f413d82cf0f01)) (q (w 0x26961a184049347 0x1ada49dc0c71275 0x125c2a449a78c4e 0x26ae35d85609353) (w 0x10724d6c68f0999 0x8b441349af88fe 0xabc21a48278792 0x24ac20344a98952)))) (q (q (q (w 0x180c14e49b1899a 0x12842a8429d8af2 0x12b429788868c07 0xdfc2b0855f062a) (w 0x20024d9c54f1046 0x3bc21348299052 0x1cc22244998932 0x241c4d540738886)) (q (w 0x10124d5c801094e 0x24a24dac0c107ce 0x109a41dc8011076 0x10642c749b78832) (w 0x26ee23f89b988a2 0x100a4dec2b10709 0x106403949019202 0x156a4dfc51908a2))) (q (q (w 0xc6418d49c18956 0x208c2a784ab055a 0xc6e42684348633 0x136e2a788a909b5) (w 0x15724e1c61105a5 0x199c1b945c98b92 0x271e20a841e938b 0xeae1d483ab06e1)) (q (w 0x7624e4c1ab0389 0x88431f49cb848a 0x17b433a8438939b 0xf94122881a939f) (w 0x1e543c1871293a3 0xd043cd845508ce 0xa0413d827d059e 0x8e2233c6750c2e)))))) (q (q (q (q (q (w 0x5ac46149d383f2 0x24ea0b5c3cf044e 0x225c0e2493b87ca 0x22f606388bc93ab) (w 0xd4420849d7843e 0x20c0e249d98ad6 0x277646a861093b7 0x9ec13f808306e5)) (q (w 0xa0413e878293bf 0x278e153837893c3 0x1a5a34cc6990c81 0x2796140827f0a4a) (w 0x19b24f3c5ff04d9 0x176c0e249e98bca 0x99a4f6c69713d7 0x61c135498b9316))) (q (q (w 0x149c4d3887493df 0x27c60d58626934f 0x109a4f9c5b50bdd 0xe943c649f5892e) (w 0xb3c1fd836e93ef 0x153c49088a71232 0x9f447f86630cd6 0x19ae140827b04fe)) (q (w 0x21d2444c0fd1111 0x15cc3b3887587ca 0x15943d088d311ba 0xffa46ec27f04fa) (w 0x14344d449f98662 0x2bc4f981d89353 0x27ee11389c893e7 0x3644f285db0385)))) (q (q (q (w 0x125c10984270a92 0x27960d588850a1a 0x1a424c1c4971305 0x27541b946918a1a) (w 0x11544f0879493ab 0x272e0d589ca93c3 0x1e7216cc52705b1 0x268a4fbc3f913ee)) (q (w 0xe9c3c0834113ba 0x27dc3c6827f04fa 0x27f60c484cc93bb 0x27764ee83950f11) (w 0x1e12423c8470ac1 0xf944d349ff8712 0x27dc3c6828104fe 0x269e3c4874d0356))) (q (q (w 0x141c398866b0f21 0x1e044fb878d0a16 0x1e141ca8789074e 0xe544d3450b873e) (w 0x7e439881ff0ece 0x9fc13e88d48ecf 0x27dc3c683950f12 0x152427c89e4934f)) (q (w 0x269c315888d076a 0x1e443b387a1092e 0x1e040fc87310cd6 0x23741cf8785074e) (w 0x27743cd83950f12 0x142c3a689f70f1a 0x24841fd89a28a17 0x18f433b88011252))))) (q (q (q (q (w 0x27843ca87910c62 0x142c22a845b08ce 0x1e6c4fb878d04fe 0x1e141d3878113ba) (w 0x1d341ca8789073e 0xfec100871287f7 0x31c13343fb8f3a 0x142e0f7879c88cf)) (q (w 0x9fc13e83e706fd 0x142e28583fa8cd7 0x191233bc81d03b5 0x1ee400680070022) (w 0x5a60b482c08e9b 0x22cc158811305a1 0x199628e86648ecf 0x1e06125824d110d))) (q (q (w 0x51c3c2c02901e5 0x152427c84270b1e 0x1e462b28497110a 0x1e561e185271331) (w 0x1afe06480c10d7d 0x1e6e03e80850b11 0x4ca04fc20b013d 0x15342a4814d0412)) (q (w 0x82633081c4829b 0x230204fc09f016d 0x3aa05bc527045a 0x16142dc808d0f1e) (w 0x201a105c5d50ba6 0x76c2f7890707ca 0x17bc48388068b73 0x178a330c81f0116)))) (q (q (q (w 0x193449d488d932e 0x23061f288070a9e 0x1bda46ec3c912e5 0xa4421046f7873e) (w 0x25ce1a880669243 0xe02433c8670701 0x3bc2bd439b8736 0x265e0fc870681df)) (q (w 0x156a4d1c0c5124d 0x70a4d3c52707ca 0xf941ff49dd8bca 0x27960ff870693c3) (w 0x17a44498083038d 0x32c06780cd121a 0x265c37289e50dda 0x32c0f786e88197))) (q (q (w 0x19e2065c6f70e0e 0x32c38340cd8bca 0x33e29686268197 0x257418784e111a5) (w 0x1ba644b83708dcb 0x105a376c0290551 0xa0406844178502 0x188e140862281a3)) (q (w 0x1ca140c2810c49 0x14344c140738a32 0x131e26388a28c4b 0x20f224ac46f0929) (w 0x3044c846f7818e 0x1e4628387908e0f 0xc62352c4f30d49 0x13d4225431987de))))))) (q (q (q (q (q (q (w 0xbc44b24447888e 0x13d622d87908897 0xc623c8c3e51355 0xf0416e4319866a) (w 0x105447f483d876e 0x150e00885429147 0x80c03689231005 0x4640e381c302aa)) (q (w 0x17342f288fb03b6 0x32c07e81ab0be2 0x46409c81c282ab 0x6ac2e685e502aa) (w 0x21fc08c415581fa 0xcfc07e863702ba 0x248c03685848c6f 0x71c21081db0042))) (q (q (w 0x170c449880b101a 0x73c1fd81ab0b8a 0x32c07e80e1082a 0x179443081549007) (w 0x5560e783fb0356 0xa6c294835d0c51 0xbdc26288e90b0a 0x107c34e801b0592)) (q (w 0xc40aa866d0842 0x19ec401811b0232 0xfec2ea85830c0e 0x3f421c897d039e) (w 0x3840d58637082a 0x14a6065833f08e2 0xd8e29883630c51 0x14ac14d86c10c51)))) (q (q (q (w 0xbdc31085950c0a 0xd6c35a429b8196 0x14c41b186290af2 0x131409d85290536) (w 0x108420f82c905ee 0x73c1fd81550cda 0x46419f847112fa 0x3f421c811b0062)) (q (w 0x3420aac0cb082a 0x57410185d31026 0x14ec402855b0282 0x189c2ec86bb0f2e) (w 0x201c31c8907101e 0xfec0d9808700de 0x1be0658359039e 0x20140a0820312fd))) (q (q (w 0x203c35d87970a76 0xa6e0658639120e 0x250429d81410ba5 0x189c34b86b70d4e) (w 0x32c0e88203049a 0xb74050861c86c7 0x1adc35d880f0f2e 0xac431183630abe)) (q (w 0x162414d837f055a 0xfec046857f0b0a 0xeb21b1c0cb039e 0x124425585cf0142) (w 0x80c12685830cf6 0x14ec402855b0282 0xa6c40786bb0f2e 0x201c31c890711b6))))) (q (q (q (q (w 0x73c1fd806f06c6 0xa2c149829106b2 0x188c34b406f8196 0x21c0e885890143) (w 0xe0440282b30562 0xfec2a7882306fe 0xdc214dc0cb039e 0x1a9c315853f00de)) (q (w 0xd6414882930536 0x188c24084b280df 0x50427585d70d0e 0xac40e88203049a) (w 0x250429d853f055a 0xdfc1c088050ab6 0x229c2a788230d5e 0xd64037836f0c56))) (q (q (w 0x39c0e3406f8196 0xa6e317836e83a3 0x72214ec0cb0539 0xed41098371112e) (w 0x1dc21b1c5490a96 0x18b445943ad874a 0x19a43b384208923 0x18ac31888a90c2e)) (q (w 0x13ae20a83591252 0x19da298c30709d9 0x1bb22ecc80d0a9e 0x181e2138605860a) (w 0x24a41b9879b1079 0x27a4210461d8196 0x23e421b4629838e 0x10d615884348c5b)))) (q (q (q (w 0x1f7c30f462f882a 0x127411b84ec8c3f 0x19de1588382846f 0x139414684830839) (w 0xd9e1b383868d0f 0xe1e04381b303b5 0x214c1e5863306dd 0x65c3634633901e)) (q (w 0xd1e1a083470f52 0x3400380110025 0x13844e040138d9a 0x133409d84948d3b) (w 0xdc048413b8992 0x221a048c1d903ae 0x108420f82f7090a 0xfb42ad42f78196))) (q (q (w 0xfbc44344c98a5a 0x99235ac0cb07da 0x100a363c6b10bfe 0x252a178c40505e2) (w 0x32c18847678196 0x1e2e065878a8623 0x3e233ec0cb0cf9 0x32c2bc40f98196)) (q (w 0x606580008af3 0x1b022bec0cb0af9 0x32c2c446c18196 0x15fe065857e8b13) (w 0x17522c2c0cb0b09 0x32c2eb45d58196 0x174e06585d28baf 0x4922c1c0cb0b05)))))) (q (q (q (q (q (w 0x32c34f41258196 0x1e5e065894e8d3f 0x25aa409c0cb110d 0x32c4d948618196) (w 0x1e06065878090ff 0x1e6a104c0cb0411 0x32c105479b8196 0xe7c1c587cc8197)) (q (w 0x22bc060891c8417 0x1622443c24907d6 0x1e405780b10066 0xc4c16e807f0146) (w 0x11c4201840505e2 0x17f432a85f50b62 0x304133879d0067 0x9241f586ef0ac2))) (q (q (w 0x27fc3c440a3910e 0x153c429866b13be 0x99c2fa85f70066 0x30437788870146) (w 0xce1f582490ac2 0x1af2051c79b05b9 0x304124803312ea 0x2be2bc859a8067)) (q (w 0x2c607585850b75 0x1332189c3411169 0xf942b045b18682 0x1c006865a8cd7) (w 0x14fa3c4c7d70022 0x214c4078371014a 0x149c3ca89a70d6e 0xb723cac3e506b2)))) (q (q (q (w 0xe418788878b12 0xffc010829700da 0xdc41b7837f100e 0x1aec42988db0caa) (w 0xf941ac86b70d72 0x9b411e8860861f 0xab416748b584ce 0x31c48f48e98666)) (q (w 0x14c6182853091f3 0x152c276853307b5 0x247607081c691ff 0x70c0e2801f0161) (w 0xacc3cd86228163 0x15f42d3491f8562 0xf8c1ef86208b4f 0x253e10f89da9297))) (q (q (w 0x1ae24b2c28b110d 0x3f42ae811911de 0x1f5a4b5c527094e 0x43c2264975874a) (w 0x11f4286854a92fb 0x1bb4213497f88ee 0x11ec23b82e3084a 0x1b340d187f09307)) (q (w 0x2646070811e8d9b 0x11e4222803f0885 0xf94037499788f6 0x14142a549ab8a4e) (w 0x270607e88fa9367 0x221a4edc4a70b61 0xd524efc087011a 0xb9c17184790346))))) (q (q (q (q (w 0x149c40b49e588ee 0xa8c289842493d3 0x26ca151c47b08ee 0x260a289c47708fa) (w 0x134c16d89e5072e 0x15cc283845b0b1e 0x1fd423d847708f2 0x141c1c489829367)) (q (w 0xa8e23082a293cb 0x163c21381f30f09 0xf942c0834708c2 0x4c4381812b02ea) (w 0x1186283847b08ee 0x11844fbc39512d9 0x1fd417482e705c6 0x1f7c4d987f1094e))) (q (q (w 0x10d2230c7f512ea 0x22a40e289ff89ce 0xdc431a862b0bca 0x1ee43d483590106) (w 0x25fc10983d50742 0x11f423b8549076a 0x240c34943d58a0e 0x1ea2481c5b10682)) (q (w 0xf6c1f289030546 0xba417382e30f12 0x152425383d5076a 0xa8e283847d08ee) (w 0x25b41c6838907b5 0x8cc2a487430546 0x5d423087f912fe 0xba417382e308fa)))) (q (q (q (w 0x9dc4d987f108ee 0xa8e3ef87f50a0e 0x18dc0a0821b0ba9 0x22a40e1841f1006) (w 0x17142e188931016 0x6ac3fc80e10232 0x1d7c289874301fa 0x9dc0f4827503e6)) (q (w 0xa8c20a846d02ea 0x50429442a38e4a 0x6ac4e081c30496 0x170c454880d1126) (w 0x3842e2880b083e 0xba44fb4389882a 0x1fd41eac2e305ce 0x13ae14884ea88c3))) (q (q (w 0x1fd231bc3890231 0xe941ed42a38546 0x11dc2a482e905c6 0x1fd4282856908fa) (w 0x200e3fa839f0ff2 0x4f410183a91025 0x12a40ac853b083e 0x19bc240899b0daa)) (q (w 0x149c3cc846d082a 0x1f2415882ce827b 0x118c2c789e50512 0x566162847b08ee) (w 0x15740ac813d0c3d 0x203c45488230c2a 0x1a2c344868d1016 0xb8c1a28581099a))))))))) (q (q (q (q (q (q (q (q (w 0x149c25382e905ce 0x5661d387a8827b 0xba41738013027a 0x5d43fa87f105c6) (w 0x200c151819f033a 0x4f62ee811e8027 0x6ac08f85dd0385 0xd0c366419d81c2)) (q (w 0x1ea40988703068e 0xe940398788833f 0x11f428285488547 0x147c30f434788ee) (w 0xea617382e305d2 0x15a41a3839f07b5 0x67c1f283a90ff2 0x115c3f883a50f12))) (q (q (w 0x1fd4151845508a2 0xba417382e308f2 0x118400987e908f6 0x109c3c284248027) (w 0x11ec23b812b033f 0xba604383808547 0x1f5c2b8835109a5 0x11dc23c80730753)) (q (w 0x6940d387f508f6 0x1186009812f0256 0x15fc1de83cd0c41 0x11b627488ca88c7) (w 0x1fd2254c1131195 0x4ac0d3846108aa 0x1fd2230c013025e 0x1cc3fa451f88b2)))) (q (q (q (w 0x118428f847b08f2 0xe84142451f8fae 0x11644cb8443071a 0xb9c23c87f50a32) (w 0xe3628f846108f6 0x1fd2074c01f01d1 0x15941aa43a1874a 0x9843f887f90342)) (q (w 0x1ea41ac82b10f22 0x11e41ca83a70f92 0x1de423b82e705c6 0x1f5c1c687e90026) (w 0x1ee40098779048a 0x85410e85d68343 0x6840f5875e85c7 0x20020d0c3a10fea))) (q (q (w 0xb9e2a788231012 0xe7c0d043558bea 0x217413241a18fea 0x3f407086368743) (w 0x134c1da89f888b3 0x1fe43268565068e 0xac440082610a9e 0x1f243d483e506b2)) (q (w 0xe7c1ca83a70f72 0xe343f4847708f2 0x4ac0d380130ef2 0xea40d0812f0026) (w 0x69c0d2847708f2 0x4bc009812b0342 0x6962c4860e8343 0x1f7a1a3c2911145))))) (q (q (q (q (w 0x1fd21d4c1c301c2 0xac441441a18342 0x12e057804a88c3 0x75a057c08b0b21) (w 0x17c4454851f91e2 0x22240f7875e8ae3 0x1de415883a50fae 0x1194392838d0fd2)) (q (w 0x4c09581a70982 0x4841ea81a1025e 0x88435940138342 0x48623b847d0426) (w 0x1182009c0130fe9 0x25420d0c54f1152 0xa8a0d3c47b08ee 0x265c08742a38a0e))) (q (q (w 0x274a1c6c519088a 0x7fc28981310256 0x22ac294412b8ff2 0xe32098c0e1138e) (w 0x4be23d812f08f2 0x18fc115821b0261 0x1fa415187df0902 0x7f43a18725025e)) (q (w 0x69a098c75f03e6 0x19bc4b587df01b2 0x4bc0c487e901fa 0x1de412282010e4a) (w 0x13543f8812b0262 0x1d7c23b84790026 0x129c3ca401383de 0x11ec23c80730fd2)))) (q (q (q (w 0x1f5c1e185730fe2 0x4c2b487f90aea 0x4ae1ca87c90986 0x20043ef8553125d) (w 0x1ea44c183410562 0x24ea097c7b906b2 0xe9c09741318caa 0x11ec23c80730fd2)) (q (w 0x1f241f285650fe2 0x159c3eb8505072a 0x562009c39f0026 0xe7c3dc82610562) (w 0x1cc3f487f90ef2 0x11e4095801308f6 0x4e4ba83950f92 0x23e2095c34113c1))) (q (q (w 0x9b2097c6bb0caa 0x120c40941599312 0x207434d41a7890a 0x86e431892883fb) (w 0x237c29b422b8a76 0x139433984348547 0x129c29b82a30d72 0x213c0e142a38562)) (q (w 0xf5607081c2871b 0x27043f484510751 0x17d42fb880d1126 0x119636386d48753) (w 0xe32161c03d0585 0x1fa43ef89c101c2 0x804392845508b6 0x148c2908121048a)))))) (q (q (q (q (q (w 0x6ac0ff87790026 0x7bc3af81f90e86 0x6241d48264871b 0x4840d5838d0fe2) (w 0x1d7c3928743048a 0x7bc10081f90ef2 0x4c290852303fe 0x48614883728027)) (q (w 0x75a1c6c0d90859 0xfb41bf43a98362 0x10e223bc2b106be 0x1614430447981f2) (w 0x3740bf811e88f7 0x38c14c842088fb 0x17e055805e8987 0x144e2e980fb0afd))) (q (q (w 0x174a290c18904c9 0x4942de4523895a 0x91c11f85d48a53 0x4e00987f48a77) (w 0x19f22b3c3590c65 0x10da2bac1c901b6 0x129c29b843789be 0x160607e81a08a6f)) (q (w 0x15fa2eec0c7080d 0x42d5461f811a 0x50426740018122 0x16ae14888508283) (w 0x243a319c0c913dd 0x175231bc94f09d2 0x2a4132463f81ba 0x29605282648cdf)))) (q (q (q (w 0xdba34dc08d0b11 0x217a17cc29705f2 0x1ace1f7837f062a 0x412363c52d0d2d) (w 0x54e08d811f02a6 0x157201dc03b0235 0x3940e446cd848a 0xef41b846d5843a)) (q (w 0xa4c15688868e07 0x81e10386968e4b 0x13b449c847f12c5 0x118e04084628e87) (w 0x47a3afc01712c1 0xb7200fc017003e 0x5e42e947798516 0x36c10e81c882f3))) (q (q (w 0xc5429682dc8f13 0x1b1a3c8c5610abe 0xa441458725123e 0x251a363c07d06b2) (w 0x36c21747958496 0x1023ccc0e10356 0x80c2af404180a2 0x5ec2e942038a5e)) (q (w 0x6040bc47a98306 0xb742e0810482f3 0xa720c0c2ad0562 0x17061b8837305ea) (w 0x9923bcc77906dd 0xacc39247b983aa 0xc401d47258516 0xdc016811a8077))))) (q (q (q (q (w 0x1a5a01dc03b0706 0x8a40e441bf837e 0x156421d47c981b6 0x2823ebc0fd1382) (w 0x76c0ec80fd0aae 0xacc02182d08143 0x1fa607e843a8fbf 0x1092231c07b08c5)) (q (w 0x21c39947f1889e 0x3ce25080f28e67 0x4ca3f8c4190fe1 0x4c12841338026) (w 0x52e009814a84a3 0x8c2350c0130d41 0x4c00342318026 0x5160098144800f))) (q (q (w 0x320cbc013032d 0x4c008400d8026 0x66600981988023 0x150a0a6c0130299) (w 0x6c434b40138026 0x45445881788a87 0x12e285857f0096 0x169a08ac1b1040d)) (q (w 0x150a0bcc50b00da 0x62426742078a56 0x150e12085d48a57 0x24a234bc5850c7d) (w 0x1a3c26547f590a6 0x16404f80ba8ff3 0x2c409b826480b3 0x8742ea409f8386)))) (q (q (q (w 0xacc1c140b1842a 0x176055805c826f 0x4ca09bc08d026d 0x4ca0c6c18d032a) (w 0x5e20cac25904ae 0x3940e14257810a 0xa644434803843a 0x118c2c487789053)) (q (w 0x213e163813a8ef3 0x1de6040807b0ef1 0x2592081c15b0205 0x14b43bc48518526) (w 0x33e31180ce90bb 0x202c429841505f1 0x15ac1a5841090c7 0x206640c82648697))) (q (q (w 0x1582451c5e5129d 0x33a081c8fb0206 0xa4c14888510b12 0x22ae0cc8278819f) (w 0x19da458c4bd0889 0x24ac26648df909a 0x8601086c491e3 0x264a47cc3a50e75)) (q (w 0x240e1ac893b078a 0x10fe2938227087d 0x20da48fc3c50d85 0xfd4342492b87f2) (w 0xd2e1fa834a925f 0x21b6494834110d9 0x214c40582f90f21 0x20432784df0b12))))))) (q (q (q (q (q (q (w 0xf9418789490abe 0x914481893b0e2a 0x23406383c506b2 0x1de217cc8c1010e) (w 0x15ac4d4430f87da 0x5960b280ba9183 0x26aa10dc21b0a7d 0xc1c1b449398786)) (q (w 0x252a4a3c42b084e 0x31c43649518afe 0x267c210486d878a 0x258e42a892892c3) (w 0x24a44b2c8550255 0x25d61f2898092d7 0x86a4a1c9430255 0x2134317497f879e))) (q (q (w 0xae408081de8c5f 0x199e333836e909b 0x199c45384df0a11 0x23a2240c48106de) (w 0x2122284c3190c22 0x111c3f646678222 0x260e00d83729303 0x20fe09b82b3107d)) (q (w 0x52a4c4c3ef10a1 0x1aec41549938552 0xdfc31e89070cea 0x20ae15b83ef095e) (w 0x7624cbc3a50ead 0x18f42f8867513fe 0x226233bc6770c82 0x239c333499b81ce)))) (q (q (q (w 0x8241238818933f 0x17940e486d501ce 0x1bac2fb86b70c6a 0x267c3ff420986e6) (w 0x10fe041843e9033 0xdcc45081bf0c55 0x20661d28818837f 0x10fe1ac843f0ccd)) (q (w 0x253a4cfc2b3110d 0x7642f489ab9126 0x201a4d9c1ab048a 0xf0c1f288c3120a) (w 0x18be3178800920b 0x20ea4e9c0831205 0x274c333483b86b2 0x27964e987dc93c3))) (q (q (w 0x10fe333843f1032 0x6ac4878897129d 0xf9c12186609033 0x198625588128487) (w 0x20b2240c2910901 0x10fe21f88978222 0xdc445386af016d 0x27be1e183590106)) (q (w 0x18724ddc2891375 0x142436282cf0062 0x200426f831a93ef 0xf9418dc2a30562) (w 0xe9c3d649f9894e 0x230c412887493ff 0x96612c81e09403 0x21561b8885507fd))))) (q (q (q (q (w 0x1f42501c21f13a9 0x20c3334a05874a 0x6ee0dd86c4940f 0x185c217801905a1) (w 0x18c410e82150be2 0x22641b989d50c6a 0x14b415140198356 0x21c00c885107da)) (q (w 0x129c4158677011a 0x19de12283590562 0x203441185bd0205 0x71c14985db0afa) (w 0x40e12281ab1132 0xdca2dec9d30fb5 0x214c0e385c10046 0x165c13245c19126))) (q (q (w 0x226602a80668b2f 0x1ccc09b870310a1 0x20342a78319114e 0x253c4ea85db0bc6) (w 0x1fec1228083043e 0x10fc1ac87db0ad6 0x6ac088882d0f3a 0x20643d58667112a)) (q (w 0x199c088882d112a 0x874075470386b2 0x1c92075c1c5038e 0xa5c4144a09876e) (w 0x1c0c16288369053 0x266e14c899a8e07 0x20b444a88190e05 0x1c0e33383590222)))) (q (q (q (w 0x1f6a34cc699100d 0x282e3be856f07ca 0x139c27181bf0411 0x280a0dfc1af1052) (w 0xf5c342420990a2 0xa4441b482987a2 0x7ac3b181ab1406 0x199c1ac88970106)) (q (w 0x40415c8944912f 0x225e1f288968573 0x20e2506c2850899 0x18e442983730522) (w 0x225c5038359100e 0x1e4448c48398fb6 0xa642a788230b12 0x253c4ea85db052e))) (q (q (w 0x9140468087043e 0xd640f587630356 0x20e444b879d0cce 0xa5e088882d140e) (w 0x150a41cc79b1079 0x2784416423d847a 0x225214bc111052e 0x25e22a1c6671366)) (q (w 0xd2e1a588c1069e 0x178c45383ab1311 0xa4c2c285bb01d6 0x21c5038a03106e) (w 0x150c44a81ab011a 0x1e74333811106b2 0x91434c40eb852e 0x14d40c643ab8356)))))) (q (q (q (q (q (w 0x125c1a588c109ba 0x27520c6c70908be 0x36410f842b0512 0x1fb4081841908a6) (w 0x6343fd8a070cee 0x6ac3ce811106b2 0x1b8441b8087011a 0x14343ed83ab0116)) (q (w 0xa5c3f180eb112a 0x3ae21f87030cce 0xed404186e9129d 0x22540d580eb0207) (w 0x444416866706b2 0x3ae088882d13c2 0xb3a0c6c0c9124d 0x129c18d42978566))) (q (q (w 0x185c14b861c8637 0xd6431c863d10a6 0xcf402442978522 0x166c16e82d1059e) (w 0x26ac2bc85890c26 0x142c42880191336 0x21c1be833d8356 0xfbc1f689b3011a)) (q (w 0x281c333811106b2 0x158c219890c8697 0x14b42f886bb0c4e 0xcf43208639120e) (w 0xcf6158882b1232 0x3ac0f6834b132d 0xeae0f683fa8697 0x188a104c1ab0411)))) (q (q (q (w 0xa4c14884338b12 0x87c229c9d513da 0x228c32045438a5a 0x150c10482ad1232) (w 0x21c0468a0706b2 0x199c12281ab0d32 0x1a640468087067a 0x7b44cb81ab048a)) (q (w 0x281c333811106b2 0x20dc1a580eb0756 0x552104c66713a6 0x18a42ed82991152) (w 0x38420a8389038e 0x37c3cc42998356 0xae604682b8867b 0xdfa1a5c3a50e39))) (q (q (w 0x20342a788a90fae 0x38414888648757 0x153c39288d28a87 0x275422985db0a5a) (w 0xdca229c359038a 0x229c46983711412 0xd642ed85e30a9e 0x17c408a833c8af3)) (q (w 0x243c08ac6350c56 0x71c06f85890c46 0x21c04684530af2 0x247c1ac81ab0a86) (w 0x229c487445387ca 0x10cc08a459b8bc6 0x17940e281c701be 0x71a08ac1ab0c6a))))) (q (q (q (q (w 0xacc4a244338b36 0x9342eb459b81f6 0x2840e287c9040a 0x17c42f2807103b2) (w 0xdc436186350c56 0x2512038c1ab06b2 0x111422180f50556 0x12c45389828143)) (q (w 0x71c08c811b0bc6 0x17144e0824b067a 0x6ac28585c10bd2 0xa12025c29901fa) (w 0xcb412d4205807a 0x1862195c4bb0656 0x5bc0b8817307ee 0x114c1d644bb8582))) (q (q (w 0x1c4404183a70ed6 0xed444244538402 0x7142c9877b0426 0x12c2bc82b113f2) (w 0x142c1f2839b010e 0x3f41ac81ab0572 0x20c1d682990ee6 0x8040ff871108a6)) (q (w 0x258c1ff44538a16 0x164e1a1889c8af3 0x16ee1ac896506e1 0x7bc3a545c1878a) (w 0x1cd2229c45303fe 0xd644b5461d808e 0x1d12313c3c50c47 0x199e39f873b13f2)))) (q (q (q (w 0x7fc374c1f90e5d 0x20c219445388a6 0x12ee19584ba8867 0xe6c04380830095) (w 0x1dac04185c08097 0x15943bd872f074e 0x7e422988310ad2 0x170627388a088a7)) (q (w 0x150e07082910a86 0x1a62381c27b10a1 0x27123ccc3f1049e 0x7fc3bb47d78522) (w 0x71a229c4530eef 0xd642194895867a 0x3840f387630356 0x3ac39481f10e8e))) (q (q (w 0xb442a989188867 0x225e04185428aa7 0xd6444b8433106d 0x7c43a380eb0e52) (w 0x21c08a443388a6 0xf1444186c30072 0xd641f28083121e 0x1d8c07587290a16)) (q (w 0x114c0f8874703ce 0x22c3cc48838866 0xaa411a85308f33 0x109421380290f0a) (w 0x10642868497089e 0x174c06889f08053 0x17942a687c90a4a 0x18e4125824d076a)))))))) (q (q (q (q (q (q (q (w 0xe0434c86c30c82 0x1a6604181ab06b2 0x20c41080710229 0x1c61ac81ab0b36) (w 0x4cc05d816704f1 0x1534250853504a2 0xf7403883b509da 0x1c62b7850d0d32)) (q (w 0x1534186849f12f1 0xed41de885109da 0x21c08a837106e6 0x1c241ac8071011a) (w 0x1b84041856f0a1a 0x79c3b181ab0f32 0x1c60f887470fc6 0xe0c2ac83ef109d))) (q (q (w 0xa2c1ac81d9100e 0x21441f78918822b 0xef408a80870e4a 0x1a3c453813706e2) (w 0x17842f1880d0a9e 0x84c4ea81c50bb6 0xa43fd808300e2 0x1f6c2b78837058a)) (q (w 0xdac21987e31106 0x1fb4285853906b2 0x1d1c0d580eb0e52 0x114c0f3876303e2) (w 0x1c6496812a8053 0x45604680fb0735 0x10aa0b3c1ab0f31 0x3ce286842501e6)))) (q (q (q (w 0xa84009834909b9 0x109c21285330332 0xa8628689f48027 0x1a4431284f90025) (w 0xa2009c4970a1a 0x552014c4530fe6 0x202c49f86750986 0x38420a85e90bda)) (q (w 0xf9402543498356 0x3ac39480fd106e 0x1d1c0d582b90fe6 0xd640f3876303e2) (w 0x14da025c4530052 0x22521c1c8a91046 0x17c44e080830496 0x1fcc253843b0cf2))) (q (q (w 0x3f44a280870572 0x1d8c1d585db0356 0xe6e1ac82b103ce 0x22141da80831041) (w 0xd1c3f1839b0ff6 0x1d8c1d5862b0cc6 0xe6e158835903ce 0xe6c219c0eb0e51)) (q (w 0x1fcc02580290a16 0x7c43a3439b88a6 0x176a1cdc4530736 0x1d8c0d581c50756) (w 0x20c158835903ce 0x84c11984330e8e 0x1fcc02580290736 0x27e43ed423388a6))))) (q (q (q (q (w 0x8cc2b6856f0ff6 0x12c014845306b2 0x12e45884488053 0x1f8a119c7f301d5) (w 0x1174009439b8a1a 0x117612888aa8027 0x14de26a84b70d41 0x202c49483b50e85)) (q (w 0x6622b7c29110a6 0xa43be459b8c4a 0x1274099402988a6 0x189615588d488a7) (w 0x20dc34cc9d30051 0x99c43b88ae8f0b 0x13723ccc2451172 0x67c21382db0286))) (q (q (w 0x181c22d84191372 0x50e22d84191372 0x222216dc78510f9 0xbe439646078562) (w 0xfec34c87410e7a 0x225a17cc02903de 0x281416d884f86b2 0xbe617c88f905f2)) (q (w 0x163c21385310dd9 0x1594282869109f2 0x1d6a2c7c45b092e 0x1bb601483591032) (w 0x6ac1f387df0b4d 0x7144008289035e 0x17942a786170852 0x18ac31880d901be)))) (q (q (q (w 0xdc41b188430c6a 0x3340e143e786b2 0x10a420980d90872 0x20c1f340cd884a) (w 0x125c0f783fb0dda 0x1594282845b076a 0xb142c785450426 0xeac31543e786d6)) (q (w 0x3f4066828906de 0x1f4c3ab82b10356 0xd641f381ef074a 0x125c27a8143076a) (w 0x84c2b2850508b6 0x3361b582c50b1e 0x1cea1d5c1cf1191 0xeac39683a50c0e))) (q (q (w 0x13d40a180cd0e7e 0xa41b582f9092e 0x3362b2850505b6 0x1c3c1d288190e39) (w 0xd64066870d03de 0x16f401440cd8052 0x10d20a1c0cd0e8e 0x1f7c3f6867d0962)) (q (w 0x10b42138289089e 0x185c3e481c901b2 0x18ac31885e51152 0x20c10f83710c6a) (w 0x13e41da810309ce 0x1fcc1ac8691110a 0x125c28680290f3a 0xbe62b5884f0fc6)))))) (q (q (q (q (q (w 0x11e21d5c44f136d 0x22a41d587ed0562 0x18ac06c80db01be 0x139c0d781ad06c6) (w 0xed4081854506e2 0xa43ce87f306b2 0x213c3f184970a1a 0x3e21b1c2f90ad6)) (q (w 0x6b421c863b008a 0xac433884e7035e 0xa243f686eb13aa 0x4d40a387bb0756) (w 0xd8c4d485350472 0x1e743f9825d06b2 0x1f8c24b850d0052 0xbe4109856b109e))) (q (q (w 0x1ca40a187470106 0xea066c2db019a 0x3e63cd85cd0a9e 0x50e4a0820f11d5) (w 0x92410e887f0be9 0x83e1f2803311c2 0x23ea17cc5850161 0x90407b89350bce)) (q (w 0x17dc3dc880686c7 0x233c2ed88930a9e 0x4542c280b10386 0x6ac070818906b2) (w 0x26b431e436386c6 0x20f419b83810956 0x142c1ac879b04ae 0xea19bc3b707ca)))) (q (q (q (w 0xea1f3c5c50c72 0x1af435c85cd11b6 0x156c25686608077 0x87410a84df0076) (w 0xf9c405865f0842 0xf041db820f066e 0xd8c0c4835906da 0x142c1f280e10286)) (q (w 0x99201dc08500fa 0x54440941438bee 0x87c014420f861a 0x27042f58890866f) (w 0xf9e25d89be86c7 0x27f426582f30929 0x1464155898c8827 0x3ec3e989450832))) (q (q (w 0x1c7401582b9011a 0x240c014402b8eae 0x11e62f28788886b 0xd041ac829113ed) (w 0x194430a864f10a6 0x151629288688997 0x642f4830d019d 0xfc043890d050a)) (q (w 0x110c05080f50556 0xac36d84bb088a 0x7bc3ab81ab02ce 0x10c428c84510832) (w 0xb1412e835906f6 0x663e887d50f1a 0x179434787890825 0xae0c486350c62))))) (q (q (q (q (w 0x19dc050c1ef0ead 0x1e343ea80190fa6 0xa42a186990fb2 0x42412c401986b2) (w 0x3ce15480f28213 0x99200cc3a50031 0x18d401585ff0ab2 0x51c216402b8312)) (q (w 0xee01d862282cf 0x201c36381ab04ad 0x214c2a788e106de 0x193c32682b30bfe) (w 0xd6409589430cb2 0x256a12bc3e50a16 0x96615683350632 0x12200cc0830031))) (q (q (w 0x16740df85e503a2 0x20f4403802d0c6a 0xa5c0dd8373031a 0xd6414884cb04b2) (w 0x16ec1db834107ca 0xf9c12186d2805b 0xb438f81ef0e1e 0x1c8c12e837b0e3a)) (q (w 0x641d287270e26 0x27e41a5402d8052 0x1c9c1ac802d0e42 0x28a00cc0830032) (w 0xf041db87df11d2 0x10c39a402d86da 0xf7c42887250093 0xb41b783ff07c6)))) (q (q (q (w 0x1a4c42986150caa 0xd041ac868b0d1a 0x14ec2cb40a380fa 0x204a0c6c5cf092a) (w 0x11e434a41bb8992 0x6360c484cd031a 0x186c30880db01f1 0xb4255849505ba)) (q (w 0x27f426783c1076e 0x14e41ac80a304ae 0xec1a0850b0312 0x2204379402d8052) (w 0x6241f2802d1282 0x12ac243402d8052 0xb3a01dc3350632 0x106c2ef40a38676))) (q (q (w 0x121429d878a81f3 0x193c2d8852b095a 0x214c2e788230d1e 0xf041db862b0c62) (w 0x1cc43a0862301f2 0xd041f281890076 0x16c4098869281f3 0x3e439e89bf094a)) (q (w 0xfe433380290312 0x26d207cc3590e8a 0x5e2098c8e110b2 0x7c46988070566) (w 0x1a2412285cd0a9e 0x12942d883130d2a 0x4c4313873d137e 0xf94014818901f2))))))) (q (q (q (q (q (q (w 0x1d141fc86670682 0x6438688f906b2 0x72200cc0cd05b6 0xcdc3a3401f8742) (w 0x1e143a340f98032 0x147408441318032 0x1d41d982868213 0x224c45781c480eb)) (q (w 0x9942fa85f71046 0xfd403a80b8837f 0xf5c0d486850a06 0xdec1b5810307a2) (w 0x842081c02906b2 0x90e0db866500ea 0x1a3c1bf82c70a55 0x27542ed85e10a9e))) (q (q (w 0x4cc08481a9129e 0x154423f84a10486 0xa41ac837b06d6 0x1522121c4190a1a) (w 0xfcc342849f081a 0x140c03a80b907ea 0x147420c850d06d6 0xa24250816684af)) (q (w 0x6a40db89d50472 0xdec081824304ae 0x1064286870904ba 0x14741ac85430fc6) (w 0x6fc12486e10476 0x1a643ed87fb0312 0x1ca4014813101f2 0x40e00c80cd0e8e)))) (q (q (q (w 0x23c2e680430239 0x59e41086c30c6a 0x59c1de83cd0b9d 0x161c06889ed035e) (w 0x3d409a853b0ba6 0x14d408481e10266 0x1b8408184fd0a4a 0x8ec11f8249048e)) (q (w 0x1c243ce87f3037e 0x10c401d83590a86 0x3e40c4851d039e 0x1d1c39480cd0ff6) (w 0x34600c80290262 0x65400f84a10719 0x50a081c50d0476 0x253c4f688930aae))) (q (q (w 0x170c25681608287 0x4d408e853b0d6a 0x214409980f50086 0x6bc0d6810903c2) (w 0x1d40a1820d0352 0x40c05d80b9009e 0xa2414585cf082e 0xfb4370802b06e6)) (q (w 0x147406883dd07e2 0x1fcc29c837b06d6 0xec28687090f3a 0x106421887fb0312) (w 0x3e41ac85430fc6 0x1d1c39480290262 0x71203ac019019a 0x3460d582450742))))) (q (q (q (q (w 0x36c2fd84950ff1 0x7e0c4801f04ca 0x14ec06d813d0f11 0x173c0c682cd003e) (w 0xfb401583730516 0x1d43f684a70636 0xec07c80d10ec6 0x1fcc29c83590a86)) (q (w 0xa40c487470f3a 0x643fd87290262 0x1d1c041801f819a 0x5cc506402b8032) (w 0x1b0202bc05b00ae 0x9ec14e407584fe 0x3e628585a681a3 0x162081c27d0e49))) (q (q (w 0x11bc0d340098012 0x426046884c80b3 0x1ba02bc16d00ad 0x3840aa406f8a4e) (w 0x4f61598180826b 0x1d9a0a1c27d0f21 0x23ac17b41559282 0x33e13d80ce82c3)) (q (w 0x4f2004c2e50011 0x25040a1413d84fa 0xd6424881208287 0xcec022888682cf) (w 0x228407b869682db 0x137c29788cb0986 0x139c254417389c6 0xb7417987d70846)))) (q (q (q (w 0x18ec16780450b12 0x185c31a85f10522 0x60609086310cd2 0x620b3c0fd02cd) (w 0x14d4229401983f2 0x1d720c6c54d09da 0x656014820903da 0x27c41f286b71281)) (q (w 0x11d423987410faa 0x65401483590412 0x640fb83a50032 0x69e1f9892e832b) (w 0x6543f980eb003d 0x3ae0ca8232803f 0x6be0ca84350fb5 0x78c00f41b78746))) (q (q (w 0x1d8a0dfc1950ec6 0x12dc11841ed83c6 0xaa41a7853109a6 0x10641d5842501e2) (w 0x125c2b58511089e 0x18d42b8862a83ef 0xd4444e86d0841b 0x8c40e642338662)) (q (w 0x3742bf85d302a2 0x6c421084c301b2 0x1e743f981a909ce 0x18c433485110e12) (w 0x124a0d4c2910242 0x9423e842305f6 0x18042be804501c6 0x6a40eb40258b9a)))))) (q (q (q (q (q (w 0x158c15684b302b6 0x5cc411801f1232 0x4dc01286810fe6 0x17c4399862b0a9e) (w 0x18c433481bf048a 0xa441ac81210c6a 0x1e7401481b70f56 0x762012c539032a)) (q (w 0xfb40c0837d0352 0x1e743f9802507de 0x18d42f88733003e 0x153c09b8029048a) (w 0xd6409081bf0c56 0x59c0ca81b70f56 0x6540db87ab037e 0x960ca87f30866))) (q (q (w 0xdcc1b883bd0e05 0x20ac0ef820d010e 0x1fb415880fd0212 0x1f8c0fa81f70e52) (w 0x1fcc1ac836b004a 0x6fc122801f0e12 0x6bc0db87ab0052 0x47200fc1950ff6)) (q (w 0x236c0e989190592 0x1adc35c85cd019e 0x1c0c29688730d7a 0x1a8c046808706b2) (w 0x11414d4025848a 0x174c067c33b0afe 0x12b4054822310fe 0x21cc2b082030a5a)))) (q (q (q (w 0x17fc411826b04ca 0x941b986350c56 0xd643518087011a 0xec122879d0fe6) (w 0x6dc00f87ab0312 0x960ca8029037e 0x162430b80a305b9 0x18ec1b980450c62)) (q (w 0x21c046837d0e06 0x19bc13540a386b2 0x203442985f506e2 0x33c35a411d8bd2) (w 0x99405482230ba6 0xdcc31a85ff04d6 0x6c407d80f70e06 0x47439981d903ba))) (q (q (w 0xd6401283ed0146 0x6fc122879d0fe6 0x7c01481890076 0x960ca81b70f56) (w 0x3f41f680a303bd 0xd6401282b10636 0x6fc122879d0fe6 0x7c01481890076)) (q (w 0x7e0ca81b70f56 0x96167816d05a1 0x6543f9801f0865 0x28e04e8210803f) (w 0x118a067c65f0b89 0x294135411d9056 0x33401687fa814b 0x1ca400f87470262))))) (q (q (q (w 0x85c43080a4805b 0x161432c89150bfe 0x20449d80c7078a 0x1a8c036808d07ca) (w 0xb40f18763048a 0x1ca43ed83e50052 0x7c00c87f30f3a 0x6c431f8960805b)) (q (w 0x10c41f406d89ce 0x118c3fa85f68263 0x1c0c012415b814a 0x59e07e889e804b) (w 0xfec1ac830f0d45 0x174131416d839e 0x1b4402380c3030e 0x12d4197804f00aa))) (q (w 0x19a43a188290812 0xab423189290c62 0x9143ce87f30556 0x78c3b181310052) (w 0x184c119859f0bee 0x1ca41ac802b0ade 0xfe441b87e30522 0x13e00c801f005a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(3,119860593524869),(4,122059683520647),(6,119860593524871),(8,119860593524883),(9,633901773564567404400195633314),(12,1139547606197395541),(15,139094060081172),(16,99136086609449548123275269),(18,3657476037802967030885190633887544271446360070),(20,139094060081216),(21,1139509673046237269),(22,1139533862302048341),(25,436884902009806879),(29,508954591950872624),(32,891803996355960967),(36,99136086609449551411879943),(37,74357793388417197140197542),(39,348491185451040396244887049264435131228231),(43,609136323133382041685091147919),(44,279807395833728110513388732462),(47,673463562138358129496892252168),(54,549913919263931883720875802956512945881129),(55,37782400265222019284017207),(56,279807093454708266414415355952),(57,9187550532977523703905),(58,32039670540121858879045636),(72,767606847874518221259964399634),(79,3568538476257635046128936893837132156448686086),(80,136904230830134),(81,75565944255605904046964895),(82,1441187619047604245),(87,31133308234815862091358239),(88,14905446628856040955950),(91,208915598680117),(101,28317776298909169624835092882556359134184931999748),(102,9335137967774550909013),(103,10957820880733260390441),(104,30225949719762040749342724),(116,10773132750418941878293),(117,139099563024469),(119,9335097462319832539309),(121,42041541452770861791971978035911262340),(124,1992383480595044417540),(129,262470492369558262365773406226),(130,10847144912193109417990),(131,1337609226201628680),(132,3800421137435886804999),(135,819750800968704134),(138,28412966863738020437499911),(142,17614360262622456018002283419496783878),(144,12544240880419607224340),(146,1769972931565568044),(149,12987016787981905879113),(151,1724947383269965889),(152,26297162171446432801038343),(153,102266259734690),(154,7261835529744121302002566739337220),(155,12617964804669790674951),(157,61147003104704680988997221355635703874),(158,2150158273491089243907087965470759),(160,13577312588992682000429),(161,15054263590886797008958),(162,633901773675207329297907171490),(165,623995533130310267332200071364),(166,633901773896676362166604251298),(169,732949363068065805943653335046),(170,945823066384058867567972327468),(172,29319919527907518755242016),(173,1182076983723069891583574318359754944482025478),(176,59152937974807478921969944492704645156),(178,999896435800662158),(179,255041945254959779763485745174),(180,131957436039345),(181,562996688168976449),(182,462801633048200569346626269454342639755270),(188,1992383480595245744132),(198,633901773675301922483006193826),(203,869296994543485073),(204,1085473625552068770),(206,30527590802285351592599560),(207,604186074354943536044875022504),(208,15237474527328594370598),(210,1472713363241877508),(211,1117016417612955807),(221,63472868126255719958015043147338727468),(224,12986944728738600427593),(232,11363649242107861958661),(246,16644481078),(251,5132046386646723875508227581321378),(254,115767265224433358701256726),(258,963883583378350223),(259,15237573608719084118071),(260,761166616981053505),(261,1744982),(262,12581143367518601535526),(263,512560070679870683213390626860),(269,309521885785499995704404811836),(274,309521885785499986357414895657),(277,309521886043794948981476966473),(280,1139514621721690274),(281,812163628064369635690684121129),(283,9445872508950931742893),(286,14905446628856175190060),(296,869299742987010207),(297,1720442133703827487),(300,4169419072055183794249),(301,8191219159922732425358),(304,4612122915425703477313),(308,15975173135897138167840),(320,216060880781411),(321,887298196832829572),(322,963883583378350214),(332,31133566480215799031472148),(333,27808430166968156451012616),(335,11953940565911115702276),(336,9335137996365948010660),(337,4501514517374181236809),(340,954875284611965060),(348,3800421137435417001991),(349,12027736550504854511622),(350,11806208974137992675345),(351,29319919505397767626555414),(352,131957436039342),(353,1035941177416278159),(364,8389304373),(366,15053020595190753755202),(369,15089914069593136472110),(371,15237474527328594370622),(372,12617996332616565317651),(373,119860593524899),(376,1585320401457225760),(380,2150098845719558045365482201071620),(382,126034501605920164077404172),(391,462801633210464800051949072153440669573126),(392,20771479608898944531284343423091736617),(393,34156213124710336087703600),(396,1860048774350102601),(397,4169428083102863474761),(402,16710811732),(405,8818584112559428124831),(414,51509734935509093791522631834990166022),(415,13208364209366676987945),(419,107598198429891477224464425),(420,93997782959226897801060393),(421,136900472733736),(426,11843273617766036873278),(433,34155954856764911877791785),(435,1108007568822427846),(436,1135039063399170220),(449,1860048775423967270),(451,1396163716931960851),(452,10957829906074121445417),(461,139104865919076),(464,1391648023146627120),(468,1396149973305188390),(469,9003096605238333579428),(470,136902083346496),(472,1008928926440472731),(490,11363649245956354228265),(507,8265105224756295360654),(509,1491011),(532,1062977070777794724),(535,3456759802112509794809503356636015011421011972),(539,1612356293946564646),(542,107605761626495690752827428),(543,138549807210581),(544,563017029469773877),(547,1071984270166769830),(549,1878056575655616589),(556,3800484172986658979881),(558,633898145016036473604085661855),(560,108211478892378172974243878),(561,32039965697034236815646726),(562,309521886228262374873621823536),(563,1441205211435089980),(566,1396161518579933222),(571,1540287703517159497),(573,2150098845719447346883892655210500),(574,10920927390935567114248),(576,37783101282031965672456265),(582,4612122919274463854624),(583,13429788193594314358828),(588,73753367372096930460377261),(593,1121531005711491109),(601,13503521126143398363182),(606,131957435981998),(607,131407076245678),(611,37480722203630075017445425),(621,15237506057473788264470),(629,31133566511758590756855849),(630,1153060608667254972),(632,1153060608666992819),(634,76473745654667421699965096),(644,4169401057656271609924),(645,67),(649,17613609726801645310645872814238875652),(655,108210298300744259745538086),(656,11806425149670295044137),(657,14610330274165867102252),(660,1328620168083259436),(661,13577312604387119996969),(667,42540427911505465924779328036943560866),(669,1819512527936544812),(672,1711436585126035516),(674,9445872510600198709309),(679,3383639),(681,28412966877258716266659848),(691,15385147574503235821645),(695,8458398706494355563090825825632329),(698,6247244621162532862840330308976646),(700,250093207855174734044971270217),(701,9335097462319832473764),(702,1769950938648330244),(703,1787965337157812228),(704,124825391327875845084078121),(705,1751958533056086060),(706,1823994134176776196),(707,3318039),(708,1842008532686258180),(709,15385071001765033975876),(710,176480005619772),(712,31133308234815862091358230),(713,12101501001654058950673),(714,307042983687519092713074475052),(716,19647332235247982129479712),(717,633901773564567400001813487778),(720,3514641),(721,14499618272979467206722),(722,3186967),(724,3252503),(725,13134536690778379984932),(726,16980549716),(727,3416349),(728,13577312605487772540976),(729,2048756128993477216217928395120662),(730,3514655),(732,29319661241959791200616470),(735,3252519),(736,30528513261094473547677716),(739,2892073),(740,197370525368382),(742,3547433),(743,14942340130748496445506),(744,124826092304153396034289690),(745,1783483730447679532),(746,1819512527466643500),(747,1842030525603495980),(748,15237433991081509568534),(750,1585320401323032641),(754,3547445),(757,3137847),(760,3547447),(761,756685010740740136),(767,3547457),(769,76473782561666368001245357),(770,995412079304810661),(771,31133418915280305019871273),(773,3252551),(774,3318087),(778,3449161),(779,3481929),(780,1121523316177813670),(782,99136086609449551411879953),(783,119989097627488584571437060),(784,14610298737421724516418),(786,1860096054021251154),(788,30528992813381748808515604),(790,108210298332287599078989862),(791,33249260523596731722121289),(793,11806353092076256960529),(795,12545173132139743944757),(801,900800198816596040),(802,954843394345042004),(803,864771401797632064),(804,963850593599782998),(805,819735405523927094),(810,3514721),(811,1035908187637710950),(813,1008886589873487968),(814,810728206269186100),(815,15385039458423552778281),(820,3481957),(821,1720435537305329726),(825,3449191),(826,3481959),(831,2271899778577775274351287710793772),(833,14610325770565971460142),(834,136354073264332),(835,13134590742770001485897),(839,3481969),(845,123615875086332472095555588),(846,1720437186371412047),(847,983027757818548728225922727940),(848,1139516821281816738),(850,14094443002827449352254),(852,4612100385331260874784),(853,19647258416744840498020384),(854,1098999269653364805),(857,14094852772111974023247),(863,711647912471830561),(866,12101573072442572177416),(870,1720442135247331383),(871,1080943079768596521),(874,11363649248705133256724),(882,945892588104166460805685567520),(883,29319845686892426971840520),(884,136902083084340),(887,210013231210558),(891,563017030140698686),(897,262470492295739760873408970758),(899,495449289687171103),(906,436899197338763296),(921,1396163717401862163),(922,12101573072442572193800),(934,981901280825409620),(935,193520556793888),(943,1333088032240345093),(948,9445872510600199241915),(955,16710983744),(956,56494339979131811446129347818260963334),(960,262470492037476332793527459884),(961,13208332681418425950249),(963,1396183508611162150),(967,11437229051169969717255),(969,1589822349669490710),(970,210013029621815),(971,63472786966907651102848931733105393708),(972,3468280652822214918176),(973,15089819494550180372486),(975,136349240836228),(980,14610330271413866733609),(996,1387137825308483604),(1007,12101455965657785245703),(1012,13208364209364596613161),(1016,9003096605238333579460),(1018,15385039471619370270793),(1024,12618036868861838114889),(1025,11363649248705133297709),(1026,210015110283326),(1027,1540282755446382614),(1028,210013029818430),(1029,3416421),(1030,3383607),(1031,3416445),(1032,37783433305411993916112928),(1033,262470492037476332793191841836),(1034,1071984270166614182),(1035,1720442135448969278),(1037,1544786353395785750),(1038,1540282755446104086),(1039,11437373172956055117855),(1041,3383679),(1042,3137917),(1043,563003286044000309),(1044,1139547060267884750),(1045,463918595878543422),(1046,524328),(1047,194071185047614),(1048,1157564209166024768),(1049,688200),(1050,16644644948),(1051,786504),(1052,2150175606465360032561456377667590),(1053,31133566520768538924982345),(1054,123314344747336099095494722),(1056,2271904730338006202848682145497134),(1058,3137889),(1059,4058720597062372016160),(1060,426024),(1061,4501428928088392564768),(1065,3416405),(1066,29319919527918515348176916),(1067,29319919527919614859722784),(1068,2892097),(1069,1445708813008764960),(1070,56494684819709154781658723718304800774),(1071,210015110414430),(1072,14905446628855839596585),(1073,15385048483766427336781),(1074,25692699239112873404039188),(1075,14094852763866106617878),(1077,188574432346206),(1078,34155881083312062117519425),(1079,210015110414398),(1080,29319919473864323226796064),(1081,1720442134173589559),(1082,14093875475599671697463),(1084,4058707070319363227680),(1085,2629943),(1090,9445872508951536042172),(1091,262470492037476332790507159556),(1092,31133418915278655752429609),(1093,1603336997244919844),(1094,1391665617480417312),(1095,29319919473864323361013792),(1097,3416373),(1100,936862533759000721),(1101,1646678),(1102,12101424440460393652241),(1104,30528992889958886600376340),(1106,29319845709414273399390228),(1107,3514709),(1108,3383655),(1110,307042983687519092713074475057),(1112,609139043437913678974176051366),(1113,13208332683068834390054),(1114,1000352269719158943043713048608),(1115,14094852755069543628822),(1116,2398346975799809458208),(1117,1116971876787560489),(1118,1441205211435073591),(1119,2398346975800010735636),(1121,208915598639164),(1122,37782326356633689086378022),(1123,136903425425460),(1125,1396151622304153638),(1126,1337604827148337190),(1128,19647332181198188725927944),(1129,1540284404713799750),(1131,1387154318989631508),(1132,18611443550928946813736404135912677439),(1134,4612235510914549817376),(1135,13245226163519336554518),(1136,1441205211434975263),(1137,2892105),(1138,29319919473868721944264712),(1139,68725315903541),(1142,1878069772278267964),(1143,3449129),(1144,1589832798251384880),(1145,1387141674270367780),(1146,15385147558010427047996),(1147,2793801),(1149,1396149973036736550),(1150,1441205211435089968),(1151,633901773675279406685503455420),(1152,4501442454832206561312),(1154,4612122915425703395350),(1155,3514711),(1156,9298185943824139460677),(1157,10920927384338698674214),(1158,1396151622304178214),(1159,1531277205324841013),(1160,896269657999843381),(1161,13134568224770857803817),(1162,29319919527907518889558048),(1163,1531274456545656883),(1164,1540282755446382662),(1165,11437229051170506792998),(1166,11363649242107862130708),(1168,13134536697925339783204),(1169,1612345298024325127),(1170,279803768023161519357078847496),(1172,12544240884268099321929),(1173,1843272),(1176,13134536697922051022853),(1177,980480551227314684194674253890),(1179,1878051627853185044),(1180,4612122915425703501879),(1182,12544222866021097775172),(1183,3481897),(1184,25636462686),(1186,26297162157928486757777430),(1187,623995533130310267332199809188),(1188,3579082729299630407712),(1189,119687567288493311217205314),(1190,29319845686888028522807328),(1192,2150175607069896720337864199553028),(1193,10920927384338228887560),(1194,134702322122836),(1195,1612345298225651719),(1196,9445872513900345000045),(1198,14094897806459651350560),(1199,2941239),(1203,1720442134375030846),(1204,15053047628335000698926),(1206,981902380337037398),(1207,29319919527915765965029384),(1208,29319919473868721810046984),(1209,1085491217066762382),(1210,1720506457483124823),(1211,9335151509363249086651),(1213,9445818439365111021713),(1214,4990062091780815668180820811907206),(1215,37783433323421443952287804),(1216,9150657044827889516646),(1218,14942340134597927993410),(1219,14610298741271156064322),(1221,19647332235249081641074710),(1222,609136625549358428175966994566),(1223,1589821251701473300),(1224,10920927384338698674184),(1225,41875631369449486008200261808541991044),(1226,29319919527918515347783700),(1227,136901412257846),(1228,4501501003276764282912),(1230,6653437517734143567478510691319814),(1231,17614096576439607659686152916426702852),(1232,11437445226701466550279),(1233,1585329197751713809),(1234,12986944728737324990481),(1235,1720443784515035223),(1236,9445872513900143747292),(1239,1603411766250586180),(1240,34156213124709237045723168),(1244,1121526065091354820),(1245,1121523316177084485),(1246,12618036868861838041110),(1247,1121527164602982497),(1248,11437445230550093045801),(1249,1855527031841275912),(1251,1603340847884836900),(1252,1387141674270367764),(1253,1396151622304178198),(1254,4612194980714980483113),(1255,1400676115538296870),(1256,12654903331561725681686),(1259,1441205211435032629),(1260,9335137992517187502225),(1261,13577312601639481843760),(1262,1950091627557437476),(1263,2150158273491163044391432973639684),(1265,9003042553245503996037),(1266,76170591335560848140148789),(1267,1950094376806252576),(1268,1720443784716410942),(1269,1855516035382657044),(1271,563003285574426677),(1273,232751467765222564116929134614),(1277,11363757335096324431892),(1279,138555176222792),(1280,37782510945686460199043127),(1285,9482766000938252165184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1544b9816504b5 0x11c20886d11052 0x13c48c82d107ba 0x15bc30986390466) (w 0x1ca4014825d06b2 0x1f8c1fc88370522 0x64015802d03c6 0x16c0b284d8809f)) (q (w 0x20a4204840f0a8e 0x13c11884b7005a 0x17600c87090056 0x1b4430d80c304d1) (w 0x30e20889d90466 0x1b4415580470aa5 0x13e40c98163089a 0x126c2a484d909e6))) (q (q (w 0x1ca401681a70816 0x30a0b2c4b70032 0x1740b289d91176 0xfe441b82910e52) (w 0x78c3b182450fc6 0x84c0148511005a 0x1c24015804f0462 0xbcc211405d8032)) (q (w 0xdf416882cf0226 0x185c33488cb03b2 0x1b431a86310be2 0xfb423187790c42) (w 0x8c40a8805d07de 0x91438487f3009e 0x4c42c2857f0052 0xa4401581e30ec6)))) (q (q (q (w 0x1ca401683f9106e 0x1ec04083590fc6 0x13e00c879d003e 0x13c3f6811d09d5) (w 0x78c3b182450262 0xac3ce87f306b2 0x20dc14887290052 0x1f8c00f802d07f2)) (q (w 0x22c0f6404f8032 0xfc405e82490b66 0xfe441b804f0dc2 0xa401587e3005a) (w 0x4c40ad404f8032 0x7b41488359048a 0x1f8c3ce87f304b2 0x1ca40c4801f0056))) (q (q (w 0x17641b80290032 0xb41fc804f0ff6 0xfe402e404f8032 0xb4027856b0ff6) (w 0x19d428f404f8032 0x176320863d0be2 0x83402e830f1001 0x91407e882b0212)) (q (w 0x1fb415881e30ec6 0xd641b580cd03ee 0x1c243ce87f3003e 0xa4162804f0e52) (w 0x6401683f9106e 0xfb41be8024809f 0x4dc0b6885d0abe 0x153c41188530c2a))))) (q (q (q (q (w 0x2942fa85f70bf2 0x1ec0f18763048a 0x1fec0c4802b0076 0xd6441b8029009e) (w 0x1fcc01683f9003e 0x6600c87290f3a 0x205a00fc68f0bd9 0x3ac00c4025886e)) (q (w 0x6140be85d68033 0xb5c17f82a88053 0xeac0a3819e8057 0x8ec2b0402d8832) (w 0x111c27f84a503c2 0x208c46982ab0892 0x13e1f2851d0a9e 0x4ca036c08505f1))) (q (q (w 0x20628882310ed2 0x2f627c84ef0a99 0x20242ad895d11b1 0x196435e82f11282) (w 0x412061c27f09c2 0x23c4202402f805e 0x9e40c78144819b 0x416372840481d7)) (q (w 0x19a084c0550175 0x44e02a80bb063e 0x1a1208ec86b06fd 0x2232098c3d307b2) (w 0x20540f04137876a 0x20242ad823b094a 0x14741f2804f09c2 0x88c2ea404f9046)))) (q (q (q (w 0x8a42ea4145842e 0xa5444541478432 0x1882073c0e703a2 0xe0434f835f0d0e) (w 0x56e2a783e50632 0x10f20b2c8b10c31 0x44141416d81c2 0xa9c15282eb001a)) (q (w 0xb4c146899e82e7 0x9fc1bf417d85aa 0xc54341418184fa 0x6161c288670d3e) (w 0x219c1c0815d1011 0x36c0654185830a 0x17ac45b40cb81c2 0xf9412289cb13a2))) (q (q (w 0x153c4118184831f 0xfec0d580ca830b 0xd7c1c040cb839e 0x1224291419587da) (w 0x1ea419d84cf099a 0x29c09541a78c42 0x6be1b082e88353 0xbc4202874f1265)) (q (w 0xe1401b8924836f 0x23ea0dfc2b30086 0x21c20e8c24d01ee 0x18a0e9c3410312) (w 0x2343c7406380a2 0x143c356865e83bb 0x7d62eb896883bf 0x13b429a849d08b9)))))) (q (q (q (q (q (w 0x1fc2c241f78a9a 0x774101c14700f2 0x14341d5421183a2 0x8e61d083d48467) (w 0x2ea121c1ab07a9 0x12e402d84d9063e 0x1f8a02dc1310a8e 0x1c240ba859b08b2)) (q (w 0x125c227802c8493 0xab41dc817c805b 0x164c1698401052a 0x1b4406280470686) (w 0x49403f87c882fb 0x57c25986810afa 0xc5c01a84e10ac6 0x1af405983850702))) (q (q (w 0x25c44985b5120e 0x17a42f785f1012a 0x93c045881f13e6 0x244be40358356) (w 0x13cc27c831f063a 0x95424e854b09b2 0x12d40f3827904a2 0x47c2e38400812b)) (q (w 0x79c0578762812f 0xf9439480191066 0x1d8a057c6e103f6 0x2fc01a40b383ce) (w 0x1fcc3ce84c107ca 0x20b437080af0166 0x44c368403584ba 0xde414481730b26)))) (q (q (q (w 0x1f8c4d484fb0a66 0x6842ed861107aa 0x2be0d5850f01fa 0x44c05a83b10175) (w 0x6bc0be80b580a6 0x178c2a786170caa 0x1f8c1ea85db0bc2 0x16c05787ed005a)) (q (w 0x8bc35082510332 0x143c1bd8213046a 0xf943f9879d07f2 0x7ec39480191066) (w 0x79c3b181ab037a 0x1182016c709006a 0x270402e85ed0cea 0x92407e82790476))) (q (q (w 0x25a02dc3e50562 0x3141a1804701c2 0x68c2cd86d10fc6 0x16c3f6809502ea) (w 0xb40fb83b50262 0x20cc0f387290ec6 0x1c24287801903f6 0x234a016c03507ca)) (q (w 0x17942a783d509d2 0x273a01ac66d0cc6 0x16e4a281db09ca 0x108204ac0fd1165) (w 0x63204bc0e3052a 0x8dc04040af8d42 0x22d40a88144817f 0xee42e782370102))))) (q (q (q (q (w 0x100c1788333076a 0x22d2040c0c7080a 0xf1c2034125828a 0x5dc135415f8672) (w 0x496092824102fb 0x108c16a84c7023d 0x1f7c2c280e3008a 0x22da0c6c5cf051a)) (q (w 0x93c045881b03fa 0x5f6123817c8333 0xc6a0c9c1930265 0xe0a0dec2a309c2) (w 0x13ec4ac41db81fa 0x202c28781df02da 0x13140d681ba83bf 0x5ec0b683d50906))) (q (q (w 0xfc40cc416d8306 0x2a405381c88333 0x11414a86c4814f 0x6040d7869a8377) (w 0xee416e815b03ef 0x4ac18c81bb078e 0x208c4a0854f0302 0x208c2a7810483f7)) (q (w 0x88c0bf826c820b 0x156c0ae84b283fb 0x8de2708809045f 0x11a2120c1830f01) (w 0x36421684290832 0x133c08f828908fe 0xb140c58047113a 0x39e03f80e6848f)))) (q (q (q (w 0x394273893102f1 0x55401c88030daa 0xd7c296838106fe 0x396043861e8073) (w 0x2002124c80911a5 0x153c12983f109c2 0xd8407c42539046 0x136c0ea843a84af)) (q (w 0xe7c3d542599152 0x15942b6877c84b7 0x9a60de877a84c7 0x1fb43fd8a0b0379) (w 0x1daa13dc2630f56 0x15a41f2877504d2 0x9a6131827b1062 0x80e48e820307a9))) (q (q (w 0xf9401681bd0ff5 0x1f6c3f687470efa 0x9a6134825b073e 0x9ee10f80c70b31) (w 0x1eac39486070fd9 0x9f6134839f0fb6 0xe144ab804504ad 0xb9c12f811f1002)) (q (w 0x17342a788a904a6 0x3843368663006a 0x279a01ac3e50562 0xee432084af115a) (w 0xac44a488d30c5e 0x94e06383e5037a 0xd5c0e1813706f1 0x87c063825309d2))))))) (q (q (q (q (q (q (w 0xa341f280e10a16 0xd421089c70512 0x1fb43a3841501c2 0x1f6c3d587e30e52) (w 0x9f41cf850f0a72 0x257c486403584d2 0x6f209bc0fd012a 0xe6401a41bd87ca)) (q (w 0x94e1cf8728806b 0x7c43be888903d9 0xd412982b10fb6 0xccc3cb4035873e) (w 0xd41cf87ec84af 0x97e11f8812806b 0xd61cc803504b5 0x9ea016c02d0e8d))) (q (q (w 0x77a12dc1ab048a 0x196432781df8bca 0xb1c067815284d3 0x18e2067c0e10566) (w 0x30a0a9c64103be 0x33a0efc4e913ba 0x54c0ef88d30596 0x1d3c20281b70b7e)) (q (w 0x87c1f280e104d2 0xa3401c8796819f 0x202c32f854f1046 0x1964327864d0bca) (w 0x100c186817702fe 0x33c1da813102b2 0x1fcc3ce821f0066 0x96c260843107ca)))) (q (q (q (w 0x1eac3f1874701c2 0xd4016877d018e 0x1514439402d8e52 0x19342ff882304ce) (w 0x11f201cc2450cb2 0x23bc46987970596 0x30c199854f1046 0xbc42fa85f90bfe)) (q (w 0xe4040874f080a 0x31c26080bf02a2 0x1bbc0c6403987ca 0x208c30a8087024a) (w 0x1e4c2ff85cd1016 0x1964327864d0ca2 0xed40988403061a 0x143c29c82450072))) (q (q (w 0x31c38487f30f3a 0x7c43be81ed07ca 0xb439487e30862 0x1742016c7ab006a) (w 0x1641b080990772 0x6ec295857f0aaa 0x1a3c2e9826b037e 0x85c2ff854f0c2a)) (q (w 0x194432984ad0446 0x3340e986590c9a 0xf941a080c7080a 0x1fcc3ce81890076) (w 0x101201cc7fb0fc6 0xf941a0812b014e 0x153c41182488103 0x111c15580810c9a))))) (q (q (q (q (w 0x17342f2890b01ea 0xf9418984a501c2 0x137c29781608133 0x19b435e855f0dde) (w 0xf9418984ad0132 0x2ca01dc0e10076 0x2042ed809983f6 0xf9430d86590cda)) (q (w 0x7540ad40a781c2 0x1934027880b0ec6 0x20407a80450c9e 0x17342f2890b023e) (w 0x1d1c070803b014e 0x1df201dc7f30f3a 0x13e394803903e2 0x79c3d480e50ec5))) (q (q (w 0x39c0ad816d0432 0x179440588230632 0x1e7432c864f0c9a 0x19a404c40a78fe6) (w 0x2042ed85e10c2e 0x1d1c01d80e1014e 0x1fec3f183e5009e 0x11ac39480390efa)) (q (w 0x1eac3ed8035005a 0xe60f88576805b 0x185c334865503f5 0xf942ed85e10bc6) (w 0x19642f882108077 0xec04083d5123a 0x15dc0f387630356 0x1fec3f9879d0fb6)))) (q (q (q (w 0xe43f1874701c2 0xe601687ab0e52 0x8fc017821d0a51 0x9ac08f890b04da) (w 0x17fc0be85cd01c2 0xcc0bc81c8805f 0x1140218185043e 0x179432680e107ca)) (q (w 0x14b40aa403b8cb2 0x254c14682ad027a 0x5fc01d897111ca 0x17fc1f2817d005e) (w 0x193441186590b9a 0x1e5a01dc3e5080a 0x5fc027c1550a5a 0x17fc017882302fa))) (q (q (w 0x1662040c6590c9a 0x5fc430853b035a 0x197c16388d28133 0x9b401785f70c82) (w 0x1d3c0ef85cf0132 0xccc19c8081043e 0x10c40e780c70076 0x38426087f30f3a)) (q (w 0xbe3d587e307ca 0x384017825b0ec5 0xbe39487e3006a 0x17fc411817d009d) (w 0x193414682ad0077 0x10144b888e50cb2 0xec326404f87ca 0x514133403b8cb2)))))) (q (q (q (q (q (w 0x7dc0f6408182fa 0x2042fa854f030a 0x1d3c2e782dd0a76 0x13c19983390076) (w 0x31c1f280e301ba 0x1e743f987e30e52 0x1d3c0bb82568133 0x47c23e815f080a)) (q (w 0x17f441188ef0caa 0x29e06385f50bf2 0x1d3c2e7853b0101 0x13c19983390076) (w 0x29c0fe80c707ca 0x1f8c3f9879d0132 0xee06383e50e52 0x2742027c24503d9))) (q (q (w 0x85c2e981af01ca 0x7f404082670b0a 0x20606383e502fa 0x61432a80e5036d) (w 0x1d8c04085f50bfa 0x114021804f03c6 0x1fcc3ce84310076 0xd406383e50e52)) (q (w 0x98c01787470f56 0x1f6c01680390982 0x2282016c397073e 0x384148862909d2) (w 0xd646b8370805f 0xe61e4822d1021 0x1aa201dc21f0065 0x20611380c70792)))) (q (q (q (w 0x188204cc0f70a25 0x29e285857f077e 0x43a05fc0c90809 0xfe2228443007e) (w 0x30e24e823509d9 0x33639b80190e71 0x1d32067c3990f79 0x1f32071c96d0032)) (q (w 0xe943de40e78032 0xe941c780e7027b 0x20c4e441518732 0x914293846482a7) (w 0x1d5400c875282b3 0x5861a2824682b7 0x269a0b6c4510855 0x18720c6c0b7104a))) (q (q (w 0x6f441941bb8c2a 0xbc2728120837f 0x141c22889468243 0x4a429c89cd0dfe) (w 0x4a638280d701a6 0x2564e0895f0129 0x91404a82010dc5 0x3c0f7864a812b)) (q (w 0x1bd20efc00b000a 0x191c0ef8095074e 0x7e432e83950df6 0x25600780050016) (w 0x111425a83a70509 0x146422a844903db 0x35c06a80950e02 0x2560058709072a))))) (q (q (q (q (w 0x2c28c81ed0c31 0x7b606b845b01aa 0x1ccc4e08101013d 0x17fc2f885e5121a) (w 0x149c0d5853d0d62 0x7b432b81df048a 0x11fc24b870b0442 0x1bfc283845b084e)) (q (w 0x1bc406b80d3012a 0x19741ca86fb0c8e 0x14005870903f2 0x8043844095801e) (w 0x19d435e8024813f 0x3f44e085ed0be2 0x77c122809f0be6 0x7e432e8647094e))) (q (q (w 0x1c1400780050016 0x12a012c709012a 0x4b406b80d508ae 0x11440b2409f8a32) (w 0x64322809f005a 0x8042f981290e16 0x25401287010a32 0xe5437d81f90cba)) (q (w 0x4b406b80d50e12 0x2c002800f0c8e 0xb624b8232804b 0x6ac03e80850001) (w 0x19241ca87088003 0x256002800b001e 0x1c2204fc0c51349 0x24e432140d3873e)))) (q (q (q (w 0x3c1d286fd074e 0x64385800b000a 0x1c2404a80d30df2 0x192c0f38024812b) (w 0x254007800b000a 0x2e4c783fe800b 0xb02007c24f06c5 0x96224844302de)) (q (w 0xde2026c04d00c9 0x32415e40958a2e 0x202c2d5836e8193 0xc8c03040d390a6) (w 0xac402d40d580d2 0xccc15f405b81fa 0x49c16040d787c6 0x4a6177829e8203))) (q (q (w 0x4b6283841902d9 0x12320b2c5050735 0x172419f416d87ca 0x19e42f880fd0f0e) (w 0xe7c066416f867e 0x1ce2066c74906f6 0x18b2066c0cd072a 0x1d1a0efc5f10ce6)) (q (w 0x77c35c41ed83fe 0x166a0efc55d0d7a 0x26820c8c1910d42 0x15b40c841f79246) (w 0x7ee145893c8323 0xaea108c22f0abd 0x88616782d50062 0x8be1f4833307fd)))))))) (q (q (q (q (q (q (q (w 0xdba119c24f108d 0x91431942358e06 0xe62938038848f 0x179404188d7121d) (w 0x92632788530cb2 0x9e01383090551 0x2372082c3e50209 0x19ec247424f818e)) (q (w 0xbd406842578b06 0x1262068c37306e2 0x6438d425b8a2a 0x39c3de42698e32) (w 0xc2c18489b881cf 0x1fc4302802c84fb 0x57442f4283892e 0x1634132415d900a))) (q (q (w 0x4a143c245044e 0x15b405740138ada 0x95e2378256815f 0x4d20fac47103e9) (w 0xab406b41358356 0x34e14880d281af 0x20c0c1810d3d 0x4440b040018a16)) (q (w 0x11140b1803e82c3 0xfac119416389ae 0x1f0c00c87b28467 0xa5e48d8118852b) (w 0x3c4076802b02c5 0xeac20c851b0886 0xae28a844f0fe2 0x4a6169812905a1)))) (q (q (q (w 0x58e22284a50d99 0xa7607e84a703bd 0xa7e1f683ef0e05 0x1ffa151c5c110c9) (w 0xe9c3ff42a7874a 0x15c0b883f68577 0xc4c94057897a 0x1064012898d05be)) (q (w 0x141c22882bb1222 0x1ffc28c81cf06d6 0x20f215ec2a70fba 0x21943cd85790a12) (w 0x1fdc3d689090682 0x1f741f283590f42 0x1ea2163c7e5054e 0xe9c16342c981ca))) (q (q (w 0x1ffc15e87e501c2 0xf9408a87ef0982 0x1cac1ac82a70fba 0x263208ac7490356) (w 0xaa400182bd850a 0x24a441c8120858f 0x46c00d80d08243 0x203449f88a7070e)) (q (w 0x71c2ed85e10bc6 0x6ac15c80fd10ca 0x6f43ee40d186b2 0xaec3d642cb854e) (w 0x45608a82cb0577 0x3f415385b90fb9 0x2704125842e8597 0x38406d81ab0fee))))) (q (q (q (q (w 0x2002166c7a101be 0x214c48381fb1296 0xaec16685e90bde 0x1fdc165808701ca) (w 0x1f740d582b90f42 0x1cac06f8359054e 0x25440d040e58e92 0x4d215dc2930516)) (q (w 0xaec08d80d10036 0x176c2f088a9127e 0x1fdc0418865038e 0xae439580fd0f42) (w 0xa9c3ee87490356 0x34200dc0e506b2 0xe1c03e805b0692 0x3f4072801b010e))) (q (q (w 0x6e3a481ab0e56 0x176c2a783e5035d 0xa9c3ee807d038e 0xf943ee40d18356) (w 0x40c4ff40e5854e 0x229c1b883b71232 0x71c2ed85e30a9e 0x1f741ac87f710ca)) (q (w 0x3943ff81ab054e 0x3463a4808301a2 0x12d418383a7058d 0x26fc20c83ab025a) (w 0x36425180e10fca 0x1fbc28c845501a2 0x1d2408a87fd0036 0xa9c3ee836b06f6)))) (q (q (q (w 0x7e40e7872b0ffe 0x61c468401b8ffe 0x6c0f4876481a3 0x332072c77f0ffe) (w 0x1ffc00d876503ca 0x6c15389e48037 0x1ffa00dc43f01ca 0xe543ff4103873e)) (q (w 0xd6c1ae8702822b 0x1f3a096c37506e2 0x40c3df801b022a 0x17fc2c281248207) (w 0x101c37386590086 0x122c1e5822a822b 0x7962728096830f 0xa1a0c9c19b0325))) (q (q (w 0x149c37b419b879e 0x17f432a810483d3 0x237c3c141058bea 0xa1e02d84e709d2) (w 0x93a11ac8530469 0x1cbc153c52707ca 0xe9439d80cd03da 0x180a066c3950e72)) (q (w 0x3343a341ed8a1a 0xae61998404819b 0x2215dc3290585 0x1841818353063e) (w 0xa5a004c05100ce 0x14607b85f10b9a 0x18620c844f04b5 0x3de404869d0f01)))))) (q (q (q (q (q (w 0x96e3e7801b0f7d 0xa5e1cf839502b5 0xaa421380f1033d 0xa1416f814b06d2) (w 0x111422181270216 0x63201fc419007e 0x114420c8073094a 0x265c14b8765019a)) (q (w 0x3c61ca875480e7 0xd4a039c1f900e6 0x7bc039410b8642 0x49e1d287dc80e7) (w 0x1d520a5c82f0805 0xe7c1ca87530412 0xf3c240418d8eba 0x6c1ac83a70ea2))) (q (q (w 0x1d8403987590032 0xe7c3a9420981e2 0x138412742098412 0xfac42d88e0850b) (w 0x8fc11c42978182 0xa8a0d6c1ad042a 0x1f02017c02f09ca 0xe7c3d84215872a)) (q (w 0x8260f782088547 0x282161c8ed0c71 0x25d426942c7874a 0x8ac315847f1046) (w 0xa441e1835906de 0x15e2115c5270ea6 0xd641f2822b0662 0x1d64104845501e2)))) (q (q (q (w 0xb1c3a983c300e6 0xd641f285788457 0x185c305899c8597 0x18c41f489870086) (w 0x61c1b785790536 0xf0c16585270522 0xa6e1ac80f0830f 0x208c07883e502a9)) (q (w 0xdbc0c3862b0666 0x15cc3a582250536 0x130421885270456 0xf0c3ae83fb0412) (w 0x1d643a98291058e 0x1d52039c39f00e6 0x7cc1ca80cd0882 0x1d4c293818d0e96))) (q (q (w 0x1ce039870f073e 0x1cc3a883910ea9 0x7fc127874a80e7 0xb1c03983e50a4e) (w 0xdec1cf815a80e7 0x7bc07880730eca 0xa44070802e80e7 0xd740228114805f)) (q (w 0x31c1e2886d0dce 0x3c61a081cf07f6 0x1a9c07a882302c5 0x45629388c3118a) (w 0x71c000c0370001 0x17c42f289cb121a 0x28020aac1ab048a 0x75a0adc3c3044e))))) (q (q (q (q (w 0x60d581d90002 0x70c0e3808900d9 0x17c42f281551396 0x1b60d581cf07f6) (w 0x203c47a89bb0a81 0x2104091867e8113 0x1acc366853d0776 0x208c40780890ace)) (q (w 0x10c42fa85f70a9e 0x1cc20d81cf07f6 0xeb2091c52706b2 0x5560ff8073048a) (w 0x58e0ff82270ee1 0xe542ae84a5007d 0x114441183a7073e 0x14843e885f50a0e))) (q (q (w 0x13040c4816302b2 0x1c740aa81cf0a32 0x149c29c80730402 0x157201fc1ff0ee2) (w 0x6c435b83ef03ea 0xf3c08a808900de 0x48c132817f02ee 0x146421887d10832)) (q (w 0x80438e87d502aa 0xfc3ec84550a4e 0x1cc0ff8771106e 0xe7c3d883950f82) (w 0x1f043d8835912fe 0x149c1ca8837073e 0xfe0ff8771044e 0x49c10a80190545)))) (q (q (q (w 0x6240cd403f807e 0xfe1d2803e80df 0x179402881dd0405 0x6ac0e783fb0be2) (w 0x24e4072405181c2 0x1dbc3b5876d0032 0x1cc1ca83a7073e 0x2260ff803f0402)) (q (w 0x1cc0448081007d 0x224122807281cb 0x186419586dc822b 0x157427181d701ea) (w 0x1a5434485f11046 0x91412e81cf0b62 0xfc0c48707064e 0x48e25280730112))) (q (q (w 0x1c1c091832b0dad 0x1cc12e81cf0312 0x48e252803f0112 0x73c044825d0655) (w 0x304119412780e6 0x1c5c1a081270da6 0x22403982010246 0x15ea060c4a5007e)) (q (w 0x1b3c032804d0292 0xcac36f406582ea 0x263400180650e0e 0x1c9c3f0841908a2) (w 0xc9c19080c10ffa 0x146425284b5065a 0x394100825d039e 0xb7c01f808900e6))))))) (q (q (q (q (q (q (w 0xe541cf82948183 0x3044df81238fca 0x48a060c03f01ca 0x91c364412381ca) (w 0xbfc36c85ff00c6 0x19ac4dc81990d7a 0x96c3d78269093e 0x1294044824501ca)) (q (w 0x114415e803f137e 0x73c06082010832 0xe7c13e851900e6 0x14641ca82bd001a) (w 0x3041008073039e 0x18e09184510832 0x141c0cf84f50201 0x127c4dc830503f2))) (q (q (w 0x394100825b01c6 0x26fc22884190182 0x18c1b5803f0246 0x1b2a031c3a7072a) (w 0x17e43d287cb0376 0x30643c826b07ca 0x19406080570d7d 0x42c155803d009a)) (q (w 0x3bc24b802502d2 0x9a415480f31372 0xaf4001839f04b6 0xfe40e78519074e) (w 0x1cc12280e50402 0x18c17082e50112 0x26fc25284510832 0xe1ca803f0246)))) (q (q (q (w 0x22401f811504f5 0x9607080730356 0xf63d2802f0f5d 0xa4413487c701e1) (w 0x17b449f890a809b 0xa5c10e80010132 0x73c1fd81ad0472 0x21403e81ab048a)) (q (w 0x13944b3812080af 0xb54490804309be 0x186c31a866d0d7a 0xfec02b817700da) (w 0x3841488245039e 0x19b4489405780fa 0x5dc26e806d08fe 0x242a031c0e102ea))) (q (q (w 0x8e410e8099119a 0x15c1988063035a 0x6ac01e807d010a 0x11542b281f9019a) (w 0x1f1c148804d0f96 0x73c1fd87a5064a 0xe7c12d82690006 0x91410080e5072a)) (q (w 0xf601f808900e6 0xe7c12d802504d1 0xc10080e5072a 0x96c01e8019118e) (w 0xe9c0728395073e 0x1c44113872a8007 0xf62558846804b 0x266201fc1ff0ed5))))) (q (q (q (q (w 0x31c388404d89c2 0xf8c15c405783fe 0x7fc012816c80c7 0xe7c38c872b0786) (w 0x9602b83950e36 0x33202bc56d0185 0x7e4066406583e2 0x1ce0e680cc80db)) (q (w 0x33203ec5170199 0x78c06640898a2a 0x30e0da80cc8183 0x332070c0ed0199) (w 0x8c406640e38396 0x3b64aa80cc81cb 0x332027c04f0199 0xac0664095812a))) (q (q (w 0x18603080cc8057 0x3363de80030f69 0x1f32077c24b0679 0x76c32640f1874a) (w 0x75c273878281e7 0x6400d41019152 0x1f6a00dc8e70033 0x214c01a410b871e)) (q (w 0x6244ed40359126 0x4861cc87c0822b 0x17b40ef8675086d 0x91448684a70247) (w 0x3f412281de824f 0x55610087cc8293 0xc920acc1ef0f99 0x17a444988530c6e)))) (q (q (q (w 0x5643aa80fd121a 0x1f043e680030f8a 0x3c60aa871b01e2 0x119c0be81fd04bd) (w 0x3c40364155818e 0x48c4e040f18f9a 0x7fc3b7412381fa 0x2602078c7cd01e2)) (q (w 0x7220acc0f501fa 0x16bc44980ad003a 0x153c1f28866803b 0xc42c440ad9046) (w 0x2fe1a180be82c7 0x1ca20b4c341108d 0x941a5416d872a 0x9e0138068804b))) (q (q (w 0x1a61458339059d 0x5b413480250e51 0x87c45f402584a6 0xc404281a482db) (w 0xdd4362822106ba 0xd0414581fb00d2 0x137c4d785508063 0x26f43e640698a4a)) (q (w 0xe6407341878f56 0x67e49c8018831b 0x58a068c04701a1 0x58e16a82cf002e) (w 0x69621883c50199 0x159421384f90a95 0xf6a0d6c49708b6 0x26520d8c2df05ca)))))) (q (q (q (q (q (w 0xe543ed404d809a 0x3860708024836b 0x39a0ddc1bd0199 0x73608181cb873a) (w 0x198c04288a90269 0x2161a382990712 0x4d600c839501e1 0x9b411f817f0bad)) (q (w 0x75e0be82e304ce 0x620b4c1690ff5 0x1400941db84c2 0x77628682828027) (w 0x2102027c003009d 0x1fc00e41df88e2 0x32e06f80ca803b 0x9207bc27f01ed))) (q (q (w 0x27bc00c41e38402 0x7ce22f802483e3 0x43a012c1eb0049 0x444235410f8222) (w 0x58626081608223 0x38604480e10855 0x3820f5c04308f5 0xac40ed40e183e6)) (q (w 0xe9c324864303b7 0x196c1cf8645072a 0x7fc3238657074a 0x1ca0f9c79f0006) (w 0xc3f3407d80fa 0x7fc3ba41f98fe6 0x7ac48541fb8006 0x98c44241eb92a6)))) (q (q (q (w 0x2474062805e8403 0x17142e588930b42 0x6ac0c58991033a 0x7ca02fc343008e) (w 0x1e008800d000e 0x3600b81070ebd 0x1f7410980d90359 0x6ac4fd81c5038e)) (q (w 0x45c09440118a0e 0x2c430480a511e6 0x443af85850b12 0x19d42fa87e90962) (w 0x21c449893f0c2e 0x17a42f6880d011a 0x1f4400d87d900b6 0x91409381ab121a))) (q (q (w 0x1f543c680fd026e 0x28400187d30562 0x78c1d387a700da 0x463ed81ff0ee2) (w 0x5fc430823d0751 0x221400981dc802f 0x64422784970a6e 0x125c060802a8027)) (q (w 0x16e00887c08057 0x502014c02905b9 0xad4024406d8272 0x286032874a8093) (w 0xb72052c3d3000d 0xf8419c83fd03ae 0x12b40bd85b08163 0xf61f4803c820f))))) (q (q (q (q (w 0xcc133887b0001 0x12bc4234001848a 0x22fa019c3e90666 0x55c0fa40018002) (w 0x49e1bd820a822f 0x4de1e281298f7a 0x4dc1e2837b0649 0x4e610587bc826f)) (q (w 0x4dc085c3950215 0x3e1f5800e826f 0x4ca0a0c2d90f79 0x141284133800a) (w 0x5ee00286a082af 0x65a072c00501c9 0x140a6418b800a 0x2be00280ae829b))) (q (q (w 0x642075c00501d5 0x140c94191800a 0x1600280128327 0xf841f4828b0481) (w 0xd0402688a51362 0x229c024812c8027 0xd42f1822f0c26 0x12604181530492)) (q (w 0xbb415d8367000d 0xf744c280bb0212 0x3ce07983fe809b 0xebc04e81ed0265) (w 0xbb42798053000e 0x13405c80bb0212 0x51c07983dd130a 0x31436880490426)))) (q (q (q (w 0x48c11d824d0026 0x1fcc09b87ed094e 0x1eac04183410f3a 0x3ec2ac88fa800f) (w 0xf84018812d0276 0x17a4309868b114e 0xd42f183ff045e 0x20c1a081530492)) (q (w 0xdd447b82208027 0x51c409860d0516 0xc610c82290106 0x7e0e8801f020d) (w 0xc61f083e90061 0x19341ad882301ed 0x2c1ff88550516 0xd0400982290062))) (q (q (w 0x1b82005c01f0106 0x2c218800f000e 0x1e743f9813706f6 0x2cc20d85390f56) (w 0x2e01787e2800f 0x1f6c0948083000e 0x1df441687ab0ff6 0x1ffc0938140800f)) (q (w 0x1e1c98007001f 0x82c20382490f79 0x87c063813706f6 0x92420340138682) (w 0x1eac0098006805f 0x4e2003c7db0ff6 0x87c063837b0002 0xe3c1c980068003))))))))) (q (q (q (q (q (q (q (w 0x10e41578074800f 0xa4c14584e503ee 0x178c4538375121e 0xd40a985e90ce2) (w 0x9e2009c0830356 0xc0426c84bf02e2 0x125c10088ff0362 0xc613181650322)) (q (w 0xc4024c22d0ffd 0x3f43f180130426 0x4a41b5882d010a 0x1eac00387f3026e) (w 0x1fb43b187db0efa 0x20c002800a8027 0x1c131812906d6 0x20b4007877d0f56))) (q (q (w 0x4c402b40058026 0x1df40f38004800f 0x17dc0584005871e 0xd40178403045e) (w 0x20c063821f0492 0x1400087da8017 0x3e01287628003 0x2c09440018002)) (q (w 0x1eac3f9879d026e 0xe3c00087db000a 0x1a3c0b040018726 0x1d4a002c5cd0c2a) (w 0xe54000400b83de 0xd8407780b28003 0x20741c088b70386 0x17c42f2854f1046)))) (q (q (q (w 0x101415986590c9a 0x1fcc3ce83e5057e 0x1eac1a080010f9a 0x4e3fd877d105a) (w 0x812017c64d0351 0x262018c3f70652 0x208c2ec81af0f2a 0x36c06f89eb0a9e)) (q (w 0x1e0201ac3e50356 0x47c362818305ea 0x4ac0d38181008a 0x19540ec81950f2a) (w 0x208c49f86170d1e 0x17842f1880d0a9e 0xab401a81c90bb6 0x722026c3e50356))) (q (q (w 0xe1432085e5006a 0x8201ac3e5009a 0x1a3c0d38181008a 0x3bc47985e10c2e) (w 0x7640ca81af0f2a 0xbc406854f1046 0xf940d582ad0566 0x1f340f38763006a)) (q (w 0x863ce87f30002 0x841c2854f005d 0x79c3b1803507ca 0x1fcc00087cd0f56) (w 0x4c3be87fb0f3a 0x39c1ce8013905a 0x2ba010c0010ffe 0x113c26a84b706ee))))) (q (q (q (q (w 0xbe0c884970fe2 0x19b40c281e50701 0x90c02885db0c82 0x16443f6802f0fc6) (w 0x130407387f30f3a 0x2cc3d580010f9a 0xd600087cd07ca 0x20b401a80010395)) (q (w 0x642d6802104c6 0x1df400087cd0ffe 0xc540e081de8043 0x61c1c2819502ba) (w 0x153c41180ad0caa 0xf2405b86a70d5e 0x1f341f287ab0f3a 0x201a01ac4c10002))) (q (q (w 0x149c41983c30586 0x1f3401a82c507ca 0x241441a40358002 0x8400980010f9a) (w 0x20ca009c021006a 0x143f140218032 0x17c32c86510ca6 0x643ff85ad1346)) (q (w 0x43e683e50f56 0x4cc0518684800b 0x13dc2a881ed093e 0x44420c844d09e6) (w 0x5ec09882c1088e 0x2405a8113021e 0x643ff85ad01ce 0x1c201ac0310f9a)))) (q (q (q (w 0x152c075847f076a 0x62c13a82770a6a 0x79c1fc803502ea 0xd0400c87ff0b5a) (w 0x1fec3e681bd0fda 0x44402540358f56 0x13b405e84f30942 0xc74352404b829a)) (q (w 0x53c03388230a96 0x4ac06a80550c9a 0x43c02583b50262 0x55c13782710012) (w 0xd411d825504e6 0x20b41fc80050da2 0x79c3b1808b0dc2 0x16b4073877d0026))) (q (q (w 0x6f43f680190ffe 0x1eac3fd80010f9a 0x1fb401787e2800b 0x19342f285810486) (w 0x1ffc2d680e70cb2 0x1eac00087cd0032 0x25ec05a817a8013 0xd3444c40358346)) (q (w 0x39c01a8157000e 0x27c36880078346 0x79c3b183e50012 0x1ffc1fc87cd0f56) (w 0x20b400282630002 0x79c3b1808b0dc2 0x1f343ff80130efa 0x1ffc073839d0002)))))) (q (q (q (q (q (w 0x16044e140058002 0x261a180470562 0x208c47987950679 0x1ac435385f10bca) (w 0xf9429383c90a7e 0x23404387f30f3a 0x43e681e70ec6 0x143be8013105a)) (q (w 0xee406b85ce800b 0x4e0548147078e 0x264065807f038d 0x1a3c12581af00da) (w 0x17c42f2854f0bb2 0x196432686530f26 0x4aa01ac1ab07ca 0x1fcc3ce80350026))) (q (q (w 0xd0400087cd000a 0x1d8c41687fb003e 0x4e3d5877d03ce 0x10142e783190c99) (w 0x2a40a383c70772 0x1fcc3ce834107ca 0x20b43fd801f000a 0x1df40f387630f56)) (q (w 0x50a01ac0010f9a 0x46c39a828f03aa 0x32c2c2804512de 0x1e5403685d70baa) (w 0x173441186150d1e 0x193432886530be2 0xd041f2812b0cb2 0xd40468087003e)))) (q (q (q (w 0x1fcc3ce87fb0026 0x43e687ab000a 0x1df40f38763105a 0x1e00080068027) (w 0x196401780510fc5 0x1b44004809f0fda 0x1fcc2d68263000e 0x1eac0cf87bd07ca)) (q (w 0x79c3b181990dc2 0x43e683f9105a 0x1402480130efa 0x141168001039a) (w 0x31c42d89d6800b 0x1fc2968886800f 0x5b442581050672 0x31c10f89d7000e))) (q (q (w 0x234043824507ca 0x1e743d58007831e 0x400287cd0fe6 0x43ff80e7073a) (w 0xf940028245104e 0x92004c0010f9a 0xf94063821f03a6 0x243b180050ff6)) (q (w 0x4e00087cd0f56 0x7e1f2835508cd 0x1aaa007c009001d 0x3e42c380df10c2) (w 0x3fc2748361011e 0x153c0d081871002 0x31c00483e50fe6 0x87c00f823f0076))))) (q (q (q (q (w 0x43e687ab001e 0x18c16e401f800a 0x19340eb815f0e9e 0x322012c0c70bea) (w 0x23a017c0bf10b2 0x138c15981c500f2 0x84444988d30702 0x55434085f7046e)) (q (w 0x1d3c03185a30b52 0x31c1f2815f036e 0x208c2a7803b043e 0x5e42ba4035804a) (w 0xd5c4f187e2808f 0x10c01b837f12a6 0x540c280470566 0x5f42f285cd0b5a))) (q (q (w 0x8ec08981310a9e 0x17fc136817508ce 0x9400f80350cb2 0x1fcc00480130982) (w 0x87c01786d10f3a 0xec37087ab001e 0xe43ff81f10f7a 0x1f341f28005018e)) (q (w 0x43402040158002 0x5cc0f587e2806f 0x24c04d80f5003a 0x6e403b837903c2) (w 0xdc0f9806b06ca 0x1ef40898131002a 0x7c401c87ff0b5a 0x173432787ed0a3a)))) (q (q (q (w 0x31c1368175047e 0x17fc233823b0062 0x9400f80350cb2 0x1e743f980130982) (w 0xbc36880090ec6 0xf943d5800f043e 0x1401d86e10f9a 0x20ca002c00107f2)) (q (w 0xb1400087cd03e2 0xa1442b4005800a 0x33a004c0c70792 0x1f6c00087cd0036) (w 0x11dc3814005800a 0xd64106805d06de 0x7fc3b6400f8562 0x208c12c89e88027))) (q (q (w 0xadc08e4015894e 0x1200ec3ef095e 0xe7c009401f873e 0xf940044025800a) (w 0x1c00540098562 0x142c012801f0f6e 0x1e002800101e2 0xc3da86070015)) (q (w 0x1e0038832803f 0x1400383a500b5 0x4078801b0002 0x8840b1860e8003) (w 0x1e0a887ce800b 0x1d3c4c282b90b9d 0x29200dc0c702be 0x1c3e0402587b2))))))) (q (q (q (q (q (q (w 0x1e9400c87a2800f 0x461cc8010805f 0x16a018c38b0edd 0x442440358732) (w 0xe61b58832806f 0x19640fa85ff02f9 0x100c1868223042e 0xed401289150296)) (q (w 0x13843124025818e 0x212c25b85f502b2 0x84c07288bd0f32 0x4063824507ca) (w 0x88c10b820e8077 0x1a1409983c70772 0x14cc29a89011096 0x9401d85510a4a))) (q (q (w 0x1843f882a5018e 0xf9428587ed089e 0x7e412284970982 0xdc04480390c0e) (w 0x406040398002 0x10606087628077 0xe6000839f0072 0x1fb402780c7111d)) (q (w 0x1fec0c48341037a 0xf9401b839d0f56 0x3c41cf80010072 0x1ba43be4035806a) (w 0x194081838b006a 0x9140f480358002 0x10e25381488073 0x482018c0390061)))) (q (q (q (w 0x21d2018c0310716 0x1df401a83e5025e 0x403280310022 0x17d440681008023) (w 0x102018c0fd08ce 0xa1a008c0010022 0x8c16840358562 0x18442e180450236)) (q (w 0x461cf80108047 0xe608180810ec5 0x106063801b0249 0x12dc07189770265) (w 0x774015802d00c2 0x424b80110112 0x64c26880268057 0x30c27882a1085a))) (q (q (w 0x125c008808909fe 0x195402040278002 0xa2c49b402d8bfe 0x49402085cf0c9e) (w 0x9140638715078a 0x2240138072808b 0xad411a40278002 0xc42fb84e90366)) (q (w 0x9c10988bd1172 0x1c5401980d10da2 0x9143f983c5018e 0x1eac07e80110f7a) (w 0xa2c19c82fc804f 0x173c12b864f0156 0x1040be8045042e 0xf1445e812503fa))))) (q (q (q (q (w 0xc612280c70e2a 0x195408c801b002d 0x17e42fe880d11de 0x31c01980310bea) (w 0x1fb407e802701b2 0x9141c9802b0f56 0x14e43de87f30ec6 0xfec008841b0072)) (q (w 0x5e3e684c1006e 0x9143fd818911f9 0x6942ee40278ec6 0x1a3c32a81150fda) (w 0x4401385fb0bfa 0x226c3d587fb0682 0x1200bc037002e 0x1df2002c37500f6))) (q (q (w 0x400b802780ca 0xae0ad8018802f 0x5c00887bd0ec6 0x231a00bc001004e) (w 0x245a013c0010022 0xc62fb88b910a6 0x9e00b8135004d 0x1e8a01cc3a7002d)) (q (w 0x4406680130012 0xfa004c39501e2 0x24015c19f0056 0xe5407880270072) (w 0x76c3a84045802e 0x2402280a10eb6 0x9c001839501e2 0x2600080170072)))) (q (q (q (w 0x1ec200bc01901e1 0x9e0048011027a 0x1ba201cc00101d9 0x404a40458002) (w 0x1260008064808f 0x3a2025c00101c1 0x403e404d8002 0x6408580068003)) (q (w 0x16a003c009004e 0x29a027c009036a 0x3c1b983cb001a 0x174106837f053e) (w 0x1fcc158808d010e 0xe9441b801d02ce 0x914293835901fa 0x13c1c7800901e2))) (q (q (w 0x360138007006e 0x13c00683a50ef9 0xc3ed400d8092 0x3e00680090fa6) (w 0x6400ec38f01e1 0x12c144816a80a3 0x81a025c41906b2 0x12cc08b86810502)) (q (w 0x208c402886f07de 0x230c0bb817f0d4e 0x12c1e782270336 0x3c41ac841b048a) (w 0x1fb40138051071e 0x1df400783a5001a 0x3e0078049074a 0x3c3f580030ff5)))))) (q (q (q (q (q (w 0xe943b14003801a 0x24001800d8eae 0x3e1c7804e8007 0x1df2013c009106d) (w 0x1ef412d804900de 0xdc007801101ce 0x10c009404b8006 0x12c293806f019a)) (q (w 0x1c0088003006e 0x8c12582c88023 0xd414e8311002a 0x7ec3bb80fd0562) (w 0x12c07883fb0022 0x149c0078027006e 0x32001c003000e 0xe01d80030012))) (q (q (w 0x13404885a50b6d 0x34c274835d027e 0x214c1b783750b16 0x196432785f10522) (w 0x193c27087f4800f 0x193c43185ce8013 0x2404201814509c2 0xf1412287150f32)) (q (w 0x218c2f8846c801b 0x6c4c286590c9e 0x4940a28030801f 0xcc258800d001e) (w 0xa44122816f01fa 0x24201400d878a 0x238c00240099202 0x3742ca844b02be)))) (q (q (q (w 0xa4442980d30b16 0x193c0204005878a 0x7a4002400f8bee 0x3400483e9001e) (w 0x1fcc1fd8715078a 0xdc3f18763048a 0x1a002c0c70006 0x101c4a683eb0312)) (q (w 0xd041e280c70012 0x4e41c987ab000a 0x1f6c3b182450fc6 0x21143ca40058006) (w 0x143be4007880a 0xe5402487cd0076 0xc3f1400581e2 0x3601d87628013))) (q (q (w 0x7ec41d83a7007d 0x2c1e182a70ee6 0x12005c00307ca 0x3640004011854e) (w 0x11fc023841f0a02 0x137c03485510512 0x4144ef40018a4a 0x2454133898b078e)) (q (w 0x14b400080970426 0x9141f284e309be 0x6007880b018e 0x21cc35e802d0d75) (w 0x1eac30380250002 0xe41f28245073a 0x1400c87e30fe6 0x40c3be800d0006))))) (q (q (q (w 0x643de80370a16 0x443be4001800a 0xe7c000c001001f 0xe9c00f802e8023) (w 0x44153837b002e 0x11400280370002 0x12000c0490002 0xa3401440118042)) (q (w 0x137c02c84cf083a 0x208c34788730dde 0x193c32686531016 0xf42028007095a) (w 0x31c008834102d2 0x13041f280090fe6 0x9140e783fb0002 0x3c00680050efa))) (q (q (w 0x332004c39f000f 0xdec0008017037e 0x1e8a006c009000a 0xe9c01581bb0056) (w 0x40048007000a 0x2400380050016 0xdec02d8049001a 0x161cc8001800a)) (q (w 0x1f8c003c3a50001 0x7400040038006 0xdec0c680008013 0xf3c10d892a8017) (w 0x143de8359044e 0x40c00185270002 0x1243be80090016 0xe))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 (R u76 Z1440 76) 92),(R Z2457 u44 44),Z3620⟩,⟨(R u14 Z477 14),(R u37 (R u1 Z1678 1) 37),Z2764,Z3820⟩,⟨Z956,(R u101 Z1933 101),(R u121 Z2944 121),Z4004⟩,⟨Z1194,(R (R Z2193 u44 44) u59 59),Z3322,Z4079⟩⟩,⟨⟨(R u1 Z44 1),Z1513,(R (R Z2565 u52 52) u58 58),Z3665⟩,⟨(R u14 Z677 14),Z1750,Z2797,Z3861⟩,⟨(R u92 Z1033 92),(R u101 Z1987 101),(R u92 Z3093 92),Z4027⟩,⟨Z1227,(R u108 Z2266 108),Z3397,Z4099⟩⟩,⟨⟨(R (R Z139 u68 68) u75 75),Z1558,Z2639,Z3724⟩,⟨Z787,Z1813,Z2859,Z3899⟩,⟨(R u21 Z1085 21),Z2028,(R Z3182 u64 64),Z4044⟩,⟨Z1294,Z2340,Z3506,Z4124⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z1609,Z2687,Z3774⟩,⟨Z898,(R u101 Z1891 101),(R u57 Z2924 57),(R Z3978 u60 60)⟩,⟨Z1154,(R u57 Z2080 57),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4061⟩,⟨(R Z1393 u75 75),(R u63 Z2385 63),Z3568,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1475 85),(R u108 Z2462 108),Z3641⟩,⟨Z529,Z1712,Z2769,Z3826⟩,⟨Z980,(R u101 Z1938 101),(R u121 Z2975 121),(R Z4012 u60 60)⟩,⟨Z1200,(R u108 Z2252 108),Z3327,Z4083⟩⟩,⟨⟨(R u65 Z71 65),(R u14 Z1517 14),Z2590,Z3680⟩,⟨(R u14 Z687 14),Z1760,Z2812,Z3874⟩,⟨(R u85 Z1061 85),(R u101 Z1997 101),(R u57 Z3111 57),(R Z4031 u60 60)⟩,⟨Z1235,(R u37 Z2278 37),Z3425,Z4109⟩⟩,⟨⟨(R Z162 u12 12),(R u63 Z1563 63),Z2644,Z3739⟩,⟨Z797,Z1822,(R (R Z2880 u52 52) u64 64),Z3907⟩,⟨(R u85 Z1108 85),Z2043,Z3205,Z4048⟩,⟨(R (R Z1314 u28 28) u58 58),(R u14 Z2345 14),Z3512,Z4128⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R Z1630 u64 64),Z2698,Z3780⟩,⟨Z904,(R u101 Z1901 101),(R u57 Z2928 57),Z3985⟩,⟨(R u85 Z1159 85),Z2112,Z3303,Z4066⟩,⟨(R u92 Z1427 92),(R u63 Z2390 63),Z3574,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1496,(R Z2485 u80 80),Z3652⟩,⟨(R Z534 u12 12),Z1726,Z2776,Z3830⟩,⟨Z989,(R u37 Z1960 37),(R u121 Z2979 121),Z4019⟩,⟨Z1217,(R u108 Z2257 108),Z3335,Z4087⟩⟩,⟨⟨(R u1 Z92 1),Z1533,Z2594,Z3712⟩,⟨Z748,Z1773,(R u63 Z2824 63),Z3879⟩,⟨(R u85 Z1073 85),Z2011,(R u57 Z3124 57),Z4036⟩,⟨(R u57 Z1248 57),(R u101 Z2317 101),Z3460,Z4115⟩⟩,⟨⟨Z331,Z1582,Z2675,Z3760⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1842 u44 44) u52 52),Z2902,(R Z3915 u60 60)⟩,⟨Z1129,Z2057,Z3209,Z4053⟩,⟨Z1353,Z2358,Z3519,Z4133⟩⟩,⟨⟨Z429,(R u92 Z1637 92),(R u37 (R u21 Z2716 21) 37),Z3786⟩,⟨Z929,(R u37 Z1907 37),(R u121 Z2934 121),Z3991⟩,⟨(R u85 Z1170 85),(R (R Z2140 u44 44) u58 58),Z3307,Z4070⟩,⟨(R u92 (R u76 Z1432 76) 92),(R u63 Z2401 63),Z3579,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u14 Z1506 14),(R u121 Z2516 121),Z3658⟩,⟨(R u14 Z625 14),Z1732,Z2792,Z3835⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1974 37),(R u121 Z3027 121),Z4023⟩,⟨Z1223,(R u108 (R u76 Z2262 76) 108),Z3341,Z4092⟩⟩,⟨⟨(R u1 Z103 1),(R Z1547 u78 78),(R (R Z2618 u52 52) u59 59),Z3718⟩,⟨(R (R Z773 u75 75) u80 80),Z1785,Z2842,Z3883⟩,⟨(R u21 Z1078 21),Z2022,Z3158,Z4040⟩,⟨(R u121 Z1277 121),(R u14 Z2333 14),Z3491,Z4119⟩⟩,⟨⟨Z344,Z1596,Z2682,Z3764⟩,⟨Z883,(R u108 Z1849 108),Z2909,Z3970⟩,⟨(R u21 Z1140 21),(R u57 Z2067 57),(R u63 Z3231 63),Z4057⟩,⟨(R (R Z1364 u28 28) u59 59),Z2372,Z3536,Z4137⟩⟩,⟨⟨(R u14 Z465 14),(R Z1656 u80 80),(R u101 (R u85 Z2742 85) 101),Z3792⟩,⟨Z943,(R u37 Z1913 37),(R u121 Z2939 121),Z3996⟩,⟨Z1188,(R Z2168 u74 74),Z3317,Z4074⟩,⟨(R u92 (R u76 Z1436 76) 92),Z2435,Z3616,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1449 21),(R (R Z2458 u44 44) u64 64),Z3632⟩,⟨(R u14 Z478 14),(R u101 (R u65 Z1692 65) 101),Z2765,Z3821⟩,⟨Z959,(R u101 Z1935 101),(R u121 Z2945 121),Z4008⟩,⟨Z1195,(R (R Z2194 u44 44) u59 59),Z3323,Z4080⟩⟩,⟨⟨(R u1 Z45 1),(R u14 Z1514 14),(R (R Z2567 u52 52) u58 58),Z3668⟩,⟨(R u14 Z678 14),Z1752,Z2803,Z3866⟩,⟨(R u21 Z1044 21),(R u101 Z1988 101),(R u92 Z3096 92),Z4028⟩,⟨Z1228,(R u108 (R u76 Z2267 76) 108),Z3410,Z4103⟩⟩,⟨⟨Z151,Z1559,Z2641,Z3733⟩,⟨(R u14 Z791 14),Z1814,Z2862,Z3902⟩,⟨(R u85 Z1103 85),Z2029,(R Z3183 u58 58),Z4045⟩,⟨(R (R Z1310 u28 28) u58 58),Z2341,Z3508,Z4125⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R Z1627 u28 28),Z2688,Z3775⟩,⟨Z899,(R u101 Z1892 101),(R u57 Z2925 57),Z3982⟩,⟨(R u85 Z1156 85),(R u57 Z2083 57),(R u63 (R Z3237 u59 59) 63),(R Z4062 u60 60)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z2387,Z3569,(R Z4145 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1487 85),(R u108 Z2466 108),Z3645⟩,⟨Z531,Z1723,Z2770,Z3827⟩,⟨Z981,(R u101 Z1941 101),(R u121 Z2976 121),Z4014⟩,⟨Z1201,(R u108 (R u76 Z2253 76) 108),Z3328,Z4084⟩⟩,⟨⟨Z88,Z1518,Z2591,Z3707⟩,⟨(R u14 Z688 14),Z1765,(R u63 Z2814 63),Z3875⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),(R u57 Z3112 57),Z4032⟩,⟨(R u57 Z1239 57),(R u37 Z2287 37),Z3427,(R Z4111 u60 60)⟩⟩,⟨⟨(R Z163 u12 12),(R u63 Z1566 63),Z2645,Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),Z1825,(R (R Z2881 u52 52) u64 64),Z3908⟩,⟨(R u85 Z1109 85),Z2045,Z3206,Z4050⟩,⟨(R u92 Z1325 92),Z2346,Z3514,Z4129⟩⟩,⟨⟨Z406,(R (R Z1631 u28 28) u64 64),Z2699,Z3782⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3986⟩,⟨(R u85 Z1166 85),Z2117,Z3304,Z4067⟩,⟨(R u92 (R u76 Z1428 76) 92),(R u63 Z2392 63),Z3575,Z4150⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1500,Z2488,Z3653⟩,⟨Z618,Z1727,Z2777,Z3831⟩,⟨Z992,(R u37 Z1961 37),(R u121 Z2980 121),Z4020⟩,⟨Z1218,(R u108 (R u76 Z2258 76) 108),Z3337,Z4088⟩⟩,⟨⟨(R u1 Z99 1),Z1539,Z2607,Z3713⟩,⟨Z749,Z1774,Z2829,Z3880⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2016,(R u121 Z3137 121),Z4037⟩,⟨(R u57 Z1251 57),(R u101 Z2320 101),Z3463,Z4116⟩⟩,⟨⟨Z334,Z1585,Z2677,Z3761⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1843 u44 44) u52 52),Z2906,Z3963⟩,⟨(R u21 Z1130 21),Z2058,Z3210,Z4054⟩,⟨Z1355,Z2361,Z3521,Z4134⟩⟩,⟨⟨(R u65 Z449 65),(R u92 Z1639 92),(R u37 (R u21 Z2719 21) 37),Z3787⟩,⟨Z930,(R u37 Z1908 37),(R u121 Z2935 121),Z3992⟩,⟨(R u85 Z1171 85),(R (R Z2141 u44 44) u58 58),Z3308,Z4071⟩,⟨(R u92 Z1433 92),Z2412,Z3613,(R Z4156 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1507,Z2541,Z3660⟩,⟨Z657,Z1734,Z2793,Z3840⟩,⟨(R (R Z1013 u28 28) u52 52),Z1983,(R u121 Z3039 121),Z4024⟩,⟨Z1224,(R u108 Z2263 108),Z3351,Z4095⟩⟩,⟨⟨(R u1 Z104 1),Z1553,(R (R Z2619 u52 52) u59 59),Z3719⟩,⟨(R (R Z775 u75 75) u80 80),Z1791,Z2851,Z3885⟩,⟨(R u21 Z1080 21),Z2023,(R (R Z3179 u58 58) u64 64),Z4041⟩,⟨Z1282,Z2335,Z3495,Z4120⟩⟩,⟨⟨Z346,(R Z1601 u127 127),Z2684,Z3767⟩,⟨Z894,(R u108 Z1855 108),Z2910,Z3972⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4058⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2377 u78 78),Z3563,(R Z4138 u60 60)⟩⟩,⟨⟨(R u14 Z466 14),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),Z3810⟩,⟨Z944,(R u37 Z1915 37),(R u121 Z2940 121),Z3998⟩,⟨Z1189,Z2170,Z3318,Z4075⟩,⟨(R u92 (R u76 Z1437 76) 92),Z2437,Z3617,(R Z4162 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1455 21),(R (R Z2460 u44 44) u64 64),Z3635⟩,⟨Z479,(R u101 (R u65 Z1698 65) 101),Z2766,Z3823⟩,⟨Z962,(R u101 Z1936 101),(R u121 Z2973 121),Z4010⟩,⟨Z1197,(R (R Z2195 u44 44) u59 59),Z3325,Z4081⟩⟩,⟨⟨Z61,Z1515,Z2588,Z3670⟩,⟨(R u14 Z683 14),Z1755,Z2806,Z3868⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z3105,Z4029⟩,⟨Z1229,(R u108 (R u76 Z2268 76) 108),Z3422,Z4104⟩⟩,⟨⟨Z157,(R u63 Z1560 63),Z2642,Z3735⟩,⟨(R u14 Z792 14),Z1818,Z2863,Z3905⟩,⟨(R u85 Z1106 85),Z2030,Z3194,Z4046⟩,⟨(R (R Z1311 u28 28) u58 58),(R u14 Z2342 14),Z3509,Z4126⟩⟩,⟨⟨(R Z402 u68 68),(R (R Z1628 u28 28) u64 64),Z2690,Z3776⟩,⟨Z901,(R u101 Z1895 101),(R u57 Z2926 57),Z3983⟩,⟨(R u85 Z1157 85),(R u121 Z2100 121),Z3301,Z4063⟩,⟨(R u92 Z1424 92),(R u63 Z2388 63),Z3570,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1490 85),(R u108 Z2467 108),Z3649⟩,⟨Z532,Z1724,Z2771,Z3828⟩,⟨Z982,Z1958,(R u121 Z2977 121),Z4017⟩,⟨Z1215,(R u108 Z2255 108),Z3331,Z4085⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1519 14),Z2592,Z3708⟩,⟨(R u14 Z692 14),Z1770,(R u63 Z2815 63),Z3876⟩,⟨(R u85 Z1065 85),(R u101 Z2000 101),(R u63 (R u57 Z3117 57) 63),Z4034⟩,⟨(R u57 Z1242 57),Z2299,Z3428,Z4112⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u63 Z1571 63),Z2646,Z3758⟩,⟨(R u21 (R u1 Z842 1) 21),Z1831,(R (R Z2884 u52 52) u64 64),Z3913⟩,⟨(R u85 Z1111 85),Z2047,Z3207,Z4051⟩,⟨(R Z1339 u74 74),(R u14 Z2347 14),Z3515,(R Z4130 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1632 u28 28) u64 64),Z2700,Z3783⟩,⟨Z924,Z1905,(R u121 Z2931 121),Z3987⟩,⟨(R u85 Z1167 85),Z2135,Z3305,Z4068⟩,⟨(R u92 Z1429 92),(R u63 Z2394 63),Z3577,(R Z4151 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z1501,(R u57 Z2490 57),Z3654⟩,⟨(R u14 Z619 14),Z1728,Z2778,Z3832⟩,⟨Z995,(R u37 Z1970 37),(R u121 Z2981 121),Z4021⟩,⟨Z1221,(R u108 (R u76 Z2259 76) 108),Z3338,Z4089⟩⟩,⟨⟨(R u1 Z101 1),Z1541,(R (R Z2615 u52 52) u59 59),Z3715⟩,⟨(R (R Z771 u75 75) u80 80),Z1775,Z2838,Z3881⟩,⟨Z1076,Z2017,(R u121 Z3138 121),Z4038⟩,⟨(R u121 Z1268 121),Z2329,Z3465,Z4117⟩⟩,⟨⟨Z335,Z1587,Z2678,Z3762⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1844 u44 44) u52 52),Z2907,Z3966⟩,⟨(R u21 Z1131 21),Z2059,(R u63 Z3226 63),Z4055⟩,⟨Z1358,Z2367,Z3524,Z4135⟩⟩,⟨⟨(R u65 Z450 65),(R u92 Z1643 92),(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨Z936,(R u37 Z1910 37),(R u121 Z2936 121),Z3994⟩,⟨Z1182,(R (R Z2143 u44 44) u58 58),Z3309,Z4072⟩,⟨(R u92 (R u76 Z1434 76) 92),Z2417,Z3614,(R Z4157 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1511,(R (R Z2562 u52 52) u58 58),Z3661⟩,⟨Z660,Z1735,Z2794,Z3841⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1985 101),(R u121 Z3040 121),Z4025⟩,⟨Z1225,(R u108 (R u76 Z2264 76) 108),Z3359,(R Z4097 u60 60)⟩⟩,⟨⟨(R u65 Z127 65),Z1554,Z2630,Z3721⟩,⟨(R u14 Z780 14),Z1797,(R Z2856 u127 127),Z3886⟩,⟨(R u21 Z1081 21),Z2024,(R (R Z3180 u58 58) u64 64),Z4042⟩,⟨Z1288,(R u14 Z2336 14),Z3500,(R Z4121 u60 60)⟩⟩,⟨⟨Z374,Z1606,Z2685,Z3769⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),Z2911,Z3973⟩,⟨(R u21 Z1144 21),(R u57 Z2074 57),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4059⟩,⟨(R (R Z1366 u28 28) u59 59),Z2382,Z3564,Z4139⟩⟩,⟨⟨Z469,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),Z3811⟩,⟨Z945,Z1931,(R u121 Z2941 121),Z4000⟩,⟨Z1191,Z2188,Z3319,(R Z4076 u60 60)⟩,⟨(R u92 Z1438 92),Z2444,Z3618,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u21 Z1456 21),(R (R Z2461 u44 44) u64 64),Z3639⟩,⟨Z528,(R u101 (R u65 Z1703 65) 101),Z2768,Z3825⟩,⟨Z969,(R u101 Z1937 101),(R u121 Z2974 121),(R Z4011 u60 60)⟩,⟨Z1199,(R Z2222 u75 75),Z3326,Z4082⟩⟩,⟨⟨(R u65 Z68 65),(R u14 Z1516 14),Z2589,Z3672⟩,⟨(R u14 Z684 14),Z1758,(R u63 Z2811 63),Z3873⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R u63 (R u57 Z3106 57) 63),Z4030⟩,⟨Z1230,(R u108 (R u76 Z2269 76) 108),Z3424,Z4105⟩⟩,⟨⟨Z160,(R u63 Z1562 63),Z2643,Z3737⟩,⟨(R u14 Z793 14),Z1819,Z2875,Z3906⟩,⟨(R u85 Z1107 85),Z2031,Z3204,(R Z4047 u60 60)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u14 Z2344 14),Z3510,Z4127⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R (R Z1629 u28 28) u64 64),Z2691,Z3778⟩,⟨Z903,(R u101 Z1896 101),(R u57 Z2927 57),Z3984⟩,⟨(R u85 Z1158 85),(R u121 Z2102 121),Z3302,Z4065⟩,⟨(R u92 (R u76 Z1426 76) 92),Z2389,Z3572,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1493 85),(R u108 Z2472 108),Z3651⟩,⟨(R Z533 u12 12),Z1725,Z2775,Z3829⟩,⟨Z983,(R u37 Z1959 37),(R u121 Z2978 121),Z4018⟩,⟨Z1216,(R u108 (R u76 Z2256 76) 108),Z3333,Z4086⟩⟩,⟨⟨(R u1 Z91 1),Z1530,Z2593,Z3710⟩,⟨Z747,Z1771,(R u63 Z2823 63),Z3878⟩,⟨(R u85 Z1068 85),Z2009,(R u63 (R u57 Z3118 57) 63),Z4035⟩,⟨(R u57 Z1245 57),(R u101 Z2311 101),Z3452,Z4114⟩⟩,⟨⟨Z300,(R u63 Z1572 63),Z2674,Z3759⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1839 u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z3914⟩,⟨(R u85 Z1112 85),Z2051,Z3208,Z4052⟩,⟨Z1341,(R u14 Z2348 14),Z3517,Z4131⟩⟩,⟨⟨(R u1 Z411 1),(R u92 Z1633 92),(R u37 (R u21 Z2710 21) 37),Z3784⟩,⟨Z927,(R u37 Z1906 37),(R u121 Z2932 121),Z3988⟩,⟨(R u85 Z1168 85),(R (R Z2138 u44 44) u58 58),Z3306,Z4069⟩,⟨(R u92 (R u76 Z1430 76) 92),(R u63 Z2399 63),Z3578,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u14 Z1503 14),Z2511,Z3656⟩,⟨(R u14 Z621 14),Z1729,Z2790,Z3833⟩,⟨Z1001,(R u37 Z1971 37),(R u121 Z2982 121),Z4022⟩,⟨Z1222,(R u108 Z2261 108),Z3339,Z4090⟩⟩,⟨⟨(R u1 Z102 1),Z1544,(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨(R (R Z772 u75 75) u80 80),Z1782,Z2839,Z3882⟩,⟨(R u21 Z1077 21),Z2019,(R Z3155 u127 127),Z4039⟩,⟨(R u121 Z1274 121),Z2330,Z3488,Z4118⟩⟩,⟨⟨Z343,Z1591,Z2681,Z3763⟩,⟨(R u85 (R u65 Z875 65) 85),Z1845,Z2908,Z3969⟩,⟨(R u21 Z1133 21),Z2064,(R u63 Z3227 63),Z4056⟩,⟨(R (R Z1363 u28 28) u59 59),Z2369,Z3525,Z4136⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R u92 Z1650 92),(R u101 (R u85 Z2736 85) 101),Z3791⟩,⟨Z941,(R u37 Z1911 37),(R u121 Z2938 121),Z3995⟩,⟨Z1187,(R u108 Z2154 108),(R Z3315 u127 127),Z4073⟩,⟨(R u92 Z1435 92),(R Z2429 u127 127),Z3615,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u14 Z1512 14),(R (R Z2563 u52 52) u58 58),Z3663⟩,⟨(R (R Z669 u69 69) u78 78),Z1737,Z2796,Z3854⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1986 101),(R u108 Z3090 108),Z4026⟩,⟨Z1226,(R u108 (R u76 Z2265 76) 108),Z3393,(R Z4098 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u63 Z1557 63),Z2636,Z3722⟩,⟨(R u14 Z781 14),Z1808,(R Z2858 u127 127),Z3897⟩,⟨(R u21 Z1083 21),Z2025,(R (R Z3181 u58 58) u64 64),Z4043⟩,⟨Z1293,(R u14 Z2339 14),Z3501,Z4122⟩⟩,⟨⟨Z379,Z1608,Z2686,Z3773⟩,⟨Z897,(R u101 Z1889 101),(R u57 Z2923 57),Z3977⟩,⟨(R u21 Z1145 21),(R u57 Z2076 57),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4060⟩,⟨(R Z1367 u59 59),Z2383,Z3566,Z4143⟩⟩,⟨⟨(R u14 Z476 14),(R u37 (R u1 Z1677 1) 37),Z2753,Z3816⟩,⟨Z946,(R u101 Z1932 101),(R u121 Z2943 121),Z4002⟩,⟨Z1193,(R (R Z2191 u44 44) u59 59),Z3321,Z4077⟩,⟨(R u92 (R u76 Z1439 76) 92),(R (R Z2456 u44 44) u64 64),Z3619,(R Z4165 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
