import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2751764 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033720928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113757855906) (lf 16040714439) (lf 1728691)) (node (node (lf 86321394720901) (lf 117661971955796) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 119311441764505) (lf 3490065)) (node (lf 17044108140563) (lf 136901614280857) (lf 122609976598687) (lf 3490121)) (node (lf 121506572230797) (lf 125908377247941) (lf 7584161833) (lf 131951059927056))) (node (node (node (lf 4630683653) (lf 116559507521576) (lf 4630683653) (lf 4630683653)) (lf 1035923583015338118) (lf 123709085573265) (lf 140754200232120)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 14832853147) (lf 3522845)) (node (lf 118207768879239) (lf 1548349) (lf 9445746397716005191888) (lf 3162463)) (node (lf 88521357615247) (lf 963883583311200390) (lf 1941739) (lf 15771828248))) (node (node (node (lf 2617434119) (lf 126455917625396) (lf 2617434119) (lf 2617434119)) (lf 8560118005452542083208) (lf 14698569875) (lf 17181819070)) (node (node (lf 1220629) (lf 16643981419) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 121510733455517) (lf 3195179)) (node (lf 119309428072601) (lf 1564735) (lf 1062977070778040516) (lf 3309933)) (node (lf 123705863954589) (lf 1695939) (lf 8855504637150434525356) (lf 131951865233436))) (node (node (node (lf 22541666164741) (lf 14228676692) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 990910679573217428) (lf 3252619)) (node (lf 117108257235091) (lf 101716973740197) (lf 53332690001999) (lf 3211583)) (node (lf 102815008776339) (lf 21475328048) (lf 1071983720075411622) (lf 3473785)) (node (lf 29140078370853) (lf 15906480325) (lf 13577312605488510992464) (lf 131951999451166)))) (node (node (node (node (lf 1597573) (lf 15436374118) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 8781650092566125265038) (lf 991287)) (node (node (lf 112710479126669) (lf 14227955796) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 136904298930389) (lf 3162391)) (node (lf 30238650343447) (lf 136351858360472) (lf 1843297) (lf 3244363)) (node (lf 8117288054694580748428) (lf 954875284410613892) (lf 128108608659625) (lf 10200834072))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 57727649128487) (lf 132505178579089) (lf 17248919741)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719401) (lf 1810525) (lf 3178789)) (node (lf 1253401) (lf 4094074909) (lf 9445746396616225063072) (lf 3318163)) (node (lf 87421577519247) (lf 12101532530699875680264) (lf 62129722662989) (lf 10469269532))) (node (node (node (lf 11208302727) (lf 548918) (lf 11208302727) (lf 11208302727)) (lf 876603) (lf 186923151433796) (lf 2105593)) (node (lf 46732801122323) (lf 797232803100295312) (lf 123709890928797) (lf 3326251)) (node (lf 7969822186296669536392) (lf 4228309023) (lf 1062977070777794724) (lf 3309935)) (node (lf 88521223381137) (lf 1053962173398220994) (lf 13503516619794991923246) (lf 92369580261406))) (node (node (node (lf 2751668233) (lf 15033983072) (lf 2751668233) (lf 2751668233)) (lf 7315234853) (lf 1761367) (lf 3350935)) (node (lf 86321931657349) (lf 101716973625493) (lf 123710025195735) (lf 3440961)) (node (lf 981886983818403986) (lf 1614019) (lf 57731273498665) (lf 3219847)) (node (lf 55528894275589) (lf 1695823) (lf 13577312604388730732592) (lf 12080021539)))) (node (node (node (node (lf 1335443) (lf 16107044899) (lf 1335443) (lf 1335443)) (lf 56627600613383) (lf 62128917192783) (lf 2039929)) (node (node (lf 9961593105863934074886) (lf 123159664394326) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702695) (lf 1008925627905638552) (lf 3424537)) (node (lf 47832447000599) (lf 4228341787) (lf 193520556818524) (lf 3391829)) (node (lf 8117414157133615890572) (lf 6912860231) (lf 136905372803301) (lf 10200989720))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 1080978823360118928) (lf 17181802684)) (node (node (lf 1812127763) (lf 131956697071716) (lf 1812127763) (lf 1812127763)) (lf 7583703085) (lf 53332555767837) (lf 3309863)) (node (lf 153933305790472) (lf 103916399665309) (lf 59930162274341) (lf 3490145)) (node (lf 105014031999119) (lf 647245) (lf 16175177957) (lf 10469425180))) (node (node (node (lf 11208417415) (lf 15033172022) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 1531274456545656852) (lf 17249018081)) (node (lf 29138736029701) (lf 837768498751226002) (lf 14832804045) (lf 3473717)) (node (lf 50029859676187) (lf 12819226783) (lf 128108608643271) (lf 3457393)) (node (lf 1335331) (lf 5436448781) (lf 16175194319) (lf 13087522846))) (node (node (node (lf 92919001325703) (lf 15436636262) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 122610110881991) (lf 3547567)) (node (lf 117108257235077) (lf 846776247694688404) (lf 123710025162911) (lf 3547567)) (node (lf 51131384569877) (lf 1613893) (lf 7047274537) (lf 86871082516496)) (node (lf 125905692598437) (lf 6375989319) (lf 9445818464107210014928) (lf 548899)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 6510223377) (lf 141303956054201)) (node (node (lf 96217938911367) (lf 15772336214) (lf 96217938911367) (lf 96217938911367)) (lf 12819226791) (lf 6241869851) (lf 3277083)) (node (lf 87421443301523) (lf 12819325107) (lf 123710025212121) (lf 3359063)) (node (lf 10551960982613777399830) (lf 127008023109831) (lf 1080992019110461608) (lf 117657945423896))) (node (node (node (lf 1543577607) (lf 116560312827956) (lf 1543577607) (lf 1543577607)) (lf 101716705222823) (lf 14698586323) (lf 17248936159)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 7583703057) (lf 123709890978005) (lf 3457321)) (node (lf 101715094462601) (lf 12685058221) (lf 13134568226422339960868) (lf 3457381)) (node (lf 8191210140627843072142) (lf 12175328519692063703106) (lf 16175177901) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 1925174) (lf 1122313) (lf 1122313)) (lf 1532067) (lf 121510599237829) (lf 17248952545)) (node (lf 46732801122309) (lf 169328817643540) (lf 8265136760400524181660) (lf 3522871)) (node (lf 102815008792731) (lf 175926021685296) (lf 1071984270166999238) (lf 3252619)) (node (lf 1368227) (lf 14832771277) (lf 131407143362735) (lf 125354929586206))) (node (node (node (lf 92919001391241) (lf 16107044931) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 999917878962077846) (lf 3244301)) (node (lf 117110136348821) (lf 3691307031) (lf 14967070935) (lf 3342663)) (node (lf 103914654638235) (lf 5704818693) (lf 8121032805) (lf 117657408552976)) (node (lf 99517413499013) (lf 14966989007) (lf 9445818464106941382832) (lf 14228414548))))) (node (node (node (node (node (lf 1106053) (lf 15301640227) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 13893165199) (lf 15168323762)) (node (node (lf 95117487743109) (lf 123159530176596) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 136904298930391) (lf 3391763)) (node (lf 30238247673875) (lf 136901614182553) (lf 14967038111) (lf 3539273)) (node (lf 121508719730843) (lf 117111747289221) (lf 8121032745) (lf 136349106503696))) (node (node (node (lf 4630814725) (lf 117659019165736) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 132505178595473) (lf 136904768684216)) (node (node (lf 7674566190327676371080) (lf 15033262176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 14967070875) (lf 3359007)) (node (lf 118208171532435) (lf 4094124085) (lf 9445746397716005191840) (lf 3211615)) (node (lf 105014166282395) (lf 1035941177349128326) (lf 1958123) (lf 131951596797976))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 8043744303020015894674) (lf 17181687998)) (node (node (lf 15944596496403) (lf 16644923512) (lf 15944596496403) (lf 15944596496403)) (lf 132503030833321) (lf 14832853149) (lf 3244331)) (node (lf 6789122479188201341064) (lf 4228341815) (lf 1062977070778040484) (lf 3342701)) (node (lf 88521357598865) (lf 1794255) (lf 1957999) (lf 136349911810076))) (node (node (node (lf 1677795333) (lf 14362001475) (lf 1677795333) (lf 1677795333)) (lf 4094042157) (lf 972894631594852500) (lf 3260675)) (node (lf 99516339626131) (lf 101716973740181) (lf 53332690001951) (lf 3350935)) (node (lf 837756402579759250) (lf 1597507) (lf 1908841) (lf 3506553)) (node (lf 55528357437477) (lf 13758931085) (lf 13577312605488510992432) (lf 136350046027806)))) (node (node (node (node (lf 1204359) (lf 1925155) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 1712209) (lf 843863)) (node (node (lf 95118293049477) (lf 15772319828) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 123709622493337) (lf 3277079)) (node (lf 47830836387863) (lf 1531963) (lf 53332690051153) (lf 3260747)) (node (lf 8117414157133615939732) (lf 1026932878448541828) (lf 136905372803303) (lf 10939990040))) (node (node (node (lf 13221568645) (lf 11275165736) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 132506252353681) (lf 17248788669)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 53332555817045) (lf 3309861)) (node (lf 1261021641035644936) (lf 4094009373) (lf 15504023779) (lf 3408225)) (node (lf 105014032031895) (lf 1477237857080344584) (lf 62129722662957) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 1597494) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 186923151433748) (lf 2105585)) (node (lf 15944596496389) (lf 12550840499) (lf 15101305037) (lf 3375413)) (node (lf 7969822190145161576584) (lf 4228243487) (lf 1892455) (lf 3342703)) (node (lf 123705863938201) (lf 1679437) (lf 16175194343) (lf 98966650126366))) (node (node (node (lf 79790579942186610048679940) (lf 15301640259) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 52232641372183) (lf 3416479)) (node (lf 99516339658901) (lf 846777897163571364) (lf 15101321435) (lf 3473729)) (node (lf 981886983952621714) (lf 1630403) (lf 7584161895) (lf 3416479)) (node (lf 88253503491431971867082756) (lf 5436465223) (lf 132507192107241) (lf 12080930868)))) (node (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 6510223437) (lf 25233924200)) (node (node (lf 87420906365063) (lf 125358687682646) (lf 87420906365063) (lf 87420906365063)) (lf 12819243183) (lf 1117015867454554264) (lf 3473689)) (node (lf 30238650327059) (lf 12819341499) (lf 1585320401457348688) (lf 3473749)) (node (lf 1302559) (lf 6912925767) (lf 132506789388457) (lf 10201096216))) (node (node (node (lf 13221666949) (lf 12080037940) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 1080987069898670224) (lf 17181671612)) (node (node (lf 1234000593027235859) (lf 136354743648356) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 3288670225) (lf 53332555702301) (lf 3375401)) (node (lf 153933305774088) (lf 12685107381) (lf 1603340847951945796) (lf 3514795)) (node (lf 7010483411371519295630) (lf 647235) (lf 132507057823949) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 15301640246) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 121510599237843) (lf 17248952545)) (node (lf 46730922074117) (lf 1482805) (lf 121510330736797) (lf 3506485)) (node (lf 10404369013426366930962) (lf 105015844126878) (lf 131407277777095) (lf 3482023)) (node (lf 303139) (lf 6241755205) (lf 16175194287) (lf 116558836432926))) (node (node (node (lf 84122371432581) (lf 876611) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 999917878962176198) (lf 3383707)) (node (lf 117110136316053) (lf 846777897163456660) (lf 15101321423) (lf 3211591)) (node (lf 10478164998020038606868) (lf 5704884293) (lf 66528037642341) (lf 92368640737296)) (node (lf 99517145063557) (lf 7449731143) (lf 9445818464107210014896) (lf 1335363)))) (node (node (node (node (lf 2483101701) (lf 11274731560) (lf 2483101701) (lf 2483101701)) (lf 127004935774343) (lf 7583965201) (lf 136904835801273)) (node (node (lf 113810124955783) (lf 131955757547606) (lf 113810124955783) (lf 113810124955783)) (lf 11745419407) (lf 6376087579) (lf 3293467)) (node (lf 118207768879251) (lf 12819325083) (lf 123710025113761) (lf 3178845)) (node (lf 10551960982613777399822) (lf 118211393151111) (lf 1117024664621465768) (lf 123155503644696))) (node (node (node (lf 2617319431) (lf 117659824472116) (lf 2617319431) (lf 2617319431)) (lf 101716705222821) (lf 14295916691) (lf 17248936127)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 15101305051) (lf 3506473)) (node (lf 101715631349909) (lf 12685058205) (lf 130307497681093) (lf 3506533)) (node (lf 8191210140077751713934) (lf 1695949) (lf 15906676941) (lf 123155772080156))) (node (node (node (lf 22541666164743) (lf 16107044918) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 121510599237781) (lf 141303956250849)) (node (lf 83418980840616371454885892) (lf 169328347742228) (lf 1826911) (lf 3178813)) (node (lf 120407194837147) (lf 21475344444) (lf 1071984270166999206) (lf 3408249)) (node (lf 1466531) (lf 15906513101) (lf 16040714415) (lf 126454441230366))) (node (node (node (lf 756683911430455428) (lf 16107724912) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906349229) (lf 999917328870719638) (lf 3326221)) (node (lf 117110136283269) (lf 1396149973036613654) (lf 122610245099679) (lf 3408201)) (node (lf 86322065875085) (lf 6778560517) (lf 7047258153) (lf 123154966773776)) (node (lf 125906229502117) (lf 16040730831) (lf 9445818463007429755056) (lf 14362001443))))) (node (node (node (node (node (lf 1204357) (lf 15302156388) (lf 1204357) (lf 1204357)) (lf 8412526040113556504708) (lf 16040845519) (lf 991335)) (node (node (lf 112709673787525) (lf 125358553464916) (lf 112709673787525) (lf 112709673787525)) (lf 4228259887) (lf 123709622509721) (lf 3178773)) (node (lf 47830433718291) (lf 101716906541208) (lf 14966972575) (lf 3162443)) (node (lf 103914654638229) (lf 125908377182341) (lf 132506789404901) (lf 85772107743256))) (node (node (node (lf 78582687194285503361908741) (lf 123156577386536) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786663461) (lf 132506252353741) (lf 1153058409375531192)) (node (node (lf 7674638247921714299016) (lf 15772418144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 14698569883) (lf 3490079)) (node (lf 118208171532423) (lf 4094124061) (lf 9445746397716005126304) (lf 3277151)) (node (lf 122606352326811) (lf 7046995977) (lf 1925347) (lf 136349643374616))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034107016) (lf 1744981) (lf 140753462083774)) (node (node (lf 29138736029715) (lf 136355548954736) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833297) (lf 123709890928845) (lf 3260715)) (node (lf 7969714099905612644488) (lf 4228341791) (lf 1044961022799544484) (lf 3260783)) (node (lf 123705863954585) (lf 1925327) (lf 62129856897103) (lf 10603487262))) (node (node (node (lf 1677860873) (lf 14362894422) (lf 1677860873) (lf 1677860873)) (lf 3288702989) (lf 990909030104334484) (lf 3293443)) (node (lf 117108525670547) (lf 103916265447589) (lf 53332689936415) (lf 3375425)) (node (lf 981871590655615122) (lf 565315) (lf 62129454243941) (lf 3539321)) (node (lf 55528894308389) (lf 15906611405) (lf 13577312605488510795824) (lf 11274616867)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 30239321546759) (lf 6510223439) (lf 843831)) (node (node (lf 112711552966797) (lf 131955623329876) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 136903762026649) (lf 3375385)) (node (lf 30238247673863) (lf 4228358203) (lf 1585320401457348688) (lf 3293515)) (node (lf 8117414157133615939724) (lf 1630279) (lf 132506789404841) (lf 92369177608216))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929636) (lf 1080987069898670284) (lf 15906611389)) (node (node (lf 1204243) (lf 15301697636) (lf 1204243) (lf 1204243)) (lf 7583703087) (lf 53332555816989) (lf 3326245)) (node (lf 153933305790484) (lf 33538661785629) (lf 8634112179769926238370) (lf 3440993)) (node (lf 105014032031887) (lf 1477237857751449608) (lf 13429734148749316948012) (lf 92369446043676))) (node (node (node (lf 11208351879) (lf 14227767350) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 186922681532436) (lf 2105569)) (node (lf 29139004497941) (lf 12148170899) (lf 123709890863261) (lf 3391797)) (node (lf 7969822190145161560200) (lf 11732412989545260630046) (lf 61029808136231) (lf 3408241)) (node (lf 123705863938193) (lf 6241787981) (lf 132507192058063) (lf 10603642910))) (node (node (node (lf 84122371432583) (lf 15302418532) (lf 84122371432583) (lf 84122371432583)) (lf 7315234829) (lf 1540282755446259734) (lf 3457285)) (node (lf 117108525703317) (lf 846777897163571348) (lf 123710025162959) (lf 3506497)) (node (lf 1286173) (lf 1728707) (lf 62129454243881) (lf 3383707)) (node (lf 88255274378863047984037892) (lf 6376005711) (lf 141303419363565) (lf 442403)))) (node (node (node (node (lf 873787397950718084) (lf 16643981347) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 62128917192781) (lf 141303956185305)) (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 11879702671) (lf 1794139) (lf 3490073)) (node (lf 30238650327047) (lf 12685107379) (lf 193520556818512) (lf 3490133)) (node (lf 52231030431767) (lf 5839052807) (lf 136904835899561) (lf 13087473688))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 101716168335525) (lf 1080987069898653840) (lf 15839494332)) (node (node (lf 10134659219) (lf 15435915366) (lf 10134659219) (lf 10134659219)) (lf 7583703081) (lf 12839366271999406604316) (lf 3408169)) (node (lf 101715094462613) (lf 12685107357) (lf 1603340847951945764) (lf 3539297)) (node (lf 8191075032088930599054) (lf 745551) (lf 132507057823917) (lf 13087506460))) (node (node (node (lf 13356032135) (lf 15435874358) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 119311307530437) (lf 17249018097)) (node (lf 46732801155093) (lf 33538661720085) (lf 14832803997) (lf 3522869)) (node (lf 10404369013426501148690) (lf 4228358193) (lf 128108608413863) (lf 3506545)) (node (lf 319523) (lf 7315628109) (lf 16040911055) (lf 117658348077086))) (node (node (node (lf 92918464454789) (lf 1925187) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 999917878962176150) (lf 3211529)) (node (lf 99516339626117) (lf 34638307581975) (lf 123710025097375) (lf 3227975)) (node (lf 10478164998020038557708) (lf 6778626117) (lf 7584161893) (lf 9664118800)) (node (lf 125906229469349) (lf 7449862223) (lf 8892402629997261095088) (lf 1597603)))) (node (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 62128917192721) (lf 140754200363224)) (node (node (lf 927837191354310790) (lf 136353804124246) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040452263) (lf 14967087323) (lf 3440925)) (node (lf 87421443301511) (lf 12550824091) (lf 141302345441489) (lf 3277149)) (node (lf 10551960982613777367054) (lf 127007486173319) (lf 893035) (lf 125354526933016))) (node (node (node (lf 4764803079) (lf 123157382692916) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123428) (lf 14698602707) (lf 16040845503)) (node (node (lf 14161240211) (lf 16107044971) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 123709890977949) (lf 3522857)) (node (lf 101715094446217) (lf 12684992669) (lf 130307766132933) (lf 3539301)) (node (lf 88521357631641) (lf 1679555) (lf 15906676909) (lf 125354795368476))) (node (node (node (lf 1677795335) (lf 16643981366) (lf 1677795335) (lf 1677795335)) (lf 1053944579064430754) (lf 121510330671253) (lf 3195139)) (node (lf 86321931657363) (lf 1387141674136010772) (lf 53332690034775) (lf 3244349)) (node (lf 120407060603027) (lf 175926021685296) (lf 1044962122311188646) (lf 3424633)) (node (lf 1859747) (lf 14027432077) (lf 8855513644349823500462) (lf 10604077086))) (node (node (node (lf 9887797121270329483268) (lf 16643981379) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218125) (lf 123709622509781) (lf 3211535)) (node (lf 6641530511650192507012) (lf 101716973658265) (lf 14967070879) (lf 3424585)) (node (lf 103914386186389) (lf 55531042086981) (lf 8121098345) (lf 125353990062096)) (node (lf 125906229436549) (lf 14027448463) (lf 1859795) (lf 14362632278))))) (node (node (node (node (node (lf 1335429) (lf 15435874339) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 16040714383) (lf 991319)) (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 3288719375) (lf 136903762043033) (lf 3277077)) (node (lf 17044108140551) (lf 136351858458792) (lf 8265145767599913156766) (lf 3195211)) (node (lf 6936696433977169445004) (lf 1026937276964839618) (lf 136904835916005) (lf 86871619387416))) (node (node (node (lf 10000343173) (lf 125355600674856) (lf 10000343173) (lf 10000343173)) (lf 26940786663433) (lf 123709085556881) (lf 17248919773)) (node (node (lf 7674638256168252850316) (lf 131956428636256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 999920078253867162) (lf 3522847)) (node (lf 711652314142883974) (lf 4094074925) (lf 9445746397715736690848) (lf 3293535)) (node (lf 105014166282391) (lf 1477237857751449668) (lf 1941613) (lf 86871887822876))) (node (node (node (lf 10134560903) (lf 136351522422836) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 51132995510293) (lf 15973728446)) (node (lf 46730922074131) (lf 132503030800529) (lf 15101305045) (lf 3309867)) (node (lf 7969822190145161576596) (lf 4228309039) (lf 1062975421309026468) (lf 3285391)) (node (lf 123705863954577) (lf 1794243) (lf 62129856897071) (lf 10940039198))) (node (node (node (lf 2751602697) (lf 15033172035) (lf 2751602697) (lf 2751602697)) (lf 7315267629) (lf 990910679573102740) (lf 3326211)) (node (lf 117110136283283) (lf 103916265447573) (lf 12913148743045081579550) (lf 3408193)) (node (lf 981886983952629915) (lf 581699) (lf 7047274597) (lf 3187075)) (node (lf 55528088969221) (lf 15906480269) (lf 13577312605488242360368) (lf 11275624488)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 7583965263) (lf 712759)) (node (node (lf 1171471) (lf 136353669906516) (lf 1171471) (lf 1171471)) (lf 7449600047) (lf 136904298930329) (lf 3408153)) (node (lf 47830433718279) (lf 4094124059) (lf 1585320401457348688) (lf 3342667)) (node (lf 8117414155484147122316) (lf 5839118407) (lf 136904835915945) (lf 98966247473176))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 1008921229322190992) (lf 17181802716)) (node (node (lf 1543675923) (lf 15772450916) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 53332555767885) (lf 3211559)) (node (lf 1261021641035644936) (lf 11658617006051033448476) (lf 1876069) (lf 3473761)) (node (lf 122608365592731) (lf 1477237857751433224) (lf 13429720636300764741676) (lf 98966515908636))) (node (node (node (lf 13355835527) (lf 14362001462) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 1531274456545656852) (lf 17249018097)) (node (lf 46731190542357) (lf 12550824083) (lf 15101304989) (lf 3424565)) (node (lf 1269787) (lf 12819325087) (lf 131407277777123) (lf 3441009)) (node (lf 123705863905425) (lf 7315529805) (lf 132507192058031) (lf 10603749406))) (node (node (node (lf 92918464454791) (lf 15435874371) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 119311441748167) (lf 3514795)) (node (lf 99516071190661) (lf 828761849185206420) (lf 15101321431) (lf 3522881)) (node (lf 51131384569883) (lf 1859779) (lf 8121032807) (lf 85771570872336)) (node (lf 99517413531813) (lf 5436465167) (lf 132507057856721) (lf 1335350)))) (node (node (node (node (lf 1089541) (lf 16644333688) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 7584096337) (lf 141303956185273)) (node (node (lf 113810124972175) (lf 14362173526) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 6376104027) (lf 3522841)) (node (lf 84023517546408279781031942) (lf 12685107355) (lf 193520556802128) (lf 3539285)) (node (lf 10551816850382935736334) (lf 98531217821735768159698950) (lf 136905372803241) (lf 116558433779736))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402149) (lf 14430150867) (lf 140753327849660)) (node (node (lf 10403094675) (lf 15772467302) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 12839352759550854397980) (lf 3424553)) (node (lf 101715631349911) (lf 103915996946589) (lf 1603338648727093284) (lf 3391845)) (node (lf 8191210140627843104918) (lf 745539) (lf 16175177933) (lf 116558702215196))) (node (node (node (lf 7305658333200028598407) (lf 876598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925295) (lf 121510330785989) (lf 17249018081)) (node (lf 46732801187861) (lf 169328817643556) (lf 14832738461) (lf 3359031)) (node (lf 87421711769747) (lf 175926021685296) (lf 131407143297191) (lf 3539313)) (node (lf 1351843) (lf 7315496973) (lf 16040911023) (lf 123155906297886))) (node (node (node (lf 92919001325701) (lf 1597547) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 972895731106496662) (lf 3293449)) (node (lf 117108525670533) (lf 4228309015) (lf 15101321375) (lf 3293511)) (node (lf 88521223397525) (lf 6778691653) (lf 62129454227497) (lf 9664225296)) (node (lf 125905424130181) (lf 14027448519) (lf 9445818464107209818288) (lf 14227767331)))) (node (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (lf 783718705347707014) (lf 132506252353743) (lf 140754200363192)) (node (node (lf 10035389090457605750792) (lf 125359358771296) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819226767) (lf 14832853203) (lf 3490077)) (node (lf 118208171548823) (lf 855787295844221082) (lf 123709622460577) (lf 3293533)) (node (lf 88521357615255) (lf 127008023044231) (lf 909419) (lf 126454038577176))) (node (node (node (lf 2617368583) (lf 125356405981236) (lf 2617368583) (lf 2617368583)) (lf 8560081976655523119240) (lf 14430134419) (lf 17181819102)) (node (node (lf 7748434236364146507923) (lf 16108052592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849681) (lf 14832853205) (lf 3162411)) (node (lf 101715631349897) (lf 851282596235411612) (lf 130307497435301) (lf 3178861)) (node (lf 88521357631633) (lf 1794253) (lf 15906480301) (lf 126454307012636))) (node (node (node (lf 2751537159) (lf 14227767363) (lf 2751537159) (lf 2751537159)) (lf 1417261) (lf 990910679573217476) (lf 3227907)) (node (lf 99516071190675) (lf 103916265447603) (lf 53332690034719) (lf 3277117)) (node (lf 120409073885339) (lf 21475344432) (lf 1071984270166769830) (lf 3449251)) (node (lf 1351717) (lf 14832738501) (lf 1974385) (lf 15771877406))) (node (node (node (lf 9887797121271134814221) (lf 16644595832) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8707709976289488437388) (lf 136903762043093) (lf 3326223)) (node (lf 1237015) (lf 136901614280873) (lf 14967038159) (lf 3457353)) (node (lf 121506572230805) (lf 55531042021381) (lf 66528037642281) (lf 126453501706256)) (node (lf 6641602578041397330052) (lf 14966972615) (lf 1859763) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f0a463c34906b5 0xca431a88c989aa 0x1d7c39648cb8642 0xcdc17948cd8d22) (w 0xbca467c0f503f2 0x1cda468c0f503e6 0x23563a688d38ed6 0x1a34339871908d9)) (q (w 0x11b2339c4e30262 0x35416c48d789c6 0x236e27f847291b3 0x1b5a38cc76d0e31) (w 0x237e34688dd8eda 0x238602d80610001 0x11842d880330715 0x238e21c862f08be))) (q (q (w 0x5de0bb80b702c5 0x6240c8831702d5 0x239e08f847491cb 0x23a619480cd05b1) (w 0x88246bc10b11ad 0x192431748eb8532 0x20fa477c84711db 0x2212478c8450b62)) (q (w 0x1a72479c88d0b62 0x1b9a34ec6cf0ebe 0x1da438348f58ed6 0x19f61dc867d11ef) (w 0x23e617e83011061 0x1b3a47dc6490c39 0x1dac38846cf8ebe 0x1cc247fc72b11fb)))) (q (q (q (w 0x240e37689018e66 0x241e1ae89058a2a 0x144a47ac8f50d99 0xc0c42345139202) (w 0x15a47cc8f91032 0x193431949098436 0x243646e86e49217 0x18d2487c1bd0369)) (q (w 0x18da488c4a90b4e 0x19bc34f49138b62 0x1b1c394870c8d3f 0xbb248ac24b0772) (w 0x19a43644917859a 0x10dc23046c98496 0x246e39585169233 0xd7a48ec33b0c65))) (q (q (w 0x140c473491f8682 0x24860de814491cf 0xd7a491c4d508c1 0x1b32492c5151206) (w 0x21fc00a49278ed6 0x16dc31b487f902e 0x1ccc369492989ae 0xb6c496c7151257)) (q (w 0x1d4c389492f889a 0x23fc28b49318e72 0x19ac388844c9267 0x24de47a8360926b) (w 0x1c5249cc93308a1 0x24b4226493b8e66 0x24fe324861e927b 0x9024a0c2ff0c3d))))) (q (q (q (q (w 0x1d724a1c1d703b2 0x251e37489458ebe 0x92a4a4c4a90c65 0x131c48546c78d8e) (w 0x2536267891c9297 0x576220815d094d 0x11063e387d10029 0x1f4608f81210236)) (q (w 0x79415a893705b9 0x254647a82d8929f 0xbea4a9c329118e 0xc04419490d921a) (w 0x1d7c37449558f22 0x183c3c849578d6e 0x256e3af86fc92b3 0x14541d6895d8e5a))) (q (q (w 0x1b0c3ac865e92bf 0xce412e49618002 0x1ade3af86b692c7 0x14524b1c33312c5) (w 0x24cc22449659202 0x129a4b3c4a906ee 0x150a4b4c15b0986 0xcf412e496b8b76)) (q (w 0x79429b496d866a 0x199e334866692df 0x19a633587110891 0x38c48b49718df6) (w 0x25ce0f2822c922f 0x35c22549758aee 0x15ec29b49778962 0x240c1ad497983ca)))) (q (q (q (w 0xd6a4bec51112f7 0x25fe16c88f591ea 0x1cac4c0c4170a2d 0x261630788329307) (w 0x18fc4c3c4710c39 0x262e23f861c9313 0xe824c6c60f1099 0x8c24c7c63f07fe)) (q (w 0x1c0433786bb056a 0x19be2c08417075a 0x1eca339c10b0ce5 0x1c024c8c777037e) (w 0x264e35d87018e66 0x4cc34bc6710d2d 0x265e1bb8448932b 0x24ccc0cf0f5d))) (q (q (w 0x4ca4cdc6610cbe 0x15ec1d5499d80d2 0x15ec4b883aa933f 0x5640db497180d2) (w 0x268e21e86029343 0x20fa4cfc069133d 0xddc42949a586ee 0x1af633886bc934f)) (q (w 0x97236cc6710db1 0x16041d649a98432 0x26b603489ab882e 0x1b524d7c0d505b5) (w 0x258412546d58ce2 0x26c6067813292c3 0x15124d9c95d0a2d 0x1c4422549b586e2)))))) (q (q (q (q (q (w 0x26de39587118cd6 0x105c1d349b98a2e 0x1b0e361824a9377 0x22c24dcc4171371) (w 0x1c241dc49bd8af6 0xcdc198825c8e13 0x1d463a98750937f 0x145c2f489c18e5e)) (q (w 0x145c4ae83a69387 0x271620b83770aea 0x271e1bb8575074d 0x272627e815b094d) (w 0x24e24e5c3770899 0x105c49c49cd8962 0x1b343b5868e939f 0x274e46986fa93a3))) (q (q (w 0x80617282730401 0x1d5a4bac2b512e9 0x19c637785e90ce2 0x1cde33587370a6d) (w 0x9724eac9c70df6 0x1d4c37f48cf919e 0x26624ebc6930dff 0x2ec168499981aa)) (q (w 0x276e4eb813293b3 0xd7a4eec0810321 0x276c4d549df8dd2 0x233428b49db80d2) (w 0x23824f1c13313c3 0x150a32fc6610cbe 0xdc422646618b7a 0x279647e868e91c3)))) (q (q (q (w 0x12bc22449e7889a 0x27ae388868e93d3 0x1d4c35c49ed8266 0x4b24f7c6930d73) (w 0x26ba4f8c44b13ca 0x136c28849f383a6 0x27de086813093eb 0x1ba4348c75f0d21)) (q (w 0xd7c4fdc12d13f3 0xd7c38886e693fb 0x23641a088f493ff 0x280e248861c9403) (w 0x1f32502c4b10f61 0xdac1d04a078216 0x282e03181329413 0x263a506c60f10b5))) (q (q (w 0x26242484a0f86d6 0x155430e85570a12 0x284423f8a0e9423 0x155430e855700aa) (w 0x10dc23a4a0f8c92 0x19ac36682d89423 0x87e0ec821e8cd7 0x208a366c60f1035)) (q (w 0xe142a24a138c1e 0xd844fc8130942b 0x183c4404a1780d2 0x286e06881329433) (w 0x28760f2857b045d 0xb6250fc1570315 0x24ae09686951256 0x119a510c9d70261))))) (q (q (q (q (w 0xd3c3234a23870a 0xdac4c583a0944b 0x26564ca8734944f 0x10b2514c5110182) (w 0x72405080a90112 0x28b648185169457 0x1cec29c4a2f86be 0x12343114a318e66)) (q (w 0x2841ee842c9467 0x1db43594a358152 0x121c47d46d78dae 0x283e5078555146f) (w 0x18fa51cc6550bf1 0xe841ff8a3b8c92 0x155c02a836b141e 0x283e49989768743))) (q (q (w 0x23d416b4a3d8962 0x28ce1818a3291eb 0x1c8a51fc31d0c05 0x23de27383b911ee) (w 0x1ccc39884170a29 0x29064c688808e63 0x1872521c3010c45 0x123c30e4a45891a)) (q (w 0x29263078890948f 0xd7a525c60f10a5 0x155c4c7490d921a 0x4b24c7c05506d6) (w 0x263a526c2fb11be 0x15562ab85551312 0x23622abc60f10a1 0xf842a1493d927a)))) (q (q (q (w 0x8c44c983aa9313 0xd824c7c06906ee 0x19242aa49fb93f6 0x293e21b84628aab) (w 0x29462fc83db0be5 0x272529c47f0c45 0x27bc099429b8536 0x295603485810462)) (q (w 0x160452bc0690461 0x296e06787b094b3 0x18c252ec4830c41 0x2540544a5f84e2) (w 0x4ae4f2812a8153 0x1572530c4890c41 0x29962c38a638a56 0x1132533c5d704b9))) (q (q (w 0x13b42394a698256 0x29b627b864294d7 0x944165820305d5 0x1d7e3af874e94df) (w 0x149a498c9310a65 0x148a538c41f09da 0x1582539c4e9097a 0x29d610385c3071a)) (q (w 0x113a38aca310e29 0x1d4c39c444f925a 0x52c01381468e73 0x52e2c38622804f) (w 0x1bf2518c0eb05e5 0xebc37ec5e90ebe 0x29e6033841b14ef 0x284218fc159063d))))))) (q (q (q (q (q (q (w 0x16c43184a1188fa 0x29f6025855c94f7 0xbaa53fc0f308c5 0xdc41d74a818bfe) (w 0x2a1620d83ae9507 0x29fa543c5ff05dd 0xf6c2944a7f886e 0x199e33380009513)) (q (w 0xeba545c4ef08f1 0x1d7c3ae4a8d80ce 0xad415987808ebb 0x1bbe37886ee8ebf) (w 0x131c230435d86ba 0x2a462958558951f 0x1122353c6f10d4d 0x14f431747158e2a))) (q (q (w 0x2a564a3835e9527 0x190a54bc6ef06bd 0x80a54cc25d069e 0xa6a016c02d04ea) (w 0x75c016404d809a 0x9d60ed82d0805b 0xe8a14dc5a30bb9 0xdbc29642d186d6)) (q (w 0xe1e1b483868747 0xe22221c36d0885 0xda41c5438986d2 0x8860ec82208717) (w 0x80a296c5a10b81 0x75c0ff420383ae 0x8160eb820483ff 0x8022e0c1d911d5)))) (q (q (q (w 0xc744ec420183ae 0x23ae2408a7e8bbb 0x16b22d7c59d0b5d 0x75410a45ad8b3a) (w 0x84e0ea8212842b 0x7aa1cbc367072d 0x167c2e441eb83a6 0x7b60e981ec8b93)) (q (w 0x29ba4ecc33914bd 0xf1c4714a5f84b2 0x263e2bd898e91c7 0x2537c2b714f1) (w 0x197400046658cca 0x633180008cbb 0x2ca012c66d0049 0x1afc12540b38d06))) (q (q (w 0x19b6360824a8cc7 0xee2125c6c50495 0x1c1c1dc46838e0a 0x1b0638583b88d7f) (w 0xee2362c70d0771 0x1db435143b98e1e 0x2ce3b580b28d47 0x1a02012c7530049)) (q (w 0x1ccc34a46818e66 0x1a9639986a48d2b 0x1a22350c6f10d41 0x1d9c39046898ece) (w 0x198e3b386628de3 0x1972341c7670d05 0x1da4336465d8ed2 0x1afe3b486be8cdb))))) (q (q (q (q (w 0x1d1237ac7590de9 0x1d1c00047058e8e 0x92e3a3824a8003 0x19da360c7470d81) (w 0x1ca434d46778e52 0x1bde39486f68d37 0x1c9a383c7290e3d 0x1ca4332470b8e52)) (q (w 0x1b1639486c48ccb 0x1ab233fc6e30cfd 0x1b8c33d46ad8dc6 0xf061e080148cf7) (w 0x521b6c36d0029 0x21dc00a436986d2 0xd8e1b180148dc7 0x521b5c36b0029))) (q (q (w 0xef400a436f86de 0xf1e1e38014877b 0x52386c81f0029 0x218400a470f90da) (w 0x1c8643d80148e3f 0x52393c8650029 0x21c400a47299096 0x1d163ca80148e67)) (q (w 0x523a3c8690029 0x1ed400a4753906e 0x4e00983c8802b 0xf223acc7f50791) (w 0x3c1e440098012 0xf264078758801f 0x17721d1c1dd0745 0x203437145dd83b6)))) (q (q (q (w 0xd8e3f983628dc7 0x1c321b7c1dd06dd 0x2014387470d8fce 0x1c7e3fc871e8e1f) (w 0x1c9a390c8130e41 0x1fbc39447278ffa 0x1cce40487328e53 0x1d1a3a2c78b0e89)) (q (w 0x1fac3a947479002 0x563d580148ea7 0x29ba3acc3bf11c5 0x79416d47678b02) (w 0x3c004836c8ed3 0x10ec31f85d10ed7 0x1e562d385468edb 0xb5a3d5c1e50a71))) (q (q (w 0x13cc3b547b583ca 0x10e42d085b70eda 0x131c230862f0876 0x1db649387b48ed7) (w 0x24007801310fd 0x10942f847f59186 0x9ec31945b38b66 0xf8440fc52d101f)) (q (w 0x212e3178467106f 0x251c1ad4861898e 0x16342e585f290cb 0x190c150835290d3) (w 0x15cc42d486d8c7e 0x15e4429487190a6 0x22142b9888c90ef 0x207e40f862e8ae7)))))) (q (q (q (q (q (w 0x1f8a41bc83708bd 0x24dc16b487b8212 0x24de254851091c7 0x2824a3c9570459) (w 0xbaa537c293053e 0x297c1658a798062 0xbcc016819094bf 0x12c4067844a805b)) (q (w 0x2a6e067845094ff 0x24e254ec417075d 0x114254fc4b1019e 0x2a8e0998aa193ca) (w 0xeba552c4b1019e 0x1af411949b39366 0x26cc4e187350a62 0x105c03482b51302))) (q (q (w 0x2aa626d847a954f 0x2582555c47f0c41 0xbb2105c20b0422 0x266a4b0c2cb14be) (w 0x10541dc4a5f8206 0x24442f44aad8822 0x137c28849118a2e 0xcbc1a684ad155f)) (q (w 0x19b455686db0dc2 0xc3618686c90cc6 0xc342d581e30a69 0xd3620b8910861b) (w 0x1d443b18901056a 0x177c2b986130ec2 0xb2c18f45ab911e 0x4c417a8230863f)))) (q (q (q (w 0x1b8615a83608db7 0x1d9437785ab0642 0x177c44785730c26 0x16742cf85e28ae7) (w 0x7540e9822c8b57 0x13ec21e89689563 0x10fc09180be92d3 0x38c0ab82cd017f)) (q (w 0x1af434b86da9567 0x1a2e000868a8db7 0x31c0208ab5822e 0x4cc098823101a6) (w 0x2ade35e8ab10d2e 0x1d0636287410b5d 0x34c063810d0ccd 0x4b255cc1330262))) (q (q (w 0x199a55dc103018e 0x2adc06980c7020e 0x2af634b81330262 0x2ac430986b90ec1) (w 0x1d743094abf902a 0x2b0646085ab0ebb 0x2b0e2bf85771165 0x190a562c4ab0891)) (q (w 0x2b263ec8ac78a06 0x4b2557c4ab155d 0x14b2565c0c70202 0x26dc2884acd87ca) (w 0x2b3e27c87f4936f 0x179a568c10913e1 0x181410a4ad38b86 0x8b4358828b15ab))))) (q (q (q (q (w 0x112406385310cca 0x169c31a84a90896 0x23f43b286bd0bc6 0x184c3b087510eb6) (w 0xa3c1868360845b 0x2adc030805b045a 0x234c3b286ef05a6 0x1d8c48089110eb6)) (q (w 0x8b630987610ea2 0x18402d8acb1335 0x2abc3848aad157a 0xa3e20a84110d2e) (w 0x1d94147822d10a5 0x1d443b189011222 0x1bbc1af86130ec2 0x182430987651092))) (q (q (w 0x2b0c2b98ac1157e 0x1d5c03486da845b 0x140c32385c30bce 0xa3e1a083490fc6) (w 0x1bb43a889011221 0xa3c186c35f0dd6 0x29a147cac3082e 0x92c36f4573812e)) (q (w 0xa3c42e424b865e 0x1a1a116c22d113a 0x140c239428f8002 0x40c061812c8dbf) (w 0x1b6c32f86c2957b 0xcac1af8343068e 0x1af455886ef06c2 0xd3232fc697157a)))) (q (q (q (w 0x1d843a887631202 0x18ca55ecac30c26 0xdc453b4abf87ca 0x3e431a84650b4e) (w 0x230432f4a7789aa 0x1d5c488465f90fa 0x29dc3e1865f0e6a 0x10dc5618069082e)) (q (w 0x29de07d84608cbf 0x13ee28084fb0fe9 0x2af444e865f10b9 0x30c332422d845a) (w 0x8cc29885e88cbf 0x1a420b83af157b 0x2b5e37783609583 0x2b0c56cc6130eca))) (q (q (w 0x2b0256dc22d0642 0x256c3a888b31586 0xd8437486eb0d6e 0x8b6116832115b6) (w 0xeba561c4af1229 0x178256dc06906ee 0x2b7e3188add8b4e 0x2b8604980870141)) (q (w 0x92571c4150a2d 0x79c03080d306fe 0x16c0838130804b 0x2b9629a880286ff) (w 0x43452f4ae783a6 0x2ba6034813094bf 0x8b2575c6a70331 0xd94224422d856a)))))))) (q (q (q (q (q (q (q (w 0x2bbe060813295db 0x8ba578c30905e5 0x1a5c02d81310082 0x1cfc2d64af38d7a) (w 0xddc3344af58d06 0x2be6309875b15ef 0x99c57ac59d15e9 0x2bf6325863e95f7)) (q (w 0x2bfe42d88550b96 0x4ca580c5cb0c7d 0xd944cf4b038042 0x14c44cf4b0586ce) (w 0x1a2408b8af30086 0x16b457a873f09be 0x1d8c3808b0504ce 0x1a40988133015e))) (q (q (w 0x190a021c7650d2e 0x215c47b42678c96 0x2bc40ef85348a63 0x14c40ca835b0642) (w 0xdec34545318252 0x234c5798539022e 0x1d8c3808b050eb6 0x1a40988133015e)) (q (w 0x216a08bc7650d2e 0xa744b1437b84ce 0xdea2d6c1d90b46 0x2bc4190835b0682) (w 0x14c426f811703be 0x4c4060804315ce 0x1a42098b050266 0x1bbc11682230252)))) (q (q (q (w 0x1d6c46987650d2e 0x136c30987630e02 0x145c288860907da 0x10e30987631202) (w 0x45e0ea81d3045d 0x45a1bdc37d0cd1 0xa3c06d437d80d2 0x1a260ef8af0851f)) (q (w 0x1a2e03080d30265 0x199a578c0611605 0x79c0998131015e 0x1a5c3b24b038456) (w 0x2c0e1bf8b02960f 0x2400780130e51 0x31c06184b69613 0x1c24360899b0e3a))) (q (q (w 0x2bee1ea8afa9617 0x2c3625584ad01b5 0x41c34286f109cd 0x12bc259828f01b6) (w 0x36e05784970762 0xa1e14282870339 0x14c2342cb070c25 0x4cc060822315f6)) (q (w 0xeb2298c4970262 0x8b4285853107e2 0x1d6c46986ef0086 0x1a5c11587630e02) (w 0x1f82298c6130eca 0x10dc23246f18a06 0x2c3e28187cc960f 0xee2588c60515fe))))) (q (q (q (q (w 0x43438b0d10ae 0xb4c588837f1606 0x4c409980af03ce 0x184c3b286970456) (w 0x8b42988515081a 0x184c3b189010086 0xf3406d85148003 0x79c09881330002)) (q (w 0x1a5c02182d30456 0x184c3b189010eca 0x1d9434b8ae88003 0x1abc56a40db8c26) (w 0x8bc09980af0cba 0xdfe190835a8457 0x1af434b80690455 0x36c309876515e6))) (q (q (w 0x2bc429b40db8552 0x1d9434b800101b6 0x1824309875b11a6 0x36e2d3862e8003) (w 0x2044573822b8c96 0x21e411585328a63 0x234c298800106ca 0x12a411686130eb6)) (q (w 0x167429a40018086 0x8ae1f785148087 0xeba298c03506d1 0x16c4fb46878832) (w 0x4304885280b7 0x4c007870e8003 0x18411949f78012 0x1a4119406183ce)))) (q (q (q (w 0x2b5634a812c83cf 0x2b9e09989ef0465 0x157a578c7010ec5 0x10341cb4af38b96) (w 0x8cc06086889607 0x1cdc35a46898266 0x10dc07c84648e6f 0x14c60eb8530961b)) (q (w 0x1a22588c4db08f1 0x88c09486970d7a 0x3fc1c68b108d13 0x2c4e2ce85329623) (w 0x18c258ac5d10c7d 0xce619c8b178b72 0x29a4b0c96104b9 0x140421181b50302))) (q (q (w 0x6060928093001e 0x1a22211c64b0c65 0x1d9456c832100d2 0x1c22000c0010c26) (w 0x4c2344c3970dea 0xd0432046f5919a 0x62c180009633 0x156a58dc6051129)) (q (w 0x174c4b14b1d8b96 0x2c7e211864b0c7e 0x2c8615482af0d8d 0x4591c609109d) (w 0x2c9632583388003 0x4c004800f0e4d 0x25741d74b279132 0x255c118495d8a2a)))))) (q (q (q (q (q (w 0x10dc23d495786be 0x1a5c5778b069653 0x14544ae873506e2 0x25864b1896095df) (w 0x16dc2fb83d90c5d 0x13e427f82930fea 0x25842e9863f0c82 0x230c40b864b0672)) (q (w 0x27e409949618612 0x135c26187f49657 0x8b44b088c4965b 0x40948223113a) (w 0xebc0848a208003 0x1a4c37f83ae845b 0x29fe47e8a7e92c3 0x118423183df0715))) (q (q (w 0x2cc600280e7165f 0x2a62599c64f1315 0xce4321863f0542 0x2cde2e7855e966b) (w 0x2ce612e8963162d 0x11d42398053024d 0x10dc23f8b311677 0x3c009836c967b)) (q (w 0x130c26b86030012 0x2c7c1d182cb0ba2 0x2bfc2a5886d0c7e 0x1ec43f788590bbe) (w 0x269c000864f154a 0x1a40948b3d109a 0xdc41d54aff8002 0x3ec37f8463167f)))) (q (q (q (w 0xe34098836b0d26 0x11d423980ff024a 0x2d0621b847f1662 0x2cd2053c1ad014d) (w 0x6b63f788590c9e 0x2bfa4f2c9e50891 0x28a20d6c001035a 0x28a622f84630952)) (q (w 0x18c257fc0090715 0xf841ef846105ce 0x13fc5558a2915fe 0x216426d864f09f2) (w 0x2bfa5a1c43708fe 0x2d16230846307be 0x13fc21184d71611 0x1ec419d885909f2))) (q (q (w 0x2d0c42689a7154a 0x6b60348001035a 0xbec10788091681 0xb442e886450682) (w 0x193c4c585630b16 0x4a459e812508e6 0x3fc098868d11ba 0x2c2621b847f08ea)) (q (w 0x221a5a1c64f1601 0xd443214b478c1a 0x2d2e5a18b469693 0x237e09888df05f5) (w 0x2c260008b091695 0x2c225a5cb411679 0x672584c1ad00d2 0x1a44351872d0456))))) (q (q (q (q (w 0x8ae08481310d1a 0x190a5a6c49709cd 0x2d461a08b4f8c92 0x10342098ac50d89) (w 0x1bfc1188adb1642 0x1a3c34988fd0d72 0x1f6a5a9c3770af6 0x2d0c45b8809166a)) (q (w 0x424306864916ab 0x24725abcb5111be 0x23f457684a90caa 0x2a9458287b30df6) (w 0x1cdc08b4b0586ee 0x78c119473783a6 0x1bcc37b866d1642 0x2b6c1d5840d072e))) (q (q (w 0x4c434986b90dfe 0xddc39b834305ea 0x834104820f0af6 0x4c425489e483c7) (w 0x22dc4048109163e 0x83c3278b4316aa 0x22aa17ac37716ae 0x237a37bc60d1686)) (q (w 0xbd437b49e58212 0x6b40348b090002 0x10dc23f8a2885eb 0x28a628187d28def) (w 0x2d14173845d0845 0x13e427f8aab0fbe 0x11fc21b864f0a06 0x28a422ec4db0dee)))) (q (q (q (w 0x118258fc3491613 0x2c225aac43708fe 0x458f88df0212 0xd2428187d89613) (w 0x162c4c38af296af 0x1efa4c3c8870c9e 0x6641ad851102de 0x1a8c374872d01f2)) (q (w 0x22dc3468691168a 0x262c084858b0262 0x193c27c84ff08ba 0x2c7c23f843709b6) (w 0x2c241078207130e 0xbd40d680690002 0x261e4698b1288bb 0x263c4cf8b210df6))) (q (q (w 0x2ae433286f9072e 0x1cdc02d8abb0d16 0x2d4a02dc3770af6 0x1cdc02d868f130e) (w 0x25c202dc3770af6 0x1be41dc83970956 0x94349497186ee 0x19ec55c866700fe)) (q (w 0x237c081810d12e2 0x16c12382490686 0xddc2bd8737154a 0x16e28187dc804b) (w 0x1034209860d0049 0x2c142bd895d0832 0x2792012c4db06ee 0x140c3e7407f8692))))))) (q (q (q (q (q (q (w 0x92617c8130848f 0x8942558afb0a71 0x1ba4396835f0a22 0x924347869111a6) (w 0x78c4ae840d048e 0x136c02d83770af6 0x12c4021824a80b7 0xabc1148225061e)) (q (w 0x6641af835b0a22 0x234c35186e90e5a 0x4c4347868d0d22 0x82402d83490212) (w 0x177c169802503aa 0xc3c561402589b6 0xd6c2888aaf055e 0x1ba4396819906be))) (q (q (w 0x1a3434882090d46 0x424115813111be 0x21ac5ab85030fb2 0x401288ad1006) (w 0xcec494402589b6 0x9422e40438caa 0x9603481ad05ea 0x1f8202dc6490c61)) (q (w 0x1bfc4d688131682 0xe3407f81310d26 0x10dc23f847308ea 0x78e2c089bc835b) (w 0x4c2112c1291679 0x8ae118822993de 0x6b60d681930449 0x2ada112c1e3109a)))) (q (q (q (w 0x214c56d87031092 0x78c42d82b5082e 0xd7c0ca81308493 0x257438186ef0d2e) (w 0x105c15a837715b6 0x9240f1885b10a6 0x9403482250493 0xdc44ae42258002)) (q (w 0x213442d84170dee 0x1a4124806903c6 0x94000822509b6 0x9260948b4a844b) (w 0x26cc0c3840b014d 0x18c454c84a904fa 0x190c19d83510c66 0x3043f08649037e))) (q (q (w 0x22fc09881330212 0xddc55287c11026 0x19a2053c75f054e 0xbd632486330952) (w 0x1ba417cc35b0642 0xddc053868f0d22 0xeac37c8b02814f 0x1a444ad8ab915b6)) (q (w 0x255c374820f041a 0x21e45a880a706be 0x92444683771022 0x78c00088b11026) (w 0x6b60f181ac814f 0x1adc4ad87511581 0xd7a124c6e90dd6 0x2214124845d96a2))))) (q (q (q (q (w 0x1b6c1af4669856a 0xebc22389808cf7 0x1a444ad89010266 0x117420b86e90dda) (w 0x78c05382b50cd2 0x8940348001035a 0x5bc28840a7804a 0x1ba4396819906b6)) (q (w 0x1f0434686910d46 0xd2408480f90262 0x13e427f87e1168a 0x10dc45f84db0a06) (w 0x6b6000888d08fe 0x1a4439689371239 0x1f8408481310c92 0x2a943e084db0a06))) (q (q (w 0x1a445881ad06ee 0x29c0128001044a 0x1cd4377867a835b 0x105c22ec2b50a2a) (w 0x78c05384db035a 0x96012822500d2 0x18fa053c0cf15a1 0x12c405341ad8b46)) (q (w 0x8963798396814f 0x19a607f838d08f5 0x19ee09988cd0a29 0x14ca37bc39f08ed) (w 0x3c390473791a6 0x157a49bc8bf0026 0x39c1b549578c72 0x261e30688b892e3)))) (q (q (q (w 0x87a4c7c60d10dd 0x26f62ae8559053a 0x1b9a4efc69113bd 0x16941d149e594fe) (w 0x29fe1fa88f693df 0xbb255bc20f1219 0x261c42d4a7994f2 0x2aee150829a9573)) (q (w 0x16a560c6430c7e 0x14b402d4ac3957e 0x2c0e21f836c95f7 0x104c24a867d0121) (w 0xeb42838419081a 0x157c0ce838d07fe 0x22545a185cb09b6 0x82410686a30dfe))) (q (q (w 0x1a343498207041e 0x4241a4813111be 0x225c43185090faa 0xd3c320467d80d2) (w 0xb1616282bf04ba 0xce432083510591 0x13f45938a51058a 0x88c5a185cb0a0a)) (q (w 0x213c33e87fd1132 0x213a162c57b0c9e 0xce601282c98c1a 0x19f62db84d10c5d) (w 0x224c16283391129 0x1912162c0250002 0x1b6c26d875715a6 0xd04324884f08ba)))))) (q (q (q (q (q (w 0x105c15a824906be 0x1a400082c51136 0xb1601288930af6 0x190219cc6a102e5) (w 0x237e2e986db86a2 0x2252569c60d1129 0xb14000858b0592 0xc8431942c5804a)) (q (w 0x92425483610593 0xb1444d82b5154e 0x224c2bd80010c92 0x24c0504001804a) (w 0xb16327861c8493 0x1f52553c49f0c05 0x1be41cb4b058212 0x1a1e03286869613))) (q (q (w 0x10341d383f10a29 0x2bb6576885e963f 0xe2a59ec38d08e5 0x24ec2244b4187c2) (w 0x16411f4b4b8e76 0x2d4e2e0823e96a3 0x2d5e1b38365074d 0x11ca5acc4e50a29)) (q (w 0xd2417d4b5b89f2 0x15542ad4b5d8212 0xb425afc5590aab 0x18822a9c5530802) (w 0x24043b14b61890e 0x2d9620c851496c7 0x18825b3c0eb05d9 0x2dae2478b698cae)))) (q (q (q (w 0x18ba5b6c4c708cd 0x14f440f4b6f8b62 0x2dce3a885e096e3 0xb425bac5530c7d) (w 0x12453e4b778096 0x2de6039814c94fb 0x270a5bdc4b1136d 0xb425bec2b9083a)) (q (w 0x10fc23b847507fe 0x2e064e0851696ff 0x15bc4144b838bce 0x51c023814c970b) (w 0x2e1e2de8634808f 0x20ba512c5c31449 0xddc38a4b898afa 0x15641d0855a8e2b))) (q (q (w 0x2e3629585429717 0x193c5c7c5910c3d 0x3a403981429723 0x161c29585409727) (w 0x2a6e1bb8a9a972b 0x2e2a5cbc4170bd1 0x187a5ccc5870a56 0x9a457a4b9b8b0e)) (q (w 0x2e761dd84d895eb 0x2a125cfc47d1231 0x24c42264ba180ca 0x2e8e1bb84509263) (w 0x180a5d2c5650a69 0x89c1af4ba78a56 0x1b6438082fb0756 0x15ec39e873b0dde))))) (q (q (q (q (w 0xb445d3886b12f2 0x21f41818473103a 0xd241b283670c12 0x2b5656a86d2844f) (w 0x2ea619480cd1255 0x1e4c093815b0f66 0x1294251847501fe 0x1f3c07f82269757)) (q (w 0xf0c5d58475023e 0x177442484a3094a 0xb2446c422785a6 0x35422687170daa) (w 0x11fc30c879310be 0x89a5d5c365090e 0x12945d584750172 0x2a92113c4a10946))) (q (q (w 0x11fc433885f00d2 0x2e43d984750906 0x128c252836502ba 0xcc230415d8942) (w 0x195c2914bab88be 0x1a45528bad90ce 0x1ecc53b885f06ca 0x11d4093819f02b6)) (q (w 0xd8c25084a3094a 0x1e4c17f881d02ba 0x2ebe11388350602 0x1a4552891d0f65) (w 0x11fc30c886710be 0x1e4c40e8baf0906 0x89c41a830105fe 0x233a113c4a106ca)))) (q (q (q (w 0x2e9c5cc85dd0b9e 0x267c4d5886b10f2 0x4c416886930dfe 0x1f3c093810908f6) (w 0x1fcc1b3815b02be 0xf0c424836510ea 0x219c11384a3094a 0x5741b180690906)) (q (w 0x1eca0aec4870f26 0x217c034815d154a 0x121c23f88670f26 0x4b20aec3650906) (w 0x33c25888cf9542 0x56c3d98bad1357 0xd940948127033e 0xd8c5d5885f01fe))) (q (q (w 0x128425184750172 0x192431044a1894a 0x576113815d1543 0x49c4d5815b0f65) (w 0x1e4c1b280ff0172 0x2ebe2c782d0975b 0xf0c24384730c46 0x207411384a3094a)) (q (w 0x12843c9422782ba 0x1bfc4e344a1844e 0x2e9c226886b0e26 0xd9c41a85dd01aa) (w 0x25025d8c4a506ca 0x105c5d88bb38c92 0x2ebc1688b4310f2 0x57440e84a30786))))))))) (q (q (q (q (q (q (q (q (w 0x120c43382270f26 0x576250847f10be 0x217c0ae8bad08f5 0x1284241847f10ce) (w 0x57625184a5044e 0xbcc17682cd0a61 0x2072250c465044f 0x129617f813100d2)) (q (w 0x1142298c34906bd 0x218a5d6c0cf0962 0x21240ae8baf8c1e 0x2ec609d852282bb) (w 0x195c24781c50a45 0x2ed62e98644838b 0xd941b3857d1375 0x2ee619487b2976f))) (q (q (w 0x2eee32c842b0a49 0x5745dec60910f9 0x7d4179415d9092 0x10a40044bbf85fa) (w 0x20405080ab012e 0xacc43c877700e6 0x6f41538875056a 0x2f063048848812f)) (q (w 0x239e21b848111cd 0xd8a5e1caf10755 0x107c5e2c0130012 0x2f2606b82d8978f) (w 0x2f1a5e5c27703fd 0x2bc43094bc7884a 0x1744282864495e3 0x2f3e26a8634979b)))) (q (q (q (w 0x2f4605b80f706c5 0x2f4426a8b55175d 0x2b0c282800897a3 0x94412a83171532) (w 0x21d43f9816902ca 0xd8c5e881658c92 0x2f4e1b2896e97a3 0x16445ab841710f1)) (q (w 0x1bfc39c8bd310d6 0x158c1b284490e26 0x188430e8303103a 0x2f5e2438bae97ab) (w 0x29e25eac64917aa 0x2f5441a833b0602 0x2f66307800097ab 0xbc417f81fd103a))) (q (q (w 0x2f6e19d8a7901ea 0x16e433682ad10f1 0x16c391835f04ba 0xc8c273834106a2) (w 0x5643218321064e 0x1f3c12388d90a22 0x42437786d50e56 0x233c38b88fd10c6)) (q (w 0x20d406a84490c1e 0x19245ea879317b6 0x1fc41d988750fe6 0x5941db836510e6) (w 0xede5ec87928767 0xbfc18081fd103a 0xcec53c80f505e2 0x1fc632486328e47))))) (q (q (q (q (w 0x1b5446c88738642 0xd9406a844d0e2e 0x2f04324887c94f3 0x2b5c3814bd58c66) (w 0x207402c80970756 0x187418181450ac6 0xd9c2438b61023e 0x2204bc0e906ca)) (q (w 0x175c2ed83a30b76 0xd4431786030c82 0x1e4c43a80970886 0x12a4324885f14f2) (w 0xc5c4b6817902d6 0x1c8c41a8bd50642 0x1fcc0b283b30952 0x2f4442f836310ea))) (q (q (w 0x21240ae8bc110fa 0x195c1a88a6c812f 0x13d41ed80088747 0x195c24781c50a52) (w 0xd9406a893c838b 0x1e4c0e2862e8767 0x133c19d88350766 0xc5c0b581690382)) (q (w 0x71632b88750642 0x7141d9c4cf1215 0x217c04b886702ca 0x21f40ae884917a2) (w 0x253204bc3631782 0x17544c741658cae 0x135c00485050c7e 0x5a43248875123a)))) (q (q (q (w 0x25c2ee831d02d6 0x2f0443e815d1092 0x1084293409786c6 0xc7636a873c838b) (w 0xffc23b436385b6 0x11fc23a44f588ea 0x100430c863e8e47 0x24f627f847508f6)) (q (w 0x2b5e5aa8a7910bd 0x55c3e78109119d 0x120c42f84d901aa 0x12a427f84750e46) (w 0x4c05c80bd06ca 0xbb441a8ad710ea 0x2e405e80b7127a 0x2ee43a80130176))) (q (q (w 0x2ec3c9848709e9 0x2e405e88750026 0x1fc41f2805a8177 0x2b5e47f8bac927b) (w 0x5ca05dc93d0175 0x2eba34ec2d90d3a 0x13445aa40bb8176 0x70c03c814297a3)) (q (w 0x2f6e4cb886a97ab 0xad45eec6b50465 0x21ac43c876d03ca 0x158c5bf85870b16) (w 0xc0c40e88fb00b2 0x5e441a8147028a 0x121c05b83210676 0x64c1234bdf8172)))))) (q (q (q (q (q (w 0x121c23a816782ce 0x218c5ef80b9017a 0x2f7e05d83170c1e 0x23640cc86a50da5) (w 0x1f3c41a83490212 0x217c0b381570676 0x136c1ff801317a2 0x53c43a847508ee)) (q (w 0xc8405c80bd016e 0x29e441a40b7862e 0x1c5a05ec33b0306 0x33c5d684b10672) (w 0x219c42f80bd0f66 0xd9405b848308fe 0x1e4c5d78321029e 0x212404b80bb17be))) (q (q (w 0x25e5e0887d02ba 0x2de23083df08c5 0x236a05dc31d05ad 0x2d0c4c740bd8732) (w 0x576159835e829f 0x190a0b3c875178d 0x194430e41838636 0xce62778bae8333)) (q (w 0x1872352c587131d 0x1bbc39e4bc78b16 0x2f862c3861c97bf 0x21225f1c483175d) (w 0x7941b14be58c1a 0x10f40b5436397a6 0x11cc029847497a7 0x128c281816a80a7)))) (q (q (q (w 0x10dc23f8053147e 0xf8429644a38016 0x219c0128792947f 0x962348483090e) (w 0x1e4c41a80d506c5 0x964358487004a 0xd8e1b283671375 0x4944ddc39b08f1)) (q (w 0x113406a879297cf 0x18744a08487106a 0x11fc0294be986ca 0x19544a04beb886e) (w 0x14ac2ba886a97db 0x2fbe43c839f0aba 0x20725f8c63908f1 0x21e45f7821b0b02))) (q (q (w 0x2fce092847a97df 0x2fd6241865b0c39 0x2bca5fbcbed1069 0x217c012881d0436) (w 0x14ac1cf82c508fe 0x77c543883497f3 0x14dc30c80c101aa 0x23f44698be9089a)) (q (w 0x941b1881d0df6 0x11fc243885f0f26 0x255a5f4c86b06ca 0x187423b805300a2) (w 0x219c5fc887917d2 0x2fa629585fd073e 0x2fa45fcc4830331 0x2fee2d8854297d3))))) (q (q (q (q (w 0x2ff64b583890a89 0x1a435e822f03be 0x217c3c98703004a 0x2ffe23f848716ae) (w 0x15742ac805117e1 0x18741628bef17d2 0x14423b4bf1873e 0x2fbc20b8bfe9803)) (q (w 0xc2ac85cb10f2 0x20741038bf1073e 0x15ec4354bf18436 0x20745f8852b17d2) (w 0x2fbc5f44bf18436 0xe7c5f8855d15e6 0x11fc012885e97d3 0x1e4c034895e804b))) (q (q (w 0x11dc029812109b6 0x158c1cf83670bfa 0x12a432480da97df 0x23f446989970a66) (w 0x128c42f83630df6 0x21ac20b802517de 0x163c2c38879103a 0xd945f485630b16)) (q (w 0x14c0c18bd281b7 0x2a2c2778651024a 0xe7c06d88670906 0x2c424860d10de) (w 0x23542f04097812e 0x70429140db8a66 0xd9406a844c8307 0x2db429e861c86c7)))) (q (q (q (w 0x19409844a38c5e 0x212404b8bae91ab 0x2edc2be8af0812f 0x212404b8bbc95e3) (w 0x2db61cd847a812f 0x12045dbc0ed1245 0x2a2431b4bd3886e 0x12a42648aec97d3)) (q (w 0x59e007816695db 0x11825f7c4ef0a41 0x3c5e24bf18876 0x107c43a8166978b) (w 0x2f1643a8bc482cf 0x26ea5ffc2930bed 0x3040a249bb8242 0x301629585449807))) (q (q (w 0x2f12603c4e9094d 0x18ba604c4e909da 0x19442904c0b87b6 0x303e1808b68981b) (w 0x1882606c4cb1819 0xce46064c118602 0xce64248bc110fa 0x1142606c58b131d)) (q (w 0x3fc2524c1386ca 0x1c5c34b839908f2 0x33c30788631826 0x12ec2638bc510be) (w 0x183443785210952 0x1eca252c3010f26 0x302429084a5099e 0xc12252c60f10c6))))))) (q (q (q (q (q (q (w 0x2bb42944c138396 0x24ec16b8bb91826 0x79439e873b0daa 0x21ac252883512f2) (w 0x88c306886f0b0e 0x2f0443e884906ca 0x163c4c743398672 0xce44c7c81d094b)) (q (w 0x2f0443e88490c42 0x19445e0887d0c3a 0x14a19ccbc110fa 0x183c4244aed887a) (w 0x304e21e8bae9773 0x81c4378a6517b5 0x1af447e82310c1a 0x19c1d487030df6))) (q (q (w 0xfdc43c8777056e 0x217c5e281670842 0xd9c25484c70976 0x18742b1840b06ca) (w 0x299440f4bdb8cae 0x8c4306820710de 0x19c1d487030d7a 0xfdc43c8777056e)) (q (w 0xd9c5e281670842 0x59e32b840b06ca 0x2f6c0b38c13094d 0x25c424861d0ac6) (w 0x2f0443e86570672 0x25c6048bae812f 0x129430e40979092 0x20744248bc110fa)))) (q (q (q (w 0x163c3114097812e 0x21f4328809682cf 0x1c045ab40979782 0x2f164ad86e896af) (w 0xad403383610752 0x18742b184a5103a 0xd941b386370642 0x102c5e0887d1092)) (q (w 0x109443c83db07b2 0xce404b84270eee 0x25e5e0887d0ca2 0x21f404b8be31091) (w 0xc041db40979782 0xce604b88671092 0xce43108025175d 0x212435285631092))) (q (q (w 0x25e45ab873a8673 0x2f94437858710d6 0x158c1b28339106a 0xce604b8867082e) (w 0x263a1d4c30316c1 0x179a19cc8490672 0x2e642e183b7856a 0x1c043aa860d10de)) (q (w 0xd9c2c089ad004a 0x105c24387931092 0x29e2012c09710ce 0x20d406a89390952) (w 0x105c012881d1282 0x187442f84870f26 0xce45dc88631316 0x9604b886706ca))))) (q (q (q (q (w 0xe24314803305e5 0x294c2a2854312d6 0x9219cc2ff03ea 0xb1443c40258c92) (w 0x303442444a5804a 0x2f5c252802510f2 0x4ac1b144a59092 0x172c5cc412b81aa)) (q (w 0x21e4000860d10de 0x219c4248bb9004a 0x25e2528793012e 0x4ac0848247029d) (w 0x262c42f8097106a 0x2ee4431802510f2 0x2124252879300d2 0x303401288790c9e))) (q (q (w 0x25e01288791092 0x4ae2cb836317ed 0x165c5dc8b3310c5 0x9443c8097103a) (w 0x1a5c06a8132829f 0x53c42f812b0e2e 0x9443c84a50f26 0x165c5fb8097103a)) (q (w 0x9443c8097103a 0x1a962cb8bec86c7 0x25a446f81810441 0x2d0c4c88a791586) (w 0x91c3e787b30c92 0x8fc1038b5d0652 0x26bc46c81df0642 0x1ddc16386a5106a)))) (q (q (q (w 0x1b541b1805900ca 0x217c09587170db2 0x25c40e8597029e 0x12943c98bb910c6) (w 0x212443a802510f2 0x25e32588de804b 0x1442095c64b1669 0x120448c414f89c6)) (q (w 0x945de418181e6 0x10f423a40259092 0x10f427c8474848f 0x15145e5854086c7) (w 0xd62352c5fd094b 0x192c31747778682 0x123431047938b62 0x1f3e32a861e8f67))) (q (q (w 0x154168481d8b16 0x218e263845e9093 0xbba433c341152d 0x2c52435c1f501be) (w 0x4c38f486f89e6 0x21d6445800f0012 0x2c0a18fc34f063d 0x21e623c8475073e)) (q (w 0x24261cf80931211 0x24660fa82cb05d5 0x25b42e782bd0be5 0x122430e498f8c6e) (w 0x294e01a81fe9323 0x18d253cc65516dd 0x3643334a9792da 0x19245634ac38192)))))) (q (q (q (q (q (w 0x184a58ac3511607 0x4c3a24b358afa 0x2d5e3d08009001e 0x2ebe25d843d180d) (w 0x22e25dcc64d14d9 0x9725dec56f0afa 0x18bc13d8bc18626 0x2449b4bcb8c66)) (q (w 0x10f45ad4937917e 0x248608e892096b7 0x2f5e15184070535 0xeba5edc60f0ff5) (w 0x16045584be39326 0x2fb630787ec97cb 0x272a5fbc48316d1 0x30263478c0791fa))) (q (q (w 0x158c0348229022d 0x1a41c98672822f 0x304e1bb8536981b 0x4b260ac80303a6) (w 0xad44084c178d0a 0x205432b8b609833 0xc0430488149837 0x16c45c64c1d8fda)) (q (w 0x308630487ec983f 0x1fb45ed8c1d1836 0x306e30082ee97b7 0x150426581fd0711) (w 0x244c2d889910a86 0x201c40888030a56 0x1f942b885810af6 0x19342b1861f05fe)))) (q (q (q (w 0x200a489cc21102a 0x15ec4038811183e 0x244c17285710b02 0x158c30f82ff0fca) (w 0x200e61088150c9a 0x26443d489b10fed 0x8bc35d869502ca 0x1f9440181d303aa)) (q (w 0x2f6c3c4861f05fe 0x1a461088150c9a 0x1e2430f82ff0fca 0x308440a864d17b6) (w 0x244e30688068d77 0x16c2d385bd15c9 0x13dc1d189631532 0x202c0e88b5d0f8a))) (q (q (w 0x234c61088150c9a 0x8bc35988dd0d6a 0x74c0ea880300d2 0xe8e3f68bdb0f12) (w 0xe8c3f2858f1225 0x1fb461088150d76 0x187c2c788068747 0x1ace3f682ff0c1a)) (q (w 0x198235dc9130fd9 0x175c54c81fb83f6 0x1a403f87c50a06 0x1fec000852b1732) (w 0x1e2440581d103aa 0x1acc3f2861f0602 0x1aec3f683a30ffe 0x244a401c7ed0c1e))))) (q (q (q (q (w 0x2d843c480010b0e 0x1f941d187ff0fda 0x2fb43fd88030d66 0x45c588845c900f) (w 0x204403484170cde 0x186c3c480010b22 0x2fb43fd88070602 0x1acc3f288030ac6)) (q (w 0xe8c3ff87ed03aa 0xc261118308822f 0x20521d1c5cb0c81 0x45e08b861b9842) (w 0x12a42d383210c69 0x107428b85e915b2 0x1bc48446b38572 0x182432488149007))) (q (q (w 0x2d8208bc7ed022e 0xf841c448078602 0x3fc1c68aa8902b 0x26c6328861e9213) (w 0x2f52572c3010f65 0x86459b4b1185fa 0x2f562008a08966f 0x172c5af4bdb8ab6)) (q (w 0xf9c13e852c983b 0x2b8e2578ae2983f 0x1ea4610c4cf0c65 0xb6c16b80d70642) (w 0x308e08b87e903a6 0x2e5260ccc191561 0xaec0544c2588b2 0x309e1fc85288153)))) (q (q (q (w 0x244a60ec58b1839 0x2d743e285031686 0x27cc3f686cb11ba 0x75432a83a90f12) (w 0x2fb43fd81170fd2 0x1e2406a899c9227 0x1fa45f687fb090e 0x164460a4c29822e)) (q (w 0x1a54614861d0ac6 0x1f9436886d30e72 0x162c35d49139226 0x1e24243861d1853) (w 0x2fb43fd891313e6 0x244e32a81170fd2 0x1fdc3278c291315 0x244e5f687fb1226))) (q (q (w 0x105c0348be306f9 0x1ea41b884c90ffe 0x304066846308c2 0x244c40881170fd2) (w 0x2fb43fd847f086e 0x74c4c582db0ac6 0x45c3f48bed0ff6 0x244c60c437d8c92)) (q (w 0x16041be86d10d72 0x262a1bec9131022 0x2fb43fd8be38c92 0x30642c786ba9833) (w 0xdf61be87e50d77 0xb5a60cc6490751 0x2ac4614c6b90da2 0x1aec3f282b50652)))))))) (q (q (q (q (q (q (q (w 0x1fa40e98bb70f52 0x10dc4898811022e 0x1e245f687fb08fe 0x1fec5f1856306fa) (w 0xad45f2437d97da 0x1b4435c89131022 0x158c2ca8c148d77 0x2f2a3d4c37d0fee)) (q (w 0x2d743e28ac7162a 0x202c0e881d50fda 0x12a43248bed0ff6 0x121c3ff87891302) (w 0x2fb43fd88fb0906 0x1b2c46e89131022 0x1f943d486d31202 0x74636887390d76))) (q (q (w 0x1fdc08b89f30fd1 0x1ffa0eac1d106fa 0x308c2d38757172e 0x2ac4190805b0d7a) (w 0xea43f282b505ae 0x20445f687fb03a6 0x1fa41be87f71226 0x19242b181d1022e)) (q (w 0x1e2208bc1d50f12 0x1fec08b81d5146e 0xe2208bc61b17da 0x132c5f441d1806a) (w 0x10dc23e8a8e83a7 0xdf621b872283ab 0x302a30dc64b0745 0x49440146bb87b2)))) (q (q (q (w 0x1c8e17e886a8d97 0x1d623c4c58d166d 0x2c5bf4759897e 0x1dae329876a8f53) (w 0x1d023e2c57b15b5 0x165419c47418b3a 0x1f962c6898e8673 0x10ce21a83bb0865)) (q (w 0x2cc221ac2cd0e45 0x12bc1dc47238876 0x32c32f47e98956 0x1354319465f822e) (w 0x160c5c247ed8676 0x1fee1f3852c8fef 0x18dc3ffcc1f0321 0x7a60f482da9007))) (q (q (w 0x247216dc64d0c7d 0x165c3e7480b8986 0x21ae1f086369023 0x150c0e8c3df03a1) (w 0x263e088812e9227 0x200a4f9c8af13ed 0xbf45b349f7899e 0x25c607d89709563)) (q (w 0x5a256dc43d08f5 0x5a60dc81bb037a 0x51a0ddc0ef16f1 0x22c2598c11b01be) (w 0x157a59bc57d0af2 0x181c5914b678bae 0x2dfe2eb864696f3 0x21745c2c60f1139))))) (q (q (q (q (w 0x168c5334be596f2 0x309c2914a678ac2 0x2fb6267863497d3 0x179a60ac4ef08f5) (w 0x218a611c283051a 0x9e45e04c2788fa 0x243c0c4818b053e 0x10840044279836e)) (q (w 0x17f4232429f884e 0x30ae08581309783 0x1972105c1170415 0x45c333465d822e) (w 0x266e08b899a8ccf 0x1b1a332c1170cc9 0x45c36446c7822e 0x1b0e08b86c28d93))) (q (q (w 0x19b2331c1170cc5 0x45c55a466d822e 0x245608b8914956b 0x92a590c1171641) (w 0x45c585424b822e 0xa3e08b828e9617 0x2b0a52fc11714bd 0x120444e4117822e)) (q (w 0x12343cc4ac38f4a 0x1e5a561cac308fe 0x2232616c881090e 0x105c4834c2f8caa) (w 0x374074887e920f 0x199435882129863 0x1ac6360871c8427 0x30b238ec6650d8d)))) (q (q (q (w 0x25fa616c6111586 0x19943554c3381aa 0x105c2f34c3583da 0x240078746986f) (w 0xee261cc8a50026 0x130c5ab4c3b8cce 0xd0c5904c3d89ae 0xe9a61fc35b06c2)) (q (w 0x17ea620c40d071e 0x6940c84c438b62 0xf7c43541a5831e 0x311606687b690d7) (w 0x9ec0c84c4781aa 0x7644d44c4984fa 0x11e2625c55f1353 0xcfa626c87905a2))) (q (q (w 0x1572627c24d04aa 0x1c22628c21b073e 0x2f22629c4e109ba 0xdcc61d4bc98652) (w 0x315607d84649877 0x282262bc5a10c61 0x16142ad4c598096 0x31760f2823298b7)) (q (w 0x317e2ad80550ab1 0x8ca5f9c39f17e5 0x2a0a614c1e51852 0x16843174a8380d2) (w 0x150c529854098c3 0x2a5654a861294a7 0x309a631c60910b1 0x10dc5d54c27886e)))))) (q (q (q (q (q (w 0x183442c4c65898e 0xc9c3644859916e 0x182c44c4c678646 0x238e0f288e298d3) (w 0x247a635c37712dd 0x12a46304c6d854e 0x2c662d18b1898c3 0x1a442180d51545)) (q (w 0x210e45783770002 0x22be23b8b770289 0x1d2a5bbc0551801 0x31a445b4c018d92) (w 0x31a616a8360916f 0x14641a0897d1149 0x190430e897d89b6 0x315c19085a31476))) (q (q (w 0x31be2d0862f0952 0x31c62d184f70c7d 0x270a498c3771261 0x2e2c42c4c738b52) (w 0x22922d2c5a50b46 0x169663785a50ca2 0x2b04320897d1541 0x165c2c783c50b46)) (q (w 0x12a462b83210b4a 0x19aa1e2c5a10c5e 0x274c1d345a181aa 0x1854550466b8a66) (w 0xf162d2882d078a 0x169445f858b116d 0x210c5b087a0916f 0x222c1e2846918c2)))) (q (q (q (w 0x22fc2c888b71556 0x297445248438b4a 0x22fc32788b71086 0xd0426d89249087) (w 0x168c32486411476 0xf144218417056a 0x222c5b488a49117 0xd7c4fc8c2a916f)) (q (w 0xad46388b190fbe 0xf1444588a51086 0x169403488b70c2a 0x120c45b43c5878a) (w 0x222c45283c51132 0x18565958360878b 0x1e823efc65118e1 0x222c45283c516d6))) (q (q (w 0x22fc2c58858878b 0x1f7c1a947a18b4a 0x163c42c47df914a 0x105c49248438b4a) (w 0x136c421882d056a 0x185c3208341035a 0x1e842d185a5078a 0x190412d82570fbe)) (q (w 0x168c2d283c50c2e 0x95e4ca8980835b 0x297a027c04f05a1 0x40c096425b80c6) (w 0x168e3328b20878b 0xeba1aec32106b9 0x8344cd45a580d2 0xad42f447a18d86))))) (q (q (q (q (w 0x20b615a83588fbf 0x210e082810f0ccd 0xd621e7c3cf0b5d 0x1cc43b148598562) (w 0x222e1ea85e08e63 0x178244cc4af0a2d 0xd041ad48a594fe 0x22fe07b8a22916f)) (q (w 0x25e2432c8650c25 0x25e6469892586ee 0x8fa4bec26b0bd1 0x3644cd4205840a) (w 0x6b463188c2932b 0xfd41f685e6835b 0x274e32686429187 0x22f2511c6591299))) (q (q (w 0xae42f44b198bc2 0x82e10589749657 0x1e1462bc64d1299 0x8ca630c78f0f36) (w 0x178200fc019003e 0xb721f9c3eb07e6 0x15a631c1e1064e 0x172c5484c6f8126)) (q (w 0xe3c3414a918b0a 0xe3e1e984b50e36 0x12d61a2834b0d85 0xb72341c3210eed) (w 0x316a0f0c1e1065a 0xeaa196c52b0b96 0xb6a38dc39500be 0x16142a047778bae)))) (q (q (q (w 0x31c60b8835a98b7 0x97262dc52b18b5 0x6b44b6425d835a 0x26fe0d689be92db) (w 0x2a624b1c1ad12c5 0x6b40044a99835a 0x3e0d6800e8013 0x4aa009c1ad0025)) (q (w 0x6b459c412b835a 0x2d160d68b449673 0x2f2a57fc1ad15fd 0x6b43f24bcb835a) (w 0x2a5e0d68a968fcb 0x9e214fc1ad053d 0x6b46254279835a 0x6b60d689a89897))) (q (q (w 0x1b1a4d4c0090ea5 0x31242964c75868e 0x644211863507ce 0x2400987289893) (w 0x312619d8c4898ef 0x24009800f0e65 0x3ac0de8c4898f3 0xfc41f683a698f7)) (q (w 0x4c00789a898fb 0x76c0eb82ee9353 0x24009870c98ff 0x237e46f8a989903) (w 0x258c5dac3511769 0x32161a8825c9907 0x1e42643c2cb10d9 0xda644c83301aa))))))) (q (q (q (q (q (q (w 0x16246024c8b8102 0xc8c19386c6980b 0x1e1406b878e991b 0x3543ce4c8f9332) (w 0x2dfe1a88b7e9923 0x1dbe0de81c30edd 0x1dbc3d381c90ee1 0x324e2618c388edf)) (q (w 0x320e3258c830845 0x25b464ac2bb0141 0x2040c481910352 0x325e04a80a08353) (w 0x193464cc96d0c65 0x32760ac825c9937 0x25b40c8818b010e 0x32861a58914993f))) (q (q (w 0x190c32084050a0d 0x85c04c80569947 0x4c007801480af 0x9cc31b4ca58012) (w 0x296e52d8790994f 0x18ca13cc15704f1 0x3d43a24ca992c6 0x30e2655c78501c6)) (q (w 0x1f32656c4fd0a0a 0x16fc31a4caf89ee 0x32060078c809963 0x30d263bc00f18ed) (w 0x179a011c023064e 0x4740a145c78b8e 0x46413c4c3580e2 0x32ce2d3853884f3)))) (q (q (q (w 0x199a61dc3791875 0x9e265ac0c701a6 0xf341d342798022 0x32de3058840879b) (w 0x163c5edcbdb0ab9 0x1f0c06787a49973 0x32f62ca86229977 0x1e1a65fc9c10bcd)) (q (w 0x61a660c7a7019e 0x195c61041878116 0x330e2c7861e9843 0x156a662c1f10cc1) (w 0xc7c12e4cc78b9e 0x19642158528863f 0x18bc1ed85249993 0x332e32684f7103e))) (q (q (w 0x24ca666ccbb13e1 0x1fd2499c997082e 0x1bc5704ccf89fa 0x334632c8b6e95c3) (w 0x972518c33b1461 0x11a45f24cd38cc2 0x24645408cd299ab 0x904122829112c6)) (q (w 0xbcc5a489629233 0x46608c872899a7 0x335e2c785d716bd 0x26fc12e82cb1561) (w 0x336e305885499b3 0x24ca629c99b18a5 0x214442d89338962 0x334c4364cdd8f62))))) (q (q (q (q (w 0x31fe179833318fe 0x165c669c60f19b9 0x334a66fcb6b1462 0x28c45b58cdf0f9e) (w 0x337e377875699a7 0x2752669ccd31495 0x1c41214ce18726 0x17fc2ad8cb9052e)) (q (w 0xcec66c8ab10432 0x338442a858f19ba 0x269c428885b082e 0x90e4088b6b08d2) (w 0x14da408c93d15f5 0x23fc4cb45379696 0x75c30782429563 0x335466981ef03be))) (q (q (w 0x250c48c42439496 0xdbc5fe491983ea 0x10d448c807700e2 0x1114121859503ea) (w 0x182c45c424399aa 0x195c6618cda886b 0x24642488aa09233 0x33543078469088a)) (q (w 0xcc40a42438486 0x215240ac5450a86 0x2b8248cc60b0c1e 0x38c3d849438582) (w 0x29f465c4ae18e52 0x1944ad8a8494fb 0x13340094afb8e9e 0x337c1af4b4b897a)))) (q (q (q (w 0x90e121898497fb 0x2e645ca85c315b9 0x90c17f8cd495bb 0xae44ef81308487) (w 0xab41af4cd380ca 0x33862ed864699b3 0xeb24b0c9610261 0x2d2454c4ce38dfe)) (q (w 0x90e12189849693 0xb6a672c5951281 0x14146674ce78baa 0x33a624e84d8999f) (w 0x26a2675c52b1839 0x2172676c4bb0996 0xddc2994cef8c1e 0x33ce02e812e99e3))) (q (q (w 0x191a67ac1cb0f81 0x1d3a5ebc1b917ae 0x47408c46cf8d9e 0x25dc4968bc88233) (w 0x886148822099ef 0x2682221c443174d 0x266c25a49a1869e 0x19415c8614896b)) (q (w 0x4b42d0868e99f3 0x112c47f850c99f7 0x33f6212852891ff 0x1e7a67dc10b19f5) (w 0x33ec3e64cff8c16 0x2f2267dc0d50c1e 0x13dc0c14d01924e 0x340e2ca861e8307)))))) (q (q (q (q (q (w 0x22e2682c3031985 0xd7a683c5970b1e 0x19c41ac4d098572 0xb0415d825c8ce3) (w 0x10744828d089a17 0xb6401189ae9a1b 0x2b8c629402381aa 0x343e088885c98a7)) (q (w 0x344625d84cb0fe9 0x1b6a63ac34318e9 0x133c64d46db8bae 0x344e2de86309937) (w 0x27c268ac3211215 0x192466a4d178962 0x46407481a89a33 0x326208cc0790fde))) (q (q (w 0x123c29341a98f12 0xc0c66188548f13 0x34763058d1b8f22 0x347e42a8b0110b5) (w 0x348625d84cb18ed 0x190c2ea87771796 0x1fbc4288a3b10aa 0x182c692c4db1a47)) (q (w 0x33ea693ccd51a32 0x214427b85191a2a 0x14666838d1f0c3a 0x348a67dc10b0259) (w 0x2ca657c851195e 0xe541c780230932 0x2f24226846d06ee 0x1a3449388fd0e32)))) (q (q (q (w 0x33ec01289f10d1e 0x32ba011c0d50216 0x347469380230c16 0x346466a82430446) (w 0x18742c788548167 0x111468d81290922 0x2cc305850908d2 0x31da059cd1919aa)) (q (w 0x235a121c4fd0a0a 0x175451d438f871a 0x17844e08514872b 0x2ce30780b288db) (w 0x12660f28377125d 0x2a3246bcab10a19 0x1014321492f8832 0x2f544de49c18c82))) (q (q (w 0x2f563a88c369563 0x33ee1c6820714c9 0x31da1b2c3651875 0x30ee319893d093a) (w 0xd444b18d131531 0x24c44564d138c86 0x26604c825c9263 0x345645985751189)) (q (w 0x156a68cc1170df1 0x249c3b44d1b8bae 0x347e4e882dc8ed3 0x346e12e81ad1a35) (w 0x972693c4c30c65 0x9bc2f94d29869e 0x2343fa4d2b8b72 0x62e0c5819102b6))))) (q (q (q (q (w 0x14d2148c2910be5 0xa4229ac7390ad2 0xc1449f4291853a 0x14ac4898b94853b) (w 0xc0ff49138b22 0x34be30587be9a5b 0x292a38ac1e50e29 0x15ec38a4d318932)) (q (w 0x195438ac5a71292 0x252632a8a4b0c62 0x14e2642c34f1909 0x15ec0f283770176) (w 0x199c3f485368177 0x167437d8c410e36 0x7941bb80bb0eda 0x32406c80250af6))) (q (q (w 0x252469883211496 0x169c1c6866a8177 0x17cc57985378816 0x97414982991472) (w 0x172c30d8d2b0626 0x261238dc6550b16 0x1c5402d40bb8176 0x25262678d2e8e2b)) (q (w 0xa72620c6550e29 0x190214ec655148e 0x252431785eb116e 0x19542ab829d0b16) (w 0xc843b686e701ae 0x292c24c80bb1882 0x32dc38d890a853b 0x1fac32a886f19da)))) (q (q (q (w 0x20fc2bd89a5107a 0x29ea05dc0bb053a 0x244c48c429d8caa 0x2ec22285b114f2) (w 0x2e3205dccd50d9a 0xa6c320490b8b0a 0x18bc544881e9293 0x1db43738358948f)) (q (w 0x1cac3458c529497 0x23f408781050d2e 0x41622589f10e2e 0x1a2e2dd84d70c5d) (w 0x19ea544c60d1081 0x1a0c3204b8d80d2 0x1a0e2d385c300b6 0x1bbc3a885e90bce))) (q (q (w 0x160428a87350e5e 0x310650682b5082e 0x1c5402d85bd1161 0x33dc54c87c1067a) (w 0x204c3f08b4f06a2 0xeda38ac4e309b6 0x2d3c2e1834117fa 0xad42c084db1476)) (q (w 0x1b346208715082e 0x31061ed881e8e2b 0x1c5d383890d49 0x30e2352c58703b6) (w 0x1a9464d896d1a4e 0x2d7c2eb85d50d16 0xc12352c5870a56 0x161c30f8557091e)))))))))) (q (q (q (q (q (w 0x14a2629cd3117c2 0x32220e5c48f0396 0xf6c0e58cf78c1e 0x155c267862f103e) (w 0x34ae30787b09a4f 0x1eea693c0d71a4e 0x2f843528c8f091e 0x111462980d71a4e)) (q (w 0x27044a446a58e2a 0x2526189833e8e2b 0x1a9636686a51231 0x1f7a620cc410c5d) (w 0xe242524c538b4e 0x185603486149a4f 0x329e2de8ca70cc1 0x1a92697c2ad1919))) (q (q (w 0x1a0c3ef46a58c92 0x1c4c3778751076e 0x1a0e32482b50e2e 0x34c6094860f12a9) (w 0x2ee05d86a51309 0x7c352c9931539 0x133c64c401f8032 0x34ce48283609327)) (q (w 0x33524eec0e913b9 0x25441ac4d358176 0x34e602f82309a6f 0x2b6a69dc06d10fd) (w 0x11f46324adb89f2 0x21be326886e98cb 0x4aa2b4c56912dd 0x26fc18f412b8a06)))) (q (q (q (w 0x4660df8118863f 0x2d0248bc33b122d 0x119429f84a10006 0x135417686350c02) (w 0x128619d80f905e6 0x250a4b7c65714c1 0x37413c4943837e 0x41608289b684f3)) (q (w 0x345a4dbc06915cd 0x345e45387c10222 0x41601288570209 0x416082811113e1) (w 0x190c1a082b513fd 0x18cc25484d9093a 0x27c63248445127a 0x1f343f786db12c5))) (q (q (w 0xc844fd810b0222 0x9dc40849fb92b2 0x9de19d8a3100b6 0x27fe32187771795) (w 0x18cc1658aa718ed 0x1fbc4b1825d127a 0x1a44c74aa78c92 0xddc0348aa2931f)) (q (w 0x18742c588b10f46 0x59448e84910952 0x345c3d14d3d888a 0x124430e858b10b6) (w 0x30ea68bc469088a 0x348c2bd886f0e36 0x1fbc42989a710b6 0x183c28486490a96))))) (q (q (w 0x19242348d3d1a2e 0xc0440e8a0c8e37 0x414428471b8e36 0x2bdc3474c3b92aa) (w 0x416082898f113e 0x31845d184170d05 0x188461d81050f3a 0x59448e84910952)) (w 0xb4c234844502da 0x41638d85810c92 0xad432489fb13e1 0xd07))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,279805884528780543951089344517),(17,2150173130887586735198908404981785),(18,67),(19,7969822190145161576581),(22,4624934140076169162931527503552660),(33,1121528812125200541),(35,7969822190145161560199),(38,113260906135695),(39,126457663250575),(41,999917878962176135),(43,59848285192545700758487175),(45,16712040636),(48,89464348029139843910148101),(63,247718872306884616),(75,16174669983),(76,6862963503626974257287),(83,3579051186506629881881),(84,62870599741582824055120008),(89,761166618121920597),(91,972894631594926228),(93,1121495274536755285),(94,1040450275608510671),(95,7932901679850289528979),(109,34156213174255431426113604),(130,41376907169979317680432128013048815636),(139,15089819494550180372486),(140,544744700268217803742154727478),(149,1085485719844307103),(165,1121523316177961144),(167,1585320401323089951),(174,175926021529617),(178,136904298635421),(179,1121523315305283753),(180,4503234731298638596562915014361230),(187,837758051981418645),(192,990910129817165977),(193,9445746396616224661661),(195,56825896815999337094086789),(197,41210530509533317509903960959219826808),(204,136904768757976),(210,67405731857672160349945996),(212,633898146418133144990955880605),(214,1040433780048076967),(221,65288783476248604302254213),(226,77379554490087314904318097),(229,77380439947315850935247001),(232,121510263562405),(233,9445746394416463446176),(234,123709488275604),(240,11363433064927097757716),(241,131956697014313),(243,10920940892388331913241),(244,1387164214124249093),(245,10773132750418941878276),(246,10773348923201055662084),(253,1044961022799421613),(255,810742502202318980),(256,1026924631305814181),(257,1026915284316102788),(258,4706083583113257583045430704406660),(261,3300664114626740771555920539435111211285495812),(265,252559716987521837668862312452),(266,10847144912193109417990),(271,95668787273862),(272,126455716831366),(274,14462706768234515324934),(275,7268863942938726662278),(276,163279154626568),(277,31433842382079911780335624),(278,31435023095307165382156296),(289,122609238007862),(291,999919528296767638),(292,53198639737299335484866695),(293,32038784983802034472189980),(299,4169401060401426366472),(301,14647012062339038109705),(302,102266259734690),(307,16175055038),(314,102266662445202),(315,75264487735087928968454297),(316,67103500276667713489936531),(323,10551960975468025602070),(327,207993875794555023565875363844),(328,9445818463007429484711),(333,1080995317645164718),(334,136905372770492),(335,1013429776952729733),(354,136905372795096),(356,17181671485),(360,126457663250566),(365,15973753054),(378,1878137946428317764),(380,15386025846249427075134),(388,136351858229289),(390,56823682954475922499551280),(398,2924853),(399,6678505075586893078685),(406,132506655170726),(412,77682671420237205743247529),(422,111234162759112634930044976),(430,238056951496752),(433,120411020517526),(434,32039855016569794759639046),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(445,1878056576125411405),(446,1121518367436087446),(447,21476384830),(451,125358554316997),(452,116561924366468),(453,125358017388676),(455,12618469216075332706329),(458,136904701624527),(459,12027736550504854511622),(464,1121523314164293729),(465,140753663484094),(468,1153058408234295449),(473,15101034653),(475,13577312605488242360361),(476,15053020595190753755202),(478,923326993851793540),(480,932334193106534532),(482,1261038133911388179),(483,986377388634980484),(484,119860593524899),(486,12101532537847171039300),(487,1639370194458124332),(505,13577312604388730724423),(529,16175038652),(537,131956429430928),(538,131956831289431),(544,711649014467035166),(545,69823915673432974553399442),(551,1391662868097171476),(558,2292169806060729590862042806558728),(566,34156213174255431157792848),(588,454910295165706260),(592,117110337872029),(593,633900564196007928050386378900),(594,70126147164355531113824388),(602,262463237929012188374643032068),(634,972895731106570390),(637,9150589481488032718968),(649,1932097572764876880),(652,348490519376414344510122522728641384063001),(662,1080994217999302828),(664,175925551824927),(666,15680218908044502048804),(667,8744698052668835012676),(681,131407277514886),(682,9187550532977523704007),(683,15033172055),(692,13134545706772720951337),(697,62871780364728738858016908),(720,1878047777884643353),(721,262463237744567271133242507268),(722,12101532530699741241369),(725,1657386792460812336),(726,131404324577447),(727,1639370194458083372),(729,77380144857964065217847501),(736,126456656355462),(739,111225344837137533896097839),(740,1648378493358686254),(750,12081062043),(778,270242368672964628),(781,16175128766),(814,1769950938648330244),(815,14942159953224739758086),(816,1044961022799356068),(817,1751958533056086060),(818,1823994134176776196),(819,1842008532686258180),(820,999917328869679127),(821,3984965149813216165956),(822,1769972931565568044),(823,4169401048307872350216),(824,34156139369251541321482288),(825,3579060201952221798408),(827,3318025),(829,3579091732646768836616),(830,140753663336653),(831,3350799),(832,3514641),(833,338959623455340931721261973178142375092244),(834,18858582120),(835,12101532540045589946385),(836,2150187984959095415146879673450502),(837,140752857964701),(840,3449113),(842,3514649),(843,3547417),(845,3318043),(846,3394471154679204233236),(847,3514653),(848,3547421),(849,3383583),(850,10957874943722481287176),(851,3547423),(854,3350821),(856,12876304794493026664514),(857,111234162457371459896221713),(859,3449129),(860,3481897),(861,17181581517),(862,3547433),(863,14499618272979467206722),(864,14794766178158820032578),(865,1783483730447679532),(866,14942340130748496445506),(867,1819512527466643500),(868,1842030525603495980),(869,8523364128893101547655),(870,11275001896),(871,3023157),(874,3547445),(875,2548009),(876,3547447),(877,140752991936671),(879,972895731106496671),(880,175929444237353),(881,80273342496875),(887,3547457),(888,1080986520544739358),(890,194065480204296),(891,8523368657784918950023),(894,12138466566639385706544),(895,3481929),(896,3514697),(898,3285359),(899,3318109),(900,14610298737421724516418),(901,3318111),(902,756685010740740136),(903,1026900988382969956),(904,229254349103124),(906,1153053461438775470),(908,3383639),(909,5050891988522865725089407507439636),(910,262463237744553761983627837444),(911,954843394345042004),(912,1080944183911415920),(913,1026939476591943827),(915,963850593599782998),(916,80273342496822),(920,207265525932126),(921,1035908187637710950),(923,1878060425221546052),(924,3481957),(928,32946918338680239438708780),(930,684627416702812184),(931,1008886589873487968),(936,3481969),(937,810728206269186100),(940,1153054010456604885),(942,24764162152),(943,131951059410985),(947,508966136084504593),(948,1878056573507805204),(949,8892344072205713555604),(950,1878056573977665577),(951,725163654659670032),(955,127008694321327),(964,77380439947316950446899353),(969,16175112412),(970,1031448572636463213),(976,17613609726801645310645872814238875652),(980,1035946675980648595),(981,107598382910851808959569961),(985,1153058408100200601),(986,1387164214594281513),(994,12101519022650443505689),(999,136905372795064),(1000,968358042658701342),(1007,13577312604388730732585),(1010,633898146602650137418580377757),(1012,123314344747336099095494722),(1014,140751784026269),(1016,16711909564),(1018,1117012568181407864),(1019,126455112474729),(1021,1080994217999040653),(1023,594282856124500891624589729940),(1025,633897844075997771393242734740),(1027,1153058408234393753),(1029,140752186679453),(1031,140753394958509),(1032,1121528263912947884),(1034,8560320698774942154901),(1038,136905372786872),(1039,1153053461304803532),(1046,1441214007326769193),(1051,633897844408075211112978227410),(1057,15089828501747556081668),(1060,126457663250599),(1061,77380107919433323582759060),(1068,1441214007326769197),(1072,77380107919436072361828500),(1073,1013428677710069956),(1074,66527433310268),(1075,29059702832),(1076,9445818463007362384041),(1077,140751247286460),(1078,140752388047006),(1079,16175079631),(1080,1080989263015518262),(1081,16711909437),(1082,981901280825409620),(1083,125352446599222),(1084,69823657410009289765077124),(1085,9150296695275450998807),(1087,1116972980930379896),(1093,111225344864159682288812109),(1100,1585320400853270605),(1106,4103490942106211058262652449132422841909133342),(1111,4665489063924366846413394807013524),(1115,21476401212),(1119,8449599696438547423365),(1121,13577312602189103489072),(1123,175925887426591),(1124,1117014217917923356),(1125,9150648027178038960181),(1126,2892057),(1127,3394583752915957235732),(1128,6936804533563372576901),(1129,3416421),(1130,153933305790481),(1131,3726679203736405581904),(1132,1387155418501259289),(1133,972895731106570438),(1134,3383607),(1135,9445818455306821451935),(1136,186930197864468),(1137,454896551270416425),(1138,544759509646406076895413289100),(1139,118211795476633),(1140,169328347684889),(1141,968391031027835033),(1142,16712040668),(1143,1062970470419071028),(1144,1067452075250319412),(1145,1067469667436363860),(1146,34088887427108),(1147,262472003637517751443241058334),(1148,833250051756556328),(1149,16712007896),(1150,3416405),(1151,3579091739247865626644),(1152,3514721),(1153,2892097),(1154,176478126587984),(1155,4169401061503421349936),(1156,968389374981496855),(1157,1085497268072390820),(1158,279253416688271382),(1159,67101249760377172994998414),(1160,911230261322650705346928705584),(1161,75264524664630715151524052),(1162,262470492037476332793191841836),(1163,101167217746067),(1164,1884247),(1165,228704928890960),(1166,140752253788317),(1167,21476401200),(1168,65287861030954679141466247),(1169,972894631594533012),(1170,1603336998385786921),(1171,3416373),(1172,1153054009516851357),(1173,270245116378267668),(1174,2793781),(1175,12101532540045590077457),(1176,8412201745202163654676),(1177,508962289740324893),(1178,229253879201812),(1179,1080983771162443888),(1180,3579082728199984545812),(1181,3514709),(1182,16711786684),(1183,16712007864),(1184,1153058409375244457),(1185,6383334645262242160775),(1186,3449209),(1187,11843278096073809510436),(1188,860291444757594268),(1189,15101239484),(1190,140752589332637),(1191,4169419057209629024276),(1192,176475643224084),(1193,247727118644125716),(1194,1121498015665127448),(1195,9482671416008819392678),(1196,10201260056),(1197,3449161),(1198,3837359668177857445896),(1199,3837359668177857462280),(1200,3837283092686849622024),(1201,103915996954786),(1202,235851754487888),(1203,995351049496338512),(1204,120410952949917),(1205,1044961022799618212),(1206,103915527094429),(1207,136904298897592),(1208,7859209291242790887558),(1209,89464348029142593159110694),(1210,10920981453922841731110),(1211,1531277205324603421),(1212,1878056575655387177),(1213,23689936956),(1214,111225344837124888237309997),(1215,34088887427092),(1216,193521630584924),(1217,228706002673756),(1218,12080308276),(1219,131956831289399),(1220,8560320698774472663204),(1221,1153058409375523029),(1222,14227791956),(1223,10330568524684251570196),(1224,1153058409375604949),(1225,1153045211343241373),(1226,119989023840511190087385094),(1227,186923755470933),(1228,810733700538114069),(1229,1787965337157812228),(1230,153934379556884),(1231,12101519014403300991001),(1232,8191196629828961018006),(1233,124259512541362),(1234,1026919676791791668),(1235,125350030385206),(1236,981897982156111924),(1237,3579051193653321211926),(1238,12101573072442370629657),(1239,1387155418031357977),(1240,136904768757944),(1241,3837359667078345818120),(1242,1044961022799282245),(1243,3837138962656105013268),(1244,508960090381525012),(1245,8191327264457945718919),(1246,8560329705973257404550),(1247,851279847053607069),(1248,17181565118),(1249,34156139369260889183748144),(1250,4169419077553211744326),(1251,12101573074642400837702),(1252,990912328638914717),(1253,186923755413524),(1254,3579051200253008257044),(1255,4169401060405453291540),(1256,2531609),(1257,15101313214),(1258,279805884676431075328563642404),(1259,2695449),(1260,140749636509869),(1261,4169401048307872243732),(1262,66497856775238581711151237),(1263,18858098736),(1264,154487894016080),(1265,3579082725447514095624),(1266,1445708812404367385),(1267,154487088513044),(1268,1531277205324800068),(1269,154487558414356),(1270,414377896640151560),(1271,15436906723),(1273,1026940575633997924),(1274,193529012559964),(1275,633897844076020289391379587220),(1276,2629913),(1278,279249566853939220),(1279,9445773420963171106978),(1280,860234262098911257),(1281,77380439978843247753199768),(1282,702614874425565238),(1283,711616573504430103),(1284,117661570228358),(1285,153933305774085),(1286,16107044951),(1287,3579082728199984422941),(1288,1013431976379195542),(1289,117659018911784),(1290,8560320698775009263749),(1291,270242368672964630),(1292,117661971939383),(1293,1261037034399662085),(1294,10920927384338228887560),(1295,66497856775239681491239059),(1296,180871340670984),(1297,132506252124317),(1298,122058341343343),(1299,77380439978837199902269574),(1300,1004420928631373854),(1301,4868332964280174423327107244474504),(1302,176478126571600),(1303,436899746759032880),(1304,828761848245624985),(1305,1121523864859648153),(1306,594278926303732231058777817224),(1307,136904768675993),(1308,9187564047075007660208),(1309,16712057054),(1310,436895898468261917),(1311,1080994217999245484),(1312,14363033684),(1313,1121523865061073049),(1314,1153058409375506585),(1315,77380107919436072630288544),(1316,123159664394295),(1317,3726521559055132393513),(1318,2287643984011888607252),(1319,972895731307806868),(1320,9445818464106941358256),(1321,71335183677961894102401192),(1322,4169180355983011160084),(1323,10920940892388331929625),(1324,10920981424784978264089),(1325,702645110458204181),(1326,1153058408905760952),(1327,14647012062339038109700),(1328,1153058408905744568),(1329,1044962122512515238),(1330,1121523316177813670),(1331,69823804902881143901438114),(1332,3136252751050656874504),(1333,8302007728900404797638),(1334,140752589406367),(1335,7047444454062500708488),(1336,77380144799408473029337248),(1337,77379554476576516559077533),(1338,1040455766186188839),(1339,8117540287063797440645),(1340,136905372770524),(1341,140753663467708),(1342,616564265785070718620582330505),(1343,274854728760860953956114251806),(1344,1022420481855627428),(1345,12101951378660031537177),(1346,12101573076290526912520),(1347,1022418282630906004),(1348,126455917240372),(1349,1013428677844189334),(1350,12101532530699741241361),(1351,1013428677710069908),(1352,132506655170758),(1353,1153049613081215173),(1354,66527433310256),(1355,1062970470016762013),(1356,9445732860525622345887),(1357,12544240884268098887705),(1358,12101573076292473487368),(1359,3579051200253008257049),(1360,16711876792),(1361,3394583752915957219336),(1362,3579051193653321211912),(1363,75263971127173023561777206),(1364,968389381894357087),(1365,1153058408234655928),(1366,123314603042287727034376258),(1367,1585320401255964703),(1368,72241878051680067519840390),(1369,968373436358566035),(1370,212945636025492529259076435972),(1371,3800308532600855928854),(1372,16108011632),(1373,1080995317645164735),(1374,61150491679154695724429164440912732168),(1375,140753394835644),(1376,1153053461439037646),(1377,977398225181523992),(1378,1531277205727518788),(1379,140751918317727),(1380,9445759904664582389790),(1381,1261054626988498963),(1382,1080994217999442092),(1383,9150589481488167305336),(1384,3394583745769534332948),(1385,126458199195703),(1386,169876224393236),(1387,13023838211936606199833),(1388,66527433293872),(1389,120410953269398),(1390,7464543298107294409687738402742352),(1391,111230620984250483098845264),(1392,6678392464703473762332),(1393,1585329197751640141),(1394,1153058408100176025),(1395,31433842382078812268691464),(1396,153934379556886),(1397,15975303740284385574934),(1398,999919528296767623),(1399,4462662491399397460933783316537352),(1400,66528037576771),(1401,1085495069048881318),(1402,33853944744784538091667493),(1403,229254953140309),(1404,544992736295223381),(1405,13614206090334710210577),(1406,16175186142),(1407,1026940575633998021),(1408,140753663484126),(1409,136903627620511),(1410,7895918079571503816727),(1411,990910129817288852),(1412,15053002578593220976646),(1413,17614157431096058850378155918396276740),(1414,8117535783463230546077),(1415,122609975345182),(1416,54710129053215347442876561),(1417,1603340298196131908),(1418,136903627497631),(1419,140753663131821),(1420,111230030337156604477898832),(1421,126458199482454),(1422,1085495069049110694),(1423,12987985065750416711748),(1424,1819512527466668073),(1425,14362288214),(1426,16174719149),(1427,981902380337037398),(1428,999917329072046230),(1429,13577312604388730732561),(1430,1117014217448464504),(1431,8412688192243149996164),(1432,65289927187903518518485139),(1433,1121528813937418453),(1434,25233924209),(1435,131956697145449),(1436,9445818435516216230050),(1437,67103352950441140932509842),(1438,999917878962176071),(1439,1477288986652753928),(1440,130307430326404),(1441,136905372786910),(1442,68916815471344631917691028),(1443,126458064961591),(1444,1153043561941581983),(1445,1013431426018943123),(1446,12913148744694349021214),(1447,16711925950),(1448,8560081976655523119113),(1449,574473698510493251341944684678),(1450,1121517267924459668),(1451,981897982155882520),(1452,1585320400517718047),(1453,120411020517574),(1454,1396146123605008409),(1455,1121527164670107874),(1456,1153058408234418329),(1457,3088737),(1458,193520556818449),(1459,1044962120431952038),(1460,136904298922168),(1461,136904298659993),(1462,8191322758109539254407),(1463,140753663467740),(1464,77380107959972867323035845),(1465,15680241429891399876688),(1466,1153049612611281030),(1467,972895731106242695),(1468,1753209),(1469,436900846605934612),(1470,4169450606599229636625),(1471,127008492609695),(1472,202866405638224),(1473,34156213156237184021954608),(1474,136353804124215),(1475,125908846870701),(1476,1080956277666684968),(1477,9187550532977523703905),(1478,3579091732647842619412),(1479,1153058409979617464),(1480,136905372770488),(1481,55616491367525793297211525),(1482,1121526065091354820),(1483,13577312604388730871856),(1484,1121527164602982497),(1485,1153058409308528824),(1486,8265136760400524206236),(1487,1013430876867567764),(1488,12101573076290526978065),(1489,1531279404817883156),(1490,13134590746619634556964),(1491,127008962658482),(1492,29139004497942),(1493,990910679573217413),(1494,12544222866020157857817),(1495,123709756727450),(1496,633893310382813303044163444885),(1497,136904768397481),(1498,1153054010657595551),(1499,972894631594533017),(1500,15101051039),(1501,8892344075504718184593),(1502,131956831363177),(1503,8449455562006065258644),(1504,1022438075987951764),(1505,1697914238821498888),(1506,2695489),(1507,1153058409979633880),(1508,169330495365149),(1509,1153042463705120930),(1510,1153054009651085471),(1511,129756667805853),(1512,1121514519011106964),(1513,118211795460249),(1514,15680241429891131383856),(1515,72544035679055238495723670),(1516,8412530502474114867225),(1517,8560329705974331129990),(1518,15348159470078624301064),(1519,2924865),(1520,1153058409308528856),(1521,136904768676053),(1522,2031830),(1523,8191327264457945768071),(1524,9445746396616225054880),(1525,1121518367436087431),(1526,129757473112221),(1527,9445746396616225120464),(1528,990910679572709523),(1529,8523395679382683246727),(1530,1121528813937500375),(1531,136904298913976),(1532,136904768757975),(1533,1085495068914892964),(1534,24763678768),(1535,77380144857966262831538351),(1536,1652879341253935148),(1537,7969714099905612546069),(1538,1040457421158686884),(1539,229254953082900),(1540,154488162394132),(1541,140752254017741),(1542,3800466176179530096665),(1543,1121520016770375833),(1544,1153058408301502617),(1545,1603338648727232548),(1546,1013428127752831126),(1547,544992731194376212),(1548,136903627448473),(1549,950360688592978068),(1550,136905372786914),(1551,131957302001805),(1552,136904298692765),(1553,13577312602188096593959),(1554,75264340174670879870623957),(1555,123709488275652),(1556,31435797822528365793714184),(1557,1261055726500126728),(1558,1121515609998917656),(1559,1157562007659872340),(1560,9150292209824074612856),(1561,382840057213919257),(1562,55616823422433217687486599),(1563,13577312605488242499632),(1564,1008926177124515936),(1566,995408777883877400),(1567,14906410421716219519017),(1568,1153053461304803537),(1569,9445818460808205172912),(1570,7822122094977765023765),(1571,954848886466486293),(1572,8412706189046118064276),(1573,71939646596761015184359593),(1574,549710667369995814319500083332),(1575,103915929854108),(1576,8560329705974398263431),(1577,13577871053491303743529),(1578,8117526774614708363397),(1579,15100977309),(1580,117661570228361),(1581,1085497268072390852),(1582,89464348029142593159110664),(1583,1071984270166999175),(1585,1387137825308483604),(1586,123709488275589),(1587,1842030525804879918),(1588,1441181021038223381),(1589,13134550210373489172521),(1590,21476401329),(1591,59847953106111429574983815),(1592,1441203012210237461),(1593,279805884676485125121833017392),(1594,1819512527802261548),(1595,119860593524790),(1596,1035947774888738918),(1597,8412706189046050955417),(1598,1477237858758156356),(1599,9445732866023784480916),(1600,981897982156013608),(1601,8892330563603707216031),(1602,105014904504479),(1603,1153043562545701022),(1604,810731501515096085),(1605,59243416400319521383055493),(1606,1819512527668027438),(1607,810733705034899477),(1608,8412399899736201928725),(1609,8265136753802917159008),(1610,52896740328292604724740232),(1611,53199193144132843315757192),(1612,1153042462564171933),(1613,123706736394397),(1614,6420241645857945133211),(1615,544746211536186300568700092561),(1616,2150158270771006118244577152696351),(1617,9445741891916951699614),(1618,981897982155915292),(1619,9445777926762090168493),(1620,1153042463034032290),(1621,6678405983748827086872),(1622,1008928925768999008),(1623,9445854418128041590814),(1624,120960037912749),(1625,13135149190774270754852),(1626,15089819494548301324294),(1627,126455917502516),(1628,75264155684703894810968198),(1629,9150287705672744869909),(1630,1121522215793655977),(1631,13023910283276955811888),(1632,5829873772402676318229),(1633,1153058409308160169),(1634,1044961022799356073),(1635,8892375605650314879142),(1636,8892344074404938121361),(1637,8855464099805448634527),(1638,614065413200864267834006642710),(1639,1117015316825890936),(1640,132506520920284),(1641,508940844431228945),(1642,2031703),(1643,1121523315976298665),(1644,175929444253743),(1645,15435751478),(1646,8855446047465801424950),(1647,3023169),(1648,122059683774639),(1649,1914087021606387720),(1650,1153058409173917865),(1651,127008694321359),(1652,8265145769249046364316),(1653,136905372786917),(1654,1013431426019131444),(1655,16643981399),(1656,1603340847951945813),(1657,1261021641035644935),(1658,8855450553817697746972),(1659,810731501649567765),(1660,508939744919584785),(1661,1121523316176773159),(1662,77380144799410672119685280),(1663,126454038454296),(1664,229253879078941),(1665,1153058409173942441),(1666,1153058409308037273),(1667,1121524411662205030),(1668,175929444253713),(1669,837766848812695697),(1670,508960090515554321),(1671,1116958684124225559),(1672,1117016417478754424),(1673,9445764412111896985759),(1674,1117024664285020265),(1676,12064553466461813907462),(1677,70126220951326327857029282),(1678,9445854454961077141528),(1679,1265544484197007380),(1680,123709890871350),(1681,9445854484099142254646),(1682,9445854418128041926710),(1683,574473397570472581673432449156),(1684,860283197883433119),(1685,10469695516),(1686,810742502202318983),(1687,14905478176593420918833),(1688,1121498022309191732),(1689,436900846270644272),(1690,98967321501781),(1691,279256165802967060),(1692,10920940892388331929607),(1693,74959046177398833338679416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751764,get4 s2751764 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751764 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a427b8a0714d1 0x19244d387911a46 0x414341860f0a12 0x214a082c71b0a96) (w 0x183c2ef868399ba 0x4141808b6b04ee 0x2a9a082c71b0bbe 0x2d7c2ea85d70c1e)) (q (w 0x4142c3852b03f6 0x1c6e49987ac820b 0x41605d81050d99 0x21b246fc24311bd) (w 0x258c49e49f19a26 0xd3c59c49fb96ae 0x2a9e27b8d1294d3 0x1852082c1051231))) (q (q (w 0x219c39a4b398642 0x16042b888b890cf 0x159c2ba85189877 0x34843c945198166) (w 0x34940114c6190de 0x318442d856b195e 0x1244284851910a6 0x192405985630c3a)) (q (w 0x11a4222883310ae 0x24c2011c1290446 0x2ca28cc0b30b3a 0x183c01149319626) (w 0x318618187908047 0x24c2657c5750165 0x1c4c39c893f0ac6 0x2ca498c3771396)))) (q (q (q (w 0x24fc6818563115a 0x183c63089310c92 0x4ca011c1050046 0xaf42fd493180ca) (w 0x158c2ca851899bb 0x340e30588b48a33 0x41401185191765 0x41629a86d08047)) (q (w 0x33ba28cc3df0c5d 0x9ac2f140238046 0x14d6470854084d7 0x192c36d8a690c35) (w 0x29a655f863091c3 0x6da55fcc010b91 0x207448c4c0182b6 0x12445e38cda9a2f))) (q (q (w 0x183c324844508d2 0xd4c0df85729a43 0x2df44e0840b0eea 0x31dc15a85771386) (w 0x9c413e885310b6 0x12a42d3824d04a2 0x2474318893d1022 0x296c324833b1016)) (q (w 0x1e7a13ecd210c1e 0x164450145738c1a 0x344a501c649088a 0x53c28887cd09b6) (w 0xd041af86ed1202 0x216c63b82b51382 0x12a4345880b0fde 0x8c52d8649123a))))) (q (q (q (q (w 0x9f4501860f1a6a 0x53e69a802308d2 0x1a0a13ec3011a2d 0xc0413e82770c1e) (w 0x9f632489f084ef 0x187c13b85871231 0x192469a814f0602 0x1a94119414f8d9a)) (q (w 0x53e0a78cd484ef 0x107620e8a2d1a11 0x1a0e282835119c1 0x155a352c0730289) (w 0x17545af414f829e 0x2daa4f8c52b0b0e 0x33c3d64a038602 0x183c52d4a2d8f1a))) (q (q (w 0x8c05d81651406 0x35c3d840bb829e 0x35c3df414f9066 0x280e189835282cb) (w 0x2fb25becc4f0e2a 0x196419d84cf0ffe 0x2ec66a4bed929a 0x344e32a8bc68177)) (q (w 0x24fa011ccf70045 0x4a468e4c6198c2 0x2ec011860f0c92 0x33de05d8bb30047) (w 0x105c1c983770cd5 0x228c45e88b5115a 0x16542cb80b30b3a 0x2ec67b85630b1e)))) (q (q (q (w 0x1e7c06787be8727 0x158c68180b29147 0xe4c32b8cc319ee 0x8e05d802305fe) (w 0x22ea05dc41d0f05 0xab436443938c1a 0x8c67748b58562 0x2e262c18b888047)) (q (w 0x1f32011c6070045 0x22aa470c7ef11c2 0x2c722b7c5790ade 0xdba58ec1d903ba) (w 0x330e00780130012 0x33de42e83051039 0xad40f28577136d 0x1da63b486e6936f))) (q (q (w 0x229c681c6571321 0x85268bc8c5111a 0x26dc3c8403b8076 0x206c429883310b6) (w 0x3094248421599ee 0x26de68985b114f2 0xad44ed8cfb14a9 0x11a428489b710b6)) (q (w 0x26dc4c88912984b 0x161c32a85b114f2 0x26de1c68b3e9227 0x77c37f8a650a8a) (w 0x29545738693040e 0x1a42c3852b0266 0x244c68b82b50b02 0x161c0118469184a)))))) (q (q (q (q (q (w 0x320253cc85d042a 0x206a59fc4bf09a2 0x136c5a74a7994f2 0x24041af85150682) (w 0x179c3ab87550dde 0xad42c084170b86 0x1e6c3d185e79732 0x1e5c2c38d031226)) (q (w 0x85453c87a50f1a 0x145210ac02308d2 0x10ec4914913997e 0x23340964a7981ca) (w 0x1a420b867a919b 0x32fe0188466984b 0x18ba342c6850265 0xc8c590480f901e))) (q (q (w 0x856303821499ef 0x33ee25f84d116ad 0x345e1ad8d2f06bd 0x347604080f70321) (w 0x348625f84d10fe9 0x31da691c29304b9 0x90c25f8a3b0baa 0x31da692c93d0c66)) (q (w 0x17545e584bf09a2 0x34be3f78a3b0c86 0xb642ba86cf0bc1 0x216c42985c3082e) (w 0x169c2db85bb0c82 0x90c268862f1796 0x349436d83211a5e 0x20cc08587cd0fde)))) (q (q (q (w 0x186a121c023109a 0x105c254885b1796 0x34bc26d85150a22 0xe3c3e646cf8fde) (w 0x1b3c10c86db16ce 0x1a3434b87190e6a 0x8c4268243025a 0x217442886490b1e)) (q (w 0x252c4474243842a 0x338c349438f8046 0x1b3e49880650836 0x2174426858f1a05) (w 0x90e10a80230486 0x1c6625f84d11949 0x252e29581f71429 0xb62121c6070485))) (q (q (w 0xcac3634ce3991a 0x13dc4ff4d03864a 0x163c63049ff8c9a 0x85412186070f4a) (w 0x39450f42158c1e 0xb7413083608487 0x163c1824261864e 0x175467d8bca943f)) (q (w 0x2d3c51d878706a2 0x1e5c3c584db09c6 0x3262630c6490046 0x7345dd4cfb89aa) (w 0x3c00983689777 0x34961c283810792 0x289a398c7311669 0x2f041fb838b0006))))) (q (q (q (q (w 0x331c2db85b11472 0x2f844304a27857a 0x8ca51cc6570912 0x1ae43768bc198d2) (w 0xad409886930d2a 0x1d9e1b8876698d3 0x1f940d48219144d 0x135464c85cf0b16)) (q (w 0x28e20d4c3050caa 0x23923f2c4891a26 0x1b6c67d4a2787ce 0x1a42c08c689473) (w 0x281e0888a0698d3 0x2f02663c5bf04b9 0x14525e0c6ef0d7a 0x1c0c39a89ad08d6))) (q (q (w 0x105c15a8c691782 0x2072235c58100d2 0x200451c41a98352 0x141451d4c698f76) (w 0x34aa69ac5d51a5f 0x11ac3f34d3d819a 0x7640ee88131972 0x11a469e8a39001a)) (q (w 0x3043f2864918d2 0x28e438c4c69819a 0x162c30d8b1d1796 0x33436d8d3518d2) (w 0xefc2834c698c92 0x3465c45078776 0xc1467d81ad1a7b 0x161c5cc861f0bae)))) (q (q (q (w 0x18cc19a880f0a56 0x6a269fc64909aa 0x34fc40f858b163a 0xcd443685570a0e) (w 0x31a469584d50c66 0x30423487e50c92 0x263466a8215019a 0x2d8c4c041a98046)) (q (w 0x6a44c24215966a 0x26360df8c9e930b 0x7e2c08021003d 0x34ca010c4b31229) (w 0x2562634c417056a 0xae43b94985930a 0x24c0514c9f856a 0xdb41b488629a57))) (q (q (w 0x3c00480130792 0x14a45f48759084a 0x34ce32c848b098e 0x59a69fc38b10c5) (w 0x23243194d418606 0xbc2464c3210652 0x10e422f4d438406 0x3843904d45897e)) (q (w 0x35261a78bcc9a8f 0x9726a5c0650f05 0x320c5da8d211a92 0x205c33e8b25199e) (w 0x352621c8602999f 0x1ec26a6c60f0e51 0x9441a94d4f8652 0x25244084d51849a))))))) (q (q (q (q (q (q (w 0x35562e88a3a9aa7 0x1192697c5d11a5d 0x24007836d01fa 0x16ec69283c90026) (w 0x35661a88bca9aaf 0x117a6adc3030f65 0x35763178bab1682 0x4ca606cc0d0f99)) (q (w 0xca40668d1f9a3e 0x358651083ac9abf 0x16c45ca845916dd 0xc6a14d639a26) (w 0x258c654821f08b6 0x2b944ac445b8532 0xb9422c854892b3 0x16c42c88a7b058a))) (q (q (w 0x30744044d438f26 0x350c5c84d6583ba 0x1fbc46f8c0c9a87 0x2bca46fcb251036) (w 0x19cc2ff838d08b6 0x3074689861b11c2 0x206c42a80690b16 0x350c30788df1aca)) (q (w 0x116e4ac867d164a 0xb2626382c90ed9 0x2c0218ec31d05b9 0x1a4615467389d6) (w 0x23862828bb491bf 0x205c079848b0ed5 0x316400182048ed7 0x18243c842059412)))) (q (q (q (w 0x131c5d58d3e92b3 0x303605a80fc976b 0x357a615c20f1141 0x34d46a84c5983ca) (w 0x356c5228d530b32 0x30e269ac9c115ca 0x4ec5234d3f9382 0x1224430896f098e)) (q (w 0x350e1738632948f 0x131c6204d5b898e 0x122426384a29abf 0x2a4e5498d448947) (w 0x18ba6a2c4c70c65 0xdb26abc4c71aae 0x22fc345800f0792 0x34946ab886314f2))) (q (q (w 0x15ac4144863898e 0x339a45fcc3b105e 0x23846944a7989e6 0x340c61f48e1979a) (w 0x104c2598516979b 0xd1c154835e987f 0x15fc56c42a9979a 0xac463a4bcd856a)) (q (w 0x3122673c36106b6 0x12da624c4d501f2 0x1b40a146b18d62 0x308c64687b49a53) (w 0xabc1b0497592ea 0x14ac2cd42af8656 0x169c0ef85470a92 0x2a342f4823306e2))))) (q (q (q (q (w 0x97215bc2b700ce 0x169c2de85e1144a 0x3c46a3459b96fe 0x340c1a38cd8944b) (w 0x308e3628a8d99ce 0x2c662ce859f1631 0x184a66ccd0319cd 0x32346734b6396c6)) (q (w 0x323456c4d478d8a 0x359e2be885a9aaf 0x35a6079848b10c1 0x2ee63268d591771) (w 0xd6a4e4c4391391 0x197c66c4d598652 0x96419f4d6b825a 0x197c5058664867f))) (q (q (w 0x35b60e68bec9417 0x25d214bc297047d 0x1b1449386b70ea2 0x137437386e90dd6) (w 0x105c634836109c2 0x19c5ee44dd856a 0x1e0c0f282c90566 0x244a164c6591166)) (q (w 0x190432185c309b6 0x261422d85568cb3 0x335432a858b148a 0x2af454e445b9232) (w 0x1bfc35c8417056a 0x1bac48f46b98ea2 0x105c15a86b90cb2 0x78c307885b10a6)))) (q (q (q (w 0x219c32c491380d2 0x105c15a8c610a2a 0x1b340f189130f46 0x155c48c845b19aa) (w 0x22c43b488448d9b 0x1da63af8c6906c2 0x20bc20b8c9f0cb1 0x328c26d8d2b0ed2)) (q (w 0x4f41b68d530c86 0x38407880ed0276 0x1fec1df83210182 0x3104319884b1aba) (w 0x11a4317880f103e 0x158c2468ae508b6 0x155c66a87b3148a 0xad463984dc827b))) (q (q (w 0x24dc3718329082e 0x3c59f89a90e32 0x34d44f980130012 0x12a426a84bf09a2) (w 0x29142b1802515ca 0x4f4076833e89bb 0x137440786331096 0x1234572845b0aae)) (q (w 0xca4471413d99aa 0x192409e86cc867f 0x29d461b413d99aa 0x1bec3a68973074e) (w 0x261222dc4170d6a 0x1f945e38d5b148e 0x246432b848912de 0x343c09844dd827a)))))) (q (q (q (q (q (w 0xad41b086e90d22 0x1e9403486330642 0x2314418813d098e 0x253a32cc4dd0c0e) (w 0x218442380c11192 0x231432c848b1ad2 0x137441888b3027a 0xb2442346598c0e)) (q (w 0x15ec69981cf0ed6 0xb2630388311166 0xe3c19088c710b9 0xe3e46f86950dda) (w 0xb244c28607199d 0x1e94418838f0fc6 0x181c26e89190592 0x4f43268659027a))) (q (q (w 0x22f420b8b18827b 0x10dc23e84728593 0x19662438aa0871f 0x4b2366c3771625) (w 0x19546b14195832a 0x1c6610487a08dc7 0xcfa3b4c581186d 0xf5c03e476b856a)) (q (w 0xf5e305888680fb 0x58a3d0c64d1581 0x67c05c831702f2 0x1d6421840b98c66) (w 0x91a0b1c3bf0786 0x223a05ccbaf0172 0x67c123416382c6 0x58c011889d175e)))) (q (q (q (w 0x12ec29181c70a42 0x10c42f782c482c7 0x179666f85e482f3 0x18bc1df83c302f1) (w 0x14840b181798976 0x58e25d8523038e 0x12ec29181a314d9 0x2ebc3fe8bb88eb3)) (q (w 0x12ec0b186070eb2 0x12ec05c852282c7 0x148c05c8b788eb3 0x10ac0bc40b98976) (w 0x14b45f08ac082f3 0x18cc317827b02f2 0xefc1e18759113a 0x2e401184bb0a42))) (q (q (w 0x129c18b817682f3 0x5de25d8439151e 0x17bc6208be107ad 0x223c31785210c3a) (w 0x2e431981771102 0x58c25d85230eb2 0x337c3ef40b982f2 0x4c433483ac82c7)) (q (w 0x1d943b186970e02 0x5e649689ca82ef 0x9ee0ed81dd0c05 0xc5e41c80231075) (w 0x11cc301855113dd 0x2c9c011887487af 0x1ca430687328857 0xfdc00782d08a5b))))) (q (q (q (q (w 0xf241b48c268aa3 0xa7c43a800f0026 0x13b40e245ef884e 0x19a627480b8838b) (w 0x114237ac0690de9 0x1a5c0698133003a 0x7639588fd0e6a 0x15623acc4c11391)) (q (w 0x4b23d9c5d50732 0x22f23f2c1310032 0x13bc4e945ab8b56 0x14ac2c385588ff7) (w 0x2a4402a832c9097 0xcb607c8b9e80ab 0x11ca433c60108e5 0x52464c36b06da))) (q (q (w 0x237e19083291842 0x292a489c3410ff5 0x237c489892d856a 0x1c3c39083030e1a) (w 0x25d6304872891bf 0x272642780231099 0x16ba15bc41b056d 0x34123a1c6c90e86)) (q (w 0x161c2a249d38c92 0x291e5b58882948b 0x1572536c0011045 0x26a253ac1d903ba) (w 0x2f1a55ec4ff09f2 0x1db422d4ae58cb6 0x1fe4400832106ee 0x10dc38788df1022)))) (q (q (q (w 0xad447d827b0b0e 0x20246b288130b02 0x1c3424381dd049e 0x196418087530606) (w 0x18340088007001a 0x3400380110e52 0x237e3068728849f 0x205c127860b0ff9)) (q (w 0x2c6632487149627 0x1c32589cb130f15 0x76469e4b3f856a 0x161c47d4b9f83ba) (w 0x1c7c24684dd175f 0x2c4c4048b9f0046 0x1e2c40b824f0ffa 0x93e00680070022))) (q (q (w 0x9ea26ec5b11215 0x444ba478b886e 0x1f9a485c00d000e 0xedc1d682a716a2) (w 0x7640eb8417186e 0x1d843a887630e02 0x7640068bda875b 0xf4c1e64b1383ba)) (q (w 0xb6e27782da879b 0x150a402c5891009 0xe9a5a8c1dd03ae 0x192c53d43918722) (w 0x18d42dd87fe973f 0x191a3ffc4d70846 0x26525dcc1b9080e 0x242c12749958192)))))))) (q (q (q (q (q (q (q (w 0x2f6e26d8472849f 0xb4259ec4db1679 0x13942864bdd87ee 0x2ff65fe8c369843) (w 0xad44d68bc506bd 0x7740eb8794935b 0x136c2e186468f2b 0xd1447b4bc58682)) (q (w 0x318640687f3122a 0xa6c1d689c71009 0x1fe463083e907e2 0x94c2ef878b0c8e) (w 0x1c04398849709b6 0xedc3f383410ec6 0xf5461b82ad0562 0x184c3b087510bc2))) (q (q (w 0x1c9c10a84170afa 0x3400880070c0e 0x1c43f8731178a 0x4ca1d6c00d0022) (w 0x304570812d04b6 0x323468187eb05e2 0x1c0ed86c50e12 0x20343f981d7001a)) (q (w 0x1fe20edc321049e 0x1e543c5870f138e 0xfc463e85e106e2 0x34003801107ea) (w 0x1e2c38f425b882e 0x1c9c12d81db095e 0x1d441af82ad0c0e 0x125c37786970e02)))) (q (q (q (w 0x8543b287630ec2 0x15f443286130e62 0x76e00680070022 0x353212dcb3f17f9) (w 0x1e2e00680070022 0x3400380110a59 0xe344d6870c8f2b 0x442ad85610b1e)) (q (w 0x7740ec800d000e 0x163c12d47e7849e 0x3400380110ac6 0x23ec237827a84b7) (w 0x1f9c2e1825b14ea 0x443c587270f2a 0x76c40b800d000e 0x96e254899683b7))) (q (q (w 0x9ee394860f0ff9 0x1ca41a48b030f8d 0xd0400680070022 0xa3a237c1db075a) (w 0x2bc08784e10fd2 0x5c4235801f1086 0x4cc09889810a2a 0x1bac349872f06c2)) (q (w 0x1c3c03482b50d72 0x32e42b185870e1a 0x202423787fd1626 0x76400680070022) (w 0x105c40687f303ba 0x7e0ed83ad049e 0x76c1a08b190759 0x94c00f854b0bbe))))) (q (q (q (q (w 0x2be06a8498803f 0x2842087c2b515cd 0x161c0cc417189de 0x7c5fc88008333) (w 0x1944277863e83b7 0x76c2a9801f1002 0x132c66541db801a 0x2a2c43683c9034e)) (q (w 0x19a43fd84ef0baa 0x120c0cc82590cae 0x76c0ec81dd0ac2 0x9ec00f88010bbe) (w 0x14b400680070022 0x7e00680070022 0x66629481850c65 0x131c4308d5f01fa))) (q (q (w 0x13a425c852281fb 0x76e304887e83b3 0x340088007003e 0x3400380110e52) (w 0x7762be887e803f 0x11ca129c4c90659 0x140c23d42598906 0xd6c19083b284f7)) (q (w 0x1d9465286ef1226 0x1d1460b8b35019e 0x21fc38f84850afa 0x9641c788c901fe) (w 0xdac1e384ef182a 0x7c1b683bd0782 0x1cc42498bda84b3 0x49c23b432d8c22)))) (q (q (q (w 0x9d46728810875b 0x140c18c86491aa2 0x17842e18a3b0c82 0x12a44c0872f0ea2) (w 0x192430185a70c66 0x4a419687f500b6 0x177c1b6836b06de 0x96461c8417088a)) (q (w 0x7c1e383bd0782 0x30644ba887e865b 0xecc19687448767 0xad4386835b0642) (w 0x3fc554432d86be 0x2c1c0608c170e62 0x7c1b6836b06d2 0xecc25489808767))) (q (q (w 0x30e430987631202 0xf1c1de83c104b2 0xca43a943b3803e 0x565e988eb002a) (w 0x1fd423f86df0759 0x1c7c00a87450766 0xdb41b58369065a 0xf1c1de83c106b6)) (q (w 0x2f8c0ee4015803e 0x2b1c22041dd8ac6 0x1ca406a831915a2 0x1d143a982750952) (w 0x30644a086030c66 0x1c7c2be87f50c92 0x1c3400a856303ba 0xd6c1af8321056a)))))) (q (q (q (q (q (w 0xef41e0836d06de 0x2d3a00ac01f078e 0x1c3426d8cd71796 0x160428a87330952) (w 0xdbc20b856b1302 0xef41e082591872 0x776324801f078e 0x11ec560859b024d)) (q (w 0x12a426d862f103e 0x121c20b89810a2a 0xf0412c8c3906d6 0x1d442ef83c7077a) (w 0x7c1b686490dd6 0x776376890103ba 0xc543998a651021 0x9d4306820704a2))) (q (q (w 0x49c394880705f6 0x11cc23b850301fe 0x177c324860303ba 0x7c1b6836b06de) (w 0x77600a86e511ba 0x25140ee8b3510fd 0x1cc200ac0150dd2 0x2d3c0ed41dd89b6)) (q (w 0xd041a484410a06 0x199200ac729002a 0x118a069c0c701a6 0x1c1439241db88fa) (w 0x546a68b2684b3 0x7c1e383bd0782 0x26142c78a32865b 0xece2768052875b)))) (q (q (q (w 0x23121e4c4e900a5 0x193405c44418b02 0xfcc01e868888c7 0x12ac20b89c7153a) (w 0x7b2235c377095e 0xc8c16b82d901b2 0x11be062865c83db 0x21820c1c6510305)) (q (w 0x1872264c4890946 0x119c31783e116e2 0x166e5058cd889c3 0x8a411946898206) (w 0x43e060810e8453 0x28201ac035197d 0x2ff236fc0ab07fa 0x1cea382c2b50b02))) (q (q (w 0x101423c470f92ca 0x104098471f8802 0x1a40bb404180ba 0x1c9e1cc8a6a8e4b) (w 0x9e2262c4c519f9 0x13a41234279837a 0x107c32d8520848f 0x1d162958a448e67)) (q (w 0xb123c5c0c50cc9 0x39c23042c58b22 0x1554425443b8876 0x3344bf45558a56) (w 0x1f1e2468aa08f2b 0x1f9e2228509148e 0x12741fc83d91351 0x1bd637a851487f3))))) (q (q (q (q (w 0x1f9e5b087e7062d 0x148409b83f708f1 0x20ca1fbc4ed17d2 0x123c5f088410c1a) (w 0xa8c04e47f38ca2 0x1fe630689548547 0xc5a01bc13b006d 0xda400c83b027a)) (q (w 0xf9c1ed8529027e 0x18cc317820107c2 0x20041fb86691352 0x1fcc32b87e70606) (w 0xe645444037891e 0x4fe276813708f2 0x1e24100c3fb05b5 0x33b418b84ed027e))) (q (q (w 0x1f9c4198037098e 0x20ea01bc48f0cae 0x13bc2478b691a62 0x14843f98c40827f) (w 0x1c9a1fbc13f091e 0x18742cc8753087e 0x33b418b83a91376 0xdc3f9848f07ee)) (q (w 0x2ec42644037827e 0xdc09f848f098e 0x2a2201bc03714c2 0xdc5b5895515ca) (w 0x194401bc48f0252 0xea609487f8827f 0x182c42083ad0279 0x12345f043ad8a5e)))) (q (q (q (w 0xeb441f8cb7130a 0x134422f43ad8c92 0x270427c8d251352 0x10dc23f8649169e) (w 0xd7c2d3816287ef 0x20f45be84170c62 0xc1409f88e717a6 0x20641fb8341056a)) (q (w 0x16442c38595108a 0x1924555898b0ac6 0x28ec27f89a8827f 0x18c431985eb097e) (w 0x35444a48d53127a 0x19244c588e717a6 0x48c13a4163827e 0x26a418c8d5109ea))) (q (q (w 0x134425f86031aa6 0x163c6ae89ef09aa 0x2aac4c583050b2e 0x4fc21b847f0c92) (w 0x13446ae416382c6 0x2d3c4e084f91352 0x11fc21b813f02c6 0xeb441d413f8c92)) (q (w 0x136c483413f827e 0x16444228ac1056a 0xeec1ef8b950a92 0x19042818a0282c7) (w 0xc121d6c6491476 0xfde30e861f090e 0xfdc2c885870535 0x88c0b184d90786))))))) (q (q (q (q (q (q (w 0xc5a941638a12 0xf7c552838900b2 0x15243c7852b06e2 0x20642ca8c19198a) (w 0xd044a4826f02c6 0xeb419088390c92 0x1844477816d189e 0x58e09f831700b6)) (q (w 0x2e542a485910e29 0x270427c89a907be 0x19246278163169e 0x1844477813f062e) (w 0x28ea0b1c16d00b6 0x130c4d484ff0bb6 0x58c3d7868b12da 0x1fac30888ef00b6))) (q (q (w 0x58e09f83170c92 0x2104397856b16e5 0x130c4d489f10a2e 0x19243f58c990952) (w 0x2e9c55d429b882e 0x2f2c26c83c3093e 0xa8412e83190536 0x2af45a78a3b0b86)) (q (w 0x16c447885bb0b7a 0x14bc32487eb0b4e 0xa6e09f83170a12 0x28ec18982a104b9) (w 0x8ec2fd43ad969e 0x1c542c88b8f07ee 0x135c1fc86491292 0xeb455e83df172a)))) (q (q (q (w 0x1fac02d816304e6 0x1844477813f062e 0x2af426b8c4f0536 0x16c0b18273075a) (w 0x1fac308829b11de 0xc120b1c13f062e 0x1fcc5b48bf90b2a 0xc5c0b1883d0906)) (q (w 0x69c2934163827e 0x354c1fd871f1aa2 0x163c2cb8c9b0f42 0xb6c5fc83050542) (w 0x120c01b84ef16d2 0x4fc18b86490fd6 0xbd44c1403782c6 0x19245e5896d0952))) (q (q (w 0x136c482835a84e7 0x2c54408886d0642 0x1ebc139824d04aa 0x165c4228417153e) (w 0x26941a086490fd6 0xdc41e81631072 0x4fc18b8c190f1e 0x11c46258a888537)) (q (w 0x95458a82a110da 0x4fc18b8833049a 0x936324829b0c3a 0x105c1398a9f0f5d) (w 0x30643c787eb108a 0xc5c0b18839134a 0x9ce01b883d027e 0x130c55e8d551351))))) (q (q (q (q (w 0x159c609429b89ae 0x2d0c12f81eb1082 0x19942818a990d56 0x40c03187cb0e72) (w 0x2a9456887130072 0x1ebc6478a9b1356 0x2f2c25482730536 0x20d43f58833049a)) (q (w 0x2694111883f0c92 0x30643c781631072 0xdc41e813f062e 0x170c20b8b82849b) (w 0x1cd2139c8451476 0x2af4288893d06ba 0x4fc18b827309b6 0x58c41f85770682))) (q (q (w 0x93440c8845056a 0x2f2c2548037107a 0x2a22139c6490fd6 0x93441983f70b16) (w 0x4fc18b82730c92 0xad420b867084e7 0x23bc2d385b7108a 0x24f41908c4f09ae)) (q (w 0x21b41fb8abd0ac6 0x20641398255162a 0x184401b883d049a 0xd0409f83170c92) (w 0x145448188c6806f 0x174c4228833082e 0x33c457a8c12849b 0x26042878151081a)))) (q (q (q (w 0x1a8439c872b02e6 0x2a6c38b871311fa 0x25b43d78c8f0962 0x24fc3c78563049a) (w 0x20fc41a87eb16c2 0x136c320883902c6 0x2af449e83210796 0x192456387cb169e)) (q (w 0xc5c01b87fb107a 0x4244194151827e 0x58c41f83771356 0x20f43248ac70f96) (w 0x20e418b80370ff6 0x23e43c7424d827e 0x211420b8c69153e 0x1ebc126878e84e7))) (q (q (w 0x2d3c55e893d12da 0x4fc18b80370fd6 0x9cc30d88410752 0x18444b687af134a) (w 0x136c41c81630fd6 0x2d3c55e893d0642 0xc5c01b87fb107a 0x33c20a8c151027e)) (q (w 0x9362b284170e1e 0x210426b88ef0b4e 0x174c2eb8c4f108a 0x2af441e893d02a2) (w 0x2d3c32087fb09b6 0xc5c0b1883f006e 0x1844324813f1072 0x10644f08930806f)))))) (q (q (q (q (q (w 0x5461d28adc827f 0x3502093c501024d 0x48c4644163890e 0xe5a139c879024a) (w 0x16044e38a9d00be 0x47c182429b882e 0xd7620d8960862f 0x20ca1d4c8cd0a2d)) (q (w 0x2bb416843ad8c12 0x101c15143f996b6 0x18c02e899a8547 0x143e5b18516880f) (w 0x15654880551411 0x11ca1fdc3fb0c7d 0x1e82239c47f086e 0x13fc57e456589de))) (q (q (w 0xdcc4f445db8ba2 0xebc01e839686e7 0x162462845eb874e 0x136c4af46ab8a56) (w 0x1c3e23b8475071a 0xdaa1d6c3ad108d 0x11cc5f5837d016a 0x2fe0b080be86fb)) (q (w 0x250c02b8c9d0369 0x15e0df81250126 0x19f20b0c3ef1229 0xa8431f43ef8c96) (w 0xeb233ec6431796 0xdf45aa43ad806e 0xdf621b847f1756 0x19f23a9c40d16b1)))) (q (q (q (w 0x23f44bb47898c96 0xc6c691478f8e56 0x1ebe56184608f43 0x1f2e29585891989) (w 0x1f9e01783e30711 0x348a237c0d108dd 0x184a137c31304de 0x3343dc47eb8b06)) (q (w 0x12d23f9c83b0f32 0x266a25ac101020e 0x204a3fcc101020e 0x75e0eb801f09ba) (w 0x15162a28a1506d1 0x7f4390c32d0e41 0x2f0c3f545458a8a 0x204a400c0690b06))) (q (q (w 0xad430a401f803e 0x201630388c48c2b 0x20362ea8d49001d 0x204e07180f50e41) (w 0x20663cb80230f31 0x20ce41080231045 0x20c22a0cd250a81 0x2272220cb890882)) (q (w 0x2e5241ac88f0046 0x13721f1c3e707c6 0x7462d88c5b03a2 0x34a22aac5870aa9) (w 0xb341964839823a 0x20f617981fd05da 0x113241fc64d0cf9 0x7a37cc6f9196a))))) (q (q (q (q (w 0x2c7400f48439aca 0x211e2c4894a908b 0x1f2430c4f71959 0x13ac231407d84da) (w 0x2fe16780be84db 0x2eea231c1c913b9 0x195c25148cd899e 0x23be32b8d448947)) (q (w 0xf22478c64b162d 0x195c26443c9887a 0x76e21b81da8993 0x2a4a1fdc4ff07f5) (w 0x14145dc4907897e 0x17be21085ee8a0b 0x18fa2cec59d0e85 0x13d4457474389fe))) (q (q (w 0xd76032835c915f 0x24d235cc57b0d71 0x88c15b491381aa 0x116e2bb845a856f) (w 0x2ac05182950139 0xa563298672813b 0x55c339c0090e41 0x13bc41f415b82b6)) (q (w 0x4c40868cb4907f 0x104c44c49458266 0x199c65a83c48827 0x22664a2806300ba) (w 0x2516267833b0321 0x148e277864d0a45 0x2fc24a5c4ef00a5 0x16445fa495f81ca)))) (q (q (q (w 0x25de17f816692cb 0x14a44c1c42718f1 0x7342418a73038a 0x218e48388629317) (w 0x26444318cc901f9 0x257c07680f717d2 0x225401188870912 0x73426786571316)) (q (w 0x14a453985ee81fb 0x148a2f7c1cd099e 0x181c44a84cf039a 0x108621089828a47) (w 0x30406a89451081 0x22541dd856490c7 0x13bc46649078046 0x241e0118895120e))) (q (q (w 0x31e4276864d0a49 0x7342678421120e 0x1592210c023112a 0x10841e184e9119a) (w 0x22ea210c023112a 0x11f42f786570a46 0x1382274c421110e 0x12243f68cc901fa)) (q (w 0x225430388bb0cae 0x734210888709d2 0x9b463c40fd899e 0x195c24484cf17d2) (w 0x8c44386071176 0x6144774421912a 0x2e463c841f0992 0x195c35d84210a36))))))))) (q (q (q (q (q (q (q (q (w 0x221c30388bb0912 0x195c0cc88950046 0x181c45d8489099e 0x2e644a8023110e) (w 0x177c09e8d071321 0x195c05c84c90946 0x8c30388871176 0x133c60540b9912a)) (q (w 0x133c5f741858cae 0x66605c86570906 0x6640c283fb18f1 0x2e424186570cd2) (w 0x66627780b8830b 0x66429084250ac9 0x66605c84cf0776 0x31e427683fb0a41))) (q (q (w 0x2e426786690332 0xc8467c41998c9a 0x109431b88631172 0x1dfc26783db07ba) (w 0x147423e888701fa 0x2e40cc84850f3e 0xf741008c7887bb 0x244c34742018172)) (q (w 0x354455893106ee 0x202c218884119a2 0x14941ee82010786 0x221c242879f0c9a) (w 0x1dfc0cc80b908fa 0x3372100c4cf01fa 0x2ef43fb89930b62 0x21021eec5630ade)))) (q (q (q (w 0xf7434280d5129a 0x193403288090a3e 0x11f444384850f3e 0x61445d81990172) (w 0x80207ec0fd0efe 0x2e605c80fd09de 0xda07ec96d179d 0x24ec4e540379822)) (q (w 0x5e60bc88d8830b 0x272a0ccc3fb0a4d 0x15ec62e420181aa 0x107e601844a87bb) (w 0xe5a210c0d70931 0x1b5c17d44318df2 0x28244de42fb94b2 0xe8e32783a289d3))) (q (q (w 0x2c3228dc1c31071 0x61439d451d89aa 0x1a46048132830b 0x148e62b87b88a3f) (w 0x148a292c6971339 0x44488525019e 0x148e29780af1076 0x1de45428a231135)) (q (w 0x1c0c4488bed039a 0x20ec3dc85230002 0x14bc06080d5019e 0x149603483770af6) (w 0x149429187171395 0x149665a8b088a47 0x1b82293c0591539 0x26dc3a2456f97be))))) (q (q (q (q (w 0x79c10381df14ca 0x1a44ad86b70462 0x17be2e1855483cf 0x1122342c61716e9) (w 0x27c402a4449936a 0xedc0f3874e80ab 0xad420b8b990b86 0x1f9c13f46b78b02)) (q (w 0x4c40838cb48d77 0xee438484070266 0x2abc20987531596 0x1a9607486a4820f) (w 0x342236bc3470cc5 0x43467946f98692 0x1f9e1e18ac08ef3 0x2e8a027c403009d))) (q (q (w 0xca469b440381ae 0x132c59347ed81ae 0x13cc59347f78976 0x148c44044eb89d6) (w 0xf241d9800e9013 0xf261cf8a668767 0x1bd20ecc47d03b1 0x183c44944e389c6)) (q (w 0x20ee4bd89809073 0x210621b847d1769 0x1c82431c4ff159d 0x10dc5478c6501c2) (w 0x233609086f6912b 0x1c823f3c4f90fcd 0x2232072c0f701ca 0x89c52749078046)))) (q (q (q (w 0xeb44cc8c44844f 0x25ee3038b1a928b 0x206a4c1c4df0771 0x24fc17f898b8d6e) (w 0x2614371885b0f22 0x2ebc246847f109e 0x9d44d149938b0e 0x26660e88b6e932f)) (q (w 0x1ec43a28371153d 0x17642ae8c99046a 0x14ac5c587ef0732 0x121c3c8884d0b0e) (w 0x266e5cd8baf1392 0x6b4253847114c9 0x268c21e83150bba 0x18cc31785bb18ee))) (q (q (w 0x266c3e58baf0a56 0xfdc4cc885b082e 0xfde4c989c90b0e 0x216c1fb84a91371) (w 0x27242438c891332 0x19244c9884d175e 0xce44c5885a87ef 0x121c3c8852b0caa)) (q (w 0xfdc5d789931392 0x266435b885a9317 0xfdc4c589411036 0x264c4e484870f22) (w 0x27221fbcbaf0b0e 0xfdc42884890906 0x17941b043f7975e 0x1ade27e8c008bcb)))))) (q (q (q (q (q (w 0x19a632b84830cd1 0x2d9a24fc49f174d 0x90c196498b8432 0x2cc42742439a3a) (w 0x215c5198487109a 0x163c5d989848167 0xcec46880149327 0xeb2468c2ff122e)) (q (w 0x271c37d88d11226 0x2a7c3d8838d073e 0x105c1fb885306ee 0x19244c58c989227) (w 0x163c64489390952 0xddc3c88a9f0f62 0x266e20b83f710a6 0x1d3431a85a708d5))) (q (q (w 0x1cec46984a90e02 0x77c0608c131272 0x31442ff8a8105da 0x266c17f833b11a2) (w 0xddc54f87b11226 0x264c427847f109a 0x15d420b80b30f22 0x163c00f854b10a2)) (q (w 0xfdc4298857004a 0x32bc42740b390b6 0x2cc2448483109a 0x216c1fb885310ae) (w 0x2cc2c788fa8167 0x33449187b08167 0x269c226446b8182 0xb9c43548d19912)))) (q (q (q (w 0x195c2648841184e 0xc14427800110a2 0xfdc059881b027a 0x2cc09e48418252) (w 0x1dac3d8486b87ee 0x244e429885b17a6 0x213a3a1c5d50e85 0x1e444aa886b1226)) (q (w 0x2cc40d83f71082 0xc844b388029083 0x105c24c814f11c6 0x2134429885b056a) (w 0xc844fb8d4e9007 0x2740428c7690d7 0x19c3ba81c5053e 0x21ac3b686b507ba))) (q (q (w 0xcb440188510cd2 0x46c09b81350272 0x121c1808121062e 0x206c42d8617056a) (w 0x214c09489550166 0x14a2042c3f71082 0x31dc265809d884e 0x18da09cc1cf038a)) (q (w 0xc846a785a7099e 0x1ad4469876d0f56 0x4e43ba80670466 0x4e60f284870cd2) (w 0x19c4978bc10e05 0x51402c8276853f 0x53c14f87750392 0x4e442884990182))))) (q (q (q (q (w 0x15dc30b89a7010a 0x121c1808841109a 0x206c42d82b503ca 0x214c09489550166) (w 0x296a042ca3707ee 0x195c34b8931129a 0xeb42bb8ba10e06 0x18ca09cc791015e)) (q (w 0x296c55184a91672 0x2bc1d680691ada 0x206c15a88530f22 0x3044f38132829f) (w 0x4e43ba8069029e 0x2144429881b0f22 0x1e4405783ad0002 0x195c429881b134e))) (q (q (w 0x2bc1d6800110a2 0x214c42d80b31036 0x1e44420884d07ee 0xc12042c84f010a) (w 0x8c042413985a6 0x2142042c841109a 0x27240118bf70002 0x214c05783ad088a)) (q (w 0x214059881b07ee 0x8c32c884e829f 0x53e042814f0f22 0x53c42680850f8d) (w 0xcb609e884e862f 0x4ca213c13d1099 0x1ae41d6869308d6 0x109c42784370002)))) (q (q (q (w 0x1a442d83f710a6 0xc5c3c880b31036 0xc5e428814f109a 0x2cc18b847f0659) (w 0x25bc0a7884d07ee 0x216042814f109a 0x2ce3db80230f71 0x16a0a7c9bf05d9)) (q (w 0x140423d43178b4e 0x2cf46b0432d8732 0x1a438780ff0dea 0x11ae033876e884f) (w 0x2bc2bbc0010759 0x42e08584e28d73 0x138e011813d1105 0x196c4c88bf51391))) (q (q (w 0x1c3e42880850b16 0x213c24386b90f21 0xbfc4c246b990a6 0x11a44e4813d091a) (w 0x344c2c587cf07ee 0x13e45a147ab810a 0x1f1e04287ab109e 0x31dc11cc23914a1)) (q (w 0x172c27f84710abe 0x1ae440d87cf1686 0x1954427847f109a 0x162c3878d130f56) (w 0x2163e383f7010a 0x21d211cc2390abd 0x157a1fbc4c309ae 0x2122e6c5cd0732))))))) (q (q (q (q (q (q (w 0x144cb46b98c1e 0x1c3e32a8998800b 0x25023d5c10906b9 0xce62c3852b0672) (w 0x1f1e16680e705e1 0xdb2401c76b0759 0xdb60a286a500da 0x210621b847f08bd)) (q (w 0x2340c881a3031d 0x1ae43cc408d89a6 0x26145f187988347 0x140c139486b8f2e) (w 0x163c181886a84e7 0x183c616486b85fe 0x59e4358167010a 0x68a435c6b91121))) (q (q (w 0x197411241a393a6 0x244e2c78bb2844b 0x18cc238898b12d9 0x163c32488fb0cfa) (w 0x59c25887851247 0x24be0d1824f0952 0x163c4978bf90f35 0xc645a7492f8346)) (q (w 0x2e9a4a6c4f91346 0xa5c2ad42cf859e 0x1e1214bc1ad04ba 0x13fc1ca4967941e) (w 0x105c4b38923187a 0x244c1d6824f02ce 0x68c5fc879b125e 0x8e45ab41678b1e)))) (q (q (q (w 0x2d0c2ed847109f2 0x1f3c32a8d130b96 0x68c2c781670f46 0x1c820b1c1a302c6) (w 0x350c18241678242 0x195c26384c912de 0x58c0d1c48915ca 0x13bc3bb89fa8473)) (q (w 0x2974182866914f2 0x8e440c81630cae 0x1f4a11cc79b049e 0x13dc3ea8023027a) (w 0x2f841a48b4f09de 0xd04042848f0ca2 0x138e2718890872b 0x292227bcbe1158e))) (q (q (w 0xd0427b8777890e 0xe5404283490fae 0xe5632481630472 0x34fa497c3291495) (w 0x24f440884c31aa2 0x1eec49683210c66 0x192415a8193125e 0x30e2496c8a7113e)) (q (w 0x21842618a3b0baa 0xc84194893d0f76 0x13dc36d8bcb1496 0x227c324892d0fae) (w 0x209468988a7056a 0x2ebc5508301075a 0xe5411c824f0eee 0x148227bc08502c6))))) (q (q (q (q (w 0xe6400484cb1882 0x74a3bbc87908f2 0x74e190832919ea 0xd5e0e7875f06ad) (w 0x21864428bc90f79 0x3c00980150855 0x10ae26584c70012 0x20cc059892f1071)) (q (w 0x73c09d84c9193e 0x310427785290396 0x344c5b5842b0cfa 0x21432b803717c2) (w 0x72e247826d14f2 0x249c29486e706ad 0x132c0e982d71882 0x20bc458893703ca))) (q (q (w 0xdc53c826d0396 0x123c32b8d1317c2 0x59e0b388788397 0x58c1ca824f0395) (w 0xda20e5c23909ee 0x21045d580e1119a 0xeb20e7c43716aa 0x46c43c41d3844e)) (q (w 0x346414d416782ce 0x30f454e83e900be 0x126457b8c8f0df6 0x1e342c0802505a6) (w 0x1d12113c4a906ee 0x2ac45af42399312 0xa6e1a083a284db 0x3ac0dd80470029)))) (q (q (q (w 0x11e24383011662 0x6ee39589f51685 0x18bc26b84d110c1 0x19c437385a7124e) (w 0xad449e8321105a 0x13e4576868486af 0xd24564439596b6 0x1d0c4f983570682)) (q (w 0xdc2b18417072a 0x209c324865911f6 0x2140b181cb1162 0x121c5d784871a26) (w 0x12942dd851886af 0x192449f83011a4e 0x2ebc246826d0006 0x12960b1852b0b0e))) (q (q (w 0x224c011813d1109 0xd5e0b18357094a 0x24f4165849f16ad 0x7ec4b18ca904ba) (w 0x192449f85d7060a 0x14ac2c38b9913e2 0x72c0b183570f3a 0x135c47641fb849e)) (q (w 0xe543a185a70012 0x23ec55086490a66 0x192401b435783f6 0x46c1ab8014893f) (w 0x129637388d30242 0xa430086f700f5 0x51c0a482ed0392 0x1ee180833b1462)))))) (q (q (q (q (q (w 0xcf419a821d14cd 0x3c2fe893d12da 0x8761b1839f0dee 0x135c47685a7172d) (w 0x13fc10e80150026 0x93c0e5816706c6 0xcd637587511a26 0xa045fe8b1f0b91)) (q (w 0x2404374895b12da 0x13261a4835f0dda 0x234c25283570669 0x2141a4835f0dce) (w 0x9dc235814c866b 0x28c43e881df0052 0x58c0e5830100f6 0x135c472402982da))) (q (q (w 0x24044811b029b 0x5141ca87430fa2 0x1dbc47d8aa10c92 0x9dc14f80590ee2) (w 0xa41d681e50932 0x72c19a87c90fa6 0xa60b681fb02c6 0x1ac254803d1389)) (q (w 0x46c386801708c6 0x72402c81450242 0x26cc27287e8866b 0x1b2433b833512ba) (w 0x20ac1908323191a 0x149c0a24335882e 0xd6c37484a512b6 0x11c1a483ad066a)))) (q (q (q (w 0xad40e488210f92 0x327c15882ad0572 0x58c0e580250052 0x2082014c1fb010a) (w 0x125c358404786ee 0xdd43a985170a2a 0x19f219ac41706ee 0xdd626d83578c92)) (q (w 0x16ac19a446b849e 0x1bac37687511202 0x72c012834906be 0xad40b68d13010a) (w 0xcd60b181fb008e 0xa419a83770fa5 0xa60fd857503f6 0xb6180833b0059))) (q (q (w 0x83408a8b211219 0x126447a89950646 0x72401683ad03ca 0x1b1438487810952) (w 0x1d4c5578b650a22 0x22f429780250826 0xbe2016c349105e 0xb439a872b0dde)) (q (w 0xddc042834902c6 0x24da016c1cb03f6 0x192426184d70e86 0x1f84446802d08d6) (w 0x1e02014cd130052 0x9ca016c75f053e 0xddc24c802d00e6 0x72c417888d03c6))))) (q (q (q (q (w 0x7ec2978163049e 0xc5c3ef402d9a26 0x30a435e83210eae 0x72c20b82b507ba) (w 0xbd217cc1fb0aea 0xebc37d8b1512da 0x15d417c8821008e 0x58c12781cb082e)) (q (w 0xeb402c802d03f6 0x47c0de807b028a 0x127a014c1630052 0x20bc44687c10842) (w 0xb668981fb02c6 0x116c1a0854f0c81 0x24f4190876d1496 0x19241ca8743194a))) (q (q (w 0x1edc1bb88fb1542 0x72c15a849f0ed6 0x1ee0fd8029005a 0x58c03d871b1041) (w 0x72c014802d03f6 0x12fc05e8afe8053 0x10dc52781cf17a2 0x7ec297824f0052)) (q (w 0x10dc4668a248053 0x1f0426d8b7a805b 0xeb407780eb02ce 0x20bc016888d0932) (w 0x7ec0b1824f0396 0xb601480c11a26 0x374074821d0029 0x1d0c5508135049e)))) (q (q (q (w 0x12643db40158c92 0x192401b833f002a 0xa406081fb056a 0x28f43d6407b805a) (w 0x1844550801511f2 0x208420b81cb02c6 0xb4014816300f6 0x233439040158396)) (q (w 0x5421b80f101c2 0x1ee200acd130052 0x3cc411889b1006 0xa6297813d01da) (w 0x54419876b093d 0x2202016c1fb02c6 0xeb4307807b8932 0x30401680b301d6))) (q (q (w 0x5404280291066 0x3c668981fb02c6 0xa407889071135 0x5468981fb02c6) (w 0x169c3a687de8053 0x1f52078c05b05ea 0x3c44b684c90db6 0x17c33286490e92)) (q (w 0x1ec17c80c901b2 0xb41bb80b3093e 0x226c4408417056a 0x152c41981e30d72) (w 0x58c12781cb004a 0x344c0fd852f010a 0x13543dc402d802a 0x7ec01b84e10ed6)))))))) (q (q (q (q (q (q (w 0x344c44d81631046 0xa4016813d0c92 0x7ec2978163002a 0xc8412d8422802b) (w 0x1cec36a893b0f6a 0x7942bd8c130e7a 0xc84471402983f6 0x226c15a841701e2)) (q (w 0x20cc2bd81cb0052 0x30b41bb8163091a 0x5424386b903f6 0x3c419d80b28053) (w 0x207444d84171266 0xddc01483ad0602 0x20cc35c8c2d0af6 0x58c00a8487091a))) (q (q (w 0x3c200ac1fb0396 0x24cc3c2833b082e 0x7ec2bd879706ee 0x540b1878d0396) (w 0x176c40c4029875a 0x15ec39b402d802a 0x1e5c1bb81630f1a 0x2d5a03dc01503f6)) (q (w 0xb449e8b4309f2 0x1b9c1bf80151032 0xa43d1829b00f6 0xf64217402d802a) (w 0x17cc2e682bf0c5e 0x14242e782910be2 0x16a03dc6550b16 0xb42d3807b12c6)))) (q (q (q (w 0x93c1d680290f46 0xa600a81cb1032 0x1d2c28184c90f0d 0x45c32480f10cfa) (w 0x105c17c822700be 0x1e1440e87a3056a 0xb4c2108499060a 0x20641bb80230052)) (q (w 0x72c012854b0f2e 0x1e342bd8085049e 0xa60fd8163002a 0x241eb812709e9) (w 0x2d5459784bf0006 0xb9c39182df17a2 0x2b0c30e8621060a 0x4f43cc84370c22))) (q (q (w 0x540b181fb0a5e 0x2d5a016c6490052 0x192449e8743072a 0x1e640168aa117c6) (w 0x54014813d1586 0x7ec29781630c22 0xa60888b04802b 0x11a42f68b510001)) (q (w 0x162c5e38b130ab6 0xdbc390836b0742 0x25dc00a87470e1a 0x29243428b8a805b) (w 0x306c50483ff0802 0x3ec01a85fd086e 0x10ec042802d14ee 0x158414c821e805b))))) (q (q (q (q (w 0x284a03dc5d50c82 0x1ec00440b397b2 0x306c4de83830c2e 0xd42fe843908ce) (w 0xb44bb8a7701f6 0x1c842c589bc806b 0x25dc016803506de 0xb8c301402d8876)) (q (w 0xb40018b2f006b 0x138a03dc6210b0e 0x1ec21b858712ee 0x49e09e8a6c81e3) (w 0x5403d843701e2 0x158203dc58712ee 0x10dc2398b770c72 0x25dc093801481e3))) (q (q (w 0x161c2718587024f 0xb403d80f112ee 0x18bc30b8aa080f7 0x17f422f838b07c2) (w 0xb4001858700f6 0x214059886a80f7 0x255a078c977002a 0x3c421b847316ee)) (q (w 0x3c603d861d005a 0x14ac311803508c1 0x119c1748744806b 0x4d41c0880c826b) (w 0x14ac42580350c02 0xb403d862301e2 0x52c692813480f7 0x4d60598a4881e3)))) (q (q (q (w 0xe7c1ce843901e2 0x2144bb807b005a 0x275c4cf40f1802a 0x2094448889f131e) (w 0x25dc00a8085024e 0xb403d839f071a 0x1184060845f06e2 0x161c01a402d81e2)) (q (w 0x157a016c0f1005a 0x4a40d14035873e 0xeb40168977002a 0x1ee0078672805b) (w 0x2f2078ca6d1121 0x1344078807b086e 0x131c391813d097e 0x2e9a093c977002a))) (q (q (w 0x2e542a1845705c2 0x2f842c3852b0c4e 0xb45508d13024e 0x33c28f402d875a) (w 0x227c0008826824f 0x83420785248297 0x4bc52b87c5133e 0x1c4c34b86bd0dfe)) (q (w 0x1a41bb80250e2e 0x1a45104163856a 0x83421841a3802a 0x1f144cf840f0456) (w 0x158c012854b0346 0x21415a806906ee 0x25dc2c384690296 0x1a140a741a3802a)))))) (q (q (q (q (q (w 0x11e423a860116fe 0x9cc281800301ea 0x21407f81090fae 0x58c0d1414f802a) (w 0x229c09387bb029e 0x7c2a580011106 0x161c234814b0ac6 0x53e00a8977010a)) (q (w 0x1eb4640833b1279 0x192454f8743072a 0x20bc02384171542 0x52c0a788251042) (w 0x25dc00a802d08d2 0x21409a8587075a 0x161c1d68977002a 0x19a4215867c826b))) (q (q (w 0x19443a184ef0ca2 0x2d2c25e807a829f 0x8b43f041a3899a 0x68c29081830816) (w 0x22c41bb81270f82 0x1d0c277814f111a 0x161c2b1801f010a 0x53e328801500d2)) (q (w 0x1ea0c1c8091125 0x73404e407b8026 0x29cc0e2807a813b 0x60a04ec1cd013a) (w 0x1ae42c38015029e 0x24d20a7c135005a 0x20842c38827008e 0xb41d68977029e)))) (q (q (q (w 0x4240e387c8838b 0x1a3c498812d0ee6 0x2140948a2d038a 0x540a78821026a) (w 0x71e1d68977005a 0x7043b987ab0f91 0x158c04281c7039a 0x11c4178015026a)) (q (w 0x161c0a78827005a 0x7120e3c3ad12ee 0x2e8437d8bed0182 0x20bc00a81350ac6) (w 0x53c413802d008e 0x71c1d689770b0e 0x103c1f983a6808f 0x2720e3c74d0df6))) (q (q (w 0x11c3b98657099e 0xeb44bb814f026a 0x195c2788776808f 0x3fc08482470f92) (w 0x28b40e2868f025a 0x21400f8129008e 0xb400a8821026a 0xeb44bb8587029e)) (q (w 0xeb44bb814f1426 0xb668988fb010a 0x8e2023c1090261 0x18da04ec5870a56) (w 0x25ac2dd84cb05ca 0x18cc25d8442826b 0xe243a282e105ca 0x2ac40058003026a))))) (q (q (q (w 0x155417f85870a56 0x5409484910c32 0x12444d883ad005a 0x161c01680150252) (w 0x53e1ef88ec826b 0x2e542a181fd0712 0x7162c3852b075a 0x7142d385ef0bc5)) (q (w 0x160415a81e70e9e 0xce4412870f114e 0xeb400a81350906 0xbd437d4135805a) (w 0x49c3dd833b06ee 0x227c4418015104a 0xeb40168483026a 0x4340308224838b))) (q (q (w 0x1c5c0b186bd0206 0x18615a8575004a 0x83411882f50d69 0x1f141f580610862) (w 0x1eec19d81c5133e 0x20940348127056a 0x11a41d680250a96 0x54042888306ee)) (q (w 0x120c44f88a70aea 0xeb44898135005a 0x202c2ed8c3880c3 0x209409387bb0086) (w 0x18440e865505fe 0x4d444f8883075a 0x10e00a802d0906 0x6190d6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(2,8338914727845095178373),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,16711999512),(14,1589821251701121029),(15,1966243),(16,17614238568165740544017971682778382365),(17,712789),(18,67),(19,7969822190145161576581),(20,963857185367072791),(22,136904701575220),(26,8781695141207319298183),(27,1153058408301273140),(29,10847144912193109417993),(32,153934245339143),(33,9187518998433007140916),(35,1261038134314082312),(38,113260906135695),(39,15436669071),(41,999917878962176135),(42,1121528813870424278),(43,36890438091371539232572340068531896455),(45,16712040636),(48,9187519003380809465908),(61,131956026753228),(62,1207024624592855044),(63,247718872306884616),(66,16711999542),(70,527424421231330254857652379796),(75,16174669983),(76,6862963503626974257287),(78,1121523316177871012),(83,3579051186506629881881),(84,62870599741582824055120008),(87,454910295165706265),(89,68916667739741308687147033),(91,972894631594926228),(92,126458937974886),(93,74958714018894321384390718),(94,1040450275608510671),(95,968376734893375635),(105,14942245541958624911366),(109,34156213174255431426113604),(114,1080981019094589574),(120,68917036823248722171969561),(126,1062966621726064797),(130,11400574282943886073892),(131,871594416375427377095166386201),(133,3579060207450451075097),(135,45036656213202498767495176),(139,15089819494550180372486),(140,544744700268217803742154727478),(149,1085485719844307103),(154,9187519006129588535348),(156,101716101103669),(158,125358621130839),(159,436899743067701265),(165,68917036674622783079759897),(166,539803820480350808250998997132),(167,136905037029573),(168,61149538698094955804161949145833709577),(173,72543150154257864512987270),(174,175926021529617),(176,2150158271677700482952799449350159),(178,8486204891529061244949),(179,594281042514392541241344729220),(180,4503234731298638596562915014361230),(184,123709488275606),(187,933473892937211103989964414984),(188,3726625141846561726484),(192,990910129817165977),(193,8412679184485817065497),(194,196269604249620),(195,56825896815999337094086789),(197,41210530509533317509903960959219826808),(202,10330604557878645956628),(204,77379554490087315441574048),(209,1080987620459790493),(210,67405731857672160349945996),(212,8523206493555462152217),(214,1040433780048076967),(221,15348812598140216287324),(227,15348200035464847679556),(232,1085494519159038164),(233,534855084593248318369779728436),(234,123709488275604),(235,15504023715),(236,9445746396066402181280),(237,1013428127954141332),(238,122603667595361),(240,11363433064927097757716),(244,1387164214124249093),(245,10773132750418941878276),(246,762659319474357770417001037864),(255,810742502202318980),(256,1531279404347858969),(257,1026915284316102788),(258,38552236797052796731534861818641326246),(261,3300664114626740771555920539435111211285495812),(265,252559716987521837668862312452),(266,66528037576796),(271,95668787273862),(272,126455716831366),(276,31433842382078812268707848),(277,31433842382079911780335624),(289,4462657532085520261415322724122737),(292,53198639737299335484866695),(293,32038784983802034472189980),(294,34156139364759488915292245),(295,1335320),(297,1013428127954018461),(299,4169401060401426366472),(300,3006815),(302,102266259734690),(304,1441321209106374676),(307,16175055038),(309,111225344864159680141066285),(310,75264192600716640456605830),(311,105016045478050),(313,8523368657781697798276),(314,102266662445202),(315,279805884528780543951089467400),(316,8191345248066774179987),(317,968389381894430870),(318,9187509995080298963106),(323,10551960975468025602070),(327,207993875794555023565875363844),(330,132506655138011),(331,4706091024656509155776789665300616),(334,136905372770492),(335,257520847131480663132284821521),(337,131402243891334),(340,14906410421715883859997),(343,175924880678941),(347,61151141169391593414703951045070233617),(354,136905372770520),(356,1657456611449176161),(359,1040457422098358419),(360,126457663250566),(365,15973753047),(378,1878137946428317764),(381,279793189258058012312113192982),(388,136351858229289),(390,56823682954475922499551280),(398,1607818055877165076),(399,6678505075586893078685),(406,8523364151436311257238),(422,111234162759112634930044976),(427,136904097628322),(430,4169432572404678443025),(433,120411020517526),(434,32039855016569794759639046),(436,887298196832829572),(437,896305396087570564),(438,35893435875760034625076810092987433105),(439,124804368744580),(441,186923486978125),(442,136903962935391),(445,1878056576125411405),(446,9187478468785342161058),(451,125358554316997),(455,1013431976379195590),(456,12101532543344930578500),(457,136354877866039),(459,12027736550504854511622),(465,136905372786878),(468,3579082725447514112020),(470,1474612),(473,8302007728900404772999),(475,13577312605488242360361),(476,15053020595190753755202),(478,923326993851793540),(480,932334193106534532),(482,1261038133911388179),(483,986377388634980484),(484,571996610391591629346705784967),(486,1477237858623922246),(487,1639370194458124332),(497,1121523316177870989),(503,16174981325),(505,13577312604388730724423),(507,995412079707136084),(508,8486502193434690511054),(509,140751918473423),(513,12544240884268099084317),(515,1787965337627672585),(521,193520556744781),(526,508960090381336593),(527,841864514611965013709382451285),(529,16175038652),(531,534855084482189503725503324185),(537,131956429430928),(538,131956831289431),(544,136355549347945),(548,102767254987942251570364501),(551,1391662868097171476),(558,2292169806060729590862042806558728),(561,8117414155484079988869),(566,34156213174255431157792848),(567,14499438108649850052614),(588,454910295165706260),(591,136903694426164),(592,117110337872029),(593,1121522216397873300),(602,262463237929012188375112933380),(610,77380144799408472895103136),(622,132506655170724),(628,70126220951341723301511302),(629,1013432526067826774),(634,972895731106570390),(637,9150589481488032718968),(642,932349587209052310),(643,1008928926440464542),(647,544992736026787920),(649,1932097572764876880),(653,6789117975588439728263),(654,968391031027835037),(657,7895661374394757095449),(658,2069018730951779147328130038013958),(662,126453636186244),(664,175925551824927),(666,102767402575407293557022740),(667,8744698052668835012676),(672,71335183677961896652873934),(674,4868352778273971378819967776604294),(680,1035947775090065607),(681,131407277514886),(683,15033172055),(690,1080990369507369166),(692,13134545706772720951337),(695,196270409351209),(697,126454038192152),(699,8412152194057900466201),(717,435607954930828453738943761955108021223430),(718,4021840609816753848364),(720,1878047777884643353),(721,262463237744567271133242507268),(722,12101532530699741241369),(725,1657456611449176112),(726,131404324577447),(727,1639370194458083372),(729,77380144857964065217847501),(736,126456656355462),(739,111225344837137533896097839),(740,1648378493358686254),(749,16174997711),(750,12081062043),(754,4169459615996366520368),(755,9187519006122944765993),(757,812187197062890234389511913540),(778,508939745993367572),(781,16175128766),(812,136903627571353),(814,1769950938648330244),(815,14942159953224739758086),(816,1044961022799356068),(817,1751958533056086060),(818,1823994134176776196),(819,1842008532686258180),(820,136904298946775),(821,3984965149813216165956),(822,1769972931565568044),(823,4169401048307872350216),(829,3579091732646768836616),(830,140752388325538),(831,3350799),(832,3514641),(833,13892968607),(835,12101532540045589946385),(836,435607954930828453738943761955108021264390),(837,140752857964701),(840,3449113),(842,3514649),(843,3547417),(845,3318043),(846,3394471154679204233236),(847,3514653),(848,3547421),(849,3383583),(850,65287897924442826694860933),(851,3547423),(853,1040457422433755271),(854,3350821),(856,262471399174598936929398964252),(857,111234162457371459896221713),(859,8080529676185585819798),(860,16711999575),(861,71334445664062866655125668),(862,3547433),(863,14499618272979467206722),(864,14794766178158820032578),(865,1783483730447679532),(866,14942340130748496445506),(867,1819512527466643500),(869,8523364128893101547655),(870,1603340298196131925),(871,4169432573504190054417),(874,3547445),(875,14352044305545041469484),(876,3547447),(877,140752991936671),(879,7637744768020833730696),(880,175929444237353),(881,1121528813870424277),(887,3547457),(888,1080986520544739358),(890,3579091732647842619414),(892,1441214006856769553),(894,12138466566639385706544),(896,3514697),(898,508967237542461481),(899,3318109),(900,14610298737421724516418),(901,3318111),(903,1121528813870424276),(904,229254349103124),(906,1153053461438775470),(908,2150098843603716459575852614696964),(910,262463237744553761983627837444),(911,1076479072627450006),(912,131951194325124),(913,1026939476591943827),(914,933473892937211103989964546073),(915,8523409190731657134287),(916,80273342496822),(920,66528037576798),(921,75264524615086170844102863),(923,1878060425221546052),(924,3481957),(928,32946918338680239438708780),(929,140752992264399),(930,1121523316177797284),(936,3481969),(937,193520556695583),(940,120410818732189),(942,24764162152),(947,887271256247050257),(948,13577312605487772336169),(951,725163654659670032),(956,1261038133911388167),(964,132506051117218),(965,122406174444903459155132420),(967,1589824000480419869),(969,16175112412),(970,279256165802811417),(976,860284847150874779),(980,1035946675980648595),(983,66498779337617298539855896),(985,1044962122311327951),(986,1387164214594281513),(995,959370086870974611),(997,127008962355369),(999,136905372795064),(1007,13577312604388730732585),(1010,153933305790469),(1011,1153053461439013079),(1012,123314344747336099095494722),(1013,25233924137),(1014,382840056744116253),(1016,16711909564),(1017,7896017197252722999317),(1018,1117012568181407864),(1019,1013431426556215382),(1020,14647012049144898576388),(1021,15101255870),(1023,923341288442667156),(1024,544974042382540825),(1026,136355548889175),(1027,1153058408234393753),(1029,140752186679453),(1030,72241841135666774467297415),(1031,17181671597),(1032,1121528263912947884),(1033,1080963426908545158),(1034,8560320698774942154901),(1038,136905372786872),(1039,1153053461304803532),(1046,1441214007326769193),(1050,136353804877944),(1051,633897844408075211112978227410),(1052,125358687682615),(1053,508960090381336636),(1054,69217939977471082215030897),(1055,123709823836322),(1056,1121517267924459716),(1057,16711442534),(1058,15571148963),(1059,1040457422299537541),(1060,126457663250599),(1068,1441214007326769197),(1073,1117015317564457080),(1074,66527433310268),(1075,999917878962077875),(1076,9445818463007362384041),(1078,140752388047006),(1079,16175079631),(1080,1080989263015518262),(1081,16711909437),(1082,981901280825409620),(1083,125352446599222),(1084,69823657410009289765077124),(1085,9150296695275450998807),(1087,1116972980930379896),(1093,111225344864159682288812109),(1098,72543851184606651088052358),(1100,15090697706923750776857),(1105,8486204919017993052181),(1106,4103490942106211058262652449132422841909133342),(1111,569517707998579912017085382804),(1114,1842034377115516977),(1115,21476401212),(1119,131956831748201),(1121,13577312602189103489072),(1123,175925887426591),(1124,67103352950414751847989380),(1125,9150648027178038960181),(1126,8523368657784918974599),(1127,3394583752915957235732),(1128,12544812889803783315510),(1129,3416421),(1130,153933305790481),(1131,3726679203736405581904),(1132,1387155418501259289),(1133,972895731106570438),(1134,3383607),(1135,80273342496871),(1136,9445818447060484243615),(1137,454896551270416425),(1139,118211795476633),(1140,169328347684889),(1141,968391031027835033),(1142,16712040668),(1143,136904298897596),(1144,16174776493),(1145,1067469667436363860),(1146,34088887427108),(1147,262472003637517751443241058334),(1148,833250051756556328),(1149,16712007896),(1150,3416405),(1151,3579091739247865626644),(1152,3514721),(1153,2892097),(1154,176478126587984),(1156,968389374981496855),(1157,1335417),(1158,279253416688271382),(1159,67101249760377172994998414),(1160,911230261322650705346928705584),(1161,136904701288617),(1162,262470492037476332793191841836),(1163,101167217746067),(1164,1884247),(1165,228704928890960),(1166,140752253788317),(1167,21476401200),(1168,65287861030954679141466247),(1169,75264155657682846802526365),(1170,1603336998385786921),(1171,3416373),(1172,1153054009516851357),(1173,270245116378267668),(1176,153933305774097),(1177,508962289740324893),(1179,1080983771162443888),(1180,3579082728199984545812),(1181,3514709),(1182,16711786684),(1183,16712007864),(1184,1153058409375244457),(1185,6383334645262242160775),(1186,954862087518232597),(1187,11843278096073809510436),(1188,860291444757594268),(1189,1013428677844287623),(1190,1121520566727794875),(1191,4169419057209629024276),(1192,176475643224084),(1193,247727118644125716),(1194,1121498015665127448),(1196,10201538584),(1197,3449161),(1199,990910679572783251),(1200,3837283092686849622024),(1201,103915996954786),(1202,1121528813736173783),(1204,120410952949917),(1205,1044961022799618212),(1206,103915527094429),(1207,136904298897592),(1208,7859209291242790887558),(1209,89464348029142593159110694),(1210,80273342496889),(1212,1878056575655387177),(1213,15436791929),(1214,111225344837124888237309997),(1215,34088887427092),(1216,193521630584924),(1217,1010191112170186327141122588703),(1219,131956831289399),(1222,66497340275412816878534801),(1224,1153058409375604949),(1226,14647097636781151133702),(1230,153934379556884),(1232,8191196629828961018006),(1233,124259512541362),(1235,125350030385206),(1237,3579051193653321211926),(1239,1387155418031357977),(1240,136904768757944),(1244,508960090381525012),(1247,851279847053607069),(1248,17181565118),(1249,34156139369260889183748144),(1250,4169419077553211744326),(1252,14363033654),(1253,186923755413524),(1254,3579051200253008257044),(1255,4169401060405453291540),(1256,2531609),(1258,279805884676431075328563642404),(1260,140749636509869),(1261,4169401048307872243732),(1263,18858098736),(1265,3579082725447514095624),(1266,1445708812404367385),(1269,154487558414356),(1270,414377896640151560),(1271,15436906723),(1272,136904701681871),(1273,1026940575633997924),(1276,2629913),(1278,279249566853939220),(1279,1040455223745986719),(1280,860234262098911257),(1282,702614874425565238),(1283,86867257270295),(1285,122414069709916001290829830),(1286,16107044951),(1287,3579082728199984422941),(1290,8560320698775009263749),(1291,270242368672964630),(1292,117661971939383),(1293,1261037034399662085),(1294,10920927384338228887560),(1295,9187528014426543653016),(1299,4807475835576752512526777442271378),(1300,1004420928631373854),(1301,4868332964280174423327107244474504),(1303,436899746759032880),(1304,828761848245624985),(1306,594278926303732231058777817224),(1307,136904768675993),(1308,9445773414362074308765),(1309,16712057054),(1311,1080994217999245484),(1312,14363033684),(1313,1121523865061073049),(1316,123159664394295),(1318,2287643984011888607252),(1320,9445818464106941358256),(1321,71335183677961894102401192),(1322,4169180355983011160084),(1325,702645110458204181),(1326,1153058408905760952),(1327,14647012062339038109700),(1328,1153058408905744568),(1329,1044962122512515238),(1330,1121523316177813670),(1332,17181548732),(1334,68916667739741308687400985),(1335,7047444454062500708488),(1336,77380144799408473029337248),(1340,15503990991),(1341,140753663467708),(1342,616564265785070718620582330505),(1343,274854728760860953956114251806),(1344,1022420481855627428),(1345,12101951378660031537177),(1347,1022418282630906004),(1350,14906410425567597223965),(1351,1013428677710069908),(1354,66527433310256),(1355,1062970470016762013),(1357,12544240884268098887705),(1358,12101573076292473487368),(1360,16711876792),(1362,3579051193653321211912),(1363,9445764413761164427423),(1365,1153058408234655928),(1366,123314603042287727034376258),(1367,1585320401255964703),(1369,968373436358566035),(1370,212945636025492529259076435972),(1371,3800308532600855928854),(1372,16108011632),(1375,33551602663459632861003820),(1376,1153053461439037646),(1377,977398225181523992),(1378,1531277205727518788),(1379,140751918317727),(1382,1080994217999442092),(1384,3394583745769534332948),(1385,126458199195703),(1386,169876224393236),(1387,13023838211936606199833),(1388,66527433293872),(1389,120410953269398),(1391,111230620984250483098845264),(1393,1585329197751640141),(1396,153934379556886),(1397,15975303740284385574934),(1399,4462662491399397460933783316537352),(1400,66528037576771),(1401,1085495069048881318),(1403,229254953140309),(1404,544992736295223381),(1405,13614206090334710210577),(1406,16175186142),(1408,140753663484126),(1409,136903627620511),(1411,990910129817288852),(1413,17614157431096058850378155918396276740),(1415,122609975345182),(1416,54710129053215347442876561),(1423,12987985065750416711748),(1424,1819512527466668073),(1425,14362288214),(1426,16174719149),(1427,981902380337037398),(1428,999917329072046230),(1429,13577312604388730732561),(1430,1117014217448464504),(1433,1121528813937418453),(1434,25233924209),(1435,131956697145449),(1437,67103352950441140932509842),(1440,130307430326404),(1441,136905372786910),(1442,68916815471344631917691028),(1443,126458064961591),(1444,1153043561941581983),(1446,12913148744694349021214),(1447,16711925950),(1450,1121517267924459668),(1452,1585320400517718047),(1454,1396146123605008409),(1456,1153058408234418329),(1458,193520556818449),(1462,8191322758109539254407),(1463,140753663467740),(1468,1753209),(1470,77380107928423477990899868),(1471,127008492609695),(1472,202866405638224),(1473,34156213156237184021954608),(1474,136353804124215),(1475,125908846870701),(1477,9187550532977523703905),(1478,3579091732647842619412),(1480,136905372770488),(1481,55616491367525793297211525),(1482,1121526065091354820),(1484,1121527164602982497),(1485,1153058409308528824),(1486,8265136760400524206236),(1487,16175112380),(1489,1531279404817883156),(1490,13134590746619634556964),(1491,127008962658482),(1492,29139004497942),(1493,990910679573217413),(1494,12544222866020157857817),(1497,136904768397481),(1499,972894631594533017),(1503,8449455562006065258644),(1504,130870057134768111030018056),(1508,169330495365149),(1509,1153042463705120930),(1510,66528037273641),(1511,129756667805853),(1513,118211795460249),(1514,15680241429891131383856),(1515,72544035679055238495723670),(1516,8412530502474114867225),(1518,126457864577158),(1521,136904768676053),(1522,2031830),(1523,8191327264457945768071),(1527,9445746396616225120464),(1529,8523395679382683246727),(1531,136904298913976),(1532,136904768757975),(1533,1085495068914892964),(1534,4169459613798484131888),(1535,77380144857966262831538351),(1538,1040457421158686884),(1539,229254953082900),(1542,6641530511650326749316),(1543,1121520016770375833),(1550,136905372786914),(1551,131957302001805),(1552,12986944727638283509791),(1553,6490650879657268016648745268994077),(1554,4169401061502011777044),(1555,123709488275652),(1557,8486511133003174191143),(1559,1157562007659872340),(1560,9150292209824074612856),(1561,382840057213919257),(1562,55616823422433217687486599),(1563,13577312605488242499632),(1565,131956831232041),(1567,193520556679197),(1569,9445818460808205172912),(1571,954848886466486293),(1572,1026937825176846493),(1574,549710667369995814319500083332),(1575,103915929854108),(1576,8560329705974398263431),(1577,13577871053491303743529),(1578,8117526774614708363397),(1579,15100977309),(1580,3726481016211514793992),(1583,1071984270166999175),(1585,1387137825308483604),(1586,123709488275589),(1587,1842030525804879918),(1588,508960090515537961),(1589,13134550210373489172521),(1590,21476401329),(1591,59847953106111429574983815),(1592,1441203012210237461),(1594,1819512527802261548),(1595,119860593524790),(1596,1035947774888738918),(1597,8412706189046050955417),(1598,1477237858758156356),(1599,9445732866023784480916),(1600,981897982156013608),(1601,8892330563603707216031),(1602,105014904504479),(1603,1153043562545701022),(1605,59243416400319521383055493),(1606,1819512527668027438),(1607,810733705034899477),(1608,8412399899736201928725),(1609,8265136753802917159008),(1610,52896740328292604724740232),(1611,53199193144132843315757192),(1616,2150158270771006118244577152696351),(1619,9445777926762090168493),(1621,6678405983748827086872),(1624,120960037912749),(1625,13135149190774270754852),(1628,75264155684703894810968198),(1629,9150287705672744869909),(1630,1121522215793655977),(1632,5829873772402676318229),(1633,124809201172684),(1635,1067465824112328866),(1638,614065413200864267834006642710),(1641,508940844431228945),(1642,2031703),(1645,15435751478),(1648,122059683774639),(1649,14906356378520221237268),(1651,14906410425567597264951),(1652,8265145769249046364316),(1653,136905372786917),(1655,16643981399),(1656,1603340847951945813),(1659,14905446626656480796713),(1661,1153038614273474717),(1663,126454038454296),(1664,229253879078941),(1668,175929444253713),(1669,837766848812695697),(1670,508960090515554321),(1672,1117016417478754424),(1674,1117024664285020265),(1675,14906410425567597281333),(1677,70126220951326327857029282),(1679,2213847999418284015624),(1680,1117014217918627960),(1682,1031444175731146949),(1683,574473397570472581673432449156),(1685,62870046294216368882516103),(1686,810742502202318983),(1687,136905372590239),(1691,279256165802967060),(1692,10920940892388331929607),(1693,74959046177398833338679416),(1699,53171412006152339592386521243599675438),(1701,1116971880478351369),(1703,85766001049653),(1704,12819210398),(1707,122105972370582123019894830),(1708,175926021627933),(1715,131949516365878),(1717,435607954930828453738943761955108021256198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751764 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208c2c782ff1361 0xeb400a86b90a46 0x4d404280611072 0x2140218a190086) (w 0x21423f8a488087 0x10e01680430912 0xcec405893d1901 0xeb441186490e86)) (q (w 0x24f4405893680c3 0x26fc2f381278c92 0x45cc89f10bae 0x1ae402183ad00c2) (w 0xe8c2a58843002a 0xdbc10d8034826b 0xeb201ac58f1716 0x4d609a858f1766))) (q (q (w 0x3d407180350921 0xeb400a812901f2 0xd60218509005a 0x17fc01a833b05d9) (w 0xbfc4a0863b1716 0x4d402183ad0b1e 0x11a40008060806b 0xb41d681290922)) (q (w 0x5401a80430a12 0x38c23f80b281c7 0xb41d68b990167 0x21400a80350086) (w 0x1d64046807a81c7 0xb2046c01f190a 0x5401a80430166 0x63a0b1c3ad010a)))) (q (q (q (w 0x2e9c406845307c6 0x2341a982cb0636 0xb423f80f904da 0xeb415089bf006a) (w 0x17540b1852b003e 0x49a046c0e3026a 0xd41a080610e0a 0x7c15089bf0b86)) (q (w 0xeb407181350baa 0x4a4046849108d2 0x10c284802d002a 0x1842c380b280c3) (w 0xd4021802d075a 0x2432030c085002a 0x81c5288109054e 0x140c5798c810f92))) (q (q (w 0x3c423884f909fe 0x142401683ad0c1e 0x5401a81350682 0x33ac327858b010a) (w 0x1840218b430b96 0x10c1d68ceb17b2 0xd60308085002a 0x208c2f380551135)) (q (w 0xeb400a86b914da 0xb844d140558086 0x16ec4f8893f00f6 0x2a941b88745172a) (w 0xd4387888d0f82 0x14ac034802d08fe 0x11a400085e70b0e 0x10c1d6801500aa))))) (q (q (q (q (w 0x2a6c47e81ba8003 0x14241d68ceb0296 0x1eb42588469002a 0x44108043006a) (w 0x186016805508fe 0x11440a5837102a1 0x23f43a881331746 0x1cd4395872f0d2e)) (q (w 0x18441784171302 0x12c42348509075a 0xd43d680cf0086 0x11fc0008821002a) (w 0xeb4489802d00aa 0xb637788b68003 0x24f4319849d00f5 0x1469340358c92))) (q (q (w 0x10e1948794800b 0x156141828d17f9 0x224424482011101 0x416981a91126) (w 0x18647e80150252 0x26045938d2f1135 0x23625484bf09a2 0x2f2c1d18ce71135)) (q (w 0x24043738a0b011a 0x1b6c36989270d2a 0x40c086802905b2 0x1fcc3dc8ba90652) (w 0x225c3fe8085004a 0x6a424488910c92 0x54094800105a6 0xc141ff8204811b)))) (q (q (q (w 0xa642c5881d15e6 0x141c320881f0526 0x33ec33e880f0bae 0x12240468a3909aa) (w 0x416981a90ffa 0x23632480150252 0x1a3c4ff80290259 0x142453c80610fee)) (q (w 0x234440849101aa 0xb4c0d487fd010a 0x18600a81290002 0x23b433e85bb09d5) (w 0xb4c0d486570ffa 0x5409484910002 0x29e43fb408d80c2 0xb4c0d48491011a))) (q (q (w 0x23600a81290002 0x299411a8d2d043d 0x10042ec8b9b0167 0x1d1459385bd0c4e) (w 0x116425f84d1172a 0x23424488911732 0x4a400082d30352 0x2ca071c061002a)) (q (w 0x416984010bb2 0xc42384e88167 0xc5440640f18a56 0x23b433e80350b76) (w 0x161c2958ca704ba 0x4d621c8ba6824f 0x4d42a085bb164d 0x2c093825504ea)))))) (q (q (q (q (q (w 0x3c40ff82351972 0x1ff45cd8ca70166 0x4a400082d30352 0x19242c3852b002a) (w 0x122444886e31732 0xb4c0d4808d00c2 0x38c00a81290002 0x3c64f880608167)) (q (w 0xb4c0d485e71045 0x49e00a81290002 0xa5a01ac3150069 0x49c01a81ad14fa) (w 0x2c9c09a85dd094e 0x1d14330845501e2 0x226c07180b3013a 0x23424488910dc6))) (q (q (w 0x1ff4030852b0b0e 0x4a400082d30352 0x135c03d4035802a 0x1f2c68d40618986) (w 0x2360eb85870a56 0x2ce01a847f0e1d 0x2e52002c00500f5 0x23400285bb029e)) (q (w 0xd423f800105a6 0x1605985870a56 0x294c2dd894d00f5 0x161c295800105a6) (w 0x14ac4a6408d84a2 0xb3a071c035000a 0x2e540fb8369087e 0x38c03d85bb013a)))) (q (q (q (w 0xd4002808d0d56 0x164f880b303ae 0x18c50d89d103d1 0x18cc64987ba811b) (w 0x19241908329127a 0x14241889f02f2 0x35401a86490e86 0x1e9a04ec001002a)) (q (w 0x19f428187c91246 0x4245d68ba30952 0x1a3c369812d1276 0x210c01a85a111b2) (w 0x27406a86490a96 0x540428001015e 0x330c60e40b386ee 0x1d0c3d387e10986))) (q (q (w 0x1f02071c0350c92 0x38c2818b4300c2 0x23f4084872b1302 0x18cc2548ba3119e) (w 0x2cc1908329127a 0xd43248743010a 0x274000801501aa 0x42456a40b386ee)) (q (w 0x140c19087d911b2 0x38e06a867d0c66 0x22c441382c710d1 0x4cc4c0877d00d2) (w 0x1b4c34a89011262 0x354190862d11b2 0xd0402140f18952 0x130c27c87bd169e))))) (q (q (q (q (w 0x38c078893d13e6 0x214000809d0166 0x152c4218005002a 0x1601a86490e86) (w 0x24045a189811119 0xb6408486d31452 0x25143db83291752 0x21416984a907ee)) (q (w 0x220c3248743002a 0xd423f80050906 0x248c41040438002 0x2ea444687b718d2) (w 0xc8443a81090b6e 0x18cc26d84f91452 0x220c02188ed0cfa 0x210c3248743000a))) (q (q (w 0x152c01a848308fe 0x1600a80850002 0x188201ac0d10119 0x54094861d143e) (w 0x1924002800105a6 0x16191897e8003 0x5625f84d100f5 0x213a021c0410425)) (q (w 0x18343c840859232 0x1944321408d8f3e 0xbfc1d6409d89de 0x38e1a186d68167) (w 0x3c6000860d1051 0x49e00a8d251081 0x13fc46d84010c7d 0x52e12983ac826b)))) (q (q (q (w 0x3c607886091061 0x1cca07cc0f90759 0x2ffc320414f89da 0x140c5a441518ba6) (w 0x3c6078881a82c7 0xeb20bcc4170a25 0xdb445740eb81d6 0xf0c27c83f88353)) (q (w 0x6ee16683ac835b 0x7160be826f0365 0xeb20e5cc570759 0x7e41d641cd866e) (w 0x75e0f783ac839f 0xeb20f1c2d304e9 0xbac1d641e78602 0x7e617783ac83df))) (q (q (w 0xeb20fdc2ed0759 0xbc41d640f381e6 0x80617983ac83ff 0xeb207ac0f50759) (w 0x39c1d640df81be 0x3be07783ac81cf 0xeb2102c2e70759 0xbf41d640fb81f6)) (q (w 0x7ce0f983ac840f 0xeb2106c2cb0759 0xccc1d6421d8662 0x7d60fa83ac844b) (w 0xc1a0fec1fd0759 0xb941d6422785a6 0x8c619d83ac845b 0x177211ac91d0759))))))) (q (q (q (q (q (q (w 0x290c1d6423985a6 0x94e47583ac848f 0xeb212dc9d90759 0x2a041d6426d92c6) (w 0xa0e54383ac84eb 0xeb2146cab30759 0x4ac1d64291964a 0xa4e39183ac8257)) (q (w 0xeb214bc5ad0759 0x201c1d6429b977e 0x6060c083ac857f 0xeb2163cb110759) (w 0x31541d642cb92e2 0xb3e1698c4e859b 0xeb216ccc870759 0xb4c64742df9906))) (q (q (w 0xb8e65583ac85c3 0xeb2172c31f0759 0x31fc1d642e798f6 0xbae51883ac85d3) (w 0xeb2176c4a10759 0x9f41d642ef954e 0xbc648b83ac84fb 0x2522179c2d316f9)) (q (w 0x31241d642f985a6 0xbfe1698c0c85fb 0xeb2180c5450759 0x20f41d643059026) (w 0xc5e28e83ac860f 0xeb2169c2d311a1 0x303c1d6431b8f8e 0x223c0008886863f)))) (q (q (q (w 0xcce0748c8a8663 0xcd626084d300f5 0x2ada19bc00115a5 0x8343014339856a) (w 0xcfe306885a8677 0x7fa1b4c60d10b9 0x232210ec20d043a 0x319454780b500a6)) (q (w 0x11f40b884ef086e 0x131c2ed8834816b 0x13e431f437f9a22 0x66627781988713) (w 0x37607480dd0779 0x22741c5c337109d 0xe7615c8bfc872b 0xe86320826f0be5))) (q (q (w 0x7ea01bc64f006d 0xe521d1c23101d6 0xaac2e343ad96f2 0x8625680208557) (w 0x21521ebc6051141 0xa442743dd8c0a 0x18344504029940e 0xfae303884e87c7)) (q (w 0x199a1fcc7410bd1 0x3fc59443ff807a 0x11941b88c7c8803 0x49e09a8126881f) (w 0x108604080f50321 0x57e21e815f094d 0x50a215c0d50a69 0x1582217c06d0242))))) (q (q (q (q (w 0x1bcc2f544318532 0x10ee1a082668873 0x25b221ec9950895 0x1afc21c443f82a2) (w 0x31f45b2806a8873 0x265432e87090cea 0x301c06a806b8192 0x16a447e8575158a)) (q (w 0x15d420b83a7007a 0x7a606c81e88887 0x12bc1d3803d00d5 0x1ae20b8ac5153a) (w 0xbd617a84a91235 0x25c0b1896d11e1 0x112e0608938812f 0x1f9c5608b9d06ad))) (q (q (w 0x273a229c0010c92 0x160c69c44558962 0x1fd40008c7888af 0x311c170879688b3) (w 0x116e36688ac85c3 0x11ae09687370d1d 0x612238c60d0661 0x40c5054185819e)) (q (w 0x183c19b8be488e7 0x1c541678632866f 0x11e62ed8b84859f 0x21b44f783191345) (w 0x33a413381631602 0x2cb469087f5106a 0x189c40b837f08f2 0xc662dc85b107ca)))) (q (q (q (w 0x18ca1bfcc5101e1 0x21fa1f2c631159a 0x284078807500de 0x33c223cc2a7056a) (w 0x641ff44898ace 0x1aa200cc3af074e 0x281442643af81c6 0x1246304884c87ff)) (q (w 0x8b614e822d1721 0xf0e1dd83c309b1 0x4cc2a68bd50d25 0x15b403489db14aa) (w 0xdc4227449d856a 0x11b2227c54911b2 0x106c59544a18b4e 0x11602283aa8837))) (q (q (w 0x3c21d5c0951929 0x17fc0fd4245848a 0x7d60fa80f0894b 0x2f5a25ec60103f5) (w 0x6ec0fc44c196fe 0x29bc12e41f981be 0x46c090887e898f 0x12c25e84768993)) (q (w 0x18c2025c1210292 0x52632584230632 0x5e4376431990ba 0x136c28187e30a62) (w 0x23e446282b510ba 0xe4a0bcc3950096 0x93c18c817902ce 0xe5442e80030252)))))) (q (q (q (q (q (w 0x2dc431847482f3 0x21e41c94477886e 0x4a412784ef097b 0x133642e81210006) (w 0x12f609080030979 0x80c0c7821d02d5 0x218c2dd85bf07ce 0x1f0c31a84bd0a06)) (q (w 0x22a40bc84a90962 0x217423b888f099a 0x93c1b1804b040e 0x484001800b0252) (w 0x2414298416b872a 0x52446282b5082e 0x140c3f184db10ba 0x18d44698cb282f3))) (q (q (w 0x145446b872b0952 0xddc4628d15082e 0x21740ef81491166 0x3c447c829b0402) (w 0x22ca0a4c4db02f2 0x80e14d817995ee 0xc3210ec3691175 0x11040dc82b50682)) (q (w 0x93e163809301e2 0x343425584af14fd 0x1d52163c39d083a 0x170c04f83b70d02) (w 0xd040dc8647011e 0x3c42208067058e 0x30d2033c2b9082e 0x93c3c18067040e)))) (q (q (q (w 0x105c09088c1004a 0x223c0a48319118a 0x5ac24288a90902 0x22ca033c7e3072a) (w 0x1d4445f80f1056e 0x1af41018af712b6 0x1cac396872f073e 0x180428b847b0e6a)) (q (w 0x1f0c0fd87830962 0x19c0de81410386 0x231420b81210fc6 0x120444781490632) (w 0xe540b584851152 0x11ec1c689d480cf 0x34540ef860106ee 0xa6c10081fb1166))) (q (q (w 0x27e4628121040e 0x3c422082b50619 0x105c0338349013e 0x52442e8319118a) (w 0x121424088a9111e 0x2bf2033c39502d6 0x32f4078409f90c6 0x52630488508283)) (q (w 0x1ea2038c07101e1 0x5ae24380010236 0x21420e1c8370c5d 0x90407842038c1a) (w 0x93e07a81fe8483 0xa6e3208c6d14a1 0xade2b5857d1175 0x21743fd873110a1))))) (q (q (q (q (w 0xc3642d8321127a 0x191c2e1875d0bc5 0x16ec438830d09b6 0xd0442d83550b4e) (w 0xc36190893d10ba 0x191c48a85c304d5 0x1d4428884db09be 0x1d8420884151202)) (q (w 0x94309850f0ec6 0x359c42d84a910ae 0x2174326864b10a2 0xc8402d86310c6a) (w 0x13e427f807a80b7 0x178c2e1864704d7 0xc3430987610ea2 0x216c1aa8d6707d6))) (q (q (w 0xc362d383410692 0x319c48a8aad16b1 0xc3402d4319864e 0xd041a2834b06aa) (w 0x41c452405b8692 0x1d8434b89010ea2 0x1cc42d387650ec6 0x941188635166a)) (q (w 0x15f4303841710ae 0x1f7c078430d90ba 0xdc42a38c050b4e 0xb4c22681df0a56) (w 0x1b5447e8751135e 0x184c3b2875b0ec2 0x181442a830d01aa 0x4a442e857d082e)))) (q (q (q (w 0x12a41ff84af0956 0x856426885d042a 0x1fa4362811719c5 0x2a741d3803d07e6) (w 0x178414484ab095e 0x7b201ec4170bd2 0x12bc3f489150d5a 0x9c431a41ed8956)) (q (w 0x56453780a104ba 0x243c0dc817b02fa 0x1ca40368093085e 0x9e40e482271726) (w 0x31ba0bec11f0fde 0x5a463b82990736 0x95404a808900da 0x10844c681910e52))) (q (q (w 0xd5c0be823101d6 0x25a40e487ef04f2 0x1b4537417d823e 0x6340c4896d01ba) (w 0x6be04481c9035e 0x2843f781c50c69 0x72469583db0126 0x89a0e2c06d0112)) (q (w 0x10bc4908231090e 0x56468581c5034a 0x1b404980a10366 0x6bc044811f0392) (w 0x1fbc4b4850118ee 0x8c41d58226834b 0x1a942318073090e 0x6be08f81c91726)))))))) (q (q (q (q (q (q (q (w 0x6240d781570e51 0x1fbc0d280dd131a 0x140463b80890392 0x5ec26340dd92d2) (w 0x243c0dc894302b2 0x3b44e480dd02fa 0x1b408e81c90fde 0x2242a840938126)) (q (w 0x1b2c02b83ab0152 0x7244b480dd02fa 0x1fbc049898d00da 0xfac246885c80af) (w 0x24c49080571392 0x46409e405780da 0x119c1b68729070a 0x21742468bb712be))) (q (q (w 0x213c4e483eb01da 0x1b602b81c90fde 0x3a404083ab1319 0x9e40be872900f2) (w 0x1fbc02b806d01ba 0xefc0a640578392 0x135c2618c7680db 0x2a626a83f68127)) (q (w 0x14b206ec65317dd 0x242c40b81198002 0x4f608f827a823b 0xf1c4ba88df08b1) (w 0x53608e83c1077a 0x4720bdc4a90845 0x14045f340118022 0x5f60e48b92823b)))) (q (q (q (w 0xcca0d2c48f063d 0x456041af80e6 0x71624588948367 0x2afa0b3c01f02cd) (w 0x15b4155427b8b3e 0xa6632682ee8513 0xc02155c57915f1 0xd9c292401f803e)) (q (w 0x90e0df824285a7 0xe8202ac28b00a9 0x160413b42ef8c96 0xa7e159829e84ef) (w 0x1894180c30301e1 0xc362cb80f08607 0x3c2160c2c101e1 0x75c07842c38586))) (q (q (w 0xc7e2ca80f083af 0x3c2199c59301e1 0x163407843678b12 0xaf615e80f086db) (w 0x3c215dc2bb01e1 0x1dc078407980f2 0x1d603a80f080ef 0x3c2037c06f01e1)) (q (w 0x85c07841f383e6 0x86610c80f0842f 0x3c210dc21b01e1 0x7dc07841f183e2) (w 0x8ee11d80f083ef 0x3c211bc23701e1 0x2cc0784207840e 0x8f611e80f08167))))) (q (q (q (q (w 0x87a078c23f01e1 0x88c2cc421f8446 0x4e61118138847f 0x101a111c223044d) (w 0xc0431142278202 0x17c2d1439b890e 0x46608c887e873b 0x172c422836b0ab1)) (q (w 0x1c841b6836f0e42 0xdbe32d8a6086d7 0xe8616181f101e1 0x20c16080750155) (w 0x6ac0e681868757 0x3d607a81a7190a 0xd6a0c3c3330be9 0x1a640aa831113ca))) (q (q (w 0x126c1f683d10d82 0x55625885110a2e 0xa1413280390e39 0xd6c1b081330622) (w 0x1cd400e86ef0d2e 0x2c425880cf02aa 0x9da067c87d1182 0xe744b94155856a)) (q (w 0x21720d5c57b143a 0xc9c35a81ab0e32 0x36446080c90646 0x11411741ab8932) (w 0x11637d86b500be 0xb5c36887391249 0x25e401281ab03ca 0x4a4561888f0357)))) (q (q (q (w 0xe3456d87f4839b 0x256c38483a707d2 0x1f7c02f874f132a 0x16c4462841702aa) (w 0x132404486350b4e 0x1e0c0e484630322 0x2b144608025053e 0x12a468087c311fa)) (q (w 0x556060888f095e 0x231431a841718a5 0x3214260422f9152 0x1fd44d085bf04ba) (w 0x1f8c4b4811f037a 0x136c40b83e909ca 0x47c2818bd684cb 0x25446734277837a))) (q (q (w 0x14541438160850b 0x5860ce8aaf13fa 0x14540b084111941 0x1cd4557868d0d46) (w 0x11920b0c12d0d2e 0x223c21b838301ee 0x333207bc3bb165a 0xfc04842878252)) (q (w 0x246241814e807f 0x21620a7c4b900f5 0x16ec54b42d7864e 0xe7600083e28623) (w 0x188430e823f0601 0xc7c1cd43a78002 0xeee38f863e8737 0xef6281811f0366)))))) (q (q (q (q (q (w 0x4101c2031141 0x49a1e3c8a9077f 0x193c1814127886e 0x7dc50a4303861a) (w 0x94a0fbc3670a56 0x7cc1004253870a 0x884120438581de 0x26408c4221848a)) (q (w 0x6dc0dc815702b2 0x6de1b38a628133 0x1f3a0dcc06f0491 0xf640a84249861a) (w 0x16dc534862f04da 0x13e4261867c82a3 0x1c006801087a3 0x361688ada800f))) (q (q (w 0x12412e81d70489 0xc4c1f24011842e 0x532168c3531aa2 0x26004800f0026) (w 0x17e2009c4cb0976 0xaf42af85f30a6e 0xc4e1b682190b9e 0x1d0c1a9c0130cf9)) (q (w 0xf9e277800707cb 0xfb619981f50a91 0x53a1f9c5850b65 0x2de1658461016e) (w 0x8f20a7c1090fb5 0x131400440118022 0x76623e8a7103b2 0x7c404382c104fd)))) (q (q (q (w 0x16f40f885428597 0x1c403b814c87ef 0x216c10a8790882b 0xf3210ac61110a2) (w 0x22d41dc4421871a 0x1ae223806a8847 0x6606484470031 0x199c1b2801b1539)) (q (w 0xd96131897c8037 0x6e255801b0fd1 0x15a217c60907b9 0x1ec43ba87cd0126) (w 0x141435b800880af 0x11362068c208883 0x4a05cc0b90f7d 0x22009c67d10de))) (q (q (w 0x119e1e884598b6e 0x4e27786530025 0xd82208c41116b1 0xd2c1a283190846) (w 0x2b8c20886c51a2e 0x2abc01287650dde 0xb2a23bc7631202 0x182442d42cb8b7a)) (q (w 0x123e27c80088917 0x2a74221803d0555 0x1c04480875103d2 0x1d6c3b187610daa) (w 0x214c4d38b350eca 0x9442b885b10a2 0x9fc1ed842c807b 0x7a604380ab0dbe))))) (q (q (q (q (w 0x158c1b386090079 0x2f24359805684ff 0x1ecc36a89010ea2 0x1d943b1876108ee) (w 0x359c01e8b350a56 0x215c42d88510f22 0x15741cf82a2807b 0xf2026c04d0ab6)) (q (w 0xf6217827f0c12 0xf409486090429 0xf9a01ec61117ca 0x9fe21780578c9a) (w 0x18246b3403d807a 0x184401e8be48547 0x7460e88792807b 0x22155c42f007a))) (q (q (w 0x1d941c486ef0536 0x21dc30985db0c96 0x1824217836d0b96 0xf65bc803d0556) (w 0x75c11b83c906d5 0xbac1c284a5041a 0x8c407583a305e2 0x24cc3d84237840e)) (q (w 0x10bc1b38853046e 0x8de01e800710a2 0x317a14dc6290401 0xdac12e82ab8bae) (w 0xe14252820d03ae 0x3ac1d182f105d6 0x1122175c2070462 0x214c47e852b03ea)))) (q (q (q (w 0xffc28b89330e56 0x105c11b82eb0f62 0x216c217800710a2 0x2210ac215007a) (w 0x176c32581510712 0x1c10a85cb046f 0x7ba01ec03d085e 0xb04055420d841a)) (q (w 0xf210ac1bf010e 0xd4a01ecb790c12 0xf92175c4ef0c9a 0x31ba1a9c4ef0c9a) (w 0xe7c10d806f024a 0x10bc1a9803c8747 0x97201ecb79000e 0xf424841e983d2))) (q (q (w 0x172412c8b4c807b 0xaec152425987ea 0x175c10c8351012a 0x2a5467b8864854b) (w 0xd2c5908d5686a3 0x1d4c3628351068a 0x24040128aaf0826 0x115a1a8c6130ec6)) (q (w 0xd441eb42118422 0xd4601e858310ae 0x319c36187e90879 0x105c10882890b8a) (w 0x215419182b50ed2 0x191c1a0882d05ae 0x1af4377802510ae 0x170c3ad88fd0eca))))))) (q (q (q (q (q (q (w 0x1d843a882b50ed2 0x318a144c5830c26 0x17143a08709132a 0x12ac25789250422) (w 0x136c281850d0fb6 0x105c3b485e90512 0x1af40128857056a 0x1d6c46987650daa)) (q (w 0x1d843a887631202 0x214442d85830c26 0x18244bd803d06a2 0x1b545e480b88423) (w 0x22e42bf86130eca 0x2e6108803d0c0a 0x84632681990ac9 0x178a026c04d1455))) (q (q (w 0x170c39f83b7079e 0x77448f86468513 0xf415a87690b86 0xd46663863483bb) (w 0x1d843a886ef03b9 0xf42bf86130eca 0x776245860910a2 0x2e60ee80570171)) (q (w 0x2de20eec5830079 0x16c1af40b98172 0x184c3b286ef179a 0xd3202dc2b50afe) (w 0x1f345878b7f04da 0x2404003885100b6 0xad43b087510ec6 0x2e401e857f0c26)))) (q (q (q (w 0x191a02dc42f0c12 0xabc1a080e30512 0x14a05cc2b506be 0x16a071c7210926) (w 0x9d440a405b84fe 0x213c02d848a8513 0xbaa02dc6090c0e 0x2132157c2db0e3e)) (q (w 0x14c202dc60900b6 0x99c02d434d856a 0x1444190817a86a7 0x5243b1890115b2) (w 0x136c0ee805b0c26 0xea0bdc34106a6 0x7944b982330516 0x176c0a8848e8077))) (q (q (w 0xf720eec64b04ce 0x194c27786450b96 0x213c1a0805b02f6 0x5ee54a86090c0e) (w 0x8ce27786530c85 0x5ee01e858302f5 0x310a145c023109d 0x174c13643538c96)) (q (w 0xf121e4cb9f046e 0x34e012866501a6 0xf1621781d100b5 0x17dc2148c6b0ef9) (w 0x176c1c480090b6e 0x5ec153803d0c96 0xacc217805b0b96 0x184c3ad88d302f6))))) (q (q (q (q (w 0x1c11b83c5007a 0xa2c02d842f0b96 0x213401e85830c12 0xfcc004403d8c12) (w 0x5ee2e58653052a 0x3cc315804b03a5 0x2db2025c4810302 0x25b412180f3824a)) (q (w 0x74e26a84370d06 0x191c58585c31115 0x136c24b8341032a 0x11ec2108708832b) (w 0x2ca2145c0ff0ff2 0x14ec00f80f100a2 0x14f429f80ad071a 0x2c1c14783cd147e))) (q (q (w 0x4b40608c711616 0x170c3238d510516 0xa9c31a85a70bc2 0x654432835f0642) (w 0x9422287cd0ea6 0x1bbc24b84a910ae 0x240438087650d2e 0x1643b087510ec6)) (q (w 0x136c0bb806300ba 0x2cd401e84370e62 0x7e428885b082e 0x1be03780750e41) (w 0xa2c68b878b0259 0x5dc02e8063032a 0x1cc44c08417092e 0x1bbc01e843715e2)))) (q (q (q (w 0x1d4438087650d2e 0x1d8c48084110ec2 0x12fc00440ad8c26 0xfbc2ed878901e3) (w 0x2124028847a82ef 0x2f400a8baa80a3 0x59e21b848102ce 0x1824056c0ad0f99)) (q (w 0x10dc1cf847b024a 0x25b41214125807a 0x2b43598b7f0eea 0x1d443b18901007a) (w 0x2b600386130ec2 0x1b5430488e90f61 0x2b20cac6130eca 0x1354304885b024a))) (q (q (w 0x1d843a882c9032a 0xf40b389590c26 0x1502056c149085e 0x129c092c07b0b76) (w 0x14ac00a8ba70472 0x2b615180ac832b 0x2b211cc00705d5 0x59c4ac40ad84fe)) (q (w 0x7a121c03d085e 0x240405689810c12 0x52412186130ec6 0xab412c401f8916) (w 0x1cc420b85e90bc2 0x75c12e42599302 0x1c07380bf0636 0xeac0d080a4817f)))))) (q (q (q (q (q (w 0x1d8c4808258814b 0x68630987610ea2 0x1d440d0841b0ef5 0x229a0d0c6130ec2) (w 0x2940d087810d0e 0x1ec2168271094e 0xbc0158371147e 0xdac0fb82cd0706)) (q (w 0x9b431a85a7017e 0x7c0c98b7f17e6 0x10bc2a5843708d2 0x184c3b18701015a) (w 0x1c01e80150486 0x2fe3448d6a805f 0x1d404182c10141 0x48c204836b0866))) (q (q (w 0x3cc0d381b1190a 0x1c1cc847b0baa 0xbc2ea8647003e 0x7e01e8437085e) (w 0x252c1c78727016d 0xbe003843708fa 0x2e9c0dd837f06d5 0x158c59b81f70a56)) (q (w 0x10bc056802f003e 0xf40bb803d086e 0x59c217401f800e 0x105c392402f807a) (w 0x182421b885b0f22 0xf42c1802f0c26 0xf40bb8149003e 0x2c7c21c402f800e)))) (q (q (q (w 0x1e440bb81c480eb 0x1c23e84371296 0x20e01e802f0c12 0x1a5c09780c103b5) (w 0x1a41b887eb0eca 0x3fc00f80831002 0xbc1c7838d02e2 0x1c05a401f807a)) (q (w 0xfbc398885a805f 0x13bc26d803d10a2 0x7c27f84f90012 0x2c40a9401f8c12) (w 0x20e047819d0336 0x1e42047c4d70011 0x89c0b040ad8cb2 0x108c36184e50cf6))) (q (q (w 0x105c25784ab055a 0x1a444808106816b 0x2d205bc6e90dda 0x1405b835f05ae) (w 0x25b41a840b581aa 0x1a2c1268852820f 0x21542d384db04d6 0x447683570c92)) (q (w 0x1c254885d10b6 0x526439897e825f 0x1b54069826118e9 0x17403186ef0d2e) (w 0x35428a867b0e6a 0x52420b837502a7 0x1f720b0c00701aa 0xd041a481611606))))) (q (q (q (q (w 0x345a0a4c0d50292 0x18c377869701a6 0x145433d873500ba 0x7a20b0c0d5082e) (w 0x1bc23c8031012a 0x6e40ab81590232 0x2241538191031a 0xfa41fa87f517fa)) (q (w 0x25a40df816111ee 0xc8416387e30f06 0x1424234897f016a 0x4bc0a488c101aa) (w 0x12a425584af004a 0x5c6264031800e 0x1b0c49580ff14be 0xa9c15883550372))) (q (q (w 0x1be0038343068e 0x4cc646806301a5 0x1bbc34b83610ef2 0x6fc0378c370eae) (w 0x1b3c3fa87830112 0xfc44b483e907ea 0x54c3f184db11ee 0x124c01883470692)) (q (w 0x4a406a81491182 0x111428484a908d2 0x105c01284af0956 0xc045b04031825e) (w 0xd5c32485030f0e 0x21cc1ad406f800e 0x1452069c7350dde 0x105c25480d306ea)))) (q (q (q (w 0xd2403740d3800e 0x2632037c4a901a6 0x11e40dc80951862 0x1e82069c007054e) (w 0xe8c0dc82770582 0xc84231818d029a 0x526003850304f2 0x140c13c80d31a6e)) (q (w 0x21c642809882a7 0x1aa043c0070102 0x1bb447e895b1202 0x1ae06c86e70dd2) (w 0x34c0a4815306b2 0x140c08f8279010e 0xb1c3f187830ede 0x23040b684a908d2))) (q (q (w 0x94097806f0f4a 0x1a9c04140998062 0x1e439a869b1456 0xc6436383e909ca) (w 0xae415684230f06 0x23040b68509054e 0x272c3a04083864e 0x1d4448085e90822)) (q (w 0x1b9c37586ed11fa 0x25fc19380830a62 0x20a002c417000a 0xd7c1ad80838646) (w 0x12ac04c800500d6 0x1bc3d288c1095e 0x160188025025e 0x2dfc4d081070881))))))))) (q (q (q (q (q (q (q (q (w 0x140c0de811f04ee 0x141a083490fc6 0x4bc018806f0f4a 0x261a002c0070952) (w 0x216c46280318002 0x119c4764005800a 0x1ae00386550bb6 0x1be37786d504c1)) (q (w 0x24a44b683130725 0xf4445987f506ee 0x21743c9864b0bb6 0x1c254800500d6) (w 0xbbc2e788ba800b 0x16dc494856712da 0x176c1e888b30fea 0x1c2b187930c96))) (q (q (w 0x179204cc4a9000a 0x249c0f682b104d2 0x1d2437388f50b92 0x1fa43628d4718ce) (w 0x1102069c4af0956 0x1f8c2dd84c9190a 0xc84041863508c6 0x724377835b06be)) (q (w 0x343428a87830e6a 0x1c462841710fa 0x1f8c5bf8a968107 0x20c26d84e504ca) (w 0xc443fa4083800e 0x1f8c083c96916fe 0x1e940b080b509b6 0x12ac25480d30106)))) (q (q (q (w 0x15ac43e88c1095e 0x1ecc1fb84170aea 0x231415b8d150a56 0x1c00285630132) (w 0x1ecc28181068107 0x217205ac0070a56 0x1f8c42e83490106 0x34542b184a9016a)) (q (w 0x2644628005056e 0x1ecc0af807a8107 0xfdc188825d10c6 0x20a05ac0070a56) (w 0x345415b80b50502 0x231400285630952 0x15d464840838132 0x15ac3ed409992fe))) (q (q (w 0x121c34580990692 0x23ec281826b0642 0x158c1ab87f10c92 0x12a401880070002) (w 0x216c2b588548133 0x20c03580010132 0x218a002c4a9000a 0x20e003878907de)) (q (w 0x1e0c6a5841915dd 0x223c25480828133 0x240c68b40b5800a 0x2c1a069c3490822) (w 0x39407b85bb1682 0x2dfc5f9807b01fa 0x34c3f185030eb2 0x231421b88c10726))))) (q (q (q (q (w 0x1c38383e9111e 0x12a435884b710ba 0x2d443e88c102da 0x11bc37940d3800a) (w 0x3de335846b072e 0x41e29587b30329 0x3dc459812f86ce 0x258402e860d1176)) (q (w 0x10dc43e84690212 0x1e0c57d841a81ef 0x1f8c3ac807b03a6 0x23145e987a501ee) (w 0xada03dc00710c6 0x1ec2b18d15020e 0x217443188c5086e 0xec41e583d307aa))) (q (q (w 0x14447841701a6 0x128203dc0b5118a 0xc8c46582ad04f6 0x1bbc1ad835f05ae) (w 0x2632069c5150e6a 0x140c1528bf301ca 0x217207bc007086e 0x3dc3f181078692)) (q (w 0x26410e854b01a6 0x223c20b8bd30f4a 0x1ecc0924099918a 0x158c68a82b70a56) (w 0xed424a84970132 0x1444784a900f6 0x1aa03dc0b5118a 0x1902035c07b0952)))) (q (q (q (w 0x14542e18735005a 0x1924446841708da 0x1fc42d384db0642 0xb600388ed06ae) (w 0x1403d806b0952 0x9ac1f088ec8133 0x264003837d1082 0x266254807b00d6)) (q (w 0x2f8c198856b1119 0x1ec03580990ac6 0x16c40c34005800a 0x356425a812c80d7) (w 0x18c377869700de 0x145433d87e30e6a 0x21f446084db0a06 0x3344a9407b819a))) (q (q (w 0x40c08686648133 0xca45d48285006a 0x2304459885d019a 0xd63e188c510fa) (w 0x105c03d812f0439 0x2b0c3e188c5006a 0xd621b808308d2 0x18d4301831503c5)) (q (w 0x349446683e113de 0xd8c27a81190fea 0x11845d584c901c2 0x11d205ac43708be) (w 0x2d43d282ff00f6 0x105c01a8bab08c2 0x20c46284370f86 0x233408c4035911e)))))) (q (q (q (q (q (w 0xd203dc43701c2 0x1425487c30962 0xd5c27c8458806b 0x34e00385db11da) (w 0x16fc17c40e18952 0x1fc4324826b059e 0x1c00088ed06ae 0x1425480e10233)) (q (w 0x34c08c4005806a 0x1e9407687ae806b 0x150a076c43708d2 0xc7c30f411986ce) (w 0x7c435d8548824b 0x15a2097c2c30b6a 0x9aa0a4c1e5063a 0x2f0439a4153858a))) (q (q (w 0x1a4612851502b3 0x23142c082b5082e 0x12a426d815f8106 0x1bf42d24161800a) (w 0xad435883d307aa 0x142c26f84e50b02 0x12a43c4815f118a 0x111443e88c1000a)) (q (w 0x1e0a0b3c00702c2 0x263458385a70ece 0x23145bf80e501fa 0x1c21b8bf30f12) (w 0x22ec0b081670fc6 0x3963e180050952 0x2f0458387031505 0x142c15a849d0182)))) (q (q (q (w 0x12a43c4815f118a 0x1c002857100d2 0x2312072c0e502c2 0x1a5426e86ed0dc2) (w 0x316409981df1166 0x33419480691a3e 0x57e04188c481fb 0x33407e88bb093a)) (q (w 0x39600284a901ca 0x14ac2c285b10855 0x1b84190822e81fb 0x1bb407e88c50b02) (w 0x1a5445988fd0ea2 0x2674057868f0d26 0x223c45d80d50a12 0x3f6254800501ca))) (q (q (w 0x23140b0c7931165 0x354254849d015e 0x1407280fd111e 0xedc2e2874081cb) (w 0x249c3a881e10bd2 0x105c37086e70dd6 0x57c2b88329056a 0xca41b8814910fa)) (q (w 0x12b445d8bd30f86 0x117c060807b0966 0x2b0c3d78bab0f86 0x11a4447843717a6) (w 0x3943d280050952 0xb540aa872a80f7 0x111463485150642 0x6ac45984170b02))))) (q (q (q (q (w 0x3943d2807b088e 0x140c5bf40fd800a 0x146c0be814c8293 0x2240c4822302ae) (w 0x10c2044c11f0392 0x9e40b483990bb2 0x25404484fb0fea 0x25a408f898d04aa)) (q (w 0x2f02044c0070a56 0x6408b870300be 0x1f8c07e84e50fd2 0x1e0c0d588b30112) (w 0x12a40608447053e 0x3943d2887d1182 0x1ec15a84b10f86 0x231420b80050b02))) (q (q (w 0x1cbc3a8822e8033 0x142463485150642 0x17e46284170b02 0x249c3a88c6307f1) (w 0x22615a86e70dd6 0x1b841af834b18cd 0x17c27287e90112 0x12ac43e88c10952)) (q (w 0x105c2c082b5095e 0x97202fc499118a 0x2dfc4d0896d170e 0x47c2818089800e) (w 0x22cc02f87e3037a 0x1425480190932 0x12c43e180e50f4a 0x58200cc8bb00f6)))) (q (q (q (w 0x1ec00284a90356 0x1af410540198032 0x238c39e83270646 0x6202fc2b50ad2) (w 0x2f4c01a401986d2 0x136c0608b8d0f3e 0x105c000837d16aa 0x289c135407b800e)) (q (w 0x64c476835709f2 0x47c0d440e5800e 0x1dfc0e480e50fb6 0x1e7c14f848702d6) (w 0x12a406080d5088e 0x425887bf1876 0x1a2c13540e5800e 0x3f600383570c92))) (q (q (w 0x1efc07284991156 0x12a403d83310962 0x6400088b9000a 0x2e9203dc01901c2) (w 0xc8444281e50ade 0x23b43f880fd0b4e 0x3f40e140e5911a 0x39423f84370c92)) (q (w 0x1425480350952 0x17a072c07b0032 0x15a4469874d0b56 0x9422380d90192) (w 0x214a02fc56d056a 0x17c064c0fd0c1a 0x12a401a833f0952 0x12a4439894e80bf))))))) (q (q (q (q (q (q (w 0x32625480c900be 0x22c40f2810505b9 0x1fc407e85a70642 0x17c25480c911da) (w 0x1425480e5006a 0x2132002c07b0032 0x38400240358c1a 0xb1444f40058032)) (q (w 0x2421280dc8033 0x17e24180910cd2 0x13bc29083fb0365 0xcf4165407b8ca2) (w 0x32600283be8123 0x17e02f848300f5 0xeca03dc4a90192 0x27e44ce40c98702))) (q (q (w 0x280444740d986be 0x376194802f0ff6 0x20fa070c2a70fd9 0x1ec45480e5800e) (w 0x28a002c4a9000a 0x325a027c04f17ba 0x16ec135407b8576 0x28e00388ed06ae)) (q (w 0x3f62038a5f0261 0x4161bc80631549 0x1e0c6a5841913c5 0x1bbc34b859a82ab) (w 0x1cd41a3810d0206 0x105c4c0883b0752 0x23040028329019a 0x55e46287a510fa)))) (q (q (q (w 0x18c3328c751a2d 0x1bc09987790206 0x1a5c37784170752 0x23520afc9810e6a) (w 0x1a5c3c1841d05ee 0x58646289810e6a 0x3de26a80f70439 0x2d7430682ad0085)) (q (w 0x3dc0b041678a62 0x34406281670fc6 0x1cd437786d90d2e 0x57c06a888f1302) (w 0x230443e88a9118a 0x1e940ab87c3000a 0x5da062c85d1152 0x1f0c04c87e30a06))) (q (q (w 0x20a068c0070f4a 0x5d207bc5db1a42 0x1b4c34f8173019e 0x223c1438bc90212) (w 0x334194800501a2 0x1a72067c7a50f86 0x5da058cab50162 0x1a5c39a851109b6)) (q (w 0x2c2068c007000a 0x2c643e800508d2 0x144461f844d1305 0x1bc25a835a82af) (w 0x199c0ab87350dde 0xe403180b10202 0x14068812d0266 0x334194887d1182))))) (q (q (q (q (w 0x30cc26d843a8073 0xca43c780050a22 0x1f0c0678039111e 0xe606288a90f4a) (w 0x10fa037c4d50105 0x1fd42db89290852 0x55432585db07a2 0x14037888f01aa)) (q (w 0x31401c80071152 0x1a412b40398f4a 0x26042c081588107 0x231415a808300d2) (w 0x143d288a90072 0x1a406881328107 0x33445480830072 0x20a058c7c30f4a))) (q (q (w 0x2672037c0b100de 0x223c041c0d513d6 0xe43d2800500de 0x1be003825c8073) (w 0x9b2058c00712d9 0x1c1e040c5800e 0x33e003812a819b 0xb7a068c00710f1)) (q (w 0x1c1724101800e 0x55600382988257 0x26320abc00704f9 0x1c6424161800e) (w 0x5a6003867c82cf 0x9ca0b5c00704dd 0x1c0b14173800e 0x5de00382ee82c7)))) (q (q (q (w 0x25a0bec00708a5 0x1c4704097800e 0x5460038150830f 0x42009c0070025) (w 0x1c07a4011800e 0x626003823681eb 0x7720c6c007055d 0x1c1e44191800e)) (q (w 0x1e9406e8038800f 0x133c07240dd8f86 0x5201cc0dd0072 0x223a06ec1c3026a) (w 0x11a456185170f1e 0x39601c8129000a 0x10dc05a80bd0029 0x283c05ac039111e))) (q (q (w 0x105c3e1800501ca 0x39610e88a9118a 0x39409ac0570439 0x64e46387e281cb) (w 0x29420cac40d0721 0x223c04f834101c2 0x192c07b85cb0c36 0x3863e1821d01ca)) (q (w 0x66e10e80e506da 0x100c44788e70325 0x1b4c493893b0dce 0x3842c288b30f6a) (w 0xca40728039000a 0x21740cd821d0f86 0x3960db88b281c3 0x1bc0308cb1001d)))))) (q (q (q (q (q (w 0x140c4d0809b0162 0x3e1cf8adb0292 0x86c49c837701c9 0x105c0608c31073e) (w 0x120444788a9118a 0xe40e480ba8137 0x1f8c083800501c2 0x2ee0708039037a)) (q (w 0xb0405083fd00c1 0x1bc0438161042a 0x135c0c540879342 0x21a050c4410a0a) (w 0xd0420e878300f2 0x2684058806f0142 0xe400281490a06 0x2314454821d01c2))) (q (q (w 0xd9c3d9804c810f 0xa9c3c181790a56 0x21741a48531083a 0x145c39587350dde) (w 0x223c04d80870fc6 0xe4070821d0902 0x22a446284170176 0x1be442e404d800a)) (q (w 0x1bbc02680790f06 0x21c3f185170e6a 0x87407080050136 0x231405d8039082e) (w 0x1dc0a2404d9152 0x21e0de817301d2 0x1cd4377853110b9 0x87204dc0050a2e)))) (q (q (q (w 0x72420f40a1816a 0x1cac3c188fd00f2 0x28404d85170572 0x1402680870fc6) (w 0x105c10e80e10072 0x10b2026c8a9118a 0xa9c05586df00da 0x1bbc0e480810a62)) (q (w 0x145c20e87350f06 0x105442e8c310692 0x46c09084c90fc6 0x231420b804d023e) (w 0x22a40708039000a 0x24a40b58a50809b 0x172c30d864b013e 0x874026836d01c2))) (q (q (w 0x3b427a8334809b 0x1b621b8129023e 0x3c0a1817f0369 0xe642b0821f0092) (w 0x2240a480610baa 0x22cc29582230a06 0x6f410e8469039a 0x3e01c811f01c2)) (q (w 0x191c2ce83cb10c5 0xd041a2834b064e 0x170c377835f0dc2 0x145c5c189c30e6a) (w 0x11a40e6800f0fc6 0x160420b8039000a 0x3e46282b51152 0x34406084db11fd))))) (q (q (q (q (w 0x223c1118027028e 0x140de811f00da 0x105c10e80e10072 0x3e00788a9118a) (w 0x1cfc1d8803b0b5d 0x19b4331827b0d5e 0x1b841a2834b064e 0x1bbc35e853106be)) (q (w 0x145c5c189c30e6a 0x1f8c15a8581082e 0x230400288c5001e 0x134454821d0a96) (w 0x8740e888b2801f 0xe40708bd3001e 0x3c0d5804c801f 0x38401c8bd3111e))) (q (q (w 0x57c426400f826a 0x26e4446888910be 0xc442d4027800a 0x11fc013c0270063) (w 0xc8456f4039801e 0xd0431f835b0b86 0x1bbc3a889c109fe 0xb439a872f0152)) (q (w 0x221c2b586491302 0x35444684170002 0x1401c802d988e 0x23201cc00f08fe) (w 0x126007803b8002 0x120c1df40398072 0x56201cc00f0072 0x22344c0849d056a)))) (q (q (q (w 0x30ec0418069110e 0x247c320404d8002 0x2e0c39a85c30dde 0x1e615a806d8a2e) (w 0x372041c31f0c39 0xb40134087886e 0x143248083010e 0x22aa013c039001e)) (q (w 0x122016c56b0aea 0x42b94027804e 0x21e08e80cc8093 0x134044c649024d) (w 0x23ea026c001035a 0x136000804d047e 0x26e00081ad0111 0x461d864900f1))) (q (q (w 0x9c02687a3082e 0x9e01c800f000a 0x63415081a705a1 0x13610887fb05b6) (w 0x432480830406 0xe60138039001e 0xf1a03cc0d513d9 0x4e452e4027804e)) (q (w 0x3c01c80270ca2 0xe61808658804f 0x24f2041c027001e 0x192400084d905e6) (w 0x170c38283e2813f 0x54c4e08a3b0682 0x22404f868b00c2 0x19241de83a70146)))))))) (q (q (q (q (q (q (w 0x2260008487035a 0x1924428841700d9 0x461d82b50112 0x84409b818c8113) (w 0x4044865116c2 0x40028ab9090e 0x9e041800f004e 0x16d40f88321089d)) (q (w 0x214a041c0d5025e 0xfbc0044089815e 0x224426409f8bb6 0x28627a8b448113) (w 0x2ccc55581390619 0x58c0a740ab8c9e 0x221c3df80831752 0x1442e0408390aa))) (q (q (w 0x2b1c1fb83a10bfa 0x1462ed81630a06 0x1522057cd5105f1 0xf641ef83530476) (w 0x144057826719d2 0x1c44347813300b2 0x2c41708083006a 0xa742d881770ba6)) (q (w 0x1424327800101a6 0xd65c8830d0156 0x1f6c5e480970f7d 0x233c38b81090daa) (w 0x221c06a83771746 0x32028c8ab10aa 0x268c0f1800b0246 0x16e42fd83d909b2)))) (q (q (q (w 0x58c04b82510586 0x2643db400b8bb6 0x3642687d30152 0x1a8433c807d02e9) (w 0x1c5c03284890ff2 0x1e408281851356 0x1ec44d38d4f1746 0x183442987cd0126)) (q (w 0x144005800d01aa 0x193c2ed80d3004a 0x44f7830d0a12 0x2e42005c0ab006a) (w 0x222006c00b0272 0x193c00080510c1a 0x9c006800b0156 0x80a005c00f000a))) (q (q (w 0x9c00580010026 0x2e007803b001e 0xdbc09b813b0141 0x19a44b2865b03b2) (w 0x27a006c437090e 0xd60008487035a 0x5942ed808f01a5 0x6b444388ab0932)) (q (w 0xc0c16280350002 0x146306803b890e 0xee41e585db0011 0x24ec08b8195158a) (w 0x2bdc39d80450df6 0x269c2b8892503ca 0x6b401288530932 0x121c18182c50002))))) (q (q (q (q (w 0x14442688570076 0x341014035806a 0x35c3dd400d8002 0x6444184d70932) (w 0x176c06980130012 0x121c181800d035a 0x9c00580350002 0x2f94002c005001e)) (q (w 0x3629581188017 0xe2a007c0731a75 0x2c00080051232 0x2e0008918800b) (w 0x421a40198716 0xd6305838a804f 0x3c201dc00119fd 0xfbc51d81690ba2))) (q (q (w 0x14600f8b78808b 0x7c5914005800a 0x1ce00f884e80cb 0x3c203cc01f1121) (w 0x7c44d407d89a2 0x22630388968107 0x194c0bd84f31601 0x24e4a38530811f)) (q (w 0x1415f81e70095 0x12c26484f48097 0x604129807d003e 0x12e0028481086e) (w 0x25e0028231179d 0x1c2c24b88c309cd 0x1ee415487310a1e 0x14c43ef85a7012e)))) (q (q (q (w 0x1d943b086ef0ea2 0xad42c184170c26 0x127a04cc6071136 0x12c0028be5091a) (w 0x140dd8ba68097 0x140598140813f 0x874054c47f0143 0xaac43f40ab80a2)) (q (w 0xcec330809f00de 0x2ac295836703ee 0x2a40fa843700a2 0x32443f409f800a) (w 0x319423e8c2701ce 0x26a054c8a903aa 0x1e94561809b858a 0x2ae23480510096))) (q (q (w 0xbb2057c005000d 0x8aa058c0050612 0x83c22e866f1212 0x105c2c082b500d2) (w 0x2d621b88bb10ba 0x77c1cf84010451 0x2ee0028201060e 0xcac1f882090041)) (q (w 0x276c52a89e3064a 0x1a422e82b50c2a 0x21ea064c581082e 0xc840628a170292) (w 0x136c06480c10176 0x2d442e830908ba 0x160420b80b10f86 0x12c05788c5056a)))))) (q (q (q (q (w 0x144034887d1182 0x2a400280ab013e 0x27e002843700a2 0x26e04f847f0135) (w 0x26c01a409f97ca 0x25bc10288ee8153 0x1f2055c0050946 0x1e4c0228177080a)) (q (w 0x19242d88591173e 0x40258cfe808b 0x12e04f809b0716 0x2c6002822514f5) (w 0x492054c0a9013d 0x55a05ac0050166 0x1f6c26d8b4f069e 0x44405a810b0dea))) (q (q (w 0x22e4324841710aa 0x12c02280a91142 0x27c000838b0156 0x1e92022c0050136) (w 0x14103804b92b2 0xb8c20589cc8137 0xa5c06f806b0f2e 0xaf4008823d029a)) (q (w 0x31411280c10066 0xfb413a828306e2 0x7d402285b117f6 0x882008c0050666) (w 0x42019c14d00ee 0x83403740118136 0x90412d8217018a 0x1ae0028071048a)))) (q (q (q (w 0xe1412082190189 0x1ac0a6803300ee 0x205414d800503f2 0x8742958367001a) (w 0x26c0fa804500b6 0x3602580050022 0x460578b791139 0x4f4196800f009d)) (q (w 0x57404586010f06 0x7f41a0816703fe 0x1ffc0a680090882 0x25a414681bd00ce) (w 0x227408f80eb0462 0x2e0405c400f800a 0x140c00787c30962 0x230429785310fc6))) (q (q (w 0x223c2c082b5113a 0x1f0a007c417008a 0x145c48884b10462 0x1bb43a88901000a) (w 0x160420b800f0dd6 0x21743d288c5056a 0x340088051111e 0x2272006ccd5008a)) (w 0x1144478023000e 0x3e0028051118a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,53),(3,132506520838196),(4,14631420108),(5,2039895),(6,136354810568728),(7,16644874352),(9,16175079639),(10,131956228137166),(12,2040022),(13,3657476037803251014334736614704047555728261126),(14,1589821251701121029),(15,1761401),(16,2150175606465101724096830399414301),(17,712789),(18,67),(19,136905304703063),(20,117658347577367),(22,126459138941033),(23,15101255893),(24,16712073328),(26,16711860327),(27,1121528812863168564),(28,136903627317288),(29,136899398918168),(30,1736825),(31,9961593105865477586959),(32,153934245339143),(33,5679327248739455240542899692257284),(34,1876181),(35,1261038134314082312),(36,136899398656024),(38,77380107928444921488015575),(40,121),(41,999917878962176135),(42,508963939007455271),(43,15503990999),(45,16107864185),(47,136904298954967),(48,131956228079773),(50,991318),(51,614075084644440797446239076404),(54,77375421887924619275010096),(55,12483674284),(57,8120877110),(58,3925377623021170511492353239315113825941356610),(60,123153423269974),(61,52896408282395678191190056),(62,14832804046),(63,247718872306884616),(65,131949516423254),(66,15436791862),(67,7969961827572535935108),(68,14362288235),(70,15436283928),(71,132506655170785),(72,1031419432960925736),(73,31434100668023791245623327),(75,15839436957),(76,594275904247189883848233508905),(78,136904298913982),(80,136904567357480),(81,1121528263980318935),(82,34563498022873369502708616679178412072),(83,3579051186506629881881),(86,1121514517063712792),(88,140753663467707),(89,136901613223976),(90,140754200338472),(91,97020208170713515223670809),(94,1040450275608510671),(95,53174799185892145231804658441785647110),(98,12685000756),(100,2292174757819853602117326597201940),(103,132505580855348),(108,279249567927705620),(109,34156213174255431426113604),(113,41210936202301509376813571558035570820),(115,117107988783156),(117,86321931657268),(119,84122639835188),(121,8191322758109539328135),(122,7047372394819597934644),(123,1117025213169180792),(124,117108525670452),(125,117107988668468),(126,119996218070701036592578564),(128,1085489570752225332),(130,436895895045480453),(135,45036656213202498767495176),(149,783720903834050612),(159,436899743067701265),(164,127008022847647),(165,1013428127953821748),(166,9798992004),(168,140753663270964),(170,125909182177332),(171,1121522216196325428),(173,72543150154257864512987270),(179,12819202207),(180,17181688028),(184,123709488275606),(190,75264487717094423462051996),(192,990910129816936500),(193,8412679184485817065497),(195,1153054009650938015),(196,132507124817972),(198,123709555400854),(200,132505581109300),(204,9445746394417134690464),(209,1080987620459790493),(210,136904298405940),(215,7231862353554964619397),(217,1153058409912451278),(221,12013690932),(227,15348200035464847679556),(229,15100780596),(231,95118829854772),(235,95118829191208),(236,9445818456958974992544),(245,10773132750418941878276),(247,846777896962129972),(249,90718635196456),(250,125905154768936),(253,846777896961998900),(255,846774597487591476),(256,846777896022474804),(257,15436873824),(259,101715093651496),(265,252559716987521837668862312452),(270,16644882552),(278,1121528813735682100),(280,12684861492),(281,132506252402878),(282,140752253591604),(284,15101255886),(287,1080992019110461481),(291,1121523865060843572),(292,136905372401704),(293,32038784983802034472189980),(295,6936777502618954014772),(309,131956362371276),(321,1022418281489924148),(324,574473397053855650222317936692),(326,968361341596360756),(328,16174653492),(329,1026939476591665204),(334,136905372770492),(351,1153058408234164276),(361,252565763055637102942576877574),(364,1153043562411311156),(365,15973753047),(371,8412706176951288799284),(372,9445732866022643499060),(376,101165607051316),(378,75263786578621307711782980),(381,279793189258058012312113192982),(382,1026937823767535668),(386,1080950232232017972),(388,136351858229289),(395,968391031027638324),(399,136904835899432),(406,8523364151436311257238),(408,116556286443604),(411,1753143),(412,4169428065508529610774),(422,1441214006856851487),(430,4169432572404678443025),(434,13577312602188096708653),(436,16643981415),(441,186923486978125),(445,1878056576125411405),(451,125358554316997),(453,16711860310),(457,136354877866039),(458,14362280022),(461,1121522215726293032),(462,136904230830135),(468,3579082725447514112020),(470,1753174),(471,1319612969164136492),(476,15053020595190753755202),(477,9445732883618252578966),(481,1008927826794635420),(497,126458870366263),(501,14362288182),(503,16174981325),(507,1044961022799355944),(511,954848889419833398),(519,812155164550547077631291678799),(520,1585329197751590943),(521,193520556744781),(526,508960090381336593),(531,534855084482189503725503324185),(535,1884281),(544,7527127353974299271318),(549,5497566633712541106244),(554,4169401056556021424148),(557,1603406818850963541),(568,116556286296119),(569,1002816059063748978364282757126),(612,9150553418602596302968),(634,972895731106570390),(664,175925551824927),(681,131407277514886),(683,15033172055),(697,126454038192152),(699,8412152194057900466201),(749,16174997711),(815,14942159953224739758086),(818,1823994134176776196),(831,3350799),(840,3449113),(843,3547417),(849,3383583),(865,1783483730447679532),(876,3547447),(887,3547457),(888,1080986520544739358),(936,3481969),(956,1261038133911388167),(1010,153933305790469),(1012,123314344747336099095494722),(1013,25233924137),(1021,15101255870),(1023,923341288442667156),(1026,136355548889175),(1032,1121528263912947884),(1073,1117015317564457080),(1075,999917878962077875),(1078,140752388047006),(1100,15090697706923750776857),(1105,8486204919017993052181),(1123,175925887426591),(1129,3416421),(1134,3383607),(1139,118211795476633),(1145,1067469667436363860),(1147,262472003637517751443241058334),(1150,3416405),(1152,3514721),(1164,1884247),(1177,508962289740324893),(1180,3579082728199984545812),(1182,16711786684),(1194,1121498015665127448),(1197,3449161),(1200,3837283092686849622024),(1202,1121528813736173783),(1204,120410952949917),(1205,1044961022799618212),(1216,193521630584924),(1224,1153058409375604949),(1233,124259512541362),(1240,136904768757944),(1250,4169419077553211744326),(1263,18858098736),(1265,3579082725447514095624),(1271,15436906723),(1276,2629913),(1286,16107044951),(1303,436899746759032880),(1306,594278926303732231058777817224),(1307,136904768675993),(1311,1080994217999245484),(1312,14363033684),(1318,2287643984011888607252),(1322,4169180355983011160084),(1325,702645110458204181),(1327,14647012062339038109700),(1350,14906410425567597223965),(1360,16711876792),(1377,977398225181523992),(1378,1531277205727518788),(1384,3394583745769534332948),(1387,13023838211936606199833),(1393,1585329197751640141),(1396,153934379556886),(1397,15975303740284385574934),(1413,17614157431096058850378155918396276740),(1437,67103352950441140932509842),(1440,130307430326404),(1443,126458064961591),(1454,1396146123605008409),(1463,140753663467740),(1468,1753209),(1521,136904768676053),(1522,2031830),(1529,8523395679382683246727),(1531,136904298913976),(1532,136904768757975),(1534,4169459613798484131888),(1551,131957302001805),(1553,6490650879657268016648745268994077),(1557,8486511133003174191143),(1559,1157562007659872340),(1565,131956831232041),(1567,193520556679197),(1594,1819512527802261548),(1624,120960037912749),(1629,9150287705672744869909),(1632,5829873772402676318229),(1641,508940844431228945),(1642,2031703),(1645,15435751478),(1648,122059683774639),(1651,14906410425567597264951),(1652,8265145769249046364316),(1655,16643981399),(1668,175929444253713),(1674,1117024664285020265),(1680,1117014217918627960),(1704,12819210398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751764 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x17fc2fe824f01c5 0x46002828d008a 0x59c0958ce10011 0xfdc019c00512d2) (w 0x8c4281801112d6 0x1144478023113a 0x1fa2008c00503ea 0x65c208803f0cfe)) (q (w 0x1a3434b86a30e6a 0xd24084812d149a 0x18040dd8b3a807f 0x9ac01f80c103fe) (w 0x177c25486350b76 0x334c28481290926 0x14c415683490212 0x1f8c4608025016e))) (q (q (w 0x2274006800f10ba 0x144022888f0046 0x1834021404b800a 0x31c36c869716ba) (w 0x26041d48735003a 0xab4125830f0096 0x2dc46385310562 0x223c01287e30212)) (q (w 0x105c42e88c1008a 0x5b400681f5001e 0x10e00280510462 0x16f42dd85030065) (w 0x8c44e84a90c6a 0x141188045111e 0x28d404080868097 0xa9c037809500f6)))) (q (q (q (w 0x31d4197835f0616 0x6fc36e8ce706ca 0x40c52f86650122 0x11443c18059074a) (w 0x4fc4f1812d0ef2 0x4a424985df1182 0xa340b684170a12 0x223c00e8023113a)) (q (w 0x1cd434b86ef008a 0x1cbc3a8872b11fa 0x191a00ec0051302 0x38c029855301ea) (w 0x140c008847510ce 0x7406081ff0c02 0x8c4021828d0096 0x124c2ef885d004a))) (q (q (w 0x14240068129001e 0x1144478023113a 0x46002805103ea 0x1cd433286ef1519) (w 0xea44c0805d0206 0x32ec258810513c6 0x4a401280110f86 0x2304022888f001a)) (q (w 0x3c028841710ba 0x7ec0ef810e8023 0x8c4213860103de 0x227420b85090926) (w 0x1a4022888f0046 0x44184800f0b02 0x1400680510252 0x1f0c65d80c8803b))))) (q (q (q (q (w 0x1144478025003a 0x44007885d1182 0x36028800d0252 0x55a007c9190729) (w 0x2dbc2a483df19d2 0xa74058822d0462 0x142429788f3185e 0x4600280450b22)) (q (w 0x2d200ec2890401 0x1c1c540438c92 0x3400280110046 0x1c018800c800f) (w 0x18440228470800f 0x11400e4011801a 0x12c4225401d800a 0x15243c2828306e2))) (q (q (w 0x7431482310a86 0xc7c1cd80b5082e 0x8c1ca81f50166 0x1b2018c0050c22) (w 0x12e32480a30952 0x145a027c5df082e 0x44c4ad89010036 0x171437486ed022a)) (q (w 0x2ff429880930672 0x83c20b82b50692 0x30ec15a804e8037 0x401183950062) (w 0x442ef800d0c22 0xc7c00e4011800e 0x7600281f50166 0x4400689550159)))) (q (q (q (w 0x1844000800f000a 0x8c1c54011801a 0xc605b88c68047 0x10c61d82b50095) (w 0x183444384170046 0x177c0068001008a 0xdc456b4043800e 0x1ec41ff85491302)) (q (w 0x4400382310c52 0x187c00e8043109a 0xc7c059804503ea 0x8a008c005001a) (w 0x11442685df0096 0x442a856b082e 0x1c00882b5001a 0xf444740078086))) (q (q (w 0x4600281ce801b 0x80200ec00503dd 0x1407c4043800a 0x13e00280e68097) (w 0x3ea029c00501dd 0x140f54059800a 0x1b6002823080d7 0x91a037c0050469)) (q (w 0x140624071800a 0x1ee002828c80ef 0x33a040c0050521 0x141494087800a) (w 0x246002824a8117 0xafa049c0050aed 0x140c04095800a 0x27e00282d88137)))))) (q (q (q (q (q (w 0x4aa051c0050201 0x1417340a9800a 0x2b600282e88157 0xbc2057c00502a9) (w 0x1417e40b1800a 0x2e6002814a816b 0x69205dc005062d 0x1407540c1800a)) (q (w 0x31e0028304818b 0x7d2059c0050165 0x1410340c9800a 0x33e00281f2819b) (w 0x75a033c00500cd 0x1401b40d1800a 0x34e0028150806f 0x62206ac0050321))) (q (q (w 0x140e540d7800a 0x401e88a8800b 0x183400380451142 0x259404788ba81bb) (w 0x14406e860d066e 0x401e88c4811f 0x114306808f1172 0x37e03f87d6811f)) (q (w 0x213a050c4830141 0x259404240e18c16 0x214401e885d0002 0x1c022808f10b6) (w 0x36665d80d8811f 0x227203cc0791151 0x14c26440e3807a 0x13bc326818d015a)))) (q (q (q (w 0x3243d280cd090a 0x14444e800700f2 0x2b6002807880a7 0x12a456840c9800e) (w 0x193405781690fc6 0x4a4022800d1976 0x227427780530192 0x183c003807900a2)) (q (w 0x26c4003839d00a7 0x14e029831f0166 0xe4a064c55700f1 0x15c45d40e58a96) (w 0x1c064805101ca 0x38e307804501c6 0x11e1a689f9008d 0x38c06e80c10091))) (q (q (w 0x183402387da81cb 0x68c03481990382 0x177c32884830002 0x42417d404780be) (w 0x39e19887d3041e 0xad452a807f1981 0x1f6a03fc0690252 0x1fc10788a315a2)) (q (w 0x4a4308800101ce 0x11c15a805f0952 0x374072809d0682 0x114047805301c6) (w 0x11e19b80dd015e 0x114050803d10b9 0x14e003804710a2 0x1e4402d80c110b9))))) (q (q (q (q (w 0x214404785df008a 0x68a02dc007008e 0x4c452d80ff0776 0x277c27781290266) (w 0x17c32182b50682 0x13bc42e84830ca2 0x214423485df00e6 0x23c022884d000e)) (q (w 0x16c029804700d2 0x21740008084800f 0x1e023800707d6 0x532005c00b10b9) (w 0x10a022c04f00b2 0x10e063814d019e 0x2cea023c0930ae5 0x13e00384370116))) (q (q (w 0x2312029c779017d 0x10ba02cc39501ee 0x27c4d1405b8a96 0x176c069863d0012) (w 0x17e06b80d50c96 0x1b405880670085 0x28a03fc0c5019a 0x61c03e800909fa)) (q (w 0x1f61f7864b0102 0x23da02fc08700bd 0x260420985150956 0x2b141dc4081882e) (w 0x1a5c47e889906e6 0xddc04087350e56 0x16e02d83688103 0x35a042c01f17c9)))) (q (q (q (w 0x16c45d80878b96 0x2f4690408b913a 0x227421b8ac30136 0x22c03f408f8f4a) (w 0x24cc3e1407f8f4a 0x23c198807f013b 0x16c45d88c51166 0x1fe00380850116)) (q (w 0x1fc02bc05700f1 0x21444e805b1176 0x22e042808a80ff 0x354432385c301b5) (w 0x56a047c0071166 0x218c047819f065a 0x2d041f0818f0006 0xdc42d38c1f147e))) (q (q (w 0x135405d809700da 0x10dc02d88bb016a 0x2e403c84170096 0x22c44e8d15118a) (w 0x1caa001c007010a 0x12e2578ae306f6 0x10442728aeb0e69 0x12ac585803e811f)) (q (w 0xfe0848349011e 0xfc4e282d31271 0xab4048830f011e 0xd7c131806300ba) (w 0xc405b835d12c2 0x105c1bb81090692 0x18465840318096 0x25a41f480a90012))))))) (q (q (q (q (q (q (w 0xc43f180810292 0x23040128d1500da 0x227445d885d1166 0x5b404588c500fe) (w 0x16c04280030662 0x23a001c0ad000e 0x3f2010c02102de 0x1cd406580c30d2e)) (q (w 0x1b0c01089810752 0x14c41958325055a 0xd240848417118e 0x15406182128043) (w 0x2d7409687e50082 0x1b9437488dd0d22 0x3422010c1090042 0x14e43c1806b075e))) (q (q (w 0x10b446984a7014a 0x9c400b802b0012 0xf841f481c704be 0x307c1b88a3f1682) (w 0x18d42328c230b4e 0x22cc25484b3095a 0x2fcc022814900ee 0x843f18503086e)) (q (w 0x1f0c68a802f00f2 0x1fc04588c50006 0x22ec01288c110ba 0x1c042889d00b6) (w 0x4c402e865e8013 0x43423940178752 0x260439a8697002e 0x23040128a8d0012)))) (q (q (q (w 0x1fc00187c310ba 0x22740178079082e 0x26042808b118a 0x12a4256840f11ed) (w 0x240461f89810a2a 0x2437486ed12b6 0x1f8c2818bf3008a 0xbc03c84170042)) (q (w 0x21744608025086e 0x1f0c462805b1176 0x1fc0458d150006 0x260038085113a) (w 0x32ec1bb845500ad 0x22ec45980090662 0x1fc094889d00b6 0xc3e1808b118a))) (q (q (w 0x21743078007010a 0x33a40d94003810a 0x1924319893d0786 0x3c01c80028013) (w 0x5e00186110002 0x1844550860f1585 0x1e443cb80030166 0xbd40374021802e)) (q (w 0x105c499878500da 0x2fdc324879b06ee 0x2cc12487a30046 0x84003879d0006) (w 0x11fc00c4017802e 0x6600180b31542 0xc4268001168d 0x180407940198032))))) (q (q (q (q (w 0x344135886d003a 0x24f4021806104a2 0x1b4058806f1022 0xc32480b30492) (w 0x29c378401d800e 0x111400e87c102fa 0x92400c80230a12 0x8600b80030166)) (q (w 0x116c3d38cc100a5 0x1bbc34b88d3118e 0xa0428a87350e56 0xc8403b84db0a06) (w 0x105c00e800902fa 0x940008021005a 0x5c28484450252 0x2cc12480190046))) (q (q (w 0x1ec2004c0070006 0x214c42d8933003a 0x2cc01182490012 0x2600380190006) (w 0x2cc0008bf707c5 0x5e19b80030012 0x21544288bf701c1 0x2cc0008009002e)) (q (w 0x183c04940038006 0x24a004c0070006 0x123401b40178c0e 0x217430780588033) (w 0x1243d240198032 0x6602880190f22 0x1d9434b802915d1 0x7c03e80030fd6)))) (q (q (q (w 0x866778092803b 0x336a011c0070006 0x24c01180010012 0x30aa004c003000e) (w 0x214445480df0002 0x7400180690012 0x11c2004c07d0032 0x2400cc84d007a)) (q (w 0x1c4000823e8013 0x1e8c0418ac3118a 0x765068003000e 0x24453888d002e) (w 0x231200bc0070006 0x740498017004e 0xc00488a7111a 0x4c1ca4009800e))) (q (q (w 0x3043cb401380ca 0x11a45bc4017801a 0x3045f2401d8026 0xec3d2402388d2) (w 0x24009801d0046 0x13c0d382328027 0x5c423e84ef03b2 0x7609483ad0ca6)) (q (w 0x14400e860f0015 0x2e00480130032 0x4328823f1321 0x20a009c003000e) (w 0x223400988c5100a 0x262004c0090016 0x2e001801f0112 0xd2445d80ff0671)))))) (q (q (q (q (q (w 0x543f180bd09ea 0x2b0c21b809b11ce 0x177c00587a5113a 0x1cc42e400b8006) (w 0x240648cd50016 0x8fc5f1800e8017 0x177c00580010c22 0x2e00180070012)) (q (w 0xc02880211151 0x2f8c448400f800e 0x246400180070126 0x2c0078001047e) (w 0x1c00180090bbe 0x1c04980788017 0x2c00c400f8006 0x144017889c8017))) (q (q (w 0x36006800b19aa 0x242ef8013002d 0x4a00ac00d0016 0x2fe40c140178bbe) (w 0x34000823f0016 0xc00a80090bbe 0x2c0048017000e 0x4c5204015801a)) (q (w 0x2c006801508d2 0x1114004c0090bbe 0x2c01e821c8017 0x240403a400d810e) (w 0x1ba437684ab12b6 0x14c400d804b145e 0xad42bd83770692 0x4e0018009082e)))) (q (q (q (w 0x12a425880ab0f85 0x24003803d0f4a 0x6bc3c140158016 0xcc1a08011083a) (w 0x1ffc0a683870882 0x47c281806d00ce 0x1e940de80c5002a 0x1c01e889d00f6)) (q (w 0x4c3f1809d0016 0x21f4460800d118a 0xf444e88b310ba 0x3c003800b0012) (w 0x183c005803d1152 0x3e005803d10ba 0xb6c11c85d50099 0x46003800f0c9a))) (q (q (w 0x1e92002c005001d 0x1fec242834101b2 0x231415a800f0022 0xc002803d001a) (w 0x165f2800b0012 0x404680930405 0xc234864f012a 0x28da004c005000e)) (q (w 0x240028001047e 0x11a004c0070006 0x1c00184690002 0x1e42005c00107c6) (w 0xc00388510126 0x340058004801b 0x17a004c4690012 0x1c002800113de))))) (q (w 0x245fc8001047e 0xe0038003000a 0xc01a4007866e 0x40038855000a) (w 0xa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h64 h91 h100 h122 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751764 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z931,(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨⟨Z284,Z4114,Z284,Z284⟩,Z1129,Z2253,Z3397⟩,⟨Z513,Z1436,Z2426,Z3658⟩,⟨Z706,Z1755,(R u36 Z2666 36),Z3914⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4023,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z988 u91 91),Z2046,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,(R u85 Z1170 85),(R u101 Z2311 101),Z3458⟩,⟨Z547,Z1500,Z2482,Z3750⟩,⟨Z752,(R Z1813 u100 100),(R u101 (R u85 Z2736 85) 101),Z3935⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4043,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1039,(R u121 Z2109 121),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,Z1220,Z2362,Z3519⟩,⟨Z610,Z1553,(R Z2588 u122 122),Z3816⟩,⟨Z807,(R u101 Z1894 101),Z2802,Z3957⟩⟩,⟨⟨⟨Z155,Z4082,Z155,Z155⟩,(R u21 Z1077 21),(R Z2166 u122 122),Z3322⟩,⟨Z489,Z1316,Z2387,Z3608⟩,⟨Z656,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2646 u123 123),Z3862⟩,⟨Z894,(R u101 Z1937 101),(R Z2880 u64 64),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,Z941,Z2009,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z288,Z4118,Z288,Z288⟩,(R u21 Z1133 21),Z2261,Z3422⟩,⟨Z518,(R (R Z1445 u91 91) u96 96),Z2435,Z3665⟩,⟨Z719,(R Z1760 u100 100),Z2677,Z3920⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,Z996,Z2053,(R u126 Z3199 126)⟩,⟨⟨Z404,Z4138,Z404,Z404⟩,(R u32 Z1187 32),Z2329,Z3488⟩,⟨Z565,(R u32 Z1512 32),Z2487,Z3756⟩,⟨Z761,(R u36 Z1841 36),Z2765,Z3941⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4051 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1057 21),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u127 (R u126 Z3291 126) 127)⟩,⟨Z469,(R Z1229 u96 96),Z2368,Z3525⟩,⟨Z615,(R u32 Z1559 32),(R Z2593 u122 122),Z3824⟩,⟨Z814,(R u101 (R Z1904 u69 69) 101),(R Z2832 u63 63),Z3963⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4086,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1083 21),Z2170,Z3328⟩,⟨Z496,Z1328,Z2409,Z3616⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1692 65) 101),Z2651,Z3868⟩,⟨Z903,Z1958,(R Z2885 u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,Z946,Z2019,Z3052⟩,⟨⟨(R Z323 u5 5),Z4124,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1156 85),(R Z2271 u100 100),Z3434⟩,⟨Z522,(R u21 Z1461 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3708⟩,⟨Z723,(R u36 Z1771 36),Z2684,(R Z3924 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4031,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1014 u28 28),(R Z2060 u100 100),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1197 32),Z2342,Z3505⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1532,Z2560,Z3762⟩,⟨Z767,(R u37 Z1873 37),(R u126 Z2790 126),(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4056 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R (R Z2143 u44 44) u58 58),(R u127 Z3296 127)⟩,⟨Z473,(R Z1282 u91 91),(R u126 Z2372 126),Z3568⟩,⟨Z622,(R u127 Z1599 127),Z2623,Z3829⟩,⟨Z830,(R u37 Z1909 37),(R u127 Z2840 127),Z3968⟩⟩,⟨⟨⟨Z175,Z4090,Z175,Z175⟩,(R u85 Z1106 85),Z2201,Z3339⟩,⟨Z500,(R Z1339 u122 122),Z2415,Z3620⟩,⟨Z690,Z1712,(R u36 Z2657 36),Z3897⟩,⟨Z922,(R u37 Z1969 37),Z2906,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u36 Z2029 36),Z3097⟩,⟨⟨Z343,Z4128,Z343,Z343⟩,(R u85 Z1166 85),(R u37 Z2285 37),Z3446⟩,⟨Z539,(R u85 Z1484 85),Z2462,Z3716⟩,⟨(R Z747 u16 16),Z1808,(R Z2696 u100 100),Z3930⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4039,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1020,(R u121 Z2096 121),(R u127 Z3245 127)⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1202 32),Z2356,Z3512⟩,⟨Z599,(R u126 Z1544 126),(R Z2567 u58 58),Z3780⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),(R u126 Z2794 126),Z3951⟩⟩,⟨⟨⟨Z141,(R Z4060 u91 91),Z141,Z141⟩,(R u85 Z1069 85),Z2154,(R u126 Z3304 126)⟩,⟨Z479,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2377,Z3579⟩,⟨Z647,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2641 u123 123),Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z2851,Z3973⟩⟩,⟨⟨⟨Z184,Z4095,Z184,Z184⟩,(R u85 Z1110 85),(R Z2221 u123 123),Z3375⟩,⟨Z504,(R u59 Z1361 59),(R u127 Z2420 127),Z3651⟩,⟨Z700,(R u36 Z1727 36),(R u36 Z2661 36),Z3908⟩,⟨Z926,(R u101 Z1986 101),Z2910,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,(R u101 Z1997 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z285,Z4115,Z285,Z285⟩,(R u21 Z1130 21),Z2255,Z3403⟩,⟨Z515,Z1440,(R u127 Z2427 127),Z3660⟩,⟨Z707,Z1756,(R u36 Z2667 36),Z3915⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,Z2047,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,(R u85 Z1171 85),(R u101 Z2317 101),Z3460⟩,⟨Z551,(R u32 Z1501 32),Z2484,Z3752⟩,⟨Z753,(R Z1814 u100 100),(R u101 (R u85 Z2742 85) 101),Z3936⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1040,Z2112,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z460,Z4157,Z460,Z460⟩,Z1221,(R u126 Z2365 126),Z3521⟩,⟨Z612,(R u32 Z1554 32),(R Z2589 u122 122),Z3817⟩,⟨Z808,(R u101 Z1895 101),Z2806,Z3958⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4083,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1078 21),(R Z2167 u122 122),Z3323⟩,⟨Z491,Z1317,Z2389,Z3613⟩,⟨(R Z665 u69 69),Z1659,Z2647,Z3863⟩,⟨Z896,(R u101 Z1938 101),(R Z2881 u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,Z943,Z2011,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z290,Z4119,Z290,Z290⟩,(R u21 Z1140 21),Z2262,Z3427⟩,⟨Z519,Z1447,Z2437,Z3666⟩,⟨Z720,(R Z1761 u100 100),Z2678,Z3921⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,Z2057,(R u126 Z3200 126)⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,Z1189,Z2330,Z3495⟩,⟨(R (R Z587 u16 16) u44 44),(R u32 Z1514 32),(R u121 Z2516 121),Z3759⟩,⟨Z762,(R (R u36 Z1842 36) u44 44),Z2766,Z3942⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4052 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u127 (R u126 Z3292 126) 127)⟩,⟨Z470,(R u121 Z1268 121),(R u126 Z2369 126),Z3563⟩,⟨Z616,(R u32 Z1561 32),Z2594,Z3825⟩,⟨Z816,Z1905,(R u127 Z2837 127),Z3964⟩⟩,⟨⟨⟨Z162,Z4087,Z162,Z162⟩,(R u21 Z1085 21),Z2188,Z3331⟩,⟨Z497,(R Z1336 u122 122),(R u127 Z2411 127),Z3617⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1698 65) 101),(R u36 Z2653 36),Z3875⟩,⟨Z904,(R u37 Z1959 37),Z2886,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,(R u36 Z2022 36),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z331,Z4125,Z331,Z331⟩,(R u85 Z1157 85),(R Z2275 u100 100),Z3436⟩,⟨Z524,(R u85 Z1475 85),(R (R Z2459 u16 16) u64 64),Z3712⟩,⟨Z724,(R u36 Z1773 36),Z2686,Z3926⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4034 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1015 u28 28),(R Z2062 u100 100),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4145,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u32 Z1199 32),Z2344,Z3508⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u126 Z1533 126),(R (R Z2562 u49 49) u58 58),Z3763⟩,⟨Z771,(R u37 Z1878 37),Z2791,Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4057 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),Z2144,(R u127 Z3298 127)⟩,⟨Z474,Z1288,Z2373,Z3569⟩,⟨(R Z643 u5 5),(R (R Z1600 u91 91) u96 96),Z2626,Z3830⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),(R u127 Z2841 127),Z3970⟩⟩,⟨⟨⟨Z178,Z4091,Z178,Z178⟩,(R u85 Z1107 85),(R Z2217 u123 123),Z3341⟩,⟨Z501,(R Z1340 u122 122),(R u127 Z2416 127),Z3644⟩,⟨(R Z694 u16 16),(R u36 Z1723 36),Z2658,Z3900⟩,⟨Z923,(R u37 Z1970 37),Z2907,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4018 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,Z972,(R u36 Z2030 36),Z3098⟩,⟨⟨Z344,Z4129,Z344,Z344⟩,(R u85 Z1167 85),(R u37 Z2291 37),Z3447⟩,⟨Z542,(R u85 Z1487 85),Z2470,Z3742⟩,⟨(R Z748 u16 16),Z1809,(R Z2698 u100 100),Z3931⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4040,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1026,(R u121 Z2100 121),(R u127 Z3246 127)⟩,⟨⟨(R u65 Z449 65),Z4151,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,(R u126 Z2358 126),Z3514⟩,⟨Z603,(R u126 Z1545 126),Z2573,Z3782⟩,⟨Z776,(R u101 Z1889 101),(R u126 Z2796 126),Z3952⟩⟩,⟨⟨⟨Z149,(R Z4061 u91 91),Z149,Z149⟩,(R u85 Z1073 85),Z2156,Z3307⟩,⟨Z484,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2382,Z3598⟩,⟨Z648,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2642 u123 123),Z3859⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1934 101),(R u127 Z2852 127),Z3974⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4096,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1111 85),(R Z2222 u123 123),Z3380⟩,⟨Z505,(R (R Z1362 u25 25) u28 28),Z2421,Z3653⟩,⟨Z702,(R u36 Z1728 36),(R u36 Z2663 36),Z3909⟩,⟨Z927,(R u101 Z1987 101),Z2911,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,Z934,(R u101 Z1998 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z286,Z4116,Z286,Z286⟩,(R u21 Z1131 21),Z2256,Z3412⟩,⟨Z516,(R (R Z1441 u91 91) u96 96),(R u127 Z2428 127),Z3661⟩,⟨Z709,Z1758,Z2674,Z3918⟩⟩,⟨⟨⟨Z61,Z4025,Z61,Z61⟩,Z990,Z2051,(R Z3103 u123 123)⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,Z1180,(R u101 Z2320 101),Z3465⟩,⟨Z556,(R u32 Z1503 32),Z2485,Z3754⟩,⟨Z754,(R u36 Z1834 36),(R u101 (R u85 Z2745 85) 101),Z3937⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1041,Z2117,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z462,Z4162,Z462,Z462⟩,Z1224,Z2366,Z3522⟩,⟨Z613,(R u32 Z1556 32),(R Z2591 u122 122),Z3822⟩,⟨Z810,(R u101 Z1896 101),Z2812,Z3961⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4084,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1079 21),(R Z2168 u122 122),Z3325⟩,⟨Z492,Z1325,Z2391,Z3614⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1666 1) 37),Z2648,Z3864⟩,⟨Z898,(R u101 Z1939 101),(R Z2883 u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,Z944,(R u36 Z2016 36),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z293,Z4120,Z293,Z293⟩,(R u21 Z1142 21),Z2265,Z3432⟩,⟨Z520,(R u21 Z1449 21),(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨Z721,Z1765,Z2680,Z3922⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1011 u28 28),(R Z2058 u100 100),(R u126 Z3204 126)⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,(R u32 Z1191 32),Z2333,Z3496⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1517,Z2537,Z3760⟩,⟨Z764,(R (R u36 Z1843 36) u44 44),(R Z2777 u62 62),Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4054 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u127 (R u126 Z3293 126) 127)⟩,⟨Z471,(R u121 Z1271 121),Z2370,Z3564⟩,⟨Z617,(R Z1579 u63 63),Z2613,Z3827⟩,⟨Z818,(R u37 Z1907 37),Z2838,(R Z3965 u91 91)⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,(R u21 Z1086 21),(R (R Z2192 u41 41) u44 44),Z3334⟩,⟨Z498,(R Z1337 u122 122),Z2413,Z3618⟩,⟨Z671,(R u101 (R u65 Z1703 65) 101),Z2654,Z3881⟩,⟨Z906,(R u37 Z1960 37),Z2887,(R Z3985 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z962,Z2025,Z3095⟩,⟨⟨Z334,Z4126,Z334,Z334⟩,(R u85 Z1158 85),Z2276,Z3437⟩,⟨Z529,(R u85 Z1478 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3713⟩,⟨Z743,(R u36 Z1774 36),Z2688,Z3927⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,(R Z2063 u100 100),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1200 32),(R Z2353 u62 62),Z3509⟩,⟨Z594,(R u126 Z1536 126),(R (R Z2563 u49 49) u58 58),Z3764⟩,⟨Z772,(R u37 Z1879 37),Z2792,Z3948⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4058 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),Z2145,(R u126 Z3301 126)⟩,⟨Z475,Z1305,(R u126 Z2374 126),Z3570⟩,⟨(R Z644 u5 5),(R u32 Z1608 32),Z2630,Z3831⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R u127 Z2849 127),Z3971⟩⟩,⟨⟨⟨Z179,Z4092,Z179,Z179⟩,(R u85 Z1108 85),(R Z2219 u123 123),Z3352⟩,⟨Z502,Z1358,Z2417,Z3645⟩,⟨(R Z697 u16 16),(R u36 Z1724 36),(R u36 Z2659 36),(R Z3902 u91 91)⟩,⟨Z924,(R u37 Z1972 37),Z2908,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,Z2031,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z352 u69 69),Z4130,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1168 85),(R u101 Z2304 101),Z3454⟩,⟨Z543,(R u85 Z1490 85),Z2478,Z3746⟩,⟨(R Z749 u16 16),Z1810,(R u37 (R u21 Z2710 21) 37),Z3932⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4041,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1037,(R u121 Z2102 121),(R u127 Z3257 127)⟩,⟨⟨(R u65 Z450 65),Z4154,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,Z2359,Z3515⟩,⟨Z605,(R u126 Z1546 126),Z2579,Z3783⟩,⟨Z804,(R u101 Z1890 101),(R u126 Z2797 126),Z3953⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4062 u91 91),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 (R Z1075 u69 69) 85),Z2161,Z3319⟩,⟨Z486,(R (R Z1314 u28 28) u58 58),Z2383,Z3601⟩,⟨Z651,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2644 u123 123),Z3860⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1935 101),Z2855,Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4097,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1112 85),Z2250,Z3384⟩,⟨Z506,Z1434,(R u127 Z2424 127),Z3654⟩,⟨Z703,Z1729,(R u36 Z2664 36),Z3910⟩,⟨Z929,(R u101 Z1988 101),(R u121 Z2942 121),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,Z936,(R u101 Z2000 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z287,Z4117,Z287,Z287⟩,(R u21 Z1132 21),Z2259,Z3417⟩,⟨Z517,(R (R Z1442 u91 91) u96 96),Z2430,Z3663⟩,⟨Z718,(R Z1759 u100 100),Z2675,Z3919⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4026,(R u65 Z63 65),(R u65 Z63 65)⟩,Z995,Z2052,(R u126 Z3198 126)⟩,⟨⟨Z403,Z4137,Z403,Z403⟩,Z1182,(R Z2325 u125 125),Z3467⟩,⟨(R Z559 u91 91),(R u32 Z1511 32),Z2486,Z3755⟩,⟨Z756,(R (R u36 Z1839 36) u44 44),Z2753,Z3940⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),Z2135,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨Z463,Z1227,(R u126 Z2367 126),Z3524⟩,⟨Z614,(R u32 Z1558 32),(R Z2592 u122 122),Z3823⟩,⟨Z812,(R u101 Z1898 101),Z2813,Z3962⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4085,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1080 21),(R Z2169 u122 122),Z3327⟩,⟨Z495,Z1326,(R Z2408 u63 63),Z3615⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1672 1) 37),(R u36 Z2650 36),Z3866⟩,⟨Z899,(R u101 Z1941 101),(R Z2884 u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,(R u36 Z2017 36),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z300,Z4121,Z300,Z300⟩,(R u21 Z1144 21),Z2268,Z3433⟩,⟨Z521,(R u21 Z1455 21),(R (R Z2457 u16 16) u44 44),Z3670⟩,⟨Z722,(R u36 Z1770 36),Z2682,Z3923⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1013 u28 28),(R Z2059 u100 100),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1193 32),Z2340,Z3500⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1525 u62 62),Z2541,Z3761⟩,⟨Z766,(R (R u36 Z1844 36) u44 44),(R Z2778 u62 62),Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4055 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1061 85),(R (R Z2142 u41 41) u58 58),(R u127 Z3295 127)⟩,⟨Z472,(R u121 Z1280 121),(R u126 Z2371 126),Z3566⟩,⟨Z618,(R u127 Z1595 127),Z2621,Z3828⟩,⟨Z821,(R u37 Z1908 37),Z2839,Z3967⟩⟩,⟨⟨⟨Z173,Z4089,Z173,Z173⟩,(R u85 Z1104 85),Z2198,Z3337⟩,⟨Z499,(R Z1338 u122 122),(R u127 Z2414 127),Z3619⟩,⟨Z681,(R u101 (R u65 Z1704 65) 101),(R u36 Z2655 36),Z3896⟩,⟨Z920,(R u37 Z1962 37),Z2897,(R Z3986 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,Z968,(R u36 Z2028 36),Z3096⟩,⟨⟨Z335,Z4127,Z335,Z335⟩,(R u85 Z1159 85),(R u37 Z2278 37),Z3439⟩,⟨Z538,(R u85 Z1481 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3715⟩,⟨(R Z745 u16 16),Z1791,Z2691,Z3929⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,Z1019,(R u121 Z2093 121),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1201,(R Z2354 u62 62),Z3510⟩,⟨Z597,Z1543,(R (R Z2565 u49 49) u58 58),Z3776⟩,⟨Z773,(R u37 Z1882 37),(R u126 Z2793 126),Z3950⟩⟩,⟨⟨⟨Z139,(R Z4059 u91 91),Z139,Z139⟩,(R u85 Z1068 85),Z2148,(R u126 Z3302 126)⟩,⟨Z478,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u126 Z2375 126),Z3572⟩,⟨Z645,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2639,Z3832⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1915 37),(R u127 Z2850 127),Z3972⟩⟩,⟨⟨⟨Z181,Z4093,Z181,Z181⟩,(R u85 Z1109 85),(R Z2220 u123 123),Z3357⟩,⟨Z503,(R u59 Z1360 59),(R u127 Z2418 127),Z3649⟩,⟨Z698,(R u36 Z1726 36),Z2660,Z3904⟩,⟨Z925,(R u101 Z1985 101),Z2909,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4021,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z983 u91 91),Z2045,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z378 u16 16),Z4133,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1169 85),(R u101 Z2307 101),Z3456⟩,⟨Z545,(R Z1496 u125 125),Z2479,Z3747⟩,⟨Z751,Z1811,(R u37 (R u21 Z2716 21) 37),Z3933⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,(R u121 Z2106 121),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,Z1218,(R u126 Z2361 126),Z3517⟩,⟨Z608,(R Z1547 u96 96),Z2586,Z3810⟩,⟨Z805,(R u101 Z1891 101),(R u126 Z2799 126),Z3954⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4081,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1076,(R Z2164 u122 122),Z3321⟩,⟨Z488,Z1315,Z2386,Z3602⟩,⟨Z654,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2645 u123 123),Z3861⟩,⟨Z883,(R u101 Z1936 101),Z2859,Z3976⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4098,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1128,Z2252,Z3390⟩,⟨Z512,Z1435,(R u127 Z2425 127),Z3656⟩,⟨Z704,Z1732,Z2665,Z3911⟩,⟨Z930,(R u101 Z1995 101),(R u121 Z2943 121),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
