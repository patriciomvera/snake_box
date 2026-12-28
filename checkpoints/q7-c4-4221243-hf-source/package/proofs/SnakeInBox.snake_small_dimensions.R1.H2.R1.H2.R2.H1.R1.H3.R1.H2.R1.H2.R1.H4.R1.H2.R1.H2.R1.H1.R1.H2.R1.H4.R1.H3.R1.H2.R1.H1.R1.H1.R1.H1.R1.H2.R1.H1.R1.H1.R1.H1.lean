import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3441009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876603) (lf 15906611405) (lf 69826572574823)) (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607889) (lf 186923151294484) (lf 17114783927)) (node (node (lf 1269787) (lf 11274838056) (lf 1269787) (lf 1269787)) (lf 139100905971885) (lf 69825364418591) (lf 3391763)) (node (node (lf 123708011454623) (lf 2064579) (lf 123708011454623) (lf 123708011454623)) (lf 1026932878448541828) (lf 9076870068535266394310) (lf 3375433))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 16040730831) (lf 140203773452495)) (node (node (lf 7674638256168252850312) (lf 10940039198) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661720085) (lf 5973286937) (lf 139105067049149)) (node (node (lf 121506572230797) (lf 109963242962996) (lf 121506572230797) (lf 121506572230797)) (lf 106115691307167) (lf 106390194929471084095537232) (lf 3326235)) (node (node (lf 55528357437477) (lf 1925206) (lf 55528357437477) (lf 55528357437477)) (lf 44535120453701) (lf 62129453998121) (lf 3342673))) (node (node (node (lf 4764917767) (lf 9664380944) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 53331750395921) (lf 111225898279995991730552880)) (node (node (lf 1677893637) (lf 11274616867) (lf 1677893637) (lf 1677893637)) (lf 1499289) (lf 14967070875) (lf 140203773386943)) (node (node (lf 122606218076311) (lf 15302312036) (lf 122606218076311) (lf 122606218076311)) (lf 35738221944865) (lf 1013430876934635680) (lf 3506473)) (node (node (lf 56628003282983) (lf 139653278580836) (lf 56628003282983) (lf 56628003282983)) (lf 8560226109437932765320) (lf 16175145161) (lf 3342685))) (node (node (node (lf 22541666230281) (lf 10201096216) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 123709085556881) (lf 811059)) (node (node (lf 10256777031044682629126) (lf 15301640227) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824091) (lf 139103322218653) (lf 3285391)) (node (node (lf 35736342732825) (lf 131954281152576) (lf 35736342732825) (lf 35736342732825)) (lf 1614019) (lf 130307766132901) (lf 3277117)) (node (lf 26940786663433) (lf 1925327) (lf 13429734148749316948012) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 1695823) (lf 69826572574767)) (node (node (lf 87420906365063) (lf 13087506460) (lf 87420906365063) (lf 87420906365063)) (lf 3959857203) (lf 12617996333166656798742) (lf 16510681304)) (node (node (lf 10404369013426501148690) (lf 123156577386536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9298023808194401697964) (lf 123710025097375) (lf 3277079)) (node (node (lf 8265006124671490523280) (lf 123158724870216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 47833655336967) (lf 9076870068535266164902) (lf 3490121))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 13893165199) (lf 8855513644349823500462)) (node (node (lf 10109040946669330530323) (lf 105563719991326) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 11363464594523139899412) (lf 15101272217) (lf 139104999932092)) (node (node (lf 6936696433977169445004) (lf 126455917625396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551866551) (lf 106390194929471083827036192) (lf 3359007)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 99135754527527676485877828) (lf 15638257893) (lf 3473749))) (node (node (node (lf 13355786375) (lf 15771762704) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 101553310987325458780586000) (lf 132507192107185)) (node (node (lf 3557007381) (lf 1490979) (lf 3557007381) (lf 3557007381)) (lf 1581225) (lf 1810525) (lf 1148555359906676926)) (node (node (lf 8191210140627843104918) (lf 16107618416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11806492703664705601584) (lf 15504023779) (lf 3260715)) (node (node (lf 10847144907794593103878) (lf 16913317990) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 647245) (lf 8855486620552901755048) (lf 3440993))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 35737416572945) (lf 132506252353681) (lf 2023635)) (node (node (lf 18143619768341) (lf 1925155) (lf 18143619768341) (lf 18143619768341)) (lf 35738222026805) (lf 53332690034775) (lf 3416479)) (node (node (lf 35736342700049) (lf 13423370312) (lf 35736342700049) (lf 35736342700049)) (lf 1613893) (lf 1062975421309026468) (lf 3375425)) (node (lf 10920688686960707141640) (lf 1679437) (lf 132507057823917) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430754) (lf 5436465167) (lf 110620845065368920025317422)) (node (node (lf 113811198828687) (lf 125354795368476) (lf 113811198828687) (lf 113811198828687)) (lf 12550840499) (lf 6510288983) (lf 13946306040904549089338)) (node (node (lf 120407060603027) (lf 15771959336) (lf 120407060603027) (lf 120407060603027)) (lf 35738356146207) (lf 1144037465621479630) (lf 3424537)) (node (node (lf 417827) (lf 15772221512) (lf 417827) (lf 417827)) (lf 98531217785703672605851654) (lf 57731273498697) (lf 3244363))) (node (node (node (lf 13221798021) (lf 9663963152) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 1712209) (lf 62129856946257)) (node (node (lf 29138736029715) (lf 123155906297886) (lf 29138736029715) (lf 29138736029715)) (lf 12819292339) (lf 6376104027) (lf 70927023595583)) (node (node (lf 8117414157133615890572) (lf 16912908340) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200551833759) (lf 123710025179345) (lf 3211559)) (node (node (lf 125905692598437) (lf 131956428636256) (lf 125905692598437) (lf 125905692598437)) (lf 119310502125765) (lf 132506789404841) (lf 3408215))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 132505178595529) (lf 132506789224625)) (node (node (lf 17044108140563) (lf 1335363) (lf 17044108140563) (lf 17044108140563)) (lf 4228358203) (lf 6510321693) (lf 70927023611969)) (node (node (lf 1318945) (lf 13087801408) (lf 1318945) (lf 1318945)) (lf 11806492703664571285536) (lf 57731139018789) (lf 3522863)) (node (node (lf 100617059360903) (lf 2064491) (lf 100617059360903) (lf 100617059360903)) (lf 876635) (lf 1007723) (lf 3539297))) (node (node (node (lf 110511187370117) (lf 15771828248) (lf 110511187370117) (lf 110511187370117)) (lf 132503030849705) (lf 119860928987282) (lf 2056371)) (node (node (lf 10330573015638421454868) (lf 16107462768) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 35738221912093) (lf 69825498701911) (lf 3383707)) (node (node (lf 88521357631641) (lf 15033983072) (lf 88521357631641) (lf 88521357631641)) (lf 6778626117) (lf 61029808136231) (lf 3506497)) (node (lf 10920940892388331913224) (lf 6241755205) (lf 139104127590605) (lf 3178861)))) (node (node (node (node (lf 4630585349) (lf 3309947) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 7449862223) (lf 132507192058031)) (node (node (lf 6493974569610265067656) (lf 131951865233436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 53332287348761) (lf 17114816731)) (node (node (lf 51129237069845) (lf 12215287860) (lf 51129237069845) (lf 51129237069845)) (lf 11732696719070832476190) (lf 53332690051153) (lf 3162395)) (node (node (lf 1466531) (lf 15033172054) (lf 1466531) (lf 1466531)) (lf 927851487757353094) (lf 57731273269289) (lf 3359055))) (node (node (node (lf 2617319431) (lf 12214992912) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 53331750412305) (lf 111225898279995991999184976)) (node (node (lf 15944596496389) (lf 15771877406) (lf 15944596496389) (lf 15944596496389)) (lf 9076653868811560468630) (lf 14967087323) (lf 14093889002893577404478)) (node (node (lf 86441664369572614550765582) (lf 1597622) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1581121) (lf 8302034753247350751392) (lf 3375401)) (node (node (lf 6641602578041397330052) (lf 15301697636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 119310502109321) (lf 132506789388489) (lf 3539287))) (node (node (node (lf 40134925950983) (lf 92369177608216) (lf 40134925950983) (lf 40134925950983)) (lf 26941189333009) (lf 123709085556937) (lf 1085498367650955440)) (node (node (lf 47830433718279) (lf 704547) (lf 47830433718279) (lf 47830433718279)) (lf 12685107379) (lf 123709890977949) (lf 3195139)) (node (node (lf 35736342749209) (lf 125357211287616) (lf 35736342749209) (lf 35736342749209)) (lf 869299194305052832) (lf 13134550210374361710628) (lf 3424565)) (node (node (lf 6715398561535624495238) (lf 16913399920) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1794253) (lf 2056427) (lf 3457381))) (node (node (node (lf 1155085) (lf 86871887822876) (lf 1155085) (lf 1155085)) (lf 106114751766673) (lf 186923151458372) (lf 2089207)) (node (node (lf 14563877015) (lf 17046986878) (lf 14563877015) (lf 14563877015)) (lf 139100906021045) (lf 69825364451415) (lf 3244301)) (node (node (lf 88521357598865) (lf 15436636262) (lf 88521357598865) (lf 88521357598865)) (lf 112713432342661) (lf 13208364209916567142438) (lf 3227973)) (node (lf 11342766217) (lf 14027432133) (lf 8855504637150434525356) (lf 3285391))))) (node (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 14832738445) (lf 62129856897103)) (node (node (lf 112710479126669) (lf 12215091228) (lf 112710479126669) (lf 112710479126669)) (lf 7084346957107568115856) (lf 1531274456746983444) (lf 16577781943)) (node (node (lf 17044376608787) (lf 13087604776) (lf 17044376608787) (lf 17044376608787)) (lf 139100905971869) (lf 140202833862875) (lf 3490067)) (node (node (lf 88521223381137) (lf 17046683715) (lf 88521223381137) (lf 88521223381137)) (lf 1630279) (lf 9076870068535266394278) (lf 3408201))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 14027448463) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 92369580261406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136125476) (lf 53332287234073) (lf 139104127525053)) (node (node (lf 121508719763613) (lf 12080300084) (lf 121508719763613) (lf 121508719763613)) (lf 140200686117039) (lf 106389051217826615441096736) (lf 3440925)) (node (node (lf 29139809902597) (lf 16107044950) (lf 29139809902597) (lf 29139809902597)) (lf 40136939708425) (lf 13282160193960349040712) (lf 3375445))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 62128917192777) (lf 111225898279994892218925104)) (node (node (lf 3556974613) (lf 11275624488) (lf 3556974613) (lf 3556974613)) (lf 1581237) (lf 14698569883) (lf 1148555360443678942)) (node (node (lf 122608365592731) (lf 15436529766) (lf 122608365592731) (lf 122608365592731)) (lf 70922862567457) (lf 1859683) (lf 3522857)) (node (node (lf 56627600613383) (lf 15435915366) (lf 56627600613383) (lf 56627600613383)) (lf 8560262138234951729288) (lf 16175145129) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (lf 26941055115281) (lf 132506252353737) (lf 203417839222834)) (node (node (lf 100615985488019) (lf 15302156388) (lf 100615985488019) (lf 100615985488019)) (lf 16845856923) (lf 139103053652125) (lf 3293443)) (node (node (lf 53328528777241) (lf 16913006656) (lf 53328528777241) (lf 53328528777241)) (lf 1630403) (lf 1062977070778040516) (lf 3309887)) (node (lf 26940786647049) (lf 1794243) (lf 13429720636300764741676) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 5436465223) (lf 62129856700463)) (node (node (lf 96217938927759) (lf 109961632350236) (lf 96217938927759) (lf 96217938927759)) (lf 3557187603) (lf 1540282755513507862) (lf 2056315)) (node (node (lf 87421711769747) (lf 125355600674856) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 140202833862815) (lf 3326231)) (node (node (lf 1335331) (lf 125357748158536) (lf 1335331) (lf 1335331)) (lf 56629748359175) (lf 9076870067985174806694) (lf 3539273))) (node (node (node (lf 13221601413) (lf 83572547584016) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 16040845519) (lf 9372026984762365821102)) (node (node (lf 10403094675) (lf 10603749406) (lf 10403094675) (lf 10403094675)) (lf 1387141674136010772) (lf 14564270233) (lf 1139548160517701820)) (node (node (lf 8117288054694580748428) (lf 12080472116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551866527) (lf 106390194929469984315408416) (lf 3522847)) (node (node (lf 55528357404677) (lf 126458870415456) (lf 55528357404677) (lf 55528357404677)) (lf 99135754527523827993837576) (lf 128108608659657) (lf 3490133))) (node (node (node (lf 11208351879) (lf 131951059927056) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 101553901283135817486237712) (lf 132507191877809)) (node (node (lf 3556941829) (lf 1491107) (lf 3556941829) (lf 3556941829)) (lf 1581209) (lf 6510321755) (lf 1148553160883421374)) (node (node (lf 8191210140627843104910) (lf 2064566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 11806492703664705601568) (lf 8634112179769926238370) (lf 3309867)) (node (node (lf 127005338443943) (lf 139653412798566) (lf 127005338443943) (lf 127005338443943)) (lf 745549) (lf 893035) (lf 3473761))) (node (node (node (lf 79791760605864921497911300) (lf 125354526933016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446953) (lf 8855378520966094717072) (lf 2023603)) (node (node (lf 13745439023113) (lf 1335403) (lf 13745439023113) (lf 13745439023113)) (lf 35738222026781) (lf 69825498701915) (lf 3449251)) (node (node (lf 53328528744465) (lf 704579) (lf 53328528744465) (lf 53328528744465)) (lf 5167980613) (lf 1062977070777794724) (lf 3408193)) (node (lf 10920940892388331929636) (lf 6241787981) (lf 139104396091597) (lf 3260777)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 6375989319) (lf 110621361578709332567638062)) (node (node (lf 1187857) (lf 126454307012636) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 5973401673) (lf 17114833147)) (node (node (lf 102815008776339) (lf 131952670539816) (lf 102815008776339) (lf 102815008776339)) (lf 69823350956079) (lf 1008928926708908190) (lf 3473689)) (node (node (lf 811043) (lf 131954818023496) (lf 811043) (lf 811043)) (lf 127007486189767) (lf 57731273498665) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 10939924496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228259887) (lf 53331750412361) (lf 62129856913457)) (node (node (lf 1677893651) (lf 125354929586206) (lf 1677893651) (lf 1677893651)) (lf 12282388647) (lf 8255152219) (lf 69827243663455)) (node (node (lf 1302559) (lf 139650057355316) (lf 1302559) (lf 1302559)) (lf 140200551768223) (lf 123709890961617) (lf 3227943)) (node (node (lf 125905424130181) (lf 16913268832) (lf 125905424130181) (lf 125905424130181)) (lf 119311039013063) (lf 15638257865) (lf 3424599))) (node (node (node (lf 1122313) (lf 86871619387416) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 114912858284177) (lf 1085498367919587536)) (node (node (lf 47830433718291) (lf 1597603) (lf 47830433718291) (lf 47830433718291)) (lf 4094124059) (lf 6241755165) (lf 70926084087873)) (node (node (lf 18144022470681) (lf 109964048269376) (lf 18144022470681) (lf 18144022470681)) (lf 12953575613) (lf 59930162274341) (lf 3277107)) (node (node (lf 127005875364007) (lf 2064619) (lf 127005875364007) (lf 127005875364007)) (lf 12175328519692063703106) (lf 1941739) (lf 3309923))) (node (node (node (lf 110511187435657) (lf 131951596797976) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783057) (lf 6241853461) (lf 1859795)) (node (node (lf 10330573011789929414664) (lf 2064419) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 33538661785629) (lf 53332690001951) (lf 3178761)) (node (node (lf 88521357631633) (lf 15301640259) (lf 88521357631633) (lf 88521357631633)) (lf 6778560517) (lf 13208364209916567371846) (lf 3522881)) (node (lf 11342766245) (lf 7315497029) (lf 139104127590573) (lf 3309933)))) (node (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 100949364644900102929432590) (lf 140203907735759)) (node (node (lf 7674566190327676371080) (lf 16912711708) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661834789) (lf 48934106505241) (lf 17114816699)) (node (node (lf 85837127663781805736280084) (lf 105565196386356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691405471) (lf 53332690051105) (lf 3195163)) (node (node (lf 1859747) (lf 15301640278) (lf 1859747) (lf 1859747)) (lf 1035937878814244998) (lf 62129454227529) (lf 3178833))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 53331750395977) (lf 111225898279995991999184944)) (node (node (lf 29139004497941) (lf 131951999451166) (lf 29139004497941) (lf 29139004497941)) (lf 1499317) (lf 14832853203) (lf 14093889002893577273406)) (node (node (lf 105014166282395) (lf 13423263816) (lf 105014166282395) (lf 105014166282395)) (lf 35738356260913) (lf 1013431976714764448) (lf 3408169)) (node (node (lf 8412526040113757855906) (lf 15772450916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 119311039013001) (lf 132506789388457) (lf 3244381))) (node (node (node (lf 13745036271621) (lf 98966247473176) (lf 13745036271621) (lf 13745036271621)) (lf 62125695688745) (lf 132505178579145) (lf 1085497268139327664)) (node (node (lf 47830836371475) (lf 1335382) (lf 47830836371475) (lf 47830836371475)) (lf 12685107355) (lf 139103053766813) (lf 3227907)) (node (node (lf 53328528793625) (lf 126456722931776) (lf 53328528793625) (lf 53328528793625)) (lf 565315) (lf 13134568224772871192612) (lf 3473717)) (node (node (lf 8486285992611741450374) (lf 139654083887216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1925325) (lf 1941613) (lf 3506533))) (node (node (node (lf 15944059559941) (lf 10469269532) (lf 15944059559941) (lf 15944059559941)) (lf 132504104607917) (lf 1531274456746983444) (lf 2023655)) (node (node (lf 14563942553) (lf 98967321215016) (lf 14563942553) (lf 14563942553)) (lf 139100906021021) (lf 52232909938719) (lf 3211535)) (node (node (lf 123705863954585) (lf 16107044931) (lf 123705863954585) (lf 123705863954585)) (lf 125907571875973) (lf 128108608413863) (lf 3293509)) (node (lf 11342749833) (lf 15906513101) (lf 9298240007368015970476) (lf 3342703))))) (node (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 15906480269) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 105563585773596) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855301943827497320616) (lf 52232641372183) (lf 2023657)) (node (node (lf 10404369013426501156891) (lf 109962437656616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100905906333) (lf 123710025195679) (lf 3522835)) (node (node (lf 123705863938201) (lf 17047249022) (lf 123705863938201) (lf 123705863938201)) (lf 47834058006599) (lf 8781695141208057757862) (lf 3424585))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 14966972615) (lf 131407143362735)) (node (node (lf 1543675923) (lf 98966650126366) (lf 1543675923) (lf 1543675923)) (lf 1387141674136125460) (lf 15101272265) (lf 139105000063196)) (node (node (lf 121506572181645) (lf 123157382692916) (lf 121506572181645) (lf 121506572181645)) (lf 140200686117023) (lf 106390194929471084095537184) (lf 3490077)) (node (node (lf 55528894308389) (lf 2064470) (lf 55528894308389) (lf 55528894308389)) (lf 44535120453641) (lf 13282160193960348811304) (lf 3391829))) (node (node (node (lf 10134560903) (lf 125353990062096) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 62127843385361) (lf 132507192107241)) (node (node (lf 29139004465157) (lf 12080021539) (lf 29139004465157) (lf 29139004465157)) (lf 1482921) (lf 16846119067) (lf 1148555360443678910)) (node (node (lf 7010483411371519295630) (lf 1491051) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 70922862469153) (lf 6913040483) (lf 3162411)) (node (node (lf 10846892702916925472774) (lf 15772467302) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8560262142083443769480) (lf 132506789159081) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672361) (lf 123709085524113) (lf 2056439)) (node (node (lf 100615985488007) (lf 15435874339) (lf 100615985488007) (lf 100615985488007)) (lf 9224227824150620029082) (lf 1008927827197264028) (lf 3326211)) (node (node (lf 35736342732817) (lf 139650862661696) (lf 35736342732817) (lf 35736342732817)) (lf 1728707) (lf 1062977070778040484) (lf 3326271)) (node (lf 57727112224777) (lf 1925339) (lf 139104396091621) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 6376005711) (lf 69826438291535)) (node (node (lf 113810124972175) (lf 10469687324) (lf 113810124972175) (lf 113810124972175)) (lf 11289668610479358230546) (lf 1540279456911376406) (lf 8523833435)) (node (node (lf 102815008792731) (lf 126455112319016) (lf 102815008792731) (lf 102815008792731)) (lf 35738356244511) (lf 140202699612319) (lf 3375385)) (node (node (lf 303139) (lf 126457259802696) (lf 303139) (lf 303139)) (lf 56630687948871) (lf 1908841) (lf 3162443))) (node (node (node (lf 11074183301) (lf 85771570872336) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 16040714383) (lf 9372022478413690945710)) (node (node (lf 14161240211) (lf 109961766567966) (lf 14161240211) (lf 14161240211)) (lf 12685058213) (lf 123159866572952) (lf 139104060407996)) (node (node (lf 8117414157133615939724) (lf 15772057652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015642808479) (lf 123710025212121) (lf 3260709)) (node (node (lf 55528894275589) (lf 15033262176) (lf 55528894275589) (lf 55528894275589)) (lf 99135754527527676485877768) (lf 16175145191) (lf 3539285))) (node (node (node (lf 13355835527) (lf 16912613392) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 101553901350691461298487312) (lf 132507057856721)) (node (node (lf 810733705035423890) (lf 12885426211) (lf 810733705035423890) (lf 810733705035423890)) (lf 1384601) (lf 6241869853) (lf 70927023743073)) (node (node (lf 8191210140627843072142) (lf 17047142526) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 96718788228421268288176160) (lf 1876069) (lf 3326251)) (node (node (lf 127005875314855) (lf 16107044971) (lf 127005875314855) (lf 127005875314855)) (lf 876621) (lf 909419) (lf 3490145))) (node (node (node (lf 110510650499207) (lf 126454038577176) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446929) (lf 8855446076609906966672) (lf 2056419)) (node (node (lf 18143619768329) (lf 1925283) (lf 18143619768329) (lf 18143619768329)) (lf 35738221977645) (lf 53332690034719) (lf 3514795)) (node (node (lf 53330676293657) (lf 1597526) (lf 53330676293657) (lf 53330676293657)) (lf 6778593349) (lf 1892455) (lf 3440961)) (node (lf 10920940888539839889416) (lf 7315529805) (lf 139104396091565) (lf 3309929)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 7449731143) (lf 140203907735783)) (node (node (lf 26939175837705) (lf 10469859356) (lf 26939175837705) (lf 26939175837705)) (lf 12282388627) (lf 5973401625) (lf 16980599003)) (node (node (lf 981886983952621714) (lf 16912810024) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956063) (lf 1144036915530023070) (lf 3490073)) (node (node (lf 1351843) (lf 16913072200) (lf 1351843) (lf 1351843)) (lf 127007083520135) (lf 62129454243913) (lf 3293515))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 62127843434569) (lf 62129722499121)) (node (node (lf 29139004465171) (lf 126454441230366) (lf 29139004465171) (lf 29139004465171)) (lf 12819292327) (lf 6241869851) (lf 69826438225983)) (node (node (lf 86441664369572614550798358) (lf 12886392896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084410014100092207262) (lf 123709890961569) (lf 3309863)) (node (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (lf 119310502125705) (lf 15638257833) (lf 3473751))) (node (node (node (lf 22541666164743) (lf 10200834072) (lf 22541666164743) (lf 22541666164743)) (lf 1450033) (lf 132506252353743) (lf 1085498367919587504)) (node (node (lf 17044108140551) (lf 13422362659) (lf 17044108140551) (lf 17044108140551)) (lf 4228341811) (lf 12839366271999406604316) (lf 3162371)) (node (node (lf 35736342749213) (lf 12885606464) (lf 35736342749213) (lf 35736342749213)) (lf 12953559217) (lf 13134568226422340206660) (lf 3375413)) (node (node (lf 127005338427527) (lf 17046683755) (lf 127005338427527) (lf 127005338427527)) (lf 1695949) (lf 1958123) (lf 3375461))) (node (node (node (lf 110512261177481) (lf 16912678936) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849681) (lf 5973254165) (lf 1859763)) (node (node (lf 10330573015638421454856) (lf 2064547) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11658617006051033448476) (lf 69825498701903) (lf 3211529)) (node (node (lf 106113677910173) (lf 15302418532) (lf 106113677910173) (lf 106113677910173)) (lf 97926681079912863791333380) (lf 13208364209916567371814) (lf 3547567)) (node (lf 11879653543) (lf 5167947789) (lf 130307497500845) (lf 3342701)))) (node (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 14027448519) (lf 140203907735727)) (node (node (lf 7674638247921714299016) (lf 139648446742556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661834773) (lf 6510288969) (lf 139105067180253)) (node (node (lf 85837127663781805736230924) (lf 12080144436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200686117051) (lf 53332555735073) (lf 3277083)) (node (node (lf 1351717) (lf 15435874390) (lf 1351717) (lf 1351717)) (lf 1035941177349128326) (lf 62129454227497) (lf 3211601))) (node (node (node (lf 1543626759) (lf 13087408144) (lf 1543626759) (lf 1543626759)) (lf 7449468943) (lf 62127843418185) (lf 111225344864161882050265136)) (node (node (lf 1946361877) (lf 16912728094) (lf 1946361877) (lf 1946361877)) (lf 1581239) (lf 14832853147) (lf 14093889002892771967038)) (node (node (lf 122606352326807) (lf 1491030) (lf 122606352326807) (lf 122606352326807)) (lf 35738356260897) (lf 1013431976714698912) (lf 3424553)) (node (node (lf 8412490009117514285188) (lf 131956697071716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8560262142083443769540) (lf 15638241481) (lf 3277149))) (node (node (node (lf 22541666164741) (lf 12215058456) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622097) (lf 114912724066449) (lf 1007715)) (node (node (lf 47830836371463) (lf 15033172003) (lf 47830836371463) (lf 47830836371463)) (lf 12819325107) (lf 139103322218701) (lf 3252619)) (node (node (lf 53330676293663) (lf 12885778496) (lf 53330676293663) (lf 53330676293663)) (lf 581699) (lf 13134568226422339960868) (lf 3506485)) (node (node (lf 1384489) (lf 17047715966) (lf 1384489) (lf 1384489)) (lf 1695939) (lf 62129722662989) (lf 3539301))) (node (node (node (lf 42333143965709) (lf 10940022812) (lf 42333143965709) (lf 42333143965709)) (lf 132503030833297) (lf 186923151458324) (lf 2023607)) (node (node (lf 14563877001) (lf 12215189544) (lf 14563877001) (lf 14563877001)) (lf 139101174472877) (lf 69825364418639) (lf 3260687)) (node (node (lf 106113677910161) (lf 16107724912) (lf 106113677910161) (lf 106113677910161)) (lf 918844288368394372) (lf 127008828350631) (lf 3227975)) (node (lf 11879653513) (lf 14832738501) (lf 9298226494919463764140) (lf 3375473))))) (node (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 8707854109071898083468) (lf 69826572574799)) (node (node (lf 9961593097067841052678) (lf 10469531676) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1466419) (lf 1540282755513507910) (lf 1908953)) (node (node (lf 10404369013426366930962) (lf 11274993704) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 7084401006900703232156) (lf 140202833862863) (lf 3211543)) (node (node (lf 123705863938193) (lf 13422477384) (lf 123705863938193) (lf 123705863938193)) (lf 56630687899719) (lf 9076843046387410583718) (lf 3457353))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 16040714439) (lf 140203773255855)) (node (node (lf 1812111379) (lf 12215107614) (lf 1812111379) (lf 1812111379)) (lf 1387137825643986964) (lf 123709622395033) (lf 139105000063164)) (node (node (lf 121508719730829) (lf 125356405981236) (lf 121508719730829) (lf 121508719730829)) (lf 105015911309471) (lf 106390194929471084095471648) (lf 3522845)) (node (node (lf 55528088969221) (lf 17046683734) (lf 55528088969221) (lf 55528088969221)) (lf 57729796874309) (lf 132506789404901) (lf 3424597))) (node (node (node (lf 11208302727) (lf 126453501706256) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 1946329093) (lf 12080930868) (lf 1946329093) (lf 1946329093)) (lf 1482905) (lf 9224371956933029675162) (lf 1148555360443547838)) (node (node (lf 8191075032088930599054) (lf 1925302) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 11806208975238779502624) (lf 106993846205060452603936802) (lf 3244331)) (node (node (lf 10847144904496058220550) (lf 131956831289446) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 8560262142083443753096) (lf 15638012073) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 10201251864) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446957) (lf 132505178546321) (lf 2023651)) (node (node (lf 1253401) (lf 15436374118) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 1826911) (lf 3350935)) (node (node (lf 53330676293661) (lf 13422362691) (lf 53330676293661) (lf 53330676293661)) (lf 1859779) (lf 1044961022799544484) (lf 3350935)) (node (lf 57727649128457) (lf 1053962173398220994) (lf 132507057823949) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (lf 1925307) (lf 7449747535) (lf 69826438291503)) (node (node (lf 96217938911367) (lf 123155772080156) (lf 96217938911367) (lf 96217938911367)) (lf 12282405043) (lf 1777753) (lf 8523833403)) (node (node (lf 120407194837147) (lf 11275165736) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956091) (lf 140202699514015) (lf 3408153)) (node (node (lf 319523) (lf 13422649416) (lf 319523) (lf 319523)) (lf 56630687883271) (lf 62129454243941) (lf 3195211))) (node (node (node (lf 13221666949) (lf 86871082516496) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 8781650092566125265038) (lf 1974385)) (node (node (lf 1220629) (lf 10603905054) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 1794139) (lf 2089087)) (node (node (lf 8117414155484147122316) (lf 131953475846196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200551833775) (lf 123710025212113) (lf 3309861)) (node (node (lf 88255274378863047984037892) (lf 15772418144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 99135754527527676485861384) (lf 132506789404873) (lf 3359063))) (node (node (node (lf 13355901063) (lf 139647641436176) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 123709085573321) (lf 132507057856689)) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (lf 864791196094234776) (lf 6510321741) (lf 70927023743041)) (node (node (lf 8191210140077751713934) (lf 12885450816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 11806492703664705503264) (lf 55531981545509) (lf 3408175)) (node (node (lf 127004935774343) (lf 16108052592) (lf 127004935774343) (lf 127004935774343)) (lf 745551) (lf 876643) (lf 3514795))) (node (node (node (lf 110510650499205) (lf 10201423896) (lf 110510650499205) (lf 110510650499205)) (lf 97318524493969) (lf 14698569875) (lf 2056403)) (node (node (lf 84628054144109948558278664) (lf 16107044899) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738221977629) (lf 53332690001999) (lf 3547567)) (node (node (lf 53330676293649) (lf 15033172035) (lf 53330676293649) (lf 53330676293649)) (lf 4899512325) (lf 61029808365639) (lf 3473729)) (node (lf 10920940892388331929608) (lf 5436448781) (lf 132507057627309) (lf 3342697)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 5302181903) (lf 132507192058063)) (node (node (lf 97317584773261) (lf 15771861020) (lf 97317584773261) (lf 97317584773261)) (lf 6863008549520194945170) (lf 53332287348809) (lf 16980598971)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 11732417495893935505438) (lf 1843297) (lf 3522841)) (node (node (lf 1368227) (lf 139651399532616) (lf 1368227) (lf 1368227)) (lf 127007486173319) (lf 62129454243881) (lf 3342667))) (node (node (node (lf 1543577607) (lf 98965710602256) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 62128917192783) (lf 62129454063665)) (node (node (lf 3556941843) (lf 10604077086) (lf 3556941843) (lf 3556941843)) (lf 12282290327) (lf 6376087579) (lf 14093889002893577404510)) (node (node (lf 86441664369572614550798350) (lf 1491011) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 9371810785588751548590) (lf 1013431976714764496) (lf 3326247)) (node (node (lf 125905692565637) (lf 126459138850916) (lf 125905692565637) (lf 125905692565637)) (lf 119311039013061) (lf 16175145189) (lf 3490135))) (node (node (node (lf 40133852209159) (lf 10939990040) (lf 40133852209159) (lf 40133852209159)) (lf 35737416622121) (lf 123709085573265) (lf 1085498367919390896)) (node (node (lf 47830836387863) (lf 13423108168) (lf 47830836387863) (lf 47830836387863)) (lf 12819341499) (lf 139103322218715) (lf 3187075)) (node (node (lf 53328528793629) (lf 123158187999296) (lf 53328528793629) (lf 53328528793629)) (lf 12953559201) (lf 13134568226422340206628) (lf 3391797)) (node (node (lf 127005875298439) (lf 17047576702) (lf 127005875298439) (lf 127005875298439)) (lf 1679555) (lf 1925347) (lf 3391845))) (node (node (node (lf 7379454317793297612932) (lf 139648178307096) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 132503030833321) (lf 6241689621) (lf 1126035161941164210)) (node (node (lf 10330573015638421438472) (lf 17046683683) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139101174472891) (lf 69825498701855) (lf 3326217)) (node (node (lf 123705863954589) (lf 15435874371) (lf 123705863954589) (lf 123705863954589)) (lf 125907840344261) (lf 13208337187768711561254) (lf 3178821)) (node (lf 97318121824393) (lf 7315628109) (lf 139104127393965) (lf 3211631)))) (node (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 14966989007) (lf 132507191861423)) (node (node (lf 7674638256168252850316) (lf 10603487262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 29140480991253) (lf 6510288921) (lf 139105067180221)) (node (node (lf 103914386186381) (lf 13087703092) (lf 103914386186381) (lf 103914386186381)) (lf 140200686117047) (lf 70925010313249) (lf 3293467)) (node (node (lf 29140078370853) (lf 876630) (lf 29140078370853) (lf 29140078370853)) (lf 1646665) (lf 57731139051561) (lf 3293521))) (node (node (node (lf 2617434119) (lf 109960827043856) (lf 2617434119) (lf 2617434119)) (lf 91277957943850287122137102) (lf 62128917192781) (lf 111225898279995991998988336)) (node (node (lf 29138736029701) (lf 139648580960286) (lf 29138736029701) (lf 29138736029701)) (lf 1499305) (lf 14967070931) (lf 14093884496544365527102)) (node (node (lf 122608365609119) (lf 15033876576) (lf 122608365609119) (lf 122608365609119)) (lf 35738356162593) (lf 1013431976446263456) (lf 3457321)) (node (node (lf 1368103) (lf 16913301604) (lf 1368103) (lf 1368103)) (lf 7969930299079227113608) (lf 15638241449) (lf 3293533))) (node (node (node (lf 40133852209157) (lf 105563317338136) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446959) (lf 132506252353741) (lf 1007667)) (node (node (lf 10256524826167014998022) (lf 15033720928) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819325083) (lf 123709890863261) (lf 3260675)) (node (node (lf 18143888220177) (lf 15772155968) (lf 18143888220177) (lf 18143888220177)) (lf 811075) (lf 130307766132963) (lf 3522869)) (node (lf 22542605918217) (lf 1794255) (lf 62129722662957) (lf 3359079))) (node (node (node (lf 9887797121270329483268) (lf 92369446043676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030800529) (lf 186922882859028) (lf 17114783975)) (node (node (lf 7969714099905612644488) (lf 105564391079976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472861) (lf 52232641437727) (lf 3358995)) (node (node (lf 123705863954577) (lf 2064451) (lf 123705863954577) (lf 123705863954577)) (lf 1026930679425286276) (lf 131407143297191) (lf 3342663)) (node (lf 385069) (lf 15906480325) (lf 1957999) (lf 3408241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x121a348c5d10d21 0x121a4efc387092e 0x1f224f0c38d09de 0x4a24f1c7111026) (w 0x842094c223044a 0x1f5a18ec31d0646 0x1f5e3ff83239036 0x1c3437887af0911)) (q (w 0x12224f3c0f513cb 0xa924f4c4f30932 0x207c3d749eb8186 0x24f7c78113db) (w 0x160a4f8c05500ba 0x1ae24f9c66b0cea 0x1c324fac6cf0c02 0x27e624589f793da))) (q (q (w 0x27ee284850507cd 0x11f24fec6930d49 0x207c40e49ff8926 0x27a606b89e89403) (w 0x280e49889fd1265 0xc6e18d83210421 0x2622190c5450ae5 0x21a2502c4ab0952)) (q (w 0x281e5028865094a 0x1e8a504c6930d51 0x1daa505c7af103e 0x207c3e24a0d9036) (w 0x14a4508c81d141f 0x1bc440586629427 0x1a4c18086a89017 0x19ec2d98688942b)))) (q (q (q (w 0x1d6250bc9ab1312 0x20143da47599026 0x206c3d24a198fca 0x21aa50ec7c71437) (w 0x1eba50fc8650b7a 0x1f3c3e64a0f941e 0x14a4510c7710f9b 0x28343ab434d869a)) (q (w 0x1c8c40987a69447 0x148a240c11d0902 0x1a4c3534723943a 0x1b8637086fc8f4f) (w 0x1c6a37ec81f0ed1 0x1c1c06f471b902e 0x1db43ac82aa8e0f 0x12ac4904759868e))) (q (q (w 0x289e2318540944b 0x197c14486b70631 0x28a633c89a68633 0x1f7c515c81f0ff9) (w 0x28be2f286ac945b 0x1c92518c6710d4d 0x1f0c3ca46ed8dda 0x1c9610183d30e96)) (q (w 0x1aa2519c417090d 0x28de2648a3585ce 0x1d3610186e70e99 0x1aa251cc6610ab1) (w 0xc2c1a74a3b8606 0x1c2e373870a947b 0x1ab251fc81b0ead 0x1d72520c4e30bd6))))) (q (q (q (q (w 0xa9c521c7ab0f9e 0x1ea2523c47f148b 0x11fc524c7d9100a 0x28742954a4b8ab2) (w 0x293e14a8010949b 0x2072528c3290421 0x288c1a846fd8dfa 0x295633c868894a7)) (q (w 0x1eaa241ca4d0905 0x5c44584a578f9e 0x176c3564a59830a 0x297640f87de94b7) (w 0x1a3435d4a5f8faa 0x298e26486a894c3 0x80a532c4db07cd 0x142c29f474b8e96))) (q (q (w 0x28ac40e4a6782f6 0x12f625e853a9457 0xf9a534c4e11475 0x150421284b907fa) (w 0x4442634a6b8a7e 0x1f7c2b9411188de 0x9dc32d4a6d8de2 0xe4c4c34a6f8bda)) (q (w 0x9ac52982aa94e3 0x19ec3444a73834a 0x29de247857b14eb 0x217253cc15106a1) (w 0x29f642d8a7b8576 0x29fe16082c71231 0x206c39d4a7d94fa 0x1cf4409876c9503)))) (q (q (q (w 0x109426085109507 0x214a542c14d028a 0x204c3d94a8782ba 0x2a2e24388231513) (w 0x2a360ae8315069d 0x1f24547c8130f09 0x1b0a548c529075a 0x1944154a938d26)) (q (w 0x2a5e40886da952b 0x17ea54cc0010e8e 0x17ee2b18567044e 0x121a54dc3010421) (w 0x1cf254ec6f10f5e 0x7ac400873d9026 0x159c2ed819d0c86 0xbe454d4a9f8ac6))) (q (q (w 0x454b87909537 0x20443c84a9787a6 0x2a8e27884869543 0x2a963d2881b0f05) (w 0x1592553c5f10ac5 0xc141084aa98be2 0x138c5324aab85f6 0x17dc017840694cb)) (q (w 0x2ac1f382110022 0x4c4096810f021a 0x442055ca651556 0x2041f380110d2a) (w 0x5cc53280ab0106 0x2ab60d285588223 0x5340a382df066d 0xcde37386e485bf)))))) (q (q (q (q (q (w 0x1482372c2930ced 0x1f3c3db46e78f9a 0x2abe0d281ea8f6f 0x1a5433b4ab18b3a) (w 0x11f2559c511097e 0x84255ac4d10192 0x1a5434b83e70bee 0x299455586ad0d52)) (q (w 0x29940e9885c94cb 0xe4c43a8871032e 0x19ec1b18689095a 0x2ad4428857b0a2e) (w 0x121c3d786f10f46 0x29f453b838309e2 0xd2a55bc87710ce 0x2172510c5251442))) (q (q (w 0x21d434986c5056a 0x2ade2bf867b156e 0x2ae64ac836d12a5 0xd2a55dca1d0a49) (w 0x2afe1528abd9446 0x194a560c4430a55 0x1492561c6590442 0x9ac1a74ac5941e)) (q (w 0x9040fa81d8958f 0x2b2e34d82109593 0x1d04566c7cf0f11 0x110c0f783ad159f) (w 0x1c5a568c26b0b42 0x2b4e07b87178dde 0x14a256ac0cf01e9 0xdb423c4ad7888e)))) (q (q (q (w 0x2b6e05e888095b3 0x2b7636e86db0001 0x2a8a56fc70f01ed 0x2b8e23e8ae19416) (w 0x11f2540ca810f49 0x9041ac4ae58f4a 0x10c43294ae78492 0x2bae2cf83aa95d3)) (q (w 0x2baa576c10d0291 0xdb44934aeb80ce 0x1d343fd4aef9242 0x25041b6893a8ff7) (w 0x1d0e377874295e3 0x2bce22185a10759 0x4340964af580ce 0x1d7e377875e95ef))) (q (q (w 0x2b9254cca990405 0xda42b34af98186 0x80a57ec19d15f7 0x19c1d547478e8e) (w 0x2c062cf89bc95ff 0x200a581c79107a5 0x2c163e58803900a 0xea2583c52b0c86)) (q (w 0x1b92584c36d0b36 0x7d410881d90d2e 0x65c32c8ac30482 0x2c362218b089617) (w 0x1c3a587c06715a1 0x3dc3abc7571036 0x2c4e19187829623 0x11fa58ac26b1561))))) (q (q (q (q (w 0x5cc0514b178f4a 0x2c6e06182a69633 0x1c4c3c3c8050f0d 0x2b6e0618ada963b) (w 0x11fa58ecb1d01ed 0x2c745794b1f954a 0x17cc2b24af380ce 0x2c8640d8af8963b)) (q (w 0x2c8e2b3836908fd 0x2c960b681631109 0x1c3a593c65f0d75 0x2cae23f8b299436) (w 0x2596c4cf08f1 0x2b92597c6d70daa 0xaec4a54b318dd2 0x1ba43b583509667))) (q (q (w 0x2cde4f68754966b 0x1c4c59cc8050e7d 0x139c36589dc9677 0x19ec1c184871546) (w 0x2bda59eca770afe 0x194c10885fd080a 0x2c544ec84671586 0x1b5c3bb83750a9a)) (q (w 0x213445e81730daa 0xb9c44d8001132a 0x15403080d301ae 0x1324267801900ce) (w 0x3dc07882ab156a 0x1d543d18ae5162e 0x1bc4374870d0e72 0x5b459e87af0f62)))) (q (q (q (w 0xaf415a891512c6 0x65c4a581cd03a6 0x29dc2bf857b037e 0x30c4bf88f313a6) (w 0x24540e6894a8bfb 0xec42b389bf034a 0x145c33d8689095a 0x2ccc498857d0af6)) (q (w 0x2ccc49885fd033a 0x252a2fecab7134a 0x1222374c963057a 0x1d7c58d4ae5819e) (w 0x2b2e2ec8aca95ef 0x2c5e23e8b2901e1 0x64458d4b3d819e 0x159c4ac4b3f831a))) (q (q (w 0xf9a5a0c19d034a 0x4b422e8b43821e 0x2ae55581730156 0x1db4096c8130e21) (w 0x2aca388c0f108bb 0x2ac0888081149e 0xe4c4528881106e 0x13242688431088e)) (q (w 0x14942948921062a 0x1f14587826b069e 0x74c37888fb0ed2 0x2a8c48c87af039a) (w 0x24cc496892f09e2 0x145c1c183631246 0x15f402881bf032e 0x14c56a40ab82da))))))) (q (q (q (q (q (q (w 0x20e40b980a1150a 0x1f142948431088e 0x229c3d786f10e1a 0xe0c2788aa31292) (w 0x4464a6816d0a2e 0x252447e8315158d 0x1ebc3788769129a 0x2a8a527c16d13d2)) (q (w 0x1eb2562c4f1158a 0x1bbe3b9847d0dde 0x2ad2563c6930d89 0x220c48c84d11576) (w 0x139c0ec8a65058a 0x1a4c36286c30492 0x24f44a38aa3129a 0x65c1c183630da6))) (q (q (w 0xe4c53b857f00a2 0x19ec2fe8689095a 0x2adc0b685170af6 0x65c5644ad58f5e) (w 0x2b2432c89489593 0xecc2bf805115aa 0x15ec33d8689095a 0x2a8c4ed4ad58a2e)) (q (w 0x2cd457c4b0f9346 0x9ac44684d105de 0x5b44d0890714ca 0x28343d24b358da6) (w 0xbbc55a8351141b 0x245c532826b113a 0x2ac59a8aa313ae 0xe0c1b18b0f0da6)))) (q (q (q (w 0x22fa055c16d032e 0x2c82587c9a713d2 0x248c446876b09a2 0x2c3c3688aa306a2) (w 0xb9c01980970292 0x11bc3548011019a 0x6ec33784bb0986 0x17945328b0b07ce)) (q (w 0x95414185d30bd6 0x2ac32c8ac30ca6 0xad41598ac71566 0x2b540e681d30576) (w 0x65c1c18363019e 0x29dc2be857f00a2 0xe4c1d883b50766 0x19ec2fe8689095a))) (q (q (w 0x5b419c85170af6 0x1c3a019c7af156e 0x223407884d11642 0xaec532892315b6) (w 0x24f44d0819703a6 0xd8c3d78033091a 0x12b41c98a770706 0x15ec33d85fd0d12)) (q (w 0xce55b816d0a2e 0x24cc5328ab51139 0xaec15a8ac713ae 0x25e0cb867b03a6) (w 0x299429284d11105 0x252412484e70da6 0x251c32c8ac71526 0x65c04b8ac9129a))))) (q (q (q (q (w 0x293c08840978cf6 0x299412582490396 0x196456284d11106 0xd8c564893d128e) (w 0x15ec02881970706 0x1b44357816d0afe 0x1a942648ac48157 0x3362e985d91342)) (q (w 0x2c6c088c65f0d6d 0xdd41e981a5081e 0x1b7441187770f22 0x1b5436d86eb0dae) (w 0x1ecc29484cf0996 0x34c02e89f108fe 0x21fc55184f1158a 0x220443d8887112a))) (q (q (w 0x248a0ddcadb111a 0x134429284f1156a 0x2b6c07880f70376 0x74c15d80cd14ca) (w 0x25c36880ab039a 0x1440cb838306c6 0xe7c1d98a770afe 0x17f434484ad0726)) (q (w 0x5b428b857b0cf6 0x1e8c3aa870d156e 0xce01986f10f8a 0x255404bc2bd1279) (w 0x25341248ac68157 0x65c16482bd03b2 0x24d415a8ac6819b 0x2212066c0cd12ca)))) (q (q (q (w 0xaec532891b156a 0x65c4af893503a6 0xec606b88a68377 0x2b9c0a8817501e2) (w 0x30c55a888305fe 0xb0c15e81d91232 0x1c343d181bb0592 0x2ac55187af0de2)) (q (w 0x29dc066819706c6 0xe0c33d80510afe 0x1a2425683930066 0x15ec28b867b0bfa) (w 0xc3c3fd4033956e 0x1adc35d823b0c22 0x6ee22189a2819b 0x7b211dc0bf01ed))) (q (q (w 0x1c621dac1a50b3e 0x6ec53845fd902a 0x184650785288377 0x1f1c294466f8912) (w 0x3dc03389868dab 0x1b6e067814c8daf 0x1b7648384f1122d 0x19c5758acf0769)) (q (w 0x1bae32f82a4876b 0x2b8a378ca7f0065 0x1f6c2ae471989a2 0x32438c47918f9e) (w 0x1ece0328ad08e33 0x24ea3fdc2c10065 0x1d043e78789161a 0x207c39c4789962a)))))) (q (q (q (q (q (w 0x293e166803293e3 0x229c17783150699 0x5440c181791106 0x14c03288390142) (w 0x13c449d8ad10886 0xdf2532c26b0da2 0x266c04e8a9f0056 0x14c03287891082)) (q (w 0x261c0dd8ad10b42 0xe0c4a4826b14ca 0x10a420e83d506c6 0x23f412086590da2) (w 0x65c0df8a4f03b2 0x29dc2bf857d0af6 0x10743fd86f10066 0x6ee02883630732))) (q (q (w 0x6ec2bec2cb1269 0x213a0ddc7fb0066 0x196405089db0f66 0x259407d80fd122e) (w 0xb341658ac9132e 0x10a40dd8a930d12 0x6fc1cc8425083a 0x1441b183830cf6)) (q (w 0xcc53b857f0af6 0x12ac34441bb8ff6 0x15ec33d81bb0de3 0x293455a40338066) (w 0xcc4a541bb89a2 0x2af415140338ff6 0x155c524847c8f13 0x1fee25583988f67)))) (q (q (q (w 0xb8617182e10ced 0xc22171ca0f0a41 0x9a41a8430985b6 0x1adc515863a949b) (w 0x10943fd8688949f 0x1a223fdc3630d96 0x762532c9b50952 0x1fec12482c1059a)) (q (w 0x1fee028819714ca 0x1a241cc84a51365 0x299656386cb084a 0x29c626481510a79) (w 0xd3a53bc6931295 0x12544914a0d941a 0x12943444a9f90b6 0x1b0c21283991567))) (q (q (w 0x15fc33d857b14ee 0xcc49f805106c6 0x29dc15a8a6494ef 0x15ec02883630cf6) (w 0x2534532c0330afe 0xed61b683b494ef 0x2ade32985e513b9 0x1c4c57c8a7101ed)) (q (w 0x1cfc39d88051036 0x276c13585a103de 0x19c1da89c1156e 0x265c212841d0186) (w 0x1a2424784a50732 0xaec49982bd12ca 0x26d453b81cd122e 0x6fc3fd8a6510ee))))) (q (q (q (q (w 0x1441b183830cf6 0x736019857f0af6 0x5340a484291685 0x7aa1dac36313f6) (w 0x1c441a844298e86 0x1c4640f87d48af7 0xc9c0718113029d 0x140418a86ba8227)) (q (w 0xa9c3308556829f 0x7bc59d80f68e7f 0x12b23fdc0670b42 0x19c0f749fb8726) (w 0x197435f4a658b42 0x2f44414a718ae6 0x2ade04580a094ef 0x207255ec6010d6d))) (q (q (w 0x28ac320481d8e22 0x3be59480ee9457 0x161a567c8131045 0x2b4633d85a90a92) (w 0x11fa552caa5075d 0x3be0a980bd01de 0x1eba56ac36d08fd 0x282c23e4ae793e2)) (q (w 0x18441f4af98916 0x142c3634b0b80ce 0x2c3e55c847e961b 0x18aa590c81b0fc1) (w 0x2c4c1d54b35884e 0x183430787249687 0x2d1e4f783aa968b 0xe6a5a4c5490b05)))) (q (q (q (w 0x20021cdc363094a 0x1f8c31d8b4b9026 0x2d3e3fe8640969b 0x12325a6cb4d0ae9) (w 0xe1c24989ff1416 0x1f5e3eb863a96a3 0x2d4e26e84590a81 0x2d564c885c1139d)) (q (w 0x1f8a524ca490aa9 0x1ed42434acf959e 0x1f9640287e496af 0x11fa3d2cb210f49) (w 0x2c861cf8aef0926 0x162a3efc9f10fbd 0x27c60df85ff0706 0x1f623c8c7910f55))) (q (q (w 0x2d2c3c247ab900a 0x43608682e48f0b 0x274a3ecc5e50d4d 0x17642e988058d4e) (w 0x1c4638887ae9697 0xe1c1b6848d0ab2 0x1242c347af8a8a 0x2d6e33686c496b3)) (q (w 0x15025aec445075d 0xcdc0004b5f87f6 0x2d8603283ae866f 0x29425b1c08b0299) (w 0x1e141d64a51865e 0x1114300864116cb 0x2da62a2857496cf 0x18ea5b5cb1f0755)))))))) (q (q (q (q (q (q (q (w 0x1dd43b94b6d8c02 0xe1c2a285768ee7 0x2dc6249848a96df 0x14ea3f1c8130fc5) (w 0xbdc1084b7389ce 0x15242c042f785fa 0x2dde1c3848696eb 0x11e2395c7750e55)) (q (w 0x13245b947918f22 0x12341c183be96e7 0x1b1c30e8aca96f3 0x2a843bc4b7b8d96) (w 0x15a23bcc37507a6 0x1b1a550c6a50cda 0x2df656582110656 0x1b2636486650d95))) (q (q (w 0x1b2e4ca836d137d 0x65401482250379 0xa5e0cc829696ff 0xe72316c5d50c59) (w 0x1754314439d86c6 0xd9e1b3854a8c53 0x11c21ccc3630731 0xd841c0436586ca)) (q (w 0xdf61b0837c8703 0x7621bfc36106fd 0x65c0ed41d9832e 0x11c62ea862a83b7) (w 0x6f22a5c5d30bf1 0x6540dc41bd832a 0x17e62ea8b348373 0x17822f1c5cb0bc5)))) (q (q (q (w 0x63c0e345e18b96 0x7160c781c4838f 0xa320e4c18f0391 0xd6c1ba428d8322) (w 0xe461ae839086eb 0x151a309c5cd0c25 0x6340d745478b9e 0x18ae2488aa2835f)) (q (w 0x2bd259ac59116dd 0xd845354af58946 0x2b8e2488ae294d7 0x6ea1dac1770769) (w 0x13f451941bb8922 0x2d162e68b449467 0x25b3c59516cd 0x1b6400046e38dc6))) (q (q (w 0x636f80008db3 0x2a236fc6ff0151 0x1c0c05446ff8e02 0x2a638280a88e03) (w 0x80a381c7450405 0x1d3c11f42038e92 0x8fe3a8823e8e0b 0xf4a146c7530519)) (q (w 0x1e3c1e947458f1a 0x1d3e3c983d28e93 0xf4a3a8c79507a5 0x1e6420d43d38f2e) (w 0x151e3e985468837 0x198a3a9c80d0cc5 0x20643484663901e 0x1ca640f87288d23))))) (q (q (q (q (w 0x106a36fc81f0dbd 0x206c37f441b903e 0x1d4e40d87528dff 0x1c52331c8130cc5) (w 0x1f3c38047158f9e 0x1c9e3ba87268e03 0x8fa054c7750151 0x2054381423f8eea)) (q (w 0x1d1640a87448e07 0x1d2236cc8170db1 0x20443994749902e 0x1dd6408877c8e67) (w 0x1faa396c7f90e59 0x1fe4000477d8ff2 0x80e3fc82028003 0x1c7a3a7c7f90e9d))) (q (q (w 0x1f0c3bd471f8f86 0x1e363e1879e8ef7 0x1b8a3c7c7c30f7d 0x1f0c3a846e38f86) (w 0x1d963b387648ea3 0x1cda390c7670e41 0x1d9c37b47378ece 0xf761ee80108def)) (q (w 0x421b0c3610021 0xf5c008436386c6 0xf8e1f1801087af 0x423b3c9030021) (w 0x25a4008479392ea 0x1e5e4a880108f2b 0x423ccc9810021 0x25f4008479f930a)))) (q (q (q (w 0x1f0e4b680108f7f 0x423e7c9390021 0x218c00847d392f2 0x1fe64b880108fd7) (w 0x42406c91f0021 0x2224008480f907a 0x3e00783e68023 0xf9a408c8d307cd)) (q (w 0x2c1f340098012 0xf9e47688108017 0x151a1b3c19b06cd 0x230c3b345478326) (w 0x1e4e47187928ecf 0x1e5a3cac8d70f29 0x23d43cc4797919e 0x1e7e47c879e8f33))) (q (q (w 0x1f0a3dfc8f10f7d 0x232c3e747c391b6 0x1f4e47387d28f9f 0x1fe23f5c8570fd5) (w 0x231c40647f991be 0x203e419880e901b 0x1c62008c87d0021 0x16443d747198922)) (q (w 0x1cfe0d2873e8f5f 0xa8a408c1a50ab9 0x2a62409c1a51472 0x68c40ac28b0512) (w 0x204a40bc2ab054a 0x161a409ca3f0646 0x141c00548198d06 0x8ac354481b8a06)))))) (q (q (q (q (q (w 0x17141e2481f8a96 0xe1c49445c588c6 0x93c19a48339242 0x20f63498a930d8e) (w 0x218e49786011251 0x22264e0836d132d 0x1a92469c3151299 0x1ec240481f903e)) (q (w 0x40c36f407b86e6 0x1eac2ab46df8516 0x128c56048ed8eb6 0xeba481c6d302da) (w 0x2ca423d491f8886 0x1d0c0f8493981ee 0x25a621f8b0692a3 0x2a624b6ca1b08fd))) (q (q (w 0x1b1a4b8c1c10386 0x17fc31d49758d26 0x8424bec5db12f3 0x2982139c27904e6) (w 0x10fc1e9427989d6 0x2e407b4981886e 0x13b627685248173 0x18ea4c2c26b06a1)) (q (w 0x7aa51cc5cb0b9a 0x2022530c18f031a 0x132c1e94a998e2e 0x251c46582729583) (w 0x438442739072 0x1fcc2f140e181c2 0x284429247098ea2 0x1fce26584eb04f2)))) (q (q (q (w 0x2dbe26584eb0a49 0x13b25c0c4c914b5 0x34407844ed8996 0x2cc43e34b838166) (w 0x13245c3c525170b 0x2e2e34b86a89713 0x1d825c6c08d013d 0x221217ac2f50406)) (q (w 0x1aa23b0c83b02e6 0x3c3cb44018802 0x190a5c7c0090016 0xdb41d74b918aa6) (w 0x2c3cf43af80ce 0x28a3cfc9d70012 0x11f2037c08100de 0x18042b94b938992))) (q (q (w 0x14aa5cbc545172b 0x35407a4b99887e 0x8d435c4b9b80aa 0x1fc42f042338466) (w 0x1e6a5cec5cb0e8a 0x25d23a2c44b0e8a 0x173c2ab479b8662 0x2e860208576973f)) (q (w 0x2e8e02e80c101ed 0x104c5d2c4190ae5 0x2e8601f8ba0974f 0x7b25d4c5450aa9) (w 0xf2c2254bab80ce 0xfbc03f4bad879e 0xfdc2ae407f823a 0x2cc56e4baf87e2))))) (q (q (q (q (w 0x17b418d4bb19606 0xabc33886a89767 0x17442e686b6976b 0x2ee61fb8554976f) (w 0x1a925ddc3311179 0x19c1d64bbd8bb6 0x14a420786b6977f 0x172c5cf4bc189ea)) (q (w 0xd860188360973f 0x11f25e1c1d30571 0x2c3c94bc58166 0x7c23c9c009001e) (w 0x7c25e3c1a700ba 0xd825e4c0f71676 0x257c5c74361832a 0x2f2e0ce855c971f))) (q (q (w 0x2f364a482811071 0x2a4a5e7c68f0d71 0x17b43d34bd18c36 0x2ecc32d43018602) (w 0x9843a54bb386b2 0x74c2c14bd384ae 0x2c3e14bd58c32 0x2f5e4d0800f0012)) (q (w 0x1c94187868f0d75 0x4b43b6834a97b3 0x2f7622e80f697b7 0x1bf61a786fd0d79) (w 0x1af25efc7171745 0x1c5c07a4acf959e 0x119c0be8bb297c3 0x17fc35b42818502)))) (q (q (q (w 0x160412682109767 0x17b433686970b0e 0x1a9a5f1c6ad0d52 0x283423e4be58d2e) (w 0x2f9e30c8588941b 0x1a9a5f4cbdd069d 0x2fae1088a9b0bda 0x2e6c5c18ba315b9)) (q (w 0x2fb61b483aa9737 0x160a5f7c00b06c1 0x16b430a86c30cda 0x1b0c336858097e3) (w 0x16b45f886150066 0x13d4275875097e3 0x275c007879e97e7 0x2fd61818a408f3f))) (q (q (w 0x3d2580c5a11601 0x2fde0f78b3b9676 0x17542ec86c313ad 0x3dc4f1852897f3) (w 0x3c00587be97f7 0x9340ec47bf939e 0xd9a5fec5870b02 0x941de43678bae)) (q (w 0x1b4c4ec4bff878a 0x18a2601c9631803 0x10043d34c05849e 0x301e3e685248803) (w 0x13242688a3b1105 0x149450886b69813 0x302e28b84ac9423 0x303630e83330d89))))))) (q (q (q (q (q (q (w 0x1bf2607c2bb1279 0x19da608c4f7062a 0x10842384c138976 0x2e9e5d38528982b) (w 0x305e3ed8a5708f1 0x2e9c207840b0ae5 0x2240408796974f 0x184a60cc0a10146)) (q (w 0x47c04f46138fee 0x284010809e8fef 0x30762a288929837 0x160a60fc5ff0ae9) (w 0x19e43578581039a 0x30861238358839b 0x27c05080210109 0x113c29f40218116))) (q (q (w 0x1d4c4104c238a12 0x100c0928084984b 0x26c050821f004e 0x4963408ac6804f) (w 0x1a92201c3650ced 0x209c35e4c278bca 0x30ae40186409853 0x2d625b3c38716cd)) (q (w 0x179c32d4b59808e 0x2a461c38a90985b 0x1494617ca0f0915 0x9342bf81da9863) (w 0x27b44ef405180a2 0x9b42238b069867 0x30de30086bc986b 0x30e63208b050a55)))) (q (q (q (w 0x30ee597877706e9 0x1054304868f0e49 0x280424386bd0d76 0x28b42bc4c3d93da) (w 0x1e461b68790987f 0x160a0ddc1670375 0x30a2620c5810066 0x13cc2944c438f6e)) (q (w 0xe0c3154c4582ba 0x277c5058ad8988f 0x312e2a485649893 0x31362d485490ac5) (w 0x14a2627c1d715a1 0x10c432b4c2f985e 0x15246204c518bb6 0x2e72629c67b0b52))) (q (q (w 0x36419b4217842e 0x31561e9848b01a6 0x181c1c28a330835 0x28642b9441b93da) (w 0x25d2244c4891467 0xdb45254c578cf2 0x316e080811a98b3 0x12325b3c06316cd)) (q (w 0x1e041d64c5d93da 0x3186524847e98bf 0x155a631c26d0c81 0x4aa632c5450b1e) (w 0x14fa0a0c13d0282 0x12c423e4c6788c6 0x31ae2a4867698d3 0x11fa636c0bb01e1))))) (q (q (q (q (w 0x134423d4c6f8186 0x5ec29d4c71817a 0x13440b3852498e7 0x31d624884f10da2) (w 0x14f263bca430549 0x18543614c7988d2 0x9d404c4c7b8cfe 0x14fc211814c98fb)) (q (w 0x320606482a498ff 0x1b22641c2270371 0x1a9a642c61b0a1e 0x321e2f9869305fa) (w 0x32261af835b1559 0x3032214c4290fb9 0xccc5864c8b8d26 0xa92646c6790d26))) (q (q (w 0x31c2647c80b0eaa 0x16b43444c71893e 0x16a453a4c918cf6 0x32560bf853e9927) (w 0x11c264bc15d069d 0x161c2c081d50856 0x32660c2853a83ab 0x31ba64dc1770a75)) (q (w 0xab42b24c6f86b6 0x327e2738536993b 0x30163618c050d8d 0x130425e4ca18cf2) (w 0x13066118ca0897b 0x315c344813b0b82 0x4ee28586790d26 0x194a651cb5f0d59)))) (q (q (q (w 0x17945f24ca5848e 0x131e26b84c697cb 0x3fa653c5090a71 0x11fa654c0cf00a6) (w 0x5ec28a4c7798ee 0x32562858c949957 0x18fa656c26b0c81 0x7ec1e14caf9006)) (q (w 0x32ce34987d89963 0x28ba594cb2901e5 0xc0c3ec4cb58606 0x114432c4cb78d26) (w 0x196c21086549973 0x32f60ce856a9977 0x149265fc61f0ca9 0x320c2b14cc189e6))) (q (q (w 0x19ce3398c838ace 0xae2661c77306a1 0xc2c1a44a3d947a 0x331e3498c26998b) (w 0x33262aa84c91779 0xa92665c29f0ea5 0x14042434ccd850e 0x2f462838bd0999f)) (q (w 0x2e561af835d1729 0x6e2668c7330391 0xb0449b4cd3844a 0x1a0419882b899ab) (w 0x2ffc1ff838099af 0x91c2384cd9877a 0x33761c6862a99b7 0x2aac30c82710ca9)))))) (q (q (q (q (q (w 0x1241ce4cdf8d5a 0x33861de83c7084e 0x134455a81571575 0x338e33f858082af) (w 0x2cd41c381df0755 0xfdc25883d299cb 0x1b9634186e499cf 0x33a630a867f0b11)) (q (w 0x6e256bc6cd15ad 0x158c1118ceb8062 0x19b4677c56519db 0x33c62f28a2f0d4a) (w 0x15cc2bb82390389 0x2a1e0b68a8699e7 0x33d605b80cb066d 0x24005800f0fd5))) (q (q (w 0x11640054cf790e2 0x29440924cf9889e 0x8ac16b8210824b 0x1efa67dc6a90d4a) (w 0x31b23dfc9cf0012 0x20541524c6d82a6 0x19b417f86a6902b 0x944216862899fb)) (q (w 0x3406205839099ff 0x3fa348c7510d21 0x208c35d4d0382a2 0x2f6c07846638cc6) (w 0x1841348be897b7 0x34161b6855897d3 0x2d22683c193031a 0x18407b4b4983a6)))) (q (q (q (w 0x6d60da8b1c9a13 0x2b1a685c2bb1191 0x15d2686c6150cfe 0x72c5f34acf959e) (w 0x343e213839897cf 0x63c5d54d118b06 0x56c6604bab831a 0x32e630d8cb89a27)) (q (w 0x341a68ac6150399 0x23844728b3514be 0x17042db85ad11aa 0x289a472c58d031e) (w 0xb9c52d44a7894e 0x1014116854a944f 0x2e662678b9894bf 0x2ada683c2bd1191))) (q (q (w 0x20c4477846702e6 0x18412a826b113e 0xd4455580d700a6 0x5b443d80f101ee) (w 0x62c25288dd156a 0x295c38a80c311d2 0x2cfc51f876b0eba 0x20c61738d0b118a)) (q (w 0x168447085e511dd 0x20c446a8bab06da 0x11fc26486a90d4a 0x2ce452b868b08fa) (w 0x1d543ad875d1016 0xb0442a80c3167e 0x19f40c981910d12 0x23cc46482bf1182))))) (q (q (q (q (w 0x342c4628d07119a 0x2cfc16088548323 0x9ac530873b147e 0x6442c688e511de) (w 0x233446482bf1182 0x64668588c51a0e 0x23220c9c4e10d51 0x20c624a88550582)) (q (w 0x227c3548c8b1555 0x11f406b887b0992 0x295c34980f1156a 0x1d7447b88ef0e2a) (w 0x5b459f86d10da6 0xaf442a88cd0186 0x2314474818b0582 0x644464867d1a16))) (q (q (w 0x23ba0c5c8f31062 0x16344728a6104d6 0x3dc1a281e890f7 0x1a2425288d500ce) (w 0x1c5415e88cd10f6 0x2cfc3ad875d1672 0x237416088550186 0x19f415f88c10316)) (q (w 0x63c41881911192 0x62e68588c5031a 0x15020c6c26f156d 0x102c551418f883e) (w 0x9be3418b488323 0xd421a2c2930219 0x290c23e483182da 0x21ee2d68d1490ab)))) (q (q (q (w 0x195432d84210c59 0x2306018837c913f 0x23162f5845f0cb5 0x2362464c4dd1945) (w 0x3354430418b8316 0x151e1af854690c3 0x2fc2466cc6f10c1 0x19ec62048d58cfe)) (q (w 0x237633c86c691b3 0x339a470c67b18d5 0x16c45f348e58b96 0x1b7e05a86de91d3) (w 0x1002477c58f172d 0x124c3d744018d26 0xebe2cf83ae8f5f 0x3042384c5cb0e11))) (q (q (w 0x5a45f448f382ba 0x1ee063807a91ef 0x106a063c1731831 0x13c4617441b89fa) (w 0x16c62d88cde94c3 0x16162c286670b11 0x23ca1d7c4a1075d 0x16dc67845898da2)) (q (w 0x106e21a841a91e7 0x298209dc4a50275 0x2b0423c4a618da2 0x10ec219805919ea) (w 0x2ade0c583a90756 0x2b0626584cf07a5 0x32d2556c5451559 0x3c5f74b3f89c2))))))))) (q (q (q (q (q (q (q (q (w 0x2c2c54a88649693 0x2e5e665847e952b 0x297e3568a5f0261 0x11e25d5c1ad054d) (w 0x2a96249836d154a 0x2f9e0e1805503d9 0x196a5f4c18b1875 0xaaa5f7c5ed04fa)) (q (w 0x304623e8bf19486 0x1a9435384c905ce 0x140bb81149833 0x2dfc0de812f0262) (w 0x30be270888496ff 0x28ea61dc61711b1 0x24d2620c69509b6 0xedc3294c6b8576))) (q (q (w 0x328e672855898df 0x1ea452e87870f56 0x15142498ad90f46 0x332e1ff86ac996b) (w 0x159466ac3fd1181 0x11fc67a8ac099bf 0x3142672c18b15b2 0x7c41d6855704aa)) (q (w 0xeb659c87870f56 0x3c23cdc6810f35 0xe1c2b949f993f2 0x1e4a673c54518a3) (w 0x135c26e87939376 0x8ac67d8b7a99e3 0x1e4c2818a930c3a 0x33c450486a50bd6)))) (q (q (q (w 0x1a4c47189bb17a2 0x34c1c68a969a0f 0x2a5e0c5848b090e 0x269a685c3870919) (w 0x22fa68ac4f709e6 0x345668a88af09e2 0x2c004800f101d 0x63c29d480f9092)) (q (w 0x8c411c8640831f 0x34661928b0c9a2f 0x1d7c68dc3230e7d 0x28ae51586bc9a3b) (w 0x155c1f985df0e49 0x1ada68fc18b0ab2 0x51a690c68d09f2 0x1dfc1c84d2382fe))) (q (q (w 0x13e427e87249a4b 0xa244f54d278316 0x118422b800893d7 0x207c2f986a49a53) (w 0x35c0ac80f49a57 0x14a41f585249a5b 0x3360c580cc9a5f 0x205a5a2c18b1689)) (q (w 0x62c4b848178316 0x2cbe0c58b2e92e3 0x1b62000c18b0001 0x62c19b46d98316) (w 0x2b760c58adc866f 0x1d2a371c18b0dc5 0x62c3a6474b8316 0x1d1e0c587468e9b))))) (q (q (q (q (w 0x80a381c18b0e05 0x62c07042038316 0x2f660c58bd881c3 0x2f4a392c18b0e49) (w 0x62c17a4bd38316 0x2e6e0c58b9a85eb 0x30f25d8c18b1761 0x62c62a4c3d8316)) (q (w 0x20560c5881498ab 0x271a0c5c18b19e9 0x252a67ac6070c1a 0x57455f4d318582) (w 0xc5436884f7164e 0x4dc01e83369a67 0x31408c80b5026a 0x4d401e8136816b))) (q (q (w 0x3160c58107007b 0xf4c39080b5016e 0x14942948d2f081e 0x1f343b487290b9a) (w 0x1b8c3a540b58ee2 0x241c16688668233 0x29405381349a6b 0x6bc2d181ee814f)) (q (w 0x6942d28554826b 0x7fc3078235026a 0x16960cf8d34826b 0x8f409a80370271) (w 0x1cb43be82030472 0x173401e81070e3a 0x8e40348134807b 0x1d1c39787ed0dea)))) (q (q (q (w 0xf456e86e30db2 0x10fc1f684410b4a 0x31201ec5cd09ee 0x103c01e83d30e42) (w 0x11cc23a80c90a4e 0x19742e6849d0922 0x1aec34780c30036 0x29c36886bd04f2)) (q (w 0xc5427b815d0e52 0x1cf43e680c310c2 0x1dac3b687710646 0x1b440ae834b0ed2) (w 0x5743c48d33062a 0xc5436884f7164e 0x29e1c58576807b 0x2332062c0dd0915))) (q (q (w 0xd2c3b580b51436 0x1aec3478d33007a 0xc5435e815d04f2 0x24f201ec6d109ee) (w 0x30c42e40b5857e 0x266c0d28906826b 0x20a43b9834a8717 0x1b440ae8315007a)) (q (w 0x155c1f985e0807b 0x103e0d28545155a 0xb40148115025d 0x163c5674115800a) (w 0x1bca220c5450c02 0x149e0358473965e 0x16961538bab034a 0x5c0d786e30e5d)))))) (q (q (q (q (q (w 0x30c58d85a503c6 0x1d1c39981c4802f 0x169633c8a9283c7 0x1af2307c94d1296) (w 0x110c320472189fa 0x11f425986908e5b 0x2e1a348ca1b0ea6 0x31623bec4e90996)) (q (w 0x19ec4e547898a8a 0x1b4c4ed47ed8cf2 0x1b444d84acf936a 0x1fe2567cacf0d9e) (w 0x26bc00780090016 0x17ac22d86529a67 0x34de19b83d29a6b 0xdc405280410816))) (q (q (w 0x121c2458521003a 0x2a243e6847d08f2 0x208441188271436 0x136c67b401d89e2) (w 0xe141d44d3989c6 0x19842ba4d3b8866 0x332e1fe8cca9a7b 0x1a9c356869509c9)) (q (w 0x35060d282a69a7f 0x217c6a1c2bd10b9 0x351e33886a49a8b 0x3526116822b0261) (w 0x122a5a1cb430aa9 0x1b643834d4b892a 0x56406b89f88e0f 0x81410583069a9b)))) (q (q (q (w 0x13bc2748b029a9f 0x32061778c809aa3 0x1a9a6a9c36b1a6d 0x15926aac5d30bb2) (w 0x174c1ed85631182 0x1241cc43db8bae 0x355e2d385828093 0xe426acc1a503e1)) (q (w 0x3ca6adcb030eea 0xa5c33b4d5d8186 0x357e38b80f2852f 0x2d2a6b0c6e7100d) (w 0x10a42ab435586aa 0x358e1b68cb48853 0x3492088c1110549 0xe0c5724d25866e))) (q (q (w 0x2b96341858b0572 0x35962e985d90d49 0x158a6b3c4c913a6 0x8246b4c56519d6) (w 0x194a6b5c5d70ba6 0x175446c89af08d2 0xa1414185d70ba6 0x16b410683550412)) (q (w 0xd541068209050a 0x35be25283989adb 0x19ec2da81f50b05 0x35b66b685d70baa) (w 0x155a6b8c16d135d 0x251a6b9c2150432 0x288c1a44d75857e 0xa2414589709447))))) (q (q (q (q (w 0x26842788a909aef 0x35e619b877e9523 0xae26bdc36d1559 0x1a26bec30b019e) (w 0x358c4d0447388e6 0x16646b383db1376 0x119c6b689c51322 0x244414182850ca6)) (q (w 0x8342ea82091aea 0x144a1edc3550ba6 0x1b141f283e10662 0x17542ec86790d86) (w 0xd3a6b3c517128e 0xcc45864d7f82da 0x18c46734d818d02 0x1e1c3f285551612))) (q (q (w 0x121c3d887b50646 0x15141c3836d0926 0x170c4dd8991139e 0x27142c685bf0b8e) (w 0x35c4f34d839ada 0x21c424d806702b2 0x18bc5aa83870582 0xcd46c18911050a)) (q (w 0x1b0c273850b1172 0x26bc4d086790d8a 0x17542ec82091ace 0xd544af820f041a) (w 0x359e1ed8d6d138a 0x19c0d283ad16ad 0xb0415d8871125a 0x1514488858d0baa)))) (q (q (q (w 0x2d541c385b71376 0xd5410482850c5e 0x35b44e283db041a 0x14fc0bf88b8875b) (w 0x126c1d684e70a02 0x1a1c4a382c110e2 0x19441418d6713ae 0x824142862f16aa)) (q (w 0x19461ed820d06aa 0x13c424b83ad128d 0x359c4eb8651135e 0x824142862f16aa) (w 0xd561ed820d06aa 0x19c49680c31271 0x26ec1b6816d181e 0xd561aa89a0875b))) (q (q (w 0x3594264849315b1 0x31443f08a1b13a6 0x15142e389910b1a 0x273c30085bf1376) (w 0x275c1ed83550b86 0x26846b689c51ace 0xf6e03381f086ab 0x174c2ec82e71009)) (q (w 0x20164b881ea8ca3 0x7de02381f703b5 0xd4245cc6050e49 0x166465a49a18542) (w 0x175c2e9856496af 0x2abc3ef8b689acb 0x6e46b289bb1acf 0x76c2cb86010006))))))) (q (q (q (q (q (q (w 0x24b41068209138a 0x1a226b2c1bf1222 0x75c2c089af1ade 0x1b144eb8d6511b2) (w 0x175c1f085d9056a 0x257c13582bb0cfa 0x273c15f8911057a 0x174c2ea83550caa)) (q (w 0x12946b883509acb 0x10c44c883bd0ca2 0x19041b483830742 0x1dbc4048aad11de) (w 0x2ce43a1832314ba 0x165c135873b0e72 0x19544e786010d9e 0x35b62e985d506aa))) (q (q (w 0x5b46b8c0c314e5 0x1a2432884a5135e 0x17541aa8655139e 0x7c403389910ba6) (w 0x165c13586cf1ada 0x17541aa8655139e 0x144a6b6c1a50ba6 0x274c35286890a5a)) (q (w 0x275c5fc86c50662 0xf941f085d91ada 0x24b415e895f0ba6 0x244416088710576) (w 0x35942c189c5057e 0xf8633e85d50bae 0xafc1f08d6b1375 0x1b0a1f0c9470576)))) (q (q (q (w 0x17542ec86790a16 0x175e1b98a9687cb 0x197c55e4d6588fe 0x1f4432f8af69ad7) (w 0x35b624f85251422 0x1cd26c1c9ed1a15 0x6741554d858dc6 0x125c27885209b0f)) (q (w 0x30c4b64d898886 0x28b46284d8b8942 0x155458983a8945b 0x177c2ee87249b1b) (w 0x2f765ee83509b1f 0x174c2ec84e10d49 0x2a2e5458abc9b23 0x2a2a3c2c785177d))) (q (q (w 0xb044a34d93870e 0x251a6cbc8711b2b 0xd4c5a54d99857a 0xf8434289d70d8a) (w 0x28825a5c5d50bb2 0x2fe4273816d093e 0x175434286c50616 0x1e9c1738b4b12be)) (q (w 0x174c35284c913ae 0xc1a6cdc3e10bb2 0xf946c883350576 0x1e9c6cd89af07cb) (w 0x174c107820d0412 0xf8434289d70d8a 0x274c5a585d50bb2 0x13241d64b4b9b2e))))) (q (q (q (q (w 0x257c2e985d90d4a 0x128c54843ad8946 0x195c218858d02da 0x257c1aa85d30baa) (w 0x271443880671b32 0x273c2e189110b5a 0x2a465a583e116aa 0x6941a88a8303e1)) (q (w 0x251c15d892d0ca2 0x11a4424826902d2 0x36644af8a91135e 0x195c48889bb00ce) (w 0x273c5aa85c30b6e 0x16341aa85d30baa 0x24b2328c87107c2 0x5b44a382bb1ae2))) (q (q (w 0x24446aa82e710e2 0x19446cc895f1aea 0xc1c15d89469093 0x2124496c9af1b22) (w 0x36646aa820f0412 0x240c582872c9093 0x27144c88601125a 0x21244dd85a90b7a)) (q (w 0x13246ba891104d6 0x17641048d550d4a 0xf842c685d3041e 0x257c32888711696) (w 0x19466ca89d31b32 0xe1c3e48a8f177d 0x5b425183ad0a46 0x1a94264852f135e)))) (q (q (q (w 0x27142db858d0bb2 0x175432b84310b5a 0x36644af83550ba6 0x273c2e1891116aa) (w 0x2fe44e984e707c2 0x24e21aac3e10d0a 0x58405e836d0942 0x364435288970992)) (q (w 0xd5436889af13a6 0x17640338d9912be 0x24445aa86510ba6 0x273c2db89bb0b86) (w 0x2b1a1aacd9707c2 0x26bc4eb87a707ca 0x257c36986cf13a6 0x83c10685d50412))) (q (q (w 0x19441f086850ba6 0x1ada104cd9906aa 0x25b2106c4f50c1a 0x121a107c0c306da) (w 0xa2c070435589f2 0xf864b88576875b 0x6860d0826103e1 0xf9606980b301e5)) (q (w 0x13d60d383730ab1 0x2b7427c84fd1605 0x174e27e83d28a5f 0x19022eac40b090d) (w 0xb444f545d98c0e 0x34c06c83368ca3 0x1a1602e8adc8caf 0x190a424c4370e49)))))) (q (q (q (q (q (w 0xc3c3a5487187d6 0x67c40b48978626 0x132435249038556 0x24b60df85789223) (w 0x180455e865d0ae9 0x257e21b8ac0928f 0x264602a80d901e5 0x106620c840d0c81)) (q (w 0x34024d7c50b0f35 0xe3c24649bb9af2 0x76a4e2c657066e 0xcc40a6804b0496) (w 0x1c824e7c17719ae 0x2ee423c49d3912e 0xa3440549d786e2 0x2e92100c5d10402))) (q (q (w 0x273a541ca97071a 0x2a0c58149cf8a16 0x27b40008add0402 0x1ef426a420194ba) (w 0x19fc549474f8e9e 0xf3c26a47bd8c2a 0x2a4668084869507 0x2d2e1e986f700d5)) (q (w 0x24d445489af12c9 0x8c40e44b5592ae 0x2b025d2c1ed03e2 0x10c0f64bb98cae) (w 0x1e5c03680c697f3 0x31e0df858680db 0x7ba3cbc68b0d6d 0xe8c5f44d0184d6)))) (q (q (q (w 0xe8c3bc4d558032 0x123407984130032 0x11fc1f88d4b18d2 0x25c458a441388fa) (w 0x24944d789329ae3 0x24646bac8a51262 0x364617782aa9af3 0x3c4064d95834a)) (q (w 0x36663388cd69b2f 0x35e21e8c3d109a9 0x24ac06b86570ba6 0x240058d969b37) (w 0xbb40d482aa9b2f 0x367e19e8b269b3b 0x225a3b2c765062d 0x26bc4294da18342))) (q (q (w 0x26bc4cb4da390ba 0x202a6d2c93b115a 0x12cc69083910ade 0x33da1c8ca01079e) (w 0x331c49744b38a06 0x15be4988933124e 0x369e1b783851a6d 0x36a61c681c10e49)) (q (w 0xae2668ccd10e8d 0x70418b4dab8cea 0x36b60eb8586862f 0x1ab45da85db1795) (w 0x5400d81f09797 0x24fc5348882802b 0x173c405401b8d26 0x16bc67445d18ba2))))) (q (q (q (q (w 0x102c20a86389b5f 0x96612c87469b63 0x36ce0cf82ed0555 0x1aec20a868d07a5) (w 0x8642f04db58d7a 0x17860d2873f0556 0x338a6dbc40b0a51 0x22ca671c6150a92)) (q (w 0x25044d489c1135e 0x151e2a3880a9b73 0xf426ddc185094d 0x1a0415c43cd879a) (w 0x220c17f893487a3 0x49418f88ce9b7b 0xc7e1048681158e 0x96e132825b0e8d))) (q (q (w 0x962132c3f70bc5 0x1384448425984c6 0x138444542639352 0xba440245e39312) (w 0x30bc4ab480585da 0x36fe2708882985f 0x11cc0f64dc1927e 0x2b743a382590462)) (q (w 0xc443a3423190c2 0xf245414dc3861a 0x25c411881ea9507 0xfc45f4423190c2) (w 0x25826e2c47d08fe 0x371e4b18959198e 0x1efa6e4c7d91291 0x226452f84db09c6)))) (q (q (q (w 0x1a0452889749b97 0x1a9447889490be6 0x37361048693184e 0x28bc1738d871541) (w 0xe246d34aa18bca 0x1e6c49d4da786d6 0x374634a879e9b9f 0x22c26ddc4e11b75)) (q (w 0x21e26e9c93f0f36 0xec5fc4dd582f6 0x375e3cd885297f3 0x7b26ecc79b1175) (w 0x2fe4246803f006e 0x376e1f9864297f3 0x21c63a783f710e1 0x26d2662c2e71989))) (q (q (w 0xa46694dd39ba6 0x106425888708053 0x26046ed83d28833 0x334e14d880a90e3) (w 0x376e49a879b1151 0xbce0cf82f30555 0x13526eec2890461 0x174a5d7cbaf0962)) (q (w 0x18546ab45d389f2 0xeaa6abc67f0a92 0x1c026efc38900b2 0x151a06dc10301b6) (w 0x365a081c6b30c02 0x24bc26b84dd17a2 0x82449289330ade 0x15be33685628a8f)))))))) (q (q (q (q (q (q (q (w 0x1ace33f86231525 0x6e2380c5a70ac5 0x18843df4d978be6 0x378633f8a930c2a) (w 0xc72380c5490e01 0x824108431d8412 0x29ae1048a6a8423 0x2aaa18dc2090635)) (q (w 0x8242fd4aab8412 0xed610483b48bf7 0xbda528c20914a1 0x82454d42f78412) (w 0x2df61048b7c9537 0x2a004c2090011 0x824007400b8412 0x206e104881a801f))) (q (q (w 0x2f8a140c2090501 0x8245f54be38412 0x33ee1048cfa97d7 0x16c2092c2090249) (w 0x82467c45b18412 0x34a61048d2899f3 0x1c1a104c2091691 0x239a052c861014a)) (q (w 0x238c47c88f11aae 0x244064b49832e 0x355e1358642901b 0x21da668c23719a1) (w 0x11642a54da39b46 0x285429b86a508c6 0x3c3e74a158d26 0x33e667c87cf8012)))) (q (q (q (w 0x378e41c8c791291 0x1e7a6f2c00f0f31 0x1f4a6f3c459089e 0x37a6004800f0016) (w 0x378626b84dd1bc2 0x1d840be81751059 0x3c005880c82fb 0x2036401863a8ec3)) (q (w 0x1d9e004800f0ecd 0x155a6f5cc0d16f9 0x4d448c4ded8a8a 0x214c06188a4826b) (w 0x37c65d08cf29bdf 0x37926f9c03b0919 0x1d2a6f2c0090016 0x24926fac2e905da))) (q (q (w 0x33da6fbc8690186 0x188c3108cfb09ba 0x215c33f8a9312ea 0x15142ac4df98d26) (w 0x37f62f986a69bf7 0x37fe43980c3125d 0x2b6c42880c910b5 0x249c061886a9c03)) (q (w 0x29646ea888e9c07 0x5c40bc882c94b3 0x21e40c1882e82f3 0x19d42c3417982f2) (w 0x20be5558a088307 0x375613882770421 0x1a42636c0d718d9 0x2b7414582a505d2))))) (q (q (q (q (w 0x286c23f83730a8a 0x368e6d188748d23 0x228a0c0c181114d 0x381648a88fd135e) (w 0xc9e19683270421 0x335a703c0cb0149 0x109c3614e09850e 0x144a361c39d084a)) (q (w 0x382e4ba8ac70856 0x2a6a706c4db171d 0x34d4353865b048e 0x2e3a707c5eb08b6) (w 0x1aaa708c50d0a1e 0x2c00846ab9a92 0x1ab2008c009001e 0x29dc42e4d498446))) (q (q (w 0x385606b8d789c27 0x385e286850f1a65 0x369a70cc50b114d 0x7c6e24e1b899a) (w 0xbb40d482a29c3b 0x318e2228c629c3f 0x1f3a3b3c00b0ecd 0xdcc69b4e218016)) (q (w 0x195c20583d29c47 0x3042948b6f1a5e 0x38961ae84f101d2 0x24fa713c5d71281) (w 0xc2c0a641818302 0x13242ed87b29c53 0x354e1b78d528f67 0x1fe607180e50ff1)))) (q (q (q (w 0x38ae05980c1066d 0x275a716c0e30fd5 0x275e1918a1b0a8a 0xe3455e868d0e9d) (w 0x141428487609c5f 0x15e401f8e069c63 0x38d622a853c9c67 0x2bb61938aed0421)) (q (w 0x18ea119c2330691 0x2aac3554e378c12 0x19d415c832d064e 0x2d1c24346ab8cda) (w 0x17942b74e39870e 0x38f661385bb1c77 0x71271fc0d710d9 0x141467b41c5846e))) (q (q (w 0x7c2a78be89c83 0x153e23f82a707e2 0x161a721c2bb118d 0x1902688c5b51a22) (w 0x38942434b05960a 0x38963db87cd0916 0x2e12722c3f10e9d 0x12025c2cc7509a2)) (q (w 0x1f6269837100fa 0xf0263acd5308fd 0x192e36286c30c96 0x1edc3f28827128d) (w 0x6c458e46c38f6a 0x392630c85829c8f 0x30c2594cb2908fd 0x1d3a725c4f302ba)))))) (q (q (q (q (q (w 0x142471a474f86e2 0x106c1c28c5e9c6b 0x17942dd856498bf 0x393e2f982109c9b) (w 0x1f52728cadd1aa1 0x32842aa84e7153a 0x207c35283d50bb6 0x15046558536953b)) (q (w 0x1a941ea83d907f6 0x1dcc4044cab903e 0x15645898b089ca7 0x1e9a589c545070e) (w 0x15622a5c4010a96 0x28746c44c17982e 0x2a8a72acad9143b 0xdf2507cd89141e))) (q (q (w 0x28646734e579552 0xea42ff8ae89cb3 0x1ee2574c38719ce 0x4140544d5f9abe) (w 0x2f3e6128bce9cb7 0x13bc21b838d0cdd 0xdc41fb8c608cdf 0x1cdc1c18cf2984b)) (q (w 0xda42188ac10782 0x1f1423f8529174e 0x1ed44f68a1b0fca 0x225c61e4e5d8f62) (w 0x31843d181ab173a 0x1d441b9847f1496 0x133c72e8cdd152e 0x15140b6877d09e2)))) (q (q (q (w 0x20cc5a38d0a8357 0x3a5a3c9211252 0x160272ec4d909be 0x34441cc81cb08e2) (w 0x292423c4e5f8cf6 0xc9619288dc9493 0x237620d87811a75 0x2dd2664ccc908f1)) (q (w 0x93c67d4b758bfe 0x1a4c62b8a931cc3 0xfe40d9837c9cc7 0x1a9433685630aca) (w 0x138444041b38b7e 0x138464d43f982c2 0x399e2df86889ccb 0x39a615f82c51231))) (q (q (w 0x1c32735c2c11299 0x176c5244d839b06 0x29741b6854515d2 0x2b643d487870f46) (w 0x179c1bb856a95d3 0x39be25c84e49cdb 0x2c5a54ec4c91539 0x39c64408adb09a2)) (q (w 0x39ce2e384a514a9 0x39d626b84dd0ec1 0x1ebc3d88a1b172d 0x15141b684931a16) (w 0x11fc14f85588f5f 0xa7e50d83230ea6 0x123427e803b1ab5 0x1c3c3d880f31a96))))) (q (q (q (q (w 0x20541898232972f 0x1d7c1558d9d035a 0x25b43b588210f5a 0x97c71b423388fe) (w 0x36402b80f29cef 0xdb410782330e1e 0x83e1c1848680af 0x11fc5258cd30f45)) (q (w 0x39e632b83d299a7 0x104a73dc4fd1aa5 0x1d744f6871514ae 0x199c2b344138eaa) (w 0x16d42e3898c9cfb 0x3a060b78c349cff 0x277a741c75701e1 0x3245c24e599cb2))) (q (q (w 0x286c4f68d649d0b 0x14c07b870f0e1a 0x1df40ee84cf0356 0x30c27889f901b2) (w 0x35965c3816d1cd2 0xa92743c9ef0751 0x3943cc4e898826 0x181c3924e8b81c6)) (q (w 0x110c17189de9d1b 0x3a3e32e8a3285c7 0x13c46c9838713be 0x58c55d4d938c02) (w 0x370a55dcab509a2 0x2a442904e9195ba 0x18c1368bdc9523 0xcb415c4e9382d2)))) (q (q (q (w 0x1c9427f848a9d2b 0xc34188826713da 0x3c45ed857b0e1a 0x196a186c0d702b2) (w 0xe0c671431188b6 0x338e685848d1286 0x319a74bc7e118a1 0x5640784c67894a)) (q (w 0x27b46718af09d33 0x3c4387870d1b16 0xe7c45380d702b2 0x2b4c3d64ce38186) (w 0x3a6e273848a95a7 0x252a74ec3830781 0x142c64d4e9f857e 0x130628584c09937))) (q (q (w 0x15a750c4a502ee 0x15e0618c770cbe 0x39a406184f11ac9 0x13cc6a64d6582da) (w 0x170c2da89c69d47 0x3a9e3998d509d4b 0x34da688c67b1a21 0x339269bc38f071a)) (q (w 0x3aa669d8b090712 0x2f62755cb1f123d 0x4e435e8411047a 0x1ee43db872b104e) (w 0x2984725848b07d6 0xc540ae87f309e2 0x371400f847e8273 0x104651f8a1b054e))))))) (q (q (q (q (q (q (w 0x28fc4eb86911aa1 0x6ba348c4ef1cd2 0x6be15282a705da 0x320423f874f08f9) (w 0x388a395ca3f1436 0x200c321474f86e2 0x388e0b7835094c3 0x1df4725c9810a51)) (q (w 0x3ab6176833d0e9a 0x1bd438d8e5b0db1 0xba43af8bab00d6 0x1c6e23f8c770f5a) (w 0x1c6c1b883731695 0x3c4079816102d2 0x1c6e061872b0e1e 0x198432f8cd30465))) (q (q (w 0x396e145874f1697 0xf4c3a385dd1ced 0x1d7c5d5833715ba 0x31dc3d682ed05d2) (w 0x34c3a3c74f08fe 0x396c395871b0ffe 0x1c6e73480c303ba 0x1c3c3d88df301e5)) (q (w 0x391423e474f81b2 0x1b8c44b4df388fe 0x3ac60b080f69d5f 0xeac21e805f1cf1) (w 0x11fc3d487870752 0x3942759c0d31aa6 0x1f1c5d58e519732 0x3ad63d68a1b0ebe)))) (q (q (q (w 0x11fc23e83731771 0x3ae612f86429d6f 0x1354303878f13a5 0x11245c8478f9c8a) (w 0xcf419f878d0556 0xf3c34686bb112e 0x11fc1b683710f1e 0x286c40188271b3a)) (q (w 0x1edc0b081690ebe 0x27e43dc87b10f6a 0x39a40618d4b15f2 0x1cac3ff8746867f) (w 0x99c1a8472b9cb6 0x2afc51f88970ed6 0x135417781611902 0xdcc32b86e30f82))) (q (q (w 0x34c061847f08fa 0xcec320474781b2 0x200c15285d50e42 0x1ea43af89ed1402) (w 0xf243a387ad0f46 0x34c06c872b0c0e 0x175673480c3067e 0x105c0e3825f047d)) (q (w 0x121c54b874b112e 0x1d7c54487311b3a 0x20a441186d90dc6 0xa245a586b706e6) (w 0xf2430385d50cbe 0x39a406181dd0e56 0x71e19f80d901a6 0x36742a788970cc5))))) (q (q (q (q (w 0xdcc371836d08fa 0xe44243423f88fe 0x1dfc11f875513da 0x11f41b683730cae) (w 0x36406980c308fe 0x3abc35d423f8d1a 0x1d7c5008d9d1756 0x30c11f87ad0f46)) (q (w 0x8fe34680d901a6 0x1bf451581690891 0x1d2c44b825f0c12 0x6a42ef88ec8723) (w 0x1b8c3d083911b3a 0x2d2c1b683730cae 0xf2c11f86610512 0x34c06c81c7079e))) (q (q (w 0x6a673480c3067e 0x1e3c30382ed0221 0x209c23f83f11c8a 0x1ec43db81611436) (w 0x352c57c89f90826 0x2ee429241118186 0x286c3af87c71756 0x5b40618eb70f5a)) (q (w 0x8fe6db862a838f 0xba42a98eb90e95 0xa9458d847f0dc6 0x286c4018d9d1756) (w 0x1f443e387cb0ebe 0x30c0e384370a52 0xcfe06c80d302da 0x1ec40d685dd152d)))) (q (q (q (w 0x30c14f8a4b18c2 0x121c4c086108723 0x34c00c8d550cae 0x198415443cb81b2) (w 0xaa623f8a431496 0x4e220bc3990b15 0x2b0209cc03d05da 0x1b4c61a454f8316)) (q (w 0x1da439481368bab 0x28cc4f04107820e 0x132c5608d370c06 0xccc5634137899e) (w 0x20ba308c67f0c46 0x10b40a6466389c2 0xc543678c368cff 0x1ca617381308e43))) (q (q (w 0x382a398c5f30f4d 0x32fa3a3c4db14a2 0x1dfe17d8aab1baa 0x1dfc5f28dd51975) (w 0x30f22ddc5bb0bca 0x9e613c8521087e 0x35320d4c6cf0351 0x9741a3477f8a02)) (q (w 0x36744f588970e9a 0x1c3c38a8a3f0ee2 0x9760b082ef0186 0x3c407b805b0cad) (w 0x1f41e9875104ba 0x13f40b082ef0186 0x18c56f405b89f2 0x584061836d1b16)))))) (q (q (q (q (q (w 0x25444b834684bb 0x1c9c07b8d9d023a 0x1b8c3b987170ebe 0x30c23e807b0f5a) (w 0x34ea03dc16105de 0x2d2c3d481c70f0e 0x364368836d08fe 0x30c0b684f113f2)) (q (w 0x10dc50986b6812b 0xcfc32f8e5b0c0e 0x27e406c86d10efa 0x1e3e061816d09e2) (w 0x19d41498e490421 0x20be34183270572 0x286c4b68e1d0555 0x15bc35248ed947e))) (q (q (w 0x2c5a2b7c5f106ee 0x25b20b1c4d102c6 0x3c458b870f1c8a 0x99c2698d2693a7) (w 0x5bc56b4a138626 0x290e1c483a89467 0x111c1368b051465 0x106c4668c7495bf)) (q (w 0x14a43e387c51436 0x30da5c8c77d0886 0x1cdc6ad8947038a 0x14a46978981086e) (w 0x297450087c70c56 0x7163d18a1b13da 0x217239bc3131d59 0x2aac5f14c35859a)))) (q (q (q (w 0x30d265dc8e918eb 0x39a40618c35857e 0x37561608942997f 0x4d270ec4a90a7d) (w 0x3a3c2434e49857e 0x3a3e30083871516 0x339275cc2bf1285 0x1ed450d87871486)) (q (w 0x1a22521c36d0f62 0x12b4436867b0b6a 0x3aee28b839f1b26 0x5440b08dbf1bc5) (w 0x36fe07980f100c6 0xda457884c91541 0x28fc50d847f08fa 0x185c04487ce9543))) (q (q (w 0x196405088c509ae 0x20e40bf827f18f2 0xeac218805300c6 0x34c2428d530752) (w 0x1c3c3c1874f1b7e 0x252449f88a71542 0x3a9475c82bf126e 0x14042738cbf1d3e)) (q (w 0x30d41cf84f909fa 0x58472240899cd2 0x286c07888cd08fe 0x2d443dc87b10e2e) (w 0x15140d74dbf9a16 0x1cbc39a8cf30cc2 0x1e1c1d5805f0dc6 0x1e8c3d4875f14ba))))) (q (q (q (q (w 0x6be6a9847f0f5a 0x6ba397c2bf126d 0xe1c6df80d301b2 0x32fc73481dd0112) (w 0x30d427c84fd0e5e 0x33ce2708be28113 0x31dc64082e71106 0x11fc3d6875f1196)) (q (w 0x31d62708c749bc7 0x315426981090235 0x1eb43938de30512 0xe141c18da708fe) (w 0x438e82ef090e 0x1c3c0b080f700be 0x1ec424580d30e9e 0x1202084c39f1542))) (q (q (w 0x42426683a300f2 0x5fc13f84690146 0x3dc02980631072 0x31d444182ef02c2) (w 0x1ec4243838311d2 0x232c4538aa10e1e 0xafc33d8949127e 0xe7c3978ea51d72)) (q (w 0xafc550894880f3 0x1e41c384870f62 0xe7c0448c350efe 0x22665f8e9f1cd2) (w 0x7f472688c50701 0x17145ff83bd03f6 0x2acc49d410988c6 0x3ae415f867b127e)))) (q (q (q (w 0x39321c2cea503f7 0x1eb44a0875f1b0e 0x20e4177847d00b6 0x14dc0bf88830992) (w 0x229c2738c671cca 0x1a2433384630efe 0x196202dc5c3094a 0xda41e38ce103fa)) (q (w 0x121c3d88a1b08fe 0x199c084838300b6 0x170c23184a50d12 0x15b44a4893f1276) (w 0x16e15f872f070a 0x32fc7348089186a 0x67460c40899d3e 0x199c4a085e51c9a))) (q (q (w 0x217434480950cca 0x25242e182cd095a 0x1cbc65f8e69057e 0xe7c04485171d3e) (w 0x2f0417386ea812b 0x1f1441386a91d6e 0x1edc34a875f1436 0x1f3c3dc87b113da)) (q (w 0xe0c1ca83931546 0x17942f589411976 0x13244fc867b0b62 0x232c2e184f1170e) (w 0x8247264109857e 0x309c71e866d0d2a 0x35944a085bb0ade 0x24ec44181091d72)))))))))) (q (q (q (q (w 0x1cbc2e182bf1196 0x5b45c384c91d0a 0x1b4474f8095186a 0x39a465f808909e2) (w 0x22415f89488113 0x3c41a086428113 0x14f406985db0862 0x13840bb872b0d5a)) (q (w 0x220c38b88030e9e 0xbbc3d687a91436 0xdb402b847f05ce 0x13e427e84e70d9e) (w 0x3a7c65f8089186a 0x229c49f89371cd2 0x28441c40958a02 0x10b40318151182a))) (q (q (w 0x7e40fa81cb08e2 0x2b442c080f301e2 0x16d433d8383090a 0x3acc24641f58a92) (w 0x1c5c4f6874f03ea 0x18bc3d687a31436 0x104c15541f5926e 0xf4c177819d0cae)) (q (w 0xdac1b78e450ace 0x7d423f847d06d2 0x16d404a89410a92 0x1abc15f89371286) (w 0x22461a84f909fa 0x2e5204ace69197e 0x3640d788cd0f4a 0x2541c38dbf01a6)))) (q (q (q (w 0x77427e84f9186a 0x2560448cbf1cd2 0xed434a83070d51 0x93c027800b0416) (w 0x160c68883970bf2 0x17cc2f881f315a2 0xda42648c4d0ace 0x16d433d847f08fa)) (q (w 0x5fc0a641af8a92 0x1424216830b1072 0x17fc72f86bd18c6 0xe0c5688581039e) (w 0x200c2458487019e 0x1e8c3d489ed1402 0x16d44a08549035e 0x229c4a181a90cf6))) (q (w 0x1dfc15f8937127e 0xa6404a8e8f186a 0x1abc19c8e9f1cd2 0x224367862f197e) (w 0x95873e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,119860593524871),(7,119860593524883),(8,981897982155915292),(10,10920940892388331790341),(11,3434412772862595250817342449118050543902728198),(13,9408978988365301678108),(14,521333856346938778160903031958348875096130),(16,4219246330294769081509776649846929),(19,66800826099900788803485832),(20,98967322140813),(25,127006949040225),(30,4685909879624235917343),(36,113263121064073),(40,131404995559591),(43,11693429340263836903191128004794737352919910621209),(45,23111879226146231969702083521333165145806294163476),(54,34564005130160320369675027064963498048),(55,62871559003799854209179781),(60,1551011958401648032689354416826331960974746593301885034516),(61,11601851323298928179294388378028403746622759116806),(62,30528218014090309706874897),(63,386605299826227137133964494015745254096900),(68,418462120805779408644152680513),(74,3428041691827482363185863139598401),(75,1581142),(82,1106912743459423043588),(83,108202698242201285311119367),(84,15975105562108967944211),(85,704576),(90,1384534),(92,84628054144112147782762501),(98,12617996333166656479239),(99,9076843046387410583591),(102,519972726879294641713184756069170202288172),(109,129660504112334830194294803),(112,25994340227052891329839108),(119,26598876928343399387545608),(129,1022660578643487147123047915570),(131,436969416320105756062311413913323630116878),(132,104090266918888408942258606254413430093613859081234836005117435924),(134,75564874335441879278280861),(136,784732759928838289384750348237709295458202949330028142614),(137,8191196642473344655502),(138,544759510679549850211432243333),(140,262463237744553761983627837444),(146,9408979019151762096290),(148,6383316631413488566420),(150,3449113),(154,100067638968341),(155,37269551888338747022155427160870809294019701653508),(156,174245675508129183787006637917866738049046),(157,77078356088885529764159643),(160,67405731727066671241920652),(167,115457138711704184554004511),(171,38689205319405180285083677),(177,3579064683011458121748),(188,725163654659670032),(190,725166955476254736),(192,869294794445946910),(193,9076843046385531379878),(197,1842008535035191302),(198,62870599741582824055120008),(199,1013430876934627488),(200,103367843486943064869183567),(201,1139548159779242141),(208,89464348029149190027550728),(212,15438527295453012996924935869834776476381103005721),(213,6405498034435238834249398720960292371419933660617816089550526353221255174),(215,254441409186427185157195474727316236554627109278646292),(217,76473265985273361182818473),(218,9335097462319832539309),(220,810742502202318980),(221,38689205287875585652465693),(222,1026915284316102788),(226,17124718266894793962038862980882986180952581989164153653428230),(227,95790654878785048583605599323314809486276461422911511),(228,1324114368627269638),(230,1148548762434330850),(234,5152341178370962201361577613508743),(236,819750800968704134),(237,1035923583082487942),(241,32038674249289998237229062),(251,1035925232752582793),(253,1044928029128392776),(256,309052791132707841708406823654997910529897734487457796),(257,1806001728584532012),(262,115457138711704185628008527),(263,1540340480276627543),(264,102266259734690),(267,33853944744784538091667493),(280,27038962371691806019827908198121344988148683292676),(281,11693429362042739417302354455190497378899633274886),(285,84628054238689389224984581),(287,58492968715571784309974352511724281888),(300,14610298719827592028177),(301,14610330271413866733609),(302,250090486997195735247844745233),(305,9335079443514820132892),(306,1639370194458222636),(311,8781695141208258961583),(313,869296994879152144),(316,2531968512001147563179133290161565502512803123077029806124),(320,5132046386947922168615372374401169),(326,1801471740275482642),(331,619044376919470616649068347538),(335,1032478868838883080231625195573),(340,257522056795237601302127345684),(367,5152281742740121736583994464714894),(368,1108009767241474203),(369,2596428234849711257023324682379337),(377,11363433064927097757716),(378,32038784983802034472189980),(379,1139516821281816738),(384,1148557009375109293),(388,9298023808193998979227),(390,11693273235045619500334933902062159308008173281300),(392,8892393620597171101872),(395,787360997186823931637027627038),(396,63477086921929593147719996805176737822),(397,869299742987010207),(398,1148524020670759074),(399,9408979019151762096192),(400,13208364209916567396422),(401,3416421),(402,1148555358832697503),(403,860288145685758111),(411,1842008532686258180),(415,784722283245672635756459728065849640284118805704601706519),(418,75564874335441879613825181),(422,21269615559049534883946869228933873696),(426,12618144953603694714950),(432,108312969494662),(433,896305396087570564),(434,14631461010),(435,15436906723),(442,11953940561512800755716),(446,112163609419908),(447,125357748953220),(448,125358017388676),(453,1026913079789002789),(456,6127144061049989577758990581138530206555706380276452426981382),(460,113263121064070),(461,1035951623917592710),(462,126457663250566),(470,212945635988693620552458354692),(471,12101519019901194674201),(472,819741999438700567),(474,68009604521225754697244822),(485,6428444944348184812102010916507593897930850874613810990342153),(486,1567311500640231452),(488,9408695262138332397718),(489,15053020595190753755202),(491,923326993851793540),(493,89464347903039054343864345),(494,932334193106534532),(496,3991977687542609296293890848450006720660520964),(497,986377388634980484),(498,10330573045874991194120),(499,119860593524899),(508,626465670110027306240200417305),(512,140204712763580),(513,9224480046622554079378),(519,7383678542890939560975766636560425),(520,69288037739148315056342265448676605958),(521,6267527041043087170790134653304852),(523,609138438938087854518983508102),(524,500916914047728736808634654312452399169564),(525,124826276857160326758129737),(532,267426484283635801780595769380),(544,316951037621258201802096492582),(558,2629913),(568,1144046262788145326),(569,178283313818643190094904737796),(577,316941969902780275446457303060),(580,2231322579063310946033274303594518),(595,8892344074403931488409),(601,77077323039681759478480920),(606,1013430327178428571),(608,5172633491494854340824332420513951),(611,76473782476094126723580058),(630,106390194929469434559201311),(634,13134550210374361489413),(659,178283314408939000453610389508),(663,2576128491667288936085704660795396),(675,626472015457704100461051379764),(677,9408979020254293754028),(679,262472608211071987804453117958),(695,9335097462319430082761),(701,2596366326361586435410575623372820),(702,12215066688),(706,1071984270166769830),(708,4685968444011913281567),(722,140204713033950),(744,27716837426),(745,123315119551120691188826178),(746,2292179711696774792755624393572369),(747,31240779577656690581273054752091244337029947006982),(748,911162559226249509119439003696),(752,60487095108637490171915278097915912212),(753,9335047906772287815708),(764,1144046262788087982),(765,76171182117838041390874820),(766,3186971),(775,130856783364222),(776,1148557008703971487),(777,14462814868921438027822),(788,1080995317645164718),(789,1540300898059345990),(790,1144045712428351662),(805,2843685336058224894583609478252552605832118406),(808,1387143323806244889),(811,15089828501747556081668),(817,9408979012004332454045),(823,2596428234849711229998977534656534),(825,70126147096801536703266948),(831,72241509008692407438663830),(834,119988322751631005075972102),(840,2556329034488485059160392271928131087825145240674715729926),(853,2821379143184480994498338360671455288979800212),(857,1148557008704356527),(865,849265557261980495376026419238),(868,140203706269886),(869,138553767559237),(874,125733008043305150622335008),(875,693306871537807974485215879188),(876,1769950938648330244),(877,8191210140627843006487),(878,1144006670839177256),(879,15237249312708716838931),(880,3285263),(881,1823994134176776196),(882,9224412492627606724791),(883,129662016957052695708631120),(884,2064448),(886,3514653),(887,176477790994452),(888,135255501119641),(891,3350793),(894,316951037510537185169835950112),(895,15384809751750262292499),(896,1085497268072390852),(897,1751958533056086060),(898,125732343802867218601263118),(899,19948382936384840604368900),(900,32946918338680239438708780),(901,3350807),(904,2924887),(906,3514649),(907,3547417),(908,4685909891719534911517),(909,569581535867619674721146438732001516044841402667798102478029899112454),(911,3318043),(912,115457101755155197461012511),(913,103064505213886385210654752),(914,262470492037476332793191841836),(915,3547421),(916,8117288054694178029629),(917,6428530769337043311248171229469978544243187730175798011904006),(918,911162558709727164257830248496),(919,1384515),(920,1148557008569860269),(921,3252519),(923,17677103219608821869246884045269274237337113000361070774624276),(926,3449129),(927,881506399244266231986032812052),(929,3547433),(930,2271892346101135253292025345753104),(931,42374274424408124650016757065467543709),(932,14499618272979467206722),(933,1819512527466643500),(934,1842030525603495980),(935,15348087433923989241863),(936,14942340130748496445506),(937,229256362475570),(939,2531609),(940,160950945671151468505186172948),(943,3547445),(944,981897982156111924),(946,15089724917309073899550),(947,981897982156013608),(953,3547457),(954,3252551),(956,2150183033198643116711202311913476),(957,3318085),(958,38689205305894383684681748),(959,38386641791570352967720980),(962,913631184310907908314039132185),(963,3481929),(964,31435871794171488485277716),(966,3318097),(967,1416251145350923398515126279126540893527908377),(968,32644834507276465109278756),(969,1026940575633997924),(970,900800198816596040),(971,14094442946197835333726),(972,138548264091780),(973,1148557008100057247),(975,1144034165945630846),(979,140204713017532),(981,3481957),(983,36876037982436770015780886),(985,586850375610181643340014190612),(987,3514711),(990,1148557009375518942),(991,1080983771162443888),(993,80273342496854),(998,3514721),(1001,1035908187637710950),(1003,107901352276055761768742960),(1004,1139548160853319868),(1007,2941225),(1009,3449191),(1010,3481959),(1013,684627416702812184),(1014,16576921702),(1017,38690312137562053356797984),(1019,515040184581669561794747834510),(1020,8264965591174996852832),(1021,2292130184724220264900957787332628),(1025,3481969),(1026,27038962371691805898150786875138827040799370395652),(1029,227057339220018),(1030,128453091209504457738747952),(1031,981897982155816976),(1032,107598382910851808959569961),(1033,126034354072493372836585513),(1034,51177427936563469212387987540404125700),(1035,51177427936563469212387987541813526534),(1036,8560329705973257527462),(1037,1148541615004549255),(1038,3137893),(1039,9335178533160573698252),(1047,4888635188480499354405059534512278),(1048,96718788372538105631473689),(1049,8486403092793753395252),(1054,631425893670432554441829171358),(1060,18777495616067495222851165422361100332),(1066,169880721227796),(1072,548888),(1073,8855473082259450224692),(1080,4549852937414294849610095199145540102765690928),(1085,140203907670242),(1092,1144039663100477509),(1099,14905541226988472623148),(1103,76775681939149551442460846),(1116,18777597050402363529304283675741339692),(1120,112163609419941),(1122,9335137996365679403184),(1124,9335065929974206136480),(1126,186922882850869),(1129,1144014365272825887),(1130,1148550411634589793),(1132,1071984270166999137),(1134,2576145825548291014478687577382980),(1136,1126026915805282482),(1138,15053034108739421585474),(1142,69288037739148315056373792295335641094),(1143,13208440776058035019846),(1145,9335137994716076212392),(1147,316939248823444847516824272913),(1153,6247244621162532862840330308976646),(1160,139105000063069),(1167,812122821762973238486863740936),(1174,13208620918393929523270),(1180,27808540784355812424450056),(1187,7748766872353378643851472991404070),(1192,15975348768584749056008),(1199,123314603042287727235702850),(1204,21269940112270350741253668589684523040),(1206,229254080528404),(1208,2150190453584585897409895756611588),(1210,1148557009710989502),(1212,111229993524735999197642800),(1214,111229994015636605253779504),(1216,123314603042287727034376258),(1218,96718788444595699669344288),(1224,84628054391816724358004743),(1232,792320313167186490822284804117),(1239,1148557008301383839),(1245,252564251418715710793019604996),(1250,8296352310013491277385584049537028),(1255,5172583969358076896419974768468118),(1257,144295676136062092850998841153009431527444),(1259,15385052988466640126029),(1263,12618036870511575359561),(1264,12618036870511172706383),(1265,2892057),(1266,10367493556174091501590),(1267,232759326963731751916120752136),(1268,12618009843414641926169),(1269,1387141674538803225),(1270,3383639),(1271,2810185),(1272,9076838540031285583911),(1273,1071984270166614182),(1274,115457101795693092269465662),(1275,2810137),(1276,28413003779731519931858964),(1277,8523404687681248616600),(1278,140204713017564),(1279,1531274456679915540),(1280,3383679),(1281,1062970470419120180),(1282,119307280056392),(1283,119303454654488),(1284,140204712886460),(1285,2810197),(1286,316940458597828211881936158740),(1287,2596462900193125787698196449402950),(1288,2596462902913688519698325548236832),(1289,1416251145350740837018629659221784312183922717),(1290,5172640915508128113312758343737525),(1291,1008925070632681544),(1292,2941271),(1293,3416405),(1294,844313797104838970427400970313),(1295,1049422282772512792),(1296,2596388618048186536244432255549472),(1297,11400664334043095466032),(1298,977380085454143540),(1299,139102985756733),(1300,16576921686),(1301,2596462900193605457090606491222064),(1302,111527465611576750140743753),(1303,1139543212245614780),(1304,139104060145843),(1305,871548175221081539510446596113),(1306,139104999931965),(1307,139104998891581),(1308,13577380161132121882672),(1309,1139548159443640477),(1310,53174109757298990929493247835167391776),(1311,3416373),(1312,1139543210634739869),(1313,3824722098553589055442726520544150377799893045),(1314,1535756613347213332),(1315,3246933230887956152340),(1316,32644834507279763912720452),(1317,31435797993684394429415444),(1318,96718788228420167501348881),(1319,2596462902913799258717260348112944),(1320,1148522920622260386),(1321,11400664334042961149984),(1322,17114661080),(1323,3514709),(1324,725163659088871452),(1325,139102986403949),(1326,3383655),(1327,626470203840285489743847989396),(1328,128453091209503357958488112),(1329,139104999669853),(1330,89464679944432381115809817),(1331,9408852906269245431961),(1332,1139548159779184797),(1333,8302007725051375820960),(1334,15237506058024618049606),(1335,9335137996364538290345),(1336,7748766872050519959116362566647870),(1337,2596428234244067602451461721817108),(1338,15571149016),(1339,100066027315221),(1340,11806641357087226429488),(1341,12147949592),(1342,426008),(1343,1253428),(1344,2793769),(1345,1567305453124837404),(1346,628941247145531512119742349454),(1347,711652310518341665),(1348,3449175),(1349,2596462902913799227184365301325894),(1350,96718788507663686974177311),(1351,3449161),(1352,3925396715387974745961981480838977482926915590),(1353,1148557009711120606),(1354,900803498021822473),(1355,3813571725788028250200458065588537836364152836),(1356,3023129),(1357,1139514621721690274),(1358,190836766552482839011568706870765952101907666775359556),(1359,98966247776308),(1360,1032518466214329238076111888404),(1361,12618144956902229598278),(1362,31435797966662247714988040),(1363,9335097462319832735940),(1364,9335097462319832735908),(1365,1139514621251829917),(1366,107598235332395619655786537),(1367,89464348029142593159110694),(1368,89464680070535919931039782),(1369,135255501316297),(1370,1531277205525930013),(1371,31060567259791251540058258034441628011458411700245),(1372,1026930679088717888),(1373,38689205319405180285067289),(1374,115457138711704186299146334),(1375,316932297389292598356305248276),(1376,15053020599040051101762),(1377,1085498367650955437),(1378,316951037030912844700194488352),(1379,1148557009711120574),(1380,100067437764742),(1381,1148555905367113890),(1382,3514697),(1383,1144046261780881473),(1384,127008962560166),(1385,12581075792630986735624),(1386,1531279404549349396),(1387,871548175221081539510446325777),(1388,1531279404817907785),(1389,98966515687445),(1390,1787965337157812228),(1391,21270224078386015904499766873299623953),(1392,12581251468754810495046),(1393,4685909894469454970900),(1394,465545827166514644037136952800634645184599),(1395,2810153),(1396,4888635150094152782792529269153865),(1397,812119194395110487953636663321),(1398,4503148070659668846165739286274198),(1399,1026930678283411508),(1400,125357748830277),(1401,2292152472179321693110489315483668),(1402,99136086609449551411879961),(1403,1950087779065298969),(1404,3468402265407464062996),(1405,1044961022799282245),(1406,1044961022798503973),(1407,812120101089475198925517692953),(1408,1080989261941514281),(1409,14610298737421724516418),(1410,106692426456441132325404720),(1411,21269940112270350741253668589885849632),(1412,99136086627472196929921094),(1413,900799093062967305),(1414,9408965512753745215647),(1415,102767107283366575902031892),(1416,11400484171913575432200),(1417,18777455066106893195242785382301466660),(1418,89464680070542517336350758),(1419,3394597243923630047252),(1420,62870636590033324993511560),(1421,1387137825643986969),(1422,9335097462319832473764),(1423,180875568906260),(1424,102767107193236857987432468),(1425,102767254987942251570331668),(1426,864776896871931929),(1427,14093889002891697963059),(1428,3246933215492914184200),(1429,154487289839636),(1430,1531277205526126660),(1431,1751936540138848260),(1432,229254349127700),(1433,2064565),(1434,13208332683068834390054),(1435,2810165),(1436,3481897),(1437,10957762314144546209800),(1438,5571331089806661984276),(1439,9335137994716411764893),(1440,574472489769213077312093102117),(1441,2190757759251544668348219971371016),(1442,314470321470415540720478142508),(1443,38219361806426911141134929282891694088),(1444,734156016010969188),(1445,11693429340264335627363346564566296547652972740614),(1446,2596428236965737314760591606677542),(1447,124524082295756912652320816),(1448,3800443658183540654100),(1449,9335065929974206242976),(1450,9334917261701163778078),(1451,31133566511758589951508521),(1452,9076843046387410083975),(1453,1148553160883462334),(1454,812122821762932697843544236040),(1455,8744770121815262077088),(1456,812120101089506725772176728081),(1457,67102393539577835217404049),(1458,111527244178577625526616072),(1459,21270224078383899693974583369707757585),(1460,13208364209916567396390),(1461,31435318265738591692029960),(1462,911162559226249511320073068592),(1463,106390195064580722116984864),(1464,1540282755446284310),(1465,1013428674152357981),(1466,9076843046387611910255),(1467,12618036868861905264713),(1468,6937118937417401663127364347551766),(1469,77078097884006443725979810),(1470,77078097798411661318832287),(1471,310374907631947240924395466014091417723028),(1472,139100838273117),(1473,10330573015638824132627),(1474,38386973837479376276660244),(1475,38689205319407381657157652),(1476,66797874337091978355015700),(1477,139102986404027),(1478,62871780364728738858016908),(1479,981897982156210240),(1480,95792573233500767248660829649122522956224558599913478),(1481,186931808501780),(1483,38000458812220255624924227427089399869580167528468),(1484,106390195001530327132381216),(1485,983009019246889179402557710361),(1486,33853944744784538091667500),(1487,1603340298196131876),(1488,13208337187768711176199),(1489,10330573020586693566469),(1490,732949363142068955020605325318),(1491,59490092536499556629272611392586375200),(1492,13134568226422474448964),(1493,11363649242107861958661),(1494,12396716470724299653136),(1495,7221399456603135280277596391374876),(1496,2150158270771006118223683948429316),(1497,14094388903002306986078),(1498,9335043396581295685780),(1499,1720445434923409502),(1500,2150175606465433819537749336842244),(1501,1148556456263868446),(1502,139104999932013),(1503,812120101089506725772310945817),(1504,7748752017072907259816721550794784),(1505,74357461157846294518423702),(1506,1531274456746631187),(1507,89464348029139843910148101),(1508,2109588490735310581555671108583432),(1509,7221164283057729943153543209590852),(1510,869294795519819792),(1511,316951037953331118674845065266),(1512,9408979023553701355727),(1513,14905446628855839596585),(1514,74357830281905344559374511),(1515,119860593524822),(1516,4259616578594857141790073091914923799635935276),(1517,2596366326361660276430065990025236),(1518,2596366326361586435410575623356424),(1519,15975276707141816360965),(1520,15975276702193544249352),(1521,5132058769069541985837987443212450),(1522,1139543212245352635),(1523,89464348038143194538647559),(1524,247610980104290664207699984388),(1525,76473782548131927001776290),(1526,99139185693987378546917384),(1527,9335137996364538290321),(1528,1535760461839237140),(1529,122408425186410819356295234),(1530,1139543210634682525),(1531,2109588490735310590562870363340808),(1532,846840451219170722520232132615),(1533,2596388618048038926244901134958600),(1534,609136625549358428175966994566),(1536,1135039056150536257),(1537,1135039060378656865),(1538,77078245480486929828659406),(1539,129662016957052695708631072),(1540,9335178501271581368413),(1541,119310434631777),(1542,9408965512754818834591),(1543,1482838),(1544,3394597259318671998996),(1545,9224480046622755741874),(1546,1144046262788169902),(1547,31435797993686594795110436),(1548,76473782525560044204097556),(1549,7674638256168252850309),(1550,1035913682980986908),(1551,13208945174268498165798),(1552,8818412966427470717088),(1553,8302007724501753921695),(1554,31435797993687144550998036),(1555,1139548160853319900),(1556,15790989457674050715710),(1557,128453091209504457470115888),(1558,8892375604549595537584),(1559,9335047902374241239068),(1560,316941969976585270539126571030),(1561,15237474528978331689033),(1562,1384472),(1563,115457138711699237825658942),(1564,21269940117222110898395189689482346528),(1565,8892375605650315141217),(1566,37726438434178857427459052325098248361242289225772),(1567,13614192579538177277990),(1568,139102919237789),(1569,12655042965143426940990),(1570,871548476862200096563560718367),(1571,1540340482491293783),(1572,255046177048825345263947931721),(1573,1062977070912282788),(1574,129757876101316),(1575,1040457421293019271),(1576,108202919607636519910301769),(1577,130857387728993),(1579,140204712902846),(1580,31435797993684394764959764),(1581,85839452097665674579779604),(1582,1860035030454681622),(1583,2576145825547958968577912887386120),(1584,32644834507279763644121108),(1586,13134590746619634556964),(1588,1531276106215915540),(1589,12886384704),(1590,84628054391823321830498329),(1591,72846562344937563495145669),(1592,1531277204183556121),(1593,8302034753247350349977),(1595,3246933234736448290836),(1596,8892344075504718184593),(1597,1148555360108077278),(1598,72844237712862870622011528),(1599,557140121031335525053537443990),(1600,1387144422915194909),(1601,70126147164355531113824388),(1602,1148550410023714975),(1603,1148557008569901229),(1604,13134550210372281212969),(1605,9408979023553700946079),(1606,1148557008301318303),(1607,4501446939737518915604),(1608,16175128792),(1609,15504023768),(1610,9408852906269245431953),(1611,96718788372538105765691423),(1612,8302034753247350333593),(1613,9408852908468805558429),(1614,8707908163813707849909),(1615,1013430876934635615),(1616,9408965509455546138830),(1617,3992318007127934411533373064717028596948434985),(1618,8892393620597372231855),(1619,68010194893607205894095007),(1620,7969714099905477402633),(1621,5152358512554121880115829651734681),(1622,911162558709727164256689332265),(1623,128453091209504457738551344),(1624,70125667436420724566597797),(1625,1148557009375502524),(1626,257522661737870855768969347113),(1627,9408979020804116619421),(1628,9408924972659309617328),(1629,42041825436217687947984793133521322141),(1630,1062977070777794597),(1631,1384469),(1632,871548476862218111512295505951),(1633,15975456864322929950752),(1634,11806776498615380090928),(1635,1148557009375502556),(1636,7221379694600490660604196099391556),(1637,139101979844796),(1638,1387207095547764756),(1639,12618144951954360025119),(1640,32040297639337375192899590),(1641,2474711493702668054280732106203156),(1642,121509458256037),(1643,9408663734191356371094),(1644,71637415128356456089854150),(1645,1144046262788145329),(1646,12618144960201368461391),(1647,71335183677961896854094021),(1648,72241878047170969931948228),(1649,347128061958699939300617637132049500774425),(1650,462801633332184017381191570540257448730630),(1651,108202919607636520111628361),(1652,9408924972660920205478),(1653,887308094182588581),(1654,584377824689863841435209760933),(1655,71335183677961894706446504),(1656,9335079445721964462180),(1657,42041825436217687948007311132933243037),(1658,1080990362929848399),(1659,981897982155882520),(1660,68010121075104613951676598),(1661,9335178522162974015650),(1662,1139540463332106397),(1663,131957436235919),(1664,89464680084053315413131272),(1665,7969682573058819293217),(1666,13134550210374361751588),(1667,77078356160951921707589732),(1668,84628054184646193696636945),(1669,12618036865563303157782),(1670,1148557009375518910),(1671,131405062922374),(1672,8523413685532104114310),(1673,871548476862218111512295497753),(1674,139648580722783),(1675,111225898279992691584786471),(1676,9408965512753745240223),(1677,1032535084037082625523725967380),(1678,1072182108522799292965508685844),(1679,3969686470582679748221268326546125840978395172),(1680,14093889002892771942487),(1681,68010268423848631332905102),(1682,252563344724350999821138575364),(1683,2576128491667288936085707345477676),(1684,1013429776952729733),(1685,9335178533160036696237),(1686,84628054391829918900232200),(1687,106390194929471083827011616),(1688,2064537),(1689,1008926177124515936),(1690,9335137999664684048585),(1691,2150190460839210870385628521054212),(1692,9335047910074916995096),(1693,812120101421584155593287475268),(1694,13208364209916566986790),(1695,9335115473968086614172),(1696,11363649242107862130708),(1697,12953255960),(1698,10201071640),(1699,139104060407987),(1700,1139540462862180517),(1701,1540282755445891094),(1702,28413003779749662276395028),(1703,864795044384989340),(1704,119687567288493311217205314),(1705,262470492037462823644113813510),(1706,247610980067397176060280905734),(1707,911162558709718157057434591273),(1708,89464348029142593159110664),(1709,2150187984958800258232302042628102),(1710,10330573027183293546504),(1711,12654862765077332918280),(1712,111528129662833258088038480),(1713,31435871794173688448360489),(1715,272378244514577812723161440294),(1716,71335183677961894102401192),(1717,115457138711699237825658931),(1718,21270224070954446290916315663280898073),(1719,1013429226996031622),(1720,27039040427022260400586103174857123343236390338564),(1721,13134550210374361653293),(1722,6752319048186298007582),(1723,2150190453584401461496005454520324),(1724,810717208602116126),(1725,107598235332395619991330857),(1726,9076622340864583655447),(1727,96718788372538105765691417),(1728,1148555359033942175),(1729,10367534088570737860630),(1730,1328598175166021636),(1732,871548477969117336475181703241),(1733,1878041181351747609),(1734,2190757759251544668352068463411268),(1735,2292182188181463838263381710028846),(1736,11363487112520337170452),(1737,2596462900193384091659772153749577),(1738,93091014645392451370721300),(1739,76473302878739515617616004),(1740,9408969981714796634262),(1741,245019256846076880535025400743619979304964),(1742,11363649248705133256724),(1743,945824880326154566981942403105),(1744,67132017694849742826171789060352581640),(1745,1013393487498035224),(1746,9335065921172810563614),(1747,262470492369504218070599090194),(1748,144296839210555928168030771995941166981159),(1749,9076820505846399418518),(1750,74357498236005667501957255),(1751,9408924972109151125670),(1752,111225898279994892218916935),(1753,11363487112520941248532),(1754,67798375982450341819159346552366448702),(1755,871548476862227118711013695520),(1756,9335079391288017813534),(1757,9335137992515777699993),(1758,1139514621787897884),(1759,9683596966378340657851621644672086837400835375124),(1760,1139532213974204444),(1761,14610298723676822274079),(1762,6896266879848449680114073011798020),(1763,9408830375070526111808),(1764,9335178527110575079536),(1765,5132043909859102223147538257412124),(1766,9408979014206577410160),(1767,9408979010356809818184),(1768,9372085538152712339582),(1769,9335061429667811295262),(1770,15436292198),(1771,77078356052833639711621144),(1772,77078356133919875562078238),(1773,9408979010356272168990),(1774,221503179748899274914328829243059228672316329710108676),(1775,812120101089538250969568321543),(1776,631425892895669319290288210022),(1778,138553096519884),(1779,9371959419221405409406),(1780,1035947774888738918),(1781,631424986976153428354602909855),(1782,13134568226422474448932),(1783,810734804546076693),(1784,886453928013460644046087454743),(1785,6896281737547436925804364555321364),(1786,14905446628856040955950),(1787,1008905282778824725),(1788,631425893117043759524246388760),(1789,13134550211474074664996),(1790,1139548160047677613),(1791,1080962876816883733),(1792,98966516727829),(1793,1026919681288339477),(1794,1148541611312218142),(1795,1955489992997716795398),(1796,9408663727593816768563),(1797,77078356160942575187378334),(1798,76472712479359561232523328),(1799,626473226634503924777362038946),(1800,9408843892471847182400),(1801,100066028355605),(1802,54406310894558284142026775),(1803,9408848406517640323168),(1804,1148541615004368926),(1805,2150165701131214266715997141704722),(1806,1013431975908999321),(1807,11363649248705133297709),(1808,119860593524918),(1809,96718788372538105631473681),(1810,71282447736864191190079033402181492757),(1811,255935611131034499861300830334418832683533076948787206),(1812,8191075032088662097983),(1813,1842008533156143110),(1814,55314222996614889862103064),(1815,285858029665077108928198227525858953085592618406527004),(1816,8302039248048468779060),(1817,59485184133954047590189051619326484501),(1818,8892344074404334141599),(1819,911162559226249511320072618031),(1820,257522661479598424338526142472),(1821,9335183037310225391812),(1823,8486186877130685800471),(1824,68010305529033449633153048),(1825,12282257460),(1827,9335097462319832473769),(1828,98967389143061),(1829,555399311443214344427040748572495107866656),(1831,9335119980315284979874),(1832,32154463422797814247199426987743289551225159204868),(1833,3023169),(1834,2596462900193273384170983353147465),(1835,626467786025566776830234755204),(1836,272378244514577836915504635977),(1837,95792573155445437459401149397362790480808375222435846),(1838,1013431426018943123),(1840,9335178532610280775842),(1841,9408979023552426246306),(1842,9335065933273478979741),(1843,135255299915945),(1844,1384500),(1845,17046904958),(1846,8892375604549394178212),(1847,1008928926910218396),(1848,445705565828766565157809889302),(1849,140202833682601),(1850,9335065932723052249140),(1851,911162559226249511320072757295),(1852,2150158273491163044391430960373764),(1853,21103644603739338064638726413691797510),(1854,1112516666678870180),(1855,128104446869576),(1856,2596428236361126799469441966415889),(1857,11400484171913575448596),(1858,38386973837479376276856861),(1859,103669226351082535891025988),(1860,144296340709492686594554656263010034827284),(1861,1135007722082852996),(1862,21103786620225480697436294949256937516),(1863,2596462900193384091658122886307913),(1864,2150098845719631791801134055735300),(1865,2596428230315353859130941610557457),(1866,74355690216367624021074070),(1867,125732343992048642943541321),(1868,84628054292732034997731348),(1869,1540353674013499414),(1870,8560226109437798056007),(1871,2064553),(1872,631424986754742961525400789149),(1873,29319698144460634157424660),(1874,128104446951526),(1875,89162190343223924555874370),(1876,254448167070265264233288025384440151053193739195924533),(1877,279805884528870629689344032776),(1878,17677103209132138625535201878826360603765678634299849626206228),(1879,2576128482901765028581510140182532),(1880,84628054292730935486087176),(1881,84566322337525303066382146710658085634081669456756742),(1882,17124718256418110762923227358143214218970221313467880914960390),(1883,462801633332184017381523634450480094175252),(1884,15436423270),(1885,230056137966937214896210471591247157469208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3c04a82cd1d75 0x3645c841cf8112 0x7d60b689f901a6 0x39a404a84f1039e) (w 0x25604486cf197e 0x3c20e7ce7f03f5 0x3641c78c5d0e1a 0x2c5c4f58a1283f3)) (q (w 0x1b3c2098bdb0af6 0x78a0fdc16105de 0x15e4187831304ce 0x1dac3f0834b06a2) (w 0x7ec069848511da 0xbbc0b081f90e36 0x229c2528e651106 0xafc49b893f1276))) (q (q (w 0x77427384fd09f2 0x30d465f877f0d9e 0x2540e786011cd2 0x34820fdc0891d3e) (w 0x122c08887b7104e 0x32c473e42098d9e 0x78c1768c768417 0x2af418783130cbe)) (q (w 0x29745008947186e 0x78e367847f0f46 0x121c32f84110f61 0xda410583831516) (w 0x82406980d903c6 0x12942e389410d12 0x24dc49f893b0352 0x73c30081fb057e)))) (q (q (q (w 0x32fc73481dd186a 0x6a604a80890d9e 0x1c3456889ed188d 0xf2c2b380f703e6) (w 0x250423f854906d2 0x24dc4a1878f038a 0x2540ee8e7f057e 0x133c4fc80d90efa)) (q (w 0x1b3c61a816d170e 0x39a465f84f10112 0x28046b541c58352 0x3dc387870d0822) (w 0x78c1ad878f0796 0x34c06c84cf038a 0x5b44fc877d170e 0x2540d484f1186a))) (q (q (w 0x1b3c65f8e6903ba 0x746da40898112 0x286c1918cc8803b 0x342c3d787b10d16) (w 0x332204ac54506da 0x286c191829f0d16 0x2c2431883208353 0x31840d487830fc2)) (q (w 0x25220e2c36d0a8a 0x3ae415f894d0f7a 0x135c26e8e2083c7 0x18843598cfb03e7) (w 0x183c4a1869312ea 0x1fb44a688cb127e 0x82627382bf03f7 0x1b8c3f087351be1))))) (q (q (q (q (w 0x6b40d480d301b2 0x1e241b68545012a 0x7ca105c3870186 0x24fc6e6867917a2) (w 0xafc4a0894d1292 0x30d40ee872f0416 0x13ec27f8dbe853f 0x3a5a1a0c0c301ae)) (q (w 0x15941b4854312da 0x2df42f981b10ad6 0x229c33c85ff191a 0xafc4a688cb0c1e) (w 0xd046e98db90b7e 0x8241c3829f038a 0x22461a80c309ce 0x338a0e2ce691d3e))) (q (q (w 0x25344a4893f0a16 0xa7e75281e3057e 0x22d21c2c0d71d31 0x38640fd4397935e) (w 0xe8e15f894d127e 0x2c32240c0c31a99 0x19e43498c8d19f6 0x2534465893f114e)) (q (w 0x286c23e84c9057e 0xe8c1c384870f62 0x30d406181c50902 0x7160448e9f1cd2) (w 0x1a2415f85b51285 0x1fb461a80e7095a 0x25022d8c517073e 0x253410586791cce)))) (q (q (q (w 0x39c25682bf126e 0x71428b85b1186a 0x3a7c73481dd073e 0x39cc49d41c58112) (w 0x16c615f894d127e 0x16ee286850f1c41 0x27b465d838313d1 0x2c5c38688830992)) (q (w 0x229c06b838502c6 0x252430a8d350b76 0x25343f6816d03c6 0x78e15f89431196) (w 0xa2412f829b1a3d 0x3ad46bf834b0cc2 0x34c06c87730f56 0x11f458b87ad0f52))) (q (q (w 0x25d41858cfb0992 0x24dc3f684e709de 0x1df44a686931196 0xafc49d81e30da6) (w 0x30c2d8816d1cfe 0x3a7c04481c5186a 0x2aac354429b9cd2 0x2e1c2e1c8830992)) (q (w 0x232c0b6829b1576 0x78c369894d0d26 0x16c473f82bf1276 0x2240e28c350186) (w 0x2f6a14dce691d3e 0x229c173830b01ae 0x188c308854b158e 0x5b42a6829b040a)))))) (q (q (q (q (q (w 0x18bc4a1894d0fda 0xafc49d81e30da6 0x30d406185b11cfe 0x39a474f8089038a) (w 0x2e1c264856e8537 0x232c5be84e70b76 0x55c2e18b168b8b 0x171445380d709e6)) (q (w 0x314c2a486231c8e 0x78c369829b1282 0x232c4a1893b0d26 0x1fb473f82bf129a) (w 0x71406185b102da 0x30d47348e9f0112 0xa6e3f0832082af 0x7e458b8691090a))) (q (q (w 0x2a4c67d85ff0992 0x16c40b684e712ea 0x1a4c33c88cb126e 0x30c0ab82bf129a) (w 0x22473481c5186a 0x1c8c23e45c39d3e 0x33ec53784c90862 0x1a4c60689751bd6)) (q (w 0xf0402681448b8b 0xff432582db0312 0x1b04183827f03fa 0x2aac537865b0d4a) (w 0x100422d85eb1a6a 0x27e406785c50b76 0xce414c8c0d0b86 0x15b40b6851701ce)))) (q (q (q (w 0x232c2d88ea3114e 0x171c4a686930cf2 0x30c0ab82bf1276 0x3a7c0e28e69186a) (w 0x93c54941898112 0x19e427385c312ea 0x22474f82bf129a 0xdcc32b81368b87)) (q (w 0x36419f865f0722 0x170c4fc8b8701a6 0x6244a486d30efa 0x24dc2d8816d0a8a) (w 0x30d40618157057e 0x6267348089038a 0x2c5c3d1848514d9 0x391c264854308fa))) (q (q (w 0xccc2ff821119f6 0x139c4ba8a930656 0x39b21c8c6930cf2 0x171460c85bb033a) (w 0x170e34988cb0bca 0x183e54986271941 0x15bc35485bb1556 0x2aec5c388830992)) (q (w 0xe442e189490da6 0x1a4c2e381891282 0x2534465893b0cf2 0x15b475182bf114e) (w 0x30c2d8816d02ae 0x3a7c73481c5186a 0x215c33140898112 0x33ea0abcdf71c02))))) (q (q (q (q (w 0x25d46fc86b309ae 0x2a4a0c4c8570d26 0x121c67384e70bfe 0xdb40d487b10fc2) (w 0x7161c386790a8a 0x1e521c8c6211525 0x2df22e1c00f0012 0x34e42f686318a1e)) (q (w 0x303455586a90d4e 0x18c2325c8570d26 0x1aa43538d390be6 0x18c642b86931556) (w 0x143c67b8d390add 0x18c41998c570a1a 0xdb40d446318cf2 0x1b346c946918a8a))) (q (q (w 0x37c421d8ea68dd7 0x1ec43f083a913be 0x383221dc6910f06 0xafc441471b89c6) (w 0x1cbe5d988d88e47 0x2c5c5c781511845 0x1e9626484dd09ae 0xb243d7c2bf1269)) (q (w 0x6941b68a468f7b 0x122c5b9847c8f9f 0x1d543ae89ed14ae 0xbfe17f819291d3) (w 0x2ad24f4ca4508f9 0x20424f5c75d14ae 0x11dc3568a138bb6 0x189467b4a458992)))) (q (q (q (w 0x19ec2d986f094db 0x10ac21682de9613 0x2a1456842df8c4a 0x9341278a8584a2) (w 0x34dc5454b7388e2 0x1e225c8c65f0516 0x2c2449d4789834a 0x1f1c6c44b959286)) (q (w 0x33940c58a1b1582 0x23745218aa30712 0x290e1b686cd0886 0x11f25aec06516b9) (w 0x298250ec6cd143a 0x16dc4db4a618bb6 0x37244a04bb38b5a 0x2f6e332867d1b7a))) (q (q (w 0x2ffe4a085b71291 0x24fc4418dbd0325 0x36a2623c6650cfa 0x16f44a04c558d1e) (w 0xb2c6a14c639276 0x217c160893498cf 0x100a658cc6718eb 0xaa265dc00d0332)) (q (w 0x25d2154c36d034a 0x32fe34986c50856 0x12ec36382dd0ced 0x17cc5c782110972) (w 0x233c3d384010d52 0x1e9a664c6790d26 0x1ea417387ab1426 0x256455c8b0f0552))))))) (q (q (q (q (q (q (w 0x1b3472a42a992a6 0x1e1c3f28ca29427 0x15143d887b50646 0x24944938aef1546) (w 0x2ae61c3839f11f6 0xe7c4938aef1969 0xb7e16f8b72961f 0x2b425b9cd0f17f9)) (q (w 0x328e2388399049a 0x96228fc51f15f1 0x2e940f882890e66 0x1c4c51f8b391636) (w 0x27e407b80d90e1e 0x966061816b00c2 0x132406b815b162d 0x1a5c14086a9114e))) (q (q (w 0x196430c821105ee 0x20e45e6846717de 0x250446581a504b2 0x16cc2b684f10186) (w 0x35c0ad89f884b3 0x33ac13d865a99c7 0x15242b18565076e 0x246213dc5b30bca)) (q (w 0x23f413d8cb104b2 0x1aa2687c9490f7a 0x1edc26488270f2e 0x14823cbc48b15f2) (w 0x1f1c0f8873f0c6a 0x286c3a1875f0f56 0x11f407687ad0f52 0x69406186cd1ada)))) (q (q (q (w 0x20a468e88208c6b 0x1ab434585db0d6e 0x1e5c31a84c90d52 0x18d606186cd09e2) (w 0x150c67e87b30d51 0x18d42ff88d90cda 0x38a23d9c0c3034a 0x2ff435e81d50096)) (q (w 0x1e8c1c18a0115a2 0x13c4357847d15c6 0x12e62985ff0a92 0x17cc18d8c210421) (w 0x132435486ad0d2e 0x17fc3cb80cf0096 0x229c3d9894118a6 0x338c6de88831196))) (q (q (w 0x23f427880c31576 0x18bc3de8cb1057a 0x1a2468789190d9a 0x7562d982c3057a) (w 0x23f44a4827b04b1 0x5d444142598d9a 0x9646718abb114e 0xaf40ea89190186)) (q (w 0x1ef42d982c30d12 0x25220eac4f11962 0x19c75542598d9a 0x24ec47e8af11292) (w 0x16a42d689190186 0x12b434482c3057a 0x32c407387bd03aa 0x147c4fc41d58a2e))))) (q (q (q (q (w 0x178228fc0c309e2 0x17823d9ca3f0646 0x1eb43d4875f0f56 0x1ecc3d88cdd1d6e) (w 0xdc41b986570fea 0x30c2a281a51496 0x34223d9c51f0d9a 0x119c32d4c2182d6)) (q (w 0x2ffc67ec689095a 0x1c5c6108839179a 0x23cc264847d0f5a 0x9643d989410bca) (w 0xa6428b80e70d9a 0x343e47e89370186 0x27b44798e2708fd 0x132426780d91436))) (q (q (w 0x2e1c4fc870f0e1a 0x20e40b58c210efa 0x232c47e89370502 0x308268ecce3114e) (w 0x5ac56b8d1f93c6 0x37145058a9682d7 0x1df45c38ba3099e 0x1d944c04ad78186)) (q (w 0x348429081c10d1e 0x1f1c4a38abd186e 0x1e8c50d8a5d1402 0x1d9630084f108fa) (w 0x17cc139831b06b1 0x132435486ad0d2e 0x18d44a0816b0eca 0x36f446589370c02)))) (q (q (q (w 0x229c55d888302ea 0x5d627880c319c6 0x39c3448d1d0959 0x1e2449d42738a2e) (w 0x252413985c117fe 0x343c55d8dbd02ea 0x13c43de894311fa 0x32c40ea80c30532)) (q (w 0xb0c48c41d5857a 0x75418dc2bd04e7 0xd66252893e83ab 0x1f3c3c4c6611495) (w 0x2bc449d81a50f9f 0x2302687c0c31282 0x23cc626856509ba 0x343c2a48d358bca))) (q (q (w 0xa640738359095a 0x16b434488fd0b5a 0x35ae1ac8d0e9acb 0x2b426b6cd5f0915) (w 0x7b46c3c383037e 0x1d6c4f68b39090e 0x1ccc12d4dc98eaa 0x18f2399cba503e2)) (q (w 0x16042ed825b0bfe 0xe0c1d086ad15ba 0x11fc24384c906de 0x286c4f6880913fe) (w 0x1ccc39d87390e86 0x2c6c155828905ce 0x3642a4856d1b92 0x30c0338d6d01a6)))))) (q (q (q (q (q (w 0x2ff44f6820e8e67 0xdf423f80030f46 0x6742b38aa906d2 0x129449d89490e66) (w 0x30c6b58549127e 0x83e3448d65126e 0x2b442c0824d1829 0x123426483830a7a)) (q (w 0x1c3450d89ed13fe 0x30c35780f30e1e 0x12147594aa98a92 0x19c55480d9174b) (w 0x12b449d89490302 0x13f427c8d6b06b2 0x1a2410784e70a02 0x359449b80c301ce))) (q (q (w 0x16cc2d48d0e841f 0x16cc559420f841e 0x83e10788fc9553 0x1f3e0d2836d0f9d) (w 0x20e2107c2bd041d 0x1841c183bf08ca 0x12266b6848900a6 0xefc282800b0739)) (q (w 0x18441c84650a7e 0x96a1cecc2300a6 0x1d7c0f88b1b0512 0x12bc7104d0f8e86) (w 0xe7468787b9152e 0x6044538b531846 0x36406980d715ba 0xda41b883730912)))) (q (q (q (w 0x6942a286011496 0x30c4a18c631292 0x24fc252839f126e 0x135c67c439d8b82) (w 0x122629d853f1846 0x33e60c088a716a6 0x1a241ce84e70a02 0xe76107893f094a)) (q (w 0x159a6b2c7cf1275 0x18040ce8c510a86 0x1f9456e89491a1e 0xdbc06c80d31542) (w 0x1ee43d887b506d2 0x30c2438e391ada 0x24ec0338387126e 0x357e6af8d0a9ad7))) (q (q (w 0x15e4538865112e1 0x1f944138601033e 0x1edc5ff875f1a1e 0x121c6b587b90f6a) (w 0x2dac1b78add1282 0x357c06980d9070e 0x30c49b893b00ce 0x13f427c8d528ca3)) (q (w 0x3640698b6b0ca2 0x24ec1c380671abe 0xe746b289430ca3 0x23f449b820f0186) (w 0x35c2808d6c841f 0x35ae1ad8d52873b 0xaf413982bd041d 0x75665887bd03aa))))) (q (q (q (q (w 0x5d46de8d1d1291 0x30c14c84f11576 0x32c433d88fd1286 0x83e3de81d50cfa) (w 0x158c2b282fd19d5 0x250417ec5e50fb2 0x199410782590f66 0x250c14c89370cce)) (q (w 0x19f4658867b11fa 0x5d2107c7bd03aa 0x83a0bac94904b2 0x250c47e81750b82) (w 0x75433e87bd0cf6 0x1c645ed420f9962 0x83c49d8d65070e 0x250c47e81750c5e))) (q (q (w 0x19ec65887bd0186 0x9ca0bac1d50cfa 0x5d4107c1d50cfa 0xaac51b847c82eb) (w 0x1f743ed875f14ae 0x151460c85db0aae 0x30c4a18941034a 0x60461188a684e7)) (q (w 0x28de2828e208f67 0x1ece45387b319f2 0x14045edc15313f1 0x2d4c3d94cf981ae) (w 0x24dc06186508f67 0x60425287b28ca3 0x311c4a18cf90ca2 0x199449f82730a9a)))) (q (q (q (w 0x5d40ea867d0cf6 0x1ef447e8cb10186 0x14ea0bac1d50cfa 0x2d4c7188c231cea) (w 0x5d60ba820e8303 0x1ea43af87ab0e7d 0x36f450441d58f5a 0x75455a847d0992)) (q (w 0x1a4c0d28c190bb6 0x338a107c94d1282 0x30742ab427389e6 0x1d6c0ea87ab156a) (w 0x69460c82ab0bb6 0x5d415e820e8ca3 0x3882107ccb10186 0x1a4c35484010972))) (q (q (w 0xbce17988168f67 0x8bc06c87ad0ebe 0x36f417b8163156a 0x25d465f87b305ce) (w 0x25344658c87063a 0xaf40b1c0c3126e 0x83e6588175041e 0x1ef410782bd11f9)) (q (w 0xbde25c8760841f 0x2532107c20f0635 0x83c3b0c6790cfa 0xaf44a6420f82ea) (w 0x36e46368262983b 0x11f43d681d50e2e 0x1e9c50485db0992 0x12944744c478186)))))))) (q (q (q (q (q (q (q (w 0x229c155893b01ae 0x250468c81a50f9e 0x30c15e8357127e 0x307462382e70d26) (w 0x135c65f8e2086af 0xaf4465893f063a 0x2f6a474c4011412 0x346427388a701ae)) (q (w 0xd4c49f8dbd12ea 0x23a41a9c693057a 0x30c1ab8c1d190e 0xc6c10781751962) (w 0x28221abc1750ec2 0x286c23e84c906a6 0x2f40a980f10e1e 0x228c06b82ff10fe))) (q (q (w 0x242434986791a32 0x5d41078357122e 0x1cfa0a9ccb10f7a 0x1ab43af83230bb6) (w 0x122c26487b90f62 0x182431a417595f2 0x1b8c3fa874b0bc2 0x334c27a83710cae)) (q (w 0xaac33082891ae6 0x1ea43af87ab1636 0x34c06c81a50f5a 0x83e06184f102ea) (w 0x17ac4b086070c69 0x10242648b8f0d5a 0x1a541078eb708fa 0x13c40ba894f0d16)))) (q (q (q (w 0x75423e420f8186 0x306435485db0992 0x83e0d280c3041e 0x16cc1968dab0b0d) (w 0x22144ad8aab03a6 0x3adc1c1838d019e 0x295c551848b156a 0xaac3aa875d13da)) (q (w 0x1f3c4a9820f05ce 0x233c4a788ff034a 0x9cc45484f1126a 0x54c65880c30f7a) (w 0x258455e895a841f 0x23cc4138c530d16 0x13243db85ff0d52 0x147c57c848b0f2e))) (q (q (w 0xd4e27880c30532 0x234013810b0251 0xee4675836102e6 0x34fc5c784ad076e) (w 0x16a41fe86890aca 0x1a543368c4d189e 0x86c58c40278d3a 0xff46758d3f044a)) (q (w 0x158c2b283b70772 0xe1c4a985bd0d12 0x308441d802712b6 0x11f41c187ad0e2e) (w 0x39c264869d15c6 0x22a428b829911fe 0x9e33680c304e6 0x42c4a98c1b00d9))))) (q (q (q (q (w 0x5145458387083e 0x22140be895b029a 0x2aec41d81d30482 0x1b340b582b90122) (w 0x25841938211171e 0x1ab447985f30be2 0x1a2c34a8697004e 0xa6446788ff0ce2)) (q (w 0x30c13988a909e2 0x343a013c353019e 0x2a4469287750346 0x200c3e380ed1b62) (w 0x286c5c3876513da 0x1b343d687a30f52 0x2584571847d143a 0x1a9c3ec84c90bb6))) (q (q (w 0x36406980270d52 0x24d44a788ff06a6 0x30c3de827309e2 0x54c10789591962) (w 0x104c02a890280db 0x1fda094c0c31ada 0x5141208511083e 0x4a406782b9029a)) (q (w 0x2aac117832d0116 0x2aec41d888502fa 0x23cc4b086cd02d6 0x23fc33886950d42) (w 0x145c14c88cf129e 0x9cc45484f10d5e 0x89617389590186 0x2c94442807f0a45)))) (q (q (q (w 0x205c37c822f1556 0x1c9c3e38add1842 0x67c0d187170ebe 0x1eb450d80d901a6) (w 0x1a8c23e8af91832 0x30c467894f0992 0x1ffa03fc2e709e2 0x1804375863b11da)) (q (w 0x314c04f895b04aa 0x43c5c7842b083e 0x34c0a68145023e 0x22c09480cf01b2) (w 0x22140be8aab045e 0x5ac1938abb1076 0x176c2f985f10d9a 0x1fc47986a512c2))) (q (q (w 0x256403682e7044a 0x233c4a788ff041e 0x22a427889350532 0x32c406187bd04e6) (w 0x17f4082406d82a6 0x2a43bb82a505a6 0x11fc6e283750516 0x19c02e80551436)) (q (w 0x133c26587b90f62 0x2be42458d6d0826 0x47e061827309e2 0x2582094c0ed0795) (w 0x18743d5895b18ca 0xaac18f875b0c46 0x1aa41738aab060a 0x2ad423e88850992)))))) (q (q (q (q (q (w 0x69460c85db03aa 0x32fa107c693119e 0x1f6438d8aab065e 0x1a4c46789611b8e) (w 0x17c4352422592b2 0x376c2648e1105a7 0x1a4c1398af91152 0x188c5558cc8863f)) (q (w 0x233c2a48c530c42 0xc7c2738dda86a7 0x16dc314431f84e6 0x6746a78c4d0ad6) (w 0x1a9460c871b07fa 0x384436284010be2 0x22a46ed83310a1e 0x83c4ac831f01ae))) (q (q (w 0x24d403689650d26 0x30c14c815311fe 0xaaa036c7bd1962 0xb9c3dc820f8ebe) (w 0x5d60d281750916 0x116440f8695171d 0x22a43d28537089e 0x15340ba84e70a02)) (q (w 0xc7e06187cf12a6 0x177c5b4828912e1 0x1e8c0ea8a5d1016 0xa2418b43578a8a) (w 0x28044058b690d7e 0x1cfa18bc54514ba 0x1f541b0c2ab144e 0x11f426483170eaa)))) (q (q (q (w 0x1514525837306ae 0x2a5a18bc601034a 0x197c3468b1b166e 0x1b8c3b18371062e) (w 0x6942a28a4b06e6 0x35c32b85d30186 0xdcc18f80d901a6 0x1704525896106e2)) (q (w 0x12944ad86890a8a 0x6943e789531552 0x32c4061894f11fe 0x54c03689570f7a) (w 0x11942528540862f 0x19c0a8883b12a6 0x35b44fc84c900c2 0x12944a9431f95f2))) (q (q (w 0x3cc22b80670a7e 0x5440af87171076 0x11f458b8b8f0f5a 0x132426e8c2f09ae) (w 0x16f455943b992ae 0x2d041458b1a8797 0x11fc24683691b4e 0x286c4f685a90a92)) (q (w 0x357c387870d12b6 0x104c18f84f901e6 0x19c4ac80c3129e 0x2b4415a814c863f) (w 0xe1c41d895b011a 0x121c0a8815f0706 0x142438b89ed01ee 0x11f45c787ad0f46))))) (q (q (q (q (w 0x132426e8c2f09ae 0x57e4ab83cb12a6 0x328c15a85090cfd 0x15242c08c4f15a2) (w 0xe0c1c3895b0b52 0x27b407b848702a2 0x254c3d687a30e2e 0x2d0439944138796)) (q (w 0xda44b085a90a92 0x57c479841308fe 0x33c1ce88a90532 0xf2c4a98067063e) (w 0x25644a788ff126a 0x1b44ab86af062e 0x32c406181530f7a 0x25c416882a48a23))) (q (q (w 0x15cc2bc8a710cc2 0x343c3f28827033e 0x1ee43da87b70ebe 0x256c3008387090e) (w 0x11fc1b78add0a22 0x57c47989610826 0x253c49a86af0532 0xc7c06980d9019e)) (q (w 0x254c033839d1152 0x255c18b89590796 0x30c3de88ff00da 0x2daa0afc1531962) (w 0x13f427c84851aa6 0xc7c06c80d302be 0x25641e5895300ce 0x30c4a788ff062e)))) (q (q (q (w 0x1b44ab87bd1962 0x1c442ab415f82a6 0x176c4ad85450916 0x6941548c191552) (w 0x32c406188ff0a9a 0x1a4c03689570f7a 0xaa60a9815f12ca 0xf2c4a980671ad9)) (q (w 0x30c47f82a912b2 0x1b44ab87bd1962 0xee473042a982a6 0xaa427389751526) (w 0x32c406188cf11fe 0x2594349806d0f7a 0x2d52154c15302be 0x1b40af82a901ae))) (q (q (w 0x246a036c1531962 0x54c036815f98d6 0x2a6c3988b7c80db 0x2ec2154c9750666) (w 0x2e645b78055086e 0x1c5c06080f50a52 0x122c4f687c50f72 0x12f426342d189e2)) (q (w 0x19f449a43178a0a 0x2512036c15300da 0xdb46304153857a 0x54c4ae431f9372) (w 0x1612036c06d02a7 0xe041e043b98c2e 0x2f8a209c003008e 0x11f455183830992))))))) (q (q (q (q (q (q (w 0x1c3c3868a1b13da 0x232c14088391842 0xaaa140c273114e 0xa041738dbd13d6) (w 0x25040d2859d1292 0xaf416488fd1286 0xb2c28b8689095a 0xa06061806d0b1a)) (q (w 0x17cc71086250421 0x1ab42b786950d2e 0x33c02584c90d52 0x2aec0be8dbd023e) (w 0x9ec4a4825902d6 0x232c453894318a6 0xb0c140854d11fa 0x145c34484ad0592))) (q (q (w 0x13c415e89370596 0x163463380c304e6 0x2f3467e404b80da 0x1eb438b8c211072) (w 0x179447984c908fa 0x164c2cb89411292 0x319c061804b11fa 0xb2c16482c30a2e)) (q (w 0xc6c036858d057a 0x34342f6831c8097 0x6942ce8c191292 0x232c4a189410d26) (w 0x30c15e8163129a 0x1b4165804b1a86 0x9642c9894084b3 0x350c15e88fd02c6)))) (q (q (q (w 0x1b416482cb0096 0x58e63a804b8636 0x132446c866d0d51 0x147c3cb8af90bfe) (w 0x1aa212cc0c309e2 0x9ee38d8b8f0d2a 0x1a74086c10d0421 0x2b0c15982b50482)) (q (w 0x2f8c2c286530cb2 0x9ec4fd84510c2e 0x9ee34488cf1482 0x1f1c5d189bb0a45) (w 0x1c643d68a1b0e2e 0x2c9444284d1156a 0x96406c80d304f6 0xe7c4ad84f1129e))) (q (q (w 0x22a428b8689095a 0xb3c47f80c304e6 0x39c036858d0532 0x9ee0e9882e84b3) (w 0x119c5f782819556 0x2ad4067883b110a 0x1c5452b848b1842 0xaac3aa875d13da)) (q (w 0x16744b0825905ce 0x256c27888cf034a 0x22a428b8689095a 0xb3c47f80c304e6) (w 0x39c036858d0532 0x1fe350807e8637 0x23fc14c88f304b2 0x12c0b1831b12b2))))) (q (q (q (q (w 0xc762158aec84b3 0x1a9c38d85f30c4a 0x22a446780270d52 0xa6416780c304e6) (w 0x2a1225ecc5301ce 0x2aac19684c783a6 0x221408f80cf097a 0x1b340b58abb02fa)) (q (w 0x2564629825912c2 0x145c47f82cf0636 0x1abc07388cf129e 0x22a44ad829909e2) (w 0x12c0b180c304e6 0x11c20bec04b0f5e 0x96619384c7063a 0x164c18dc7af11fd))) (q (q (w 0x1fc01387d8863b 0xb3c2cb896111e6 0x256414c80e711fe 0x1b40b1817d063a) (w 0x57c02587af0096 0x17b452840278096 0x258460c807f9a1a 0xafc47f859d034a)) (q (w 0x233c03680c3126a 0xaaa0afc15f0d26 0x1d7c47f80f703ca 0x24d43d682bf0e2e) (w 0xb9c54d891b156a 0x188431180bd1992 0x15246298b25110a 0x233c0af895906a6)))) (q (q (q (w 0x794569415f80da 0x89460c847d164a 0x132448d82cf0186 0x371c4ac8c6b0bca) (w 0x23fc2cb859312c2 0x1a4c0af895b0f5e 0x58c073802712ca 0x24ea013c06d0096)) (q (w 0x167c025c93f094a 0x34d44a4415f91fa 0x12942a4893b0b42 0x163449f89431282) (w 0xb0c34488fd02be 0x163401382bd0592 0x1664025415f80da 0xb24344815f11fa))) (q (q (w 0x1b42c68027057a 0x254c2cf831a82bf 0x25846358d3482c7 0x254c2c681dd0b42) (w 0x58c4ac831b0a92 0x16343448957094a 0x58e0af806d004e 0x58c4ad85990635)) (q (w 0x57c4ab84a512a6 0x1b42c680270d12 0x21642558904804f 0x19f433d894282bf) (w 0x23f20bec02702c7 0x5f42c9867d0592 0x25220bec02700da 0x199c332894105fa)))))) (q (q (q (q (q (w 0x165c16482c30cfa 0xb2447e81630b1a 0x13c44d841638cfa 0x1b40be8162844b) (w 0x9c33e8935004e 0x185c32c402782a6 0x54e30b865280db 0x58e06588551755)) (q (w 0x356a0bec3731a49 0x1e240b142c39b62 0x720b1c0cb06e6 0x62c69283c9079e) (w 0x1f1c13c401d8196 0x365c2b342799402 0xbf633682c98ac6 0xc6e52e8a01128d))) (q (q (w 0xc8c23e8b810e7d 0x9ba18eca3f1436 0x74c0864353848e 0xa6a086c6830572) (w 0x14c1df429b863a 0xdcc19b8136877f 0x165c2a281a51496 0x10443f18d3c826f)) (q (w 0x1adc0df88211046 0x1994338868b0572 0x133426987488793 0x295c243847d071a) (w 0xaac3aa875d13da 0x30621e7c6d90346 0x2c3ca44bd834a 0xaaa263c00f0012)))) (q (q (q (w 0x167c3e744d38eae 0x147e2848c7e8a23 0xaaa1dcc3930771 0x1ec43af896d0aa2) (w 0x9fc32d45518f72 0x17f61bb8aa68ba7 0xb3a036c45100d9 0x34e45c5467f9612)) (q (w 0x215c30c86170422 0x34e43368c3a8d1b 0x1e9a375c6ad0d4e 0x215c43b807f80fe) (w 0x7237ccb090cfe 0x2b1418a80b701ba 0x2a1c4298b871862 0xee415b82b5021a))) (q (q (w 0x19d435484c91a72 0x15b434688d90cda 0x13c442b886f10c2 0x9c74288510da2) (w 0x2c2433d8aa910d2 0x742f686ea803b 0x216c4348e8510a2 0x19ec5848aa90cfe)) (q (w 0x1aa200ec0270672 0x7437c468d89b6 0x84200ec0270672 0x236430c861707ce) (w 0x17b433686950d2e 0xacc08646eb8bd6 0x390c452882f064e 0x30c56d80cf01ae))))) (q (q (q (q (w 0x1aa42648b871862 0x9c0b685ed0dd6 0x23642ff8a108df3 0x1a9c264866d0d16) (w 0x1b440b686f90d5a 0xee237cc02709e2 0x136c0868d33056e 0xaac14382ef111e)) (q (w 0x11f43d6875f1636 0xc9c2f584c90d3a 0x34ca34ec8df0bda 0x1aa45f186950726) (w 0x1a7646f85eb0d3a 0x2904699845102a5 0x1d7c15582ef111e 0x132434a847d0f5a))) (q (q (w 0x22c434e86ad0d4e 0x24946fb81a50efe 0x19ec554867f0df2 0x1a7601380e70672) (w 0x1c4630a86170f3d 0x49445f83270219 0x136c38888d90336 0x1c6630a8124821b)) (q (w 0xbbc086887d113a 0x1d7c58d82ab050e 0x2c5c3d680cf01ae 0x5b40d280c308fa) (w 0x24ca086c4c9004e 0x43438dc8c70e32 0x17b42f586eb0d52 0x2fbc610884e821b)))) (q (q (q (w 0x1eb4108845b0e2e 0x236423e86190e22 0x19b434a86970186 0x1a9c47c89330992) (w 0x43608687a70d5a 0x4344da88df00fd 0xce433d8aa90cfe 0x7600e869d004e)) (q (w 0x178c23e82ef17e1 0x17b4108410d8992 0x1a5c5ea86ad0d3b 0x1d5e35487318cda) (w 0x12b41678517021a 0x9c19c80e70186 0x8423b0c92111ae 0x343430885ed0656))) (q (q (w 0xb0449d432b8f4e 0x6943b0876590ca 0x74490867b14ea 0x1be403f89c0803b) (w 0x2aa433f886b1352 0x74471867b1612 0x1fe2d680270672 0x119c41780330781)) (q (w 0xce38c884f117e 0x65c47c8cd71141 0x33c1b480330332 0x3dc078847f00a6) (w 0x1c5452b8c21070a 0x69406182ab0eba 0xce38d802702da 0x1c4449986950979))))))))) (q (q (q (q (q (q (q (w 0x196c32a845b0c2a 0x17b4182821d15b6 0x26d446f8718897b 0x2aa417384bd0066) (w 0x36dc75b40338cf6 0x1f345518bb7119a 0x1d744f68a0114ae 0x30c15589f90eaa)) (q (w 0xa0225ec4f1034a 0x27e44528881019e 0x9c0b6877f170a 0x1962140c8c709e2) (w 0x161412a86f98766 0x1dc430c81d306a2 0xb9c56d8e251556 0x9c36884f102da))) (q (q (w 0xa0418288808e33 0x231c4958719170a 0x9c0b686d1097a 0x15fc1e0428185ce) (w 0x3dc0678053105e 0x223c2578161172e 0x185c3238aab1a66 0x237c4b7856d0c32)) (q (w 0x9c3bf88b1135a 0x121a2bfc5eb0bda 0xe0c3ac83510d62 0x119c32c83c104aa) (w 0x3dc02980611086 0x1d7438a875513da 0x1ac61558a3f0ed6 0x2aac38cc2750cb1)))) (q (q (q (w 0x584421888f08ce 0x237c17386b102d2 0x116c11484068d63 0x1a5434b8d33060e) (w 0x185c2bf8aab1832 0xdc426486b10c32 0x295c23f847d06d2 0xaac3ae8a3f0e2a)) (q (w 0x24946fb88df034a 0x9c19c80330502 0x19ec5548b0905ce 0xecc6d7403394ea) (w 0x494114cac3056a 0x20aa140c6151a1a 0x95413a87731c46 0xecc55186590f72))) (q (q (w 0x18640e985850706 0x1b4474288511556 0x215c42d828110ee 0x29d433f8033140e) (w 0x16b401383391612 0x1b4425e403385ce 0x87432a44bd82da 0xc1413d457f8bda)) (q (w 0x224445980cf1556 0x2e143bf84f113f2 0x26a4140816d1382 0x29d433f8e0310d6) (w 0x238c33d8b091552 0x9c19c807f0066 0x49449d40338b5a 0x16b430a857f00ff))))) (q (q (q (q (w 0x1414004428191ae 0x5fc0518149010a 0x191c0298b0b019e 0x3dc07885eb0c92) (w 0x1a5c16d81610d4a 0x185c55582111116 0xe62042c8d70c32 0x38d42c2882f01ca)) (q (w 0x526555817703a6 0x38d428281d70b85 0x17ac0bf8c79105e 0x3c43528b0b019e) (w 0xc1c0b0869701ee 0xc9c04281491116 0x3da042c8d70672 0x196c0b08469152a))) (q (q (w 0x17b4182821d1116 0x1d744568715010a 0x30c08682ab0efe 0xb0425688650a2e) (w 0xb9c013892114ea 0x7414089971276 0xcc490898b034a 0x8f4083401d8b5a)) (q (w 0x1d2c38e8589151a 0x374371800117a6 0x4e417682e90fe6 0x13c418a803d02ba) (w 0xce05b80cb1d0a 0x1952042c0411a49 0x2c9c15340dd8482 0x112c2748522820f)))) (q (q (q (w 0x195c3d08ac107a6 0xdc461080f113c2 0x1c3c3d887c706e6 0x164c2a2831d1496) (w 0x272c061816d034a 0x27544c188771382 0xd141084139804e 0xcc4645850f07ce)) (q (w 0x8f652086930f36 0x294433b800d06c9 0x136c11e8e0b0562 0x17b434986a90cfa) (w 0xac433b423d8f4e 0x139425c84bb18ae 0x1a4c354823d0802 0x18bc33e82c10272))) (q (q (w 0x24ea09cc51706ce 0x2954140c2cf0956 0xce409c82db929a 0x191403f4139804e) (w 0x235c4cb87a70bda 0x12944da43458b82 0x12944d545c3932e 0x1cfc08685930c8f)) (q (w 0x1eac1c28db9034a 0x1eb43d487170ebe 0x1aa42ed84c908fa 0x30c2e186930f4e) (w 0x9c33e8689140e 0x1ac650282ce8c93 0x4e4324894d14aa 0x740138339068a)))))) (q (q (q (q (q (w 0x139425c8c568273 0x17b4167823d14a2 0x10043548a25094a 0x17043498a550f4e) (w 0x4e446389211266 0x741b380270672 0x30c0b68b868273 0x11f401980a4847b)) (q (w 0x27b452b8bf90916 0x1f743ea87db0e86 0x13c4368823d10c2 0x5bc13e882a868b) (w 0x17fc30f8a110422 0x194c32d868b0d2e 0xd142ab85db0d4e 0x15140d2845102c6))) (q (q (w 0x215c4288d390b26 0x8f4436886b10de 0x3a1436884f10992 0x347c4074649804e) (w 0x10c422884670a52 0x93412086588e37 0x1cfe10883270572 0x164c20481d51d6d)) (q (w 0x234447588e707ce 0xe3414d47618186 0x22dc3928593168a 0x1cfc11788b51156) (w 0x33c38d87610422 0xba44fc877d099e 0x5b43bf823d05da 0x1b4427880c3097a)))) (q (q (q (w 0x15c435b429b804e 0x27b450084291546 0x155c32c87d504aa 0x151410884510c3e) (w 0x21b442b8cf70b26 0x1b4427881a50536 0x1cfc459429b804e 0x1e4c3bf80cf08a2)) (q (w 0x25cc701886b023e 0x1a5c14d89b911c6 0x17ac338868b0d2a 0x1ab435485db0bda) (w 0x145c74284ad0c92 0x19f41608689004e 0x27143fa85e08537 0x1ea4145875f0f56))) (q (q (w 0xdcc23e89e90f5a 0x6942a28a4b06e2 0x4621c6c5930186 0x202c6d9828b0512) (w 0x1f743ea822f0ebe 0x1a2c34b85570422 0x1aa408cc5db0bda 0xdcc1c684c90d5a)) (q (w 0xc7452587b10e9e 0x26b40d285930a8a 0x26a44d5896f11be 0x15c606180270c5e) (w 0x1aa43a783730231 0x43418e8a4b0d5a 0x6942c985450233 0x235c4b3898b131a))))) (q (q (q (q (w 0x30c2b884a5131e 0x9c344829b140e 0xb04432429b8cfa 0x1b44278823d0ae3) (w 0x62c72d45e1804e 0x202c5fc89e11582 0x1f743ea874313da 0x1aa42ed868b0aae)) (q (w 0x178426484cb0d5a 0x259c4c780270da2 0x17864c68545034a 0xb0443280c30231) (w 0x26340d285450bc2 0x263c46b89671316 0x7414d858d0b82 0x250a08cc0270272))) (q (q (w 0xa6e23e81d50b26 0x15142ab89450689 0xa6c06589430b26 0x176c2648941034a) (w 0x178601386a70d52 0x192634484ab059d 0x9c19c85e10cca 0x26ac0c988928bc3)) (q (w 0x220c6dd893e8ec3 0x30c064885d0eeb 0x176c264829b0eef 0x1a2214dc6a70d52) (w 0xa6c4a046b18d62 0x17042f086b10cca 0x9c19c81191276 0x36d208cc139003a)))) (q (q (q (w 0x1b8c3a18a011b42 0x2cc06c865701d6 0xdcc1b887d10f8a 0x14945c38c31158a) (w 0x1aa42ed84c91492 0x5b436884f10d4e 0xb54146429b804e 0x1d4c50080011b6a)) (q (w 0x30406c865713ae 0x2b143e387c50166 0x15142928b871862 0x33c39f400189e2) (w 0x1dfc4fc871b114a 0x5b436884f1118e 0x11dc3ed8554851b 0x17b42f5828d1c4a))) (q (q (w 0x426486ad0bb6 0x19c434586950d2e 0x13c4368816d0536 0x1a2453e84a5124a) (w 0x247449580270cfa 0x24642a285930b82 0x4644948921124e 0x1d1a08cc01d0272)) (q (w 0x21dc3258857060a 0x1a8c60c80c31c02 0x295c55a88928273 0xaac30e875d1556) (w 0x272c47380c3024a 0x492146c2e710da 0x215c55582d58c3a 0xaac0618e0110ee))))))) (q (q (q (q (q (q (w 0x15142ab87dd0ebe 0x176c2f6828d0b26 0x1a92146c1a505ce 0x3adc07841398272) (w 0x27b438a8a5713c2 0x5b415587550eba 0x260c4e588770186 0xa3409c869313aa)) (q (w 0x145c01382e7034a 0x27842258522851b 0x1ec43e3879d0126 0x23b41e7821d0506) (w 0x36406984d10cb6 0x22441f4845b0bd6 0x139c555879313f2 0x1e6c645850d0a1e))) (q (q (w 0x380c0b68ea31166 0x238c4b989c110d6 0x12b414689b71372 0x18bc19c86890582) (w 0x145c33e802705ce 0x2aac18282d4851b 0x222c064865085ab 0x262c4cb869305aa)) (q (w 0xa342c685c111ae 0x164c6f6428d85ce 0xfa6323898c879f 0x1d6c2ed87ab079d) (w 0x6941558c190897 0x155468389a88aab 0x281c34980c307d2 0x1a4c2aa45e18b86)))) (q (q (q (w 0x26344cb80c30c8f 0xb042e088651316 0x7414685e10d12 0xa3633e811905ce) (w 0x133c2658d371545 0x32c3ea834513da 0x187c3294345816e 0x34e4325c4510bc3)) (q (w 0xd141e785db0d4a 0x21bc43081a50aaa 0x9c74284bd10a2 0x2fe438346518b26) (w 0xdcc14589ed1672 0x292c64787550eb6 0xf427882ab02ea 0x9c25e8861034a))) (q (q (w 0x37612680dc8e37 0x20ac233827500dd 0x30c43f5815102de 0xae406780e501c6) (w 0xd14556847701ba 0x19c4345869f0e36 0x2aac18283270ca2 0x214442985930a8a)) (q (w 0x2194436886f10ae 0x1b44278867d0582 0x21840d2803d1d0a 0x1be01382e7097a) (w 0x12f403785c10ae1 0x2b5a037c2e7004e 0x36406988ed0e1e 0x21ac701811f02da))))) (q (q (q (q (w 0x26dc4dc89730582 0x13c43688e8500de 0x1d62037c02705ce 0x33c07682b90616) (w 0xc1c08b8baf02ea 0x7c40f58213037e 0x1f043fa8bd3081e 0xe344e28b9f0dc6)) (q (w 0x1eac3a7828b0512 0xdcc64789ed1672 0x1d543ad8a3f06b6 0x292c338868b0d2e) (w 0x164c2a285550556 0x9c1738339034a 0x12944d4440f8186 0x281c1f4840f1316))) (q (q (w 0x103c43246518cfa 0x1704160898b131a 0xa3403786510d12 0x46400e862f0cfa) (w 0xa3652a894c80df 0xb6e013833905b5 0xb6e16d85c11275 0x138c26d864b1c41)) (q (w 0x2aac1e785db0d4a 0x232c4a28883068a 0x164c0d28e85126e 0x250c17380270aaa) (w 0x217425586890cca 0x170401382e7097a 0x15521a2c93b1282 0x19944a089430eee)))) (q (q (q (w 0x24ec2e083450d62 0x9c19c806f05b6 0x1be08c82e7003a 0xfbc3d08bad0e89) (w 0x4744f089c50a46 0x1f1c2738c211746 0x1e6c38b872713da 0x22943d687a31436)) (q (w 0x134406980d708fa 0xb544408e711c02 0x24ac46382e70c5e 0xb6e013816d123a) (w 0x1f143da87e5174d 0x2b741008a971606 0x69c1b98a4a868b 0x36406984cf068a))) (q (q (w 0x164c4fc877d170e 0xe3c2bb41a78a8a 0x9845e989710dc6 0x1f9c1a58351061e) (w 0x2cc0608e250ee2 0x24cc27886d1034e 0x1294492816d05b6 0x19f434482c114fa)) (q (w 0x247449582e7004e 0x15142c989210b82 0x1bc49389291232 0x49200ec01d0232) (w 0xc74387406f8c8a 0x46601380c3070a 0x36426787b10bad 0x8f418e8a4b0efa)))))) (q (q (q (q (q (w 0x9c061816d13f2 0xb6e2a28593034a 0x132c3d58b9d079d 0xa2c15389e90eb6) (w 0xdcc17682e90462 0x15140d28a4b06e2 0x296c1e742318b26 0x1d6c4f487ab0992)) (q (w 0x8c438d82ab0cbe 0x1ec43f08ba113c2 0x69418e81750e76 0x1b4416d85450b26) (w 0x2a8a118c4f1004e 0x2940208ba11432 0x25c45e98428814b 0x2c6c174828b0dc6))) (q (q (w 0x1f743af82ab1b66 0x132435685db079e 0x15145258373071a 0x1cec0d287b117f2) (w 0xb6e2c98027063a 0x196a034c16f00d1 0x15941db83458436 0x1524626838d9ad2)) (q (w 0x39b427243ef8b6e 0xb543cd819d0972 0x1a4c3d388b51832 0xfbc43689cb070a) (w 0x1a242f28027095a 0x1c5c2db82c10cfa 0x23cc264847d0f5a 0x148e2a6862f1692)))) (q (q (q (w 0xf2c6d28385140d 0x1a2401385230a2e 0x1eb438b85b70cfa 0x148e47984c908fa) (w 0x12b411e83ef10d9 0x1a2428b84f10da2 0x175e2db82c10cfa 0xfbc2b2819d0219)) (q (w 0x148c2eb83e90a92 0x23cc26485e5004e 0x148e2db867d0d12 0x30c43683ef10c9) (w 0x19f434482c10a46 0x337a291c5b70bca 0x15246268a7507de 0x33bc3ec43ef8b6e))) (q (q (w 0x16dc2f286650cce 0x119c5f78d688baf 0x1e9c353884f0cda 0x194a325c5b70bca) (w 0x15ac2ba83b70bfe 0x6740ef81e50cc2 0xb9c3508139054a 0x5b461080f70c96)) (q (w 0x1d7c38b80270bca 0x11f43d18a5d0f5a 0x145c25688f30992 0x175c16085b70d12) (w 0x8745288c568273 0xedc272865b0972 0x30640ce856b1cda 0x21dc34987a705aa))))) (q (q (q (q (w 0x23cc2f2813910ae 0x16dc3448517095a 0x2bb209cc5d70582 0x20ac30f842b04fa) (w 0x2a1c69c86530cb6 0x10c442b815102de 0x8f42928851019e 0x1b44742848b0a42)) (q (w 0x1794013813909e2 0x1e8c4f682c10b6e 0x132423e8a1b0f8e 0x39bc6e9413991e6) (w 0x192c1e58da48c97 0x15941fe819b05aa 0x1e9c60c819d0ad6 0x1a242f285c30d26))) (q (q (w 0xe342b1464b8b6e 0x584447438d8b6e 0x95c1898aab068e 0x1f641738817045e) (w 0x237c4d6838d0cda 0x1a242f283cb12de 0x19466d985b70bae 0x10b40678d231615)) (q (w 0x3dc080822f0c5a 0x46c179865301e2 0x14cc29682ef02c2 0x259c4c485e3115a) (w 0x192c3578651131e 0x4e450383851322 0x1dcc38b875f0e4e 0xfbc264847d0f5a)))) (q (q (w 0x175c34485e511e6 0x7401385230b6e 0x1f6430f8aaa8203 0xe34228866d0ca6) (w 0x380443288571a72 0x179416081010186 0x16dc2eb868911e6 0x30345554101803a)) (q (w 0x46e2f286930f4e 0x9c19c81010501 0x742db85d70d12 0x76c00181b88203) (w 0x33c7368cd70446 0x139c25c89f909ca 0x1f6416a8c0d0f36 0x273))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,784732760750932965829064326952808825738392668370330976281),(4,119860593524869),(5,119860593524871),(7,119860593524883),(8,981897982155915292),(10,10920940892388331790341),(11,3434412772862595250817342449118050543902728198),(13,9408978988365301678108),(14,5132046385738221473104676098998313),(16,4219246330294769081509776649846929),(19,139094127206464),(20,98967322140813),(25,1427420573762594273583158377823164318768947221),(30,4685909879624235917343),(36,113263121064073),(37,119309226213448),(40,131404995559591),(43,11693429340263836903191128004794737352919910621209),(45,23111879226146231969702083521333165145806294163476),(52,5354796317494725334120294602817540),(54,8892375605649040023728),(55,631425893486032690238931173538),(60,1551011958401648032689354416826331960974746593301885034516),(61,11601851323298928179294388378028403746622759116806),(62,30528218014090309706874897),(63,77078356124900580941643848),(66,252563344724350999821474217988),(68,6235476935654840655937),(74,5131707152385610470100025035104278),(75,1581142),(82,1416238894687132041947235800751810485181128708),(83,108202698242201285311119367),(84,15975105562108967944211),(85,704576),(90,1384534),(92,84628054144112147782762501),(98,12617996333166656479239),(99,9076843046387410583591),(102,519972726879294641713184756069170202288172),(109,129660504112334830194294803),(110,1085497268139057319),(112,25994340227052891329839108),(119,26598876928343399387545608),(128,5132046371230668555582836021043241),(129,1022660578643487147123047915570),(131,7748643078349450020232497058840596),(132,104090266918888408942258606254413430093613859081234836005117435924),(134,42041318274425404680520703567479472148),(136,784732759928838289384750348237709295458202949330028142614),(137,8191196642473344655502),(138,544759510679549850211432243333),(140,42040648717225507789945766210559008793),(141,631425893670518143174103523485),(143,1416241616447586606342772690487910780805259286),(146,9408979019151762096290),(148,784722283245628028821046254456493395743512069654536445961),(150,3449113),(154,100067638968341),(155,84566322326389904386764570910966760463577223981580294),(156,3870629466654075493008824757788430492623125418496327914566600118895687828622452924436),(157,77078356088885529764159643),(160,67405731727066671241920652),(164,189339092615812636185307211434711718512368719859277981),(167,115457138711704184554004511),(169,8892393620598915989711),(171,631425891235246141933780926485),(175,977373482948296728),(177,31435797966662795658559493),(181,2576145823432560149663351872585745),(186,42038944987389045193733547391000428564),(188,725163654659670032),(190,2069055867037116163483543460265990),(192,626465669925654504324447068212),(193,9076843046385531379878),(196,631425893670473104982833037336),(197,1842008535035191302),(198,62870599741582824055120008),(199,1013430876934627488),(200,103367843486943064869183567),(201,1139548159779242141),(208,89464348029149190027550728),(211,95790654901091238798589152835831465720455134340915220),(212,1032518461159475459337096822837),(213,6405498034435238834249398720960292371419933660617816089550526353221255174),(215,254441409186427185157195474727316236554627109278646292),(217,76473265985273361182818473),(218,9335097462319832539309),(220,810742502202318980),(221,38689205287875585652465693),(222,1026915284316102788),(226,5172640878026926154697137459896373),(227,95790654878785048583605599323314809486276461422911511),(228,1324114368627269638),(230,1148548762434330850),(231,92915578437704),(234,103064911087296948547690516),(236,819750800968704134),(237,1035923583082487942),(241,23112581800353037448086604993111993244409191931924),(249,1139534415615606966),(250,11693429349792574127033792681777651734653234782228),(251,1035925232752582793),(252,31133086873864435574931463),(253,9335052400478324047968),(256,309052791132707841708406823654997910529897734487457796),(257,1806001728584532012),(260,9334813678910137172063),(261,344383037377273208594918646484557124403225),(262,115457138711704185628008527),(263,1950091627557322772),(264,102266259734690),(267,33853944744784538091667493),(274,8855446031523621101655),(276,42374031015688258422132834364802130093),(280,1551026177259800680391940867188241428621904714957519659028),(281,11693429362042739417302354455190497378899633274886),(285,84628054238689389224984581),(286,316941969976585270537650348057),(287,58492968715571784309974352511724281888),(300,23204014907400236381282393210914967322882068422806),(301,14610330271413866733609),(302,250090486997195735247844745233),(305,9335079443514820132892),(306,1639370194458222636),(311,8781695141208258961583),(313,3579064714897698005012),(316,311325883176817853211466706371080960281276141669957676),(317,4888635188480499367919156951507094),(326,127557845827710),(331,619044376919470616649068347538),(333,189339914152822065489184427952469828077477228945154073),(335,2821274319431775197862389068954222353990459417),(340,631425893670464096131559473311),(353,33615965060129049654966031634351063356754039947270),(356,626467786025566774630070681732),(360,11693429349792574127018937098299864883269453660181),(361,1139548160047939789),(362,77078356138405333248000157),(365,23112091062807679013533932205387416506750896119828),(367,345766766479614919145142971446618248962198),(368,1108009767241474203),(369,2596428234849711257023324682379337),(377,51177427936563469212387985891740778502),(378,32038784983802034472189980),(379,8228243265655498244148),(382,626473528533903919359789957252),(383,1139548159779283101),(384,1148557009375109293),(388,9298023808193998979227),(390,11693273235045619500334933902062159308008173281300),(392,8892393620597171101872),(395,626473226044149573671418331295),(396,63477086921929593147719996805176737822),(397,1022577162761933733861903810598),(398,8458391259205975868771949974200340),(399,564533302859334660358784229396),(400,13208364209916567396422),(401,3416421),(402,1148555358832697503),(403,860288145685758111),(405,77078356138428423327727775),(411,1842008532686258180),(415,784722283245672635756459728065849640284118805704601706519),(416,144296839332270196457937146807315576643609),(418,8892393620597372199077),(422,21269615559049534883946869228933873696),(425,8560329707621518287023),(426,12618144953603694714950),(427,255177639075003496002575035626233708499766984101216260),(428,119310501986400),(432,59156893421050835694568873673198174228),(433,896305396087570564),(434,14631461010),(435,15436906723),(442,11953940561512800755716),(446,112163609419908),(447,125357748953220),(448,125358017388676),(450,84628054391829918900232212),(453,1026913079789002789),(454,596758434008537274207947882664),(456,9408979023553030242511),(459,77078356088885528555733022),(460,113263121064070),(461,1035951623917592710),(462,38386641791551660867354632),(465,9334813678910137171998),(470,212945635988693620552458354692),(471,12101519019901194674201),(472,819741999438700567),(474,68009604521225754697244822),(476,8892375605649040023718),(479,7969930299079227113481),(484,845946497338920614567873331008951299298899485897566966135481123880966),(485,135255299989705),(486,1567311500640231452),(487,13134568225872583925796),(488,9408695262138332397718),(489,15053020595190753755202),(491,923326993851793540),(493,89464347903039054343864345),(494,932334193106534532),(496,3991977687542609296293890848450006720660520964),(497,986377388634980484),(498,10330573045874991194120),(499,119860593524899),(500,1035947218152718408),(503,72846488535441621520908456),(508,626465670110027306240200417305),(512,140204712763580),(513,9224480046622554079378),(519,189339548788639340908431704057813156391462020583858201),(520,69288037739148315056342265448676605958),(521,574473094674898860917516460167),(523,609138438938087854518983508102),(524,500916914047728736808634654312452399169564),(525,124826276857160326758129737),(532,267426484283635801780595769380),(541,12705503768363417730586857340061567636962307352970812344041495),(544,316951037621258201802096492582),(549,11401155247295816867876),(558,2629913),(568,1144046262788145326),(569,178283313818643190094904737796),(576,28413003779749663752839193),(577,316941969902780275446457303060),(580,5132006769844903939278958021050527),(595,8892344074403931488409),(601,77077323039681759478480920),(606,21103543196642475500482286716750995481),(608,5172633491494854340824332420513951),(611,981897982156275784),(617,1265544484197007380),(630,106390194929469434559201311),(634,13134550210374361489413),(648,3726638659792269549588),(655,68010047279112320812572822),(659,178283314408939000453610389508),(663,2576128491667288936085704660795396),(675,626472015457704100461051379764),(677,9408979020254293754028),(679,262472608211071987804453117958),(680,103669263303121875639902228),(682,5132068630877081801125450830127124),(695,9335097462319430082761),(696,109963444289560),(701,2596366326361586435410575623372820),(702,12215066688),(703,9335137999664683917485),(706,1071984270166769830),(708,4685968444011913281567),(722,140204713033950),(728,92917189050440),(733,1148540514217672863),(737,1144033610820223048),(738,190836766507882710076160609780798903627802273875492884),(744,27716837426),(745,8892393620597372166289),(746,2292179711696774792755624393572369),(747,9335165022911514181800),(748,911162559226249509119439003696),(752,8892393620597372477615),(753,9335047906772287815708),(764,1144046262788087982),(765,76171182117838041390874820),(766,9335097462319832735945),(775,631425893818114619813794660527),(776,1148557008703971487),(777,14462814868921438027822),(788,1080995317645164718),(789,1540300898059345990),(792,5172640916717201412270845955604504),(794,23112091083225784245270850609754036760018201944089),(803,5172640877724620854254994727444500),(804,74357498100878985909403816),(811,15089828501747556081668),(817,9408979012004332454045),(823,2596428234849711229998977534656534),(825,70126147096801536703266948),(831,8523301091144245870760),(834,119988322751631005075972102),(838,1139548159376588957),(840,1032518461159484468185619046453),(846,9335137999111840972962),(853,2821379143184480994498338360671455288979800212),(856,609136624110314222146472902728),(857,1148557008704356527),(865,849265557261980495376026419238),(868,140203706269886),(869,138553767559237),(874,125733008043305150622335008),(875,693306871537807974485215879188),(876,1769950938648330244),(877,8191210140627843006487),(878,1144006670839177256),(879,15237249312708716838931),(880,3285263),(881,1823994134176776196),(882,9224412492627606724791),(883,129662016957052695708631120),(884,2064448),(885,76473819441648115390406753),(886,3514653),(887,176477790994452),(888,135255501119641),(891,3350793),(892,72846562326914917574697136),(894,316951037510537185169835950112),(895,15384809751750262292499),(896,1085497268072390852),(897,1751958533056086060),(898,125732343802867218601263118),(899,19948382936384840604368900),(900,32946918338680239438708780),(901,3350807),(904,8892407130847169839230),(906,3514649),(907,3547417),(908,8892402627796626956433),(911,3318043),(912,115457101755155197461012511),(913,11342675996),(914,262470492037476332793191841836),(915,3547421),(916,8117288054694178029629),(917,6428530769337043311248171229469978544243187730175798011904006),(918,911162558709727164257830248496),(919,7748454942596971105992134221373534),(920,42041926860647826719227888373635408034),(921,104090518009110260718242611436095561720941713714462976606042619929),(923,17677103219608821869246884045269274237337113000361070774624276),(926,3449129),(927,334877896749610535963965019597208064090262),(929,3547433),(932,14499618272979467206722),(933,1819512527466643500),(934,1842030525603495980),(935,15348087433923989241863),(936,14942340130748496445506),(939,5132058769069541985837986772082850),(940,160950945671151468505186172948),(943,3547445),(944,76473782498593425310089244),(946,13422362648),(947,981897982156013608),(953,3547457),(954,76473450326592414232084508),(956,2150183033198643116711202311913476),(957,3318085),(958,38689205305894383684681748),(959,38386641791570352967720980),(962,913631184310907908314039132185),(963,3481929),(964,31435797948637401898582036),(966,3318097),(967,1416251145350923398515126279126540893527908377),(968,32644834507276465109278756),(969,1026940575633997924),(970,900800198816596040),(971,42040648776654488505159798180504846356),(972,138548264091780),(973,1148557008100057247),(975,1144034165945630846),(979,140204713017532),(981,3481957),(985,9408979010906968522934),(987,3514711),(991,1080983771162443888),(993,80273342496854),(998,3514721),(999,31435797948640150811910164),(1001,1035908187637710950),(1003,107901352276055761768742960),(1004,1139548160853319868),(1007,2941225),(1010,3481959),(1014,16576921702),(1020,8264965591174996852832),(1021,2292130184724220264900957787332628),(1025,3481969),(1026,27038962371691805898150786875138827040799370395652),(1029,227057339220018),(1030,128453091209504457738747952),(1032,107598382910851808959569961),(1033,126034354072493372836585513),(1034,51177427936563469212387987540404125700),(1035,51177427936563469212387987541813526534),(1036,8560329705973257527462),(1037,1148541615004549255),(1038,3137893),(1039,9335178533160573698252),(1048,96718788372538105631473689),(1049,8486403092793753395252),(1054,631425893670432554441829171358),(1060,18777495616067495222851165422361100332),(1072,548888),(1073,8855473082259450224692),(1080,4549852937414294849610095199145540102765690928),(1085,140203907670242),(1092,1144039663100477509),(1099,14905541226988472623148),(1103,76775681939149551442460846),(1116,18777597050402363529304283675741339692),(1120,112163609419941),(1122,9335137996365679403184),(1124,9335065929974206136480),(1126,186922882850869),(1129,1144014365272825887),(1130,1148550411634589793),(1132,1071984270166999137),(1134,2576145825548291014478687577382980),(1136,1126026915805282482),(1138,15053034108739421585474),(1142,69288037739148315056373792295335641094),(1143,13208440776058035019846),(1145,9335137994716076212392),(1147,316939248823444847516824272913),(1160,139105000063069),(1167,812122821762973238486863740936),(1174,13208620918393929523270),(1180,27808540784355812424450056),(1192,15975348768584749056008),(1199,123314603042287727235702850),(1204,21269940112270350741253668589684523040),(1206,229254080528404),(1208,2150190453584585897409895756611588),(1210,1148557009710989502),(1212,111229993524735999197642800),(1214,111229994015636605253779504),(1216,123314603042287727034376258),(1218,96718788444595699669344288),(1232,792320313167186490822284804117),(1239,1148557008301383839),(1245,252564251418715710793019604996),(1250,8296352310013491277385584049537028),(1255,5172583969358076896419974768468118),(1257,144295676136062092850998841153009431527444),(1259,15385052988466640126029),(1263,12618036870511575359561),(1264,12618036870511172706383),(1265,2892057),(1266,10367493556174091501590),(1267,232759326963731751916120752136),(1268,3394597255470179975188),(1270,3383639),(1271,2810185),(1272,9076838540031285583911),(1273,1071984270166614182),(1274,115457101795693092269465662),(1275,2810137),(1276,28413003779731519931858964),(1277,8523404687681248616600),(1278,140204713017564),(1279,1531274456679915540),(1280,3383679),(1281,1062970470419120180),(1283,119303454654488),(1284,140204712886460),(1285,2810197),(1286,316940458597828211881936158740),(1287,2596462900193125787698196449402950),(1289,314470925859569905735188537417),(1290,5172640915508128113312758343737525),(1291,1008925070632681544),(1293,3416405),(1295,1049422282772512792),(1296,2596388618048186536244432255549472),(1297,11400664334043095466032),(1298,977380085454143540),(1299,139102985756733),(1300,16576921686),(1301,2596462900193605457090606491222064),(1302,111527465611576750140743753),(1303,1139543212245614780),(1304,139104060145843),(1305,871548175221081539510446596113),(1306,139104999931965),(1307,8302039249149591208095),(1308,13577380161132121882672),(1309,1139548159443640477),(1310,53174109757298990929493247835167391776),(1311,3416373),(1312,1139543210634739869),(1313,1416251145350923398515126279126544741885714453),(1314,7221164273383223972913916424822805),(1315,3246933230887956152340),(1316,32644834507279763912720452),(1317,31435797993684394429415444),(1318,96718788228420167501348881),(1319,2596462902913799258717260348112944),(1320,1148522920622260386),(1321,11400664334042961149984),(1322,17114661080),(1323,3514709),(1324,725163659088871452),(1325,139102986403949),(1326,3383655),(1327,626470203840285489743847989396),(1328,128457112667268169830367280),(1329,139104999669853),(1330,89464679944432381115809817),(1331,9408852906269245431961),(1332,1139548159779184797),(1333,8302007725051375820960),(1334,72241841099633027699638296),(1335,9335137996364538290345),(1336,7748766872050519959116362566647870),(1337,2596428234244067602451461721817108),(1338,15571149016),(1339,100066027315221),(1340,11806641357087226429488),(1341,12147949592),(1342,426008),(1343,1253428),(1344,2793769),(1345,1567305453124837404),(1347,711652310518341665),(1348,3449175),(1349,2596462902913799227184365301325894),(1350,96718788507663686974177311),(1351,3449161),(1353,1148557009711120606),(1354,900803498021822473),(1355,3813571725788028250200458065588537836364152836),(1356,3023129),(1357,1139514621721690274),(1358,190836766552482839011568706870765952101907666775359556),(1359,98966247776308),(1360,1032518466214329238076111888404),(1361,12618144956902229598278),(1362,31435797966662247714988040),(1364,135255434207433),(1365,1139514621251829917),(1366,107598235332395619655786537),(1367,89464348029142593159110694),(1368,89464680070535919931039782),(1370,1531277205525930013),(1371,31060567259791251540058258034441628011458411700245),(1372,310374740667027571220771672109285649227828),(1373,38689205319405180285067289),(1374,115457138711704186299146334),(1375,316932297389292598356305248276),(1376,15053020599040051101762),(1377,1085498367650955437),(1378,316951037030912844700194488352),(1379,1148557009711120574),(1380,100067437764742),(1381,1148555905367113890),(1382,3514697),(1383,1144046261780881473),(1384,127008962560166),(1385,12581075792630986735624),(1386,1531279404549349396),(1388,1531279404817907785),(1389,98966515687445),(1390,1787965337157812228),(1391,21270224078386015904499766873299623953),(1392,12581251468754810495046),(1393,4685909894469454970900),(1394,465545827166514644037136952800634645184599),(1395,2810153),(1396,4888635150094152782792529269153865),(1397,812119194395110487953636663321),(1398,4503148070659668846165739286274198),(1399,1026930678283411508),(1400,125357748830277),(1401,2292152472179321693110489315483668),(1402,99136086609449551411879961),(1403,1950087779065298969),(1404,3468402265407464062996),(1405,1044961022799282245),(1406,1044961022798503973),(1407,812120101089475198925517692953),(1408,1080989261941514281),(1409,14610298737421724516418),(1410,106692426456441132325404720),(1411,21269940112270350741253668589885849632),(1412,15503794329),(1414,9408965512753745215647),(1415,4624835079482595347197479061192745),(1416,11400484171913575432200),(1417,18777455066106893195242785382301466660),(1418,89464680070542517336350758),(1419,3394597243923630047252),(1421,1387137825643986969),(1422,9335097462319832473764),(1423,180875568906260),(1424,102767107193236857987432468),(1425,102767254987942251570331668),(1427,14093889002891697963059),(1428,3246933215492914184200),(1429,154487289839636),(1430,1531277205526126660),(1431,1751936540138848260),(1432,229254349127700),(1433,2064565),(1434,13208332683068834390054),(1435,2810165),(1436,3481897),(1437,10957762314144546209800),(1438,5571331089806661984276),(1439,9335137994716411764893),(1441,2190757759251544668348219971371016),(1442,314470321470415540720478142508),(1443,38219361806426911141134929282891694088),(1444,734156016010969188),(1445,11693429340264335627363346564566296547652972740614),(1446,2596428236965737314760591606677542),(1447,124524082295756912652320816),(1448,3800443658183540654100),(1449,9335065929974206242976),(1451,31133566511758589951508521),(1452,9076843046387410083975),(1453,1148553160883462334),(1454,812122821762932697843544432657),(1455,8744770121815262077088),(1456,812120101089506725772176728081),(1457,67102393539577835217404049),(1458,111527244178577625526616072),(1459,21270224078383899693974583369707757585),(1460,13208364209916567396390),(1461,31435318265738591692029960),(1462,911162559226249511320073068592),(1463,106390195064580722116984864),(1464,1540282755446284310),(1465,4990064567963310287396450707243142),(1466,9076843046387611910255),(1467,12618036868861905264713),(1468,6937118937417401663127364347551766),(1469,77078097884006443725979810),(1470,77078097798411661318832287),(1471,310374907631947240924395466014091417723028),(1473,10330573015638824132627),(1474,38386973837479376276660244),(1475,38689205319407381657157652),(1476,66797874337091978355015700),(1478,62871780364728738858016908),(1480,95792573233500768245581831439872332842940159909847044),(1481,186931808501780),(1482,100065826619464),(1484,106390195001530327132381216),(1485,983009019246889179402557710361),(1487,1603340298196131876),(1489,10330573020586693566469),(1490,84566322337532109046047869120191948114433694052286470),(1492,13134568226422474448964),(1493,11363649242107861958661),(1497,132506788348004),(1498,9335043396581295685780),(1499,1720445434923409502),(1500,2150175606465433819537749336842244),(1501,1148556456263868446),(1502,139104999932013),(1503,812120101089506725772310945817),(1504,7748752017072907259816721550794784),(1505,74357461157846294518423702),(1506,1531274456746631187),(1507,89464348029139843910148101),(1508,2109588490735310581555671108583432),(1509,7221164283057729943153543209590852),(1511,316951037953331118674845065266),(1512,9408979023553701355727),(1513,14905446628855839596585),(1514,74357830281905344559374511),(1515,119860593524822),(1516,4259616578594857141790073091914923799635935276),(1518,2596366326361586435410575623356424),(1519,15975276707141816360965),(1520,15975276702193544249352),(1521,5132058769069541985837987443212450),(1522,1139543212245352635),(1523,89464348038143194538647559),(1524,247610980104290664207699984388),(1525,76473782548131927001776290),(1526,99139185693987378546917384),(1527,9335137996364538290321),(1529,122408425186410819356295234),(1530,1139543210634682525),(1531,2109588490735310590562870363340808),(1532,846840451219170722520232132615),(1533,2596388618048038926244901134958600),(1534,609136625549358428175966994566),(1535,128105319366756),(1536,1135039056150536257),(1537,1135039060378656865),(1538,77078245480486929828659406),(1539,129662016957052695708631072),(1540,9335178501271581368413),(1541,119310434631777),(1542,9408965512754818834591),(1543,1482838),(1544,3394597259318671998996),(1545,9224480046622755741874),(1546,1144046262788169902),(1547,31435797993686594795110436),(1548,76473782525560044204097556),(1549,7674638256168252850309),(1551,13208945174268498165798),(1553,8302007724501753921695),(1554,31435797993687144550998036),(1555,1139548160853319900),(1556,15790989457674050715710),(1557,128453091209504457470115888),(1558,8892375604549595537584),(1560,316941969976585270539126571030),(1561,15237474528978331689033),(1562,1384472),(1563,115457138711699237825658942),(1564,21269940117222110898395189689482346528),(1566,37726438434178857427459052325098248361242289225772),(1567,13614192579538177277990),(1568,139102919237789),(1569,12655042965143426940990),(1570,871548476862200096563560718367),(1572,255046177048825345263947931721),(1573,1062977070912282788),(1574,129757876101316),(1576,108202919607636519910301769),(1577,130857387728993),(1578,1416264756645579926406357540819096231811031079),(1579,140204712902846),(1580,31435797993684394764959764),(1581,85839452097665674579779604),(1582,1860035030454681622),(1583,2576145825547958968577912887386120),(1585,128105319268424),(1586,13134590746619634556964),(1588,1531276106215915540),(1591,72846562344937563495145669),(1592,1531277204183556121),(1593,8302034753247350349977),(1595,3246933234736448290836),(1596,8892344075504718184593),(1597,1148555360108077278),(1598,72844237712862870622011528),(1600,1387144422915194909),(1601,70126147164355531113824388),(1602,1148550410023714975),(1604,13134550210372281212969),(1605,9408979023553700946079),(1606,1148557008301318303),(1607,4501446939737518915604),(1608,16175128792),(1609,15504023768),(1610,9408852906269245431953),(1611,96718788372538105765691423),(1612,8302034753247350333593),(1613,9408852908468805558429),(1614,8707908163813707849909),(1615,1013430876934635615),(1616,9408965509455546138830),(1617,628946084324734182054233178246),(1618,8892393620597372231855),(1619,68010194893607205894095007),(1620,7969714099905477402633),(1621,5152358512554121880115829651734681),(1622,911162558709727164256689332265),(1623,128453091209504457738551344),(1625,1148557009375502524),(1626,257522661737870855768969347113),(1627,9408979020804116619421),(1628,9408924972659309617328),(1629,1126035161941229731),(1630,1062977070777794597),(1631,1148557009710866622),(1632,871548476862218111512295505951),(1633,15975456864322929950752),(1634,11806776498615380090928),(1635,1148557009375502556),(1637,139101979844796),(1638,1387207095547764756),(1639,12618144951954360025119),(1640,32040297639337375192899590),(1642,121509458256037),(1644,71637415128356456089854150),(1645,1144046262788145329),(1646,12618144960201368461391),(1648,72241878047170969931948228),(1650,462801633332184017381191570540257448730630),(1651,108202919607636520111628361),(1652,9408924972660920205478),(1653,887308094182588581),(1654,584377824689863841435209760933),(1656,9335079445721964462180),(1657,42041825436217687948007311132933243037),(1658,1080990362929848399),(1659,981897982155882520),(1660,38386641791551661135831060),(1661,9335178522162974015650),(1662,609139345816947037719718199441),(1663,131957436235919),(1664,89464680084053315413131272),(1665,7969682573058819293217),(1666,13134550210374361751588),(1667,77078356160951921707589732),(1668,84628054184646193696636945),(1669,12618036865563303157782),(1670,1148557009375518910),(1672,8523413685532104114310),(1673,871548476862218111512295497753),(1674,139648580722783),(1675,111225898279992691584786471),(1677,1032535084037082625523725967380),(1680,14093889002892771942487),(1681,68010268423848631332905102),(1682,252563344724350999821138575364),(1683,2576128491667288936085707345477676),(1684,1013429776952729733),(1685,9335178533160036696237),(1686,84628054391829918900232200),(1687,106390194929471083827011616),(1688,2064537),(1689,1008926177124515936),(1691,2150190460839210870385628521054212),(1692,9335047910074916995096),(1693,812120101421584155593287475268),(1696,11363649242107862130708),(1698,10201071640),(1699,139104060407987),(1700,1139540462862180517),(1701,1540282755445891094),(1702,28413003779749662276395028),(1703,864795044384989340),(1704,119687567288493311217205314),(1705,262470492037462823644113813510),(1706,247610980067397176060280905734),(1707,911162558709718157057434591273),(1708,89464348029142593159110664),(1709,2150187984958800258232302042628102),(1710,10330573027183293546504),(1711,255042247670882103814695059464),(1712,111528129662833258088038480),(1713,31435871794173688448360489),(1715,272378244514577812723161440294),(1716,71335183677961894102401192),(1717,32039854985041848588976134),(1718,28413003779727671439818760),(1719,1013429226996031622),(1720,27039040427022260400586103174857123343236390338564),(1722,6752319048186298007582),(1723,2150190453584401461496005454520324),(1724,810717208602116126),(1725,107598235332395619991330857),(1726,9076622340864583655447),(1727,96718788372538105765691417),(1728,1148555359033942175),(1729,10367534088570737860630),(1730,1328598175166021636),(1731,127008961519655),(1732,871548477969117336475181703241),(1733,1878041181351747609),(1734,2190757759251544668352068463411268),(1735,2292182188181463838263381710028846),(1736,11363487112520337170452),(1737,2596462900193384091659772153749577),(1738,93091014645392451370721300),(1740,9408969981714796634262),(1741,245019256846076880535025400743619979304964),(1742,11363649248705133256724),(1743,945824880326154566981942403105),(1745,1013393487498035224),(1746,9335065921172810563614),(1747,262470492369504218070599090194),(1748,144296839210555928168030771995941166981159),(1749,9076820505846399418518),(1750,74357498236005667501957255),(1753,11363487112520941248532),(1754,67798375982450341819159346552366448702),(1756,9335079391288017813534),(1758,1139514621787897884),(1759,9683596966378340657851621644672086837400835375124),(1760,1139532213974204444),(1761,14610298723676822274079),(1762,6896266879848449680114073011798020),(1765,5132043909859102223147538257412124),(1766,9408979014206577410160),(1767,9408979010356809818184),(1768,9372085538152712339582),(1769,9335061429667811295262),(1770,15436292198),(1771,77078356052833639711621144),(1772,77078356133919875562078238),(1774,221503179748899274914328829243059228672316329710108676),(1775,812120101089538250969568321543),(1776,631425892895669319290288210022),(1778,138553096519884),(1779,9371959419221405409406),(1780,1035947774888738918),(1781,631424986976153428354602909855),(1783,810734804546076693),(1785,6896281737547436925804364555321364),(1786,14905446628856040955950),(1787,1008905282778824725),(1789,13134550211474074664996),(1790,1139548160047677613),(1791,1080962876816883733),(1792,98966516727829),(1793,1026919681288339477),(1794,1148541611312218142),(1795,1955489992997716795398),(1796,9408663727593816768563),(1797,77078356160942575187378334),(1799,626473226634503924777362038946),(1801,100066028355605),(1802,54406310894558284142026775),(1803,9408848406517640323168),(1805,2150165701131214266715997141704722),(1806,1013431975908999321),(1807,11363649248705133297709),(1808,119860593524918),(1810,71282447736864191190079033402181492757),(1813,1842008533156143110),(1814,55314222996614889862103064),(1815,285858029665077108928198227525858953085592618406527004),(1816,8302039248048468779060),(1817,59485184133954047590189051619326484501),(1818,8892344074404334141599),(1819,911162559226249511320072618031),(1820,257522661479598424338526142472),(1821,9335183037310225391812),(1823,8486186877130685800471),(1824,68010305529033449633153048),(1828,98967389143061),(1829,555399311443214344427040748572495107866656),(1831,9335119980315284979874),(1832,32154463422797814247199426987743289551225159204868),(1833,3023169),(1835,626467786025566776830234755204),(1836,272378244514577836915504635977),(1838,1013431426018943123),(1841,9408979023552426246306),(1842,9335065933273478979741),(1845,17046904958),(1846,8892375604549394178212),(1850,9335065932723052249140),(1851,911162559226249511320072757295),(1852,2150158273491163044391430960373764),(1853,21103644603739338064638726413691797510),(1854,1112516666678870180),(1856,2596428236361126799469441966415889),(1857,11400484171913575448596),(1858,38386973837479376276856861),(1859,103669226351082535891025988),(1860,144296340709492686594554656263010034827284),(1861,1135007722082852996),(1862,21103786620225480697436294949256937516),(1863,2596462900193384091658122886307913),(1864,2150098845719631791801134055735300),(1865,2596428230315353859130941610557457),(1866,74355690216367624021074070),(1869,1540353674013499414),(1870,8560226109437798056007),(1871,2064553),(1872,631424986754742961525400789149),(1873,29319698144460634157424660),(1876,254448167070265264233288025384440151053193739195924533),(1878,17677103209132138625535201878826360603765678634299849626206228),(1879,2576128482901765028581510140182532),(1880,84628054292730935486087176),(1881,84566322337525303066382146710658085634081669456756742),(1883,462801633332184017381523634450480094175252),(1884,15436423270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24cc27886d1170d 0x132413988a50272 0x9c492816d118e 0x30c46be8a208503) (w 0x37449984f10da2 0xa0456d8aab05aa 0x19d40b687d905ce 0xf2c1c689250cda)) (q (w 0x231c49082cf10b6 0x175c3448101144a 0x16dc47984c907de 0x742f280270672) (w 0x35a41a28564803b 0x35a410d856481bb 0x1e8c50086b68203 0x1ac07b42818bfe))) (q (q (w 0x1eb404986f30e2e 0x6b455a8283165e 0x196c60c887f043a 0x100422d85eb1556) (w 0x27e43b380d901a6 0x322c273850d0a1e 0x1a4c13988a30f36 0x30c48088c30672)) (q (w 0x19f4344815f02da 0x1ae01389050b82 0x1a5c3b384510e7d 0x17b446186710d2a) (w 0x2cdc4f040938bd6 0x71e06181c7054a 0xdcc0d58551152d 0x197c39f82330776)))) (q (q (q (w 0x33c3be81c7050e 0x30c0b689f901b2 0x9c368823d099e 0x6ac13d890c8357) (w 0x1aa41738aab05f6 0x230c48785ed0126 0x228c742887f1202 0x5b44fc80cf0efe)) (q (w 0x1b4411e84c90186 0x6ac4864093804e 0xb9c555830517aa 0x1a94356866d0d2e) (w 0x21fc45184c90126 0x1b44742877f047a 0x30c03589170dba 0x9c33e868902be))) (q (q (w 0x170448088c3121e 0x242c47d88fd120a 0x24e33e88fc80d7 0x170425281ab8d12) (w 0x1b74368852484f7 0x286c09c87c7122e 0x19b433a847d1146 0x30c0b68273059e)) (q (w 0x1a240af84ab071a 0x23cc2eb84c907de 0x9ec484806b0bca 0x241447d88c30b82) (w 0x760138339003a 0x19f434482c10959 0x1be2f6806e80d7 0x1984145828907c1))))) (q (q (q (q (w 0x297413dc2a50273 0x27fc3d687a30ebe 0x1324173819f0346 0x1bc35287a71832) (w 0x2ecc4e083870d26 0x14444dc88e312e6 0x295c55b43458b1a 0x1a441c387db0f06)) (q (w 0x272c4ea88891af6 0x30c430839f1382 0x239c2738c488777 0x1bc2648a9311c6) (w 0x19f43d386a90c8a 0xe7c28b806b0b5a 0x12fc1b243e18d26 0x2a4c00681990cee))) (q (q (w 0x1a4c33e864500de 0x224c6b18890897f 0xb5426d8cba8a47 0x12fc35284c90a46) (w 0x3241dd869307c2 0xd9c2c6867d068a 0xe7c28b806b0b5a 0x1adc1878b44868b)) (q (w 0x2d1462843e18d76 0x36cc1f0865d0d1e 0x132c3af87e5104e 0x1ee43da87b7099e) (w 0x2ecc1c389df15c6 0x13c42c6851112e6 0x6943c8462d8da2 0x192e1608e028c8b)))) (q (q (q (w 0x194606182c110d9 0x277c3d886910c95 0x13c42d6858d0ca2 0x145c03583450c5a) (w 0x280a1a2c027073e 0x2c3c49984c9097e 0xd9c1a289291572 0xe7c035858d0b5a)) (q (w 0x25021a2c517003a 0x167c32243678a22 0x176c3758a63097f 0x290438888d88c8b) (w 0x1a9c44e866d0d2a 0x3244a086450f4e 0x1324504464b86ce 0x25042cf84bf0776))) (q (q (w 0xeea328c3670bb6 0x19443d389c10b3e 0x3392325c3670c96 0x295c69d8ddf128a) (w 0x157440987db0f06 0x24dc2cf81a506da 0x305c33082a28cef 0xcdc3d68ac10ebe)) (q (w 0x1e0c69d8ddf19ca 0xdb433b88130b96 0x32c49b859f034a 0xb9c4a08677816e) (w 0x19443d3468f86ce 0x192c2c685ad0776 0x23621b3c3670d1e 0x19b43458ad90502)))))) (q (q (q (q (q (w 0x191435686a70992 0x277c69d80cc8503 0x28042e88acd0d16 0x1f543ed86a913da) (w 0x13c425f855d0992 0x6942cf80270da2 0x31244a145d186da 0x17442ed86ad0992)) (q (w 0xa7417682810ba3 0x18bc2cf87cf0cee 0x250401386d109e2 0xbb42e8428186ce) (w 0x9c2788677053a 0xa042d6862d17fe 0x1a3c1b3862f004e 0x176c1c18d8c8503))) (q (q (w 0x196432a8ce90862 0xb5c10882430492 0x185468685430afe 0x246214ec5ad10f6) (w 0xa0600e83450502 0x38041a2c4e11411 0x1e9a1b3c2c110ee 0x237c03589b500de)) (q (w 0xd9e061836680df 0xd9c2888d071381 0x1be33e839f00de 0x9d41c38a950755) (w 0x1f6c32c886d159a 0x157422a8bd50c3e 0x176c2f68cf70422 0x1ab433686950d2e)))) (q (q (q (w 0x215c27081931482 0xe7c03582c11c02 0xd9e1b6859f0cfa 0x381a2aecdd510d9) (w 0x1ec46ef84870a02 0xe1c04a86910f06 0x30c1b385ad0aba 0x167c3e781a506da)) (q (w 0xf94297848686cf 0x286c38b89ed0e9e 0x842297c7ad0f46 0x1746336869717aa) (w 0x98c4ff816115a5 0x357a131c0270992 0x17444db873f019e 0x18b634b867111c6))) (q (q (w 0x94c2d681d10735 0x10bc316864f0a6e 0x1154284861f0122 0x17ac3c98211064e) (w 0x1ab434a86970bda 0x19c45982630d52 0xb044358e030efe 0x1bc1b388e31352)) (q (w 0x3802037c67d004e 0x94e43b885705aa 0x333c42942d58582 0x18642c281490706) (w 0x215c55584e103a6 0xfac2264367860a 0xeac1d48a8300ca 0x15741c38ae900cb))))) (q (q (q (q (w 0x1ac1608e0106ce 0xdb42cf839f0c5e 0x19465a42d585aa 0x16b42ae8065870e) (w 0x62c3d087c105aa 0x1e0c3d888611bbe 0xdb440980c30192 0xb9c317859f0f9e)) (q (w 0x22441178aaa85ab 0x3dc6d98161102e 0x286c38b875f0e9e 0x238c4dc82e70f5a) (w 0x18640a4436792e6 0x39ea0a4caab060a 0x369c246848701b2 0x28fc4f682a50516))) (q (q (w 0x133407b870f0e1a 0x117c652439b82c2 0x12bc3c985eb118a 0x357c32b87c109aa) (w 0x25cc1cf8149136e 0x5dc71a88e31556 0x1502217c9a91122 0x12bc3c9845f0d0e)) (q (w 0x357c32b87c109aa 0x5dc71a842f1766 0xfc41b7839b1122 0x98c1b3847d08fe) (w 0x380c3bf80671166 0x341c16089c110d6 0xb544dc89731352 0x9c33e806f05ce)))) (q (q (q (w 0x176c26484be80df 0x98e34987a70d52 0xb3a16ac18f1ba1 0x132457443678672) (w 0x1a2433286a90ec2 0x3241b384a914ea 0x24fc013859f0f9e 0x13242708522885f)) (q (w 0x15040c2888288ab 0x12a422a86ad0c9a 0x24fc21785ad10ba 0x1f3c06480c300de) (w 0x614654442f8b3e 0x250c44181f1012a 0x1d7c151828917a6 0x12fc40883cd0fba))) (q (q (w 0x115433286a50bb6 0xd9c2548a750d12 0x1cec06480af034a 0x1f0406580b70dc6) (w 0x204c3c18ddf0316 0x167c3e7893706da 0x1944a14367804e 0x1f0449f83670b5a)) (q (w 0x1e0c6ef818b0f42 0x32421782e71026 0x18bc2cf87cf06da 0x74140806f126e) (w 0xa0400e806f1282 0x2d1c14e8a0880cb 0x35e45e880d71cea 0x2494463839f1266))))))) (q (q (q (q (q (q (w 0xd9e0b0888080df 0x1c5c5f183f901ed 0x2c845b587ad0706 0xe7c57788c7004e) (w 0x1cc40c943cd8b5a 0x16b41e68adb09c2 0xb0442d867d118e 0x132452d8b42879b)) (q (w 0x24a44198b0f0a8a 0x167c1cf8aef079a 0xb0442d8067124e 0x14cc0a98e74879b) (w 0xd9c07b41538d46 0x1eb445287170292 0xe7c0138b21073a 0xe0c4f34367918e))) (q (q (w 0x161428080d702b2 0x5240e98619114a 0x54c1b38adb1556 0xe7c01385ad14ea) (w 0x54e160885b118e 0x36427e8e2b11c9 0x151471c8b6b1686 0x24a44198b47161e)) (q (w 0x19c03783cd02a6 0x247433e82c110b6 0x167c492839f15de 0xa040328919124e) (w 0x332c4604065803a 0x1f6433685630aca 0x31f2037c5b70bca 0x377c38341538116)))) (q (q (q (w 0x277c1b4828b09e6 0x27b43c3856b054a 0x1ea40ce81a30ebe 0x30645a887ad0f46) (w 0x194a140c59908fa 0x20f430e8e21083e 0x2aac17d84e309b6 0x232c4a688830236)) (q (w 0x16dc01383390bca 0x54c41c411b8192 0x220c0b78aab024e 0xf456288a71196) (w 0xa04064811b0da2 0x3f407d8943070e 0x1ac256893701ce 0x13242f280270a2e))) (q (q (w 0x1a8417385b70d12 0x26a07ec39f00de 0xac0128009085a 0xa0c0ce856b06fa) (w 0x194c32d8c19043a 0x14cc29a8e011a9e 0xb0426e84d709c2 0x1794013833900d6)) (q (w 0x1a842eb85b70d12 0x24fa08dc8f300de 0x3f408d82cf0952 0x23cc1f780270672) (w 0x175c2db86890bca 0xc9c0a640fd873e 0x10b410e80cf114a 0x194c32d8d5f073a))))) (q (q (q (q (w 0x14b403385471c02 0x138473a85330a6a 0x1ac1608a7d0a2e 0x231c344839f0c5e) (w 0x1bc07e89291232 0x16dc47985d707de 0xe7c032854d0bca 0x151421d4065803a)) (q (w 0x16b44868387012a 0xe7c28b806b0b1a 0x2561b68901121e 0x3c4193808d0db5) (w 0x9740b08ac3106a 0x14b43b3887f0c2e 0x135c27085330a6a 0x3f606188c309ba))) (q (q (w 0x139c1a382350d7d 0x20540bf8c79112e 0xa2c0d688350dc6 0xaac12e81610cbe) (w 0x524173887f18ee 0x243c1cf80fd0eae 0x28043b989011186 0x228c3af8d9d0f46)) (q (w 0xe1470289170e9e 0x286c01387ad0e2e 0x3f61b680c308fe 0x29d20a4c5910415) (w 0x52448685ad01fa 0x25448482c110b2 0x245a04ac9010cfa 0x1a440e287b11546)))) (q (q (q (w 0x23f207ec591070e 0x23f204ac8fb012a 0x23ec04a890b0236 0x7600e839f00ca) (w 0x295c69d8ddf19c9 0x1961b6859f159a 0x36cc26784cb17b1 0x83204ac4f115c6)) (q (w 0x25604a82a50cbe 0x1d7c08dcdb3102d 0x54e2d38c4a8293 0x27040e2c59d03a9) (w 0x7143c9420b93b6 0x82c54986210f7e 0xe4c06341c58cf6 0x1e7c3368b150b66))) (q (q (w 0x1a9c4ed89c1132e 0x19ec0e285db0f4e 0x1caa0e2c7ad0e86 0x7c4434803901a6) (w 0x2c2458a859d034a 0x26a44b789ad04d6 0x13e456789b11312 0x71435784f109fa)) (q (w 0x9c243848d09ce 0x1e8c4f687ad0e86 0x2c2411e8876841b 0x8d64cb89b5159e) (w 0x1efc2ad840902f9 0x27a42ce86610516 0x1ea43d581a503aa 0x21aa0bec35d08fa)))))) (q (q (q (q (q (w 0x2c24369825d847a 0x5f44c589bd1352 0x10411a87a70bb6 0x9c0e284e715f2) (w 0x71623e820d0ada 0x1042ce822515f1 0x5f623e817d03aa 0x28042788d9f170d)) (q (w 0x31a112c47d0f46 0x26c44c48b150b66 0x176c353866d044a 0x69415589e902fa) (w 0x1d7c3a1867b0ada 0x2b3c1c1847d0f5a 0x972063c0270d5e 0x262c4d48b0909e2))) (q (q (w 0x1abc56780c702fb 0x9c23e820d038a 0x265c5848876818f 0x33dc5848794838b) (w 0x8d6004800f0016 0x2a1c13586d3069d 0x1b4c64b425d9bfe 0x2c244c988ad04d6)) (q (w 0x281c50b425d84ba 0x121c042848a8503 0xa0412e876913da 0xc2c54984e70a1e) (w 0x9c0e28cbf0c42 0x1024430867b0ada 0x262c5848e02810b 0x7c401c847284bb)))) (q (q (q (w 0x1ee40b78743162a 0x6944308487158a 0xa0e2ce826b09e2 0x1045588ae70915) (w 0x9ac1418d250086 0x21ca021c4f110c2 0x37da1b3c9931612 0x10c1cec9891612)) (q (w 0x1abc567825d06ce 0x2dc11a8409010a 0x15b401380c30196 0x1b4c418886a879b) (w 0x26f44d48b0904d6 0x1d7c15581a51316 0x31c3d682e70ee6 0x31e01383cd08fa))) (q (q (w 0x272c4c189d51ae1 0x16744e343cd93b6 0x1e9c2ed8557079e 0x27a41748661079a) (w 0x1eac3a181a50556 0x1eb43af8db30f52 0x143c3cd43ef88fa 0x1e4c4e089411166)) (q (w 0x3c45d180d307de 0x1c5c013816d04e6 0x271a1fcc47d0f5a 0xfbc0b1859d0b26) (w 0xfbe0d289e90516 0x21ac20fc2c11281 0x9c1fc83ef085f 0xaac11289e887f3))))) (q (q (q (q (w 0x1b4423e87ad0ebe 0xc6c6908c54844b 0x165c300843f157a 0x8940d289bd136e) (w 0x1b441ae8bb70a42 0x28041fc8ae309e2 0x36cc50d87c70f46 0x9c23e87ad0ebe)) (q (w 0x197c145835687f3 0xfbc0b189e90c02 0x26b44d58597034a 0xfe44d889a912de) (w 0x205a1abc47d004e 0x165c2bb822f071e 0x26f44db89711556 0xa244dc88e312e6))) (q (q (w 0x68c0d286610516 0xd5c17382ab054a 0x1e8c3af8a5d1b66 0xd5e013847d0f5a) (w 0x21cc1fcc2c11291 0x2ac43ef85768877 0x117e735887688ab 0x11cc4a844bf8186)) (q (w 0x10a474087dd0386 0x12fc3d385db079e 0x151421d826b0da6 0x32c013855d0b26) (w 0x6940618861016e 0x151e160893e8a47 0x148e291855b9bee 0x11cc2458ae703e1)))) (q (q (q (w 0x162456f838f014a 0x10ec13586010506 0x13c42ae85930a8a 0x30c43080b70196) (w 0x1abc567855b034a 0xa0e0138523014b 0xa0c291c41f1c05 0x15de061855c8507)) (q (w 0x32fc2c2ca510269 0x18b60618cf710ae 0x1dc4273815d180d 0xccc1a4883d114e) (w 0x232c65f8aab0616 0xb9c19c82c11c42 0x1b4c316867905f6 0x12fc33c843b04d6))) (q (q (w 0x156c18280c3004e 0x138c06383570506 0x18b600e84c909b6 0x24403984530135) (w 0xf456f88b3108a 0x2aac2cb860109e2 0x26a43c98e03136e 0x2944c588e3137a)) (q (w 0x49c31686af159e 0xd5c14182e70246 0x132426d84e3018e 0x82a039c027003a) (w 0x48e35684010bb6 0x49e09286231555 0x6944a088e31382 0x82e17383050556)))))))) (q (q (q (q (q (q (q (w 0x1aa40918695018d 0x11f43d6875f0416 0x8942ce89b0818f 0x48e23e81a503aa) (w 0x6940918a270555 0x31c3578acf02fa 0x9c23e87ad0ebe 0xa0e3ff8978818f)) (q (w 0x16742d9831d11b2 0x265c4da8acf04d6 0x176c336869313b6 0x29ca1abc6ad0d52) (w 0x276c56781c502da 0x9cc30888ba8c5b 0x191647883671556 0x1674539851d1aad))) (q (q (w 0x176c322864b8da6 0xb9c31686930d4a 0x22c2316c02706ae 0x26d455583850c22) (w 0x1c5431688df0502 0x82c3ad875d1006 0x18b62b6802706ae 0x9cc55586111165)) (q (w 0x2c24349886b0d52 0x262c47189a91382 0x83475b462d8c5a 0x25ec3df84091ab6) (w 0x83606c856d139a 0x173430388cd1d6d 0x18d62ce863503aa 0x17dc10883271785)))) (q (q (q (w 0x23c445d8949041a 0x9cc4fc80cf0c6a 0x176c33d802702da 0x28e4161420d89e2) (w 0x1ec43ff8bf91546 0x9ac2ce831d0e76 0x132c106886106ce 0x1abc567856d099e)) (q (w 0x8362ed81a5004e 0x6fc2ff830b15c9 0x2c5431d84190d76 0x1cec3d887ff1042) (w 0x16742d9831d0d62 0x26244b789ad04d6 0x1a5434b820d1362 0x176c33686710d16))) (q (q (w 0x19ec19c86ad0d52 0x83601386af159e 0x29cc6ad851d0bb1 0xd9c020826b0b3a) (w 0x12f4551848b176e 0x17662b684f10996 0x10640ba80ed10d1 0x16745398b0903e2)) (q (w 0x26c44c489ad04d6 0x233423f83710bb2 0x280459c880314ae 0x1d543ad875d13da) (w 0x69410682e70556 0x83601386af159e 0x1c5c50d8ba31b89 0x1cba2ecc8291042))))) (q (q (q (q (w 0x1daa31ac66d0d16 0xb9c322c35111da 0x34c2ec86350d52 0x21ac0b6811f01b2) (w 0x16cc584826b09e2 0x26e44b989bd1352 0x1abc567820d1316 0x9c00e80c70c5a)) (q (w 0x83a063c073022e 0x11f41f787ad05ce 0xa2c09b411f834a 0x10a43ea81c31016) (w 0x9ac2cb8545079e 0x26d44e5898313aa 0x176c345869313b6 0x69401386ad0d52))) (q (q (w 0xb040b68876826f 0x276c567894d14e6 0x176c32589c6841f 0x83c34986a50aaa) (w 0xaac3ad8803023e 0x191c4da420f834a 0x4dc173820f1356 0x122a09bc027023e)) (q (w 0x36cc40b84870082 0x20243fe875f13da 0xccc56385ff0c76 0x8bc65084e70a26) (w 0x2aac2ed83d507b2 0x1aa4352881f05ce 0x1b4c2cb86930cf2 0x26a44db89c104d6)))) (q (q (q (w 0x26e44718973137a 0x271a107c027026e 0x8c64e6897b0462 0x2a8c51c8abd0585) (w 0x1ffc41088cd17f2 0xc740ea873b0f62 0x132c118826b0b3a 0x69401384f1099e)) (q (w 0xb0e3ff863a8463 0x9ac2ce8601063a 0x48c11889b11356 0x1ab435485db0d16) (w 0x48e01386af159e 0x355c3208cf51b1d 0xd2428e830f0626 0x10ec135859d14e6))) (q (q (w 0x13c426584bd176e 0x1d6c40187551402 0x11f44668a3f0ed6 0x694155875d14ae) (w 0x23bc20c8e2e8463 0x26b44d5826b0b3a 0x11fc1b882311362 0x200c52b88cd08fa)) (q (w 0x1d6c3ae8a5d1402 0x48c17382ab0eaa 0x9c3578acf034a 0x176c3458a4e8247) (w 0x205a118c6ad0d52 0x1eb40cf80410ebe 0x11f41128ae315f2 0x33743bc43ef89e2)))))) (q (q (q (q (q (w 0x25b44f681f1003e 0x1ffc3fe80530e86 0xfec31d809b1012 0x1a9440f85db080a) (w 0x211413589731372 0x9c2cb860115be 0x52200fc9bd09e2 0x1adc5458829071e)) (q (w 0x133c265801f0d16 0x2aac117808b07de 0x21140b9823105ce 0x18042c48adf1166) (w 0x26dc13584f10b2e 0x238c4b989bd1352 0x1abc56781231372 0x9c00e80c7041e))) (q (q (w 0x4aa00fc073022e 0x2a4c2898143027e 0x66c20140c7958e 0x2aac006c00d0332) (w 0xf6420280c70c46 0x1a4c35486a5103e 0x19ec0578085038a 0x1d0c4f68bf8810b)) (q (w 0x2b043ee87d50316 0x17343038043148a 0x2dc06584f10462 0x9ac0d280c310c2) (w 0x4fe01386cf0b3a 0x10dc3038d610c81 0x1b3c2ce826b0086 0x381c245404389e2)))) (q (q (q (w 0x204c39d87b117f2 0xb9c01e804308ee 0x2141ce84f1027e 0x9741b381a50b3a) (w 0x32c06180270ada 0x1a4c22f4043816e 0xa0a0a1c6a9010b 0x10141e780c70646)) (q (w 0x207c2ed83d507b2 0x12fc34986790d4a 0x9ac0d280af0aee 0x30c21d86d30b3a) (w 0x7c021855b004e 0x7c291801d00e6 0x83e30082308293 0x1674013826b027e))) (q (q (w 0x28cc239413f89e2 0x1ec43e38bf903e2 0x4fc17388130e76 0x218405b80cb09e2) (w 0x9c13581a50186 0x11dc21d855b0b3a 0x1abc56780c3014a 0x10c0a48523004e)) (q (w 0x7e00e8073003e 0x49a021c6230249 0x752039c6a9060a 0x22742ce87a70bb6) (w 0xaac17382ef1132 0x2963d6875f034a 0x1b4c177816706a1 0x26f44d4889104d6))))) (q (q (q (q (w 0x49e3d68773014a 0x4fe4d88ab51131 0x222c0b68b0910a1 0x5263698ab514e6) (w 0xfec12ece9d090d 0x374c352881f09ce 0x26d42d983850d26 0x14c0a489890502)) (q (w 0x27b459c871503e2 0xaac3aa875b0eba 0x6941ab859d05ce 0xda423e84c90ada) (w 0x49c09f826b08fe 0x2ad4448413f804e 0x49c09f81499352 0x1d7c6c8413f804e))) (q (q (w 0x11f411287ad111e 0x2c240b088688503 0xbbc4d8898914e6 0xa04264820d09a2) (w 0x9c3578acf034a 0x2244268817c841b 0x1abc567820d1352 0x7c013801d027e)) (q (w 0x5242648136827f 0x49e013812708fa 0x24fc09bc2c110d1 0x26c453981610293) (w 0x132409184d105de 0x1abc56781a50502 0x2242091c027024e 0x49c09189a91d0a)))) (q (q (q (w 0x7c00e8027027e 0x380416088828247 0x7c09180c9024f 0xc14311807e803f) (w 0x235c4cb8a090cc6 0x1fe270867b1552 0x1a4c50482e70aa9 0x1502091c9db138e)) (q (w 0x4646f388bf02ee 0x138435481430d2a 0x46628b85c3132e 0x2c541e785df12e1) (w 0x2ce43d5828b0512 0x1d543ad868b1016 0x46417382ab0aaa 0x27542a28a4b06e6))) (q (q (w 0x16740d289cb1306 0x9c270807f0246 0x22d40c28e3e8233 0x142c4f68b530916) (w 0x1d544c683e909ce 0xf5415585551942 0x1a4c504881f05ce 0x1fc27085170232)) (q (w 0x35344354119834a 0x2d4c650818509ce 0x326c40f88b307aa 0x262c4e084a50d26) (w 0x1384013807f0232 0x1cd43c6844880ff 0x11f41f580610c0e 0x2c540f8863b0392))))))) (q (q (q (q (q (q (w 0x1d3c0ea8e371aae 0xc742ed873b0ffe 0x1b3c2ce826b0d5a 0x5d208cc1a5004e) (w 0x7c423e80ed0832 0x1d7459c880314ae 0xb9c53982ab0eb6 0x1b3c2ce826b0232)) (q (w 0x1d9408cc1a5004e 0x263c4b389931316 0x145c2b6867b1552 0x4fe03f84e1022e) (w 0xb6c4a4867d081d 0x27344bd89c70876 0x270c4bb811882eb 0xc742ed82c28233))) (q (q (w 0x34da0bec59d0d5a 0xa2c4778d21173e 0x323c52e8a010f56 0xaac34587550eb6) (w 0xdc40be82e70aaa 0x1804525835b06e6 0x167413581a50a8a 0x37a20bec0270d9e)) (q (w 0x32ac5a9818f0d2a 0x464106c86d030a 0x5d40be898d07d2 0x1abc27081170a2e) (w 0x14143c9411980fe 0x5dc7328c2316a6 0x22cc3bf842e8503 0x4644c584a50502)))) (q (q (q (w 0x9c00e807f027e 0x36c4dd407f803e 0xe433084870c7a 0x155c27385ff115a) (w 0x2b1c5868b1503e2 0x2ce43d5880318ae 0x1d6c3ae8cfb13da 0xdcc6a785db0eaa)) (q (w 0x11fc35486a50556 0x29434982ef021a 0x222c135859d034a 0x259c4c9898b132e) (w 0x15b433d8aa911ae 0xe628b80270672 0xf5406dc629158d 0x1d6440f8d4f0616))) (q (q (w 0xbbc0b086931412 0xce43f688931396 0x133464f8a968233 0x170c3d8874f1bce) (w 0x1a544cb889d13aa 0x145c3548a09063a 0x84c1e6413f8992 0xc1c59c828b0512)) (q (w 0x1a4c34b875b191e 0xb9c2aa82ab0d16 0xce408c8545027e 0xdc41b988cd034a) (w 0x167413580a508fe 0x9c08f84c90246 0x2142aa40a58072 0x2940a182e70aba))))) (q (q (q (q (w 0x9c01c811f0992 0xb041c2886a810b 0x1eb44a08db90e2e 0x29628b802708fa) (w 0x353c1ea8cfb01b5 0x2942648a09103e 0x238c4e086930cf2 0x9c19c8039010a)) (q (w 0x118428282348073 0x20fc0c7853b0a82 0x5540b28a07115a 0x29cc086815102c2) (w 0x222c36781a505de 0x19ec55489931316 0x25c444940858a2e 0x2c541558c8905de))) (q (q (w 0x1d7c3d585cb0bbe 0x75414582890e86 0x27a40b187ad0f52 0x2962ce81a508fa) (w 0x5942a08465108d 0xfa41778a7302a2 0x13240be8893131a 0x9c0ba86cf014a)) (q (w 0x34c47640a58a2e 0xd442bd81f90ed6 0x1b3c21782ef02c2 0x26f44db889104d6) (w 0xe404280a512e6 0x7c013801d00fe 0x1a945af881e8073 0x2194349818500ff)))) (q (q (q (w 0x138433d8aa9038a 0x6145a9881e810b 0x26344e5886d0d26 0x2d4c16a40a589c2) (w 0x265c43b81851956 0xa1c1e8410d89c2 0x122c19782a3019e 0x6fc09a875f13da)) (q (w 0x319421487dd0faa 0xb9c135859d0a8a 0x9c0d281430876 0x139c35285db0186) (w 0x1a4c40f83d51942 0x2d4c0c28157143e 0x1a4c52a881f0b92 0x7404280a5021a))) (q (q (w 0x145c01c80c3140e 0x1d92042c01f09c2 0x296061867b1552 0x436270820d1319) (w 0x2f3a08cc7d718c9 0x25c444b868b0512 0x172c2ed85df0d4a 0x359c0e186e30232)) (q (w 0x167436785450c02 0x21840d2843b04d6 0x2940868523023f 0x7427080850d5e) (w 0x281c05b80cb004e 0x7c28b80390186 0x7e01c80c9024e 0x2e1c3b384e70721)))))) (q (q (q (q (q (w 0x19ec26484db09c6 0xe6461869300e6 0x2a8c15c83830305 0x2aac2a8832703a6) (w 0x14a2039c2e7060a 0x286c3e68eb7086e 0x1aa431a8821104e 0x228c26480cf00e6)) (q (w 0x1dfc3c78b8713f2 0x5b401c89170dba 0x2c242d988590cfe 0x230c48783390cf6) (w 0xe601386d31202 0x33c19f824d1c11 0x143c56389f90c52 0x228c3cd833109ce))) (q (q (w 0x243c0b688fd04e6 0x163c01386d31202 0x245c33c8913121a 0x21616088fc80e7) (w 0xe403980a590b2 0x1ce48289131216 0x163c039878f0149 0x243c4828039121a)) (q (w 0x244c013890b1202 0x13cc3cd88a28073 0x245c47e807389ce 0x13440b38b85170e) (w 0x9c369803910fe 0x353442c40399226 0x2d4c29b818509ce 0x1a9440f88a307f6)))) (q (q (q (w 0x129401386931936 0x19ec554410d89c2 0x63c28287668247 0x13840bb8e6516a6) (w 0x228c3bf80a4827f 0x9c0868917027e 0xdcc4e2410d894a 0x275c0d489ed07a6)) (q (w 0x1c3427d84ff0dbe 0xe146a680d70e1e 0x240448780271c0a 0x5ec260413f8a8a) (w 0x163c09f80a48287 0x4fe4898123121a 0x10245008d210e55 0x2c5c3b387a301a6))) (q (q (w 0x132426e84d708fa 0x1b3c4848901121e 0x6fc5a64163804e 0xb6441a82b904da) (w 0xc1c29b817f027a 0x8ac1fd8b5319f6 0x1a9440f8d4f0bb6 0x151446183390d52)) (q (w 0x4f6489890b0b1e 0x59622785090a6d 0x20d45c884cd00f5 0x2d4c29b817f09ce) (w 0xdc40b2876708b2 0x323c119828b06e6 0x58c09e868b0d2a 0x23f40fc88a30cfa))))) (q (q (q (q (w 0x2404487816119f2 0xbbc2c78545094a 0x245c30080270d9e 0x242c086887f027e) (w 0x2424091890d1226 0xe64828039014a 0xe403dc0c30149 0xa1200fc01d003e)) (q (w 0xe6051809b048a 0x4365db881d173d 0xc541768c3d0ed1 0x4f6278803d151a) (w 0x4fe03081691791 0xdcc5e38a8108fd 0x5d63af8d9c82c7 0x37720bec6e31be9))) (q (q (w 0x1ce43aa82a70516 0x181c61587b48307 0x381c56089810916 0x13c406188610316) (w 0x1ec45fc41a98996 0x2a245fc41c58e76 0x83641488230e86 0x83435b86091d19)) (q (w 0x156417682e90cba 0x6a40e283231026 0x11dc26784cb027a 0x16740d2810d04d6) (w 0x4f6061886109e2 0x1bf43e88175112d 0x2b044c086070a52 0x1df411e86570dc6)))) (q (q (q (w 0x5b44fc80d301b2 0xd44187873682eb 0x286c3b987c71afe 0x5d41b9847f0f5a) (w 0x13cc6ec417582da 0x32f460c41a989ce 0x8362b785f107fa 0x1e6c286850f0f7d)) (q (w 0x8d413988ba846b 0x26c443982cf041a 0x19e434483cb0956 0x264c4ed85bd0d26) (w 0x1c9211ac0270672 0x9161088409045e 0x1a5434b85f30f3e 0xbb417486a90d5a))) (q (q (w 0x260c4ea864505ce 0x1daa139c54d11f2 0x19141a8835b12da 0x1a4c35482e70503) (w 0x9c06c80d304e6 0x15bc4fc82738a9a 0x9cc2bd42838b7a 0x1aa435282e70be2)) (q (w 0x133c14189970d26 0x5b43be823d0992 0x2e8c7284283804e 0x36406987170f8e) (w 0x11f458b87ad1436 0xb6e34b8e4e85ab 0x37d435486ad045e 0x1d44139857b05ce))))))))) (q (q (q (q (q (q (q (w 0xb5426484cf0ade 0x9ac47c898313aa 0x9c369816d0efa 0x132416a427389de) (w 0x22ac45088b719f6 0x315c167832f0662 0xce42de82730d26 0x13cc273816d01ce)) (q (w 0x9c13586d30506 0x265c6e788ac84e7 0xa0c27384f304e6 0x9ce01386d304d6) (w 0x59c543863110a1 0x16f433c86890956 0x28fc062811a8507 0x214c3b4876b13da))) (q (q (w 0x2aac3188351045e 0x1344354885105ce 0x215c1418b870992 0x19e434484ab10de) (w 0x9ac2de845f0d26 0x9cc43080270da6 0x8d41398765046a 0x12ac6eb82ce818b)) (q (w 0x16f422f86790d12 0x13cc27380270672 0x8d413980c50eca 0x253433e83ca818b) (w 0x385c3cd4235936a 0x294474d8c5684e7 0x27b42648d2b062b 0x35c0ac870d162e)))) (q (q (q (w 0x9cc46f88b1070a 0x19e4167820d0796 0xce42de82350d26 0xc52139c0e7004e) (w 0x27b426486a50be6 0x35c0ac870d162e 0x24ec6d28693070a 0x9cc46b8989132e)) (q (w 0x19e411a4273804e 0x281c3b285bd0d12 0x7c00e80c504e6 0x3640698280818b) (w 0x176c31f42738af6 0x37fc2de86f0862b 0x294465f431d9326 0x1aa43538d390be6))) (q (q (w 0x121a19fc8570d26 0x12bc4368b991a6e 0x382c31189ed0f9a 0xcbc09287690ee2) (w 0xb9c555830506a2 0x215c09a8631067e 0x1a242558e0110de 0x145c43085bd0506)) (q (w 0x1d9401386d30cf2 0x1922141c679063a 0x138c352432f8b7a 0x30c141433f8be2) (w 0x375a141c0b70196 0xcbe33c832f0582 0x22b45558dfd16f9 0x93c19788d71116))))) (q (q (q (q (w 0x139c2798a9318ae 0x19e418e826b0506 0x9c19c845f0d26 0x265a141c0c90186) (w 0x140c2634235846a 0x61419f818f0a76 0x287c4c4888b0bc6 0x1a4c33c86890b7a)) (q (w 0x741418a07046a 0x324061801f0a9a 0x14343b340c5818a 0xc3462b8cbf1146) (w 0x1aa469582e714a2 0x230c48784c9099e 0x1df433c86931202 0x244c01386d302da))) (q (q (w 0x1cc11e42358186 0x23f4369820d046a 0xf2c0af89090186 0x16f434986790d12) (w 0x3144828913122e 0x1ce00f8027003a 0x1a2c31a83e1138d 0x1b4417382ed0d52)) (q (w 0x8fc5ec40c592f6 0x95c13087b10f8e 0x1764062827311da 0x13243be89cd12f6) (w 0x364368823d099e 0x9c0b689f901a6 0x1d4444b40c589e2 0x18d435b86bb19ea)))) (q (q (q (w 0x5b436885d9176e 0x2b84466415f8d16 0x57c354423586ba 0x9ac13982e705da) (w 0x132426780d901a6 0x8f44fc80c50efa 0x9c36884f102da 0x10438340c5846a)) (q (w 0x8d41128ae30346 0x17cc1228cf682bf 0x1aa435686950d2e 0x132426784cb0ade) (w 0x9e2141c85710de 0x2e1c3d18a1b067a 0xbb4174828308fa 0x9c36884f105ce))) (q (q (w 0x2a2a13cc86f046a 0x1c2c43680df071e 0x102415c8ac103a6 0x17cc67b8211064e) (w 0x19c434586950d2e 0x13242b786a90d5a 0x1b4427880cf02be 0x214c42b886f046a)) (q (w 0x37e0138279007a 0x17fc3008c5310d9 0x13c406f8796861b 0x18fa06fc0270da2) (w 0xa04476851d0ffe 0xd4428e863e863b 0x1ee43da87731006 0xc740208aa3065f)))))) (q (q (q (q (q (w 0x35a218ec2350da2 0x122a1abc6a50cda 0xd5c2ed831d065e 0xc1411783ef0992) (w 0x13c42a680df1556 0x21bc13582350da2 0x9c742885110ae 0xc5435240df84f2)) (q (w 0xd4434584c90a3a 0x295c3b586b708fa 0x1d7451f8a011006 0xa2c15287550eb6) (w 0xb0413c830d01be 0x16f436884f10cfa 0x1c1a06fc02704d6 0x2be40d1804102ba))) (q (q (w 0x13241128ae3170e 0x1b4427882e70d52 0x2be2112c235004e 0x57e01e84f102be) (w 0x9e618e86011285 0x1ed42cb86011019 0x176c13c848b172a 0x8940af84c90d4a)) (q (w 0x9c13586d109e2 0x280461b8b9482bf 0x11f45c387a3067a 0x13c417386a90992) (w 0x3fa112c0270da2 0x1c401680cf02f2 0x39f4164848b1466 0x1d741b489ed0f9a)))) (q (q (q (w 0xf41528c770eaa 0x199c0af828b044a 0x217425586890cca 0x31421d80df0cfe) (w 0x3a14278854d0672 0x1d9a038c5bd004e 0x1a5434b85f3048a 0xbb417486a90d5a)) (q (w 0x37e461890f05ce 0xd2c294830f1091 0x97c133876b0f8e 0x15bc06f827311da) (w 0x132426780d901a6 0x5b411e89f90efa 0x9c36884f10a9a 0x244c052890f046a))) (q (q (w 0x2632038c5bd00e2 0x16342d482e7041e 0x8f406282730992 0x1b44278854d02da) (w 0x1d94013899304d6 0x2522038c071120a 0x3164d883cb0cfa 0x9ac1a78ba31d5d)) (q (w 0x37e38b87730d9e 0x30dc35e8b751355 0x121c1c180df067a 0x1eb43d189ed1402) (w 0x3fe4d6896f0d9e 0xda400982fd0d51 0x11f423f8dc50992 0xb9c2a6802701fe))))) (q (q (q (q (w 0x1546b640ff92de 0xf2c07f415f81b2 0x1aa207fc15f0b7a 0x5e6332867d1b82) (w 0x122c25a86ff0f61 0xa2c0698af90222 0xf2c07f896f135a 0xb9c17782ed02f2)) (q (w 0x3fe01386cf0a9a 0x38bc16485491355 0x37141b483f10026 0x1d7452b847d08fe) (w 0xd2424383130236 0x23b43b587b11042 0x9ac2a6896f135a 0xb3a088c0270d9e))) (q (q (w 0x3a22107c3cb0cfa 0x444112c28b01a6 0x57c07f827302c2 0x1b3c13585bd0a9a) (w 0x39c10789ad12de 0x40207fc0270672 0x17cc04f86a70cda 0x5340a383270242)) (q (w 0x136c6998453011a 0x26aa080c8df09c6 0x27d410885ff04de 0x1a2c34b85f30d72) (w 0x210c08086a90d5a 0x28040a88169067a 0x1b3c3d687a301be 0xb9c4d688df12de)))) (q (q (q (w 0x21e04387048203 0x37d437d860112e2 0x4c37186d91a4a 0x1fe40b4833d091a) (w 0x9ac08080df019e 0x26b44b7893f1162 0xbbc44782e905da 0x27b450d87ad004e)) (q (w 0x40c04341018f46 0x1c7438f86e10406 0x274c0ef8105067a 0x34c03082a70152) (w 0x1d3c08083e50516 0x1e8c50d87170ebe 0xbb41748df30f5a 0x9ac3bf854d05de))) (q (q (w 0x139c4d6896f004e 0x205a043c4f909fa 0x1d3c1a48db30626 0x1eb450d87730ebe) (w 0x40613981611be6 0x3fc27e84f9010e 0x1b3c107896f135a 0xce42de80c504d6)) (q (w 0x39c038854d004e 0x33c54a8d6c810f 0x24429e814d08ae 0x131c10883270a12) (w 0x1a5434b85f10be6 0x178c0bb81930d5a 0x9c17382ef1116 0x3164c488d701ce))))))) (q (q (q (q (q (q (w 0x38bc16485491319 0x37141b483f10026 0x1d7452b847d08fe 0xd2424383130236) (w 0x23b43b587b11042 0x9ac4b3898f0a9a 0x2ef207fc0270d9e 0x33c300863b0792)) (q (w 0xd246a5898d0616 0x1ec43ff858d0b52 0x89447680ff0ed6 0x31413981610bc6) (w 0x9ac3bf88ad02be 0x263c4b3893b0d9e 0x2632062c0270a9a 0x1074300858d0b02))) (q (q (w 0x131c31f8d570842 0x10c42ed85f11006 0x1ab43d4866d0d2a 0x37cc0bb81930a7a) (w 0xb9c177888b0bc6 0x9ac4c48967131e 0x13f427c81010d9e 0x24ec33e80c509ce)) (q (w 0x264c456826b0d9e 0x1dfc043898f12ce 0x21e038854d004e 0x31617382ef02f1) (w 0xc5c71040ff804e 0x33c49f88a70a3e 0xd24245830b11a6 0xa043b587b102a2)))) (q (q (q (w 0x406357802711da 0x70c1c786c3090d 0x4462ae81038b2e 0x8c01680cf1a05) (w 0x39f4164848b06a2 0x28fc1b489ed0ed6 0xa2c1528c770eaa 0x9ac36781110202)) (q (w 0x83433486670876 0xce433e82cf0cca 0x1a2453a80ff004e 0x1c404388610b7a) (w 0x5ec24440ff8a9a 0x1404080c93f114e 0x83416780ff09ce 0x16f434486650cfa))) (q (q (w 0x1d9403880270672 0x1cc0388087140e 0xf2a043c01d003e 0x21c48289090126) (w 0x1cc00f801d00e2 0x21e061843a80e3 0x1b8c24588971885 0x218405b80cb1c0e)) (q (w 0x24e36884f10186 0xdc5518ae703d1 0x30a201bc041007e 0x122c61887b7067a) (w 0xa0c2c48093006e 0x2184160886f061a 0x16f436884f10186 0xbb415082e704d6))))) (q (q (q (q (w 0x24a01fc02705d2 0x251430081030b12 0x13c4061885d172a 0xbb401f826b0da2) (w 0xc64151403f804e 0x1dcc3af88270692 0x7fc0cf87b90f6e 0x1b8c049848b0ec6)) (q (w 0x218405b80cb1c0e 0xf436884f10186 0x1dcc53c82588127 0x2a8c0ce87b9163a) (w 0x1abc0678041006e 0x314c2a486d10a2e 0xdec7168258806f 0xa8c0ce8567163a))) (q (q (w 0xd4435b81510cbe 0x1edc3b9875f104e 0x314c01b848b0f72 0xd4081886d0a92) (w 0x215c18688530126 0x1abc1608e0110de 0x1b4427885170186 0x9c01e826b0b7a)) (q (w 0x18040818092806b 0x30c42e8b95128a 0xd413586d109e2 0xd60138087007e) (w 0xd449d80c30ae1 0x229a01ac0c3014a 0x10c42828a2b11a6 0x14ec0c785411c42)))) (q (q (q (w 0x18042708185067e 0x24fc5ca88830b2e 0xde367826b0d5e 0x19f419c82cf0cca) (w 0xf601385bd0d12 0xfe49f8b530201 0xf4273850114b2 0x1a2433e82cf0876)) (q (w 0x32401383390b7a 0x16f40d580350186 0x30c01a8a070eca 0x1cc00f801d00e2) (w 0x1f2c1328cae803f 0x1df45c387f11302 0xcf4381874d1d5a 0xbb411a84f10626))) (q (q (w 0x314a01ac02705d2 0x4a423f403d85be 0x1df438687a301ee 0xbb455f407193f2) (w 0x1ce5008c3d164e 0xbb419d8e8d0069 0x9c189830f046a 0x21e3a68e4a806b)) (q (w 0x9cc47682670f8e 0x1cc1878313006a 0x133c06c80d300e2 0x5b411e877d13f2) (w 0xd611a84f1004e 0x32b431d83ed0e11 0x1ce50d8df280e3 0x2aac52886111c15)))))) (q (q (q (q (q (w 0x1aa4440822b07b2 0x13242688a03103e 0x231c0d38b871252 0x24cc349891d1256) (w 0x249c49786d30a2e 0x2292049c02702da 0x3fe27384f30f36 0x19e4160885b0126)) (q (w 0x257a049c9191266 0x2e8c29285290cae 0x1dc409687cd01e2 0xbdc35441018eda) (w 0xb9c62b8cbf0802 0x1a4c6bf83510616 0x402088c16d0cf2 0xb3c0b6811101fe))) (q (q (w 0x16f43448a2510b6 0x248419c86d30126 0x24bc135891d1256 0x23ec4998679003a) (w 0x29f2049c027003e 0x3fe0138d791a9a 0x113c2838a671079 0x152c50482071cea)) (q (w 0x48633c83cb094a 0x29f2094c4a50285 0x1eb438b8d79070a 0x93c67d84c908fa) (w 0x3fc2738a9318ae 0x19e434988c70126 0x24e013801f1266 0x132c4c086570915)))) (q (q (q (w 0x27b43e685250a52 0x44406087690ee2 0x1b4c48e892b02da 0xb0448c40ff804e) (w 0x3fc0a1c85b0223 0x3fe497802704d6 0x24620bcc05501e9 0x139c27988a50f36)) (q (w 0x24cc04980ff0357 0x3fe00f801d11f6 0x20dc3dc806117c1 0x35c0ac81870916) (w 0x3a8440f88a516a6 0x9c42d8e0109c2 0x19e41e584a50d26 0x20f2101ca7f0246))) (q (q (w 0x5ec160812105ae 0x113c331853f1c02 0x2a4c62b8ca1049e 0x1294091820309ce) (w 0x19e404980ff124a 0x9c19c89330d26 0x23ec49088c7003a 0x181c5604093803e)) (q (w 0x58c26486570462 0xb9c4fc859d170e 0x1b3c278810106a2 0x3fe013826b02da) (w 0x22042f9817304b1 0x2e1c26484d10d5a 0x1b3c35788c718a6 0x13c428b8027125e))))) (q (q (q (w 0x165c26482308243 0x4844318929170e 0xd4417380ff124e 0x4044528837019e) (w 0x5b43bf816b13f2 0x9ac48e892b1232 0x13c4013892f0d9e 0x165c0e440ff8286)) (q (w 0x225c10a81e903e2 0xd4437183130e6a 0x1d0406c80eb069e 0x2cc06082d10ee2) (w 0x1b3c135816d1c4a 0x50c075c4f1004e 0x24bc48e892b01fe 0x58417880de81ff))) (w 0x138423e88810f5a 0x1e5c11880d30992 0x9ac48e892b05ce 0x90c0270d9e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,784732760750932965829064326952808825738392668370330976281),(4,119860593524869),(5,119860593524871),(6,137455464038563),(7,119860593524883),(8,981897982155915292),(10,10920940892388331790341),(11,3434412772862595250817342449118050543902728198),(13,9408978988365301678108),(14,9335137967774550917207),(15,76471199675144952487673909),(16,4219246330294769081509776649846929),(19,139094127206464),(20,98967322140813),(25,1427420573762594273583158377823164318768947221),(26,23111422060869828245437061394027027051382913048596),(27,189339914610108495210345918851640216260809195377729564),(28,4868293345967529398097962876371080),(30,345766766317350689043434555346845793697889),(31,5131999340390725996151419840495646),(33,77078356093366037902622882),(36,113263121064073),(37,119309226213448),(40,131404995559591),(43,11693429340263836903191128004794737352919910621209),(45,23111879226146231969702083521333165145806294163476),(50,71282001459477308395322872580345864233),(52,5354796317494725334120294602817540),(53,127558382846135),(54,8892375605649040023728),(55,1139543212245450940),(56,33615965060129381921390251508481439676922753024041),(57,8458027277028615548448302904344596),(60,1551011958401648032689354416826331960974746593301885034516),(61,92362533830677),(62,30528218014090309706874897),(63,626473226597592433227825086624),(66,11275542568),(67,32154463422797814247196951712164522100432897933344),(68,6235476935654840655937),(73,76471199675165843275833416),(74,19184711033640616344799745626118653701294833395543966140932116),(75,1581142),(82,11274616856),(83,108202698242201285311119367),(84,15975105562108967944211),(85,704576),(90,1384534),(92,84628054144112147782762501),(98,9335164943185914339381),(99,347130056084786020362096895490205729063052),(102,519972726879294641713184756069170202288172),(109,631425893670513640127185010862),(110,596758434119231254397359390888),(111,39553304311412910822680516777456754778136163532806),(112,25994340227052891329839108),(117,344386859110597568385082853643533974446101),(119,26598876928343399387545608),(126,42040243066557555010012442335979675688),(127,5132043895349077392341189448335401),(128,29322804000469189843177311744276920445040733659156),(129,2596462900193347157634280218501127),(131,7748643078349450020232497058840596),(132,104090266918888408942258606254413430093613859081234836005117435924),(134,38690312182605197328760868),(136,12080848948),(137,8191196642473344655502),(138,544759510679549850211432243333),(140,2596428236965737314760591808004132),(141,51177427936564980627948449157118853126),(143,2821370975242713933480219336160736606584717316),(144,12706233293113013991780332528757718067033626414542943238127622),(145,15503990985),(146,9408979019151762096290),(147,98966515712021),(148,631424986754742961525400789145),(150,3449113),(154,100067638968341),(155,123157584019480),(156,487301963811353665401371977905545115148292),(157,77078356088885529764159643),(158,1427420574925749921818109280917783210363265045),(159,2109588495873503591855074194915345),(160,67405731727066671241920652),(161,12080021528),(164,15033171992),(167,115457138711704184554004511),(169,1085497268072390820),(171,631425891235246141933780926485),(175,28413003779736467734167559),(177,257522056795147518862340292613),(178,8302025743848468717727),(181,2576145823432560149663351872585745),(186,784732759928838290746045969415984200632450168889912008724),(188,84628054184646193696653319),(190,2150098845719558045365482201071620),(192,626465669925654504324447068212),(193,37634849242340852176792243834921543077905337204740),(196,631425893670473104982833037336),(197,1842008535035191302),(198,62870599741582824055120008),(199,1013430876934627488),(200,103367843486943064869183567),(201,1139548159779242141),(208,89464348029149190027550728),(211,95790654901091238798589152835831465720455134340915220),(212,631425893448895941185408589911),(213,77078355863635172537327668),(215,254441409186427185157195474727316236554627109278646292),(217,76473265985273361182818473),(218,9335097462319832539309),(220,810742502202318980),(221,38689205287875585652465693),(222,1026915284316102788),(226,125732122559053364472348679),(227,784717044949739428238042340031131367661669386376695717911),(228,1324114368627269638),(230,1148548762434330850),(231,92915578437704),(234,103064911087296948547690516),(236,819750800968704134),(237,1035923583082487942),(241,23112581800353037448086604993111993244409191931924),(249,1139534415615606966),(250,11693429349792574127033792681777651734653234782228),(251,1035925232752582793),(252,31133086873864435574931463),(253,9335052400478324047968),(256,309052791132707841708406823654997910529897734487457796),(260,9334813678910137172063),(261,51180409859346198874553945618219606036),(262,5132068669869662377178785680629780),(263,69219305113099779848863896),(264,102266259734690),(267,33853944744784538091667493),(276,42374031015688258422132834364802130093),(280,42041297962314912931588780132548722736),(281,11693429362042739417302354455190497378899633274886),(282,4685909892270431690805),(285,84628054238689389224984581),(286,316941969976585270537650348057),(287,58492968715571784309974352511724281888),(297,5132046373951305466404866420310037),(301,14610330271413866733609),(302,6937158551498658795296161522188375),(305,631425891530065249154420351017),(311,8781695141208258961583),(313,1427383820276000957996276532072732242999451668),(317,32704533594336532138455877778571282005578324541444),(326,127557845827710),(331,619044376919470616649068347538),(333,189339914152822065489184427952469828077477228945154073),(334,347130055983356630603047290637978786406468),(335,2821274319431775197862389068954222353990459417),(340,631425893670464096131559473311),(353,125733008115371542095659056),(356,626467786025566774630070681732),(361,1139548160047939789),(362,11693273235046782716820495956957723497703328129044),(365,9335183035111000359074),(367,345766766479614919145142971446618248962198),(368,1108009767241474203),(369,2596428234849711257023324682379337),(377,51177427936563469212387985891740778502),(378,32038784983802034472189980),(383,1139548159779283101),(384,1148557009375109293),(388,9298023808193998979227),(392,8892393620597171101872),(397,1022577162761933733861903810598),(399,564533302859334660358784229396),(400,13208364209916567396422),(401,3416421),(402,1148555358832697503),(403,860288145685758111),(405,77078356138428423327727775),(411,1842008532686258180),(415,1139548160047816861),(416,144296839332270196457937146807315576643609),(418,1148557008301424797),(422,21269615559049534883946869228933873696),(425,8560329707621518287023),(426,12618144953603694714950),(427,626468995062080377694524375208),(428,119310501986400),(432,59156893421050835694568873673198174228),(433,896305396087570564),(434,14631461010),(442,11953940561512800755716),(446,112163609419908),(447,125357748953220),(448,125358017388676),(450,84628054391829918900232212),(453,1026913079789002789),(454,596758434008537274207947882664),(459,77078356088885528555733022),(460,113263121064070),(461,778587061872692381014219893250556932161710628118114500616),(465,9334813678910137171998),(470,212945635988693620552458354692),(471,12101519019901194674201),(472,819741999438700567),(474,68009604521225754697244822),(476,8892375605649040023718),(477,23204159849993361071295288384394857272779540340757),(479,7969930299079227113481),(485,135255299989705),(487,13134568225872583925796),(488,9408695262138332397718),(489,15053020595190753755202),(491,923326993851793540),(493,89464347903039054343864345),(494,932334193106534532),(496,519972726879294638992658886025393591558188),(497,986377388634980484),(498,10330573045874991194120),(499,119860593524899),(508,16107380848),(512,140204712763580),(520,69288037739148315056342265448676605958),(521,574473094674898860917516460167),(523,609138438938087854518983508102),(524,500916914047728736808634654312452399169564),(525,124826276857160326758129737),(527,15302074468),(535,15301640216),(541,16107044888),(544,316951037621258201802096492582),(549,11401155247295816867876),(554,18777455066106893564101090817742282790),(558,2629913),(559,17046683672),(568,1144046262788145326),(569,178283313818643190094904737796),(576,28413003779749663752839193),(577,316941969902780275446457303060),(595,8892344074403931488409),(601,77077323039681759478480920),(607,139646432878613),(611,981897982156275784),(617,1265544484197007380),(630,106390194929469434559201311),(634,13134550210374361489413),(648,3726638659792269549588),(659,178283314408939000453610389508),(663,3802449937405923093991075031830139308597116932),(675,15033639008),(677,9408979020254293754028),(679,262472608211071987804453117958),(680,103669263303121875639902228),(685,123157382692885),(686,15435874328),(695,9335097462319430082761),(701,2596366326361586435410575623372820),(702,12215066688),(703,9335137999664683917485),(706,77076068467411268735795221),(708,4685968444011913281567),(722,140204713033950),(728,92917189050440),(733,1148540514217672863),(738,190836766507882710076160609780798903627802273875492884),(744,5132071149981424160061995609325730),(745,8892393620597372166289),(746,2292179711696774792755624393572369),(747,9335165022911514181800),(752,8892393620597372477615),(764,1144046262788087982),(765,76171182117838041390874820),(766,9335097462319832735945),(775,631425893818114619813794660527),(776,1148557008703971487),(777,14462814868921438027822),(789,1540300898059345990),(794,945862058669541000096066052190),(811,15089828501747556081668),(817,9408979012004332454045),(823,2596428234849711229998977534656534),(825,70126147096801536703266948),(834,119988322751631005075972102),(838,1139548159376588957),(840,1032518461159484468185619046453),(846,9335137999111840972962),(853,2821379143184480994498338360671455288979800212),(857,1148557008704356527),(868,140203706269886),(869,138553767559237),(874,125733008043305150622335008),(875,693306871537807974485215879188),(876,1769950938648330244),(879,15237249312708716838931),(881,1823994134176776196),(882,9224412492627606724791),(883,129662016957052695708631120),(884,2064448),(886,3514653),(887,176477790994452),(891,3350793),(892,72846562326914917574697136),(894,316951037510537185169835950112),(896,1085497268072390852),(900,32946918338680239438708780),(906,3514649),(907,3547417),(908,8892402627796626956433),(911,3318043),(912,115457101755155197461012511),(913,11342675996),(914,262470492037476332793191841836),(915,3547421),(916,8117288054694178029629),(918,911162558709727164257830248496),(921,104090518009110260718242611436095561720941713714462976606042619929),(926,3449129),(927,334877896749610535963965019597208064090262),(929,3547433),(932,14499618272979467206722),(933,1819512527466643500),(934,1842030525603495980),(935,15348087433923989241863),(936,14942340130748496445506),(940,160950945671151468505186172948),(943,3547445),(944,76473782498593425310089244),(947,981897982156013608),(953,3547457),(954,76473450326592414232084508),(956,2150183033198643116711202311913476),(957,3318085),(958,38689205305894383684681748),(959,38386641791570352967720980),(962,913631184310907908314039132185),(963,3481929),(964,31435797948637401898582036),(969,1026940575633997924),(972,138548264091780),(975,1144034165945630846),(979,140204713017532),(981,3481957),(985,9408979010906968522934),(987,3514711),(991,1080983771162443888),(993,80273342496854),(998,3514721),(1001,1035908187637710950),(1004,1139548160853319868),(1010,3481959),(1014,16576921702),(1021,2292130184724220264900957787332628),(1025,3481969),(1026,27038962371691805898150786875138827040799370395652),(1030,128453091209504457738747952),(1032,107598382910851808959569961),(1033,126034354072493372836585513),(1034,51177427936563469212387987540404125700),(1035,51177427936563469212387987541813526534),(1036,8560329705973257527462),(1037,1148541615004549255),(1039,9335178533160573698252),(1049,8486403092793753395252),(1054,631425893670432554441829171358),(1072,548888),(1073,8855473082259450224692),(1080,4549852937414294849610095199145540102765690928),(1085,140203907670242),(1092,1144039663100477509),(1099,14905541226988472623148),(1103,76775681939149551442460846),(1116,18777597050402363529304283675741339692),(1122,9335137996365679403184),(1124,9335065929974206136480),(1129,1144014365272825887),(1130,1148550411634589793),(1132,1071984270166999137),(1134,2576145825548291014478687577382980),(1136,1126026915805282482),(1142,69288037739148315056373792295335641094),(1143,13208440776058035019846),(1145,9335137994716076212392),(1147,316939248823444847516824272913),(1160,139105000063069),(1167,812122821762973238486863740936),(1174,13208620918393929523270),(1180,27808540784355812424450056),(1204,21269940112270350741253668589684523040),(1206,229254080528404),(1208,2150190453584585897409895756611588),(1210,1148557009710989502),(1214,111229994015636605253779504),(1216,123314603042287727034376258),(1218,96718788444595699669344288),(1232,792320313167186490822284804117),(1239,1148557008301383839),(1255,5172583969358076896419974768468118),(1259,15385052988466640126029),(1263,12618036870511575359561),(1264,12618036870511172706383),(1265,2892057),(1266,10367493556174091501590),(1267,232759326963731751916120752136),(1270,3383639),(1271,2810185),(1272,9076838540031285583911),(1273,1071984270166614182),(1275,2810137),(1276,28413003779731519931858964),(1277,8523404687681248616600),(1278,140204713017564),(1279,1531274456679915540),(1280,3383679),(1281,1062970470419120180),(1284,140204712886460),(1285,2810197),(1286,316940458597828211881936158740),(1287,2596462900193125787698196449402950),(1289,314470925859569905735188537417),(1290,5172640915508128113312758343737525),(1293,3416405),(1295,1049422282772512792),(1297,11400664334043095466032),(1300,16576921686),(1302,111527465611576750140743753),(1303,1139543212245614780),(1304,139104060145843),(1306,139104999931965),(1307,8302039249149591208095),(1308,13577380161132121882672),(1309,1139548159443640477),(1310,53174109757298990929493247835167391776),(1311,3416373),(1312,1139543210634739869),(1313,1416251145350923398515126279126544741885714453),(1314,7221164273383223972913916424822805),(1315,3246933230887956152340),(1316,32644834507279763912720452),(1318,96718788228420167501348881),(1320,1148522920622260386),(1321,11400664334042961149984),(1322,17114661080),(1323,3514709),(1326,3383655),(1327,626470203840285489743847989396),(1328,128457112667268169830367280),(1329,139104999669853),(1330,89464679944432381115809817),(1332,1139548159779184797),(1333,8302007725051375820960),(1334,72241841099633027699638296),(1335,9335137996364538290345),(1336,7748766872050519959116362566647870),(1337,2596428234244067602451461721817108),(1338,15571149016),(1339,100066027315221),(1341,12147949592),(1342,426008),(1343,1253428),(1345,1567305453124837404),(1348,3449175),(1350,96718788507663686974177311),(1351,3449161),(1353,1148557009711120606),(1355,3813571725788028250200458065588537836364152836),(1356,3023129),(1357,1139514621721690274),(1358,190836766552482839011568706870765952101907666775359556),(1359,98966247776308),(1360,1032518466214329238076111888404),(1361,12618144956902229598278),(1362,31435797966662247714988040),(1365,1139514621251829917),(1366,107598235332395619655786537),(1367,89464348029142593159110694),(1368,89464680070535919931039782),(1370,1531277205525930013),(1373,38689205319405180285067289),(1376,15053020599040051101762),(1377,1085498367650955437),(1379,1148557009711120574),(1380,100067437764742),(1381,1148555905367113890),(1382,3514697),(1383,1144046261780881473),(1384,127008962560166),(1386,1531279404549349396),(1388,1531279404817907785),(1389,98966515687445),(1390,1787965337157812228),(1393,4685909894469454970900),(1397,812119194395110487953636663321),(1398,4503148070659668846165739286274198),(1400,125357748830277),(1401,2292152472179321693110489315483668),(1402,99136086609449551411879961),(1403,1950087779065298969),(1405,1044961022799282245),(1406,1044961022798503973),(1407,812120101089475198925517692953),(1408,1080989261941514281),(1409,14610298737421724516418),(1410,106692426456441132325404720),(1411,21269940112270350741253668589885849632),(1412,15503794329),(1414,9408965512753745215647),(1415,4624835079482595347197479061192745),(1416,11400484171913575432200),(1417,18777455066106893195242785382301466660),(1418,89464680070542517336350758),(1419,3394597243923630047252),(1421,1387137825643986969),(1422,9335097462319832473764),(1423,180875568906260),(1424,102767107193236857987432468),(1425,102767254987942251570331668),(1427,14093889002891697963059),(1428,3246933215492914184200),(1429,154487289839636),(1430,1531277205526126660),(1432,229254349127700),(1433,2064565),(1434,13208332683068834390054),(1436,3481897),(1437,10957762314144546209800),(1438,5571331089806661984276),(1439,9335137994716411764893),(1442,314470321470415540720478142508),(1444,734156016010969188),(1445,11693429340264335627363346564566296547652972740614),(1446,2596428236965737314760591606677542),(1447,124524082295756912652320816),(1448,3800443658183540654100),(1449,9335065929974206242976),(1451,31133566511758589951508521),(1452,9076843046387410083975),(1453,1148553160883462334),(1454,812122821762932697843544432657),(1456,812120101089506725772176728081),(1457,67102393539577835217404049),(1458,111527244178577625526616072),(1459,21270224078383899693974583369707757585),(1460,13208364209916567396390),(1461,31435318265738591692029960),(1462,911162559226249511320073068592),(1463,106390195064580722116984864),(1464,1540282755446284310),(1465,4990064567963310287396450707243142),(1467,12618036868861905264713),(1468,6937118937417401663127364347551766),(1469,77078097884006443725979810),(1470,77078097798411661318832287),(1471,310374907631947240924395466014091417723028),(1473,10330573015638824132627),(1474,38386973837479376276660244),(1475,38689205319407381657157652),(1476,66797874337091978355015700),(1478,62871780364728738858016908),(1481,186931808501780),(1482,100065826619464),(1484,106390195001530327132381216),(1485,983009019246889179402557710361),(1489,10330573020586693566469),(1490,84566322337532109046047869120191948114433694052286470),(1492,13134568226422474448964),(1493,11363649242107861958661),(1497,132506788348004),(1498,9335043396581295685780),(1499,1720445434923409502),(1500,2150175606465433819537749336842244),(1501,1148556456263868446),(1503,812120101089506725772310945817),(1504,7748752017072907259816721550794784),(1506,1531274456746631187),(1508,2109588490735310581555671108583432),(1509,7221164283057729943153543209590852),(1512,9408979023553701355727),(1513,14905446628855839596585),(1515,119860593524822),(1518,2596366326361586435410575623356424),(1519,15975276707141816360965),(1522,1139543212245352635),(1523,89464348038143194538647559),(1524,247610980104290664207699984388),(1525,76473782548131927001776290),(1526,99139185693987378546917384),(1527,9335137996364538290321),(1529,122408425186410819356295234),(1530,1139543210634682525),(1531,2109588490735310590562870363340808),(1533,2596388618048038926244901134958600),(1534,609136625549358428175966994566),(1535,128105319366756),(1536,1135039056150536257),(1537,1135039060378656865),(1538,77078245480486929828659406),(1540,9335178501271581368413),(1541,119310434631777),(1542,9408965512754818834591),(1543,1482838),(1544,3394597259318671998996),(1545,9224480046622755741874),(1546,1144046262788169902),(1548,76473782525560044204097556),(1549,7674638256168252850309),(1551,13208945174268498165798),(1553,8302007724501753921695),(1554,31435797993687144550998036),(1555,1139548160853319900),(1558,8892375604549595537584),(1560,316941969976585270539126571030),(1561,15237474528978331689033),(1562,1384472),(1564,21269940117222110898395189689482346528),(1567,13614192579538177277990),(1568,139102919237789),(1570,871548476862200096563560718367),(1574,129757876101316),(1576,108202919607636519910301769),(1577,130857387728993),(1579,140204712902846),(1580,31435797993684394764959764),(1581,85839452097665674579779604),(1582,1860035030454681622),(1583,2576145825547958968577912887386120),(1585,128105319268424),(1588,1531276106215915540),(1591,72846562344937563495145669),(1592,1531277204183556121),(1593,8302034753247350349977),(1596,8892344075504718184593),(1597,1148555360108077278),(1600,1387144422915194909),(1601,70126147164355531113824388),(1602,1148550410023714975),(1606,1148557008301318303),(1608,16175128792),(1609,15504023768),(1610,9408852906269245431953),(1612,8302034753247350333593),(1613,9408852908468805558429),(1614,8707908163813707849909),(1616,9408965509455546138830),(1617,628946084324734182054233178246),(1619,68010194893607205894095007),(1621,5152358512554121880115829651734681),(1622,911162558709727164256689332265),(1625,1148557009375502524),(1626,257522661737870855768969347113),(1627,9408979020804116619421),(1628,9408924972659309617328),(1631,1148557009710866622),(1632,871548476862218111512295505951),(1633,15975456864322929950752),(1634,11806776498615380090928),(1635,1148557009375502556),(1638,1387207095547764756),(1640,32040297639337375192899590),(1642,121509458256037),(1644,71637415128356456089854150),(1645,1144046262788145329),(1648,72241878047170969931948228),(1651,108202919607636520111628361),(1652,9408924972660920205478),(1653,887308094182588581),(1654,584377824689863841435209760933),(1656,9335079445721964462180),(1657,42041825436217687948007311132933243037),(1659,981897982155882520),(1661,9335178522162974015650),(1662,609139345816947037719718199441),(1663,131957436235919),(1664,89464680084053315413131272),(1666,13134550210374361751588),(1668,84628054184646193696636945),(1669,12618036865563303157782),(1670,1148557009375518910),(1672,8523413685532104114310),(1673,871548476862218111512295497753),(1674,139648580722783),(1675,111225898279992691584786471),(1677,1032535084037082625523725967380),(1680,14093889002892771942487),(1681,68010268423848631332905102),(1682,252563344724350999821138575364),(1683,2576128491667288936085707345477676),(1684,1013429776952729733),(1685,9335178533160036696237),(1686,84628054391829918900232200),(1687,106390194929471083827011616),(1688,2064537),(1689,1008926177124515936),(1691,2150190460839210870385628521054212),(1693,812120101421584155593287475268),(1696,11363649242107862130708),(1698,10201071640),(1699,139104060407987),(1700,1139540462862180517),(1701,1540282755445891094),(1702,28413003779749662276395028),(1703,864795044384989340),(1704,119687567288493311217205314),(1705,262470492037462823644113813510),(1706,247610980067397176060280905734),(1707,911162558709718157057434591273),(1708,89464348029142593159110664),(1709,2150187984958800258232302042628102),(1710,10330573027183293546504),(1711,255042247670882103814695059464),(1715,272378244514577812723161440294),(1716,71335183677961894102401192),(1717,32039854985041848588976134),(1718,28413003779727671439818760),(1719,1013429226996031622),(1722,6752319048186298007582),(1723,2150190453584401461496005454520324),(1725,107598235332395619991330857),(1726,9076622340864583655447),(1727,96718788372538105765691417),(1728,1148555359033942175),(1729,10367534088570737860630),(1730,1328598175166021636),(1731,127008961519655),(1732,871548477969117336475181703241),(1733,1878041181351747609),(1735,2292182188181463838263381710028846),(1737,2596462900193384091659772153749577),(1738,93091014645392451370721300),(1740,9408969981714796634262),(1741,245019256846076880535025400743619979304964),(1742,11363649248705133256724),(1745,1013393487498035224),(1748,144296839210555928168030771995941166981159),(1749,9076820505846399418518),(1750,74357498236005667501957255),(1753,11363487112520941248532),(1754,67798375982450341819159346552366448702),(1756,9335079391288017813534),(1758,1139514621787897884),(1759,9683596966378340657851621644672086837400835375124),(1761,14610298723676822274079),(1765,5132043909859102223147538257412124),(1766,9408979014206577410160),(1770,15436292198),(1775,812120101089538250969568321543),(1776,631425892895669319290288210022),(1778,138553096519884),(1781,631424986976153428354602909855),(1783,810734804546076693),(1785,6896281737547436925804364555321364),(1786,14905446628856040955950),(1787,1008905282778824725),(1789,13134550211474074664996),(1791,1080962876816883733),(1792,98966516727829),(1793,1026919681288339477),(1794,1148541611312218142),(1795,1955489992997716795398),(1799,626473226634503924777362038946),(1801,100066028355605),(1802,54406310894558284142026775),(1805,2150165701131214266715997141704722),(1806,1013431975908999321),(1807,11363649248705133297709),(1808,119860593524918),(1810,71282447736864191190079033402181492757),(1816,8302039248048468779060),(1817,59485184133954047590189051619326484501),(1819,911162559226249511320072618031),(1821,9335183037310225391812),(1824,68010305529033449633153048),(1828,98967389143061),(1833,3023169),(1835,626467786025566776830234755204),(1836,272378244514577836915504635977),(1838,1013431426018943123),(1841,9408979023552426246306),(1842,9335065933273478979741),(1846,8892375604549394178212),(1850,9335065932723052249140),(1851,911162559226249511320072757295),(1852,2150158273491163044391430960373764),(1857,11400484171913575448596),(1858,38386973837479376276856861),(1859,103669226351082535891025988),(1861,1135007722082852996),(1863,2596462900193384091658122886307913),(1864,2150098845719631791801134055735300),(1865,2596428230315353859130941610557457),(1866,74355690216367624021074070),(1871,2064553),(1873,29319698144460634157424660),(1876,254448167070265264233288025384440151053193739195924533),(1880,84628054292730935486087176),(1881,84566322337525303066382146710658085634081669456756742),(1884,15436423270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2566788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22043d681611985 0x7a626484e108fa 0x225c3b785df1019 0x80e36786fd06a2) (w 0x89629d8b531c61 0x15ec10180d30dc5 0x4840f4822502a2 0x1dfc49388a502c6)) (q (w 0x24ac19c885b041e 0x165c252826b123a 0x24a401386cf0206 0x48608888fb0246) (w 0x121406f87e90ae5 0x38da06fc59701a6 0x1ab469388030bb6 0x3c42648c250e26))) (q (q (w 0xbc417580df162e 0x7e4367826b05ce 0x15142cb802702c2 0x1dac4eb8d9a81bf) (w 0x58c06f857b06a2 0x216c1078161124e 0x9ac48e892b0672 0x24a42cb80270d9e)) (q (w 0x220427c88fb0246 0x129428088a51cca 0x7a6492812109ce 0x7a40c0c17b0301) (w 0x12940908501114a 0x8944524121924a 0xb9c101815102b2 0x138449386e30462)))) (q (q (q (w 0x380410780b30182 0x2474495833910b6 0x165c25286cf04d6 0x44447d81231252) (w 0x24a401386cf0206 0x3802059c8fb0246 0x14044528e650302 0x218c09080b309ce)) (q (w 0x3fc49284a50246 0x7449789210126 0x1c3200fc01f11f6 0x324c07b89c71866) (w 0x21cc256816d00ce 0x2522049c517073e 0x145c1cf85a900d6 0x1aa4173827a8167))) (q (q (w 0x27fc23f84c906de 0x1d7c50d87e51b66 0x277c3dc87b10f6a 0x2cc4e38599070e) (w 0x27344bd89db0d26 0x2ce2888027137a 0x3fe0b6806717f5 0x13243da8a610d49)) (q (w 0x1a4c43682e313be 0x12b443588771926 0x40e2218517073e 0x286c1058a6313fd) (w 0x48640487ff0ebe 0x82c26486e70eb9 0x190c2ed87a70d4a 0x270444886930242))))) (q (q (q (q (w 0x6ec13585a10a22 0x48601386d30886 0xda4164800316e5 0x32b43ff8a1b08fe) (w 0x1524629806b0bfe 0xe7c33d81210b52 0x1b4c22185a10a2e 0x277c6ea4121804e)) (q (w 0x36ca0c0c7fd13da 0x132c3dc87090ebe 0xb8c4ef8603099e 0x1b4c07f88610a22) (w 0x22d20f4c0270886 0xc2c199834d02ba 0x1e9c56382e71556 0x1fb44e5889311ce))) (q (q (w 0x19042ed85ff03d2 0x40c09081810c86 0x1b4c13581bb01fe 0x144405985a10886) (w 0xfe46ff40b3804e 0x1646c281c88243 0x201c58a81f11a2e 0x27540d280650e82)) (q (w 0x218405b80cb1382 0x1b4c22185a10186 0x153a0c0c02704d6 0x377c69d85211472) (w 0x204c3c187c70ffe 0x21841b6826305ce 0x1b4c22185a10186 0x2aaa0f4c02704d6)))) (q (q (q (w 0x22cc52f820b8c22 0x148462281510992 0x2b1a112c8e30a52 0x176c2ff87a7198a) (w 0x200c32186410463 0x8943e887cb0ee6 0x2bc0c081e91122 0x1b4c22185a10192)) (q (w 0x19ec2b6802704d6 0x62c4a28ac0844b 0x148423b8ddf1a76 0x20044038a8f0f9a) (w 0x314c03585ff195a 0x145c1cf82250b52 0x110c2d080c310c2 0x2502112c0270da6))) (q (q (w 0x17241dd806b03d2 0x8942d08517073e 0x277c23b8e8683d3 0x91622182e3070e) (w 0x7a42a681031baa 0x1684369826b044a 0x9c05980c30242 0x276c0d489488167)) (q (w 0x5c407c82de8207 0x16a462984ad00d6 0x270444e8d151926 0x146c4ff41218a2e) (w 0x1ffc3b98a1b069e 0x17fc1858cad1012 0x4840d4ca9318ae 0x139c1cf83390a22)))))) (q (q (q (q (q (w 0x110c0dd826b0b42 0x19ec01381030da6 0x6042a6812083d3 0x110c0dd839f0672) (w 0x15b401381030da6 0x17cc5be412183d2 0x354c47589b9116e 0x11e43d381f100b2)) (q (w 0x146c17382a115b2 0x1d0c50d834f0692 0x32b440487ff0ee6 0x17fc311830b0303) (w 0x21840908a9318ae 0x19ec0f480c3016e 0x13cc27484ef09ce 0x9ac36984430b42))) (q (q (w 0x2bca090c0270206 0xe1c22f81e982da 0x6a2112c0271396 0x168427382250cf2) (w 0x9c13586d30886 0xc2c12781808353 0x19e45498c570bfe 0x30c05b8861097e)) (q (w 0x1b4c13581210352 0x13cc08185a10886 0x2cc27384ef09d2 0x82c35440b3804e) (w 0x148462284c91146 0x3aa2081c6931186 0x286c221859b06da 0x4863e48a8f0f8e)))) (q (q (q (w 0x188c3b38aab0d19 0x242c629833f0c42 0x230c48781030242 0x6ec43f86931202) (w 0x40e01386d30886 0x99c30182890e49 0x190c31c82a5045e 0x200c2ed82e71556)) (q (w 0x1ed435286a90ebe 0x132426784cb0f72 0xb8c4ef8595048a 0x230c4878103121a) (w 0x6ec43f86931202 0x40e01386d30886 0x242c31080fd1219 0x1e9c26d85f30ece))) (q (q (w 0x2df45558cfb0802 0x2a4c62b88a3049e 0x21fc08184e709e6 0x1b4c34986790376) (w 0x230c48989170886 0x22ea059c0270166 0x21cc16789af1a9a 0x14444de8c930952)) (q (w 0x207a07ec0270672 0x324c03f410387f6 0x226425484e1030a 0x33ea0c0c0c91bfe) (w 0x315c35986211bc2 0x60407e84e71526 0x23c44ed89b10d26 0x3f633d856d0166))))) (q (q (q (q (w 0x1e7c108862504dd 0x1a5434b85f10be6 0x2aac47c86a90d5a 0x18f20d4c8f909c2) (w 0x17fc2ed838316ca 0x74c1378d6915a2 0x6ee2a485a9040a 0x1c3c0ce8afb1b15)) (q (w 0x16840b080f71792 0x282105c06704d6 0x12442780a1830e 0x18941288431088a) (w 0x9bc1a981bb15a2 0x82c44e81a903a6 0x12a443b82cf00ce 0x270464985a90a92))) (q (q (w 0x16841cf83390a22 0x213a0d4c02704d6 0x204c230878316ba 0x222434a82e70f3e) (w 0x32ac2a08a5f1382 0x13840c2818f1926 0x32443b889d0952 0x26d40d480af0186)) (q (w 0x3f42d080b3073e 0x188c09289408353 0x8964718663040a 0x3bc4f386df1c35) (w 0xe1406b870d162e 0x36e4435815500ce 0x26e44b980270582 0x89444889410a22)))) (q (q (q (w 0x19ca077c5111352 0x66400388e106fa 0x1a3469942258b52 0xcfc11286631556) (w 0x73431186210d26 0x24fa122c5a90a92 0x9961cf825980d6 0x2bf45e442798b52)) (q (w 0x19c06b81591652 0x9ac2d0887910a2 0x14b41698cf684f7 0x9ec10581890a06) (w 0x9e425482cf135e 0x15240e68621048a 0xce40778c930b52 0x1a4c013867b073e))) (q (q (w 0x188c092893e81df 0x237c1318aab060a 0x10c0ab42639352 0x1502021c2c110ae) (w 0x4d4140c4a9030a 0x207c18283fb0086 0x98c27081930d4a 0x49c021c0c30d26)) (q (w 0x12a444742638192 0x324c12282839c02 0xe7c07780c904c6 0x3be0d480fd0166) (w 0x26a44718cf119f5 0x135c26e801084c7 0x10c447887d19f6 0x1a4c13185110192))))))) (q (q (q (q (q (q (w 0x26bc105827a8023 0x99425482cf0312 0x324c33d80270672 0x16a41cf82450a92) (w 0x10c06482828087 0x188c0088c93048a 0x139c5498c570c42 0x19ec07e81a901de)) (q (w 0x2272008c0b3073e 0x132421888770502 0x32d458980c30192 0x270444481a50a22) (w 0x1ab2021c5a1073e 0x3be55586a905b6 0xf9440b82e912e1 0x9ac033815f14ca))) (q (q (w 0x1d7c6d987430e2e 0x286c23f836f0f72 0x3f61c384870f62 0x27544c1802708be) (w 0x11ac2f883568313 0x14f404580910d0e 0x39940bb8327029a 0x357c4a688bf019e)) (q (w 0x27541cf80670682 0x8bc0c484e7040a 0x23e402184e101de 0x444e580b3136a) (w 0x32620d4c02713b6 0x139c0d488770952 0x1384077822f0312 0x2cc4da804311f2)))) (q (q (q (w 0x10e4ed80111396 0x7043878a3f05e5 0x357c3fd80f701b2 0xbbc135806702c2) (w 0x10c44e845f0313 0x444e589d51306 0x10e25f802713b6 0xb042738d4d10e5)) (q (w 0x323445d89491b9a 0x26c44de866309c2 0x7ba0d4c02711e2 0xb9c40b80590386) (w 0x132407786a9045e 0x1d7c50d8db313fe 0x98e3dc87b10e86 0x1e9c2f98a51127d))) (q (q (w 0x2a4c62b824f1556 0xe1c131848709ce 0x25bc46f89ad1356 0x19e434980271352) (w 0x139c6a642658a22 0x3234650886b1166 0x295433183d50952 0x9c2e488e3103e)) (q (w 0x228213dc4e10d26 0x215c4658d4d135e 0x3f445a4283804e 0x3f66a688ab116e) (w 0x21b41c38263090d 0x323407e886110de 0x16841418663045e 0x3f6349802704d6))))) (q (q (q (q (w 0x140c0078365052d 0x326c0c7883d0abe 0x12a4160818514aa 0xbec27086a50cf2) (w 0x98e349833f0326 0x93c1ef800d0cc5 0x139c5498c571942 0x99413d826301fa)) (q (w 0xce40d485a104d6 0x144433c8693073e 0xdbc09c400d804e 0x25b43f28db31902) (w 0x1ee43d887b50ebe 0xf7c2728cfa81fb 0x315c650824f07aa 0x3f424384e71526))) (q (q (w 0x223c4d585a1070e 0x26c44b788df135a 0x4e633c8693004e 0x1c5c45d838510e5) (w 0x25243d689af0582 0x93c67d84c913fe 0x121c2738a9318ae 0x22642cc838701fa)) (q (w 0x23c44e6897b138e 0x6a633c8693004e 0x21b44a18d4d072d 0x32fc06d4265804e) (w 0x121c50589fe81b7 0x99467d83870992 0x33ea13dc6930506 0x27fc46582838992)))) (q (q (q (w 0xe1c24387b11436 0x36c13d82c11baa 0x9ee09c86790d26 0x27b45bb8dd504c9) (w 0x282426489ff0f46 0x9c19c827b1a9e 0x11741a342658272 0xbbc033816101ee)) (q (w 0x25c213dc89310da 0x214417481a301a6 0xd7c64082a5054e 0x31442bc86610b9e) (w 0x1e8c3af8a5d1b66 0xe1c4ff8b510f5a 0x34ac16b8306852f 0x9ea168c6931412))) (q (q (w 0xbbc1a3427b852e 0xb0470e81511106 0x27fc3d6877304f6 0xf5421082d10992) (w 0x315c65085ff0616 0x9ac13284e71526 0x3409c81a90b42 0x19e434980270672)) (q (w 0x315c65f84b2801b 0xcfc2c281398cf2 0x2ddc3d886911c06 0x215c3498193060a) (w 0x139c30741a98186 0x55c43685a10352 0x30c33c86931bfe 0x172452a41578ab6)))))) (q (q (q (q (q (w 0x156c0ab84a904c6 0x34013839f0672 0x10c00680c9024e 0x23f2006c0b30022) (w 0x198c1028623024a 0x1acc14140119186 0x35c2738b1718ae 0x230c0b08e050902)) (q (w 0x2424008887f0d26 0x1202008c0a5004e 0x243c0138e050682 0x4448680a51212) (w 0x4600689170166 0x614270826300fd 0x32442c887f0952 0x242434980110186))) (q (q (w 0xce4059800d122e 0x110c07f400d804e 0x324c43589bd0023 0x355a021c39f095a) (w 0x144420f407f8bb6 0x9ac2c488a6814b 0x3e407d803d1292 0x16a4629806b0bfe)) (q (w 0x1abc1cf83391926 0x144402180a5007b 0x9c27886af159e 0x26dc74789bc8087) (w 0x3fc436406b9602 0x24c2d084431b26 0x1a2c51a409389e2 0x36cc11783e1012a)))) (q (q (q (w 0x132c3af882701de 0x1ee43db84c9099e 0x271c1c389df15c6 0x25627888f1139a) (w 0x2542d08d931ba9 0x13c40358093046a 0x364a049c0270a22 0x226444980958b42)) (q (w 0x2b3c74280430126 0x26a2021c6af004e 0x36cc038409384f2 0x1eb43d4875f1006) (w 0x62409b407184d6 0x13e449f80711be6 0x26ac3008e8f09fa 0x25bc4d685a10126))) (q (q (w 0x1abc56780431362 0x10e0138511001a 0x2b44651804f0769 0x74c2f880938c4a) (w 0x25241ab832704de 0x16a43bf82051176 0x23c44de887301de 0x29627086af004e)) (q (w 0x26c33a80490b0d 0x211415c86870116 0xc9c74981d30a82 0x2aac1ea840507f6) (w 0x1aa440f822b05ce 0x138433d839f0d4a 0x23da059c17711c6 0x108c422814d0616))))) (q (q (q (q (w 0x3e6284853d08ae 0x2aac10885f70d59 0x49e0e98e9481f7 0x1a5c07c879301f6) (w 0x19ec05986710d2a 0x2ce0bb88e309c2 0x1c3c27e84f900e5 0x2cc06780f31ada)) (q (w 0x19c3bf88b31282 0x14444dc897310d6 0x9c36781170a2e 0x74c049826e8167) (w 0x8946958aab064e 0x16a4270833f0d52 0x18940728ca28127 0x74c196826f0572))) (q (q (w 0xb2207cc5a90cf6 0x1e00381951cae 0xc07dc37d0591 0x18942f881378732) (w 0x74c137835715a2 0xb3c00380ef040a 0x29405985a90a92 0x1444006839f0672)) (q (w 0x29602184e1004e 0x12a41608c931281 0x2960218511014a 0x2ce033816117b9) (w 0xbbc13586cf085e 0x27fa0abc891137a 0x1c3c50d896d0736 0xbbc033816101ee)))) (q (q (q (w 0x27344bd889910e6 0x336c01084708313 0x160c4168b1d084e 0x6fc0b4819d15a2) (w 0x299407b81f110f2 0x1abc033877f0416 0x16842a485a90cf6 0x377a010c02704d6)) (q (w 0x67408d856706d2 0xbbc1a482ab0626 0x28e4010886110a2 0x1d0c3af87871006) (w 0x1eb43d487730e2e 0x137429a853313fe 0x55c2a485a90992 0x1b3c13585a10a22))) (q (q (w 0x8601384a90312 0x1d0c56881bf14c9 0x11fc5b587ad0706 0x1cea0cac0670b42) (w 0x7c427e84f900e6 0xda42b3819d0e66 0x82c4438895032a 0x15242d4867b00ce)) (q (w 0x1ce013826b0b42 0x160c2c081d70731 0x1407d419588e2 0x1b940ca83df06ca) (w 0x17cc2f88d4f060e 0x162a486a50d52 0x3ee2f98d491639 0x8442f88a6d04dd)))))))) (q (q (q (q (q (q (q (w 0x1a5434b80fb06ae 0x6240108073000a 0x15242548007059e 0x2940ab8c930b52) (w 0x1abc1cf83390cf6 0x145c0138511001a 0x1c46f940078086 0x1ac010c4fd09f2)) (q (w 0x25cc4de86010d9e 0x9c58089b71372 0x27b45bb406b8a22 0x46c26a875509f2) (w 0x14bc6fa87bb13fe 0xdac1b786e315ba 0x357c5b580d901a6 0x16641c38067045e))) (q (q (w 0x25ec4e3887301de 0x1ac01388f1139a 0x3647594073822e 0x13f40cac4f9014b) (w 0x239c1c38e8f1abe 0x11fa0d4c8d111d6 0x295c2438d570742 0x1d6c3ae89ed1006)) (q (w 0xb9c2ed811b0eaa 0x168401387610d4a 0x306a08dc9c312ee 0x42c42387d31a52) (w 0x7443fd814502d2 0xae40df824b0482 0xc9c08d86710d2a 0x35b445a80cf02ee)))) (q (q (q (w 0x45c28b8e8f02be 0x6a43bf826b09c2 0x168401386cf00ce 0x42e33e822f040a) (w 0x173c51c8a2d1385 0x42c4a1411b8b9a 0x9c36785a11d1e 0x1d3c5d280f28217)) (q (w 0x37cc3d68a1b0e2e 0xd741ad8b6a81e7 0x42c27e84f901e6 0x145c03381a901de) (w 0x1b3c08d84e1022e 0x3ce2d0802704d6 0x21b430080211d1d 0x1b3c08d80f310c2))) (q (q (w 0x9c03985a104d6 0x45c03584e10a22 0x3a3c6ea40218a2e 0x139c4a485a10d9e) (w 0x12a416081850a76 0x8601384e10042 0x224c43682ef0165 0x3640698d6a80d7)) (q (w 0x9c0338dbf16d6 0x24b415c4073870e 0x8443fe82d914ba 0x33ec2ed85f30c76) (w 0x15a2059c6a50d52 0x8442f986ad0446 0x2ce059866d0d2e 0xae431d81bf187d))))) (q (q (q (q (w 0x1aa435686710bb6 0x33c0598d4f065a 0x11fc685867d06d2 0x214c03880fd10ba) (w 0x1cc430885710a2 0x140427e84f90992 0xe1c3008e8f052e 0x9ac367811b00d6)) (q (w 0x9c19c81890b42 0x3484038406b8a22 0x280420d8dd50c02 0x39c43085110f46) (w 0x1c601386cf0b42 0x139c2808c73114d 0x27fc2648dd51d1e 0x25242d086cf00e2))) (q (q (w 0x55c03584a90582 0x10c28b80070042 0x1e00680270a22 0x16846498a431c05) (w 0x37fc6fb84ad10de 0x860618861073e 0xb9c06684091b95 0x198432e82a31c3e)) (q (w 0x209c3ae87db0ab2 0x5c40d2836d00ca 0xf445d8b01137a 0x27344d884f10066) (w 0x30c43080c9015e 0x15b43578027159e 0x10e09e8a128067 0x27b45468e0716e1)))) (q (q (q (w 0x1f443e283890ee6 0x13c40618d89141e 0x377c4f78aa280cb 0x23741e9818b0712) (w 0x19423b84cf0996 0x218402189b900cb 0x1ae13585a10186 0x177c2ee8dc31b69)) (q (w 0x20440c58add1c0e 0x1eac0e2848716e2 0x1ea450d89ed1402 0xdb40d285a10f46) (w 0x2dc06188610196 0x204c1738a4480e3 0x1ac2a340738646 0x1abc0138acf004e))) (q (q (w 0xf412c40338066 0x224201ec39f0b52 0xcc44788990086 0x1c0648021007a) (w 0x343578027159e 0x37dc04a886c8043 0x218403240339bfe 0x9c135811b0186)) (q (w 0xcc1fc85470b42 0x1abc0138acf0042 0x8600380c3001a 0xe9439a8d170391) (w 0x2c540f884870dc6 0x1cec3d887ff038a 0x32c0388ad900e6 0x16840618861016e)))))) (q (q (q (q (q (w 0x69401386cf04d6 0x1ad4320403386da 0x204c3b587ff0692 0x14f452f843105ce) (w 0x139c2808def02ee 0x2bc701836d0066 0x9ac2d080c310de 0x13840138dff0d9e)) (q (w 0x4dc568403d9c02 0x17c413781d30c4a 0x3bc07d8d69059e 0x138401e85a90a92) (w 0xe7c19c8e0110ae 0x1c061800d004e 0x2d8201ec56d0042 0x1184409884b0f06))) (q (q (w 0x297c21887bf05ce 0x6141b68281031e 0x22644de869509c2 0x324c06480af0302) (w 0x10e2548a750b1a 0x1b3c0d2810d0065 0x14ec2738941004e 0x10c44184e1030a)) (q (w 0xb0453a8c930b1a 0x342b6803d0952 0xce01080070192 0x1ff452e8e3318b9) (w 0x5dc29e8431195a 0x3a3c27385011bde 0x1b3c27083870c02 0x37fc700886d0b42)))) (q (q (q (w 0x157201ec0c3004e 0x61429d84e71d1e 0x1b3c25480c309c2 0x252444185a1004e) (w 0x84019803d0582 0x1e00680070192 0x324c29481211215 0x12b4278844302da)) (q (w 0x2404487839f1212 0x412010c8590d9e 0x34c0548b71096e 0x39dc6fa871f0dc6) (w 0x1ab45a585db1756 0x1d7c4f688030e9e 0x1ea450d82e705d2 0x11fc02b87ad0f46))) (q (q (w 0x1dfc367859b06da 0x19c40494033804e 0x242c07782cf01f2 0xce408b84e10066) (w 0x230c48786af073e 0x21643bf88a31202 0x3400389130042 0xdb402b4033804e)) (q (w 0x1c9c62d8146807b 0x27fc3b387ad011a 0x132426b84dd0a5a 0x3e4108404382fe) (w 0x1407d86710d2e 0x162a485a90cf6 0x142648b3d0085 0x20d401e890b1926))))) (q (q (q (q (w 0xbbc0b08e9311fa 0x228c010803310fe 0xe7c19c88590efe 0x2404461890f0d5e) (w 0x3400389130d9e 0x860038085004e 0xb0442c80a51b7d 0x3a3c27e84f911fa)) (q (w 0x24341c385951b26 0x1b3c480890f0042 0x9c00680071226 0x2d3a003c00700f6) (w 0x3621a841b0c0e 0x37d2010c4f103e9 0x8c46ab403384be 0x1ea43b98803195a))) (q (q (w 0xf633c826b0f5a 0x12b2021c54d1641 0x15e28b8c9314fe 0x1324401807f1405) (w 0x168424382e30f6a 0xe7c41986d30886 0x19649981ab1252 0xe7c01e80571641)) (q (w 0x9c36984430b42 0x1ae499802700ca 0x9c48c83851ae9 0x19c70a8d5e80e3) (w 0x29f2039ca7d1252 0x10c3d6871700e2 0x2b4440d839880e3 0x33ec0df85f118ae)))) (q (q (q (w 0x58473a87fb1406 0x73442d86210c46 0x16a42a488810952 0x1c449382451926) (w 0xe7c035892500e6 0x9c497826b118e 0x1c499869311f6 0x31a035c01d003e)) (q (w 0xf642028aab0c46 0x1aa440f888107aa 0x2b6426484d11406 0xe7c01e8057124e) (w 0x19e434985a1118e 0x1b4c22185171266 0xf6013892f00ca 0x81431181251231))) (q (q (w 0x15e4638e010cc6 0x151454e406594fe 0x1944948833161e 0x16841cf854d06da) (w 0x324a032c693125e 0x34b202bc0570952 0x323445280d71b06 0x216c70080670cc6)) (q (w 0x24a453f88c7004e 0x2494032892700ae 0x24cc03580af007a 0x7c00e800711f6) (w 0x1b3c07f8a7c807b 0x24bc22184f1004e 0x15c0758a7c80af 0x15e497891d1256))))))) (q (q (q (q (q (q (w 0x195c21e88971b69 0x6841f286e3090a 0x58c59483af15d6 0x377c367826b00ce) (w 0x50c032c36d0b42 0x1c5c3a18a010f0e 0x10c3d687a30f52 0x10e013891d1256)) (q (w 0x24e2035c4e101dd 0x5842648bc915fa 0x231c19c8881000a 0x16a447d892f04d6) (w 0x19c407c40058a92 0x2294002809300d6 0xb3c42d80670efe 0x10c4938c930952))) (q (q (w 0x231c1cf80270672 0x2494357892f0b42 0x1600388fb00ae 0xd4420c80e91a95) (w 0x2b343b989ed100e 0xebc552878b0f02 0x2f4033826b0b42 0x162c35589188087)) (q (w 0x27c0248cdb0482 0x22c04181410136 0x14f441b8e310a12 0x2aac0218431088a) (w 0xe7c0bb8a5f05ce 0x1abc48e892b118e 0x2bc013892f0d9e 0x249456d84e10a9a)))) (q (q (q (w 0x34b44fb8d4a8087 0x10c452850101ae 0x15c0a1802700ce 0x12405040438cf6) (w 0x2b443128251106e 0x9bc1a98431088a 0x19c03581bb03a6 0x12a4167885b1c02)) (q (w 0x10c49385a91926 0x231c1cf8339000a 0x9c497826b0b42 0x1c47d8057124a) (w 0x19c0528d5e800b 0x24bc2d0891d1256 0x10e1cf88331252 0x14f421887851959))) (q (q (w 0x20dc700817f09c2 0x44442d8b670086 0x139c28084f9114a 0x218c49488331d1e) (w 0x3402b8925000a 0x1684135803d0d9e 0xe7c003892f11f6 0x1600e8027003e)) (q (w 0x101a003c6031171 0xa84402400d8106 0xf651182aa803b 0xd92021c683024d) (w 0xa9202bc0ad0986 0x1dac5008a3f164e 0xb92038c3490ed2 0x1ce14986e500ae))))) (q (q (q (q (w 0x2440478251082d 0x1fe12081f680f7 0xee2042c5b91cd9 0x164c556408f8b5e) (w 0x24e24c8d128123 0x35ea04ac35b17d1 0x125c69d40a58b3e 0x2b643084728153)) (q (w 0x3552059c35d1a49 0x30c70340c786ba 0x3a61ad8778819b 0x2e12077c35d1ab5) (w 0x5bc2ea40f38922 0x3ee2e58d8e81f3 0x1a07ec35d1a6d 0x92c03d40078b9a))) (q (q (w 0x41624a89f880f7 0x359a085c4951a99 0x1654747410d8b26 0x46e24d8d5e8223) (w 0x462090c43518bd 0xd746d441198b1e 0x4de1ad8870824f 0x7209eca390831)) (q (w 0x16446734015802a 0xee01d80c6803b 0x1df2063c36d16ad 0x28e409b41418922) (w 0x50e16a8b86826f 0x5160b080671791 0x2b220a3c2bb0009 0xe4c65c808f0826)))) (q (q (q (w 0x66c195851308a2 0x295443d8c7b095a 0x12e420086930b5a 0x55e3498c7b0d52) (w 0x92412186f919d1 0x12b40cd81571536 0x295430a887b1a1a 0x25240abc2c70b5a)) (q (w 0x606091893a82e3 0x25140a1417182e2 0x1b4c0b68143926e 0x21740c5c0270313) (w 0x1a4c51d84c9127e 0x59c506419b858e 0x9ac369818910a2 0x12e44ba830b127e))) (q (q (w 0x100435484c909ca 0x2a6a0b3c693004e 0x35c45388cb0c22 0x2174173816d0af6) (w 0x24fc0c4c0270da6 0xb1c0cd816782ce 0x604013826b0cf6 0x1efa0b8c94d02e2)) (q (w 0x100435482911826 0x15b45a48a9b0422 0x60643d86930cf6 0x241f3836317f9) (w 0x310419f800b001e 0x304c710419b8a92 0x84420086a90522 0x68634988cb1536)))))) (q (q (q (q (q (w 0x23840cc82dd0421 0x139425c84bb12ea 0x1a4c33d84010d52 0x16a42a481cd0c46) (w 0x62446f8a9a8333 0x188c16381b50332 0x6262d48549039a 0x282420084d7098d)) (q (w 0x62409188d71536 0x188c0c0826b0336 0x253434981cd0c42 0x15342d48549036a) (w 0x23f433d802702e2 0x1a242d6894882e3 0x1eca0c0c67b095a 0x7ec2cf8bd1053a))) (q (q (w 0x232c4a08af11292 0x145c1cf867b0ada 0x606163839f0302 0x132453e818b127d) (w 0x1a4c14c8a691476 0x19ec0b341898302 0x2ca20b3c02704d6 0x7ec033850b0762)) (q (w 0x145c1cf8af110ba 0x6042b6818902ce 0x188c0d04167858e 0x15240da81cd0c42) (w 0x19ec4a681670b52 0x140a388fd02e2 0x1dc41858d7e82cf 0x383c2dd8dea82e3)))) (q (q (q (w 0x1a4c33c85c10602 0x30240a141819196 0x229c0c089490da6 0x1a4c013816d1d46) (w 0x33fc69188388287 0x4ec07b85a500c2 0x1eb445387170a16 0x2c5c23e80cf01ae)) (q (w 0x142c08588a68277 0x4ec2648a1509ce 0xf2c0b08a550b82 0x50c49f801b0096) (w 0xa640138a7d1276 0x51c4a688fd0cf2 0x250200dc00502ce 0x252406386890b6e))) (q (q (w 0x145c0f48c09095a 0x9c0738387073e 0x250426480c68217 0x323458682a919f6) (w 0x229c085893f0a16 0x19e4033811b01ae 0x250c53e88cb0d26 0x6c47e894d0532)) (q (w 0x6e0028167028e 0x18ac294840b0165 0x1c5c54487cd1746 0x13c44148823104e) (w 0x18d46048b868167 0x57c08280d30166 0x217427886d102da 0x16cc09182c7127e))))) (q (q (q (q (w 0x2ce49d80270ada 0x42e1818b89145d 0x1ff402e89ed152d 0x86410a863b1792) (w 0x132c187831305ea 0x2e1c37e8351099e 0x165c13586010202 0x57c08b810b1292)) (q (w 0x24dc0b681a71282 0x251401386d109e2 0x13445c341018532 0x250c0b681011106) (w 0x9c36884f10166 0x3882080c29914fa 0x5dc62081651192 0x802085c30309c2))) (q (q (w 0xdcc1b889ed06aa 0xe0c06980d90f46 0x336458b847d1492 0x1aa435384c90bb6) (w 0x28dc29b413b8a8a 0x1784710414382ca 0x2a6c0a184d70d46 0x1a243328e0f0276)) (q (w 0x24dc14c85c108c6 0x42c44181611196 0x2504013877f114e 0x1d2c17882028277) (w 0x34c18783130dc6 0x1b3c0b081050dfa 0x34c4eb82008287 0xd442bd87690ed6)))) (q (q (q (w 0x7e40a184f901be 0x9ac367860102c6 0x15142c9813b1292 0x251449b82991282) (w 0x229c085888302c2 0x1f6206fc0270efe 0x20e209dc5e5193a 0x20240bf87171a12)) (q (w 0x176c710863b1846 0x1aa435384d709ba 0x1dbc2ed880c8287 0xb9c15683510aca) (w 0x9ac36786010286 0x199c09d89490b2e 0x37c2de83cb0cca 0x229c085888302c2))) (q (q (w 0x3ea06fc0270efe 0x37c53e40fb861e 0x250c080893f0096 0x2ce14c893b0166) (w 0x196c32982470421 0x37e3368451036a 0x1400d81470165 0x40615d88fc8167)) (q (w 0x250a059c0050166 0x277c5d982bb14ea 0x1c3450d89ed15aa 0x13c40b680f70e1e) (w 0x4ee15d893e8217 0xe7c01384ad0216 0xc0c679410b81ce 0x1c5c07b81611106))))))))) (q (q (q (q (q (q (q (q (w 0x2b545b587ad0706 0xe7c4a08af10b3e 0x54a0a1c8cb00ce 0x50c2f2806f055a) (w 0x50e1cf867b0b5a 0x57e1cf8af116d5 0x19b41b489111271 0x220c2b2856b02c2)) (q (w 0x1bc2db8b3f055a 0xe1c2cc815f0bca 0x42c15d81431286 0x42e0338027073e) (w 0x24fc4a484f10021 0x9c15d86af159e 0x1e1c5db80648023 0x121438b87431402))) (q (q (w 0x1eb43d187a906ba 0xdb456a8b2916d6 0x10742c0406580ce 0x388428486250a7a) (w 0x1ac0bb86ad0be2 0x232c1818c4109c2 0x25f42c141438a92 0x1c4c0df85651006)) (q (w 0x51407b87fb033a 0x15240a1888302c2 0x1684033867b0b52 0x65408d414584d6) (w 0x5144a183870222 0x1b3c09080651282 0x251445389490b42 0x42c00882bb126e)))) (q (q (q (w 0x46013877f00ce 0x44032c29914f9 0x1400d80b30202 0x353430888a68023) (w 0x1c8c26486a91556 0x232c0138abb047a 0x18dc295401b8d26 0x286c3b987c71afe)) (q (w 0x33ec264847d0f5a 0x16944ba86230616 0x78c369801b09ce 0x24fc349808902da) (w 0x232c4a2893b10ba 0xb3415f8919129a 0x16d433d856d004e 0x7f41fe825c8037))) (q (q (w 0xb9c32d86a50aa2 0x16ec200845b0bd6 0x1a4c33c88cb0b8a 0x5b42e389450112) (w 0xb3442e8ea3114e 0xf4a059c2bf004e 0x20e4441865700fa 0x2c5c1738aab035a)) (q (w 0x13243d38c1919fa 0x2df467d82770bda 0x139c27784e912ea 0x163c4a48c0d0166) (w 0x1a4c33c88cb126e 0x5b42e389450112 0x217449f8ea3114e 0x1f615f8027059a))))) (q (q (q (q (w 0x139453783df1941 0x1e9c2b58aab076e 0x33ec5be81b10be6 0x8342dd89750666) (w 0x229c344807d1282 0x3a8c33c86930b8e 0x24ec42e893f1286 0xafc48c894d1196)) (q (w 0x6e00d8027059a 0x16c203ec98f0111 0x6e008801b0a2e 0x1f62c685c700f9) (w 0x3dc35b865f002d 0x1f1438b875f1402 0x18dc31985290fa2 0xd40ba826d04ce))) (q (q (w 0x41406c80d30da2 0x5e278802702da 0x1aa435686970d39 0x187c32c40359556) (w 0x1a5471040b388a2 0x46e3548a410217 0x2a5c32f83730465 0x133c0a08551038e)) (q (w 0x41406c86d1047a 0x42a0a2c4f102da 0x5144a08c270ade 0x9c4059811b05ce) (w 0x25240848eb9006a 0x8f444184c9002e 0x13c43688e8502da 0x24ec465893700fa)))) (q (q (q (w 0x5e01389450112 0x13847328165146d 0xf1453583c68213 0x20e403a846502fe) (w 0x584177827304da 0x250410681091106 0x16c33286cf0b1e 0x24fc0258689039e)) (q (w 0x1dfc04488a7002e 0x217448c89451276 0x9c03e82cd057e 0x44162801b0022) (w 0x16442cd829e802f 0x331a00dc0270112 0x120202dcbd103e6 0x25242ca83a30412))) (q (q (w 0x145c00d894100b6 0x2242c68689095a 0x24644a689450cf2 0x6e073839f004e) (w 0x2242e585cf063d 0x30d415f801a80b7 0x3da00dc011002e 0x3882031c16900c6)) (q (w 0x231432c84d70c2e 0x5fc234827f18f2 0x1e427380631072 0x19ec34484ad0a2e) (w 0x24644a18949114e 0x39c1cf82bf0efe 0x9c044859b0b22 0x1d656a87ad0e2e)))))) (q (q (q (q (q (w 0xd40d982710cb5 0x220c4a484c90bca 0x1b440798021047a 0x232c1cf802709e2) (w 0x20e423485d28043 0x2a842f2870f00c6 0x14c40a64079873e 0x2d64027824f031a)) (q (w 0x22c6888ad10b06 0x5fc2a4867b0396 0xc4c133881480fb 0x3dc1a5835100be) (w 0x1ac441816105de 0x1d3c031883900fa 0x286c3b987170ebe 0x250c53a81af0f5a))) (q (q (w 0x1e44a486cf0b2a 0x25044538021127e 0x1dfc49b89191196 0x1abc1cf8339057e) (w 0x8603a80270112 0x8601082bf1289 0x842c685bf00b5 0x35aa010cc35004e)) (q (w 0x8400d405b89f2 0x441628011002e 0x1a9422582aa8023 0x6941a284e105ce) (w 0x353c20040178d26 0x1d6418580db0272 0x5c42882ef02aa 0x21b421d8da304d6)))) (q (q (q (w 0x19e452a81230b82 0x216443b8865034a 0x1254249848f153e 0x123c146401b8672) (w 0x36c6a787b28043 0x1d641858c57197e 0x9ac45382ef02aa 0x5c4a481291106)) (q (w 0x170433c8693034a 0x253448c8b950246 0xb0419c88fd1276 0x124c00d82c10042) (w 0x21dc50f8a54802f 0x318c160828c8037 0x52400b801b0582 0x124424a8493091e))) (q (q (w 0x12440a440178022 0x13d40c14021892a 0x6944108a010646 0x1404390405f8a8a) (w 0x1e624a814880eb 0x39940c78b531c81 0x23ba03ec4e102ee 0x1d541878a5d024e)) (q (w 0x214417782f3007a 0x1d4690885300fa 0x7042ee85df00be 0x9ac08681190386) (w 0x170443986cf0c02 0x21742c9867d0d12 0x21bc0d2812310da 0x123c54f885910ca))))) (q (q (q (q (w 0x8424a88610926 0x2261608b9480fb 0xda42ed8ce10ca5 0x1d6c3d58091079e) (w 0x1dd423182ef0556 0x348407d4091834a 0xbbc204805f007a 0x38840e181c10bbe)) (q (w 0x137408681191106 0x180413584e109ae 0x24421d8cab0d9e 0x23f44a281a50b26) (w 0xb042a686af10c2 0x1a2404486650246 0x123c24884950926 0x1f424a8a7d0022))) (q (q (w 0xf600880170042 0xfa044c1231ba9 0x5ec6118b53146e 0x17c03a88a7007f) (w 0x46408685df0386 0x2514367860104d6 0x17e16081a50876 0x1d634a84d71955)) (q (w 0x2464160805f11f9 0xf42c685c10112 0x124424a8493091e 0x5c010807d0582) (w 0x1f4160893b0022 0xf600880170926 0x17e432820f10d5 0x250203ec2e70325)))) (q (q (q (w 0xfa044c2c10bae 0x1404038403f8266 0x31401f88a711a6 0x1abc21d86cf04d6) (w 0x17c34480890582 0xb0424888fd0672 0x125419c803d00be 0x123c00b80210926)) (q (w 0x17c16089190022 0x124c24a8339007a 0xb0463180110042 0x125419c803d00be) (w 0x24ec00880210926 0x8401e805f0582 0x4424a84930672 0x4424a8d44802f))) (q (q (w 0x84160857c8043 0x125453d4017802e 0x5c16380170022 0x4424a8c34802f) (w 0x2d8c5764011802e 0x6fc51e4017864e 0xf60b080f08043 0x762044ca3f020d)) (q (w 0x16bc047806d0482 0x1dac500808880db 0xaec00f40898ed2 0x1b40044091873e) (w 0x11c1e040c58006 0x27ec047806d008f 0x1b622880c50702 0x1514000868b0535))))))) (q (q (q (q (q (q (w 0x250c56086d10b26 0x25344a288fd1282 0x5b406089370cae 0x11dc5e54001804e) (w 0x164c61887db0992 0x250c27886d11c4a 0x25344a288fd1282 0x23e013816d015e)) (q (w 0x292415785db1461 0x3061b483810062 0x1b4000c001011d 0x2fd46208e210812) (w 0x123c2e082990606 0x17945f280de80db 0x31040368e210fb2 0x170453b830317ea))) (q (q (w 0xe7c025829914fa 0x3ac4a4404b9196 0x24dc4a6894511fa 0x2174247804b00db) (w 0x123c00f809106b2 0x21a2025c39f0022 0xf1a047c4950922 0x17b40de80230062)) (q (w 0x11443ec86a7055e 0x1a2471086650cd6 0x2bc2e08bf51882 0x21740368a770606) (w 0x7c048893f011e 0x23c008839f0096 0x10246488000803f 0x2fd40378c411c42)))) (q (q (q (w 0x1b414c8a770606 0x12b415d808f10ba 0x7c00282bb127e 0xb04000c011011e) (w 0x41638004803f 0x4248893e8003 0x31c4a14001803e 0x32445ff893b1812)) (q (w 0x1a4c2568a550576 0x14c1e0401f8c5e 0x169438b842501ea 0x30430d84510f72) (w 0x15142c98e210916 0xc0c62080d709e6 0x5b445389431c1e 0x55c4658e131282))) (q (q (w 0xaec53e81811812 0x1a4c057801f0b82 0x7e14c8491004e 0xc642b80bd10f9) (w 0x20e419a81731719 0x2c1c07c8cbf0862 0x5b4369826b0b3a 0x21744a089491c42)) (q (w 0x81c110822d0576 0x152c26485db040a 0x310451d87a70802 0x19e419c86930606) (w 0x1b615d8e128097 0x1244013801f0096 0x12b430e8c6e803f 0x1a240188beb0ad6))))) (q (q (q (q (w 0x16dc65b82f9055a 0x19e434985e50fb2 0x229c27382a88063 0x1dc43e680930a4a) (w 0x9ac65f830b069e 0x232c4a48e210da6 0x132419f8c410cf2 0x21740b686931476)) (q (w 0x9c0088e130576 0xc415d8491000a 0x12440028011003e 0x124400282c70002) (w 0x124408080048003 0x1409d80018002 0x16a431081cc803f 0x1e400f40318a92))) (q (q (w 0x89c5bf40018002 0x31043568bb50d2e 0x7e2708a690606 0x1400f81471c25) (w 0xb1c00880af0002 0x50c4a1401f800a 0x53c31d88a70c02 0x1ce43a18a011012)) (q (w 0x1b3c13585a103e2 0x253447e894900ce 0x29f42ed85611276 0x1ab40ce83cb0576) (w 0xc0c5da86650d16 0xa642708a69167e 0x9e01380af00da 0x14f2025c1770a79)))) (q (q (q (w 0x9c008407988ae 0xb1c00f80050002 0x1dc41a3401f800a 0x29a4163806c804f) (w 0x44002801f0d26 0x170408f40058002 0x19f415e868910be 0x4d4432812310da)) (q (w 0x380405b80cb09c2 0x21dc42c886b10b6 0xfc03a8514803f 0x14ec28b893b094e) (w 0xb042708185031e 0x123c24a8493003e 0x24640648882807f 0x222c064892080db))) (q (q (w 0x1b6160806c80eb 0x4008801f007e 0x142498495091e 0x7c41c183be803f) (w 0x9ac22c83ff0642 0x21b439d87e10bfe 0x204c0928873103e 0x94c42f8123034a)) (q (w 0x2194435885b059e 0x1634357885710b2 0x138435282ff14aa 0xd1418282e70d26) (w 0xa043268102807f 0x1a4c27086a5007e 0x1b4700403f94aa 0x400f803f00db)))))) (q (q (q (q (q (w 0x11d42498495091e 0x12540328011000a 0x199417f401f800a 0x1534432805f0796) (w 0x36f401b8948807f 0xb0408b8517129a 0x64c0c2853b09ce 0x23f427083cb0cca)) (q (w 0xfc16084e111e6 0x1b401f82c11276 0x7c0088493092a 0xde002848f0002) (w 0xf2c165826300e9 0xdc35786790036 0x125424780010022 0x7c2a680050926))) (q (q (w 0x6002849500ca 0x42002c6090df9 0x416680011c92 0x1a9a000c001058a) (w 0x185452885ed0afe 0x329a008c6931a1a 0x33b40a9401b889e 0xc8c1b0401f8a92)) (q (w 0x35fa01bc1a5147e 0x3a0c153403f8112 0x36ca02fc28b01a6 0xc4c44b8df514a6) (w 0x5b402f803f0dc6 0xfe02e805509e2 0x1644b80050e95 0x1c2032c0d313f1)))) (q (q (q (w 0x1b8c44b800505d2 0x15402e803f033e 0x5b4278806504d6 0xba41768004807f) (w 0x1b64f280f0800b 0x367415581ad1029 0x16019800480e3 0xb0c03aca3f1a35)) (q (w 0x1a5440f40898b3a 0x32442f2838c811f 0x348404340918a92 0x28fc50087d11b66) (w 0xc4c387870d0e2e 0xfc37e80f7061e 0xfe135816d09e2 0x14a2043c38317d9))) (q (q (w 0x278c0784093960a 0x2be27980d70a52 0x225c1a58033069d 0x1424046814c8067) (w 0x31612182108183 0x58401e8d7d0695 0x3261338896807b 0xf61778ccd0079)) (q (w 0xd42038cdf500e1 0x37d2064c34b0192 0xce01980c903fe 0x3260cb81d30069) (w 0x7c206fc0d902f1 0x2ce43b880e79342 0x9ac07a87130e2a 0x264c2ce898a81d7))))) (q (q (q (q (w 0xc3c5e940f39602 0x5f207ac3510696 0x168407540f9846e 0x1d0c07340eb80ce) (w 0x121429440e78ee6 0x39c3c587d115ea 0x110c0b6826b01d6 0x26a073c5a100ce)) (q (w 0x1b8a015c02b004a 0x169c00f40eb8516 0x954557401f8bca 0x40626980f681f7) (w 0x694081c2ef0176 0x19b464e410782c2 0x17946138a2f11e6 0x187438c41098b6e))) (q (q (w 0x46e12b834e8217 0x46a08fc15d1981 0x34843a8411b8626 0x4a610e8284824f) (w 0x8ea05cc05d0171 0x104077413380ba 0x270a020c4870916 0x184a077c5cd003a)) (q (w 0x7459a87490472 0x2ec01e401d81de 0x2ee1c38afe807b 0x39e24b80e703d1) (w 0x247c6ab855303e1 0x1e1c59c844304d6 0x27c439640ef9006 0x1e0c3ff8aaf0752)))) (q (q (q (w 0x299209ac4430e76 0x1c5459c87710042 0x3162010c26b0e26 0x3c209cc1a50b3e) (w 0xa8a09dc49f0186 0x18fa0a1c1eb1aee 0x449141459ca6 0x5261b68ba8828f)) (q (w 0x1c3c50d8b93006d 0x5360008bd6806f 0x24f20a7c6c108e1 0x1b3408841558002) (w 0x16a42b3415789e2 0x55e24b815682bb 0x320a0afc8d513b9 0x447a41638b6e))) (q (q (w 0x17940a9416591b6 0x59e0618ad482a7 0x5d60b6826b1791 0x17e20b3c4a102cd) (w 0x16a4568858314aa 0x68c6bb41798cf6 0x5f60b48d0882f7 0x161c2c0824d08e1)) (q (w 0x96c02a86848303 0x2abc0f6828b0512 0x35720c1c1a51a82 0x43cc418580ce) (w 0xf8c1eb83dd17ae 0x62e004818982ca 0x17a0b7c16f1499 0x7c202fc0b1034a)))))))) (q (q (q (w 0x89c44f418d9676 0x40a0c7c2050436 0x44ee410382c2 0x6562a488188327) (w 0x4ae09583090261 0x1b8a0aec54902b9 0xfd404a40b18162 0x11ec5e2805500ce)) (q (w 0x295c05c80f7023a 0x2e605e87150dda 0x2ea05ec5ef0621 0x5b404940bb8936) (w 0x51c498411d84d6 0x65e1278210828f 0x49a001c00303b5 0x19044128897086e))) (w 0x1ff43f285dd0bbe 0xc6c2208b69169a 0x151430084f10da2 0x24f))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072663),(1,1035923583082487941),(2,67128610250038445039480342620504760352),(3,279808000370424893023302664236),(4,119860593524869),(5,119860593524871),(6,71334740861516989099909265),(7,119860593524883),(8,77078356138428975969394850),(10,3300654586388159899676609725969095097753706514),(11,4503148070054836992469201363058833),(13,68010194893606655735627935),(14,3992146471252161624255490651304732565120294978),(15,76473450461726243993059496),(16,3133589568652303798743918549065566537516318745),(19,15790705695160042651680),(20,98967322140813),(21,7674732831760427630725),(24,140203236565199),(25,8194885800190729704278517147410464),(26,9335137989765186732189),(27,695798770473852019064627863572),(28,4868293345967529398097962876371080),(29,3689691127350883926025),(30,3568538506168916077203485186423655011390300185),(31,95792573233506213261973907151378990777635961336700948),(32,56826647007791321735491507969566801992),(33,8523220018653901873302),(35,70125372288515545213755527),(36,113263121064073),(37,8302034753246813479069),(40,131404995559591),(43,1728667),(45,2576128491667288945096755628883974),(47,250090487513650519519315304467),(49,84628054328779523714351121),(50,28413003779731519931842579),(52,5354796317494725334120294602817540),(53,9335083949318437355677),(54,232759326963731751916120752148),(55,1139543212245450940),(56,67132261031769992436841700808414363654),(57,75566387139594359240351927),(58,126034501659974902867107860),(60,8302034753246746378385),(61,74357461319985226751139983),(62,1139548159778988093),(63,126455716831369),(66,1085493418036633764),(67,99139259899807235830259720),(68,2596428236965737301222301578371092),(71,9335133490566693347532),(72,76473450461726244798365864),(73,21269940117222110898404196888737087520),(74,30225949719762040749342724),(75,1581142),(80,68009751991577410062631048),(82,13134545706773056495657),(83,108202698242201285311119367),(84,99135754568063921825587268),(85,704576),(86,21761550277852453192908804),(87,2596388616234613303334810356490260),(88,122406174444903459155132420),(89,8892375592454497632431),(90,1384534),(92,8701401335782964436260314304192537),(93,812120101642940573180854870041),(94,8892375591354986004653),(96,68009715161141307633746065),(98,860289795288826018),(99,3800484193329905999913),(100,76473450461721295787974813),(102,238707274468728838),(109,77078356160951372085706926),(110,596758434119231254397359390888),(111,84628054391816724827807751),(112,25994340227052891329839108),(115,21269940085030531056699132992056270873),(116,262473514794756239832910438404),(117,14942159966420623998980),(119,578501293705697753811469420526778917920776),(121,1080989268317118505),(122,8194885800190729672730779431804960),(124,17613609744135224265723279428187897860),(125,89467041267314542250369062),(126,262474421489161483201370275844),(127,21269615559049534883982899673945022484),(128,217895582757038166813528195080),(129,26598766346961997491544072),(130,3468379716618840883220),(131,250090486701993780275893706760),(132,1139543212245614760),(133,9408924972659376513169),(134,33249260523574189116170278),(136,316951037621258197953403347017),(137,8191196642473344655502),(138,544759510679549850211432243333),(140,316946806270231605255845838884),(141,96718788507646093580116000),(142,174243349440283532479727180912535361888281),(143,871548476862218111512295776287),(144,314470925970209835031416348680),(145,15503990985),(146,9408979019151762096290),(147,1416251145350923403468095694129069949070999590),(148,8855301950424768430248),(149,5111711971772587458231506138464396),(150,3449113),(153,84628054238694337497210885),(154,2550256680158014209608337204252505288686636562187528044585),(155,67798092028711659381631302289832058928),(156,30528992903464736673570836),(157,10330613559580409667606),(158,61147084234341282059398067755359272988),(159,2109588495873503591855074194915345),(160,4722803382067117948948),(161,28137207173206269335320608128061972279811473965060),(162,97021019899524099196190768),(163,1474612),(164,13134568226422474448969),(166,139102852333772),(167,8855513638300898812078),(169,1139543212379906212),(170,2072758),(171,4685981958111478079561),(174,127008962543780),(175,9298244507668302512225),(177,72846230258488446756913284),(178,163),(179,1531279403542552601),(181,2576145823432560149663351872585745),(183,96718788372538105631416337),(184,129362109931515561722118169),(186,18777455051247682866147057372718333960),(188,72544072604088378273939622),(189,2150190453584401461496005454520357),(190,84628054292737532555853841),(192,628947897750361596845895565510),(193,3434717673673645988339221014867557638708862996),(194,84628054328772927718367254),(196,9798992004),(197,981897982155833478),(198,2109588490735310581555671108599816),(199,9372031484513433788581),(200,103367843486943064869183567),(201,17046683735),(202,8560329707622524969126),(203,1076465326785659042),(220,810742502202318980),(226,125732122559053364472348679),(234,103064911087296948547690516),(237,1035923583082487942),(244,2292152472179321693123684058996756),(264,102266259734690),(267,33853944744784538091667493),(276,42374031015688258422132834364802130093),(285,84628054238689389224984581),(287,58492968715571784309974352511724281888),(311,8781695141208258961583),(356,626467786025566774630070681732),(368,1108009767241474203),(401,3416421),(402,1148555358832697503),(411,1842008532686258180),(425,8560329707621518287023),(442,11953940561512800755716),(446,112163609419908),(447,125357748953220),(450,84628054391829918900232212),(453,1026913079789002789),(454,596758434008537274207947882664),(460,113263121064070),(470,212945635988693620552458354692),(474,68009604521225754697244822),(485,135255299989705),(487,13134568225872583925796),(488,9408695262138332397718),(489,15053020595190753755202),(493,89464347903039054343864345),(512,140204712763580),(520,69288037739148315056342265448676605958),(554,18777455066106893564101090817742282790),(568,1144046262788145326),(577,316941969902780275446457303060),(630,106390194929469434559201311),(659,178283314408939000453610389508),(679,262472608211071987804453117958),(708,4685968444011913281567),(722,140204713033950),(744,5132071149981424160061995609325730),(764,1144046262788087982),(765,76171182117838041390874820),(766,9335097462319832735945),(789,1540300898059345990),(811,15089828501747556081668),(823,2596428234849711229998977534656534),(868,140203706269886),(869,138553767559237),(874,125733008043305150622335008),(875,693306871537807974485215879188),(876,1769950938648330244),(881,1823994134176776196),(884,2064448),(887,176477790994452),(891,3350793),(894,316951037510537185169835950112),(896,1085497268072390852),(900,32946918338680239438708780),(906,3514649),(907,3547417),(914,262470492037476332793191841836),(916,8117288054694178029629),(926,3449129),(927,334877896749610535963965019597208064090262),(929,3547433),(934,1842030525603495980),(936,14942340130748496445506),(940,160950945671151468505186172948),(943,3547445),(953,3547457),(957,3318085),(963,3481929),(964,31435797948637401898582036),(979,140204713017532),(981,3481957),(987,3514711),(993,80273342496854),(998,3514721),(1004,1139548160853319868),(1010,3481959),(1021,2292130184724220264900957787332628),(1025,3481969),(1033,126034354072493372836585513),(1034,51177427936563469212387987540404125700),(1085,140203907670242),(1099,14905541226988472623148),(1132,1071984270166999137),(1136,1126026915805282482),(1142,69288037739148315056373792295335641094),(1180,27808540784355812424450056),(1204,21269940112270350741253668589684523040),(1208,2150190453584585897409895756611588),(1210,1148557009710989502),(1216,123314603042287727034376258),(1218,96718788444595699669344288),(1239,1148557008301383839),(1255,5172583969358076896419974768468118),(1259,15385052988466640126029),(1263,12618036870511575359561),(1264,12618036870511172706383),(1270,3383639),(1273,1071984270166614182),(1275,2810137),(1277,8523404687681248616600),(1278,140204713017564),(1279,1531274456679915540),(1280,3383679),(1284,140204712886460),(1293,3416405),(1300,16576921686),(1311,3416373),(1312,1139543210634739869),(1315,3246933230887956152340),(1320,1148522920622260386),(1322,17114661080),(1323,3514709),(1326,3383655),(1336,7748766872050519959116362566647870),(1337,2596428234244067602451461721817108),(1345,1567305453124837404),(1351,3449161),(1356,3023129),(1365,1139514621251829917),(1368,89464680070535919931039782),(1370,1531277205525930013),(1376,15053020599040051101762),(1377,1085498367650955437),(1379,1148557009711120574),(1381,1148555905367113890),(1382,3514697),(1384,127008962560166),(1386,1531279404549349396),(1388,1531279404817907785),(1390,1787965337157812228),(1403,1950087779065298969),(1409,14610298737421724516418),(1412,15503794329),(1416,11400484171913575432200),(1418,89464680070542517336350758),(1419,3394597243923630047252),(1421,1387137825643986969),(1422,9335097462319832473764),(1423,180875568906260),(1425,102767254987942251570331668),(1429,154487289839636),(1430,1531277205526126660),(1432,229254349127700),(1433,2064565),(1436,3481897),(1442,314470321470415540720478142508),(1453,1148553160883462334),(1460,13208364209916567396390),(1462,911162559226249511320073068592),(1463,106390195064580722116984864),(1467,12618036868861905264713),(1468,6937118937417401663127364347551766),(1469,77078097884006443725979810),(1473,10330573015638824132627),(1475,38689205319407381657157652),(1476,66797874337091978355015700),(1484,106390195001530327132381216),(1485,983009019246889179402557710361),(1489,10330573020586693566469),(1500,2150175606465433819537749336842244),(1501,1148556456263868446),(1503,812120101089506725772310945817),(1504,7748752017072907259816721550794784),(1506,1531274456746631187),(1508,2109588490735310581555671108583432),(1515,119860593524822),(1519,15975276707141816360965),(1523,89464348038143194538647559),(1527,9335137996364538290321),(1529,122408425186410819356295234),(1531,2109588490735310590562870363340808),(1536,1135039056150536257),(1537,1135039060378656865),(1538,77078245480486929828659406),(1541,119310434631777),(1543,1482838),(1544,3394597259318671998996),(1546,1144046262788169902),(1551,13208945174268498165798),(1558,8892375604549595537584),(1564,21269940117222110898395189689482346528),(1574,129757876101316),(1577,130857387728993),(1588,1531276106215915540),(1592,1531277204183556121),(1600,1387144422915194909),(1602,1148550410023714975),(1608,16175128792),(1609,15504023768),(1610,9408852906269245431953),(1622,911162558709727164256689332265),(1625,1148557009375502524),(1631,1148557009710866622),(1640,32040297639337375192899590),(1642,121509458256037),(1645,1144046262788145329),(1653,887308094182588581),(1664,89464680084053315413131272),(1666,13134550210374361751588),(1669,12618036865563303157782),(1681,68010268423848631332905102),(1684,1013429776952729733),(1685,9335178533160036696237),(1686,84628054391829918900232200),(1687,106390194929471083827011616),(1688,2064537),(1696,11363649242107862130708),(1699,139104060407987),(1704,119687567288493311217205314),(1708,89464348029142593159110664),(1717,32039854985041848588976134),(1719,1013429226996031622),(1723,2150190453584401461496005454520324),(1727,96718788372538105765691417),(1728,1148555359033942175),(1731,127008961519655),(1733,1878041181351747609),(1738,93091014645392451370721300),(1740,9408969981714796634262),(1742,11363649248705133256724),(1749,9076820505846399418518),(1750,74357498236005667501957255),(1753,11363487112520941248532),(1761,14610298723676822274079),(1775,812120101089538250969568321543),(1778,138553096519884),(1786,14905446628856040955950),(1789,13134550211474074664996),(1821,9335183037310225391812),(1836,272378244514577836915504635977),(1838,1013431426018943123),(1841,9408979023552426246306),(1852,2150158273491163044391430960373764),(1861,1135007722082852996),(1864,2150098845719631791801134055735300),(1871,2064553),(1880,84628054292730935486087176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2566788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x65a0ccc4431959 0xb5c32d86590456 0x19e45ad88d8832f 0x6862db86888337) (w 0x30b20a5c10f0295 0x119464a41a788b6 0x5244eb82168353 0x2cb20a4c3231a0a)) (q (w 0x1a6460241ab86d6 0x14a44f68190835b 0x874062419189e2 0x15b400e40c585ae) (w 0x6c2828de4803b 0x34406a8e908037 0x11f41f8809481a3 0xe546d641af88fe))) (q (q (w 0x93c15c41b18d06 0x6ce34181d304de 0x348a050c4610141 0x3da087c10f0a0a) (w 0x34044d140218042 0x19c01041b5920e 0x6ee00088668043 0x26ca0dec001120d)) (q (w 0x276448a89950332 0x1c0466a81528333 0x93c0a741538bca 0x64e3688192829f) (w 0x69a060c17f0181 0x166405d417f8b72 0x61625081848177 0x6aa062c0c5032d)))) (q (q (q (w 0x19942e84197893a 0x5e0b98016834f 0x7a20bcc54902f1 0x9a409f41ab8946) (w 0x2be0ad80ae827f 0x3fa019c6cf0065 0x1b3c00240ff8946 0x476369811c800b)) (q (w 0xfa077c59f01dd 0x167409a403f8da6 0x21d40618930826b 0x4ac1118130838f) (w 0x6c29c412b8052 0x1364282804a8037 0x1a045288b7a8097 0x72e000899a8393))) (q (q (w 0xef2031c49b00c5 0x23641c98625182a 0xdec2b341cd8b66 0x44ce41cf8b56) (w 0x1a60b6806883a3 0x35620ecce9f1229 0x118442641e38b3e 0x7a60a881690a7a)) (q (w 0x291a0f5cc931391 0x51a0f6c1390cc2 0x7d64a581f38576 0x61668589f70309) (w 0x2efc634840d1ad5 0x27b43c3847f16ee 0x1c3c38687131436 0x2ea0fbc3870b32))))) (q (q (q (q (w 0x13f46b540bb963e 0x27fc5bb84b103f3 0x1e0c3c08a1b13da 0x29c4300844c83f7) (w 0x36cc4ff88971506 0x1d7c50d87e5104e 0x1ee43d887b50f6e 0x7f61c38599090e)) (q (w 0x2efc0fe84f903f1 0x34c1c3859903f6 0x2ec1b5818501b2 0x19c44e741f98186) (w 0x7e40fdc9dd1b02 0x258c03181611136 0x1b8c3d087c1057a 0x3dc05d836f0cae))) (q (q (w 0x36406b88bd03ee 0x27240c280cf01a6 0x77428b897f13a2 0x123c0ec80671296) (w 0x34c443a80c3134a 0x379426f81e880c7 0x22f42858d810d32 0x252c698887502b2)) (q (w 0x67450d8b2283d3 0x7de07b8bc90e1e 0x7dc0b081e91135 0x27644b185a104d6) (w 0x252c43d8031057a 0x34c443a81d900ce 0x37920f4c5490b52 0x160c0878cdb0142)))) (q (q (q (w 0x1240eb804d009e 0x252c33e81811ade 0x18c0f485490b52 0x34c443a81f50186) (w 0x372026c995091e 0x11a40258de50bce 0xa640ec81dd009a 0x7d403185490b52)) (q (w 0xadc00b404b932a 0x19f430b8ac30b06 0xdf2026c4570a12 0x23402685fb0056) (w 0x22f402583d508ae 0x5840ac884d1136 0x34c443a88f502d2 0x18c2a485a91296))) (q (q (w 0x12e0a8899503ea 0x452026c2bd12c5 0xb840bb88e1098a 0xb4097812b00ae) (w 0x6e4143889b05ce 0x89c15381030556 0x574626819d0052 0x11fc4ff83690992)) (q (w 0x3dc3878a3f1436 0x152437483390096 0x252c33e81dd00c6 0x123c0ec899500ce) (w 0x21d40618299134a 0x7b2025c1f51a62 0x12c4df86cb034a 0x76424781f50186)))))) (q (q (q (q (q (w 0x12e4ca8d3110ea 0x4e43d6866115ed 0x128406181a502ce 0x26544a581f3009f) (w 0x26fc698887503b2 0x18e3a181e280af 0x16a40d981d702f1 0x43e15d81c681bb)) (q (w 0x4f42d48b771391 0x8433a89ff03ee 0x9ac2d0867d12fe 0x1c344f6870f1436) (w 0x128407b87131006 0x36646c0402180ce 0x6fc01086cf13ba 0x12840ec826b0ff6))) (q (q (w 0x43c4d28875132a 0x252c02b8517009a 0x324c0fd40219a62 0x1340ec81dd0d9e) (w 0x4564a5804b00ae 0x2ec06980d900b5 0x168409081850222 0xed202dc0670942)) (q (w 0xd4c03d80490142 0xac40bc8ad10182 0x16c4e485a90566 0xa3c4988d8113ba) (w 0x7644e886710cea 0x269431789950cfa 0x840b4884d021e 0x12c02b804d022e)))) (q (q (q (w 0x45469888751296 0x3041cc81808093 0x6cc06e8179056a 0x1ee33e85a90a92) (w 0x1ec4e4805b03e5 0x26540ec89d113ba 0x213408789a50c5e 0x13408b802102d2)) (q (w 0x21d44a5804b00ae 0x8602481151a62 0x1240108c93139d 0x12c4a581d903ba) (w 0x67c0bd402180ae 0x24c44e48a3f1902 0x3dc15d8c930e1e 0x226c0b08bc90ff6))) (q (q (w 0x1684033897f13a2 0x2722024c4a104d6 0x1c344f68c931a16 0x8445e80d71a5a) (w 0x764033810f0092 0x252c0258057009a 0x34c443a89950942 0x6140f54021934a)) (q (w 0x8406782bb1262 0x21d40ec84a1134a 0x12c02b89951a62 0x6844ec40219296) (w 0x19f402580570042 0x170434440219296 0x12944a5867d13b2 0x12541c240498042))))) (q (q (q (q (w 0x15e3c48a468097 0x11f41a1813d090d 0x286c4f688090556 0x1cec39c8743147e) (w 0xe0c08381f11792 0xda41e383bd00a6 0x16740d2849500ae 0x3400d405b84d6)) (q (w 0x1d423e85db0992 0x15c1b484a51436 0x764024859d034a 0x2de2006c02108ca) (w 0x1ec40f8805301da 0x226c45e800d0e76 0xda40a8816102b2 0x2134232826b00ae))) (q (q (w 0x12540d2859d027e 0x34c443a84a50092 0x22f2006c02103b2 0xcc02589dd0352) (w 0x21d44e8876b0e1e 0x12401084a51a62 0x35dc302810c8037 0x6c51f8d9d00e2)) (q (w 0xdcc4e8828b0dc6 0x16c2d989c900ae 0x129409f884d08ca 0x154010897f0a2e) (w 0x1674135800d1792 0x21d424a81a50092 0x6a02dc1d91a62 0x17c3718b1b147e)))) (q (q (q (w 0x345e4805500b6 0x25fc135813f109a 0x21d424a805706e6 0x1242ce81a51a62) (w 0x26944a5804d03b2 0x6e2cb8b6c801b 0x19f400683cb137d 0x252c0f980211296)) (q (w 0x3469881c6801b 0x1b1a006c94b0576 0x8627384f31776 0x1741b98b2b0475) (w 0x1c5c3e881908093 0x1f4411f405b8e1a 0x24c203dc4f10f72 0x6bc29382bb1a82))) (q (q (w 0x2f0432f847f0032 0x1e8c31587b7104e 0x64420584390866 0x1d7c278897f0a52) (w 0x350448a401980f6 0xec15d82bf1262 0x105435b865f08fe 0x286c4f68a010c56)) (q (w 0x1d7c00c87c70f8a 0x25200cc4f100f6 0x4ec06f8ba301a6 0x1db450d812d08fe) (w 0x1b5201dc4910ed6 0x195c0d789811436 0x4ec06f8ba301a6 0x17ea03dc1410922))))))) (q (q (q (q (q (q (w 0x11fc1b48c4d0bea 0x84403d870f1436 0xec4c282e700e6 0x15342488b87099e) (w 0x18fa03dc16d0a92 0x11f45cc87090a32 0x286c40187d11b66 0x1c3c3898717147e)) (q (w 0x1f1c5cc40a184d6 0x195c0d783d31436 0x4ec06f8ba301a6 0x50403d84ef0142) (w 0x24c40e3887502da 0x252c15d83310582 0x274419289631806 0x245424888f512fe))) (q (q (w 0x276431185ff0a9a 0x344d98c530c2a 0x17d41bb8c4c8143 0x23d456586991bca) (w 0x71c03d40bb8062 0x25fc4e88931059e 0x21d44ec891511ea 0x344d98c010672)) (q (w 0x18540a784e71666 0x265405d80a11612 0x344d98c530c46 0x5c2050c6e90062) (w 0x71c09d807b0e2a 0x9ac4a582bb1262 0x35c0ad86e91802 0x23d44bf89d110ea)))) (q (q (q (w 0x265405d861513b2 0x26cc2798c530c46 0x28445e8b09001a 0x18544ec85a1132a) (w 0x245400689b318a6 0x8a4528407b8b1a 0x18540cd894b0c2a 0x167c4ec89951922)) (q (w 0x23d403d89bf0b3a 0x163448a800d1366 0x19b42f4838c80f7 0x139c01080bb8392) (w 0x19e400689b311ea 0x19e405d86c68043 0x6e400183d08177 0x194c10d82470cea))) (q (q (w 0x21422d817f071a 0x2ec2868de50bce 0x35c45e8331190a 0x5b40108105019e) (w 0x71c4a582bd12c6 0x295425588751666 0x16644ec89bf132a 0x1ec4e485970b26)) (q (w 0x245400689b311ea 0x3f431540038b1a 0x124438787b11746 0x1c9402d8ba28043) (w 0x23b46d981af05d2 0x46c0108a3f1436 0x19426780d90076 0x5b45c38141020a))))) (q (q (q (q (w 0x8627884910da2 0x25fc4e88931038e 0xee43a800d1366 0xb0415e89630576) (w 0x277448a85930b32 0x2f7c3d6407b8006 0x5b4082847f0cae 0xb043f78875038e)) (q (w 0x26cc248897f0b46 0x2caa042c2bb001a 0x19c07f80f7074e 0x4c0b140bb82da) (w 0x2ec0428369012a 0x1944ec84cf01b2 0x5b401f8b87020a 0x24c41608875038e))) (q (q (w 0x314c2a482bb0bfe 0x12444bf89d1137e 0x1ec4e484f1122a 0xc4ee86d11296) (w 0x3da01fc00d1366 0x1244032805b0032 0x26cc278810501b2 0x2f7c3dc4019801a)) (q (w 0x641e980410cae 0x2e1c0a08105099e 0x12444bf89d102da 0x344d986d109e2) (w 0x16e16088748083 0xb0408740658082 0xc4ee891500ca 0x245401f859f00f6)))) (q (q (q (w 0xe4a5804d1296 0xfe56c854f15a9 0x26cc27384f102bd 0x132c0a4404d801a) (w 0x396406387b10c1a 0x27244df854513be 0x12444bf85ad0b6e 0x13c43178003122a)) (q (w 0x66a03dc00d1366 0x2b0c39f40858c2a 0x19c434d8de508b6 0x23d436486c50a1a) (w 0x1b1a04ac331190a 0x76a05dc6990a1a 0x2f2023c051008e 0xae4149821104fa))) (q (q (w 0x4fc1b4884d008e 0x245447a81a500ae 0x11c6d540c188b6 0x26fc2f383770ac6) (w 0x2ec6f2845b0182 0x321404280950c3a 0x2162e0867d0662 0x133c02480191771)) (q (w 0x64c0328b870042 0x35c45e808513ba 0x71c0b68105019e 0x12444bf89d110ea) (w 0x252c001800d1366 0x245437481f50532 0x864a582c1073e 0x2c5c1bc84c9080d)))))) (q (q (q (q (q (w 0x17bc0678e8b043e 0x5b4042845b017a 0x21d40e38c851bca 0xb0419881c90176) (w 0x13cc27888bd13ba 0x23d42e0802109ce 0xc00689b30922 0x7d414c894b0cfa)) (q (w 0x1344e440218dd2 0x71c0b68185020a 0x344d9849110ea 0x245437481f50532) (w 0x35aa024c021132a 0x27740c980190996 0x29540cb847f13fe 0x34c06c870f1436))) (q (q (w 0x1240b6806701ee 0x34c443a84ad038e 0x344d9849113a2 0x1ba40fa82991296) (w 0x660108995122a 0x27b452e89e10039 0x31c3ea84cb099e 0x1ec4e489bf014a)) (q (w 0x265400c85ad0b6e 0x25fc31781f50042 0x245400689b30922 0x164031878a8033) (w 0x150c682401d9bbe 0x1ea450d87ab026a 0x662010c36d034a 0x201c5588df50472)))) (q (q (q (w 0x1e0c56687431026 0x8401f80a90f16 0x32c05b801d0dc6 0xe7c1b685c900ae) (w 0xc248897f13a2 0xce4601894b0cfa 0x2764135800d1366 0x26fc0d286e90032)) (q (w 0x5bc056401d922a 0x7140f88021802a 0x1f7419187730e86 0x37ec06180cb016e) (w 0xfe0d2849100ae 0x8606180b70041 0x4dc37a80690281 0x29ca024c3370db2))) (q (q (w 0x1d4437b8df500d2 0x295c23e84cb1582 0x12414582a70eba 0x7c44f081c10042) (w 0x1cec3d887ff1562 0xdc40d284910ed6 0x86135803f06e6 0x35dc26580070219)) (q (w 0x28fc6a0847d0512 0xc8c1e785df1436 0x540a14007834a 0x122c08f80cc802b) (w 0x1ce43a089ed0f9a 0x11dc56e8d51002a 0xf3c2ef8007016e 0x12440108a3f0646))))) (q (q (q (q (w 0xfc1b98371034a 0xe3c22a400784d6 0x27242a280070386 0x26fc00e89950b66) (w 0x300c001897f13a2 0x9ac00689b30672 0x2454374801913b2 0x39c6988874802b)) (q (w 0x16f44e48995070e 0x276448a80150b52 0x1ba419c80191806 0x252c0f9800d1366) (w 0x1534160803a802b 0x252c37482bb122a 0x276400689b302ae 0x70c093401d8032))) (q (q (w 0x55c00e89bf000e 0x300c001897f13a2 0x24544ec826b1366 0x1ba419c82bb1262) (w 0x764a5800d0032 0xaec43a81c70081 0x7448a86e91296 0x3fa00ec94b0582)) (q (w 0x110c1608875038e 0x252c27882bb003a 0x344d983391806 0x1ba448a801913b2) (w 0x27240ca89be803b 0xe0c1c381bf01de 0x3dc0d587fb0e26 0xce4601894b0922)))) (q (q (q (w 0x5400c89d904d6 0x344d986e902da 0x21d4087891500ce 0x864a582c11296) (w 0x69400380551791 0x1e0b6826b0922 0x70c06c805517ed 0x27845cc80e88077)) (q (w 0x286c4f687d108fe 0x68c387870d0e2e 0x504248817501ee 0x2e6473c403f82da) (w 0x1f1c09d89e10083 0x1e8c50d871713da 0x3a2024c4910f5a 0x6bc26780d30cde))) (q (q (w 0x174024847f08fa 0x504003803b007e 0x34c443a81c702da 0x12444bf89d11392) (w 0x26cc19c8c030006 0x644ec826b001a 0x1ba40fa82990042 0x1b8c0384007922a)) (q (w 0x1b43af89bf01a6 0x105430587d10142 0x2bc08e8529117a 0x25fc4e884ef086e) (w 0x300c4ec80030922 0x277400a83390032 0x5b40038021003a 0x30c00689b30dd2)))))))) (q (q (q (q (q (q (q (w 0x245402e805503ea 0xf4c02f8336803b 0xfcc4b4403b81d2 0x504248803b099e) (w 0x10409d403b8186 0x1eb450d87170f8e 0x17400e803b08fe 0x12444bf89d100aa)) (q (w 0x844ec826b0006 0x300c0618141122a 0x1ba40b683390032 0x760fa800d1366) (w 0x6944df854903ed 0x5b4061801d02ea 0xc00689b30922 0x5400c89d904d6))) (q (q (w 0x1c48a86e903ea 0xe74f894b00b6 0x303c4914007934a 0x370a00ec04f002b) (w 0x7042ba40219736 0x21c0ae403b8c0a 0xf6c0df819d15a2 0x19c547873d03de)) (q (w 0x314c2ff8cad1002 0xfe2d0826b0886 0x6b2020c9f30571 0x13745eb404987be) (w 0x141c5eb404d89ae 0x400140578a06 0x1a02cc9a30007 0x44d9405b8376)))) (q (q (q (w 0x3504208405f9332 0x2e6c5818bc10cbe 0x13b427b8d2f1706 0x18e0ad80f101aa) (w 0x422032c1551295 0x5141a8406982a6 0x258c00080aa80db 0x1ee03282bd00e3)) (q (w 0x21600086d31345 0x214034c09100d1 0x2772042c2bf0576 0x1b440428c0110f6) (w 0x1ee032854900f6 0x21608d8df501e9 0x21e4468173115d 0x238201fc4a3007d))) (q (q (w 0x6e204ac69908de 0x31340ae85f5057e 0xc404a800f06ee 0x2232007c2950576) (w 0x26445782ef02e6 0xd4c128858900da 0x269c0e6843108da 0x29541e383c30bf2)) (q (w 0x17fc28b82bb028e 0x152400385fd11b2 0xc62d48c4d0bb6 0x111c0be8a990c7d) (w 0x84457409584d6 0x1dcc38b81731afe 0xbbc1768809111a 0x9ac4b5806d0c7e))))) (q (q (q (q (w 0x127c04a884102da 0x2e6c04340218186 0x1dcc38b875f007a 0x1eb423f403d92d6) (w 0x10dc0748b03007a 0x12bc01c8021087e 0x27ec02883b30012 0x4c1cf83390a2e)) (q (w 0x254420816d12d6 0x262ff80c3093e 0x1a5c19482e700e5 0x114c108847100da) (w 0x161c1e081d30862 0xc404a88410012 0x9ac0b680c3093e 0x8c2ed81bd0376))) (q (q (w 0x73c6268029036e 0x17fc2a6867b06f6 0x17f4000816511b2 0x51c2a480070b52) (w 0x40c44640098576 0x27404f805302e6 0x120c1fb87088027 0x5ac223809509d6)) (q (w 0xa410d80131082 0x8441098b1d033a 0x1024215842d0226 0x38c0218471182a) (w 0x30c24f8589115e 0x25ac4d3826b02da 0x15242a681bd0376 0x51c00081650bfe)))) (q (q (q (w 0xda400782950576 0xaec00482c90312 0x16a40d8800711b2 0x261a004c2bf0a92) (w 0xafc0de81bb007e 0x268c00380010012 0x1ec0038001133e 0x2603282c100ca)) (q (w 0x1c00482bf00d1 0x1ba004c0650576 0x3e15d82bf003e 0x192004c00900e1) (w 0x26ca004c009057a 0x361c1d54013801a 0x362c39d8783036a 0x268c48385a100ce))) (q (q (w 0x860048012803f 0x8e25480011331 0x7e4c38369003d 0x28fc27087290555) (w 0x40c39d8151111a 0xa401681f11792 0x7c0ae82c9033a 0x261c06180670b42)) (q (w 0x219c4cc826b094a 0x44aa89a3120e 0x324c24780210046 0xaec0a385a90a92) (w 0x7e0328009057a 0x4c15d8091001d 0xafc0048065003e 0x2fcc019400980ca)))))) (q (q (q (q (q (w 0xafc0aa8e9e801f 0x7e23085408027 0x261a010c4e10d59 0x40a38023809e) (w 0x6f4000899b0246 0xb0400980090376 0x2232014c00d00ca 0xaec014402d8002)) (q (w 0x6ea018c0650053 0x8e0e581bd0046 0xce4ac804f12a5 0x14a201cc0010045) (w 0x3bc0c684850f96 0x1264221806701ce 0x26fc4d28995034a 0xe40b6826b0da6))) (q (q (w 0x1640098033028e 0xaec0a382bd0582 0x16c00480f300ca 0x2452019c0650582) (w 0xcc01cc9070002 0x4c01c40338026 0xaec0618146807b 0x25ac000897e807f)) (q (w 0x38403189a68087 0x35042ed828b0f4e 0x1dac5008a3f00ea 0x13e2ce899f0ed2) (w 0x1d6c59c8cd11629 0x344070828b054e 0x9ac078804f069e 0xba417389a5133e)))) (q (q (q (w 0x5b43698a7305da 0x16740ba805500ba 0xd3c14580f8809f 0x2ce43b88d410306) (w 0x1c3c3898715147e 0x174539859d04d6 0x3441d6405180aa 0x1dcc3af834f1a82)) (q (w 0x144078804f0fa2 0x9ac0ba805d00aa 0x29cc176859d133e 0x266c24f816d0da6) (w 0x10c01f80030716 0x16400980090ada 0xe7c03282bb028e 0xaf4038803d0066))) (q (q (w 0x194160805b00ca 0xf65888d408067 0xc6018803300bd 0x26640ee80010031) (w 0xafc48440198062 0x3200cc93f0032 0x64014801902aa 0xb046488c0b0033)) (q (w 0x2b02014c0650062 0x11f408d8bc10e9a 0x28043b887d11b66 0x1c5438b8a3f1436) (w 0x197c144870f0e1a 0x5b4061803d01ee 0x3ac6a040338da2 0xf63b8875d010a))))) (q (q (q (q (w 0x31406486190081 0x1344354802d1556 0x4ec067847d0992 0x69c01e871514ae) (w 0x184420846717de 0x1b44019805d00aa 0x30c0b68011134e 0x267c4cd896b0156)) (q (w 0x40dd81bd11b6 0x2433d8029000e 0x16b415d81470032 0xb04648848f0026) (w 0x2552003c0650062 0x5346f240098002 0x1364005818a8023 0x266a005c4df1cba))) (q (q (w 0x61c00f4013803a 0x7600989868033 0x100435484b90021 0x17c402b401f8d26) (w 0xa646d89fd1cc6 0xc626d84e30021 0x3600682bf02a9 0x234094800b0261)) (q (w 0x9401580a30116 0x2e0408173005e 0x122012c3d9011d 0xae00386790a06) (w 0x33aa017c299059d 0xdcc23f40338532 0x39407187c2807b 0x16dc71d87d8807f)))) (q (q (q (w 0x10e3b9800e8083 0x1c544d1804b1175 0x36543ac875d04d6 0x1261778161034a) (w 0x9ac016807d0eb1 0x22bc4d1804902b2 0x1a4c0d280010186 0xaaa000c00d037a)) (q (w 0xf3c3ee875f0186 0x13740e889fd0bb6 0x32fc00f801105ce 0x694000830b12ea) (w 0x360400481bd0396 0xf2c00382bd03e6 0x1a4c33c800d0056 0x26160893c8003))) (q (q (w 0xbbc44680211349 0xec40a400d85ce 0xa940cf81a30cc2 0x11415c401f8556) (w 0xae52886c48043 0xb60ef8d77054d 0x1e201dc0cb0079 0x188406d403d8a12)) (q (w 0x4943408a510c4e 0x4cc3718084808b 0x7c4b880a68093 0x1984144828b0346) (w 0x7e2cc82a50556 0x16dc2b2866d0d4d 0x1c3c758404b8bca 0x13242708b31111a))))))) (q (q (q (q (q (q (w 0x8c4c3810900ce 0x1a2424784a50186 0x19f4004886703e6 0xaf44aa82bf0072) (w 0x170400e404f927a 0xafc01c804f0b6e 0x760048867127a 0x16dc2e080230029)) (q (w 0x219a027c00903ba 0x4e2a680090026 0x14600480c310cd 0x14e344867d005d) (w 0x1a5413a80b317ad 0x290446d86a9006a 0xb407d865a806b 0x7543a1875f0bb6))) (q (q (w 0xd4264847d0f5a 0x3dc0be884108ce 0x164c247896b133e 0x1444c38007133a) (w 0xce40ee804f00a6 0xbb4177888d0026 0x24433816d05ce 0x14401b801d1332)) (q (w 0x123c003899d0b26 0xce40ee804f00a6 0x63c01940138012 0x1c659804b0082) (w 0x1c3c50d803a805b 0xb44cd80130266 0x744cc816d05ce 0x13c029848f10ce)))) (q (q (q (w 0x4e004833903ba 0xce05f805d0201 0xce4029848f1821 0xb41c580130012) (w 0x132406181dd009e 0xaaa01ac00910ce 0x1d7c0428be70162 0x155c3ee87730e86)) (q (w 0x1ab44d385db0da2 0x164c01980351412 0xb44cd838b0a8a 0x1c4ce896b133e) (w 0x219c00e899902da 0x7740278053091e 0xb600980090672 0x291c5a28b6906e9))) (q (q (w 0x79c0f0877b099e 0xa2c5e2830f04c2 0xd2c1a8808516de 0x15401986d10092) (w 0x1d5452e810100ce 0x28fc3b587cd14ae 0x5b4155875d0e2a 0xae41b480468067)) (q (w 0x844446829318e2 0x42c563802f1556 0x2fbc01989a71452 0x3c423380cf018a) (w 0x1c5452b8841130e 0x4043ae806100ce 0x236c4b5899f0556 0x26640b68007133a))))) (q (q (q (q (w 0x14c2478867003a 0x2419c81dd009e 0x4e028802d0026 0x7940ef8c1f0ca5) (w 0x2cc449c83b70fc2 0x13241b48543095a 0x1794084856b0aca 0x144009819d0716)) (q (w 0x1c4ce8053091e 0x744cc816d0672 0x13c004886703ba 0x2d401c4013802a) (w 0x2022009c0ab0026 0x9ac65680930086 0x67c01940158da6 0x1d4437e8897000a))) (q (q (w 0x132c00a84370a32 0x1b4c1358597099e 0x16061860102da 0x30c5c386ef001d) (w 0x30e421f816d0da6 0x9ac2cb896b133e 0x219c0b686d30072 0x180404b89550012)) (q (w 0x1c4ce80131346 0xe44b5899f000a 0x25c4aa800910ce 0x1c4ce80131346) (w 0x160048867093e 0x3e004849f10cd 0x22345048cbf0061 0xd3c55a82e70616)))) (q (q (q (w 0x1ffc3b98a1b130a 0x1b4c01c826b1012 0x219c0b680131346 0x3c04b89550012) (w 0x13243778984802b 0x763d389fd05ce 0x17dc69584e71711 0x18ec2ff802b0b4a)) (q (w 0x30c00a801d0bb6 0x144d38693001e 0x236c369816d03e6 0x9ac003899d0b2e) (w 0x25c4aa80131346 0x19f401c800910ce 0x1342f98044800b 0x8c2508029003a))) (q (q (w 0x268c46d8001130e 0xe404b89550026 0x30c00289990cfa 0x1b5a007c00910ce) (w 0x20244cd87170796 0x24433801b0112 0x56003899d0c02 0xf2c6d9801f130d)) (q (w 0x1dac4cd8a5d147e 0x267c4c28a730ed2 0x30c003899d12d6 0x261a00dc00910ce) (w 0x544cd84a10796 0x6c00685db0112 0x30c00789a70c02 0x268c1358007133a)))))) (q (q (q (q (w 0x219c04b89550026 0x266433e80390012 0x4011400d800a 0x2664009800910ce) (w 0x9a000c1f3000a 0x128417780b90616 0x1344c3888d197e 0xa41e584c909c2)) (q (w 0x1b3c4d380010a9a 0x4c4d1826b001a 0x24433809712aa 0x144cc867d0072) (w 0x34a401f400183e6 0x236c29e80170296 0x36196808b040a 0x2c03f802100ed))) (q (q (w 0x351c203809b013e 0x442f8808308c2 0x22c196800d0a0a 0x1c46d83cb00d6) (w 0x138401e867d0026 0x5644578161111a 0x2443381691082 0x40a8809712aa)) (q (w 0xdfa006c0051332 0x176c20384a50016 0x464041801908c2 0x266c1c580250022) (w 0x1804367803d001a 0x22bc27089af134e 0x5840ac8841111a 0x7cc000815102d2)))) (q (w 0x1c4ce80051332 0x2554135800910ce 0x4c4d18039012e 0xc4d280b5127a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h27 h41 h42 h58 h59 h62 h92 h107 h122 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3828,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1057 21),(R u101 Z1939 101),Z2811⟩,⟨⟨Z284,Z3944,Z284,Z284⟩,Z1228,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u121 Z3038 121)⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1544,Z2401,Z3403⟩,⟨⟨Z813,(R Z4100 u62 62),Z813,Z813⟩,(R Z1763 u106 106),Z2641,Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R u101 Z1987 101),Z2849⟩,⟨⟨Z404,Z3962,Z404,Z404⟩,Z1305,(R u42 Z2238 42),Z3194⟩,⟨⟨Z706,Z4038,Z706,Z706⟩,Z1587,Z2456,Z3449⟩,⟨⟨Z896,(R Z4128 u107 107),Z896,Z896⟩,Z1819,Z2666,Z3696⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3908 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),Z2026,Z2884⟩,⟨⟨(R u42 Z474 42),Z3981,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u124 (R u92 Z1430 92) 124),(R u101 Z2317 101),Z3257⟩,⟨⟨Z763,(R Z4057 u27 27),Z763,Z763⟩,Z1620,(R Z2487 u128 128),Z3514⟩,⟨⟨Z943,Z4147,Z943,Z943⟩,Z1867,(R u124 Z2690 124),Z3749⟩⟩,⟨⟨⟨Z158,Z3926,Z158,Z158⟩,Z1193,Z2052,(R u57 Z2927 57)⟩,⟨⟨(R Z538 u27 27),Z4001,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u85 Z1490 85),Z2371,Z3324⟩,⟨⟨Z789,Z4075,Z789,Z789⟩,(R u101 (R u65 Z1692 65) 101),Z2580,Z3602⟩,⟨Z995,(R u101 Z1896 101),(R Z2777 u62 62),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),Z1958,Z2815⟩,⟨⟨Z331,Z3948,Z331,Z331⟩,(R u57 Z1242 57),(R Z2192 u41 41),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4025,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1548,Z2417,Z3427⟩,⟨⟨Z829,Z4105,Z829,Z829⟩,Z1774,Z2645,Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),(R u101 Z1997 101),Z2855⟩,⟨⟨(R Z429 u41 41),Z3966,(R Z429 u41 41),(R Z429 u41 41)⟩,(R Z1313 u58 58),(R u124 Z2268 124),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z718,Z4043,Z718,Z718⟩,Z1592,Z2460,Z3460⟩,⟨⟨Z901,Z4133,Z901,Z901⟩,Z1839,(R u124 Z2675 124),Z3712⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3913,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),Z2033,Z2889⟩,⟨⟨(R u42 Z478 42),(R Z3985 u27 27),(R u42 Z478 42),(R u42 Z478 42)⟩,(R u124 (R u92 Z1438 92) 124),Z2329,(R Z3261 u128 128)⟩,⟨⟨Z773,(R Z4061 u27 27),Z773,Z773⟩,(R Z1628 u28 28),(R u121 Z2516 121),Z3522⟩,⟨⟨(R Z962 u27 27),(R Z4152 u62 62),(R Z962 u27 27),(R Z962 u27 27)⟩,(R u37 Z1873 37),Z2696,Z3760⟩⟩,⟨⟨⟨Z163,Z3931,Z163,Z163⟩,Z1199,Z2057,(R u121 Z2937 121)⟩,⟨⟨Z566,Z4006,Z566,Z566⟩,Z1501,Z2383,Z3331⟩,⟨⟨Z794,Z4080,Z794,Z794⟩,Z1712,(R Z2592 u122 122),Z3614⟩,⟨(R Z1010 u28 28),Z1905,Z2792,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1962 37),Z2829⟩,⟨⟨Z346,Z3953,Z346,Z346⟩,(R u121 Z1268 121),(R u42 Z2224 42),(R Z3129 u62 62)⟩,⟨⟨Z651,Z4029,Z651,Z651⟩,Z1561,(R Z2429 u107 107),Z3434⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4109,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1788,Z2650,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3898,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),Z2011,Z2862⟩,⟨⟨Z462,Z3972,Z462,Z462⟩,(R u92 Z1368 92),(R u37 Z2278 37),Z3221⟩,⟨⟨Z723,(R Z4048 u62 62),Z723,Z723⟩,Z1598,Z2466,Z3500⟩,⟨⟨Z922,Z4137,Z922,Z922⟩,Z1846,Z2680,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),Z2043,Z2904⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,(R u21 Z1449 21),(R u42 Z2342 42),Z3274⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,(R Z1632 u28 28),Z2557,Z3543⟩,⟨⟨Z979,(R Z4158 u62 62),Z979,Z979⟩,(R u37 Z1885 37),(R u37 (R u21 Z2720 21) 37),Z3764⟩⟩,⟨⟨⟨Z182,Z3935,Z182,Z182⟩,Z1215,(R (R Z2112 u106 106) u107 107),(R u121 Z2941 121)⟩,⟨⟨(R Z588 u28 28),Z4010,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1514,Z2388,Z3341⟩,⟨⟨Z804,Z4086,Z804,Z804⟩,(R u42 Z1729 42),Z2613,Z3618⟩,⟨(R Z1015 u28 28),(R u37 Z1910 37),Z2796,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3871,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2839⟩,⟨⟨Z400,Z3957,Z400,Z400⟩,Z1288,Z2230,(R u121 Z3143 121)⟩,⟨⟨Z678,(R Z4034 u27 27),Z678,Z678⟩,(R Z1579 u27 27),Z2437,Z3441⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4124 u107 107),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1813 u107 107),Z2657,Z3680⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3902 u27 27),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),Z2020,Z2880⟩,⟨⟨Z470,Z3976,Z470,Z470⟩,Z1393,(R u101 Z2304 101),(R Z3233 u59 59)⟩,⟨⟨Z749,(R Z4052 u27 27),Z749,Z749⟩,Z1606,Z2483,Z3508⟩,⟨⟨Z930,Z4142,Z930,Z930⟩,Z1859,Z2685,Z3724⟩⟩,⟨⟨⟨Z151,Z3922,Z151,Z151⟩,Z1188,Z2048,(R Z2910 u128 128)⟩,⟨⟨Z521,(R Z3997 u107 107),Z521,Z521⟩,(R u85 Z1478 85),Z2359,Z3319⟩,⟨⟨Z783,Z4071,Z783,Z783⟩,(R Z1656 u128 128),(R Z2565 u58 58),Z3566⟩,⟨⟨Z983,(R Z4163 u62 62),Z983,Z983⟩,(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101),Z3780⟩⟩,⟨⟨⟨Z247,Z3940,Z247,Z247⟩,Z1222,(R (R u42 (R Z2138 u41 41) 42) u58 58),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u92 Z601 92),Z4016,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1533,Z2394,Z3375⟩,⟨⟨Z808,Z4090,Z808,Z808⟩,Z1751,(R Z2619 u59 59),Z3635⟩,⟨(R u92 Z1023 92),(R u101 Z1932 101),Z2802,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),Z2812⟩,⟨⟨Z288,(R Z3945 u27 27),Z288,Z288⟩,Z1229,(R (R u42 Z2143 42) u58 58),(R u121 Z3040 121)⟩,⟨⟨Z619,Z4021,Z619,Z619⟩,Z1545,Z2411,Z3408⟩,⟨⟨Z814,Z4101,Z814,Z814⟩,Z1765,Z2642,Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R u101 Z1988 101),Z2850⟩,⟨⟨Z405,Z3963,Z405,Z405⟩,(R (R Z1310 u28 28) u58 58),Z2241,Z3204⟩,⟨⟨Z713,(R Z4040 u107 107),Z713,Z713⟩,Z1588,Z2457,Z3454⟩,⟨⟨Z897,(R Z4129 u107 107),Z897,Z897⟩,Z1822,(R Z2668 u60 60),Z3707⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3909,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),Z2028,Z2885⟩,⟨⟨(R u42 Z475 42),Z3982,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u124 (R u92 Z1433 92) 124),(R u101 Z2320 101),(R Z3258 u128 128)⟩,⟨⟨Z766,(R Z4058 u27 27),Z766,Z766⟩,Z1622,Z2488,Z3515⟩,⟨⟨Z946,Z4148,Z946,Z946⟩,Z1868,(R u124 Z2691 124),Z3756⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,Z1194,Z2054,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z550,Z4002,Z550,Z550⟩,(R u85 Z1493 85),Z2375,Z3325⟩,⟨⟨Z790,(R Z4077 u62 62),Z790,Z790⟩,(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122),Z3611⟩,⟨Z1001,(R u101 Z1898 101),(R Z2778 u62 62),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u37 Z1959 37),Z2816⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,(R u57 Z1245 57),(R (R Z2193 u41 41) u59 59),Z3105⟩,⟨⟨Z645,Z4026,Z645,Z645⟩,Z1553,Z2418,Z3430⟩,⟨⟨Z830,Z4106,Z830,Z830⟩,Z1775,Z2646,Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z2856⟩,⟨⟨(R u65 Z437 65),Z3967,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1314 u28 28) u58 58),(R u124 Z2269 124),(R Z3209 u122 122)⟩,⟨⟨Z719,Z4044,Z719,Z719⟩,Z1595,Z2461,Z3467⟩,⟨⟨Z902,Z4134,Z902,Z902⟩,Z1842,Z2676,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3914,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),Z2034,Z2895⟩,⟨⟨(R u42 Z479 42),(R Z3986 u27 27),(R u42 Z479 42),(R u42 Z479 42)⟩,(R u124 (R u92 Z1439 92) 124),(R u42 Z2330 42),(R Z3262 u128 128)⟩,⟨⟨Z774,(R (R Z4063 u27 27) u62 62),Z774,Z774⟩,(R Z1629 u28 28),Z2537,Z3524⟩,⟨⟨Z969,Z4153,Z969,Z969⟩,(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37),Z3761⟩⟩,⟨⟨⟨Z164,Z3932,Z164,Z164⟩,Z1200,Z2060,(R u121 Z2938 121)⟩,⟨⟨Z567,Z4007,Z567,Z567⟩,Z1503,Z2385,Z3333⟩,⟨⟨Z795,(R Z4083 u107 107),Z795,Z795⟩,(R u42 Z1723 42),(R Z2593 u122 122),Z3615⟩,⟨(R Z1011 u28 28),(R u37 Z1907 37),Z2793,Z3797⟩⟩⟩,⟨⟨⟨⟨Z35,Z3861,Z35,Z35⟩,Z1076,(R u37 Z1969 37),Z2830⟩,⟨⟨Z353,Z3954,Z353,Z353⟩,(R u121 Z1274 121),(R u42 Z2225 42),(R u121 Z3132 121)⟩,⟨⟨Z656,Z4030,Z656,Z656⟩,Z1562,(R Z2430 u107 107),Z3436⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4110,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1797,Z2651,Z3666⟩⟩,⟨⟨⟨Z87,Z3899,Z87,Z87⟩,(R u21 Z1131 21),Z2016,Z2866⟩,⟨⟨(R u42 Z463 42),Z3973,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u92 Z1369 92),(R u37 Z2284 37),Z3225⟩,⟨⟨Z724,Z4049,Z724,Z724⟩,Z1599,Z2472,Z3501⟩,⟨⟨Z925,(R Z4139 u62 62),Z925,Z925⟩,Z1849,(R u124 Z2681 124),Z3719⟩⟩,⟨⟨⟨Z141,Z3919,Z141,Z141⟩,Z1180,Z2044,(R Z2906 u128 128)⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,(R u21 Z1455 21),(R u42 Z2347 42),Z3284⟩,⟨⟨Z778,Z4067,Z778,Z778⟩,(R u92 Z1633 92),Z2560,Z3559⟩,⟨⟨Z980,(R Z4159 u62 62),Z980,Z980⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101),Z3773⟩⟩,⟨⟨⟨Z185,Z3936,Z185,Z185⟩,Z1216,(R u42 Z2130 42),(R u121 Z2942 121)⟩,⟨⟨(R Z589 u28 28),(R Z4013 u62 62),(R Z589 u28 28),(R Z589 u28 28)⟩,Z1517,Z2389,Z3351⟩,⟨⟨Z805,Z4087,Z805,Z805⟩,(R u42 Z1732 42),(R Z2615 u59 59),Z3619⟩,⟨(R u92 Z1017 92),(R u37 Z1911 37),Z2797,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),Z1983,Z2840⟩,⟨⟨Z401,(R Z3959 u62 62),Z401,Z401⟩,Z1293,Z2232,(R u121 Z3144 121)⟩,⟨⟨Z694,Z4035,Z694,Z694⟩,Z1582,Z2439,Z3443⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4125 u107 107),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1815 u107 107),Z2659,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2022,Z2881⟩,⟨⟨Z471,Z3977,Z471,Z471⟩,(R u124 (R u92 Z1424 92) 124),(R u101 Z2307 101),(R Z3234 u59 59)⟩,⟨⟨Z753,(R Z4053 u27 27),Z753,Z753⟩,Z1608,(R Z2484 u128 128),Z3509⟩,⟨⟨Z931,Z4143,Z931,Z931⟩,Z1862,Z2686,Z3745⟩⟩,⟨⟨⟨Z152,Z3923,Z152,Z152⟩,Z1189,Z2049,(R Z2911 u128 128)⟩,⟨⟨Z525,(R Z3998 u107 107),Z525,Z525⟩,(R u85 Z1481 85),Z2365,Z3321⟩,⟨⟨Z784,Z4072,Z784,Z784⟩,(R u37 (R u1 Z1666 1) 37),(R Z2566 u58 58),Z3568⟩,⟨⟨Z985,Z4164,Z985,Z985⟩,(R u101 Z1892 101),Z2753,Z3782⟩⟩,⟨⟨⟨Z258,Z3941,Z258,Z258⟩,Z1223,(R u42 (R Z2139 u41 41) 42),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u92 Z610 92),Z4017,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1536,Z2395,Z3384⟩,⟨⟨Z810,Z4095,Z810,Z810⟩,Z1754,Z2630,Z3639⟩,⟨(R u92 Z1029 92),(R u101 Z1934 101),Z2803,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u101 Z1941 101),Z2813⟩,⟨⟨(R Z298 u69 69),Z3946,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1230,Z2188,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R Z642 u5 5),Z4022,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1546,Z2412,Z3410⟩,⟨⟨Z816,Z4102,Z816,Z816⟩,Z1770,Z2643,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R u101 Z1995 101),Z2851⟩,⟨⟨(R u1 Z408 1),Z3964,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1311 u28 28) u58 58),(R u124 Z2266 124),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z715,Z4041,Z715,Z715⟩,Z1589,Z2458,Z3456⟩,⟨⟨Z898,(R (R Z4131 u62 62) u107 107),Z898,Z898⟩,Z1825,(R Z2672 u60 60),Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3910,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),Z2030,Z2886⟩,⟨⟨Z476,Z3983,Z476,Z476⟩,(R u124 (R u92 Z1435 92) 124),(R u101 Z2322 101),(R Z3259 u128 128)⟩,⟨⟨Z771,(R Z4059 u27 27),Z771,Z771⟩,Z1626,(R u57 Z2490 57),Z3517⟩,⟨⟨(R Z957 u27 27),Z4149,(R Z957 u27 27),(R Z957 u27 27)⟩,Z1869,Z2692,Z3758⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,Z1195,Z2055,(R u121 Z2935 121)⟩,⟨⟨Z555,Z4003,Z555,Z555⟩,Z1496,(R Z2377 u106 106),Z3327⟩,⟨⟨Z791,Z4078,Z791,Z791⟩,(R u101 (R u65 Z1703 65) 101),(R Z2589 u122 122),Z3612⟩,⟨Z1005,(R u101 Z1901 101),Z2790,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u37 Z1960 37),Z2823⟩,⟨⟨Z335,(R Z3951 u107 107),Z335,Z335⟩,(R Z1256 u27 27),(R (R Z2194 u41 41) u59 59),(R u57 Z3117 57)⟩,⟨⟨Z647,Z4027,Z647,Z647⟩,Z1556,Z2424,Z3432⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4107,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1782,Z2647,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3896,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R u101 Z2000 101),Z2858⟩,⟨⟨(R u65 Z450 65),Z3969,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1325 92),(R (R Z2271 u106 106) u107 107),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z721,Z4045,Z721,Z721⟩,Z1596,Z2462,Z3493⟩,⟨⟨Z903,Z4135,Z903,Z903⟩,Z1843,(R u124 Z2678 124),Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3916 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),Z2035,Z2897⟩,⟨⟨(R Z508 u106 106),Z3987,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u124 (R u92 Z1440 92) 124),(R u42 Z2336 42),Z3272⟩,⟨⟨Z775,(R Z4064 u27 27),Z775,Z775⟩,Z1630,Z2541,Z3525⟩,⟨⟨Z971,Z4154,Z971,Z971⟩,(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37),Z3762⟩⟩,⟨⟨⟨Z174,Z3933,Z174,Z174⟩,Z1202,Z2061,(R u121 Z2939 121)⟩,⟨⟨Z570,Z4008,Z570,Z570⟩,Z1511,Z2386,Z3337⟩,⟨⟨Z796,(R Z4084 u107 107),Z796,Z796⟩,(R u42 Z1726 42),Z2594,Z3616⟩,⟨(R Z1013 u28 28),(R u37 Z1908 37),Z2794,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),(R u37 Z1970 37),Z2837⟩,⟨⟨Z365,Z3955,Z365,Z365⟩,(R u121 Z1277 121),(R u42 Z2227 42),(R u121 Z3137 121)⟩,⟨⟨(R Z670 u69 69),(R Z4032 u62 62),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1563,(R Z2434 u107 107),Z3437⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4112 u62 62),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1801,Z2653,Z3668⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,(R u21 Z1133 21),Z2017,Z2875⟩,⟨⟨Z465,Z3974,Z465,Z465⟩,(R u92 Z1372 92),(R u37 Z2285 37),Z3231⟩,⟨⟨Z747,(R Z4050 u27 27),Z747,Z747⟩,Z1600,Z2474,Z3505⟩,⟨⟨Z927,Z4140,Z927,Z927⟩,Z1853,(R u124 Z2682 124),Z3721⟩⟩,⟨⟨⟨Z149,Z3920,Z149,Z149⟩,Z1182,Z2045,(R Z2907 u128 128)⟩,⟨⟨Z517,Z3993,Z517,Z517⟩,(R u21 Z1458 21),(R Z2353 u62 62),Z3317⟩,⟨⟨Z780,(R Z4069 u107 107),Z780,Z780⟩,(R u92 Z1643 92),(R Z2562 u58 58),Z3563⟩,⟨⟨Z981,Z4160,Z981,Z981⟩,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101),Z3775⟩⟩,⟨⟨⟨Z186,(R Z3938 u62 62),Z186,Z186⟩,Z1218,(R u42 Z2132 42),(R u121 Z2943 121)⟩,⟨⟨(R Z590 u28 28),(R Z4014 u62 62),(R Z590 u28 28),(R Z590 u28 28)⟩,(R Z1525 u62 62),Z2390,Z3352⟩,⟨⟨Z806,Z4088,Z806,Z806⟩,Z1735,(R Z2616 u59 59),Z3620⟩,⟨(R u92 Z1020 92),(R u37 Z1912 37),Z2798,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R u101 Z1985 101),Z2841⟩,⟨⟨Z402,Z3960,Z402,Z402⟩,Z1294,(R u42 Z2234 42),Z3192⟩,⟨⟨Z697,Z4036,Z697,Z697⟩,Z1583,Z2450,Z3446⟩,⟨⟨Z883,(R Z4126 u107 107),Z883,Z883⟩,(R Z1817 u107 107),Z2660,Z3690⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3905,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1145 21),Z2023,Z2882⟩,⟨⟨(R u42 Z472 42),(R Z3979 u62 62),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u124 (R u92 Z1427 92) 124),(R u101 Z2311 101),(R Z3236 u59 59)⟩,⟨⟨Z757,(R (R Z4055 u27 27) u107 107),Z757,Z757⟩,Z1609,(R Z2485 u128 128),Z3510⟩,⟨⟨Z932,Z4144,Z932,Z932⟩,Z1865,(R u124 Z2687 124),Z3746⟩⟩,⟨⟨⟨Z155,(R Z3924 u27 27),Z155,Z155⟩,Z1190,Z2050,(R u57 Z2923 57)⟩,⟨⟨Z530,Z3999,Z530,Z530⟩,(R u85 Z1484 85),Z2369,Z3322⟩,⟨⟨Z787,Z4073,Z787,Z787⟩,(R u37 (R u1 Z1672 1) 37),(R Z2567 u58 58),Z3569⟩,⟨⟨Z989,(R Z4167 u62 62),Z989,Z989⟩,(R u101 Z1894 101),Z2765,Z3783⟩⟩,⟨⟨⟨Z262,Z3942,Z262,Z262⟩,Z1224,(R (R u42 (R Z2140 u41 41) 42) u58 58),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u92 Z611 92),(R Z4018 u27 27),(R u92 Z611 92),(R u92 Z611 92)⟩,Z1541,Z2399,Z3386⟩,⟨⟨Z811,Z4096,Z811,Z811⟩,(R Z1760 u106 106),Z2636,Z3645⟩,⟨(R u92 Z1032 92),(R u101 Z1936 101),Z2804,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),Z1957,Z2814⟩,⟨⟨(R Z322 u5 5),Z3947,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1235,(R (R Z2191 u41 41) u59 59),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R Z643 u5 5),(R Z4024 u107 107),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1547,Z2416,Z3424⟩,⟨⟨Z818,(R Z4104 u107 107),Z818,Z818⟩,Z1773,Z2644,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),Z2852⟩,⟨⟨(R u1 Z411 1),(R Z3965 u27 27),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1312 u28 28) u58 58),Z2267,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z717,Z4042,Z717,Z717⟩,Z1591,Z2459,Z3458⟩,⟨⟨Z899,(R Z4132 u107 107),Z899,Z899⟩,Z1830,Z2674,Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3911,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),Z2031,Z2888⟩,⟨⟨(R u42 Z477 42),Z3984,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u124 (R u92 Z1436 92) 124),Z2325,(R Z3260 u128 128)⟩,⟨⟨Z772,(R Z4060 u27 27),Z772,Z772⟩,(R Z1627 u28 28),Z2511,Z3521⟩,⟨⟨(R Z960 u27 27),Z4150,(R Z960 u27 27),(R Z960 u27 27)⟩,Z1870,(R u124 Z2693 124),Z3759⟩⟩,⟨⟨⟨Z161,(R Z3930 u107 107),Z161,Z161⟩,Z1197,Z2056,(R u121 Z2936 121)⟩,⟨⟨Z565,Z4004,Z565,Z565⟩,Z1500,Z2382,Z3328⟩,⟨⟨Z793,Z4079,Z793,Z793⟩,(R u101 (R u65 Z1704 65) 101),(R Z2591 u122 122),Z3613⟩,⟨Z1008,(R u101 (R Z1904 u69 69) 101),Z2791,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1073 85),(R u37 Z1961 37),Z2824⟩,⟨⟨Z343,Z3952,Z343,Z343⟩,(R u121 Z1265 121),Z2223,(R u57 Z3118 57)⟩,⟨⟨Z648,Z4028,Z648,Z648⟩,Z1557,Z2428,Z3433⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4108,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1785,Z2648,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3897,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2009,Z2859⟩,⟨⟨Z459,(R Z3971 u107 107),Z459,Z459⟩,(R Z1339 u122 122),Z2276,Z3211⟩,⟨⟨Z722,Z4046,Z722,Z722⟩,Z1597,Z2463,Z3495⟩,⟨⟨Z906,Z4136,Z906,Z906⟩,Z1844,Z2679,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3917,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),Z2042,Z2898⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,(R u92 Z1441 92),(R u42 Z2340 42),Z3273⟩,⟨⟨Z776,Z4065,Z776,Z776⟩,(R Z1631 u28 28),Z2551,Z3538⟩,⟨⟨Z972,Z4155,Z972,Z972⟩,(R u37 Z1879 37),(R u37 (R u21 Z2719 21) 37),Z3763⟩⟩,⟨⟨⟨Z180,Z3934,Z180,Z180⟩,Z1214,(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨Z587,Z4009,Z587,Z587⟩,Z1512,Z2387,Z3339⟩,⟨⟨Z797,Z4085,Z797,Z797⟩,(R u42 Z1727 42),Z2606,Z3617⟩,⟨(R Z1014 u28 28),(R u37 Z1909 37),Z2795,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),(R u37 Z1971 37),Z2838⟩,⟨⟨Z393,Z3956,Z393,Z393⟩,Z1282,Z2228,(R u121 Z3138 121)⟩,⟨⟨Z671,Z4033,Z671,Z671⟩,(R Z1574 u27 27),Z2435,Z3439⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4113,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1810,Z2654,Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3901,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),Z2019,Z2878⟩,⟨⟨(R u42 Z469 42),Z3975,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u92 Z1375 92),(R u37 Z2291 37),(R Z3232 u59 59)⟩,⟨⟨Z748,(R Z4051 u27 27),Z748,Z748⟩,Z1601,(R Z2482 u128 128),Z3506⟩,⟨⟨Z928,Z4141,Z928,Z928⟩,Z1855,(R u124 Z2684 124),Z3722⟩⟩,⟨⟨⟨Z150,Z3921,Z150,Z150⟩,Z1187,Z2046,(R Z2909 u128 128)⟩,⟨⟨Z519,Z3994,Z519,Z519⟩,(R u85 Z1475 85),Z2358,Z3318⟩,⟨⟨Z781,Z4070,Z781,Z781⟩,(R u92 Z1644 92),(R Z2563 u58 58),Z3564⟩,⟨⟨Z982,Z4161,Z982,Z982⟩,(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101),Z3776⟩⟩,⟨⟨⟨Z191,Z3939,Z191,Z191⟩,Z1221,(R u42 Z2135 42),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z591 u28 28),Z4015,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1530,Z2392,Z3359⟩,⟨⟨Z807,Z4089,Z807,Z807⟩,Z1750,(R Z2618 u59 59),Z3632⟩,⟨Z1021,(R u37 Z1913 37),Z2799,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),(R u101 Z1986 101),Z2842⟩,⟨⟨Z403,Z3961,Z403,Z403⟩,Z1296,(R u42 Z2236 42),Z3193⟩,⟨⟨Z705,Z4037,Z705,Z705⟩,Z1586,Z2451,Z3447⟩,⟨⟨Z894,(R Z4127 u107 107),Z894,Z894⟩,Z1818,Z2663,Z3694⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3906,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1154,Z2025,Z2883⟩,⟨⟨Z473,Z3980,Z473,Z473⟩,(R u124 (R u92 Z1429 92) 124),(R u101 Z2313 101),(R Z3237 u59 59)⟩,⟨⟨Z760,(R Z4056 u27 27),Z760,Z760⟩,Z1614,(R Z2486 u128 128),Z3512⟩,⟨⟨Z936,(R Z4146 u62 62),Z936,Z936⟩,Z1866,(R u124 Z2688 124),Z3747⟩⟩,⟨⟨⟨Z156,Z3925,Z156,Z156⟩,Z1191,Z2051,(R u57 Z2925 57)⟩,⟨⟨(R Z533 u27 27),Z4000,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u85 Z1487 85),Z2370,Z3323⟩,⟨⟨Z788,Z4074,Z788,Z788⟩,(R u37 (R u1 Z1678 1) 37),Z2568,Z3570⟩,⟨Z992,(R u101 Z1895 101),Z2766,Z3784⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3943,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1227,(R (R u42 (R Z2141 u41 41) 42) u58 58),(R u121 Z3036 121)⟩,⟨⟨Z613,Z4019,Z613,Z613⟩,Z1542,Z2400,Z3401⟩,⟨⟨Z812,(R Z4099 u62 62),Z812,Z812⟩,(R Z1762 u106 106),Z2639,Z3651⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),Z2806,Z3827⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
