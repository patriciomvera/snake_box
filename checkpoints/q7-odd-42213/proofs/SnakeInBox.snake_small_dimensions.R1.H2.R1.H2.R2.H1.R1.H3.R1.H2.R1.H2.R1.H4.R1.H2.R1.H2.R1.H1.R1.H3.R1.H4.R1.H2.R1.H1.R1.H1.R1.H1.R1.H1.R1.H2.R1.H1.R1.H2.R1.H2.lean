import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2695589 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13423108168) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333088032240467976) (lf 1044949476249731208) (lf 141303419117745)) (node (node (lf 110512261243017) (lf 123158187999296) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446959) (lf 123709085556937) (lf 3227941)) (node (node (lf 100615985504407) (lf 16644882534) (lf 100615985504407) (lf 100615985504407)) (lf 1548349) (lf 123160135155924) (lf 3359067)) (node (lf 6509830161) (lf 565315) (lf 136904835916005) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 2031779) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 7315497029) (lf 17249018089)) (node (node (lf 113811198713999) (lf 15302418532) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766697) (lf 6107586579) (lf 3424565)) (node (lf 720660063086346376) (lf 106115557138605) (lf 123710025195679) (lf 3391845)) (node (lf 417827) (lf 97926681115943859833552900) (lf 132506789159081) (lf 10604445726))) (node (node (node (lf 4764917767) (lf 100067638165556) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 7449731143) (lf 141303956119745)) (node (node (lf 10134659219) (lf 15772221512) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 52232641372183) (lf 3522881)) (node (lf 4093861909) (lf 106115691405471) (lf 141302345490653) (lf 3375473)) (node (lf 125906229469349) (lf 56630151028807) (lf 7584194637) (lf 1925272))) (node (node (node (lf 40134925950981) (lf 13087719478) (lf 40134925950981) (lf 40134925950981)) (lf 7449485359) (lf 62127843434569) (lf 3482023)) (node (node (lf 117108257235077) (lf 131955757547606) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 53332555817045) (lf 3342667)) (node (lf 122606218076311) (lf 1441187619047604256) (lf 1603340847750594628) (lf 3391869)) (node (lf 56628540137479) (lf 8486466157489704943750) (lf 7449927759) (lf 126454441230366)))) (node (node (node (node (lf 1597573) (lf 15033172003) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 1794253) (lf 9445818464106941382832)) (node (node (lf 3020038157) (lf 15772155968) (lf 3020038157) (lf 3020038157)) (lf 62126769446957) (lf 132506252353737) (lf 3408169)) (node (node (lf 118209782161559) (lf 2031851) (lf 118209782161559) (lf 118209782161559)) (lf 4094124085) (lf 1826911) (lf 3318163)) (node (lf 106113677910169) (lf 1614019) (lf 132506789404873) (lf 105562780467216))) (node (node (node (lf 10000343173) (lf 11274838056) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 15906513101) (lf 25502122044)) (node (node (lf 927837190414786694) (lf 1597547) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833297) (lf 1531270608053633044) (lf 3359031)) (node (lf 87971199090824) (lf 35738356244535) (lf 122610245099679) (lf 3539301)) (node (lf 1351717) (lf 125908377215173) (lf 9150634525732254580904) (lf 12080840756))) (node (node (node (lf 11208302727) (lf 109963242962996) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 14027448519) (lf 141303352131776)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 1387141674136125460) (lf 1540282755446259734) (lf 3293509)) (node (lf 6241394709) (lf 105015911309471) (lf 141302345474209) (lf 3482023)) (node (lf 125905692565637) (lf 56630687948871) (lf 110016382146554406048989228) (lf 10940039198))) (node (node (node (lf 110510650499207) (lf 123157516910646) (lf 110510650499207) (lf 110510650499207)) (lf 12819243183) (lf 53331750395921) (lf 3178761)) (node (node (lf 954846693886673028) (lf 15033262176) (lf 954846693886673028) (lf 954846693886673028)) (lf 1396149973036613654) (lf 6241869909) (lf 3375445)) (node (lf 8191075032088930599054) (lf 141300197744817) (lf 128108474179749) (lf 3506557)) (node (lf 127005338443943) (lf 1477224663142154308) (lf 1974385) (lf 16644292638)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 1925327) (lf 679987)) (node (node (lf 112161729912964) (lf 13423370312) (lf 112161729912964) (lf 112161729912964)) (lf 62126769446929) (lf 8855446076609906966728) (lf 3162411)) (node (lf 118208171532423) (lf 4362575925) (lf 6510338127) (lf 3473761)) (node (lf 123708011454623) (lf 55530505183301) (lf 136905372803301) (lf 116557896908816))) (node (node (node (lf 13221601413) (lf 117659019165736) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 13758931085) (lf 7449862207)) (node (node (lf 114910844690577) (lf 2031683) (lf 114910844690577) (lf 114910844690577)) (lf 132504104607889) (lf 14765695172) (lf 3506487)) (node (lf 6107160603) (lf 4362592311) (lf 1004422578034032798) (lf 3457383)) (node (lf 55528894308389) (lf 117111747289221) (lf 909419) (lf 1597592))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 14966972615) (lf 3227907)) (node (node (lf 3556941829) (lf 15772319828) (lf 3556941829) (lf 3556941829)) (lf 103915996881045) (lf 1794139) (lf 3375433)) (node (lf 10478164998020239884300) (lf 860289795624386718) (lf 1153045214564941984) (lf 3424627)) (node (lf 8412526040113556504708) (lf 118211393167559) (lf 1080994218401956012) (lf 105563719991326))) (node (node (node (lf 84122371432581) (lf 15772074038) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 62128917192721) (lf 3440925)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (lf 1531963) (lf 6510321741) (lf 3490133)) (node (lf 1318945) (lf 141300197728417) (lf 127558718357668) (lf 3408255)) (node (lf 8486285992611741450374) (lf 1477224663142137864) (lf 1657386792662171696) (lf 12080930868)))) (node (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957412) (lf 5436448837) (lf 2039991)) (node (node (lf 43432789811215) (lf 14362894422) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849705) (lf 6107603027) (lf 3178801)) (node (lf 88520954929301) (lf 4094074925) (lf 6376054863) (lf 3228003)) (node (lf 123708011454609) (lf 55531042086981) (lf 136904835899561) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 11275165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 1695823) (lf 210014103650366)) (node (node (lf 7674638256168252850312) (lf 123158724870216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691421747) (lf 120960574849172) (lf 3506491)) (node (lf 119857371898002) (lf 4228309039) (lf 1585320401457348640) (lf 3309933)) (node (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 1941613) (lf 15033630816))) (node (node (node (lf 7305658333200028598407) (lf 131953475846196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 16040714383) (lf 3326211)) (node (node (lf 99516071190675) (lf 125358687682646) (lf 99516071190675) (lf 99516071190675)) (lf 12148048020) (lf 14832853147) (lf 3490121)) (node (lf 86441664369572614550798358) (lf 11806208975238779502624) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 30239321546759) (lf 118211393151111) (lf 62129856897103) (lf 116558836432926))) (node (node (node (lf 110512261111941) (lf 13087801408) (lf 110512261111941) (lf 110512261111941)) (lf 1450033) (lf 114912858284177) (lf 3473695)) (node (node (lf 87421443301523) (lf 16644866148) (lf 87421443301523) (lf 87421443301523)) (lf 12819341499) (lf 761941) (lf 3424599)) (node (lf 35736342749201) (lf 1153027620231151776) (lf 1612349146651181094) (lf 3539327)) (node (lf 22542605918217) (lf 1044949476249747652) (lf 141303419347153) (lf 12886237248))))) (node (node (node (node (node (lf 1106053) (lf 14228414548) (lf 1106053) (lf 1106053)) (lf 1333091880732508168) (lf 12175328519692063703106) (lf 9445818464107210014896)) (node (node (lf 6198790635083801870468) (lf 125357211287616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416605737) (lf 132505178579145) (lf 3309861)) (node (node (lf 118208171548823) (lf 16107044971) (lf 118208171548823) (lf 118208171548823)) (lf 35738222026805) (lf 123160135155916) (lf 3391835)) (node (lf 6510092321) (lf 581699) (lf 128108608659657) (lf 92368640737296))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 7315628109) (lf 17181909224)) (node (node (lf 96217938911367) (lf 15435874371) (lf 96217938911367) (lf 96217938911367)) (lf 97318390276241) (lf 1744981) (lf 3473717)) (node (lf 87971199107220) (lf 105565801365676) (lf 123710025162959) (lf 3424613)) (node (lf 811043) (lf 117111747322053) (lf 136904835670185) (lf 1245219))) (node (node (node (lf 4765048839) (lf 105565196386356) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 7449862223) (lf 141303419248833)) (node (node (lf 10403094675) (lf 131954818023496) (lf 10403094675) (lf 10403094675)) (lf 92484965266054652776169490) (lf 1540282755446358086) (lf 3547567)) (node (lf 6241345557) (lf 106115691372719) (lf 123710025212065) (lf 3408241)) (node (lf 125905424130181) (lf 56630687899719) (lf 7584194605) (lf 16107372656))) (node (node (node (lf 40134926016521) (lf 109963377180726) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 53331750395977) (lf 3514795)) (node (node (lf 117110136316053) (lf 16644751446) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973036711974) (lf 6510321755) (lf 3359055)) (node (lf 122606218043535) (lf 1441187618913386528) (lf 1603340847750594596) (lf 3416479)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 7449927727) (lf 10604077086)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 1925325) (lf 9445818463007429755056)) (node (node (lf 5167521805) (lf 131954281152576) (lf 5167521805) (lf 5167521805)) (lf 35737416572945) (lf 123709085524113) (lf 3424553)) (node (node (lf 100615985488019) (lf 16644964464) (lf 100615985488019) (lf 100615985488019)) (lf 499771) (lf 6510338139) (lf 3375457)) (node (lf 123705863954585) (lf 1630403) (lf 136904835915977) (lf 9664225296))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 14027432077) (lf 208914457788476)) (node (node (lf 927837191354318991) (lf 1925315) (lf 927837191354318991) (lf 927837191354318991)) (lf 106114751733905) (lf 12544200348022960848916) (lf 3408183)) (node (lf 1269787) (lf 4362592315) (lf 122609976598687) (lf 3359079)) (node (lf 29140078370853) (lf 117111478853765) (lf 9150666052579047833768) (lf 12215058486))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 14966989007) (lf 3162371)) (node (node (lf 3556941843) (lf 125358553464916) (lf 3556941843) (lf 3556941843)) (lf 1387137825643986964) (lf 12617996332616565440534) (lf 3342661)) (node (lf 6241624097) (lf 105015642808479) (lf 141302345375905) (lf 3539313)) (node (lf 125906229436549) (lf 56630687883271) (lf 132507057823949) (lf 92369580261406))) (node (node (node (lf 92919001325703) (lf 125356540198966) (lf 92919001325703) (lf 92919001325703)) (lf 12819226791) (lf 62128917192777) (lf 3211543)) (node (node (lf 954862087049461892) (lf 15772418144) (lf 954862087049461892) (lf 954862087049461892)) (lf 11437260579116744491030) (lf 761947) (lf 3391829)) (node (lf 8191210140627843104918) (lf 141300197744801) (lf 129757943210180) (lf 3539325)) (node (lf 100616656707719) (lf 12101424440460528091144) (lf 62129856946257) (lf 11274616867)))) (node (node (node (node (lf 1597587) (lf 15436374118) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 1794243) (lf 203416228479026)) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (lf 91882494649641645491191824) (lf 8265082710607389065360) (lf 3244331)) (node (lf 118209782210711) (lf 4362575917) (lf 6510338079) (lf 3490145)) (node (lf 106113677861009) (lf 55531042054213) (lf 132506789388489) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 15906611405) (lf 25636487262)) (node (node (lf 6493974569610265067656) (lf 2031811) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 14765695124) (lf 3522871)) (node (lf 102815008776339) (lf 4362592303) (lf 1843297) (lf 3506535)) (node (lf 55528088969221) (lf 125907840311429) (lf 876643) (lf 13423018056))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 13893165199) (lf 3252619)) (node (node (lf 5704425477) (lf 131955623329876) (lf 5704425477) (lf 5704425477)) (lf 103366241058964) (lf 6376104027) (lf 3408201)) (node (lf 1302559) (lf 1581121) (lf 1153045214564843680) (lf 3506547)) (node (lf 1368103) (lf 113812943986823) (lf 1067481769849749676) (lf 10603749406))) (node (node (node (lf 110510650499205) (lf 131953610063926) (lf 110510650499205) (lf 110510650499205)) (lf 16040583343) (lf 101553310987325458780586000) (lf 3490077)) (node (node (lf 47832446984199) (lf 15301697636) (lf 47832446984199) (lf 47832446984199)) (lf 4228358203) (lf 794717) (lf 3539285)) (node (lf 2214846481) (lf 141300197630113) (lf 129757741613220) (lf 3441023)) (node (lf 8486322024707295297670) (lf 128107132035271) (lf 13577312605488510795824) (lf 12214255651)))) (node (node (node (node (lf 2483101701) (lf 16107044899) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 6241787981) (lf 1892567)) (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (lf 106114751783057) (lf 5704933395) (lf 3227955)) (node (lf 84122774184073) (lf 499765) (lf 6376054815) (lf 3309923)) (node (lf 1335331) (lf 55531042021381) (lf 128108474212521) (lf 15771762704))) (node (node (node (lf 1105927) (lf 15771959336) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 5436465223) (lf 210014103650366)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 1761367) (lf 3375425)) (node (lf 119859250970779) (lf 4228309023) (lf 12986944728738600452128) (lf 3211631)) (node (lf 99517413531813) (lf 8412670172895966150788) (lf 7584194661) (lf 15302066276))) (node (node (node (lf 1122313) (lf 16644472884) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 8781650092566125265038) (lf 3350935)) (node (node (lf 117108257235091) (lf 126458199326806) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 14967070875) (lf 3195211)) (node (lf 86441664369572614550798350) (lf 1441187619047702576) (lf 1876069) (lf 3187075)) (node (lf 56628540153895) (lf 8486466157489772093634) (lf 62129856897071) (lf 117658348077086))) (node (node (node (lf 92919001391241) (lf 109964048269376) (lf 92919001391241) (lf 92919001391241)) (lf 35737416622121) (lf 132506252353743) (lf 3490079)) (node (node (lf 100615582834835) (lf 15435915366) (lf 100615582834835) (lf 100615582834835)) (lf 12685107355) (lf 761933) (lf 3473751)) (node (lf 53328528793617) (lf 1153027620231053472) (lf 1612345298024710182) (lf 10201726992)) (node (lf 26940786647049) (lf 936859236700815496) (lf 141303419347121) (lf 1335363))))) (node (node (node (node (node (lf 1204357) (lf 14362001443) (lf 1204357) (lf 1204357)) (lf 1333091880732491784) (lf 1695949) (lf 8892402629997261095088)) (node (node (lf 7379454313395251101828) (lf 126456722931776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695672361) (lf 132506252353741) (lf 3227943)) (node (node (lf 100615582834823) (lf 16108052592) (lf 100615582834823) (lf 100615582834823)) (lf 4362575931) (lf 121510666338508) (lf 3440987)) (node (lf 53330676293649) (lf 680003) (lf 128108608659625) (lf 98965710602256))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 14027432133) (lf 25502253148)) (node (node (lf 113810124955783) (lf 15436636262) (lf 113810124955783) (lf 113810124955783)) (lf 106114751766673) (lf 1531274456545771588) (lf 3506485)) (node (lf 84122707067016) (lf 103916332548268) (lf 123710025162911) (lf 3457381)) (node (lf 1351843) (lf 125907840344261) (lf 9150666052579048063176) (lf 1335448))) (node (node (node (lf 9597689991) (lf 12080144436) (lf 9597689991) (lf 9597689991)) (lf 7315234829) (lf 7449731087) (lf 141303889133792)) (node (node (lf 10403111059) (lf 16644636744) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 1540282755446358038) (lf 3178821)) (node (lf 6241624091) (lf 106115691372703) (lf 141302345490641) (lf 3441009)) (node (lf 99517413499013) (lf 47833655336967) (lf 7315693645) (lf 2031768))) (node (node (node (lf 9740205138888510980100) (lf 116560447045686) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449600047) (lf 62127843418185) (lf 3547567)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 1396149973036711958) (lf 6510321755) (lf 3457359)) (node (lf 122608365592727) (lf 106115691421873) (lf 1603336999258325028) (lf 3441021)) (node (lf 100617059377319) (lf 44535120453701) (lf 110620845065368920025317422) (lf 15771877406)))) (node (node (node (node (lf 1335431) (lf 15301640227) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 1695939) (lf 811091)) (node (node (lf 112711552868493) (lf 16644571200) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446953) (lf 132505178546321) (lf 3457321)) (node (lf 118208171532435) (lf 35738221977645) (lf 6510338135) (lf 3408225)) (node (lf 106113677910161) (lf 1613893) (lf 136904835915945) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 14832738501) (lf 208914457788476)) (node (node (lf 927837191354310790) (lf 16107044931) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607913) (lf 1531274456545656852) (lf 3424567)) (node (lf 2080595987) (lf 35738356211759) (lf 1008928926708973774) (lf 3408231)) (node (lf 55528357437477) (lf 125907571875973) (lf 1925227) (lf 12886147136))) (node (node (node (lf 10134610055) (lf 117659824472116) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 16040730831) (lf 3187075)) (node (node (lf 5704425491) (lf 126458065109076) (lf 5704425491) (lf 5704425491)) (lf 11363464594523139899412) (lf 122609976533143) (lf 3227975)) (node (lf 10478164998020239933460) (lf 864796144299327662) (lf 1153045214564942032) (lf 3359091)) (node (lf 6641602578041397330052) (lf 98530627489893313900199942) (lf 132507057823917) (lf 98966650126366))) (node (node (node (lf 110511187370119) (lf 126456051843126) (lf 110511187370119) (lf 110511187370119)) (lf 11745419407) (lf 53331750363153) (lf 3277079)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 12819292311) (lf 6510321749) (lf 3424597)) (node (lf 8191210140627843072142) (lf 106115557105825) (lf 129757943210148) (lf 3359103)) (node (lf 127004935774343) (lf 1477220814650114056) (lf 62129856946225) (lf 11275624488)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289417) (lf 1925339) (lf 2040039)) (node (node (lf 17043571204103) (lf 14228676692) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783081) (lf 8855446076609906966672) (lf 3309867)) (node (lf 7895918115861830975622) (lf 532541) (lf 6376087639) (lf 3514795)) (node (lf 123705863905425) (lf 46734143692805) (lf 132506789388457) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 14832738445) (lf 25636487230)) (node (node (lf 7674566190327676371080) (lf 116561655005256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320616) (lf 14295793812) (lf 3359035)) (node (lf 120407194820755) (lf 4362592287) (lf 53332690051153) (lf 3539303)) (node (lf 55528894341157) (lf 125908377182341) (lf 1941739) (lf 14228324436))) (node (node (node (lf 13355901063) (lf 12080472116) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 16040845519) (lf 3260675)) (node (node (lf 5704687637) (lf 16644735060) (lf 5704687637) (lf 5704687637)) (lf 12617949348) (lf 12765570287955625000986) (lf 3424585)) (node (lf 34636831121431) (lf 35738356260913) (lf 1153045214430625952) (lf 3539315)) (node (lf 30239724216359) (lf 118210990497927) (lf 1957999) (lf 13087522846))) (node (node (node (lf 92919001325701) (lf 16644489270) (lf 92919001325701) (lf 92919001325701)) (lf 16040452239) (lf 123709085573321) (lf 3522845)) (node (node (lf 10256632915856606773254) (lf 15772450916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4228341811) (lf 6241820749) (lf 3359063)) (node (lf 4362346527) (lf 869299194305052832) (lf 1892455) (lf 3473791)) (node (lf 1384489) (lf 128107132035269) (lf 1657386792661942320) (lf 12215148598)))) (node (node (node (node (lf 4630585349) (lf 16107462768) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 7315529805) (lf 1892535)) (node (node (lf 96217938927759) (lf 15033983072) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607919) (lf 6107619411) (lf 3375413)) (node (lf 88520954912905) (lf 499757) (lf 6375989279) (lf 3342691)) (node (lf 303139) (lf 97926090784102505085681668) (lf 136905372803273) (lf 131951059927056))) (node (node (node (lf 4764803079) (lf 131952670539816) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 6376005711) (lf 141303956250849)) (node (node (lf 1543675923) (lf 126457259802696) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 52232641470535) (lf 3408193)) (node (lf 119859250946194) (lf 4228243487) (lf 1585320401457250336) (lf 3285391)) (node (lf 125905692598437) (lf 1630279) (lf 62129722662989) (lf 15436284006))) (node (node (node (lf 40134925950983) (lf 105565330604086) (lf 40134925950983) (lf 40134925950983)) (lf 3288719399) (lf 1712209) (lf 3416479)) (node (node (lf 117110136283283) (lf 14362173526) (lf 117110136283283) (lf 117110136283283)) (lf 34638307680295) (lf 122060556427418) (lf 3244363)) (node (lf 86441664369572614550765582) (lf 1441187619047702560) (lf 59930162520133) (lf 3219847)) (node (lf 56627600613383) (lf 8486430125394151096454) (lf 7584211023) (lf 123155906297886))) (node (node (node (lf 110511187435657) (lf 116561118134336) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688745) (lf 123709085573265) (lf 3522847)) (node (node (lf 118207768879251) (lf 15772467302) (lf 118207768879251) (lf 118207768879251)) (lf 12819325083) (lf 123709890978005) (lf 3490135)) (node (lf 53330676293663) (lf 1153027620096835744) (lf 1612349146650951718) (lf 86871082516496)) (node (lf 10920688686960707141640) (lf 1044945627757707400) (lf 141303419314353) (lf 1597603))))) (node (node (node (node (node (lf 1335429) (lf 14362632278) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 1679555) (lf 9445818464107209818288)) (node (node (lf 1155085) (lf 12885778496) (lf 1155085) (lf 1155085)) (lf 35737416605713) (lf 123709085556881) (lf 3375401)) (node (node (lf 118207768879239) (lf 2031723) (lf 118207768879239) (lf 118207768879239)) (lf 4094124085) (lf 123160135106764) (lf 3490139)) (node (lf 88521357598865) (lf 811075) (lf 136905372803303) (lf 100065222246416))) (node (node (node (lf 9463472261) (lf 105564391079976) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 14832771277) (lf 25502253116)) (node (node (lf 927828394321764486) (lf 1925187) (lf 927828394321764486) (lf 927828394321764486)) (lf 132504104607917) (lf 1531274456545771540) (lf 3522869)) (node (lf 87971199107208) (lf 1564735) (lf 123710025097375) (lf 3506533)) (node (lf 1368227) (lf 112713432342661) (lf 8855486620552901755048) (lf 11275534376))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 100949364644900102929432590) (lf 141303889133760)) (node (node (lf 84672462880915) (lf 117661971955796) (lf 84672462880915) (lf 84672462880915)) (lf 1387141674136125476) (lf 1540278906820018198) (lf 3227973)) (node (lf 4093911061) (lf 106115691307167) (lf 141302345474257) (lf 3457393)) (node (lf 125906229502117) (lf 56629748359175) (lf 7315693613) (lf 10603487262))) (node (node (node (lf 84122371432583) (lf 117659958689846) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 62128917192781) (lf 3383707)) (node (node (lf 810731505810817156) (lf 126458870415456) (lf 810731505810817156) (lf 810731505810817156)) (lf 1396146124410372118) (lf 6241869909) (lf 3211601)) (node (lf 7010483411371519295630) (lf 106115691323553) (lf 1603340847750348836) (lf 3473789)) (node (lf 96218610196615) (lf 40136939708425) (lf 1076488969238724782) (lf 131951999451166)))) (node (node (node (node (lf 1597575) (lf 15302156388) (lf 1597575) (lf 1597575)) (lf 97318121808009) (lf 1794255) (lf 811059)) (node (node (lf 112161729937549) (lf 13422362691) (lf 112161729937549) (lf 112161729937549)) (lf 62125695639569) (lf 132506252353681) (lf 3522857)) (node (lf 100615985488007) (lf 4362575925) (lf 53332690001951) (lf 3440993)) (node (lf 123705863954577) (lf 46734412161093) (lf 128108608430249) (lf 109960827043856))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 1925295) (lf 15906480325) (lf 208914457788476)) (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 121510330671253) (lf 3473719)) (node (lf 3959676955) (lf 35738356211743) (lf 1008928926708908190) (lf 3424615)) (node (lf 29139809902597) (lf 125908377247941) (lf 893035) (lf 1245251))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 14027448463) (lf 3195139)) (node (node (lf 46732801122323) (lf 14227955796) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674136010772) (lf 122060220711062) (lf 3342663)) (node (lf 10478164998020239933452) (lf 864796144299262110) (lf 1013431976714698912) (lf 3391859)) (node (lf 8412490009117514285188) (lf 98531217785703672605851654) (lf 132507057627309) (lf 100066161770526))) (node (node (node (lf 110512261111943) (lf 12214689846) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 62127843385361) (lf 3375389)) (node (node (lf 47832446984211) (lf 16644833376) (lf 47832446984211) (lf 47832446984211)) (lf 104465886920854) (lf 6510321749) (lf 3473749)) (node (lf 8191210140077751713934) (lf 141300197728433) (lf 1062977070777794724) (lf 3383707)) (node (lf 8486322024707362447522) (lf 1477224663142154248) (lf 1657386792662171728) (lf 12080021539)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 1053962173398220994) (lf 2040023)) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 97318524493969) (lf 5839167571) (lf 3326251)) (node (lf 7896026205551422750854) (lf 4094074925) (lf 52232909938719) (lf 3195235)) (node (lf 123708011454617) (lf 55530236715013) (lf 136904835899593) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 15906480269) (lf 25636356158)) (node (node (lf 7674638256168252850316) (lf 117661166649416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855234388183685070992) (lf 120960574849172) (lf 3391803)) (node (lf 102265185853586) (lf 4228341815) (lf 1585320401457348688) (lf 3178861)) (node (lf 55528894275589) (lf 7822338331541218279556) (lf 1958123) (lf 14362542166))) (node (node (node (lf 13356032135) (lf 15772057652) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 14966972559) (lf 3293443)) (node (node (lf 46732801122309) (lf 123159664394326) (lf 46732801122309) (lf 46732801122309)) (lf 12617949332) (lf 14967087323) (lf 3457353)) (node (lf 52231030431771) (lf 35738356260897) (lf 6913040483) (lf 3252619)) (node (lf 56628003282983) (lf 127007083520135) (lf 7584211047) (lf 109961766567966))) (node (node (node (lf 110511187370117) (lf 12885450816) (lf 110511187370117) (lf 110511187370117)) (lf 8781505959783715618958) (lf 132505178595529) (lf 3440927)) (node (node (lf 10256777031044682629126) (lf 131956697071716) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11584834534455804051482) (lf 6241820749) (lf 3408215)) (node (lf 6509830175) (lf 1153027620231151792) (lf 1612349146651181126) (lf 3506559)) (node (lf 26940786663461) (lf 128107132035209) (lf 1657386792527724592) (lf 12885426211)))) (node (node (node (node (lf 4630618117) (lf 2031651) (lf 4630618117) (lf 4630618117)) (lf 1044931881915941000) (lf 6241755205) (lf 1761463)) (node (node (lf 113810124972175) (lf 15301640259) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849681) (lf 5839151123) (lf 3391797)) (node (lf 720660063086346376) (lf 106115557187765) (lf 123710025195735) (lf 3375461)) (node (lf 319523) (lf 97926681079912863791333380) (lf 136905372803241) (lf 16644177936))) (node (node (node (lf 2617434119) (lf 16644374568) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 6375989319) (lf 141303956250817)) (node (node (lf 1812111379) (lf 13422649416) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 52232641470487) (lf 3440961)) (node (lf 4093911067) (lf 106115691405495) (lf 1585320401323032608) (lf 3342703)) (node (lf 99517145063557) (lf 47834058006599) (lf 62129722662957) (lf 1245291))) (node (node (node (lf 22541129293829) (lf 12214362166) (lf 22541129293829) (lf 22541129293829)) (lf 4228259887) (lf 53331750412361) (lf 3449251)) (node (node (lf 99516071190661) (lf 15772336214) (lf 99516071190661) (lf 99516071190661)) (lf 34638307680279) (lf 1810525) (lf 3293515)) (node (lf 88521357615255) (lf 11806208975238779502624) (lf 59930162520101) (lf 3375485)) (node (lf 56628540203047) (lf 8486466154191170060422) (lf 7584210991) (lf 125354929586206))) (node (node (node (lf 110512261177481) (lf 117660629778496) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622097) (lf 132505178595473) (lf 3178789)) (node (node (lf 87421443301511) (lf 131956831289446) (lf 87421443301511) (lf 87421443301511)) (lf 104466222637210) (lf 123709890928845) (lf 3539287)) (node (lf 4362346513) (lf 1597507) (lf 132506789404901) (lf 9663963152)) (node (lf 1333091880732508196) (lf 1044949476249747592) (lf 132506789224625) (lf 13422362659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24360ba832f06b9 0x18da487c3c30985 0x125c26249118676 0x197c3b286249227) (w 0x16ec1c985670e46 0x1c863b187208acf 0x1dbc37a49158e86 0xb9a48cc6d1122f)) (q (w 0x1cc4358857b0c1e 0x1bec37e86610cc6 0x19861e181db0992 0x244248dc76f0d51) (w 0x1d8c3b0491d8a26 0x1894490c70d123f 0x171427889238a72 0xce40ea82e2924b))) (q (q (w 0x19fc34981b90446 0x192c328864d0ca6 0x175c31a467f8002 0x4de0618136924f) (w 0x24a632f87730c6d 0xa2c41f492b8df2 0x24b6033806b0f3e 0x24be2938521082d)) (q (w 0xb92498c6110989 0x129a499c0f10572 0x1dbc3b64935892e 0x18dc49cc75f126f) (w 0x24f628d893b8c52 0x24fe07c80ff0029 0x125c4a0c0f1098d 0x146c49584c49287)))) (q (q (q (w 0x133a4a2c49701e2 0x12d24a3c52307a2 0x252e07289498756 0x18944a6c91f0e85) (w 0x1db431c494f8bde 0x62c09349518cce 0xd041a3823492a7 0x25560c481268683)) (q (w 0x12ca4abc5570aed 0x254435d495981c6 0x1dbc374495186b2 0x644446495b8dea) (w 0x1af24aec8ef0fd2 0x1d7436d495f8ec6 0x65c0c487dc8db7 0x1c2a4b1c12712c3))) (q (q (w 0x259e3b689658ede 0x1d3430949698a7a 0x1db431b474d8cce 0x25b635d896b8cce) (w 0x14ea350c7590d41 0x258c440496f8e1a 0x65c0c587d092c7 0x1624b1c12712c6)) (q (w 0x1d2437d497187aa 0x246c34e49738e62 0x25de2d1862292eb 0x15924bcc87510c6) (w 0x25e4412497b8c1a 0x25f63b186ea92f3 0x166c2b5497f8e1a 0x130c4b286f49303))))) (q (q (q (q (w 0x1c4e38a871292cb 0x14ea4c1c95f0d3d 0x6416549858e26 0x26263ac86ec930f) (w 0x14fa4c5c6630eed 0x2636375865d0e1a 0x8d24c7c3a30961 0x6940dd81c111ea)) (q (w 0x264e1ea84ce9323 0x1aea4cac3310c6d 0x1aec1b049978ede 0x1d7a4ccc76d0cce) (w 0x19ac07a499b8ede 0x267648d86ba81eb 0x3da4cfc59d0c45 0xa8411a466b8cd6))) (q (q (w 0x268e1d184b89343 0xb8a4d2c33106c1 0x12242aa49a78d52 0x22d407188489353) (w 0x26b63b787409357 0x38c43249af8e56 0x38c46a49b19082 0x198c33949b390b6)) (q (w 0x216407188d28cc7 0x1a5438486de8ce7 0x22da4dac2230806 0x26e646289b78c2e) (w 0x18ca4ddc0dd05ad 0xf5400a4445888a 0x88c32d8696937b 0x26fe30785648d2f)))) (q (q (q (w 0x270629d89671221 0xffa4e1c5d70c71 0x8d24e2c3fd084a 0x1d8c34f49c7848e) (w 0x208445980149393 0x1bc438a86a49167 0x27363a486ee9397 0x159425489cf8e4a)) (q (w 0x274e0f282ee93a3 0x253a4cbc9970ed9 0x263425649d58bae 0x1bc638a86f0931b) (w 0x275e42781971085 0x21f24dec38b1379 0x21fa4ecc8c9032e 0x87a4edc8d7032e))) (q (q (w 0x69c10d49dd855a 0x147c4c949df834a 0x278e29284ce93c3 0x1c7c4f2c76f0e55) (w 0x59a4f4c57b13cf 0x1a5411149eb8186 0x1db64d6876c8d2b 0x18e631c89ad8bea)) (q (w 0x105a4f6c76d0c69 0x155422884d7085a 0x6ec10f49ef8aa6 0x266449349f18542) (w 0x1f243ea801493e7 0x40c08380fd0fab 0x226449f87da93eb 0x5424fbc9f5100e)))))) (q (q (q (q (q (w 0x24fc3ec49f989e6 0xd7249fc8951006 0x1a843b249fb933a 0x27f63ac87648d43) (w 0xb3c4ffc6a10c51 0x280e198835c9403 0xb2434f865d0d7a 0x13cc3144a058572)) (q (w 0x282603e8120940f 0x282e32f87650c51 0x49a506c1810a75 0x137c3144a0f80fa) (w 0x284e48d875e9423 0x2856198862905c6 0x1aa450bc33105c5 0x1aec1ae4a198cce))) (q (q (w 0xcc44fd82e29437 0x60c18782b9143b 0x257e4af8760943f 0x1d8c3444a2186ba) (w 0x1d6435f469f8d3e 0x10bc2e84a238d16 0x286650c86ba944b 0xb1a513c3a90ae1)) (q (w 0x28a618d84f313fe 0x1bd4515c50d0985 0x1b6c39d4a2d8cce 0x1ab236dc5e50806) (w 0x1434494c2e31252 0x1d6437c4a2f8662 0x130c519c7731463 0x28bc3088995146b)))) (q (q (q (w 0x1d6436a4a2f8a1a 0xfbc51bc70f0dab 0x1d643564a398a7a 0x1e8251dc7730d5b) (w 0x18c3bd4a3d81e2 0x29063ab8650947f 0x1742521c0010d26 0x29162b5857104a2)) (q (w 0x17441268251043d 0x29263ac868a948f 0x100c0008a410db9 0x197c34581fc9483) (w 0x1d8431441fd8e1e 0x2484314465d8cba 0xb1a387c53f0d17 0x28b437447618572))) (q (q (w 0x1bac3b186d2945b 0x269e33389a68dd7 0xb8a525c60f05c5 0x6c42b24a4d8572) (w 0x29464b38636949f 0x5b40b482fd0699 0x196632d865894a7 0x15c412685fb1449)) (q (w 0x196e0e0856d043e 0xd6a512c60d0ac1 0x1c4c29b4a55862a 0x144c52cc77714af) (w 0x245c3af4a5b923a 0x297e299864894bb 0x1ac4530c7150df9 0x18a41ab863694c7))))) (q (q (q (q (w 0x1c2c3af87730a72 0x1bd437c86670cbe 0xd5e27684970986 0x129a333c3311499) (w 0x24a237cc4ef01aa 0x14fa532c5130676 0x1d7c3144a679242 0x25964b2853894d3)) (q (w 0x29ae43585bb10e5 0x18a2536c4970985 0x260c1ae4a219442 0x14e2538c2c914df) (w 0x298c2644a738d16 0x29de4af862694eb 0xb9a53cc31106c6 0x170c3134a7b94c6))) (q (q (w 0x29fe279853894fb 0x189a540c7150db1 0xc6c3134a838bda 0x2a1e1c984a4950b) (w 0x12b4544c9890ec9 0x15c42dc838d0c4a 0x19440004a8b8ada 0xc6c31446518ca6)) (q (w 0x197c37684a68ca7 0x18a416487650c22 0x28b4253465f93fe 0x10a42e94a8d892e) (w 0x230a547c6030c12 0x1f6a548c8bb0b76 0xba2549c50d0a26 0xe4c4284a9581da)))) (q (q (q (w 0xe4c4314a979092 0x10843124a9990d6 0x1a3e332868e9537 0xb8c54ec6650d65) (w 0x2a860f48234953f 0x88a332c6650d4d 0x27fc16446a79486 0x1a4e34982229487)) (q (w 0x2a8e3128a89094d 0x8d236ec6dd0805 0x257c3174aa5863e 0x1d1e3a48746954f) (w 0x1c843694aa98e22 0x2ab639086889557 0xb5a557c03305ad 0x1d2436b4ab1849e))) (q (q (w 0x11ac238878e9567 0x2ade2778538956b 0x192e326864b0001 0x1a72326c4ef1519) (w 0x1d243464ab9922e 0x1bf44c586328d1b 0x2aee24b8a2a9317 0xd5a53dca7b098d)) (q (w 0x197435e43578a1a 0x259255fca03157b 0xae417349658a1a 0x32426f84b29583) (w 0x2b161da85709587 0x12da563c33b1279 0x6c410044b78a06 0x27ee4fd8a4c9593))))))) (q (q (q (q (q (q (w 0x18da565c3b50971 0x14344184acd8a26 0x2b4624e8964959f 0x18a2569c315157d) (w 0x1dbc3434ad58ed2 0x2512354c6a915af 0x35452149458676 0x16c1f74a438636)) (q (w 0x299615c8a6495b3 0x14e2537ca6f058d 0x5dc5394adb82ee 0x144c56ec4f30636) (w 0x2b862dd862495bf 0x2b8e2e183190c4d 0x2a2572c4630a6d 0x2040944ae784da))) (q (q (w 0x2bae148835e95d3 0x298e1758a63098d 0x14e2576c18314e5 0xc845524aef94a2) (w 0x2bc61278322954b 0x2bce112822d0645 0x17c257ac18114e5 0xb2257bc6330eda)) (q (w 0xe3425c4af992ea 0x2bf654484a495f7 0x1c7a521c4f91485 0xcd431b4aff8ede) (w 0x13e432f4b018a36 0x183c2b14b038636 0x2c1e5448628960b 0x354584c4f9126a)))) (q (q (q (w 0x27b42f84b0b8636 0x131c306857693db 0xde414d8aa4961b 0x13e449a4b0f86f6) (w 0x2c4e28d87ce9623 0x13e458acb07094d 0x2c6604e80b8962f 0x129a58dc5d70c65)) (q (w 0x4c44da4b1d89f2 0x26b43194b1f825e 0x2c863ac8772935b 0xd3e1128229069d) (w 0x45600280030229 0x1c8a591c6eb07e1 0x2c9631389fd93fa 0x129a557caaf05a9))) (q (q (w 0x15f2593c91312b6 0x165c1ff4b298bae 0x189c4cd872a9657 0x266e2ab85bb0af2) (w 0x15f4596c973098d 0x8a40e782d4965f 0x2cce55583ec9663 0x2cd62f085e31369)) (q (w 0x15ea59bc4f90c51 0x24641f64b398c1a 0x17c43ac87449233 0x14544da4b3b8e5e) (w 0x10742e183370672 0x17c431a8633087a 0x1d643a087730bea 0x15f4395872f0ede))))) (q (q (q (q (w 0x15e259ec5d703b6 0x49a59dc5bb1676 0x175c4cd4b3f8092 0x24d44ad84c69683) (w 0x2cea5a1c4970786 0xb6259dc5570bae 0x2d1606f81290056 0x132a5a3c51b1221)) (q (w 0x1abc37d82eb0c22 0x1d643b9863a9693 0x279c2b14b4b8e5e 0x2d3e48a85f0969b) (w 0x183c38a87330af5 0x175c2bb46fd8dfa 0x2d4e2eb85f096a3 0x1bf626386fd14c5))) (q (q (w 0xcec078851b1691 0x183c35982ea94c7 0x2d2c3bc85790d86 0xcec078851b168e) (w 0x1ace290813c85d7 0x13525a4cb4b0af1 0x2a243164b558262 0xe642e284ab16af)) (q (w 0x1c8e3ac872296b3 0x6b431689fd0ac5 0x167448241ad8b8e 0x273c2b04b5b9182) (w 0x1c043b7866e939f 0x12740988b55029a 0x1c06590872e8cdf 0x1f32590c5090aa5)))) (q (q (q (w 0x24be4238857125e 0xde41be82a70681 0x1cc63a4873096ab 0x154a5aec47b0aa5) (w 0xc740d64b5f8a4a 0x11ec2918552835b 0x1cae56b872a96c3 0x32c2658ab90599)) (q (w 0x2c7a55cc49f057a 0x25c3534ad7812e 0x574097812d012a 0x189a04ac17302b2) (w 0x256c2524b638b76 0x27f43164b6589f2 0x1c963a4872496cf 0x2da609380290245))) (q (q (w 0x18f45b5c5870c45 0xb5c17c8af096db 0x99c1bd4af185b2 0xc84552834116df) (w 0xdf4152834096e3 0x27413b4b7386f2 0x2a945b883410536 0x8d213bcb730642)) (q (w 0xdf419f8343054e 0xcfc11a4b7186f2 0x2dde1c683fa96eb 0x2de6014802b05a5) (w 0x2dee46985d71199 0x2df647083c31185 0x1bd25bfc5d70af1 0xe4c263856515fe)))))) (q (q (q (q (q (w 0x271a37ac5570786 0x32458e49c784d2 0x1c5436c83ee95ff 0x2e0607184b48db3) (w 0x2e0e312894d0bed 0x25c2c4370121 0x22458f46598cb2 0x2e1e0b9814d02a2)) (q (w 0x23545c4c4f9158d 0x2e3628f84ce9717 0xa741bd82730c0d 0x2e462378b82971f) (w 0x25c58f831d170d 0x19dc0ae81590132 0x129204bc1730ce2 0xfc2338c6d7139a))) (q (q (w 0xc9c1bc467780c6 0xa7455246d78602 0xdec1a18aa4939b 0x175c1754b9386fa) (w 0x2e561e186fc85d7 0x2e5e43980f10fcd 0x2e25ccc9450fd1 0xcd449e4b9b8136)) (q (w 0x2e7e0e582d8973b 0x25425d0c45d0aa5 0x155c2bc49518bae 0x2ac655882d89747) (w 0x2e960028003022d 0x2e9e3bb8a610995 0x254628d833512a1 0x2ea6146828b0f39)))) (q (q (q (w 0x2eae18a84f91739 0xd7c360c6c30d81 0xcd41af4bad8ef2 0x2ebe23785f686bf) (w 0x2ec61e185570af5 0x146c5808a330989 0x2ed628d89ac9767 0x1bb418a84f91415)) (q (w 0xa3c3e146ed95fe 0xf0c5974a0b8ef6 0xea40e74b2f8bae 0xffa5dbc2d9096a) (w 0x1e3a5dcc4890b12 0x1e5a5ddc8c3051e 0xdea5dec8f7051e 0x15f25dfc1910682))) (q (q (w 0x2d2e1e185d71696 0x1542397c7590e5d 0x35458e4bc18a12 0x2c9e24b8b269787) (w 0x4a45e2c02d0969 0xa3c4454bc781c2 0x2eb45804bc98f12 0x19f25e6c3351797)) (q (w 0x404091467d8d86 0x2f4626f8bc0979f 0x26625dcc3d71771 0x2dc24cccb01066a) (w 0xdf24e6cb93139a 0x21b25b8c321054e 0x18da5c9c7e101e2 0x13c5734bd38a36))))) (q (q (q (q (w 0x7be0d381ee95cf 0xf822f3c5b70bcd 0xe2c1ed43e18716 0xf761c583dc87b7) (w 0xeda1ddc3890775 0xe241dc43b78712 0x7ce0d381f28773 0xf7a0f8c1a703e1)) (q (w 0x16d42e843df8716 0x174e2da85d28ba3 0x7320e7c1a5039d 0x6940e841cd834a) (w 0x271e0d289c683a3 0x17225eac63d133d 0x67c0f145c98b5e 0xb0e0d082c283c7))) (q (q (w 0xe7a1d0c3810741 0xe0c1e6439f8702 0xf3e1c183ce879b 0x17921cec3810739) (w 0x16cc2ac45e58b62 0x6e60ce81b88ab3 0x291a4f7c38913dd 0x3545814a478b6a)) (q (w 0x2cc61188b309607 0x2d625b9c18d16e5 0x14642224b5989ea 0x145e28b866e888b) (w 0x9da337c5b11669 0x67433f4277831a 0x195e32b80008cff 0x2327c64f0001)))) (q (q (q (w 0x1a4411140018caa 0xb0e34d82c28447 0xbda32ac6b505ed 0x1ae417b46918d6e) (w 0x1a6e36f840285ef 0x111a201c6e10805 0x1b9422346b58dc6 0x1ade38184d4888f)) (q (w 0x135235cc70709a9 0x1c642ac44d58e0a 0x1b8638e85588dbf 0x1562371c7170ab1) (w 0x1d3c30945598e36 0x1c0e3a886128dcb 0x184a382c7550c25 0x1dbc32a46138ea6))) (q (q (w 0x1ad63b786b48cab 0x1ada348c7630d21 0x1d8c37246b78ec6 0x111e3a484468dcb) (w 0x19ea381c7590e05 0x1c5435c467b8e2a 0x19d636186748d73 0x193a111c75b0445)) (q (w 0x1d74371464f8eba 0x1a063ab86808d87 0x1b1a342c7570d09 0x1d5c36646c78eae) (w 0xb0e3ab82c28d9b 0x236fc7570dbd 0x1c2436440018e7a 0x195e38486568d93)))))))) (q (q (q (q (q (q (q (w 0x5234dc7090d35 0x103400a46e39156 0xe261c48014881b 0x52383c8a90029) (w 0xe2c00a437f86fe 0x101e20380148717 0x52209c4130029 0x228400a47099056)) (q (w 0x1c5e44880148e2b 0x5238cc8950029 0x22bc00a471b90f2 0x1cf644c80148e3b) (w 0x523a4c8610029 0x1ec400a474f914a 0x1d4e44e80148ea3 0x523aac8470029))) (q (q (w 0x4c20b40158f1a 0x1d5e3fe84168027 0x105a004c009082d 0x20643ab400f801e) (w 0x1b8e40c86e2882f 0xdfa383c8170e0d 0x68c370437f8ff6 0x15660d185588dc3)) (q (w 0x1b7a361c1a30d85 0x1fb438446df8346 0x1c5640787148e13 0x1c6238bc8010e2d) (w 0x1fe438d47199006 0x1c7640e871c8e37 0x1d2239ec8070e79 0x204c3a747498fea)))) (q (q (q (w 0x1d463d287508e9f 0x1d523a9c80b0ea5 0x1e0400a47558fe2 0x196e2cc865a802b) (w 0xcbc499899d06b1 0x6c44df82c68eaf 0x1d6e0368bb88eb3 0x6bc15e82bb0d4d)) (q (w 0x73a3aec2cf0592 0x1d8e16c8ab10056 0x1d664e487210eb1 0x2400780131165) (w 0x1c842b1476f9212 0x12241d684008f03 0x2af41b1478d8b26 0x22ca3d8c30f09f2))) (q (q (w 0xb1a3fac10501f6 0x1d943328723160a 0x6c42dd86270ed6 0xcbc07882e48ff3) (w 0x1de454e82e48ffb 0xae419d8b471057 0x70416c484781e2 0x2d8c0a2862490c3)) (q (w 0x1dc433e891f02b2 0x146c19d8b470ef2 0xcec49941458b76 0x224619182d690f3) (w 0x225606d80e10e11 0x226614885bb175d 0x227624485a107fd 0x228642483c310a5))))) (q (q (q (q (w 0x229642c85d710a5 0xb623fec2b90ff9 0x2b5c0ae48a9837e 0x22ae0ae809902b2) (w 0x24ca3abc30f0ead 0x1d52457c2b915f2 0x24324cec10501f6 0xa945ba49bf861e)) (q (w 0x2b5e1be83790536 0x2ca57cc5d50c69 0xb52582c26904e2 0xe72598cb310066) (w 0x12645204b358d8a 0x247443a4a418936 0xb4c0d4856496eb 0x12b425280c90c1a))) (q (q (w 0x2ee64be8721175f 0x2f5e0eb81dd0d4d 0x8d2598cb3105ad 0xdd25ecc2a50536) (w 0x76c2bc4bdb864e 0x18da5eec5570bae 0x76c5d14bdf8a16 0x2f8e146836297c3)) (q (w 0x2f962d785b10be1 0x2f9e0cf819d03fd 0x142c5ef89670a71 0xb0417244e189c2) (w 0x2fae06484a897d3 0x15ea152c2a50121 0xcc443b4bed83b6 0x2fc61e983fa97df)))) (q (q (q (w 0x14ae29585290edd 0xb9a5f9c55716a1 0x1a45cd4bf583b2 0x68c2b1880c9737) (w 0x16ec2b04bf7833a 0x2fee2d7862697f3 0x22ca5fec30b0c51 0x18d2086c10d0222)) (q (w 0x1292088c25f04c2 0x1a625ffc3850702 0x158a149c2930446 0xb0c34946998b66) (w 0x183c2bd42c385ea 0x300612f82e285eb 0x802601c5af0c49 0x18a2602c19f033a))) (q (q (w 0x1042bd4c07860a 0x98412e8ba29813 0x302601f8c0884bb 0x18ca605c5570ac1) (w 0x155c6044c0d8b62 0x1a662d78698981f 0x30462e3823b0c4d 0x802609c0370711)) (q (w 0x3c38a4c158042 0x304a60bc0090026 0x10b42814c13834a 0x4c1c54c19896a) (w 0x307620e86249837 0x307e34d87390b91 0x182a610c73f0bc9 0x1a9a611c6250b72)))))) (q (q (q (q (q (w 0x3c39e4c258626 0x309e46f80130012 0x80a1f8ca3707e1 0x18a251bc3611446) (w 0xc545394c298602 0x3745588bb69857 0x1b041ae4bb79296 0x30be4b6835c985b)) (q (w 0x436086852b099d 0x802295c72b0405 0x155c0ed8565155a 0x18944fe85609863) (w 0x15ea4fec5c50832 0x76c2ab8be10882 0x30d619c86949867 0x12cc25a842d0771))) (q (q (w 0x30e600280dd186f 0x73a61dc40f0a05 0x29ca61ec2d5155e 0x2a7439a4c3f8a26) (w 0x2882621c2e31883 0x311e2798c45862a 0x1a6a53bca7706b9 0x1b72624c5110a16)) (q (w 0x1a1a625c5110a16 0x288c1ac49a7934e 0x288e3a686e886b3 0x155c0ed852b0af5) (w 0x2c3c1398aa48a57 0x9ce0c68b7304ee 0x9de153829d0469 0x14da5b9c1a505a9)))) (q (q (q (w 0xc0432e43f187e2 0x9cc3c74c4d9772 0x313e40088c10fae 0x23443ec82730f21) (w 0xf5460d4c519006 0x246c1724c1b87a2 0x2aa429d4c538d76 0x315e4af836298ab)) (q (w 0x31664e283bb07f9 0x27161ff89c50929 0xcc462dc1db146d 0x317e06e84b498bb) (w 0x318629c897f094d 0x158c5d181f70be1 0xc045394c638e8e 0x14e44b3863298cb))) (q (q (w 0xa7c04e80b698cf 0xe442e2856098d3 0x31b65ff889298d7 0x223a1e6c0430799) (w 0x31be1c1838107d2 0x31c605c8027016d 0x189a639c4250edd 0x10242804c758622)) (q (w 0x18fc31145018a0e 0x24263bc59d0a0f 0x9e05b80b9004e 0x5ac0b482710151) (w 0x1dc2054c40f0a42 0x175c57b4c798dca 0x516078814495ef 0x92c01784350121))))) (q (q (q (q (w 0x27b2125c0b50172 0x37c09449ed8b76 0x1c2263ec07718f7 0x12aa63fc0f901fe) (w 0x1d944c48723144a 0x2a242554a258c5e 0x320e5b385609903 0xf72642c1090245)) (q (w 0x240424c878096 0x32262478485001e 0x131251cc3c31471 0x14ea645c70b122e) (w 0x16ec6414c8d9242 0x322e64585389907 0x323e37d873117e5 0x24ea648c65d0ee1))) (q (q (w 0x32562798c938636 0xd7a64bc0710251 0x1c4384435f8522 0x48c09480f901fe) (w 0x326e07f81269933 0x15da64ec067030e 0x14fa1e0c5d90782 0x244a554c5f51552)) (q (w 0x15a40e74c9f81e2 0x2b3c5394ca1806e 0x48c02381289947 0x192c362839e994b) (w 0x1b16533862e873f 0xb64533cab1039d 0x9b430e81f0994f 0x2ce659c890e84db)))) (q (q (q (w 0x32a62e681c70ad9 0x256e487895b150d 0xbba655c3c30991 0x111435a4cad83a6) (w 0x111649b85dd077e 0x17ba35ac55717f1 0x175c58d876d8eda 0x32865588ca097f3)) (q (w 0x32be2ab839313a1 0x32c60c68bd906e9 0x12c2659c13d02dd 0x27945864cb58752) (w 0x6441be4b0d922e 0xb5419f89c6996f 0x32ee36883ee9973 0x18d2649c4f91925))) (q (q (w 0x273c2544cbd8e02 0x2cbe24b8b2e939f 0x154a65fc5570ac5 0x6841714cc18912) (w 0xae41644cc3833e 0x331e19882e4998b 0x1542664c3110ff1 0xd42594ccb8c82)) (q (w 0x1cc42bd4ccd8962 0xcbc6224ccf8d5e 0x334e0cb8cca99a3 0x334627c817519a1) (w 0x1de433e833b02b1 0x2ffa66ac91d0a26 0x332c5f74cd789da 0x146c49584ca97df))))))) (q (q (q (q (q (q (w 0x3366061837e9997 0x167c4518bed1051 0xfa423588ad0b0e 0x2acc1c383810706) (w 0x28b466b4cdb8e62 0x12cc6668cd8945b 0x2a0c31a4cdd89b2 0x1af43b8875f06b6)) (q (w 0xae418886e50e9a 0x2a0e1988387070a 0x2e9a66fcbab0fa5 0xe0c0788b010a36) (w 0x2bf43144ba7870a 0xe1457ec4f9062a 0x33744494ce18702 0x13e45ff4ce199c2))) (q (q (w 0x334c516889a97ff 0x21dc66e88930f5e 0xe0c30b889719c2 0x28b626c84db070a) (w 0x336266ec9cb0591 0x37c1bf4cd981c2 0x280e0c18a0299c3 0x5c4198874d1435)) (q (w 0xae41c383850a9e 0x25f45ff4a1b8622 0x28b651688b097ff 0x25061c283831281) (w 0x29a2671c1c105a5 0xe1415c83110e9a 0x62c09c4a69870e 0xe141c18cca99cb)))) (q (q (q (w 0xe0c2634ccb81e2 0x241bf4ce7870a 0x33ae23d8ce98026 0x5b2676c8a7084e) (w 0xb22227c553089e 0x6240914cef81aa 0x33ce0c4813899e3 0x33ca67ac2510399)) (q (w 0x33ce0928129018a 0x33ca67bc0810249 0xe0c5f64cf38102 0x12146754cf9870e) (w 0x33860618ce099d7 0x228a67dc3a90969 0x1d3434e4b5196a2 0x19ec0ac4cfd8592))) (q (q (w 0x33fe332872882b3 0x2822680c1970245 0x1b943554a09830e 0x61c03d811e9a07) (w 0x12cc21684b49a0b 0x306660c84b29a0f 0x57e092815f0251 0x33663d78cd91831)) (q (w 0x3362684c76b0c51 0x314c1ae4cd9945a 0x34361808aae9a17 0x34341bf80c305ad) (w 0x18a415c8301108a 0x1ba41c383850e9a 0x335c27686f10ed2 0xd8266bc8931136))))) (q (q (q (q (w 0x5ec66a4d0d8516 0x336466b885e99ab 0x33664538cea99af 0xc6c3a686bb1219) (w 0x340442288770572 0xbec06180c505ae 0xe143e9813b0272 0x2da41bf490d870e)) (q (w 0x265443b8d010186 0x225c2618a610eee 0x2434292818b02c2 0x5861c283830a12) (w 0x22b426f8cd91435 0x223a486ca8314d2 0x225c63e8ce71232 0x314081805b06fe))) (q (q (w 0x62c091815f01da 0x31667083810706 0xfdc3e980ed12a5 0x2984637894119ce) (w 0x175c2bb87331502 0x188c22e8ced115a 0x19040cb8cd30aa6 0x1f4a0afc3870706)) (q (w 0x24345d38845018a 0x228c0b0815f10ee 0x31630b8615112e 0x26520afc6410c45) (w 0x1c042bb416198f2 0xe0c2eb892707ef 0x1854451490d870e 0xdea534c90d1437)))) (q (q (q (w 0x33ae13c8ce1864e 0xe0c2eb83f71635 0x31442f43f7870e 0x31666b88b1145a) (w 0x2952516cbff0ded 0x3143d74a558d82 0x335e27f84b8818b 0x133a1fbc3f71159)) (q (w 0xcc448643d987b2 0x158448a85ee99db 0x22b46768876922b 0x188a687c63d0c82) (w 0x12140074d118b22 0x15442aa84db0896 0x20a403589529a27 0x33e43d787d301da))) (q (q (w 0x245c4f2894319ce 0xe0c2518c6d0dd2 0x3fc0b649439136 0xbf43d7800b19ca) (w 0x4e409e8527014a 0x250c44984ff001e 0x2c45384df09b2 0x14241fb41399136)) (q (w 0x1ebc0c585511a26 0x112c29843f7914e 0x136e2a8855509b6 0x1f4c0cb8ba710ed) (w 0x4e41fb84db0f5e 0x225c451889b1a1e 0x217c06286170c2a 0x4e60ed8a2e818b)))))) (q (q (q (q (q (w 0xfde1c283831455 0x298430b8897018a 0x168c4148cf90e66 0x1854451885f0c46) (w 0x1ccc5308a2a89b7 0x250e1c2838319f2 0x1e2c45682af0c11 0x1174236846b0baa)) (q (w 0xe041c183e90aee 0x2acc3988cdb070e 0x250c41483f70df6 0x185c44b84db111e) (w 0x31430a88a310be 0x136e286899487ef 0x28ac519863f10ee 0x2c6a304c3850706))) (q (q (w 0x28ac51989438a1a 0xe141c18609115a 0x2e9e06482c89457 0x228c0628a2b07ed) (w 0x217c30b88970c2a 0xfde035821c818b 0xb22515c34106e9 0x13642594c6d8636)) (q (w 0xf5c1fe4cdb99e6 0x339618a8cc487af 0xfea673c2b918d9 0x22c2679c481074a) (w 0x3c66c40c5818a 0x3f406c80c699b3 0x251c4f0800e9a27 0x1ebc0c587d293c3)))) (q (q (q (w 0x3c67449419282 0x864135837a99d3 0x11ec4538cd89a2b 0x3c42654cd9884e) (w 0x2d8429388970fa6 0x345e28483850706 0x154a674c8a719d1 0x336666c8ce91a2e)) (q (w 0x1e321ecc10707b1 0x33cc4f0478d80ee 0x2786036810707aa 0x33a2679c1950251) (w 0x33a268bc51f0a46 0xffa68cc5270a42 0xcc45344d1b8102 0x334c31e8877115a))) (q (q (w 0x343c50d4a698a9a 0x225c66f88769a1f 0x154c30b81970316 0x65c2a94cdf9a1e) (w 0x13fc66f88929a3b 0x28b42614a6994d2 0x13fc4498617112e 0x29a428483850706)) (q (w 0x185c0c58530945b 0x343c20484050aaa 0x22b2516ca69145a 0xc4c53e490d921a) (w 0x161c67c88a294d3 0x217c51687ae94fb 0x18545a84a2d9162 0x279445883870706))))) (q (q (q (q (w 0x337e15c8cc696a3 0x1f4c0c88d190aa5 0x33b40ed887714c6 0x11bc2fa4ced8706) (w 0x1e2c43b8d198522 0x1f4a68fc195032e 0x132c67480f10a4e 0x154c2aa850909ae)) (q (w 0x25dc44787af1a3e 0x185c44b8ced1052 0x15dc399873114c2 0xe1c1c283830bae) (w 0x1d0451688b110be 0x2d464588a1b16a2 0x154c2aa852119b1 0x225c53187d31282))) (q (q (w 0x1ccc3988a610c2e 0x167c4148cf903b6 0x22b430a88a30c46 0x22c442f838316a2) (w 0x9542e84941945a 0x217c6878940945b 0x33e450d49419162 0x18c1f586d113ca)) (q (w 0x11d423e888f0f16 0x11741c0838319d2 0x33e45ff872c87d7 0x137445184fd1126) (w 0x22c4062885f0c2a 0x2504458885f07d6 0x1f4c19d8cca818b 0x112c44b8ce90a42)))) (q (q (q (w 0x250442f80c51a2e 0x1ccc5408c6e818b 0xe1c1c183e30aee 0xfae30a88a30bae) (w 0x11741f58977111d 0x22c406288291282 0x1e2e2cf862289bb 0x31441484dd115a)) (q (w 0x2fbc48644dd9162 0x137431e85470a96 0x1854451894110be 0xfac45644dd9162) (w 0x188c4bb859f111e 0x31441484dd0a8a 0x3164a0845d1162 0x223c22e83eb1161))) (q (q (w 0x31424288ad0902 0x250c50d40c59282 0xe0c2618a610eee 0x31444d850d070a) (w 0xfac30b889687d7 0xe14286816087d7 0xae4062889b070e 0x58630b889710be)) (q (w 0x33ec26ec0810ec5 0x1ebc07680e3024a 0x224c3b98a310996 0x21142868357132a) (w 0x226c1c2838302c2 0x217c30b8897018a 0x584283887682c3 0x5861f588ad0b3a))))))))) (q (q (q (q (q (q (q (q (w 0x225c2a2c50d121d 0x29f43998a610c2e 0x167c2c388291146 0x217c1c2863f0c46) (w 0xfac45680c51136 0x225a0b0c161111e 0x226c1c18617145e 0x76c0b08877018a)) (q (w 0x20a442f85871146 0x5861f588ad0b3e 0x217c30b8609112d 0xfac45680c51136) (w 0x862062c1610c46 0x7d42d4416183a6 0x16a60c1835c87d7 0x133c036844b07f5))) (q (q (w 0x1b40904609820e 0x31606288b08f5f 0x33ea3e9c4890801 0x1b4093485f81b6) (w 0x22c2451c1051127 0xb62486c0c50c32 0xd4092494181c6 0x10242974a1b805a)) (q (w 0x70406c82d88a5f 0x2d46040812694fb 0xfea26ec4dd0249 0x37c38c407380e6) (w 0x70416a4bef81b2 0x268614a89a097ff 0x31be01a84af0775 0x2ec41e181f907d9)))) (q (q (q (w 0x108c269840283f3 0xcdc19c89b49997 0x33a6276892299b3 0x319a676c0370399) (w 0x35c32c4cf989da 0x13b432e4d0f819e 0x3c00987509a2f 0x31a68fc7c10012)) (q (w 0xbf409e4d2181ba 0x11d4240800e9a47 0x8432c8cca9a4b 0xb1c31482c90c4e) (w 0x13408080a69a4f 0x5a2053cae705de 0x36c25a4ae79a46 0x281e18d8a069a47))) (q (q (w 0x14f6236817b0a79 0x263a694c109099d 0x2fd40dc498f89fe 0x1a4c32b868101e6) (w 0x1cac5f346818d2a 0x206c1e1828d0af6 0x67c2c085911022 0xf0c5174d2b8346)) (q (w 0x29844894d2d9022 0x34be49980f10d62 0x2012698c6670fed 0x24a42868d338c2e) (w 0x67c30c87f30662 0x18544084d358342 0x34e635d835a9a6f 0x132237ac4970de9))))) (q (q (q (q (w 0x34ee1e18bb112e6 0x2e7a69ec4f31855 0x2cb42bd4d3f81be 0x67c1e1857a965b) (w 0x16ec2b14d418346 0x20442c0880d1a87 0x1c844f28d459a82 0x2f9c5568bf69a8f)) (q (w 0x1fac406828d0b76 0x22a2556c58d0b02 0xe4c2b248a981ca 0x35261478be697ef) (w 0x144c6a5c17715dd 0x65405c4d4d89de 0x186440f4d4f891e 0x354e18a86269aa3))) (q (q (w 0x285a6aac28d17cd 0x206a6abc1a1033e 0x35042eb87ff0b3a 0x35660d1819f0af2) (w 0x2042602c05b1809 0x6241bc4d5b9ab2 0x7042cd856c9abb 0x161c556881a9abf)) (q (w 0x358651d8634955b 0x188a6b1c42f076d 0x35964f286151ab6 0x16ec6b2871f0ac5) (w 0x1f1a6b2c1a3033a 0x3524078877f04e6 0x1cd454e868f05ce 0x1fac40887ff1a82)))) (q (q (q (w 0x67c2cc85810b2e 0x190440a819b0342 0x1fcc30b880502be 0x3594406419b9aa2) (w 0x190430b88050336 0x1dfe0cb837a8337 0x2f9c19382790f46 0x1cd454e868f1986)) (q (w 0x57c2cf8d410fd6 0x2f5430a87ff1022 0x1fcc320819b1036 0x66e30b88051aa2) (w 0x1fdc6a88d570fe5 0x2ab46ad48158336 0x206c2eb8d36955b 0xcc431a86230c7a))) (q (q (w 0x2a743988779155a 0x66c3fb88150d5e 0x185c4028d510fe6 0x1c7c4f28d588337) (w 0x206c40685bb0ac6 0x162c2ce85971022 0x185c40281a3033a 0x1c843988d44902b)) (q (w 0x68c0ce86ab0d5e 0x1e8c0768954955b 0x67c17380f10f8e 0x20146a887f30342) (w 0x351c34347a38c2e 0x1e8c02d82010d12 0x68c0ce819f155a 0x20543ff8617100a)))))) (q (q (q (q (q (w 0x1a3c60287a28f8f 0x20446a08735153a 0x20143e3881b0b0e 0x1e8e40a87ff0c2e) (w 0x1a223e3c0e30251 0x6746aa85bb0f02 0x161c69647818346 0x34ac40687811036)) (q (w 0x1fcc0cf87a30fee 0x202440a87ff1aa2 0x1e0630b88050336 0x20442dd8b4d1a81) (w 0x16642c6881b101a 0x1ffc3c087eb0b3e 0x20140d1819d102a 0x67c5bf47818c2e))) (q (q (w 0x1cbc0d1cd370346 0x143431947a38ee6 0x66c40487a30fd7 0x34dc2eb8617100a) (w 0x66c69a88088f47 0x66c28387f68337 0x207c3d1881b0f02 0x1e0627689348337)) (q (w 0x2ba23d1c4d70a05 0x1ffe0cb87f781c6 0x2ffa402c1891455 0x16c0924809863e) (w 0x66c18d87ee901b 0x1fbc0ce81a1058e 0x15aa0cec9c90336 0x1cb40d141a18852)))) (q (q (q (w 0x1fca0d1c81f033a 0x188c30c863f1a62 0x206c30a88111ab2 0x66c3f7819f0346) (w 0x207c0ce872d0d56 0x6763af8b628337 0x2bea0cfc50d0a6d 0x112c2aa41a38192)) (q (w 0x66e0cd8d328853 0xb3a3f7c63f0f15 0x1d409447f3861e 0x66e0cd881e9023) (w 0x180c305844d0bcd 0x180e2478552889b 0xc041be4815832a 0x207e3808b1a9037))) (q (q (w 0x1b7a2acc3870ab1 0xe1c37046df870e 0xe1e1c386c28dc3 0x2fba361c42d18dd) (w 0x16bc665493581c6 0x1d5e0ba87569457 0x311a556c011176d 0x106c4fe4afb8306)) (q (w 0x2d3623d8c8893fb 0x30ea14ac2951a29 0x14642224b7f880a 0x2d362448b4c888b) (w 0x3162222c4610889 0x293a5dbc3fd006a 0x28fc3d94a4f8aae 0x2f460486a6947f))))) (q (q (q (q (w 0xb2c163825f05e6 0x199452682e703fe 0x76c15c8a9d0d1e 0x8ec163425f8336) (w 0x1a3c332825f03fe 0x7fa11dc1db0572 0x76c12e8265134e 0x2f432b425d97c2)) (q (w 0x159417380231812 0x2724390891b0596 0x31415c86890d0e 0x76c0d8855705b6) (w 0x261c11d425f8336 0xb6c06282b90cca 0xe7424d87048477 0x741f384210cae))) (q (q (w 0x8ec39485650ac6 0x1b2412f8201007a 0x15ec16d80c50d2a 0xae412e855703b6) (w 0x66c5f085b10362 0x97e250870484bb 0x1b1c1ce8a410e09 0xe760cd84210dba)) (q (w 0x1c1432584991669 0xf9c210839d04be 0x8ec39485650ac6 0x16c461982db018a) (w 0x15ec100803d17c2 0xf60cd855703b6 0xbcc349866f0dbd 0x18dc319824304ca)))) (q (q (q (w 0x1adc3bb8c030c4a 0x1bdc530891f0dca 0xb0407780bf1226 0x66c24b82db018a) (w 0x90c1798c34817f 0x1ddc60186250c6e 0x66c37b8a61123e 0x189412186928477)) (q (w 0x1d343b8875f181a 0xb7c17983390dca 0x50435c425f8336 0x1ddc48f8c030806) (w 0x1b8412f86370ee2 0x8ec26183bf0786 0x3cc32886570cb2 0x97e0cd82db018a))) (q (q (w 0x177434d814109a9 0xce411187370b92 0x18dc319824305e6 0x247c3bb8c030c4a) (w 0x1bdc5308a310476 0x31405f825f1226 0xe541c9849705b6 0x1d3205fc19b071e)) (q (w 0x3bc16f86590dc2 0x131431b83c50786 0x31448b89370986 0x129a0a0c19b05b6) (w 0x1d7c3748629017e 0x125c1c983950282 0x1b842dd85e4817f 0x90c30986970e7e))))))) (q (q (q (q (q (q (w 0xf0c16f82f30672 0x30343128629077e 0x130c26286370c66 0x1bc448b89370ed2) (w 0x125c05f84a50dd2 0x2c8c25240bf8336 0x97e24b83930477 0x159216fc19b073d)) (q (w 0x2794559872503f2 0x125c54386e90dde 0x32844a041f98aae 0x15921cec0e31702) (w 0x2c521cfc2cb19fe 0x292c2bc43e78c22 0xdc2b483b88943 0x38c5c084d59a0e))) (q (q (w 0x1a9e1e185768c27 0x23d460b46b98aae 0x2c00180ea8d8f 0x1b7e1e184c68d93) (w 0x2ec4370cc4105cd 0x100c27384a48ddf 0x1c160cd865905be 0x1cfe07782c105cd)) (q (w 0x25f427a8a9b0949 0x8c6124987923e 0x25f425384a50c52 0x325a4d3c19b123e) (w 0x3640914a4b81be 0x299c4a04b1581fa 0x65c0944a6781c6 0x104c1c484b69647)))) (q (q (q (w 0x11b452d44b7880e 0x69407184b6966b 0x3fc07c8752896f 0x1d4c53e8c3897cf) (w 0x2fbe0718ca515d2 0x3ec46b8ac710d1 0xc0466d84dd1a26 0x256416b8c3909be)) (q (w 0x6243ee80e314fa 0x184a602c8a917de 0xdc410e821712ee 0x23bc16b861386da) (w 0x1d4c035812500a6 0x22a40718bef180a 0x301607182d697df 0x24042dd8b67197d))) (q (q (w 0x30262d0858f1216 0x13cc6048b351189 0x1e7c3f488f910ea 0x64c0c486130fea) (w 0x82c1098129024a 0x30140d4830101c6 0x82e0e088a917de 0x12de45483f7096d)) (q (w 0xdb61b6820f0251 0x87425b80811871 0x12de071836d0382 0x2a3c20783e11389) (w 0x3f413781e91832 0x242445982351872 0x64c1b880530c46 0x12dc1048129024a))))) (q (q (q (q (w 0x6940e0820b06da 0x301418f832101c6 0x7a607182d91152 0x8260bb81810ef9) (w 0x11c44608bd90f1d 0x11b4461420b88d6 0x4c00a426f88e2 0xdb63cd800f0012)) (q (w 0x2c6a214c4290aa1 0x314c1ad44b792d2 0x3da309c3310572 0x3de17282e3007e) (w 0x25a606e88611871 0x2716023804b099d 0x158c21085bf1369 0xba2210c19b0aca))) (q (q (w 0x1ca5f7c33b01e2 0x145431940738756 0xf3e36783ce9813 0x66c28a85191369) (w 0x1dac360835a8d9f 0x2560cd8094982f 0x25a58fc19b163d 0x66c5c340978336)) (q (w 0x2cf60cd8b3c970f 0x1d72337c19b0cdd 0x66c5eb475d8336 0x192e0cd864a97af) (w 0x193a000c19b0001 0x66c520464f8336 0x19660cd86589483 0x195a328c19b0ca1)))) (q (q (q (w 0x66c34a46578336 0x22ae0cd88aa8d2b 0x1a4a34bc19b0d2d 0x66c11146938336) (w 0x26d60cd89b48447 0xa4a161c19b0585 0x66c66c42938336 0x30ce0cd8d26984b)) (q (w 0x1a0261ac19b1a1d 0x1854436419b8336 0x2b3261cc6190d03 0x195c34a4acd866a) (w 0x311e1e3857a9877 0x16342d18b7d11fd 0x6c44184c538b3e 0x20410f4c6f91b2))) (q (q (w 0x179c3024c898b46 0x30b66168778992f 0x5f60be8335159a 0x2b3612882470c09) (w 0x32862ab85d71691 0x1a0a325c64b0cd1 0x49a0dcc1b90cae 0x1a140f1466980f6)) (q (w 0x3c3a941e38d26 0x1a0e47580130012 0x129c342c1470c51 0x1fac3b8897d123e) (w 0x330e286849719f2 0x10ec665c6590805 0x8c1cc80bd0082 0x129426189130a6e)))))) (q (q (q (q (q (w 0x25f45188713094e 0x125c3b887730eee 0x60c53f443b8a1a 0x3366307857894ff) (w 0x336e54e89e505ce 0x178c19c8d611499 0x6c41654d0f83be 0x2a860d38aa09a2b)) (q (w 0x133a599cb330ac1 0x6e2693c61b07ba 0x6e616382c90042 0x3d20e4c1c90add) (w 0x247c59b40f58c9e 0x34b612b808e9a57 0x332a677c30f19dd 0xd40944d31871e))) (q (q (w 0x12e2699c3b7005a 0x1dca69ac3ab01c2 0x76c31a81ff1492 0x18544844d378bae) (w 0x35162c2856c9a83 0x1bba63dcb7918f5 0x143405f4d4783b6 0x73c2c882b69a93)) (q (w 0xd443718211193a 0xb5c30c80d905aa 0x8cc117822b0c46 0xd9c1b4836518f6) (w 0x32463642119212 0x49c060812898f7 0x1aa635482029aa3 0x85441d81db149a)))) (q (q (q (w 0xb926aac27900b6 0x355e15c81db0d52 0x354437180ff06a1 0x8bc16d8d55024e) (w 0x23f41b383270466 0x188c10888571a82 0x1b8a6acc3691212 0x21c2371c0fb020a)) (q (w 0x24246ac8d5b8c32 0x358631189089ab3 0xd9c6ac82ed16d1 0xc6c27c8c8285db) (w 0x35961c985571907 0x25dc2cc88c10d8e 0x242420a84110816 0xcc070821b11a2))) (q (q (w 0xab403a89050252 0x8bc0f9836706d2 0x84442b8d590006 0x359e6a088fd05da) (w 0x27246aa8c7b0251 0x3b415c82e50d56 0xd42b74d5596d2 0x6a40d8812911ea)) (q (w 0x35546ab81ff00b6 0x76c17286af0d1a 0x21c415c8d671076 0x35645b480ed05da) (w 0xd9c19385b504f2 0x84442b8d4111fa 0xbb60ed8a4c8423 0x27b26aac937124d))))) (q (q (q (q (w 0x84468f4d578bae 0x84620a84110816 0x24246acc63f1a21 0x15b431089089acf) (w 0x20ec2da81ff0352 0x34cc07086e29ad3 0x16c20587c10252 0x34cc2cb89089a67)) (q (w 0x35ae3718d1e9a67 0x102c699856d006e 0xbbc2da84150822 0x74c41d81db10e2) (w 0x4a401986e29a67 0x16c69985730f82 0x76c43882ef0b6a 0x309a371c1d31076))) (q (q (w 0x144c28687e50226 0x1a0c10585d7135a 0x206413c85ab0c82 0x1054208840b0466) (w 0x35aa105c9050aea 0x15b42b9820b075a 0xbbc37182050352 0x35a40e981db10e2)) (q (w 0x1054208840b04f2 0x23d46b382110b6a 0x309a105c3731076 0x175c3f585ab8c2e) (w 0x24dc48486410d06 0x1044205820b0d0e 0x23d46b38905082a 0x1b8e2e189b48417)))) (q (q (q (w 0x356a40cc5970c45 0x206446083c3167a 0x16b413c861711be 0x2424105883b114e) (w 0x82e47a8d67120a 0x2794164860f0d4d 0xef45f94d338cca 0xcdc121825c9acf)) (q (w 0x272415c82ed058e 0x158c34389e51236 0x155c0d886890e42 0x104420a85aa9ad3) (w 0x35ae48485ab8816 0x35b631f8b3b1209 0x2d6a0fcc39303f1 0x14342778b3b017e))) (q (q (w 0x1054208840b0d06 0x17fc2aa4d6f91a2 0xc045a08505120a 0xe746b7819706f2) (w 0x188c6b584150816 0x186443881db1ada 0x9e4105883b0422 0x1054208840b1a3e)) (q (w 0x17fe4a58a668423 0x2c8a108c2111211 0x18644844a6781c2 0x35b66b481fe9ad7) (w 0x6c46b5887103b6 0x82c13c821110ae 0x384094420b9076 0x8fc17986968423)))))))) (q (q (q (q (q (q (q (w 0x158c5b183c10806 0x247c4f284d318d6 0x1d044ea82630e42 0x2cec6ab85bb0e86) (w 0x1b1c4d685f50aae 0x188c460859908de 0x1054208840b12ee 0x35ae2eb88a70b5a)) (q (w 0x8fc17984d31369 0xf0413186250ac6 0x2cec2dd8c6b16c6 0x8fe45385ad0aae) (w 0x237c1e0c3c307d1 0x16642b58617071a 0x8fc3634d6f8b6a 0x24dc36a86351ade))) (q (q (w 0x1d14390891f13ca 0x26b42fa87430e82 0x1054208840b08de 0x1ffc0f4423f8bae) (w 0x9e46b589088e8b 0x105420882ab06da 0x82c15689050816 0x144c01a89f68fff)) (q (w 0x26b409384010a1a 0x11c42d1808115d2 0x8fc34184951182 0x1054208836d0c82) (w 0x242448285d70816 0x82c15682ab04f2 0x102c68f87ff06e6 0x1552105c4150822)))) (q (q (q (w 0x19641e7423f8332 0xf3e2dd85f086db 0x23f2341c1a90ad9 0x15aa105c20b1a82) (w 0x13123ffc56d19da 0x13c65949ad81de 0x48a659c00b00a6 0xc0459b4ced81b6)) (q (w 0x14e0298b3e9a3f 0x2cfe07e80db0249 0x1b726b5c4f90949 0x1944274c4e909ee) (w 0x23d44c8856c89ef 0x26462da8233045e 0x254a6b7c30f06b5 0x4041774d718202))) (q (q (w 0x35d602a83e09ae7 0x22226bbc4c105d1 0x40c08f4d79862a 0x44e08982ee9af7) (w 0x24124c1c98306b5 0x22426bec63d1aae 0x82c119822b01c6 0x265428c8c329aff)) (q (w 0x247c15c88a70b5a 0x3bc07989371392 0xd6c30986bb0d7a 0xcc46bf8857061e) (w 0x185c30c88df10e2 0x184e105888904f2 0x7842f08c351455 0x265416486270c52))))) (q (q (q (q (w 0x272448f8a4d0c6a 0x1aec35e891b126e 0xc4419882b906b6 0x222413c88a71457) (w 0x184c4688d4111fa 0x24243e0861910e2 0xc8c16a4c338416 0x13e41f38a22986b)) (q (w 0x22440648315163a 0x82c44482330456 0x215c4c88557092e 0x234430b88df1866) (w 0x350447e87c10c26 0x6c46b646139212 0x1f41ff489183b6 0xef41e187c11182))) (q (q (w 0x185c47588df145e 0x2224311863d0c02 0xacc6a088fd0416 0x76c117822b056a) (w 0x20ec1058d4111fa 0x293a309c6131ab6 0x193c3354a238726 0x184e30989088cd7)) (q (w 0x192517c3c31671 0xbd417140658c96 0x192e54e89e505eb 0x2a740ca8a95024d) (w 0x2ec402d87350f82 0x21c40ed83310a56 0x20ec44482790c32 0xf0c2c888f50566)))) (q (q (q (w 0x8ac15a85e916b6 0x23f4309822f0416 0x4e46ad42b39a82 0xf0c15988eb0273) (w 0x8ac15a85e916b6 0x23f441d8613045e 0x16ac10588891a82 0x23d413c8d568567)) (q (w 0xacc2cf89050b32 0xad66a088fd0c26 0xcc43f2811310e1 0xad4089c327066a) (w 0xf3a15ac20b1112 0x9e435389e50e82 0x23d42ab85a31182 0x167c48285d70b32))) (q (q (w 0x350447e86130566 0xf3e08184ce8567 0x242415982b511bd 0xad654e8d768567) (w 0x184e48b89e5145d 0x3504117861903e5 0x32ca517c2b31212 0x353457787e50a12)) (q (w 0x8cc117834d0662 0x21c41058889082a 0x13bc1598a2f03d6 0x23444a087c08467) (w 0x60c15982070466 0x3582119c20b1112 0xcc46be82b3041a 0x2424105888904f2)))))) (q (q (q (q (q (w 0x7ac438820d1322 0x350447e82b3145e 0x83411988ea841b 0x222413c89a4841b) (w 0x74c50c42338416 0xae410588890566 0x14a105c20d10ae 0x7cc105823302e2)) (q (w 0xacc6a0822f05b6 0x82e3e089091ab6 0x8bc105861903dd 0x82e4848d410566) (w 0x6c465f89e704b9 0x16ec3fc83190612 0x8be0718c18841b 0x185447e85d71985))) (q (q (w 0x23ac276863f120a 0x215a119c6230c82 0x234448f822f140e 0x237c3f582330ee2) (w 0x23f42eb84150c2e 0x241432088eb0c2a 0x8be3e086230c7e 0x295a119c28d1075)) (q (w 0x2654259877709be 0x222430c80e310e2 0x14cc324860508ba 0x16dc105822f0c46) (w 0x185c46f850d0b6a 0x24dc4ca8d5a8567 0x234427685370e16 0x181422e88890566)))) (q (q (q (w 0x8bc31185330c92 0x14342da85b70416 0x862159c61711be 0x199441d82c70352) (w 0x287c3bc81d303b6 0xc4410589950572 0x185c46f850d1ab6 0x185447e822f1112)) (q (w 0x287a159c2b310ae 0x2f40dc434d83b6 0xae417682c905ca 0x199c5348b6303c2) (w 0x1de43328a9d0622 0xcc44938771123e 0xd6c4c88232882b 0x8bc6bc423396c6))) (q (q (w 0x247c20a88570466 0x249c3bc87710d82 0x186447e88710662 0x8bc44488a70c2a) (w 0xacc475863d120a 0x19ba117c7c10c46 0x11ac52b423389c6 0xc6c3fc42b38a1a)) (q (w 0x32fc0fb857889c7 0x318a468c7210e5e 0x1d943b389e50e46 0x249a4c8c5570ebe) (w 0x168c41d49a5864e 0x287e1e18bf29433 0x49a517cd550e3d 0x3b40c986d115b2))))) (q (q (q (q (w 0x76c33087c10c26 0xf0c41d845d0926 0x2d6c2cf86070b3a 0x104420585b7120a) (w 0x8bc310820b0b6a 0x1864438861511fa 0x185c46f850d0a66 0x23045f08a188817)) (q (w 0x2fe43b9846b0e5e 0x102c2dd85d71636 0x185447e822f0a1a 0x185c46f861910e2) (w 0x18c36c87328817 0x123c0ed879b0af6 0x181c1e1883b08ba 0x16dc4828b5b0b3e))) (q (q (w 0x155c117820b0b6a 0xc0465b87e48823 0x124e1058b4105d6 0x302411c84611849) (w 0x32fc2f785f1124e 0x1c843a0877518d6 0x1ae439689e50e62 0x76c41d89771182)) (q (w 0x10442dd85d70926 0x237c2ab840b11d6 0x186430b88fd10e2 0x229c2d686150c42) (w 0x634670440b845e 0xa3c3ba879b124e 0x15f459e87e50e62 0x175c0ed83c305d6)))) (q (q (q (w 0x186430b887111be 0x20ec10588a70b5a 0x23f42c889050b32 0x23d42cb88c10b02) (w 0x1a9a205c22f0816 0x28c4397890f0c1a 0x104628687eb0ee6 0x102e11786210815)) (q (w 0x1a541938c491251 0x1186180830906ea 0x249a0cfc46b033d 0x1dd45b185f106aa) (w 0x2794398891f0e82 0xd562eb85bb0e5a 0xfa2249c9af0d4d 0x12c2330c5611556))) (q (q (w 0xf942f746d98a06 0x1dd439087470ac2 0x74c08989270ee2 0x2fcc35c8ba311be) (w 0x155c2eb85bb06aa 0x23f447a88c1120a 0x16342cc85a30b3e 0x102c444822f1076)) (q (w 0x102c09c88888227 0x2d6c46f83c30226 0x8bc482858711fa 0xa2c2958d5a8273) (w 0x23ac247879b00c6 0x222446f83c30272 0x23f45ad81130816 0x8bc2c888f50b0e))))))) (q (q (q (q (q (q (w 0x16d448285b70c0e 0x215a09cc6170416 0x8ac1808311187a 0x44c0fa840b1112) (w 0x82e482822f0b22 0x4e431e84f311d5 0x14341058aed120a 0x18f4475840b1112)) (q (w 0x29fa09cc9050272 0x16aa105c7770e26 0x16f44da41398272 0x24c4415422b8b7e) (w 0x16ae5448a868a57 0x28d458d45b58c4a 0x16f61aa8bf28b6f 0x23f443883311aad))) (q (q (w 0x4e414686150c32 0x23d4089840b1112 0x183439786a68f37 0x175c58d85b70ee6) (w 0xf0c59e47c18786 0x186430b887111be 0x16042cb88fd1182 0x8bc45385ad0f36)) (q (w 0x102c4448139051a 0x6c416341138226 0x8be60b8b628273 0x102e493899706b5) (w 0x350a2d6c05107b9 0x12a23cdc5570362 0x74c5d147e58726 0x20ee48f8a069057)))) (q (q (q (w 0x215e28885e10c65 0xf0c24e85150985 0x88e111873690e3 0x1cde0d9839b0ac9) (w 0x1892444c32b0c69 0x122c2a748a789f2 0x1a4c0ec86509183 0x237e24f865083b3)) (q (w 0xfa2348c2bb0d21 0x106c2f743918722 0x10fc1f448eb8c4a 0x229e2dd88a6887f) (w 0x261a21ec43d087d 0x6ac3ae443f892e 0x44c48448f5859e 0x8ee22e823a8227))) (q (q (w 0x2c6a47ec48f0c0d 0x76c3094905926e 0x24c607986509213 0x100a50cc0e10249) (w 0x7dc16344e589ca 0x2a74332835b149a 0x433641f78d82 0xb41db400181ee)) (q (w 0x19b615c8a4281ef 0x5a24bdc39312f5 0x51c1ad4a3580a2 0x295e18a8b36828f) (w 0x18ca53fc0f30cb1 0x2a5628c84c30882 0x18d2555c5c70c4d 0x6c43f94ad98662))))) (q (q (q (q (w 0x2aae1898aaa8fe7 0x26d2576c3050c4d 0x13da59cc3c903ae 0x6460a4b5b81a6) (w 0x62c0ca877c982b 0x30ce1c784029833 0x18da61ec23d0409 0x6ac33f4c63866e)) (q (w 0x16233fc1b10572 0x15643a640598136 0xa1413e86928ab3 0x30ce61984a484fb) (w 0xb3a659cbd70af1 0x15f265bc1ab062e 0x175c2ac4ce183b6 0x13e027826c8ab3))) (q (q (w 0x9b6080818b0245 0x2fa25adc0cd16b5 0x44c11a4be981de 0x27be08989ee846b) (w 0x196a1a0c1130681 0x44c547465b8226 0x29160898a44951f 0x2d52552c1131549)) (q (w 0x44c4e64b558226 0x271e08989c6939b 0x2c3a5dfc113177d 0x44c0044b0f8226) (w 0x2b5e0898ad68013 0x3a5ecc11317b1 0x44c009400f8226 0x2d360898b4c8027)))) (q (q (q (w 0x9da139c11304e5 0x44c60d42778226 0x278608989e09837 0x32e2658c1131961) (w 0x44c4d04cb98226 0x34960898d249343 0x2a82402c1131009 0xafc3a641138226)) (q (w 0x243405e80f49543 0x1ee40c887a081eb 0x190c4e64d4192c2 0x32b66568200939b) (w 0x5b26a1c0090ea9 0x4041a282ef009e 0x353608782ee809f 0x1c6a196c32d0d29))) (q (q (w 0x3c3a74d5b81b2 0x180a6b0c0090026 0x2dc45df46038332 0x1f4a6b6c643055a) (w 0x2a926bbc0810b42 0x3c6a14d7983ca 0x17342b64d438026 0x15ba6bec595037a)) (q (w 0x6f62ca81bd0b9a 0x35fe00480130e11 0x3fc0528ae702d9 0x6e411c835a814b) (w 0xc3434a41b9858e 0x20444e43038606 0xf161e284c6913b 0x1592573c18b15d1)))))) (q (q (q (q (q (w 0x3543d44d818aae 0xf1607983c49b07 0x1f3a6c2c07b0251 0xd2411a4d878322) (w 0x35c07a4d898696 0x362e238878681eb 0xc3618681b5058d 0x8d26bfc00f1afd)) (q (w 0x361c434433f867e 0x5ae061816a9b0f 0x30ca6c6cbe70fb9 0x87a5adcb5b0cb2) (w 0x704404859b1342 0x363e07f89629867 0x364603580ff023d 0x2d6e06980cd16b5))) (q (q (w 0x35741be82a10681 0x36564d08bbe9b27 0xdd219fc343067d 0x7426cbc2d3041e) (w 0x366610b821d0b2a 0x18d2698c3951a61 0x161410d4d9b8bbe 0x2044a941ed83da)) (q (w 0x14842938d429b3b 0x90612082c69b3f 0x17c26d0c11106b5 0x24642614da38bbe) (w 0xb146c149198786 0xd261a489c69b07 0x2d5a6d2cb1b10d9 0x369e5e184f90636)))) (q (q (q (w 0x1fa2109c2130251 0x1fc26d4c26d0c32 0x23ba6d5c1a505b2 0x36a66d48dad8c32) (w 0x42e087810b1165 0x43e4c48a871091 0x36a46d7c6190f89 0x36a6064850d0a36)) (q (w 0x2aa24b9c9730dbd 0x2ecc3f44aa988e2 0x24626d8c0ed0202 0x33dc4628393101a) (w 0x125c6d8861d1202 0x36a43e2886111f2 0x216a406c6190192 0x203640689198c32))) (q (q (w 0x36a624083a707f5 0x1f146b98d7905ad 0x32444687e9068a 0x2b826b9c51b0c32) (w 0x35e65438a899512 0x2ba44e688c51216 0x36c643088f9032e 0x40464581770fd1)) (q (w 0x319416b4db381da 0x23bc6d9812302e2 0x22343e284f91b62 0x18646b980c9092e) (w 0x2bd26b9c0c91b56 0x35cc48c4af58602 0x1c8465f480d901a 0x2eac3f44d738352))))) (q (q (q (q (w 0x36ce18a8b169b63 0x36de4068db5892e 0x175c49387010af9 0xc08280e89b73) (w 0x30a416b40e98182 0x13e458e86f10ed2 0x242c57088f89b77 0x25746148d6d17fe)) (q (w 0x1bc4286876911de 0x54c27c8b1d164e 0x3a445980df022a 0x12ec25180ed0182) (w 0x125c4468dbb1042 0x2a9419f89d28183 0x30c45941158642 0xbbc11a81eb05fe))) (q (q (w 0xb540dd833f13a6 0x36ec0608115155e 0x186424b8821111a 0x30648c880d1b6e) (w 0x2c6c061c61510a5 0x20364a68b62822b 0x13e42d5c5ab0c51 0x23144e9c3151233)) (q (w 0xafc3674aaf892e 0x32457387c497ff 0x1fa424b8aaf1b66 0x22ca557c875128a) (w 0x35e2573c0f901fe 0x125c6dbc8c509f2 0x1f126dec90b1b77 0x13e455180c915d2)))) (q (q (q (w 0x35b448585bb1b7a 0x2576557888d12ba 0x322c37b891f0d09 0x14342768b271226) (w 0x25744774aaf892e 0x208424b80ed155e 0x30443a89450fd2 0x1f1467b88c492bb)) (q (w 0x125c6d989d30192 0x2a1c4624dbd92ba 0x3243e2898919ee 0x16ec5708aa30eca) (w 0x20840c88d6d1216 0xab45ed4d6d89f2 0x1da448586371a3e 0x1ba437885bb126e))) (q (q (w 0x48c0648aff1546 0x23bc28687c50312 0x36f444684f91ada 0x125c4a287e912ba) (w 0x1dba4aec0c110ea 0x2b9a68fc47d090e 0x23143e2818b18fa 0x36f624785549adb)) (q (w 0x35b64628d6d1b39 0x2a26cec5270edd 0x1ac45940a9826a 0x143421d8636826b) (w 0x60c277833109c2 0xf0c44e88c48877 0x7b426380571202 0x1ba403589170436)))))))))) (q (q (q (q (q (w 0x218406f8aff1166 0x29f40e084970b2a 0xf1428a8b5a898f 0x245c22281411312) (w 0x34c3af87651ada 0x25146d986290fd2 0x21d40628301092e 0x50647c84c71216)) (q (w 0x16e45a18d5f1189 0x1da40f6862f1202 0x22cc378831500d6 0x338c06480df15fe) (w 0x70424b8a7d0282 0x23bc27c87c511f2 0x47c03a88b28283 0x29f437684459b22))) (q (q (w 0x3c43f487c50316 0x125c477814101da 0x2bfa0a0c8f910ea 0x13b418a8861160e) (w 0x23e406084970282 0xf145ad414192ba 0x1d7c3b289171312 0x338c1808629162e)) (q (w 0x24021e2c4f9092e 0x2a8c5a185b91a8a 0x146428a83c50192 0x1fa46b684f9017e) (w 0xf160e08497128a 0xf161e28aaf11dd 0x18a4263c30105a9 0x138658e86f10ed2)))) (q (q (q (w 0x21d406283c50f89 0xf164ae88f90182 0x16541e18b291215 0x87c48088c503a6) (w 0x7b44f28c33042e 0x2bfc45986e900d6 0x62453e844501be 0x3b407887e90f8a)) (q (w 0x223440489a1078a 0x208443a84970282 0x257447c81c10182 0x3b40b88c8a8283) (w 0xf1607c874883db 0x125c27c84c70b55 0x57c2cf8872888b 0x274c27c885d0ace))) (q (q (w 0x125c43184450352 0x1ac07f8952898f 0x227631e86228c5f 0x32416c495d8b3e) (w 0x111454884f91546 0x11164ae855b092e 0xc0432083411ab9 0x159c2d5888b0fce)) (q (w 0x159e4ae89d309f2 0x48c65280f90e2d 0x13e4551818b0192 0x25142b38a910fae) (w 0x6fc4ae855b092e 0x11140d281a90376 0x11160a080c1098e 0xc9c0b882ad06e9))))) (q (w 0x14e4439885d0602 0x67c4e985ab0c6e 0x1dc427684970a1a 0x21a42768c4d0e1a) (w 0x156c06088631532 0x4c7888a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(19,62871669684270893737582734),(30,59488956659663841706005026728650768388),(39,67102504256075472607371417),(41,91819959591047),(44,59847953106111429574983815),(50,21763099804354644795244548),(57,7859249834636969386117),(74,47522051017481406482645614443572109316),(75,571691990604895075436296667886447153545233),(82,549711271537550549222809550983),(83,7600914342913118437519),(84,557139212270719283052967755910),(95,3468402264857574449207),(96,824251646380515380),(97,136901278089268),(98,1491011),(116,954863736451145863),(122,25691666153878105062809606),(123,954875284611965065),(133,1116993323573371012),(134,9150553446643297149060),(135,1042405966010553703604840710196),(136,25635987503),(137,1040433780048076967),(138,14094433967584943259700),(154,9150346253019401756804),(155,102265185853589),(156,11363649245956354228265),(160,74960079298628308670521396),(162,4169419072053170143263),(163,11806208975237974073365),(172,129660762420795607546544150),(175,136904768757953),(176,1044931881915940903),(181,67102393472023290447044755),(190,53330676514847),(205,28317776298909169624835092882556359134184931999748),(206,226506979450940),(207,12987016787981905879113),(208,1044961021658767556),(209,120960573808661),(214,454917444608565289),(220,3568538476257635046128936893837132156448686086),(222,1085493417432424617),(228,8707908163811694452869),(230,810742502202318980),(231,1026915284316102788),(232,1026919682631049348),(236,17613609726801645310645872814238875652),(241,262460819745340580137078677510),(244,8265100717857529208985),(246,48664835593099931642683474),(247,1035927981531660455),(248,1035923583082487942),(249,1035927981531652230),(251,1072075721353374567144484126761),(252,31133566511758590756855849),(254,13023617511363596025864),(260,86871083065377),(261,210562987049025),(262,4169428086949006450729),(264,959354691828908165),(265,8596943937406124630164),(273,1643872141999194156),(277,2292182188181463838263381710028846),(279,4169419059959012229168),(281,274853822140296724579724247084),(282,102266259734690),(285,63169768658624990138630152),(287,9445746396615688069265),(288,11363685274753373192237),(293,66800826099900788803485832),(302,886396201694690895436865437737),(303,30528771538038851413549064),(310,1013410532143866004),(311,1080973868241920017),(313,9445602259984048185489),(315,1085473625552068770),(318,14610330271413866733609),(329,277330607695589446404865884176),(330,77379812613877415105822880),(338,7527140874118090563716),(345,15827815375333176827977),(346,130869725246509817381969958),(353,262462330902642123870004674578),(367,247610980104290664207699984388),(373,4169428079252424933407),(374,11437445230550093045801),(378,108210298300744259745538086),(379,15790692183261581819930),(385,14905446628856040955950),(390,11363649248705133297709),(406,122105418783589787358388268),(415,869299743725289634),(416,869299742987010207),(420,860288146021327007),(422,3800466164085841895465),(423,105565935476894),(426,1616854395546017857),(427,436896998315573313),(428,10957658747848140128288),(431,96718234826097955610812433),(438,252563344724350999821138575364),(447,80273342496835),(451,216060880781411),(452,887298196832829572),(453,896305396087570564),(456,12101519019901463371846),(462,1049455823313764505),(463,30528992813381748808515604),(464,11953940565911115702276),(475,954875284611965060),(476,1026932878649892996),(477,1026937276964839556),(480,12101528030949210136644),(482,55011991546214832195797046),(486,12027664488512367419431),(487,999917328065093785),(491,8560329692229227577479),(492,999917328669024391),(493,1035945575865450695),(494,1035941177416278150),(495,1035945575462789254),(496,1035945575865442438),(499,414377898989215764),(501,9150634525732254580777),(504,29319919527915765965029384),(507,8560081976655523029127),(513,15053020595190753755202),(515,923326993851793540),(517,4169428067158266970160),(518,932334193106534532),(520,495452590369857609),(521,986377388634980484),(522,4169428067708224069685),(523,119860593524899),(528,484580867991042345405566264820243863289892),(532,1153045214430617760),(541,262473817284506097866183811127),(542,1477232909882040388),(543,229254013558861),(546,37388594311556866241871864263556636724),(547,128452427041132916653998094),(550,77380144848956866029813934),(551,633893310382754741953678794902),(560,144435824096705054421770965642723854339723193399738406),(585,13614192578988086059081),(592,108210298332287599078989862),(603,4169428084752600662048),(611,33234371429231136377165358464577749044),(618,8597142115033665544340),(621,1720428389808480311),(622,8412620620652728205460),(624,6678459995604986249236),(625,62129185398825),(626,123314344747336098625716290),(628,14610298739071461736514),(635,262471398990104467993576652804),(640,15034196180),(643,136905372795073),(651,27808651550404041234440212),(661,115767265224433358701256726),(663,1008928925903593630),(670,12986944728737324982289),(674,12618036870511105556553),(684,124836496353389807105884210),(724,1441205211435089980),(725,3726656680789795217468),(726,1035941177416278159),(730,3984951634066867372105),(731,4169428083102863474758),(734,508963389520265281),(740,13429734148748914294828),(744,131957301805228),(745,130307430383788),(754,13503521126143398363182),(755,131407076245678),(767,8412674674845252124825),(769,9445818456959444590737),(772,64987400661665223802036359),(777,15237474527328594370598),(791,1013402835562471559),(796,4169459608299785142320),(805,130881457447797740938911782),(806,436896998315573268),(807,1769950938648330244),(808,1787965337157812228),(809,25502122037),(810,15237289861050295271450),(811,1823994134176776196),(812,1842008532686258180),(813,9482747976100154253448),(814,27985150012),(815,414377898989232148),(816,32644723813294625893433412),(817,3514653),(818,3547445),(819,1396151622304178214),(820,761196308224721041),(821,25994340227052891329839108),(822,5704704053),(823,33551491928950896100589612),(824,1481734860644696132),(825,8855126288044705611828),(826,3547421),(827,12101424440460393652241),(829,3514655),(830,3547423),(831,421967748591690496340153399992239440052228),(832,136901412306998),(833,129757943210021),(834,208913383563285),(837,23690182716),(838,3481897),(839,3547433),(840,15384863813639971708954),(841,1783483730447679532),(842,1819512527466643500),(843,1842030525603495980),(844,195720251220004),(845,14942340130748496445506),(847,2531625),(848,3121461),(851,13208364209366475923529),(852,1400645875143065608),(854,3449143),(857,8302039238151454810258),(858,1603343596663906372),(859,15385007946422381330458),(860,13208364209366677250121),(864,3547457),(865,125359158239381),(866,3984933619668022165536),(867,1026940575633997924),(868,116560313360519),(870,3252551),(871,262472003526792244406432153644),(874,3449161),(875,1153027618216861757),(876,1008926177594278084),(877,2271904730338006202848682145497134),(878,14610298737421724516418),(879,12618036865013211799574),(880,1616822506151526422),(881,2292182188181057955849465059819566),(882,229254751731762),(885,2793801),(886,81919321194561),(887,255046176679795867854066466838),(888,3514709),(890,31133566489239492302766102),(892,1531277205324841013),(894,255041945254946268964603609110),(896,3137895),(897,231453774987314),(898,3791270980090854567143082680981641310079336452),(899,80273342496875),(900,756685010740740136),(903,436899746759016480),(905,3514721),(906,1026900988382969956),(907,900800198816596040),(908,954843394345042004),(909,864771401797632064),(910,1080944183911415920),(912,3416421),(913,3449189),(914,3481957),(917,2941225),(919,3449191),(920,3481959),(923,13134536697925339521029),(926,963850593599782998),(927,1396163716931960851),(930,7859218305040390627481),(931,3481969),(932,819735405523927094),(934,227055728476210),(935,1035908187637710950),(936,83572682702980),(937,1008886589873487968),(938,810728206269186100),(939,3210026233041367990303),(940,15385039458423552778281),(941,8892371098750474723463),(942,51177427936563469212387987541813526534),(944,1387141674270367780),(945,1026920232118288521),(950,1724940787072729168),(951,136354073264332),(959,9445746381771072995481),(960,1531277205459083284),(965,140754200436905),(966,8892362091551219982469),(973,13134590743870720876585),(977,123160269398220),(983,7416311777694326096007),(984,382841706011557920),(992,508963389050642505),(995,959366237170901128),(1001,8892375602350102446216),(1002,711649014467035166),(1010,12544240880419607224340),(1013,210014103674967),(1015,136905372475561),(1017,11363649248705133223956),(1018,1116993323170717828),(1019,7859218298442515480729),(1020,508962287257034793),(1022,11437373174605322559519),(1023,8707908163810620702888),(1026,58337607564905675761115289),(1028,1031430430090764457),(1030,202867479453756),(1032,761196308224704645),(1034,9445818456959444263057),(1036,140754200338633),(1037,1153027619291398205),(1039,197369921331294),(1045,1612380483202375781),(1053,27985190965),(1059,47832447229983),(1067,210013633912911),(1071,1031441426146336915),(1072,125906229469332),(1080,1540287703517159497),(1084,1396163716932083743),(1092,210014103412795),(1096,3800484172986658979881),(1097,905311496300576903),(1098,7859069664260307075112),(1100,13577312600538359537681),(1102,136905372795105),(1104,8486403092793753395252),(1105,905324141154082951),(1106,1080990366486618164),(1107,208914793406549),(1108,117110136447109),(1109,389300641935232441916208542080817074192401),(1111,26296424243129542303277076),(1113,136349240836228),(1120,8302034753246343725201),(1128,8539926918379562255679575762018345),(1135,14647106653327127003140),(1141,14021182882811921399885),(1146,6247244621162532862840330308976646),(1150,77380144857966263972266129),(1154,227056735281246),(1156,124825391327875845084078121),(1158,67),(1159,12618036868861838114889),(1160,210013029589023),(1161,1540282755446382614),(1162,34156213174253781957345348),(1163,3383639),(1164,454910297112125500),(1165,3383607),(1166,210013230915615),(1167,3416445),(1168,3121505),(1169,486442092378947616),(1170,454916894987231264),(1171,210014305050686),(1172,423372453524684838),(1173,23019110462),(1174,9150274186628532019249),(1175,8302039248048467902494),(1176,119989097627488584571437060),(1177,11437373172956055117855),(1178,815235655193903188),(1179,3383679),(1180,3137917),(1181,51683221028924),(1182,414378998635135007),(1183,7822108621017824526366),(1184,117110136406169),(1185,1720437186975506519),(1186,47834460512287),(1187,1013428127551529110),(1188,117111478452357),(1189,117111478722693),(1190,3121521),(1191,508967238280904784),(1192,279805581928377254618262143007),(1193,1013397337601654920),(1194,869282149525799048),(1195,1612349146651205702),(1196,120960574726297),(1197,255046176938135870873455444041),(1198,136905372737705),(1199,3121473),(1200,869283249036984350),(1201,5645379301272462032926),(1202,3579082729299630407712),(1203,3137889),(1204,959376683940782227),(1205,27716730942),(1206,21542715454),(1207,15348127970173423058976),(1208,64987179143083960426365063),(1209,13245226163519336554518),(1210,2548021),(1211,140754200109225),(1212,1153021564997255208),(1213,13134536690778379984932),(1214,3416405),(1215,2892117),(1216,1062975419631304873),(1217,1391648023146627120),(1218,15827743316089871400992),(1219,229253879316557),(1220,3449173),(1221,23019241566),(1222,29319845709414273399390228),(1223,123709353992393),(1224,115154353777909426801123369),(1225,999917328266346631),(1226,210013029670967),(1227,3137857),(1228,391848904930623519),(1229,4169459613248996737062),(1230,6752319063033396625460),(1231,140754200436937),(1232,869296994543542434),(1233,990909029768831124),(1234,210019539624039),(1235,567608602161261665320271579373110506438662),(1236,9445818456959310438560),(1237,7379386762146062336052),(1238,12617996332616565317651),(1239,3023207),(1240,6715303975492518330420),(1241,1116976830227316788),(1242,262470492037476332793191841836),(1243,136902620135496),(1244,13422477384),(1245,117110606307475),(1246,7933005284632488460420),(1247,1441187618577883167),(1248,29319919527915764756774943),(1249,1720437186975481918),(1250,122060220211335),(1251,105015844151461),(1252,3416373),(1253,2793781),(1254,72846082535909922618753184),(1255,32644723813297375276466196),(1256,30528992889958886600376340),(1257,454910297112125505),(1258,508966138433732688),(1259,6641553030194527731764),(1260,7822144650911939199040),(1261,7895931627206777421888),(1262,8892375584755768656008),(1263,127554691555464),(1264,8449622213886123122823),(1265,1013428126947205270),(1266,3383655),(1267,2941285),(1268,1607841698397339686),(1269,57429880105953286979477646),(1270,508967237810896944),(1271,9445746390018014355616),(1272,8560158544446727987336),(1273,4169428067158266871840),(1274,968358042658701342),(1275,689133764974657566),(1276,10478187516018376736780),(1277,19647332235249081842450464),(1278,55531914534989),(1279,20737392700),(1280,414364154623983636),(1281,1441205211435073591),(1282,2398346975800010735636),(1283,25502162997),(1284,7416307274094698725521),(1285,1080947483116707881),(1286,12986944728738600452113),(1287,905311496300576913),(1288,25503178812),(1289,3121463),(1290,3394493676527376810022),(1291,1396151622304153638),(1292,959350843336884357),(1293,108312164221061),(1294,2398346975799809458208),(1295,13208377720165559361609),(1296,414366904007229472),(1297,107598198429891477224464425),(1298,32644723786275776572653588),(1299,1044961021927170212),(1300,53329871126564),(1301,31132976098842545098235952),(1302,131957301805245),(1303,196270409703486),(1304,3449175),(1305,3137879),(1306,67102725513416617487417479),(1307,19647332181198188725927944),(1308,255044968012293734397047472136),(1309,3137847),(1310,711652309847171095),(1311,900803498021822473),(1312,262468981064678267941168398340),(1313,5704687666),(1314,1080991469287342276),(1315,8855504636049311998088),(1316,3449129),(1317,815239503753126021),(1318,1396149973036736550),(1319,13134545706772720951337),(1320,23690199102),(1321,549703412597448901392638066830),(1322,238048629997616),(1323,25502064705),(1324,1724931989905834064),(1325,436899746758975519),(1326,3121495),(1327,141303351869537),(1328,3514711),(1329,15643230826159879274527),(1330,436879403981783071),(1331,8301994206003068993669),(1332,208914793111597),(1333,1080989267109191734),(1334,1540282755446382662),(1335,19647332235247982129479712),(1336,19647332235247982129446932),(1337,436900847075950624),(1338,1400671166997774358),(1339,486424498045157408),(1340,486424497441079328),(1341,26297162157928486757777430),(1342,1031423831812808851),(1343,123615875086332472095555588),(1344,3514697),(1345,508943595894923317),(1346,25502253109),(1347,12544240884268099321929),(1348,187474316664924),(1349,8560320664682027982868),(1350,3579082729299831734292),(1351,77380144857964065150337196),(1352,1080989268317151304),(1353,117658348167263),(1354,1720563079983022159),(1355,8412616116498780954676),(1357,208913383923781),(1358,3547447),(1359,1950092727203282982),(1360,1860040527677186103),(1361,486439342995816468),(1362,869298644079460514),(1363,176478864769084),(1364,34156213124709234898108433),(1365,208913987805229),(1366,959377233696587923),(1367,53332153114646),(1368,12148121748),(1369,3481929),(1370,900799097895395409),(1371,1585320401457291296),(1372,232759024105042525302038904851),(1373,1540284404713824326),(1374,21542699068),(1375,414366903872970784),(1376,1396146124611698710),(1377,14294949909),(1378,1044961021926867077),(1379,414378998500876319),(1380,10920927384338228887560),(1381,1031445275242299525),(1382,8892402627796626940069),(1383,963862685744357416),(1384,3579082731498989207584),(1385,50581897404448),(1386,28723347516),(1387,77378373745326065200660625),(1388,210014103412791),(1389,1585320401457348639),(1390,53332622614559),(1391,6509994015),(1392,208914793406556),(1393,208914793013293),(1394,12986944728738600427593),(1395,1116980129031184516),(1396,905316444572688532),(1397,96718234826099057001496593),(1398,208914457567291),(1399,436900847075967008),(1400,105565935542420),(1401,12886450351),(1402,851233662195957777),(1403,508966138433749040),(1404,25637543998),(1405,6510092350),(1406,46734747664449),(1407,186926976639058),(1408,210012559908895),(1409,696373),(1410,7047444454062500708488),(1412,47834460553236),(1413,5839167541),(1414,15237506057473788264470),(1415,77378373754332164943773841),(1416,186922815889428),(1417,819741999976079414),(1418,968373436425642131),(1419,46734747598868),(1420,62870636662092569238446216),(1421,210014305050718),(1422,186922681647124),(1423,262466865186185465618499887131),(1424,1153045213624926303),(1425,1013416029299310728),(1426,23958749244),(1427,3468402264857574031380),(1428,1612350795918393382),(1429,9187509987384724340872),(1430,31133455808773400576704534),(1431,34155954825252360077754390),(1432,1026924081684324520),(1433,32644723813290777401393160),(1434,3579082721601236754449),(1435,25502064700),(1436,144296839210555928168030771995941166981159),(1437,508963389520085030),(1438,2292174759634017162358106211352617),(1439,968391028141875336),(1440,508963389520183334),(1441,31133234447846165530722324),(1442,99516540985477),(1443,210012559826975),(1444,4058747620860099018790),(1445,34155954856778656981172262),(1446,8892344073304956797065),(1447,1607847196761096240),(1448,905316444572688534),(1449,1657386792527913008),(1450,77380144655277888233537695),(1451,187473981046844),(1452,3726625153942800531476),(1454,9445818456959444705440),(1455,9445746393866908729503),(1456,9445818456958974943392),(1457,208914793406524),(1458,188571949088836),(1459,196270074069052),(1460,87971199107205),(1461,140754200436967),(1462,136905372786913),(1463,9445602264932722991264),(1464,9445818439364506919072),(1465,12617949347),(1466,1720511409311981599),(1467,936859236700323909),(1468,103366240837765),(1469,1080990368634101844),(1470,8855401035659521876039),(1471,15034196175),(1472,117111143178393),(1473,508966137695436848),(1474,130303671771268),(1475,386578382959305069783817540949021254909969),(1476,391859900852396063),(1477,9150539871513722937375),(1478,1013430327111630998),(1479,77380144848943669407244448),(1480,4169450600000548896785),(1481,8486322015906839584791),(1482,255041945254959779763485720598),(1483,8855256897381701705751),(1484,1116979574845644855),(1485,62871559003799854343397511),(1486,414378998836461599),(1487,125906229297285),(1488,1153045214564450385),(1489,1612349146651205670),(1490,963870386419851397),(1491,1387190602873348146),(1492,1080943079768596521),(1493,47834460594207),(1494,14130498728526183006240),(1495,881516073602648977986883854404),(1496,13208332683068834390054),(1497,391858251920302102),(1498,4169459604451494330399),(1499,70126110207819738898407560),(1500,126037453485803870320500804),(1501,8855337954475728314409),(1502,8855464055267173736489),(1503,77379554359460933129224351),(1504,1153045214430232671),(1505,186922681647157),(1506,117107921592453),(1507,117108727029893),(1508,8855301925678172479529),(1509,26296534932603932258861087),(1510,3210026235789811384351),(1511,824246703410585748),(1512,1153045210403168349),(1513,210012559884319),(1514,136905372737737),(1515,2150190453584585897409895756611588),(1516,869296994543485073),(1517,869298093987987519),(1518,13208377720165559099433),(1519,210013231210558),(1520,13208364209366676987945),(1521,11806425149670160670752),(1522,202317723689008),(1523,8264857501485405077600),(1524,1396163717401862163),(1525,1531305792627163204),(1526,13208332681418425950249),(1527,1396163716931960863),(1528,7674777890300112208007),(1529,1612350795918647366),(1530,11437229051169969717255),(1531,13134536697925339783204),(1532,508966138433749072),(1533,25502244924),(1534,25502122043),(1535,2150170652891482066175843270770732),(1536,11437229051170506792998),(1537,25502244956),(1538,117110606307481),(1539,208913383825467),(1540,210014103625815),(1541,1603340847884836932),(1542,25636462686),(1543,1612345298225651719),(1544,208913987674157),(1545,108312969494662),(1546,1333088032240345093),(1547,1715907196317302832),(1548,1013398437112299536),(1549,65894390187793823386845316),(1550,208913383956557),(1551,2271899778577775274351287710793772),(1552,15053047628335000698926),(1553,114857398681850578392711260),(1554,262470492037476332793527459884),(1555,981902380337037398),(1556,25502916700),(1557,436900847075991584),(1558,1724914395572043808),(1559,423374103261970464),(1560,31133566403654604560826376),(1561,69218419633349396719222920),(1562,864793395184631972),(1563,1026937826451816580),(1564,16710942774),(1565,262463237744553761983627837444),(1566,10920963408737201324040),(1567,436899745416609823),(1568,2941239),(1569,1616826354777866278),(1570,50581897461792),(1571,13208332681418627137543),(1572,14942340134597927993410),(1573,14610298741271156064322),(1575,77378632022259989718745104),(1576,77379074744117759553290256),(1577,9187528005079620517959),(1578,13614134027244725207072),(1579,1715907196182986784),(1580,70126110207819738898301060),(1581,255035295425001063863829135368),(1582,31132238179530654026563592),(1583,117111143178387),(1584,29319919527918515347783700),(1585,210013029621815),(1586,851233662195957792),(1587,495449291633688608),(1588,72845455265533977341075596),(1589,1603336999258398793),(1590,169328347856916),(1591,8412679160296561352741),(1592,7674638256168252850309),(1593,1117012568382750917),(1594,208914457567285),(1595,136905372541121),(1596,210563054059570),(1597,169334790332466),(1598,905323041642455173),(1599,6198822165229935296552),(1600,14056833362067144081428),(1601,4169419078102497656885),(1602,968374535937269908),(1603,1035941177416278153),(1604,9187383869000824160409),(1605,29319919527919614859411478),(1606,14056855885013754445856),(1607,1544796801508089926),(1608,25703448636),(1609,51682751266869),(1610,53332622688309),(1611,596758434119235748101247860910),(1612,50780788098074475718909992),(1613,720663361822457991),(1614,87421443252359),(1615,12617996332616766644255),(1616,4169428086951623770150),(1617,64683729892291172672798752),(1618,87971199090823),(1619,1026920232118288516),(1620,1085495068914524333),(1621,12618036868861838041110),(1622,89467521238471766490513416),(1623,31133566480230643780583444),(1624,58337681405932862709162129),(1625,487302628465916385529092530473523625476100),(1626,125908847075529),(1627,1387137825308483604),(1628,7121303503347090104497),(1629,1855527031841275912),(1630,24092983358),(1631,1603340847884836900),(1632,9445818456959444656288),(1633,495449291499429973),(1634,1387141674270367764),(1635,1396151622304153622),(1636,508962287592579113),(1637,262470492037476332790507159556),(1638,14765695109),(1639,1400676115538296870),(1640,46733606707231),(1641,9187491980684071280793),(1642,3578916065323333632017),(1643,1013427027905642644),(1644,1612349146650796070),(1645,130881457479341079802462230),(1646,1535760461839351828),(1647,1396151622304178198),(1648,13208364209364596613161),(1650,1387144423049437204),(1651,169328482099220),(1652,486442092378890272),(1653,1153027618216861745),(1654,959354691829022867),(1655,1387155418836803634),(1656,869282149525799060),(1657,1013394038731186312),(1658,1067452079008948356),(1659,905316444102901908),(1660,495449291633631264),(1661,125908377215124),(1662,3615931166605422510100),(1663,2924853),(1664,1013416029299327124),(1665,170980635459634),(1666,6235715653377287422097),(1667,14295867540),(1668,28991782972),(1669,19647332235249081641074710),(1670,11806208975237504303121),(1671,56628540252207),(1672,140754200436965),(1673,968373436022988947),(1674,11363649242107862130708),(1675,229254684647484),(1676,13577312605486161862673),(1677,8560226109437932544153),(1678,9445746397715199697049),(1679,1117016417277452433),(1680,959366236768223379),(1681,117111142949011),(1682,1013429776953188487),(1683,8191322755910046236806),(1684,999917328065290393),(1685,27985092668),(1686,130305819279501),(1687,28412966877252667945951263),(1688,2150158272886700121074969509773318),(1689,8783305930102883478211016738119700),(1690,990909029500002437),(1691,34155954712645875041378340),(1692,1855518784765788208),(1693,31133566520765789206003734),(1694,53332622712864),(1695,125906229338245),(1696,106113677393950),(1697,981897982156111924),(1699,255046176679795867854066491414),(1700,3579082729299831758903),(1701,436900847075967007),(1702,855784545655709831),(1703,72846082459332233862955144),(1704,87971199082632),(1705,25502253121),(1706,227056735281214),(1707,508963389520199728),(1708,136905372770497),(1709,58035117751989548841205824),(1712,1035947774888738918),(1713,1067469673342738564),(1714,4169428086951019880501),(1715,1612398075589746789),(1716,10957829906074121445417),(1717,186922681647172),(1719,1441187619047645232),(1720,1013410532143865992),(1721,1878091761571389541),(1722,1035945575865442455),(1723,8892344063958235553945),(1724,4169419074803962888265),(1725,7932820615056929751176),(1726,132506520494249),(1727,981897982156013608),(1728,1603338098971279396),(1729,83568588398613),(1730,761196308224704657),(1731,7121262956101197283358),(1732,860288145685758111),(1733,6715263423305535332406),(1734,8264830478786853863454),(1735,48060446645931837617602590),(1736,6235720160275651002503),(1737,633883637721648075729028767897),(1738,633893309312749000191349375135),(1739,477902286077379497163677139081),(1740,596741507091464576815783280772),(1741,210014304714799),(1742,9150598493086273863839),(1743,8302039248048468779060),(1744,14094753659933145137199),(1745,1657386792527462447),(1746,14094348400291534848054),(1747,59379332825141),(1748,8301958181607116439685),(1749,10939957300),(1750,15033884768),(1751,1499288),(1752,1116979574845644865),(1753,46734747639828),(1754,47834460594196),(1755,9150485842614597361746),(1756,508963387439824934),(1757,9150485842614597378133),(1758,9445818456959310102673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695589,get4 s2695589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b22b3c4ed1a91 0x364c3b4863f15c2 0x2204378830112c2 0x13e44e98a870b56) (w 0x125c2b3880b0fba 0x1ac4ee4a99928a 0x1c5c2dd8a9118a6 0x36406f8aa3151a)) (q (w 0x125c25d82d90192 0x2bd46cb4a8d8ab6 0x624682811f0f1e 0x364c31f8a9095eb) (w 0x2bd406482d11546 0x2a340d281bb0682 0x3b421d887b0312 0x1f5c277850d155e))) (q (q (w 0x125c4a28a991172 0x156c0a080c1018a 0x1f7a168c4c7088a 0x2a2a21dc71501f2) (w 0x70427c88610192 0x1d7a222c86b0b32 0x2a3619884c79aaa 0x1f7a54cc56711c9)) (q (w 0x1ac4a28db31b1e 0x15b257ac4970e2a 0x2bd42cc85711ac6 0x22ea583c4a30a66) (w 0x13e45454a999532 0x37c5838a990b32 0x111416c80c901b2 0x2a2e060814105a2)))) (q (q (q (w 0x1f7c6c8843b0245 0x32406c8af48877 0x25143ef818b0876 0x7040df8a990a66) (w 0x50406084451516 0xeec20042d185a2 0x2edc02b81f28877 0x322410d82d904ce)) (q (w 0x111630a80810b46 0x316420284490875 0x2a2e4a287e08877 0xe344e8855710da) (w 0x125c0c5854b0802 0x13b44b24a998c2a 0xe344e8855711ce 0x2a6432486010802))) (q (q (w 0x5c41b98615092e 0x27446d9888293a3 0x49c0648373092e 0x15c02a821d09ba) (w 0x31641de843b07c2 0x196c22281a9037e 0x168c04086150c46 0x30425d84a305a2)) (q (w 0x1b043a542d18282 0x10f400c84f6888b 0x1bc453683ed150e 0x1c7c39389171502) (w 0x1bd42b280ef01e6 0x125c2ab83c3195e 0x25fc543443d8726 0x1bd6148895089ef))))) (q (q (q (q (w 0x1ba44f28bf30f85 0x125c1c983c30952 0x254624b89188e4f 0xc0427c8b571639) (w 0x27462eb841092ff 0x2542540c5670f71 0x3246da49518602 0x8640d38bbe9533)) (q (w 0x2a6443d82ad0642 0x254443189450fae 0xb6416a859f0c7a 0x16ec39388fe92a3) (w 0x12a437887690c4e 0x25fa393c4970726 0x125c4a887271522 0xc0430a82d10182))) (q (q (w 0x50416c80c905aa 0x21a42a28c388e4f 0x12a437489171502 0x1c9c3d984970726) (w 0x30416c80c90f76 0x1ef2254c2d10282 0x4446d1443d887a 0x15e416e86348223)) (q (w 0x1c7c4f289370e9a 0x15162ab85d7197e 0x1c9e36f8a33124d 0x6a4062843d0f55) (w 0xb4406087b30c2a 0xb443dd81410952 0x12a611c85f0887b 0x15c42b680351ac5)))) (q (q (q (w 0x7044bfc2d912a3 0x128c21e8a818b32 0x6a40b0443d8282 0x15142bc816184f2) (w 0x16ec1aa833113da 0x1f0c3d685d70aae 0x15163d587bb0f7a 0x1bf61e581e10df9)) (q (w 0x2a6615f8c790c69 0x2f544bb86410a89 0xb4406084970c2a 0x15160a0843d0b46) (w 0x269a57ac6150f79 0x26543b8891f180e 0x1eb431f8976934f 0x178c2eb87c3134e))) (q (q (w 0x330c07780f315ea 0x31424b8aaf0a1a 0x3043d58141087a 0x151416887b909da) (w 0x15b41d28a2c8a8b 0x2f5416a89a78ae2 0x1b8a57ac1c10b46 0x13b427046e38b82)) (q (w 0x32457a81c10f72 0x10f4168849710c2 0x1e120a0c5450282 0x3242378129032a) (w 0x2ccc4e7866100b6 0x125c42988a10aae 0xb4654b88511092 0x210a21ec0f90ea9)))))) (q (q (q (q (q (w 0xb442c6815f13a6 0x213c4ae88590b76 0x2144424885b092e 0x30442087a90ace) (w 0x48a168c1411092 0x3cc698897d17d6 0x1dc40c580ed01de 0x1f3439385190a2a)) (q (w 0x251419885b7124e 0x210c42988a110b2 0x125c0af861512ba 0x213a270c5991092) (w 0x3143d484e10ace 0xb4442480c11082 0x2ba2168c14110b6 0x25143e6818b0dda))) (q (q (w 0x168c24b815f1086 0x5c4615884289c3 0x3b43e6812712aa 0x13b42868aaf128a) (w 0x198654484a48a8b 0x2042708545109d 0x504060884110b6 0x3060a087a905a2)) (q (w 0x22ca0a0c0551469 0xe942b742d181b2 0x28cc53644e18b96 0xefe28c83bf132a) (w 0x36822a2cb0b0181 0x3e438e47278666 0x100422483e0939f 0x17b463a4a3387fa)))) (q (q (q (w 0x70c1d6856e8bdb 0xeb42b84a358b36 0x3fc1e24a898386 0x2abe5d987dc878b) (w 0x29763148a5d1225 0x2e8a583c4ed0a1a 0x125c4ad4b1d997a 0x272e4e58cee92b7)) (q (w 0x86c133c26703e5 0x2c3465d4b33843e 0x26d25abc5d70786 0x1722273c4f509ce) (w 0x1da450342238446 0x125c06a84a70de2 0x17ac5514b5b89da 0x14dc27684970fd6))) (q (q (w 0x1ba44be89370e1a 0x14342768497094e 0xae44e58bc28bd7 0x18a449c84da9397) (w 0x2e665cc88749767 0x15525f5cadf0fd1 0x120c3054c07890a 0x31362f588ee9857)) (q (w 0x2c9a629c72d1761 0x163447f4b278a1a 0x69c10c4c798b3e 0x25dc45d41a7834a) (w 0x330e2cc8622995f 0x2e200dc01b07d9 0xa5c11a4ce3813e 0x4043f442978546))))) (q (q (q (q (w 0xcb6194832c8547 0x1c6a544c59b1511 0x22f2682c0f901fe 0x16640af4d4592ee) (w 0x35761a083789a93 0xe6c6afc9e50079 0x35a4165839f0d3a 0xe6e15c81b10aae)) (q (w 0x7fc33fc1af0cfd 0x13dc29b4d6384f2 0x35b6236867689ef 0x363e2c3859111e1) (w 0x365e435859110e5 0x3686431859710d5 0x1ca438f868f1abd 0xae42ab81b10ac6))) (q (q (w 0x48c0368d5a9abf 0x356e63e8d05024e 0x23d2698c3811a61 0x6446ae4da38cca) (w 0x36ce0c887ca9abb 0x213c42c8bd51091 0x37060c08c609b7f 0x15c26e1c06d1165)) (q (w 0x8726e2c3ad0396 0x277a6e3c9df1342 0x1e944efc8010102 0x1cc439b803c9b93) (w 0x1aac35787210d1a 0x372e15c81b10aae 0x2e1a6e6c7791635 0x34ba6e7c1510116)))) (q (q (q (w 0x241c2a24d2f8a36 0x374e1a287e89ba3 0x4c004800f0e2d 0x375e2778c609bab) (w 0x2c62227c527089d 0x1dc6e14b19853e 0x33bc4ba82ec9b87 0x30ba4bac2b90662)) (q (w 0xcac3374dd98662 0x15b26edc6370c66 0x18644394ddd8afe 0x2d3e5a78cbe9bbf) (w 0x1f3a6f0c101024d 0x28ec4e14de3866a 0x175c3404de585da 0x375e24b8dd68d03))) (q (q (w 0x124c47d4de78a1a 0x124e2d885b317ca 0xb1a2d9c2b919dd 0x1741014be58356) (w 0xcc44c182c880bb 0x19c4594de98572 0x34b621b8d2c9bd7 0x13821e2c1010789)) (q (w 0x65446044e18b26 0x29061c28a409183 0xb7a1b2c3651971 0x243403242df8702) (w 0xdb61c1836c80cb 0xf9a054c00b0151 0x2c052438189f2 0x32e60c48d92814b))))))) (q (q (q (q (q (q (w 0x8aa371c5af0dc5 0x3cc37e422b8b5e 0x2a6619b8a988dfb 0x2ce201ec1b10079) (w 0x5cc4554b398706 0x108634c84209157 0x34aa382ca410e09 0x103c0524a418636)) (q (w 0x13e0c4804e814b 0x2a7a5e0c1711781 0x270c5a487790c1e 0x18466549c38bae) (w 0x23a42a2446588ca 0x2794346803c953f 0x21746d0815e9b27 0x37b64f28ce09b43))) (q (q (w 0xdb26cec5211b39 0xb421b6c5dd0bae 0x62c1368b691146 0x192c37442d18202) (w 0x11941f6464b8de6 0x1b0c1fd446587d2 0xc41dd46c38252 0x51e0a383609bdf)) (q (w 0x2ca61e181db1651 0x4a25cac1db1729 0x1cc417a454b8a96 0xbd637f86fb153a) (w 0x230a21ec0ff0879 0x153a37dc7c30102 0x6043bd46ff88fa 0x149c04f816c9be3)))) (q (q (q (w 0x37d61878c2e9be7 0x8d24c5c98b0985 0x1204200426984d2 0xc1c18b86949bef) (w 0xc5e21283b8860f 0x105c00780130711 0x130a20bc3b5075e 0x66a1c1c383070a)) (q (w 0x31415c81b10356 0x1274262419b85b6 0x127c4d643858a2a 0xce40ea8a4c8987) (w 0xa341488782898b 0x36c0708752935b 0x37ee04d80b49bf3 0x2d1a09ac0750269))) (q (q (w 0x3cc5fa4dfd8ef2 0x18dc25f855897eb 0x195c19b863505ca 0xae45fa89370cfe) (w 0x1d640d182ce897f 0x156634b8c208347 0x1d6606580d10cad 0x324102869f059d)) (q (w 0x1a7e093812300b6 0x4e2183c759060d 0xae409c47599306 0xe761ce86229307) (w 0xf2610c0db0e39 0x1a343988d1501a2 0xae435586af1392 0x37fe1c68c0a807b))))) (q (q (q (q (w 0xcec0788a751265 0xe46231839094eb 0xd42700c49d0805 0x21721a8c2250452) (w 0x305468a4e03861e 0x32fc394868f0cca 0x76c15c81b11abe 0x21e648d88788e53)) (q (w 0x1cae5d8872b1591 0x29ec173860d199d 0x333e67f82ce9593 0x159267fc1db1761) (w 0x29d26afc1b3072e 0x12746654a758a36 0xcdc6b1837a9997 0x1cc45314d63864e))) (q (q (w 0x381e0ed8cff1c0b 0x154a3abc28b0ead 0x1b7a704c47b0a4e 0xa7c01346df8c22) (w 0x27c0134e0b844a 0x24ac29586369c1b 0x9a295c33b01e2 0x2942495c0b704a6)) (q (w 0x8d2528c539064e 0x5dc3e5429f853e 0x2dce5b987f09c1f 0x29fa295c51b0a55) (w 0x255a1c1c3830986 0x382a2ecc5d90792 0x6a42b94a7f813a 0x17dc102838d0b72)))) (q (q (q (w 0x19de14780630cee 0x3022705c0710e2d 0x3846104e118bae 0x384e08089549843) (w 0xea4040859b0801 0x24c607789309c2b 0x15da671c47919c5 0x221225ec60d097a)) (q (w 0x209a70bc7bd03d2 0x12c1fc4db39b66 0x3943a84e198802 0x2c34170857c9c37) (w 0xed42b942e193ca 0x1f044454e1d8396 0x387e286888510f6 0x388668a83070271))) (q (q (w 0x388e187818314dd 0x76c67f8c410ccd 0xae41988e229c4b 0xcc44124e278362) (w 0x48c03889ce9c53 0x61c64e8c210252 0x38ae3ce87e7139f 0x6c44ab89e70d31)) (q (w 0xc6c53946998b62 0x179c5664e2d89e6 0x179e11284050906 0x2afa0bec30f02f9) (w 0x2b3618a818309e6 0x1b720ecc1d503b1 0x38be486865109d6 0x24dc3b585ed0c69)))))) (q (q (q (q (q (w 0xb246f4869d0cca 0x66c16345ed8572 0x38c615c8a9d0cca 0x8d237fc5270dfd) (w 0x5a46a782fd0552 0x11ec58c8df3013e 0x77c58e4b19832a 0x1a843164b1d8672)) (q (w 0xc6c06a84f90592 0x327e28d8c9e8c5b 0x2efc13bc31f04ed 0x2f0a719cb7116aa) (w 0x2dba66ec0d519ba 0x1c846054b6f84d6 0x38de1c98c0a9c6b 0xf7271cc0850251))) (q (q (w 0x3312224c449001e 0xc143674e3b81aa 0x23443b94e3d8626 0x2c6c2eb8af70ee2) (w 0x2122468c5bb0aae 0x5271fc78500fa 0x1f403b877d01f2 0x1e3c07c8e0a802b)) (q (w 0x48c65280150fae 0x8b415b40158252 0x13fc258422d8452 0xc645f242b7882e) (w 0x2f960e58ac48f1f 0x8ba191c1330645 0x24e43f5422f8662 0xc9c57d4e0b940e)))) (q (q (q (w 0x18c1ac820495f7 0x24e458d43598516 0xa342054e41940e 0x10142128c969c87) (w 0x268440485a4992f 0x169610b821b055a 0x16442b88cf50ad5 0x39162cf81a699eb)) (q (w 0x1a4a0d3c2ad034d 0xe942e84e478d9a 0x89c61a4e498ada 0x1c2261ac231034a) (w 0x2f544ef880b1c4e 0x389e6208cfe93bf 0xc4469c4e4b85da 0x202c13c850d12d6))) (q (q (w 0x392c3f6895d1c8a 0x18643a4496b8662 0x3400380111a73 0x1c00889de9c8b) (w 0x25ac400859d001a 0x185c403871b1c8a 0x1c0068c350eaa 0x1854409496b8022)) (q (w 0x25ae410896b1027 0x2fa417681e10371 0x1b0454e86650cce 0xcc415c86270ed6) (w 0xc4430a874f1c8a 0x203c2c8856d0b72 0x1c6c3fd81a512d6 0x30d43aa8617100e))))) (q (q (q (q (w 0x44003800d1042 0x1c6c20a8e448373 0x208461a87550ff6 0x20740088007001a) (w 0x208440987a50372 0x1fee0d289408373 0x12ca4b5cd070771 0x331406489df9422)) (q (w 0x62407581229423 0x4425187a50372 0x22ca61ac2c5000e 0x440038e4d8c2e) (w 0x1c008873d001a 0x1a845034e4f801a 0x1e9409182b918f6 0x246c17687088d43))) (q (q (w 0xdf434e8327042a 0x57c1928c7b06f2 0x49c350880b0c82 0x4411388210246) (w 0xb14118800d000e 0x1e943e481890572 0x274440e42318372 0x57c6e481a71016)) (q (w 0x31ec61b41a78372 0x76c34e87ed0b32 0xf8c1e18ac9161a 0x1a862eb82b9000e) (w 0x1c240ed86e117b9 0x20042cb85a30e2a 0x3400380110d42 0x351c38b46a18572)))) (q (q (q (w 0x167c2ce87150e12 0x44350871d0b22 0x22cc15c800d000e 0x3b400680070022) (w 0x203a118ce4f0462 0x1f041068801144e 0x69c286881d0e12 0x57c311880b0c7e)) (q (w 0x1c00882311042 0x393c0dc81a5001a 0x18fc7248570834f 0x203c40088190b2e) (w 0xb9c53d8dcb0786 0xae40dc81a5044e 0x30d2113c1db092e 0x200c384822701da))) (q (q (w 0x3400387c9034e 0x3722113ce4f0022 0x1512118c3e30b46 0x200c7278227102e) (w 0x202a0d3c821034e 0x37f4403422795be 0x1c241768617153a 0xcec00680070022)) (q (w 0x6e432082268d43 0x207464784c8844f 0x3c428d83c30e2a 0x188c40385990b3e) (w 0x8c438b82270c2e 0x3400380110d42 0x4400388b3034e 0x391445941a7801a)))))))) (q (q (q (q (q (q (q (w 0x340038011034e 0x185c5848806834f 0xb6406489411006 0x20845b98301034a) (w 0x69e3d281a70fe2 0x1d3a113c2b106f5 0x69c4094231834e 0x1c00888b30d43)) (q (w 0xcdc31a46e1801a 0x1f2619c86e28f4b 0xf362bc83cd0aed 0x1a8a2bbc4f30c55) (w 0x203e15c869d1b26 0x2d7a409c64112ed 0x1c11848178322 0x17c2003c011001a))) (q (q (w 0x8c62dd85d7101a 0x147c40ec4fd0aa1 0x278e08189e2944f 0x342a53dc1750fa9) (w 0x1582586c2b90622 0x2a746e643e587ca 0x30d62cb8a4496e7 0x101c1c485e91166)) (q (w 0x138c38a4c7b8dc2 0x10342098dd518f6 0x1d4263dc6e1080e 0x1dbc2d183fd0102) (w 0xe2c1c48c7b0e12 0x101c20684131baa 0x2e043a84c7b8dc2 0x1c1c0608719191f)))) (q (q (q (w 0x393461383891a8f 0x1b84203840d0826 0x323a63dcc7b0eaa 0x18543a74c8f8712) (w 0x1d7c4f28bdd1b27 0x1c5463d870915c2 0x104c6ea876f186a 0x1b841c48407081a)) (q (w 0x104c3b78d390bd2 0x2f763708407081a 0x12c463dc4f90e31 0x2f74370838909be) (w 0x37262cc8a4497bb 0x309c1c482c51a8d 0x104c203840d1c9a 0x1b846474d478dc2))) (q (q (w 0x119263dcc7b191f 0x3cc0778d310ce2 0x2cbc28c8515092e 0xf0c0ed8c7b0f82) (w 0x18643a486150e9e 0x351c3848c8f0e32 0x3934613837f0e0e 0x1b842098407081a)) (q (w 0x2c2c3aa446597ba 0x10347268c2708ca 0x19c63708413080e 0x287c4f2831b0339) (w 0x101c2068e4d184e 0x11943aa86e10826 0x101c6e4871517ba 0x364c2f486e10712))))) (q (q (q (q (w 0x1dac699875e833b 0x16043a785d70c52 0xc6c3fc86c7148a 0x12c425a84df0192) (w 0x393461383890bd2 0x1b842098407081a 0x19c438c84650eaa 0x6765ee819d0e12)) (q (w 0x194a338c5d70d4d 0x674459465389be 0x149c0c580a4833b 0x1c260bc89988d8f) (w 0x125c25286eb0781 0x6860d08a448783 0x123c11f46eb87f2 0x25342f9423f8c86))) (q (q (w 0x12d22f9c5bb15c2 0x44434b499981c2 0x1cf2088c30b063a 0x1cf234bc0d901be) (w 0x1cf263dc0fb020a 0x1cf2647c07100ce 0x18aa699c06b00ea 0x257c5f14d47923e)) (q (w 0xf9c166495f8c56 0xc6c66e43e793fe 0x1c844bd84a499bb 0x25ac5c0497b92fa) (w 0x91c128844c92d7 0x135425a444d844a 0x2b060ed8ac089ab 0x2b22537c31114dd)))) (q (q (q (w 0x35ba564c1db0786 0x13fc6034d6f851a 0x364e0198810980f 0xd8a1d0c4190741) (w 0x344220cc31502fe 0x18f42a64d118c7a 0xeac4cc4dc988f6 0x293c0ed89e89333)) (q (w 0xe5c40749e98aae 0x4e615c813913d2 0x28d42008481148d 0x110c31a49e9875a) (w 0xfc49b8e2f132a 0x13ec35d80210196 0xd745378a711a16 0xcc415c8a1d157e))) (q (q (w 0x14946934a35862a 0x349e06487f2948f 0x1f4a6e5c1791a19 0xc544af4dcd80fa) (w 0x3126624869492bf 0x18a22e7c5cf1855 0x1434539413f827e 0x306c1e880089857)) (q (w 0x1dc448f8d529837 0xebc66b4d538b76 0x102e198840a99af 0x28de031817f146d) (w 0x154423d84fd1a85 0x37566038d9f0aa6 0x1b5e11886d71aad 0xc0419384c70c4d)))))) (q (q (q (q (q (w 0x1b5c13c837d06f6 0x11ec00746d78b76 0x12c42a9875509fa 0x30dc1dc8d9f01b6) (w 0x1b5c42c8bd5180e 0x190430a8bc710a6 0x367e428818b1086 0x375631e818b1ba9)) (q (w 0x15442aa8485125d 0x214412f884c9bfb 0x37544258d110c2e 0x54c0c58dfd09be) (w 0x123c3c2806308ba 0x257441184891092 0x2b4e0bf8ad29c5f 0x391618a8c911329))) (q (q (w 0x2db442881f910a5 0x2d7c4268d111b7e 0x208c42584df1c5e 0x17a44ae8dd51bfa) (w 0x2d7e0c581530a66 0x32442885bb1545 0x2104429826d0b02 0x375624b80bf0f82)) (q (w 0x162c42888d110a5 0x37566ea88490b2e 0x21640c585530a12 0x188c060882316be) (w 0x37f630b884d10aa 0x21540608dd51045 0x229414785f29bab 0x122c2c588510f0a)))) (q (q (q (w 0x17ce42c845d0b2e 0x210449881db165d 0xe3c1ca86190dba 0x216442288530782) (w 0x212442a80c11046 0x16046bc8850871f 0x14642f98849071e 0x2d7c42c8dd50a2a)) (q (w 0x188c0608823092e 0x117430b884d10aa 0x2a34570438f9bfa 0xdea1cac8511b3e) (w 0x210c1e0c775134a 0x338413c828d0e62 0x16644508823167a 0x214c45283951032))) (q (q (w 0x212c30c86151082 0x188c30b884d071e 0x21640c58855108a 0xc54117438f96be) (w 0x16066a38742872b 0x2c042f9ca3b17dd 0x2d7c3e68617109a 0x2104661882303b6)) (q (w 0x269630a88530c32 0x2a3614683150815 0x18644208cc31046 0x164442c861510a6) (w 0x9e439883c0965f 0x22944508b3d19c2 0x210c4eb8617109a 0x14cc42a8845165e))))) (q (q (q (q (w 0x1864420861510a6 0x21642cb8cc31046 0xad43bc43c18b22 0xa3449389c3167a) (w 0x215442289a510b2 0x214c661882303b6 0xcc430b884d0c2a 0x57c42186191082)) (q (w 0x336450b42b58782 0x30d21e0c5d703b6 0x1b3a4d2c98f0752 0x17c417884cb083a) (w 0x9e414b80ed0bea 0x1ec534821d024e 0x18340e981df032a 0x3464338857d0f0a))) (q (q (w 0x212c4d288491142 0x215442287f10182 0x1dc448f85d70aea 0x21343ba87471462) (w 0xf0441185990c2e 0x1de454e87730e5e 0x19044218331124e 0x77e15a863d10b2)) (q (w 0x77c14bc6191081 0xcc67941df8186 0x9e4148821f0f0a 0xa445e642b580ea) (w 0x2b613a80ac8783 0xa5a13accbd17c1 0x210c1aa8ba303b6 0x188c31e885902be)))) (q (q (q (w 0x2d3a20ec1df10a2 0x1d415a821b0352 0x2e8c0e9841d1046 0x216445285bb06aa) (w 0x77c42886230c7a 0x1854429815f1086 0x107662d8852856b 0x216444c84451b95)) (q (w 0x18c0bc841d0b0e 0x107619788490516 0x1116094802f0175 0x1e140ca8071091e) (w 0x9e44ae88230516 0x1d943918e368fe3 0x384315884b1387 0x6544298129062a))) (q (q (w 0x208c3c2858d00ea 0x21642dd828d0522 0x77c42882b50fe2 0xc5454b8a248fe3) (w 0x214406480e11096 0x1c45c88784944b 0x289442487f10252 0x77c26f88510b76)) (q (w 0xc542c08898944b 0x16ec51281950f0a 0x212426f81df10a2 0x289655384188b03) (w 0x288618a83351441 0x20543c281791889 0x2d7c3e6833509be 0x29543bc4a978c7a))))))) (q (q (q (q (q (q (w 0xcd454b85090c6e 0x216431e8b5f0f9a 0x212426f87f10b02 0x1fc630c8ba48b03) (w 0x185c4218641071e 0x16044eb8b6909be 0x1b5c429438f8a66 0x24e457045818c2a)) (q (w 0x275a54bc91114ab 0x8c24afc17112be 0x21441468aa7862a 0x190436b4b2f83be) (w 0x14cc4af8b2f1086 0x214c2d1882309be 0x167442c85bb0b16 0x77c42882b5071e))) (q (q (w 0x22944c888a6871f 0x208c429884b0b76 0x168c2c58d3510b2 0x77c42882b50b3a) (w 0x18542d348a7871e 0x229c15a81df03ea 0x18342da495f8bd2 0x2b843b287230ac2)) (q (w 0x28be5178e368ac3 0x287c597c6171099 0xe3c669884306aa 0x77c42888a71092) (w 0x208c15a858d10a6 0x6542224b9192be 0x117423782790f0a 0x2e442848bf915ee)))) (q (q (q (w 0x208c2c6807510a6 0x77c42885bb12be 0x11164538849056a 0x7e22c6c38f1999) (w 0x2124428895f89f2 0x161c429895d1046 0x212c15a844510b2 0x2e460ef88a70b1a)) (q (w 0x5c44eb84f91441 0x147c6a184850aaa 0x212c5c8884d0a46 0x1f341c785330b1a) (w 0x111442c863d16be 0x1c24694884c8b1b 0x1e1420e828b1082 0x372440a884307ba))) (q (q (w 0x77c428858d19a6 0x161c453838f0006 0x1f344ae8823056a 0x111442c863d16be) (w 0x214c0fc8848856b 0x43a1c7c5870b3a 0x2b8442987650b16 0x208c1c7885911a2)) (q (w 0x215442584970182 0x2fbc7138dbe821f 0xe3e29981db11a2 0x51436b81751085) (w 0xe3c411895d10b2 0x24bc420861510a6 0x214408784ff0c32 0x150426f850903be))))) (q (q (q (q (w 0x2cbc2a086230a86 0xf766a98994821f 0x210c4eb86410b01 0x77c428853307ba) (w 0x139a1eec2970a12 0x6546de441d8bba 0x15061458708888b 0x21345b6838f10a5)) (q (w 0x10a42428d430a3e 0x14240ef88510aaa 0x2d7c3e6895d1046 0x43c1ee88590c7a) (w 0x26544cb8dca8a87 0x14cc19d854313ae 0x1f344ae88230a12 0x18f4222878516be))) (q (q (w 0xa5c08783dd10b2 0xc5427c8a24821f 0x6543c282910b76 0x214466985511086) (w 0x212c42c810f03be 0xc541488a2487bb 0x14cc4eb81950f0a 0x150e0ef88510b76)) (q (w 0x21442dd89d50185 0x150c2a9845d03be 0x21641ee84df021e 0x150c5d089d487bb) (w 0x77c42885bb021e 0x150e30a885310b2 0x12c421283f50771 0x188c2a184df0a9a)))) (q (q (q (w 0x43c15a81df07ba 0xfd607e875487bb 0x1864420851b071d 0x2db44298617109a) (w 0x257441181df10a2 0xe3e1ee8b5f0f9a 0x214a1eec10707e9 0x133c30d83bd0b7a)) (q (w 0xc5437a43dd87ba 0x5c40ca87cd0f0a 0x2a9a1fac12712a6 0x228403e8081135a) (w 0x214c1aa88a512ae 0x190442183dd109a 0x43c1c7863d10b2 0x10960ef8851056a))) (q (q (w 0x208c13c85a30439 0x210419881db1aae 0x74c21283f5133a 0xd544ab8ba31142) (w 0xf744268853114a 0x18f442c86411086 0x77c42882b5021e 0x3282087c615071e)) (q (w 0x127c68141df8662 0x2c6a15ac2c10e7e 0x1ea21c7c6cd1896 0xf76427810f821e) (w 0x1282073c00301cd 0x27ca1faca9d0e5e 0x13e44ea4425866a 0xa8615081d0893f)))))) (q (q (q (q (q (w 0x279439183e512ad 0xf962ab875f0eca 0x45638589370229 0x1e1427984710a76) (w 0x3702250c1710326 0x36c42584ed092e 0x38fc03680c917ba 0x21240938b690246)) (q (w 0x15362388a0c8a87 0x3840bb843d0f99 0xe8c152443d9096 0x1341fd80b9016a) (w 0x14ec5ee845d00aa 0x2c9c425843d01c2 0x38fc6a881290192 0x3b408a854d0f0a))) (q (q (w 0x213428684a10a86 0x212463b88590c2e 0x1a2c29b411589e6 0x1d7a21ec4ed054b) (w 0x762250c76b19b6 0x11ac1f84543857e 0x1de41fa877287e3 0x4543d443f58c6a)) (q (w 0x45630b884d0822 0xe0c700458190b6 0x357c6358383921e 0x34ec399871f14c2) (w 0x21342868cff0c26 0x164442885570c2e 0x18fc63b86231092 0x76c2c088a50bc2)))) (q (q (q (w 0x216c42a88450aea 0x2daa061c85b0186 0x30c14b45818c7e 0xe3c1e640c390b6) (w 0x161e4f28937071f 0x214c2f488a50229 0x216208ac85b0c2a 0x30c41181150fde)) (q (w 0x270c31240c390b6 0x16361808c2a822b 0x188a366c2850bed 0x30c1ee46f58b16) (w 0x2eb431b40c390b6 0x2b622c80ac87bb 0x270222cc3ad1465 0x26c0b447098a26))) (q (q (w 0x19a60ca866882d3 0xa6c0c6809d1255 0xa6e0818954831b 0x309232ac2bf0ca9) (w 0x101429747558a16 0x18cc22083e88a5f 0x37ea1f4c51108be 0x117c29b478580ce)) (q (w 0xa8410d45118a22 0x146c54b42a1843a 0xac432188fc8f53 0x243c46f86dc8f9b) (w 0x2f1236ec50d0bc2 0x38d43a1482381c2 0x64c15880ba9083 0x212e4d785ee908b))))) (q (q (q (q (w 0x39a428c643180d 0xbf413440e78016 0x175c42085f085fb 0xc421883b69083) (w 0xbe412482688063 0x9a60c18d3c8493 0xe5c24e8c0f0db9 0x31ac2b2890f0992)) (q (w 0x1dcc3908a310e5e 0xf0c2ab850d0ee2 0xe5c00d43b78822 0x31ac01f849d0dba) (w 0x2ec448786b90992 0x1c8428683c3076e 0x1cbc36a8a310ee2 0xe2200dc5570ee6))) (q (q (w 0x1c7201fc571158a 0xfc0e583b7833a 0x72c1d98572807f 0xc601885728767) (w 0x21322b2cba91791 0x337236ec8c71486 0x234c470871d892e 0x2354521885a909b)) (q (w 0x36c070840c90ab 0x13f427f8d7e90b3 0x229606e8e1a9143 0x22ca453c28b0831) (w 0x100246fc0db01c2 0xe8e1d188fd8906 0x14b2497c52b0fb1 0x189a296c4050812)))) (q (q (q (w 0x265e189835b047a 0x267631b82650c65 0x26b627e84ff0edd 0xcc418a8abd06b5) (w 0x26be0848c7a86b7 0x37ca452c0e31149 0x6246c849c1831e 0x105654184149387)) (q (w 0x38ca2acc5b10ab1 0x10bc64b49d78c86 0x25ae071896a93e7 0x2c624bdc39312f5) (w 0xc545124a0d8a4e 0x27a603c89e89443 0x3302512c1731b9d 0x26a2521c643032e))) (q (q (w 0x2a0e0cb8a4309ae 0x10142824aa78c86 0x2c6623d845a958b 0x24f2597c009076d) (w 0x293c4734b5f89e6 0x3fc0ce4b6b91ca 0x49c47f8d51178e 0x22143f08c770312)) (q (w 0x185461c84db123a 0x281c4294b918102 0x214a5d4c5331c2e 0x2ba407680e319be) (w 0x32445c84bad96a2 0x30144ac830109be 0x37625e2c61711b6 0x14345e28853061e))))))))) (q (q (q (q (q (q (q (q (w 0x185c46d861910da 0x23fc0a288f0978b 0x62c4ae8cb50fc2 0x5c45e288e70a92) (w 0x185c46d861910da 0x1aec4df87e0978b 0x38c48d80ff10a6 0x2ba45e38bad0e9e)) (q (w 0x21b45e28b511aa2 0x2ea2429c0810c32 0x204c4738b911272 0x185c46d8853110a) (w 0x214e45e87bd1a8a 0x20424dfcc0103fd 0x25146a04b9181be 0x2eb606f82d29753))) (q (q (w 0x203c00e8019073d 0x76c6b487610402 0x660d885570572 0x641cfc61910c5) (w 0x344445e83011176 0x20b4400858116aa 0x24a25e2c18b0c7a 0x76c1988a1517a2)) (q (w 0x22f430c88630572 0xc440c5863d105a 0x2db65b68bc510f6 0x125c5a286ed194d) (w 0x26e468888b510f6 0x2db4424839d13ae 0x2d1631e88010316 0x194434a84e90359)))) (q (q (q (w 0xafc2bd83cb0cae 0x1c8437287310e6e 0x1aac35785e10bc6 0xcec28d8bef1692) (w 0x125c5a282b50fae 0x22ec0ed88b50aae 0x3444416839d1372 0x223c45f895d0c7a)) (q (w 0x22d4454896a8af7 0x26e445f80c11986 0x76c17547379092 0x26e439b882d05d7) (w 0x22a6424857b1186 0x22d445f80c1136d 0x222456c81e292d7 0xa041448043126e))) (q (q (w 0x266c11885bd0ebe 0x218418a88bb16c6 0x22f42eb896b01c6 0x21ec45f81f50c2a) (w 0x212431e88c30c82 0x190418a887a90c3 0x22f4205839e92d7 0x20b4146896b0c2a)) (q (w 0x18f443d88c310c2 0x1304482439f8c82 0x2cf4314875f0942 0xde45dd830109f2) (w 0xc9c198887b04e6 0x1f5c2eb818b07ea 0x76c2bd88a91186 0x20b41ce88bd116a))))) (q (q (q (q (w 0x26e439b88630c2a 0x22fc400839f0c32 0x34321cfc849111e 0x12c52344a182fe) (w 0x40c4f1818b024e 0x21742de886a8af7 0xbce17985588e6f 0x98e13182650af9)) (q (w 0xe861f783a107d9 0x154a1f7c5211039 0x169a290c551084e 0x1f9240ec481090a) (w 0x9e410c47e5892e 0x8ac21085f10352 0x10860ca8d848457 0x1b0c26684511ae9))) (q (q (w 0x1f42a98555024e 0x1bd440c81950916 0x135c562853088a3 0x9d2266c5530aaa) (w 0x175c1fa42758bae 0x27bc3e946f583b6 0x218627e8cb49093 0x70440489a10431)) (q (w 0x9f6498827c911f 0x8040ff828f00c9 0x7fe31f8b5480cb 0x22a61e580f31659) (w 0x25624b5c58907c1 0x126c698499b89fa 0x126e25684a70932 0x242253c1071125)))) (q (q (q (w 0x164c36140918856 0x95c21b85d2895b 0x174e286899c886f 0x189a20cc2910831) (w 0x1b0e182832b182e 0x15e2449c193141d 0x16d22bcc5db03ae 0x12e22edc5c509ea)) (q (w 0xaa414f43b18762 0xaa627c835a853f 0x210a4dbc3bd0b79 0x43c42780c3159a) (w 0x315c55540c3852e 0x492087c3130506 0x2fb20f6cae903da 0x2b24307861112e6))) (q (q (w 0x13b424b84a4852f 0x9a628682689087 0x1b8a427c4f315dd 0x35dc0e649738bbe) (w 0x13841d2878d0bce 0x30c42d45e78b26 0x13c460e85368187 0xac42468b9a90b7)) (q (w 0x1b362e186cc93df 0x2e1216fc02305bd 0x1240f9425784ae 0x114e22985ac941f) (w 0x27dc09180d90e79 0x54c3ed8a4b193a 0x112c05245ad8312 0x2e4059842b0922)))))) (q (q (q (q (q (w 0xb5a059c09b00ce 0x32743ed442b81b2 0x11ac46384ed14b6 0x201c587863f11c2) (w 0x219c45b88d70326 0x64c03387c70c32 0x5dc38488668923 0x137c3e3c9f7135e)) (q (w 0x38c52589590246 0x144c21e4a478326 0x10ac091830113ee 0x64c525873d01b2) (w 0x11ac2488a47118e 0x2c3c45b863f11c2 0x124646b8193100e 0x9c458280910171))) (q (q (w 0x24655283210492 0x13bc1938a9315dd 0x1f6c0bb80e3118e 0x34da124c8d70b5a) (w 0x238441888db0352 0xac4155861505aa 0x18641be886704f2 0xc9c04882490c82)) (q (w 0x323c0c980df100e 0x1174595409181b2 0x5dc54b870911b2 0x224c3ed8a9300aa) (w 0x235c24884f30b5a 0x18fc320886711c2 0x323c0488b0f0c32 0x37c39e88070326)))) (q (q (q (w 0x9dc1bd409181b2 0x238a124c63f06f2 0x18fc47142778f16 0x1a3c4df427784ee) (w 0x339a0eac1d5153a 0x2a94061449181aa 0x1e2e40480c28b5b 0xfd2404c41f1535)) (q (w 0x291e19889bf83b6 0xb4a52dc97d0955 0xd1c1a08aa5038e 0x15fe2bf8ca8868f) (w 0x110c4da8d9b183d 0xeda54bc6370c6a 0x13fc1d84a9b81b6 0xb0616085428763))) (q (q (w 0x150e276831b0e1d 0x2a963f38c770fad 0x224413c881b0031 0x2aae1cf81971037) (w 0xddc193803d1499 0x224413c80190602 0x2b16416837783b6 0x6240c0858d03fd)) (q (w 0x20044a287d7189e 0x26e445c84ed0c7e 0x2b14061839d116a 0x20b42c088bd1556) (w 0x188c2c888bb0b3e 0x230c30c88630c7e 0x20f41bb88fe8b03 0x20644bb858b11ee))))) (q (q (q (q (w 0x11821bbcc770c46 0x343c13c823d0b8a 0x22440ed87290032 0x6c451444618572) (w 0xddc32088ed0572 0x32522c5cc7710e6 0x200628987d78676 0x19044768189154a)) (q (w 0x26e62c08c7706ee 0x6a43f380ff1665 0x199449b82cd123a 0xc6c503876b0ebe) (w 0x2d4406488730572 0x168c37d861515d2 0x1904476858b107a 0x31dc43989b906ee))) (q (q (w 0x1b464d458b8b02 0xae45d381228df7 0xedc03b84589557 0x1f9c37d8aab01f2) (w 0x32543b5833b0cca 0x2384286831b140e 0x23dc30a85970c2e 0x190447689b90b16)) (q (w 0x160463b887306ee 0x116607c83b686ef 0x1904476458b8df6 0x23846538b5f1032) (w 0x31dc06c80fd15d2 0x2d6435680969373 0x1e740ed88f717de 0x1904228883d1032)))) (q (q (q (w 0x13e424b88ed1026 0x324339851b16be 0xedc2538ca511c2 0x23fc481890d1372) (w 0x30c63e8c770c2a 0xb5204bc33b01da 0xdf41bc8b31138e 0x23b440986411032)) (q (w 0x329447080c9164e 0x234c1db84f9094e 0x31f463b8c050856 0x10ac18080968857) (w 0x3b40618c7710e6 0x1bec0938097954a 0x10ae2c0837700da 0x364091858b012d))) (q (q (w 0x30c63e842b076e 0x25e2c08c7706ee 0x2434455831d0c51 0x1c24234833b0a26) (w 0x247c3bc867d09e6 0x23821bbc91d0ee2 0xddc5cb842b8c2e 0x624476879d154a)) (q (w 0x25c0b881970326 0x160463b890310e6 0x31dc3d940978c32 0x160604b87c306ef) (w 0x1c72356c617118d 0x9ac0f949b98572 0x2a962868e2c84d7 0x30ea555ccc510cd))))))) (q (q (q (q (q (q (w 0xc6418482650082 0x322c06780d715de 0x379c4b28c2b19f2 0x99627684970a1a) (w 0x27fa1bbc09706ed 0x268a4b2c31b09f2 0x2b1607189a389fe 0x31f458a84a7076d)) (q (w 0xf4e1e983f8960b 0x162a595c5811215 0x3f467b4b2d98fa 0xc0461f4b3181b2) (w 0x2d260408c32968b 0x173a5acc59b13d1 0x25ac6d442a7854e 0x101400180770fa6))) (q (q (w 0x11c17743a7874e 0x2c0c06140478092 0x25ae2898ada8b9f 0x10320e2c1c51759) (w 0x13c41194adb8052 0x2d7e581887c8467 0x2db6443854510fd 0x68a3d8c1750f61)) (q (w 0x19720d1c1b11392 0xdb25c2c1a309be 0x2aec3f589130082 0x332443f436d8a1a) (w 0x2e6e0c08e2c9227 0x28c42644ba78a1a 0x2e743ee4bbb8ee6 0x21262448848978b)))) (q (q (q (w 0x13de24b850d09ed 0x1fac4ce82f30c51 0x1bc449b87690c6e 0x16d454385c70dd2) (w 0x143427b849708be 0x10407a42f389da 0x3d622c81228083 0x130c252802306d9)) (q (w 0x1d9448b89371312 0x32c33540238ebe 0xdb67118a710042 0xcb407980210cad) (w 0x1cfc16382c9061a 0x2a743328a4d05ce 0x8615c82db018a 0x17ac24b84ed0045))) (q (q (w 0x1512011c5670a1a 0x235a186c0231806 0x2a7c46b432d82be 0x13de19885ec88bf) (w 0x13b42dac3151765 0xb9416082e88cd7 0x7da160c2db018a 0x1d642e441f78572)) (q (w 0x1b6c39c822104f6 0x134c21184430d36 0x2fec31389950c6a 0x7dc3b587790c52) (w 0xc4415c82db018a 0x134e14682a88443 0x15861c985bb0ac1 0x19940ea8bf51c41))))) (q (q (q (q (w 0xae416d80c5153a 0xb5c06145c98362 0x35b44bd86d285af 0x1ce65d780c28d37) (w 0x1d66289833b1a95 0x8823c2c1870f09 0x292c07a42218662 0x345a07ac187193a)) (q (w 0x25ee2768bb90602 0x29364168393105d 0x21fa538c315104d 0x3c5974a9f862a) (w 0xe643304b2f8026 0x9bc3ce44f589ea 0x2ebe566887e8cc3 0x18d25d9c5dd0dc5))) (q (q (w 0x1da43bb86250f92 0x1bc43d282db018a 0x2cba3e4c6e9126e 0x160443d4bc98902) (w 0x13ac2ee8c2497a3 0xc4427b4bdd8b82 0x29bc2dc868289ef 0x189a537c31114ee)) (q (w 0x2192120c3190482 0x18a426f84f9196a 0x380c58d8771123e 0x1864061886d10e6) (w 0x29de409861515ea 0x2c6c5f7c93916c5 0x18a40a482c897f7 0x300618a82b9146a)))) (q (q (q (w 0x355a601c6190f55 0x16ec0ef8cbf02c2 0x2c6c3b887210662 0x77e5d0849e82c3) (w 0x57c461841510f5 0x185445e839f12ba 0x127e30c88630b32 0x2e8632081970dad)) (q (w 0xa2449b888903c5 0x8c4021875f0502 0xc442de8c751682 0x175c5d0887b082a) (w 0x127c46188bb1522 0x22f43d9839f12ba 0x127e0fa8615117e 0xff422e838d1229))) (q (q (w 0x8aa548c0811a36 0x58425e85151532 0x2c745d181d30aae 0x1dc439083550bb2) (w 0x175c56c87750e8e 0x2a443d581618f6e 0x16ec2de83bd0c2e 0x186448685a30aae)) (q (w 0x15243fb422b8bae 0x10542a4c0c312b2 0x186443587bb195e 0x127c30a88530456) (w 0x8ae2f4849f134a 0x2bd430b81610f75 0x24342d184150186 0x127c60186150f7a)))))) (q (q (q (q (q (w 0x16f41de8a9082c3 0x17662eb85570b76 0x3aa3fbc61910d5 0x214e0408ae91aa2) (w 0x214c0c58b1314ed 0x18644f4861710ce 0x168c16285d90fee 0x17643fb48538bd2)) (q (w 0x168c42980c315ea 0x176452b88ca8fef 0x30c3b88af5123e 0x175c3fb841515b2) (w 0x2cb22ecc49f0b46 0x2eac3f089530316 0x1854061861711b6 0x28ca3fbc49f0102))) (q (q (w 0x337c01a886d0c3e 0x354436480ed01d6 0x168c30a8ae916a2 0x1f82364c2c50102) (w 0x6540c5879906be 0x1b0454e86c902e2 0xc4427c86290ed6 0x5842ec88cd0fee)) (q (w 0x17a424f86150456 0x5340ab87d082c3 0x2eda0abc1710316 0x3ac5ac88831ace) (w 0x249c0ab8ae91aa2 0x19d44f289371636 0xc6c314876b0ebe 0x22142f484f901aa)))) (q (q (q (w 0x204c43e80810c2a 0x3ae24f82c50b46 0x3ac30b80c110fd 0x127c409888710fa) (w 0x202411c86ce81d7 0x32fc2f88b1b0f4a 0x247c3a087751816 0x1cb44f287310e42)) (q (w 0x2c7454883bd17e6 0x21fc44185570b76 0x186430b885d134a 0x221c3d685d701d6) (w 0x18542f48161110a 0x243424f88130b46 0x55e4ae888a81d7 0x18bc0c58c2115d1))) (q (q (w 0x1ff42a4416192ba 0x1f9c5a38779153a 0x185c43988e102c2 0x5864bb895d0c32) (w 0x62c3f38bab0855 0x8ae4ae816111a6 0x23840b08bab11a5 0x5864ae849f0c2e)) (q (w 0x18bc2c580331665 0x2d440b087e70202 0x2574040822b15d2 0x58624f85a30c2a) (w 0x55c0b0895d0f85 0x3ae24f881301d6 0x12aa0abc4fd0961 0x10544354161871a))))) (q (q (q (q (w 0x8e62e08c248457 0x196c63b80810f59 0x15b416a83a5145a 0x25dc2d181c10ae2) (w 0x1e4c0bd853a8857 0xffc38982ab08ba 0x14c02a877707ee 0x27dc1db8a93123a)) (q (w 0x168c5a88d510b16 0xfde04089770c7e 0x232224fc4710e11 0x15265bd88c71c16) (w 0x3222186c4ed0619 0xfdc1b98a290352 0x185c15c830d0f6e 0xc362768a891986))) (q (q (w 0x33c4be843f0e09 0x1dc41e583c901ae 0x125c3f585b70bd6 0x21bc43386810a1a) (w 0x3142ad830d1872 0x117c30b85810c32 0x185463b86170a92 0x30c5af80c301d6)) (q (w 0x185c5b640cf8856 0x119c2c340d790fa 0x16ec570894f0ebe 0x2172186c5570bae) (w 0x139c57043738c32 0x212c1c743f7923e 0x215c18684f10a6a 0xc362dd85571636)))) (q (q (q (w 0x14342f580c903d9 0x20430b88d9092e 0xc320f6c7bb09da 0x237446d830d8bae) (w 0x24dc48686150c2e 0x16042dd86250ebe 0x14346068544871f 0x18943af8937071e)) (q (w 0x7b42c085bb09da 0x7b606b8581019e 0x11743908dff0801 0x16ec58d8bf90ee2) (w 0x6a413c8c88871f 0x1c843a38cbf0be2 0x2cea215c7710eea 0x322410d827903a6))) (q (q (w 0x87222fc0810b46 0x1c7c13c89e51056 0x117c0d48cbf169e 0x1ee42eb85bb0102) (w 0x168c30a88e711ca 0x1ab4286838e89cf 0x233446587b50102 0x35c2c084e703da)) (q (w 0x168c0758615019e 0x35e06a87e4819f 0x33406986fd0cb1 0x17045888c250806) (w 0x20940ef87c90b86 0x14543e586190316 0x175c284851b0a32 0x125c41c88290b6e)))))))) (q (q (q (q (q (q (q (w 0x20f427c88370786 0xeac51940cd8c2a 0x77e1de8b7681a7 0x31c20e4c24d0391) (w 0x11342b641ed853e 0x93630a85910ffe 0x5c40c082270f05 0x171c185866e889b)) (q (w 0x248c539892515a2 0x6c31b8327089a 0x20c456783c30822 0x13cc31f88391052) (w 0x17a41bb8615106e 0x6c6ac88348037 0x35fa00dc8330c2e 0x36cc1f788511c12))) (q (q (w 0x22ba226c3530f96 0x30c61b831b0192 0xf8c3d3839d178e 0x20c42f483770676) (w 0x113430c88250c2e 0x113600d8d110c7e 0x1e9a18bc3170961 0x6c22684e7832e)) (q (w 0x139e273801a889b 0x146c24b8b65121d 0x14d61c98615106e 0x14d42a2c6171061) (w 0x20bc00d8d11106a 0x14d62f48377089a 0x35c4188b610af5 0xae416486a50de2)))) (q (q (q (w 0xc041f18619104a 0x30c06a863f16aa 0x139c29a87cb13ae 0x20bc00d8d11106a) (w 0x1fb42f48377089a 0x3343d3401b8f4e 0x3542066c6410036 0x1b1c0ce80d7810a)) (q (w 0x15442a988a108fa 0x139e20b84b0889b 0x149c22645359142 0x169c3d38bc70a6a) (w 0x33441783ef0c46 0x190400d883d0c2a 0x3362a283e30322 0x20d20a0c14107c1))) (q (q (w 0x20dc3d38ba11032 0x20b400d883d0c2a 0x1512066c641019a 0x209406687cb0a56) (w 0x1f0441640cd8c32 0x14d652c8b1a889b 0x15260e3832105a9 0x327452580d908c9)) (q (w 0x6043e5878301ea 0x20cc00d883d02ee 0x1e9c2e78171019a 0x319c30b8ace8af7) (w 0x185441b85d70b0f 0x20cc276801b107a 0x30a2bdc57b019a 0x225464c439d873a))))) (q (q (q (q (w 0x6043d38783193a 0x15ec41780cd1066 0x3344198e0f02e2 0x20cc27985868af7) (w 0x15ec30a88370bae 0x6e00d883d019a 0x33c2066ca550619 0x6c41f430d8206)) (q (w 0x161e1e886088af7 0x12a62df84a90ac5 0x28122dfc57b104d 0x185441b45cf8622) (w 0x176641e86470bae 0x182600d8183104d 0x31fa32fc3110cbd 0x1a0609481231046))) (q (q (w 0x6c41386191c51 0x6c5388ca28d93 0x182630b84f30c12 0xec2212c1790849) (w 0x3c456443b181c2 0x6ee0dd80c28e0b 0x30a16ac2d50185 0xc7c06142d985b2)) (q (w 0xc8619080c2863f 0x30a071c0e30185 0x36406142d385a6 0x37606e80c281b3) (w 0x30a06fc0df0185 0x6fc06140e581ca 0xc961628324837f 0x30a0e0c1c10185)))) (q (q (q (w 0x72c06141c7838e 0x73616281cc8397 0x30a0e8c2c503a1 0x27c406147e592b2) (w 0x196e32d80c28fdb 0x30a3fbcb710185 0x2e0406147fd96f2 0x20ae55880c28fff)) (q (w 0x30a425caf10185 0x2c3c0614853973e 0x248e5dc80c2912b 0x30a3b1c7630185) (w 0x252c0614925955a 0x256662880c29297 0x30a139c2730185 0xd9406149e998fa))) (q (q (w 0x27c668980c286cb 0x30a49ac9350185 0x137406149419282 0x281669080c289bb) (w 0x30a52aca7d0185 0x2c5406141e983d2 0x292e52580c294b3 0x30a4b4c9690185)) (q (w 0x34fc06147458e8a 0x29de61980c294e7 0x30a53ec2c51b31 0x25fc06149cd939a) (w 0x2a0654080c292ff 0x30a544cd5b0185 0x371406142d185a2 0x2a6660280c29523)))))) (q (q (q (q (q (w 0x30a2ffc5ff0185 0x2f940614aad9c3a 0x16962d280c29563 0x33d24ebc9d70185) (w 0x1fec0614acf858a 0x119623280c28ff7 0x30a568cca70185 0x26ec0614af198be)) (q (w 0x215616288549377 0x30a1d9c3b30185 0xb14150403f807e 0x1b7616286dc8543) (w 0x39a452c8a50185 0x266c06140e7858a 0x179e16285e69337 0x30a57acb910185))) (q (q (w 0x2eb4061488f911e 0x2c1658280c2961f 0x30a124c2490185 0x24406146978d2e) (w 0xd1e1a380c28123 0x30a0e2c1c50185 0x2d240614b139662 0x2b1656280c2962b)) (q (w 0x30a2bfc57f0185 0x25ec06140f581ea 0x936162824c92f7 0x2332061c5490185) (w 0x154a162c8d50c2a 0x2e6447145498c82 0x26a425683fe965b 0x12b60cb84890c86)))) (q (q (q (w 0xf362ab85d70799 0x3122598c3370cfd 0x2d262eb8b1b0f4a 0x1cf25a7c5050851) (w 0x48c17780db00a6 0x2e844704b59935e 0x2d9630c88e296bf 0x2db60ed8c4317c1)) (q (w 0x1a603480731165 0x2f22039cabd17c5 0x136409d447588ea 0xcd414883dc96e3) (w 0x13e427388d496ef 0x1024202862909be 0x1dc448f8b6311f2 0x12c01f44098c6e))) (q (q (w 0xfe57883f90802 0x16b2025c6a905cd 0x1434482418d831a 0x76402e86568d53) (w 0x135c213876e80bb 0x13cc6468a0683b3 0x2e060cb89e896f3 0x2b2a5b3cb671815)) (q (w 0x247c63a4acb81c2 0x186c30b89009723 0x2e8e30d8900973f 0x3a5d6c6170f89) (w 0x41c1ea8947171a 0x36c0d384b10712 0x2eb44c78b9f1a6a 0x284c314498f8966))))) (q (q (q (q (w 0x251c07e87c49427 0x13fc27e80130c2e 0x12a47234947931e 0x1c8c3a383cd0f4a) (w 0x1d943b389e5126e 0x155c5708b1d0ebe 0x216404143cd8bae 0x166c4e2802900d2)) (q (w 0xea467d86eb07f6 0x21d448583cd11f2 0x1b841f184bb120e 0x271456d40698872) (w 0x222a1e6c4af07f6 0x1a448044a99656 0x185c291861b0c3e 0x1b8459784751836))) (q (q (w 0x263c27f84fd09be 0x25242064069928e 0xf640d383d1079a 0x263c2918b9f175a) (w 0x26b40348489128e 0x3172034c98f0c2e 0x190c40b43cd8516 0x2040ef43d18912)) (q (w 0x1c8c41789570d6a 0x1d944c8845d13ca 0x2dec570894f0ebe 0x77e46985bb0aea) (w 0x2794171860f17d9 0x162c49a812287b3 0x12be0c489e90df6 0xc8469683b3011d)))) (q (q (q (w 0xeb416980390326 0xe60e589e900ee 0x3092047c1951495 0x1cb414283f5087e) (w 0x175c6708b3d03b6 0x2cda1d9c5150a32 0x1874480443f8636 0xb5c0bb8b448dd7)) (q (w 0x1e0406480d5102f 0x1bac48786f712fa 0x216624b850f09da 0x242c480851b0f81) (w 0x208458589cd0c3a 0x216642c88ef032e 0x238a49ac8750f8a 0x24d643a89350c3e))) (q (q (w 0x2d3a0d5c1ab1879 0x22ca207c405081e 0x49c094810701be 0xdb24a3ca59026a) (w 0xdb650e8d0b03c2 0x12d401982510399 0x9d2128c5710ad6 0x186443342758662)) (q (w 0x7a46998b229293 0x1f924a7c0e314aa 0x292c3e3495789be 0x38e23e3c1930246) (w 0x1f1c1da8371194a 0x18fc46b88e108d6 0x238c3ff839d0c82 0x22dc4a780e312ae))))))) (q (q (q (q (q (w 0x38c67d887f1532 0x11b45498b788f8f 0x6244ed81930f26 0x253e43f87c702e2) (w 0x29920bdc17b0e11 0x185446d883103b6 0x1e4c137817a92af 0x255c661807b0c7e)) (q (w 0x238437a883082f7 0x235c1968d110b32 0x27dc433833b02f6 0x253c0918129135e) (w 0x22dc43f861511b6 0x1f1c67d84b309be 0xed425a417b91c6 0x1f6a0bdc17b04df))) (q (q (w 0x344413688e1084a 0xb62212c61511b6 0x80c343891b0cce 0xa2c212886703b6) (w 0x20c402d861511b6 0xae4147804a884b 0xb6407681db11c2 0x2d9468088671a22)) (q (w 0x20c43c9842510fe 0xa40158075191e 0x185446d88d700b6 0x2724636404b800a) (w 0x20c40ed82e70d56 0xae430a88db1986 0xe4c64188e0884b 0xe6c41880eb12ba)))) (q (q (q (w 0x236c21288d90aae 0x2d9443386410c2a 0x3240708697118e 0x276c5b4812901da) (w 0x1096001853310fe 0x10843c9880d1131 0x20362cc85708f8f 0x231c4068d6511b1)) (q (w 0x38401980350d2e 0x3ac4ae88e10006 0x1fc2019c61511b6 0x1fc609481250316) (w 0x247c60040338066 0x253e35589c9101b 0x219c6b887b10fb5 0x3444470828d1bd2))) (q (q (w 0x1ec646380c9061e 0x244c45b8bd511c1 0x1fcc35187251446 0x1a5c46387b111b2) (w 0x20c43f880c901c2 0x236c21283530066 0x30c2019c0030c2a 0xb644638c6f0726)) (q (w 0x236c5b28867096a 0xac014805b0c2a 0x22dc03a8831005a 0xcc02588d900ee) (w 0x74527402d8a66 0x203c34687250402 0x76c18789830d46 0x236c4188c6f1292))))) (w 0x1e4a00ec8d90c2a 0x2e443a188990cd2 0x3ac01689af0b76 0x19c95d11c2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509329287318229683920250671667920900),(3,1884323),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,5903647235698736742416),(12,3800484175735572308009),(13,136902151045160),(14,75264044950170962686910517),(16,8782545832198088765692615363829798),(17,14056927944256724312119),(19,62871669684270893737582734),(22,9187491976281527984214),(24,8707894643667231867021),(25,41376785440859979576055113012258283573),(28,69218419633334002146910260),(30,11474338740137988890665),(31,4868352778273491740967050589519924),(32,25692293347692855668432917),(35,104465886683271),(39,8191223664071712956569),(41,91819959591047),(44,59847953106111429574983815),(46,4516303814638637300778542113075537608471363588),(50,6003873038891950498664461168066564),(52,123709488275657),(57,4169378527562231521312),(71,1013394038529761332),(72,616558824216601104678833012788),(74,47522051017481406482645614443572109316),(75,1121502420355907656),(82,8191286701821508395143),(83,7600914342913118437519),(84,68010157747890537482051728),(86,131402243891334),(89,4868332962466785707419261436305543),(95,3468402264857574449207),(96,761166616981053492),(97,125907034808372),(98,1491011),(102,2292174759634533792803655749533762),(103,9187433422340619829312),(105,574473699359210129509103747205),(107,495226796502223159538800967812),(108,84122639949876),(110,117107988783156),(111,84122639835188),(113,117108257234996),(114,117107988668468),(115,83572884037685),(116,954863736451145863),(117,136904298537032),(122,8855153311843909509172),(123,954875284611965065),(133,1116993323573371012),(134,9150553446643297149060),(135,454899299512557600),(136,123626760025454939739078717),(137,1040433780048076967),(138,3984960646214394224713),(154,1116985626589282441),(155,102265185853589),(156,255046176163273525740431646761),(159,208913383563291),(160,569519521350397852855865434266),(162,4169419072053170143263),(163,1441187619047604245),(171,123709756711108),(172,129660762420795607546544150),(175,136904768757953),(176,12544673229832326889492),(180,67101286662872519467475079),(181,67102393472023290447044755),(189,69218899338751911142277184),(190,53330676457503),(198,515044718680813022298518986804),(205,421967749017621098016838501415330152333316),(206,80273342496881),(207,12987016787981905879113),(208,1080991469287383236),(209,126038634221539773659914281),(211,1335399),(213,10920963413135516311560),(214,454917444608565289),(220,1573027),(221,95119098552372),(222,1085493417432424617),(223,92919806599220),(224,125905424130100),(226,846771847970201652),(227,125905692565556),(228,8560320682279919001733),(229,125905155432500),(230,774711505958502453),(231,1026915284316102788),(232,1026915284114505781),(234,15975128093302922223652),(236,1117015317967151310),(239,594275299341702332303694069844),(241,262460819745340580137078677510),(244,8265100717856723771444),(246,596749969941091719748711989381),(247,1035927981531660455),(248,1035923583082487942),(249,1035927981531652230),(251,130868618329269356340879401),(252,31133566511758590756855849),(254,13023617511363596025864),(255,75264524470952287177801887),(260,86871083065377),(261,210562987049025),(262,4169428086949006450729),(264,959354691828908165),(265,8596943937406124630164),(272,4132530075410750677033),(273,277331515939669825596911108140),(275,9445818439365110792337),(277,68915486841840082688155701),(278,1080966726785761424),(279,4169419059958877970480),(280,508963389520183344),(281,33551491960485439341019180),(282,102266259734690),(284,2292182188181057955843967300329516),(285,63169768658624990138630152),(287,1085491220019945617),(288,1711537186748645421),(292,75264524470953386689429556),(293,66800826099900788803485832),(294,77380440019382242475573301),(296,8560320691627042865205),(299,15905955972),(302,886396201694690895436865437737),(303,30528771538038851413549064),(305,1612345296145604655),(306,32040113279997874037760032),(307,1035927981732978822),(308,6510272577),(309,1035932929870848134),(310,1013410532143866004),(311,125908376780933),(313,9445602249538486280244),(314,4169428086949677555753),(315,1085485170893856854),(318,18777495591301440033581059819526348804),(329,277330607695589446404865884176),(330,77379812613877415105822880),(331,31133049917346786107006998),(333,968380033428299912),(335,1085469776657268881),(336,574473094121338893473657421877),(337,1116993323170717726),(338,436900847076114492),(339,77380144830927622167339181),(340,46733606707248),(345,15827815375333176827977),(346,441400595929415699),(347,8449622215536196305101),(352,767554863178799545422083964932),(353,262462330902642123870004674578),(354,14227914836),(360,74961702756264319216984116),(361,103365100077108),(362,12617809972),(363,12617678900),(364,11007066164),(367,30225949719762040950767622),(368,124825649622825273462874167),(373,4169428079252424957983),(374,11437445230550093045801),(377,33853686539917548157837385),(378,12654930343813439741990),(379,15790692183261581819930),(382,860284847150874779),(385,14905446628856040955950),(387,32038969464754120205443078),(390,968380033428299924),(395,8412706206641592795268),(399,106115557187636),(400,106115557072948),(401,7084400999202712412307),(402,103916332482613),(406,9187523501481603629142),(415,869299743725289634),(416,869299742987010207),(419,69218124476426572079988788),(420,860288146021327007),(422,3800466164085841895465),(423,105565935476894),(424,105015575683230),(426,1616854395546017857),(427,436896998315573313),(428,180758893067900761519392292881),(429,50581897404464),(431,96718234826097955610812433),(434,869299743725330484),(438,1148620421573232170585545595513459014382125086),(441,136902083084342),(443,1121528811319328840),(447,80273342496835),(448,46733271130132),(449,3813571725788028242769795109485339195553800196),(450,188022595969046),(451,216060880781411),(452,887298196832829572),(453,896305396087570564),(455,70125113741317802015105118),(456,12101519029247312207942),(458,508962287592595504),(461,31133566480215799031472148),(462,9445854479155769581620),(463,9187491968584946090036),(464,812186592452325402544458235908),(465,8892375595753301155976),(467,72846082630497610763542661),(472,1013427027905290373),(473,18777495630924287072951710488340127785),(475,131951194325124),(476,1026932878649892996),(477,1026937276964839556),(479,3210116318229397250103),(480,34155364430349062923083793),(482,716156463525953590),(486,31132238179526805131763720),(487,999917328065093785),(488,8892344071655152689311),(489,8560226112736668975239),(491,8560329692229227577479),(492,1022632168001088806074351689766),(493,1035945575865450695),(494,3468280653922062172192),(495,1035945575462789254),(496,1035945575865442438),(498,115154243088435036375621705),(499,3394583748519789887508),(500,14094789706323491102788),(501,9150634525732254580777),(503,9445746396066267529375),(504,34155733495852521245671432),(506,495452588020785190),(507,69288301455047769355612546311119028268),(513,15053020595190753755202),(515,923326993851793540),(516,9150508360612264263740),(517,4169428067158132711472),(518,932334193106534532),(519,1153045213893746848),(520,495452590369857609),(521,986377388634980484),(522,508963387104223285),(523,1031444175731146949),(524,175929444278289),(526,2292187139941325809354706210111532),(528,1013402835159777425),(532,1153045214430617760),(533,63641841115897135235019568261974777957),(539,15906668685),(541,70126110207823037634510980),(542,436900846606352444),(543,25502064693),(546,9445818456959310045329),(547,128452427041132916653998094),(548,8486484173537817460935),(550,60452489595703614195294248),(551,77379554422519023688474774),(552,9445854485755053940881),(553,126457260597391),(556,8855153311844110745732),(559,616554894322293183388733726821),(560,32070870846322101596107060210091597865),(562,9187136147929091153972),(570,1080987620258488521),(584,169330495381557),(585,8486011239493997764656),(589,841831266642862133021270769670),(591,34155733486824978274050065),(592,1441187619047546897),(595,968384431541919879),(596,131948912115776),(598,72846082571946966780158088),(599,72542965637277531247378484),(603,4169428084752600662048),(606,13208364209366274596947),(607,37728467782934947970384270282890716708979863601156),(609,1540282755446136851),(610,1396146124611772457),(611,209464549236798),(614,77379554454056318929207454),(617,508953491499573289),(618,1049455824588808340),(621,1720428389808480311),(622,8412620605259364073524),(624,1085493418036633764),(625,62129185398825),(626,123314344747336098625716290),(627,1031445275578376398),(628,14610298739071461736514),(634,508962288934993997),(635,508942495712190484),(640,15034196180),(643,136905372795073),(648,1585320401323024457),(651,27808651550404041234440212),(656,1153045214564819104),(661,5838921759),(662,123160269340877),(663,123160269267102),(666,4169428084752600760400),(670,12986944728737324982289),(672,391848904460853265),(673,436895898468261920),(674,136900472651816),(676,9187491980683265974432),(677,9482639878712101863560),(678,12987016787982040137745),(684,33854018585804027250196524),(688,508962289404780617),(690,1080969473349263401),(691,436896998315597879),(699,208914457829436),(700,13208377720165357707305),(701,12953387048),(703,1085494519158644788),(704,136902150586440),(707,7933032307332046069895),(709,72542965488658743544701060),(710,851233662061699104),(722,41210733318775584564911227176613904436),(724,1441205211435089980),(725,3726656680789795217468),(726,869298643609600052),(729,1387155418836820021),(730,436899747228819511),(731,4169428083102863474758),(734,508963389520265281),(735,11274813480),(740,130870131137938629398536233),(743,292764215905878036),(744,131957301805228),(745,210013231177775),(748,9482707423361669914664),(749,454910297112158281),(754,13503521126143398363182),(755,596756620619803342067488464949),(757,508960090045980692),(758,34154552760099022364385300),(761,1724926489730007071),(767,8412674674844379586612),(769,9445818456959444590737),(772,136900472741928),(777,15237474527328594370598),(790,59379332587570),(791,1013402835562471559),(796,4169459608299785142320),(805,12581143367518601535526),(806,436896998315573268),(807,1769950938648330244),(808,1787965337157812228),(809,25503178805),(810,15237289861050295312410),(811,1823994134176776196),(812,1842008532686258180),(813,9482747976099348676660),(814,27985150012),(815,414377899324776468),(816,8855337954478413062225),(817,3514653),(818,3547445),(819,1396151622304178214),(821,436896998315532343),(822,5704704053),(823,33551491928950896100589612),(824,13208377720165358035017),(825,8855126288044705611828),(826,3547421),(827,7464738912278545694691983458902033),(829,3514655),(830,3547423),(831,51509734935509093791522631834990166022),(832,64381498721151131785003048),(833,129757943210021),(834,208913383563285),(837,23690182716),(838,3481897),(839,3547433),(840,15384863813639971708954),(841,1783483730447679532),(842,1819512527466643500),(843,7895895596213285339188),(844,3948067158065498464297),(845,2048763558144870203021163397152785),(847,396187059518215414764439674916),(848,2039971),(851,13208364209366475923529),(852,1860048775423991895),(854,136903425441876),(857,8302039238151454810258),(858,1603343596663906372),(859,15385007946422381330458),(860,13208364209366677250121),(864,3547457),(865,59377990459440),(866,3984933619668022165536),(867,1013423726283399303),(868,136900472463400),(870,1657386790648389673),(871,262472003526792244406432153644),(874,3449161),(875,9445602248435887300709),(876,1008926177594278084),(877,2271904730338006202848682145497134),(878,963886874261626930),(879,12618036865012607639574),(880,163),(881,34156176199688194714189870),(882,229254751731762),(885,16644497510),(886,81919321194561),(887,255046176679795867854066466838),(888,3514709),(890,508963386902896681),(892,1531277205324841013),(893,905311496703254663),(894,3800421137435886804999),(895,8302025738897511932049),(896,3137895),(897,231453774987314),(898,31133049917338539434254367),(899,80273342496875),(900,3579082725449527459871),(903,436899746759016480),(905,3514721),(906,1026900988382969956),(907,900800198816596040),(908,954843394345042004),(909,864771401797632064),(910,47834460495922),(912,3416421),(913,3449189),(914,3481957),(915,1720550983878541359),(916,3984960646211910934569),(917,255046176679795866753950859272),(919,3449191),(920,3481959),(923,68915856087475428927258678),(924,881516073602288685068421988404),(926,963850593599782998),(927,1396163716931960851),(930,7859218305039585189940),(931,3481969),(932,819735405523927094),(934,227055728476210),(935,1035908187637710950),(936,83572682702980),(937,1008886589873487968),(938,2150175607069564678944540447924268),(939,26296534901074886106800145),(940,53332488413215),(941,8892371098750474723463),(942,51177427936563469212387987541813526534),(944,1387141674270367780),(945,1026913083950440500),(950,1724940787072729168),(951,136354073264332),(959,9445746381771072995481),(960,1531277205459083284),(962,7674561691126296838279),(965,1031430430090666036),(966,8892362091551219982469),(967,1387137825644060713),(973,13134590743870720876585),(977,123160269398220),(978,210014103363639),(980,4169419074804096884767),(983,7416311777694326096007),(992,508963389050642505),(995,306289690505837941020215696351442575564860),(996,103065095581754338088435767),(998,8892402629996791210129),(1001,8892375602350102446216),(1002,711649014467035166),(1003,436900844592865311),(1010,120960574496820),(1013,210014103674967),(1014,8560158540048412770356),(1015,136905372475561),(1018,1116993323170717828),(1019,9445818439363969941556),(1020,508962287257034793),(1021,117108928356404),(1022,103363288014900),(1023,117111142948916),(1024,53330005368863),(1026,58337607564905675761115289),(1028,25501999173),(1030,15385971724437474959413),(1032,761196308224704645),(1033,1121520015763841193),(1034,9445818456959444263057),(1035,666586077339222047),(1036,140754200338633),(1037,633883636688333136483735478313),(1038,70428415521770479946408104),(1039,197369921331294),(1041,117108257136773),(1045,11611045940),(1053,27985190965),(1056,4169450606049742061616),(1057,1531277205459083332),(1058,72845455346594921403482248),(1059,47832447229983),(1060,633898146455049152787792527496),(1061,105565935271988),(1062,8855401042256591233074),(1063,53332622688288),(1064,8892344070555909496992),(1065,125904014581812),(1066,136353669357618),(1067,210013633912911),(1068,614076596908542451762789425183),(1069,1711561378957606989),(1071,1031441426146336915),(1072,1031448024424554697),(1080,1540287703517159497),(1084,1860034478551244831),(1092,210014103412795),(1095,70126147015721899064049716),(1096,3800484172986658979881),(1097,905329638242435217),(1098,77378373754321719448969268),(1102,136905372795105),(1104,8302030245798761267240),(1105,905324141154082951),(1106,117107988676660),(1107,175926222856209),(1108,31133455808773399570071559),(1109,47522051017484428944849675546907557905),(1111,26296424243129542303277076),(1113,136349240836228),(1120,8302034753246343667857),(1128,508963389520461865),(1135,1117009815845118086),(1141,14021182882811921399885),(1146,6247244621162532862840330308976646),(1150,8892375591354986168456),(1154,227056735281246),(1156,124825391327875845084078121),(1158,67),(1159,12618036868861838114889),(1160,210013029589023),(1162,34156213174253781957345348),(1163,3383639),(1164,454910297112125500),(1165,3383607),(1166,210013230915615),(1167,3416445),(1168,3121505),(1169,126037453125510951858634804),(1170,959377232824000564),(1171,210014305050686),(1172,423372453524684838),(1173,62871669742819887916654734),(1174,9150274186628532019249),(1175,954849988260298807),(1176,14647106643980540108804),(1177,11437373172956055117855),(1178,9150454302022163677215),(1179,3383679),(1180,3137917),(1181,51683221028924),(1182,414378998635135007),(1183,7822108621017824526366),(1184,117108995465268),(1185,1720437186975506519),(1186,47834460512287),(1187,9150553427399293476916),(1188,136903559659574),(1189,117111478329396),(1190,3121521),(1191,1400677762591023157),(1192,8560320691077555454101),(1193,1013397337601654920),(1194,869282149525799048),(1196,77379074744064431091859472),(1197,31133566520768538924982345),(1198,136905372737705),(1199,3800484190580992712745),(1200,869283249036984350),(1201,5645379301272462032926),(1202,20737335349),(1203,3137889),(1204,959376683135295540),(1205,193520556802079),(1206,21542715454),(1207,15348127970173423058976),(1208,64987179143083960426365063),(1209,34156250072239480347574330),(1210,3800412120890313449513),(1211,140754200109225),(1212,1153021564997255208),(1213,15385039474368149225524),(1214,3416405),(1215,8560320691077555454004),(1216,1062975419631304873),(1217,11363649245956488470569),(1218,15827743316089871400992),(1219,229253879316557),(1220,3449173),(1221,495447641896403014),(1222,29319845709414273399390228),(1224,115154353777909426801123369),(1225,999917328266346631),(1226,210013029670967),(1227,1711543784623816749),(1228,117111478493317),(1229,1013430326977044532),(1230,25636356143),(1231,140754200436937),(1232,869296994543542434),(1233,1013427027905683604),(1234,9187559538527108243657),(1235,8855482116401706541220),(1236,9445818456959310438560),(1237,7379386762146062336052),(1238,1117016417478811854),(1240,6715303975492518330420),(1241,1116976830227316788),(1242,262470492037476332793191841836),(1243,896278455166738497),(1244,47834460512309),(1245,117110606028852),(1246,7933005284632488460420),(1247,495452588020785193),(1248,8301967182756440096913),(1249,7121204408210355814535),(1250,122060220211335),(1251,105015844151461),(1252,3416373),(1253,382851052665757749),(1254,72846082535909921343668276),(1255,8855396509522657943664),(1256,508963389251969097),(1257,454910297112125505),(1258,508966138433732688),(1259,72846082535898376337350708),(1260,7822144650911939199040),(1261,7895931627206777421888),(1262,8892375584755768656008),(1263,208921504677948),(1264,8449622213886123122823),(1265,1013428126947205273),(1266,3383655),(1267,2941285),(1268,905311496300437556),(1269,57429880105953286979477646),(1270,508967237810896944),(1271,72845197092181738700021895),(1272,968358592548855860),(1273,72846340956972236466946222),(1274,968358042658701342),(1275,689133764974657566),(1276,10478187516018376736780),(1277,19647332235249081842450464),(1278,55531914534989),(1279,20737392700),(1280,414364154623983636),(1281,1441205211435073591),(1282,959351393092788276),(1283,25502162997),(1284,7416307274094698725521),(1285,1080947483116707881),(1286,4888617850065619619588397310550152),(1287,1035927981531652233),(1288,14020912721806504681525),(1289,20871610428),(1290,3394493676527376810022),(1291,1396151622304153638),(1292,959350843336884357),(1293,108312164221061),(1295,13208377720165559361609),(1296,486439341653360657),(1298,47189744013587044282383003897085198353),(1299,9445746396066402181280),(1300,53329871126564),(1301,31132976098842545098235952),(1302,131957301805245),(1303,34156139364759488109813822),(1304,3449175),(1305,70126184003803232857030790),(1306,477417298320597024),(1307,22065294563946132607909905),(1308,255044968012293734397047472136),(1309,3137847),(1310,711652309847171095),(1311,900803498021822473),(1312,27985092661),(1313,8892344075503443386521),(1314,1080991469287342276),(1315,495452588222111785),(1316,3449129),(1318,7822320299544079278120),(1319,13134545706772720951337),(1320,860240861450698784),(1321,549703412597448901392638066830),(1322,1031417233669251124),(1323,25502064705),(1324,968361891083739188),(1325,15384998935374231797780),(1326,3468402264857574342678),(1327,141303351869537),(1328,3514711),(1329,15643230826159879274527),(1331,8301994206003068993669),(1332,208914793111597),(1333,1080989267109191734),(1334,1540282755446382662),(1335,70126146439202315304321056),(1336,105564391055400),(1337,125904350126132),(1338,391851654179627039),(1339,69218419633342799179481140),(1340,486424497441079328),(1341,5829828726513952366625),(1342,596740298018057497146769309749),(1343,72845455396146612939251857),(1344,9187509989583680249908),(1345,77380144799410121357140121),(1346,25502253109),(1347,12544240884268099321929),(1348,60755606706022782318673972),(1349,8486213898728450465847),(1350,508963387104223273),(1351,77380144857964065150337196),(1352,1044961021121306676),(1353,117658348167263),(1354,1720563079983022159),(1355,63472847843850045757980224514203009068),(1356,117110606078004),(1357,8855396506223854534788),(1358,3547447),(1359,117660629778493),(1360,1860040527677186103),(1361,486439342995816468),(1362,53332152852512),(1363,8892344073854175944857),(1364,34156213124709234898108433),(1365,93095184136492409348857876),(1366,1062975420436095028),(1367,67705675501939924488691734),(1368,1044961021926613044),(1369,3481929),(1370,900799097895395409),(1371,1585320401457291296),(1372,232759024105042525302038904851),(1373,1540284404713824326),(1374,21542699068),(1375,414366903872970784),(1376,11437445226701668032534),(1377,14294949909),(1378,8301994212603360124980),(1379,414378998500876319),(1380,31133049917338539434254358),(1381,1031445275242340485),(1382,6510092343),(1383,75264524633086272212074549),(1384,1026913083950399540),(1385,50581897404433),(1386,28723347516),(1387,77378373745326065200660625),(1388,210014103412791),(1390,53332622614559),(1391,6509994015),(1392,208914793406556),(1393,208914793013293),(1394,12986944728738600427593),(1395,1116980129031184516),(1396,905316444572688532),(1397,96718234826099057001496593),(1398,208914457567291),(1399,436900847075967008),(1400,117111142899764),(1401,12886450351),(1402,761196308224581684),(1403,508966138433749040),(1404,25637543998),(1405,12818587713),(1406,46734747664449),(1407,186926976639058),(1408,210012559908895),(1409,696373),(1410,8855405539812126695476),(1411,436896998315491350),(1412,47834460553236),(1413,5839167541),(1414,2398355982999265476630),(1415,846766900167876660),(1416,186922815889428),(1417,7933005268139210072116),(1418,69218419633342799179620404),(1419,46734747598868),(1420,72846562295392469364818062),(1421,210014305050718),(1422,495452590638030895),(1423,262466865186185465618499887131),(1424,1153045213624926303),(1425,1013416029299310728),(1426,23958749244),(1427,3579082729299831341076),(1428,108203030283588564769234985),(1430,1117010367547162709),(1431,131956026753228),(1432,51509734935510604948797150121458548742),(1433,70126183859670450447646854),(1434,3579082721601236754449),(1436,17614360255194815450199064448174727207),(1437,508963389520085030),(1438,2292174759634017162358106211352617),(1439,968391028141875336),(1440,508963389520183334),(1441,31133234447846165530722324),(1443,210012559826975),(1444,63472928973489367317281048306553045036),(1445,34155954856778656981172262),(1446,8892344073304956797065),(1448,905316444572688534),(1449,1657386792527913008),(1450,77380144655277888233537695),(1451,34155954825249611298553864),(1452,529902719124624231373015646294),(1453,53332153114677),(1454,9445818456959444705440),(1455,5050914270538096347160103550230614),(1456,9445818456958974943392),(1457,208914793406524),(1458,14362796118),(1459,3984960646214394085436),(1460,87971199107205),(1461,881482829618542753614930550825),(1462,33249260523579137388331049),(1463,1153027619224346784),(1464,121508518412443),(1465,170981642264670),(1466,1720511409311981599),(1467,34155622684766094856806417),(1468,436900846270586912),(1469,1080990368634101844),(1470,8855401035659521876039),(1471,15034196175),(1472,8301940162807540523060),(1473,508966137695436848),(1474,15385543879723760132137),(1475,386578382959305069783817540949021254909969),(1476,391859900852396063),(1477,9150539871513722937375),(1479,77380144848943669407244448),(1481,8486322015906839584791),(1482,255041945254959779763485745174),(1483,8855256897381701705751),(1484,1116992773749923925),(1485,53332622614545),(1486,414378998836461599),(1487,1761382),(1488,75263934175122683729862757),(1489,16644759654),(1490,963870386419851397),(1491,53332152852497),(1492,7121168344774290874423),(1493,47834460594207),(1494,1761432),(1495,963875879883817015),(1496,13208332683068834390054),(1497,34156250072239479542202414),(1498,4169459604451494330399),(1501,1724930340168450070),(1502,8855464055267173736489),(1503,77379554359460933129224351),(1504,1153045214429700129),(1505,186922681647157),(1506,67705675501942673603305532),(1507,117108727029893),(1509,26296534932603932258861087),(1510,3210026235789811384351),(1511,824246703410585748),(1512,1121506265894813760),(1513,210012559884319),(1514,136905372737737),(1515,2150190453584585897409895756611588),(1516,869296994543485073),(1517,869298093987987519),(1518,2292187140848499825440391894065196),(1519,210013231210558),(1520,13208364209366676987945),(1521,11806425149670160670752),(1523,8264857501485405077600),(1524,1396163717401862163),(1525,136350045839413),(1526,13208332681418425950249),(1527,210564060848188),(1528,7674777890300112208007),(1529,1612350795918647366),(1530,11437373169107428777991),(1531,13134536697925339783204),(1532,508966138433749072),(1533,508963389520461884),(1534,25502122043),(1535,2150170652891482066175843270770732),(1537,16711352374),(1539,9445818456958840709280),(1540,210014103625815),(1544,208913987674157),(1545,108312969494662),(1546,1333088032240345093),(1548,1013398437112299536),(1551,2271899778577775274351287710793772),(1552,8855396506223854534768),(1553,114857398681850578392711260),(1554,262470492037476332793527459884),(1555,981902380337037398),(1556,25502916700),(1557,436899747228778528),(1558,1724914395572043808),(1559,423374103261970464),(1563,1026937826451816580),(1564,16710942774),(1568,2941239),(1571,13208332681418627137543),(1574,9150593929004714729492),(1577,15348154995619142377510),(1578,13614134027244725207072),(1580,70126110207819738898301060),(1584,29319919527918515347783700),(1585,210013029621815),(1586,851233662195957792),(1588,72845455265533977341075596),(1589,1603336999258398793),(1592,7674638256168252850309),(1593,1117012568382750917),(1595,136905372541121),(1596,1121524411662205030),(1600,14056833362067144081428),(1602,968374535937269908),(1603,1035941177416278153),(1605,29319919527919614859411478),(1606,14056855885013754445856),(1608,25703448636),(1609,51682751266869),(1610,53332622688309),(1614,87421443252359),(1615,1540278907021221919),(1618,87971199090823),(1621,12618036868861838041110),(1622,89467521238471766490513416),(1624,58337681405932862709162129),(1625,487302628465916385529092530473523625476100),(1626,125908847075529),(1627,1387137825308483604),(1628,77378373745318368619258009),(1629,1855527031841275912),(1631,1603340847884836900),(1633,140754200338601),(1634,1387141674270367764),(1635,1396151622304153622),(1636,508962287592579113),(1637,2150150844642001512495151921020932),(1639,1607818055877165076),(1640,46733606707231),(1641,9187491980684071280793),(1642,3578916065323333632017),(1643,1031448024021835924),(1648,13208364209364596613161),(1649,62569327548896197049720968),(1650,1387144423049437204),(1652,486442092378890272),(1653,1153027618216861745),(1654,959354691829022867),(1655,1387155418836803634),(1656,869282149525799060),(1660,495449291633631264),(1661,125908377215124),(1662,3615931166605422510100),(1663,108202661339699891323461673),(1664,1013416029299327124),(1666,7084265880767993774144),(1667,14295867540),(1668,28991782972),(1671,56628540252207),(1672,136905372770529),(1674,11363649242107862130708),(1675,229254684647484),(1678,9445746397715199697049),(1679,1117016417277452433),(1681,117111142949011),(1682,1013429776953188487),(1683,11363865441279261712425),(1685,27985092668),(1687,3210116308882340356127),(1688,262470492295739760873408970758),(1689,7895967656007152246870),(1692,1121476580557750326),(1693,31133566520765789206003734),(1696,106113677393950),(1700,1121522216397709481),(1702,855784545655709831),(1703,72846082459332233862955144),(1704,87971199082632),(1706,227056735281214),(1707,508963389520199728),(1708,136905372770497),(1710,77379554359467530198991007),(1711,13134536697924534214661),(1712,1035947774888738918),(1713,231996580512209642867168365971931688062348587067129862),(1716,10957829906074121445417),(1717,186922681647172),(1718,12101501001654058950673),(1719,11806425149670294986793),(1720,1013410532143865992),(1721,1878091761571389541),(1725,7932820615056929751176),(1726,132506520494249),(1728,1603338098971279396),(1729,83568588398613),(1730,761196308224704657),(1731,7121262956101197283358),(1732,860288145685758111),(1733,6715263423305535332406),(1734,8264830478786853863454),(1735,1121528814003601508),(1737,761199057473577093),(1738,633893309312749000191349375135),(1739,9187527987483609169974),(1742,1117016417612955807),(1744,75263934125553948018868278),(1745,8782545821618991665833736719728646),(1746,14094348400291534848054),(1747,59379332825141),(1749,10939957300),(1750,15033884768),(1751,1499288),(1752,1116979574845644865),(1754,47834460594196),(1755,9150485842614597361746),(1756,508963387439824934),(1757,9150485842614597378133),(1761,1117003218775326857),(1763,8560158547195238596744),(1766,72846340934452039239540881),(1768,136350783955029),(1769,1116998823279255582),(1771,3579091736499086163988),(1772,423374103127711776),(1773,945817323322278858333910212652),(1774,1085497268072390820),(1775,136905304703030),(1776,824246703410585736),(1777,819741997962616886),(1778,34155954856764911877791785),(1779,436896998315261972),(1780,2398346975800010866708),(1781,9150274191577006022788),(1782,15237506057472647290921),(1783,1026937276964839565),(1784,83572548182049),(1786,423374103261913120),(1787,8560302672830822645896),(1788,8265100695865148883040),(1794,13245154096577637564447),(1795,255046176679795876100739244063),(1797,60479649800245),(1798,515045625780947561594479698065),(1800,1720437186975457367),(1801,869295344068010120),(1802,8449568166842304110745),(1804,1044949476249731207),(1807,72544035579977141976752192),(1810,255046176679795873351960272937),(1812,819747495520755752),(1813,8855396506221370654736),(1814,53332622614560),(1816,589386673542727774707744133008072867201028),(1821,1387155418501275701),(1822,262472003526792244406902038574),(1824,508963389252026421),(1825,4169428067158266970153),(1826,51683221053495),(1829,255046176679795871702692831273),(1830,118207298977924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236c4ae841511c1 0x7401988670c2a 0x28ba00ec8e311b2 0xd4c54f40338b76) (w 0x185401988da8097 0x257447080eb11b2 0x38c3e340338662 0x23840258033118e)) (q (w 0xce46c80eb12ba 0x12e07185ff186d 0x285431486111901 0x22dc1c98a9f09f2) (w 0x32413a88e117aa 0x76c02588c715a2 0x185446d80331062 0x25241a988d9005a))) (q (q (w 0x249a00ec8e3003a 0x184452d403397de 0x10965f08b6d0e5a 0x289415f866305ed) (w 0x10942f0866f163e 0x309c12d85c509a2 0xc042d68b67035a 0xe4c27c881d0f26)) (q (w 0x1334064809105aa 0x73c19388c7081e 0x20c40258ad10fb6 0x9dc4eb87f70492) (w 0x237436b88e106ee 0x155c0168897100e 0x190430a88db11b2 0x14cc1968b6510ce)))) (q (q (q (w 0xafe40d88308097 0x12c15f895d16bd 0x276c46c861511b6 0x21fc5b288670c82) (w 0x764718533003a 0x14242fa845d0a91 0x1a1c34789050e96 0x9e44a9805b0406)) (q (w 0xcec1bd87db13ee 0x65c01683f5064e 0x2d9443381db0c82 0x185446d85d71062) (w 0x238c00e8d1111c2 0x175c19883f4805b 0x219c0ed8d1111c2 0x20c430a88db0c32))) (q (q (w 0x238c00e802d10fe 0x2954699865a805b 0x188c433887f082a 0x166430c88e1065a) (w 0x14cc00e802d12ba 0x76471861511b6 0xb600e8baf11ad 0x38c31184d505b1)) (q (w 0x4562dd81148097 0xb6471802d1291 0xb2101c17716f1 0x236215fc8e30fde) (w 0x238401686d71986 0x238c30a88db057e 0xcb60c0854285ef 0x36c3c98ab5118e))))) (q (q (q (q (w 0x1ac699807b0d2e 0xb44aa812316a2 0xafc470801d11ae 0x34cc6c98b32857f) (w 0xafc07c89f701fe 0x188430c861502a6 0x2da215fc8e305ee 0x325434b4425974a)) (q (w 0x1356093812300d6 0x1ec45b853d0f25 0x24743bb87130102 0x2a4c30c88670fb6) (w 0x7446b88e3057e 0x1e4c0958cd48a7b 0xda41b782ab05fe 0x1cf4029821d1b8e))) (q (q (w 0x1354076853d1aa2 0x1f6c549833b084a 0x235c17b8621057e 0x1864433802d003a) (w 0x11c447042bf91c6 0x1f6c279870904ee 0x5c40c981890f26 0xb430c8867057e)) (q (w 0xb600e88d711c6 0x238213bc31113f5 0x153429d846d06ee 0x238c0c9879309e6) (w 0x1c4c0a98a9302e2 0x2d94433891d0eee 0x376215fc01d11ae 0x219c15f887f153e)))) (q (q (q (w 0x235c0a98a9316ca 0x2afa15fc171003a 0x219c2798a9f02e2 0x1f6c0c4887f16ca) (w 0xafe00e88d7057e 0x235a17bc32904b9 0x219a17fc01d09e6 0x2a7c0c18b65157e)) (q (w 0xbfc1a9801d11ae 0x8b44e382d48653 0xdf41bc8091005a 0xca443f82bf11c6) (w 0xddc59a87da845b 0x219c11685e903fe 0x201c1bc837d06ca 0xbfc15f801d11ae))) (q (q (w 0x21fc47180910f26 0xa3c55441ff8652 0x7fc31f88e10bae 0x236c04887930302) (w 0x20c400e88d70c2a 0x238c194887f005a 0x2472048c2d705fe 0x1f6c43381ff9922)) (q (w 0xc0440383410686 0xac2cb8084845b 0x4a465282d90ec6 0x25342fa43438c46) (w 0x1e4c23885d70c52 0xdec44a88e104f2 0x185446d822d0492 0x238c15f801d11ae)))))) (q (q (q (q (q (w 0x201c2d6830105fe 0xca443f80910642 0x119c1428b48845b 0x1e9437189d50be2) (w 0x2a4c285804f10ce 0x1d1c58d88570a12 0x18a43af8767126e 0x7446b889711ba)) (q (w 0x175c17f832910fe 0x185446d802d1062 0x8b431f88e111c6 0x24418085ad04b6) (w 0x24643f88e3100e 0x2d64555422d8652 0x23640bd80c901c2 0x236c493879b064e))) (q (q (w 0xafc01688310c2a 0x5ee4718329118e 0x219c2c8846111b1 0x238431f86190c46) (w 0x199449b872302f6 0x281c3b5875f0eca 0x236c44b88dd0636 0x20c400e88d70c2a)) (q (w 0x21fc11682bf005a 0x1b7200ec8e30652 0x354251831b0702 0x275a00ec22d003a) (w 0xa3c59e402d8322 0x238c48088750f3e 0x60c039417b920e 0x8b6213850280e7)))) (q (q (q (w 0x5dc287898515a9 0x13cc18d8ae70fd2 0x13cc18d8072857f 0x1d74307857880e7) (w 0x17d217fccb70592 0xa3c2eb850d18aa 0x242c480879f0302 0xca600e883f11de)) (q (w 0x13fc6928bf1165d 0x1b465a83a910c2 0xd964cc885f076e 0x92e1fd80510495) (w 0x8b21bbc58307ad 0xf5426783fb09ae 0x872116c06d020e 0x15c24a81270162))) (q (q (w 0xff45bf842700aa 0xd94036859b1c2a 0x32d44cc885f076e 0x143c4b740b18752) (w 0x23bc3f4883b02ee 0xea41f98a448703 0xe021ebccb5084e 0xafc446819302d2)) (q (w 0x2cbc0ec84d900e6 0x109c22e84df092a 0x5a641f890b11de 0x165c0b484790651) (w 0x1ffc22e83d707fa 0x74036837709be 0x217c1db8365045a 0x2c41d48cb51332))))) (q (q (q (q (w 0x11c40c0853e82d3 0x20ec3cf870d03b3 0x1b426f81890496 0x1fa42878202857f) (w 0x64c125420391de 0xafc10184710f3e 0x242c41f8073111a 0x5a4200859711de)) (q (w 0xd94116801d0162 0x1ffc42f83b700da 0x32d467d89990752 0xfe4036838a80e7) (w 0x20456740b18802 0x1b841c588b307fa 0x26641d487ff10be 0x29f20b4c0730b26))) (q (q (w 0x9440de89770c02 0x217c4cc80b10ffe 0x1b41fe80570dc2 0x6f61d480730b26) (w 0x6043f4850f16f1 0x2232101c8ef0f3e 0x80c4aa816f15f6 0x1440de801d11de)) (q (w 0x135c26c83d500aa 0x5a4036800f07fa 0x32d4213845d0ffe 0x2c423b848d0912) (w 0xea442f89990b26 0x1b12028c0730dc2 0x16e43dc831b1be2 0x122422e80511302)))) (q (q (q (w 0xa404183a9091a 0xff41fc848d19f6 0x137c2c980510752 0x1ce0288bac8053) (w 0x942041c0510f89 0x164c1d483e301d6 0x20c30a83e116fe 0x33ea014c02900e6)) (q (w 0x12c4028802901ce 0x11dc1e940298752 0x12242814073801e 0xe2c20383f90962) (w 0xa457885930dc2 0x120c70c40b18752 0x2a441d480b100e6 0x1f12039c5930052))) (q (q (w 0x38642b585f9133e 0x2bc454880730826 0x1441d486e10052 0x75c47a40298b26) (w 0x1dac2be866503ba 0x175c32e86290e5a 0x24dc3f540738636 0x20cc304883e8163)) (q (w 0x5a60c7854e81cf 0x20fa0b7c18b0f4d 0x38c34041bd8c2e 0x18640c58825082a) (w 0x6c4138615106e 0x15420eec7a7107e 0x80e41f863d02de 0x228423d816f0aa5))))))) (q (q (q (q (q (q (w 0x77441e863d0406 0x3c4586416f907e 0x29c41ae41dd865e 0x2c043bc86c1066a) (w 0x6c41381bd1062 0x6c4138175107e 0x5be0b787cb107e 0x80e58083351859)) (q (w 0x1824419422d82ea 0x1e9a0b7c83f02de 0x1994406424b80a2 0x38a431b87790ee2) (w 0x209c0b785091072 0xe74412883f0036 0x9463d3883f0c32 0x6c41e8a7117f5))) (q (q (w 0x182441982510c7a 0x185441b816f0a12 0x92c22642bf907e 0x18f441e82bf106a) (w 0x1424304883304a2 0x20dc0de883102de 0x1dc20b7c83f0c2a 0x5bc4178b1b1a56)) (q (w 0x78a125c57b14e2 0x344441940438086 0x20fc125883d0c12 0x20dc30a883e83c7) (w 0x110c44441e383c6 0x1b8a125cc1f0446 0x20f42ec89d51112 0x15442a7863d08ba)))) (q (q (q (w 0x24dc39387a70316 0x18a43b5875f0d82 0x14643e58a7109f2 0x209c419851b0a2a) (w 0x185400d8609106e 0x14240de8831107e 0x5bc417882903c6 0x295c36484c6837b)) (q (w 0x185441b816f105e 0x344441e801b104e 0x14040de41e3907e 0xfda0dec1e302de) (w 0x1dc41408289060a 0x2f542d5882c83c7 0xc5424b81bd106a 0x20bc27c80e7107e))) (q (q (w 0xfea128c5bf02de 0x293403e848b136e 0x1ad43c187a7071a 0x1d9436087230832) (w 0x39c538862b0ed6 0x185400d8837104e 0x94441e85bb107e 0x20bc0de883509f2)) (q (w 0x2594677401b82de 0x2b5437884ab0c22 0x20fc00d854481cf 0x231465588e28037) (w 0x1dbc30a8d6082df 0x94628f876e837b 0x8d2140cd830f69 0x28620280270142))))) (q (q (q (q (w 0xb6c062805d0d29 0x6c210879e80bb 0x77215fc28d0522 0x61c05941dd82ea) (w 0xc1640f8bf28167 0xca608389931189 0x31e4442850711fd 0x24e4580432f8c2a)) (q (w 0x92c6ed435d96c6 0xe0630a87c48497 0x6bc17f8bd7188d 0xb3c30782bb057a) (w 0x44c44742bb8592 0x16143f685850f16 0xaf60cb88108227 0xbfe47187c11201))) (q (q (w 0x18d21e9c01d0f6d 0x16642b643d58eda 0x39e06a80e687af 0x56e28e809902b5) (w 0xfce3a280510bfd 0x38c61b803705b1 0x27c21f9c3f30ffe 0xb5c1c4831f16e2)) (q (w 0xc343ff87e50ff6 0x1e8c4e243f981c6 0x41c6528125032e 0x1f943ff842d01c6) (w 0xfe41da83f2880b 0xfce00e87ff080a 0x6a20cc61711dd 0x106400e421f843e)))) (q (q (q (w 0x6b442988f88843 0x5c17282c10c1e 0xcec27c8a13120e 0x6c30b87e910ea) (w 0x3b446a87fd0602 0x32140918129061a 0x108430b82bd032e 0xaf61f9801d01be)) (q (w 0x65c160ca591165 0x29643a942e58c2e 0x109e00e82bd05ca 0x22c04486551369) (w 0x19f433a815b029e 0xcec314876b0ebe 0x96c30f84d110d2 0xc0418f85ad0276))) (q (q (w 0x5c409588e91016 0x64c3ca84f905ae 0x2324213818912c2 0x1d4c06c890d13e2) (w 0x741f982bd05ca 0xffc2b483ba8113 0x133c001844b0b0e 0x6a045c06d020e)) (q (w 0x10cc5c7413b8382 0x242c3218b4d0aaa 0x21d43f4833b0812 0x53e30b83010b5a) (w 0x11bc31c85d71745 0x231400d890b051e 0xb8c3088afe857b 0x1a24343897d1236)))))) (q (q (q (q (q (w 0x24040d481db040a 0xdf413c861b05aa 0x1fa419d82bd0c86 0x185c46a879f10ea) (w 0x53c00d806700b6 0x149428f8523001e 0x187c03589c50a12 0x129c6528107024e)) (q (w 0x224210800d032e 0xb62006c01d07e6 0xc840e2408981b2 0x71655a8660829f) (w 0x1f9a102c1891af5 0x2c3a15ec8730eb2 0x26f462c41cb8396 0x1b844ee8a77037e))) (q (q (w 0xb8e58980810b42 0x1532018c03104b1 0x1e7c2898ae11242 0x64c3f488f909e6) (w 0x20414d8a770952 0xd4c1f18617160a 0x33445e42598dc2 0x231445f88bb0c2a)) (q (w 0x23542b088f8819b 0x7a448680cd0c2e 0x7400682590a66 0xb9603583b6819b) (w 0x40c14d8a5916d2 0x1c344b587e70312 0x234c47b839312f6 0x74066890b0b02)))) (q (q (q (w 0x336006853303d2 0x62465c8b6f0b59 0x44c2d287590fd2 0x191430f813510ea) (w 0x33452a81c10c2e 0x3412c86e10a66 0x33600684f3003a 0x24741c9897b0ee1)) (q (w 0x1d6449a4113926a 0x6244a3413589de 0x7a446a81350fd2 0xb8c30b88c50a66) (w 0x14cc0f4801d019a 0xe342b940cd801a 0x3240e38181131a 0x9cc1a383410f3e))) (q (q (w 0x4d45c187e90b72 0xde4462827908d6 0x13b44108b0506fa 0x7064858a9911aa) (w 0x64c3f4849f0f3d 0x19140e081710312 0x187c43a85331216 0x70654c88d509da)) (q (w 0x11742c9891f1845 0x247438488c50ee2 0x6241b387e9026a 0x231212cc4ed02e2) (w 0x27c409a88b3094e 0x2d541be82fd0fd2 0x187c43a82590fee 0x2a6446a81cb1042))))) (q (q (q (q (w 0xb8e25382c084b3 0xc217ec0d905ad 0x1fa41a081c70b9a 0xda417188c5026a) (w 0x2354410825906d6 0x7f2018c1cb1532 0x240429f81a903b6 0x18c236818105aa)) (q (w 0x9e4158879f0c36 0x21d41718375118a 0xffa0e3c1cb0c3e 0x231422e8593137a) (w 0x4743f481350e12 0x187c43a81710312 0x72c0e384ed1042 0xbf454c88d509da))) (q (q (w 0x740e082d70062 0x23e4066801b001a 0x6240ff87e88063 0x70620283f8823b) (w 0x5b40b385290279 0xd04160800b0146 0x235409a87e913ea 0xc8417188c50382)) (q (w 0x13cc08e85ad063e 0x208430f88750602 0x604236870e8017 0x13cc10280710f3e) (w 0x28c3ac87e88147 0x231208ec0df09e6 0x2c06f811d0072 0x187c43a80310602)))) (q (q (q (w 0x2e006801d11f2 0x4943f4810916e9 0x21d2018c077061a 0x1fa448e80398c3e) (w 0x24dc01888c50146 0xc0427986290ebe 0xc7445540a381be 0x21d431484690676)) (q (w 0x247c389853b0f3e 0x64c07681090cfa 0x1de43b8877702e2 0x231401889e9024a) (w 0x13b43f485130226 0x2a643fe88d5040a 0x3400e890d0146 0x2632018c0df120e))) (q (q (w 0x7ba051c39308da 0x2ac4b8861b0c3e 0x26f414d852f0116 0x41c05188c50652) (w 0x36445984ef0302 0x208400685330192 0x1e7c00e81c111aa 0x156c01881cf044a)) (q (w 0x22ca045c0cd0016 0x492051c0fd020e 0xb5400e80a30116 0x1a6a045c00b0062) (w 0x62409b40ab8726 0x1b445989f105ae 0x22c05588c505c6 0xb540d481cf0452)))))))) (q (q (q (q (q (q (q (w 0x70446a84ef0036 0x2c2ad801d0062 0x22e3cf800d019a 0xb8c46283931ad9) (w 0x1b5448e87e90312 0x21d43af8765126e 0x22c180861f0c52 0x2354277801b0f3e)) (q (w 0x2c00e80310382 0x318a045c00d019a 0x31ac0b689b50a12 0xd0404e83e9035a) (w 0x1dc430684990e46 0x21d43b287e90da6 0x18a40898d170b56 0xc842d6861f04b6))) (q (q (w 0x2084483890d0602 0x1912055c3930326 0x47613988050562 0x4d64c487230e71) (w 0x19ba09bcba30039 0x18942e2813717fa 0x4d43b2890d0c6a 0x32c41938bdf046e)) (q (w 0x2084299811d0452 0x28c05589230ee2 0x23141c984ef0036 0x34045819305c6) (w 0x2c01881c111aa 0x1fa2055c01d019a 0xb8c46280ab0226 0x70446a808b0326)))) (q (q (q (w 0x3400e800b0062 0x5b2005c01d0c2e 0x6340f6852d15ce 0x27418f800b0976) (w 0x208444a86450b5a 0x13cc2c6400d8312 0x22e00581810063 0x1e7c006845d0549)) (q (w 0xc841a084f30116 0x143429988210602 0x2b9c091400d8016 0x3243c089b28117) (w 0x18dc3b8897d0116 0x20141ba814f064e 0x2c28681890562 0x208413986451042))) (q (q (w 0x1eba045c00d0a66 0x13cc15e409d81fe 0x24bc43240ab91da 0x12ec59688d4819b) (w 0x23546dd88f88227 0xeda08ec00b1216 0x21ca04ec09d13d2 0x274416241358ace)) (q (w 0x1f742958868826f 0x1fa42798758827b 0x2a4c427414f90ea 0x4f609e800a831b) (w 0x45c492840f0a61 0x290c0cb800b0976 0x31dc57386431506 0x2e2c43a41ad9702))))) (q (q (q (q (w 0x162c180800b0fd2 0x48c0d683b7124a 0x2ba46528b8105ae 0x19041a141ad832e) (w 0x2ba4094807d035a 0x2a2c61c41ad832e 0x23fa0e0c61516ae 0x125c0e08873172a)) (q (w 0xbac46641c18c2a 0x70446987d910ca 0x1644266832708ba 0xac0e78273112a) (w 0x3b416c834300b6 0x19041ce80070252 0x18540af8d01073e 0xb5c190800b0976))) (q (q (w 0xae00d81ad032e 0x341c20b847d1255 0x266c4a081cf096a 0x33400541c1811e) (w 0x9c40e081c7965a 0x442d68bd9112a 0xc8400584bb022e 0x329401582d7063e)) (q (w 0xdea008c1970246 0x3d430182b102ca 0x460cb81230022 0x2120b2cb990015) (w 0x65c5918823194a 0x12ec01581c68383 0x6b400881c10016 0x1b543a38676838f)))) (q (q (q (w 0x1dac3b287670d1e 0x97c47c86290397 0xb4031890b08de 0x13e441088c50f3e) (w 0x71c46a801b0602 0x6b416b80110382 0x72a008c00b0056 0x242c08e862908de)) (q (w 0x235427c88c50f3e 0x6c16b83010382 0x6b401580110c86 0x70632180f4823b) (w 0x335c2a380a1165d 0x266c0388c370fca 0x7045cc80cd1646 0xdbc32186e1023a))) (q (q (w 0xc84005802b0022 0x6b40cb82d7063e 0x25a441182e48023 0x241c060402b9646) (w 0x190401588d50143 0x440d6800b0c86 0x2e644108d948057 0x336005831f0642)) (q (w 0x65c0af821305b1 0x45c4b488d4823b 0x12ec0d2820f177e 0xa542d641a58642) (w 0x25a408941c18dc2 0x71e00584bb022e 0x54c1a087fb127d 0x70410a837b038e)))))) (q (q (q (q (q (w 0x4a40918af5034a 0x65c190800b194a 0x44015811d019a 0x200a008c2d7035a) (w 0x5cc3ca402b8ff6 0x1532066c2090fba 0x1e44279850d0d16 0x3438487e8823b)) (q (w 0x13cc238818110ea 0x4740f4839d0f3e 0x23ba0d2c3010016 0x69446481e9073a) (w 0x26841a188ee834b 0x1f746a0834106f6 0x2c43484f9158e 0x1b8418f83210602))) (q (q (w 0x6b616b8011034a 0x18a421e80231b15 0x6940d684ed0a1a 0xb5c00883010016) (w 0x13b4549893a834b 0x2e243ee41ad8976 0x25620d6c1ad10d2 0xe74466886505d6)) (q (w 0x53c00d800b0c2a 0x7063708273015e 0x6364ac81770319 0x6b409e81c103d2) (w 0x64c1398895064e 0x12ec37081a5015e 0x4416b83010016 0x7060c98d84834b)))) (q (q (q (w 0x53a0c6c4bb0319 0xc9c0e0818d073a 0xac1398895027a 0x64c05780110016) (w 0xdec19381ac831b 0xb5c18080ab0562 0x6340c981a50022 0x1b84139418d8016)) (q (w 0x34477418d831a 0x92409a88ec801b 0x18542c080070682 0xb5c190800b001a) (w 0x4d60c481a50022 0xa74469839d0019 0x16b41a0837b1342 0xc840c481350056))) (q (q (w 0x69400882d7063e 0x4f4018800a8057 0x440c6802b019a 0x4409e402b85ae) (w 0x22f417588628063 0xe3405783f1002a 0x137c4928af1010a 0x1094259846500b6)) (q (w 0x7a400d8ca50252 0x12ec0188a9306e2 0x17a432286150016 0x2be16b802b0022) (w 0x13cc43287590fb1 0x8c49b8da4819b 0x13cc06686290ebe 0x17a43228615015e))))) (q (q (q (q (w 0xb5c01580110602 0x2c25d80311526 0x2ac31f814e8047 0xc401580110046) (w 0x4a441180848047 0x128c25780f5194a 0x18fc01182d706e2 0x47446940318056)) (q (w 0x3e404e81c5087a 0x22d204ec0f50246 0x2ae5bd82c50822 0x14341b883010139) (w 0xc4015863f0016 0xb5c0088023001a 0x33c457a8458813b 0x270c16b802b06e2))) (q (q (w 0x3431f809d0046 0x8c16b802b0022 0x2be4f4858a813b 0x37b43af40cd8246) (w 0x13e406086290036 0x23240f48030823b 0x175c45c83c3023a 0x18fc47388ed019a)) (q (w 0xdc4180800b0c2a 0x21a447480230056 0x23bc00882d7013a 0x36b4008c011013a) (w 0x205c00687e88047 0x186416b802309e6 0x1fd4091400d8022 0x3430c819714e6)))) (q (q (q (w 0xa8c17740238022 0x2d045fd81d30a36 0x242c480802311f2 0x36ac19f89cd0c3a) (w 0xb5c19083010016 0x440068619032e 0x3384318864a801b 0x245c4f281db14da)) (q (w 0x2c4406086e90036 0xf0c43988d31206 0x365c07887de8023 0x8e27c81f91686) (w 0x21943ec8e071195 0x1fbc688801b0046 0x16041e18011005a 0x324005861902be))) (q (q (w 0x460d3800d01c6 0x242c01689cd1731 0x3400580111366 0x26ca008c197034e) (w 0x5ea011c00d02ca 0x327400d88c50786 0x12ec486862f0df6 0x6740cb80230aea)) (q (w 0x2c00680df01b2 0x13c3f440238022 0x1f0442c8dd10a12 0x26cc01188a3118a) (w 0x440ce81970016 0x8e00680df01b2 0x5b40b3831f0d65 0x11406183411aba))))))) (q (q (q (q (q (q (w 0x18bc37d81270b4e 0x65c0d3857501fe 0x364008819d0bd2 0x19040af800d01be) (w 0x1f04008402b8046 0xecc3ec40318016 0xc428d87e30f9e 0x34071890d0036)) (q (w 0xac00880230c32 0x232a018c00b0786 0x2a043ef886b128a 0x38c005839f0062) (w 0x8c5d08619001a 0x1f7a018c02b0022 0x206400d8bbd176a 0x1174018897708a2))) (q (q (w 0x19045d0802b099a 0x442f485d70046 0x3407184bb032e 0x5dc6f340118016) (w 0x32417588691362 0x1f742f587d88047 0xc60c486fa8057 0x38c06480230055)) (q (w 0x4400586190062 0x3406f80d9033a 0x8c62689b28047 0x44005800d0192) (w 0x22c3f440238036 0x379c0c081770f3e 0x32400588ef1366 0x441f18097001a)))) (q (q (q (w 0x282011c0230057 0x38c0058353019e 0x13e01183e3001a 0x13cc01585e903bd) (w 0x2c5446580111192 0x34071804f034e 0x26cc00640238046 0x60452882488057)) (q (w 0x1d643ec89590312 0x1434339863f09e6 0x8c4d581a713a2 0x219400580111192) (w 0x34071802b0c32 0x24dc1318a968057 0x14542e086cf13ca 0x2a8c18e830b0dd2))) (q (q (w 0x2c441e187c1022a 0x23a445c84f9162e 0x32448684970bd6 0xac0118011001a) (w 0x1fdc1a0404f8016 0x146c3ee89610492 0x2c443748917121e 0x34064864d11da)) (q (w 0x440158497034e 0x2c02780970786 0x18fc32688ec8117 0x13c04b83c30116) (w 0xac008800d0192 0xf0c462404f8016 0xac00680c90c9a 0x23bc027800b0046))))) (q (q (q (q (w 0x6a008c011009e 0xc74111402380d6 0x2a8c314885b17fa 0x14342e9819f05e6) (w 0x13e448384970022 0x25f438686e9126e 0x231458886f10ed2 0xae005800d0192)) (q (w 0x2fc28a89730f91 0x125c5fe8a951546 0x1ba449b891709f2 0x13e58886f10ed2) (w 0x2434596802d1216 0x21d441080c90976 0x3400889010c3a 0x2c01588ef118a))) (q (q (w 0x6044f7879e8057 0x23bc6f3814f02e2 0x240430e80c90eb6 0x36406f88b30022) (w 0x22e005802b001a 0x1dc41bb897d02c1 0x1fa43d48b4711f2 0x242c62681970df6)) (q (w 0x21d4015806d0116 0x22cc48084f90c3a 0x37c064800b092e 0xb14008800d01b2) (w 0xae008800d01c6 0x23c4473859702bd 0x1f845c987a9164e 0x18642c0803110da)))) (q (q (q (w 0x3643a780c907c6 0x233400584f901be 0x34071802b0c2a 0x13c47f408b8022) (w 0x21b464f87e1005a 0x245c003890d0c32 0x22c45e8b110dd2 0x185407188cd0192)) (q (w 0x2c008800d0056 0x159c30c886c805b 0x38c466808b117a 0xb4473800b001a) (w 0x2e01586150022 0x175c58d870119c1 0x462898b78801b 0x1f843ee8ba10fcd))) (q (q (w 0x2c0c005402b8c2a 0xb43f788d2805b 0x754149805c809f 0x18403183090d1e) (w 0x1cac09c873501de 0xae41e18cff0dde 0x1ca42e381b103b6 0x22e30b801c80bb)) (q (w 0xd4c027805d0035 0x219416288cf0016 0xb404580970c32 0x9041198624809f) (w 0x1d7c34e85b9066e 0x242412684111252 0x143415c81f503b6 0x6241a0837a80bb)))))) (q (q (q (q (q (w 0x2d1a04ec615000e 0x2743ec80f11776 0x17400d8d7d055a 0x16440af88c90a1a) (w 0x22c1e1804f1196 0x243404b88d30c7e 0x186443282c50016 0x33c45a404f805a)) (q (w 0x740af88c913a2 0xb141a986170b32 0xb2a02ec04f005a 0x1cfc5988065182a) (w 0x2dcc343869d0796 0x274428686a9001a 0x76c1fa82b9121a 0x22c032c01b0bae))) (q (q (w 0x2c46786411192 0x2194162805d009e 0x19204ec02d0c32 0x174027800b119e) (w 0xb430c8865058a 0xfd2032c617003a 0x27642eb8b3d19d6 0x22d400e83c300ca)) (q (w 0x76c04e88190c2e 0x24341a9805d0036 0x186443282c5119e 0x1b5a02ec04f005a) (w 0x232c027835313b2 0x274401682c500ba 0x1ca400d8977116a 0x1864432804f0b76)))) (q (q (q (w 0xb1402e88cb0016 0x22a032c08b005a 0x13c2f486150156 0xb403286411192) (w 0x1941f180ce80cb 0x232c2dd87290036 0x1864432804f00ba 0xb40058353058a)) (q (w 0xc046a08bda805b 0x81c286851b124e 0x117c1c7842b1682 0x74c30b801d0bae) (w 0x2042d189990542 0x13e005802d00a2 0x13c02ece0b11c9 0x204c02885d70016))) (q (q (w 0x13e0168617003a 0x7402785bb00b9 0x2c02888130c2e 0x2a027c5d7005a) (w 0x17604585d71c16 0x2b1c26f83170aa9 0x1c54317831b0fbe 0x2f1c5358c3701b6)) (q (w 0x23940cb86410c32 0x742f4802d0016 0x3092032c5bb0c2e 0x249c58d8c090a32) (w 0xb3204ec5d7126e 0xc6c050c6291586 0x6a404e875f0d3a 0x190443483d70572))))) (q (q (q (q (w 0x7403286191986 0x17042e1805d0c2e 0x2c48685af0b72 0x2a1202ec04f005a) (w 0x1f7a032c00b0ebe 0x1f74015815f0b32 0x1ac3f5896301fe 0x38430b83b7003a)) (q (w 0xae016835301b6 0x3e43ee8d49186d 0x20446528123076e 0x22a04ec02d1a82) (w 0xac04e80ab8a1a 0x19449b8b1b0bd2 0xae2eb804f00ba 0x2c6c015851b0115))) (q (q (w 0xae02e8065126e 0x2f3c6f080471bf1 0x113a027c8690fba 0x1f3c27e8b2f078a) (w 0x18646698521178e 0x146c6a0804f0c82 0xc9c2848617003a 0x17a401689271636)) (q (w 0x2c3298cd280bb 0x1f741a2804e80cb 0x146c6a0806510d2 0x21a2027c02d0a12) (w 0x32415d40658c32 0x132c0768d010636 0x21bc1e186a70c1a 0x13c03286191b42)))) (q (q (q (w 0x19942eb890d06a6 0x1dcc3978a310ef2 0xac00d87210f36 0x1743b8891f15c6) (w 0x23aa027c08b0016 0x1b8c4da891f0e82 0x145439689e5050a 0x342be8b3d0a32)) (q (w 0x239402888b90786 0x76c2eb890d11d2 0x272448f8a10801b 0x33842608b1a80bb) (w 0x1aac396877105ce 0xc0402e81db0bae 0x74006864106f2 0xcec19b8d410c2e))) (q (q (w 0x83468789bf064e 0xb4005804f0572 0x36015801b0bae 0x3430b8e0b0039) (w 0x1da2006c00b0bae 0xae50384f30566 0x13e0058617003a 0x5444980e10b15)) (q (w 0x6241f1802d0f32 0x153200ac6150fc2 0x1fe400d408b89e6 0x22c47380c181d6) (w 0x24dc3898911002a 0xc6c5b1875f0ed2 0x186443685e90016 0xb402888f107c6))))))))) (q (q (q (q (q (q (q (q (w 0x239a00ac615001a 0x5418d80c10156 0x2c1f1805111e2 0x56006802d0c2a) (w 0x185400a804f1179 0x18bc54d404f801a 0x65c0168bc7013a 0x27615b81bc8117)) (q (w 0x29423e80d7076d 0x169c04e85270aa6 0x211c3f083ef0116 0x57c320801d178e) (w 0x13c4738617032e 0x3430c886d002a 0xb430a800b0bd2 0x1a7443c87e0801b))) (q (q (w 0x35843a78d150d8e 0x30dc0ab8d230192 0x65c6038bc70772 0xcbc00d809707c6) (w 0x164430b801d06a6 0xae431f86231b1e 0x3447f861910da 0x560058615005a)) (q (w 0x6c400a8a2911cd 0x188c4368d8f0572 0xcbc31f86190036 0x1854005835311fe) (w 0x11843ef4015801a 0x1864005890d0f9e 0x16c42c887ef0036 0x188c30b801d0822)))) (q (q (q (w 0x5400680970c7e 0x38b2027c00b15be 0x185c549804f02e2 0x2b74005404f8016) (w 0x3402787e70a26 0x273c5cd879c809f 0x74286802d0016 0x22e006804f0c2e)) (q (w 0x6c3c385c90f2d 0x2e6c3b58327044e 0x16c42c88a07192a 0x188c31f850d0822) (w 0x22c31f86190fde 0x13c0c48617003a 0x5400680970016 0x1d2409c8714809f))) (q (q (w 0x1e1c09c87968117 0xfbc363800e813b 0x4e447240a5980e 0xcec45740ab90d2) (w 0x272066cd970fbe 0x75c2dc8b870f9a 0x198c5d88cbf18d6 0x1a8c35289e50e4a)) (q (w 0x1a643e782cf0d3a 0x3342ab80190362 0x10e423d854908aa 0x22c26f80a5001e) (w 0x55c69184b10192 0x301c5e383b9186e 0x2c48680ab032e 0x6c1f18619009e))))) (q (q (q (q (w 0xf0c31185910fde 0xb431f8617003a 0xc6c0068097002a 0x18345f6408b8016) (w 0x298c17a87310996 0x1f9c0ed851b0676 0x3b466180f90036 0x32940918c37076e)) (q (w 0x185c5be801d0c82 0x2f1c04b83e3002a 0x23b430c8873032e 0x34045802d009e) (w 0xbb439f8d62813b 0x1a74351891b0d1a 0x5448681db198a 0x7432081971206))) (q (q (w 0xc6c30c88730c2e 0x324005804f11da 0x22c04e8c210076 0x2ec2052c00d005a) (w 0x332c3a640ab9c0a 0x360455c869d072e 0x145a066c557059a 0xbc40b9866f09d6)) (q (w 0x85c15589a10f3a 0x178406681a9036a 0x1c943988c6b0d72 0xf8c5be8903121a) (w 0xc6c43982b9012e 0x3240058615000e 0x1ac0cb80530076 0x1f9c28d8619172e)))) (q (q (q (w 0x7404e8c210c5e 0x23dc2ab802d0c2e 0x57c052801b0b32 0x34045804f11da) (w 0xaac3ce4015802a 0x6dc0da8217012a 0x19e435182cd0352 0x23dc28d833b002a)) (q (w 0x166403587e7172e 0x14c052801b0c5e 0xc6c04e80c91842 0x186400e88730572) (w 0x23b430b819702be 0x34027808b1206 0x36016800b121a 0x181a00ac31b0aed))) (q (q (w 0x3401c402d8b9a 0x1ae10d801a809f 0x2c3f4880111dd 0x65c027829b001a) (w 0x2752027c107024e 0x1df2045c5c109e2 0x29ea04bc17f02ea 0x1df204ec0df01b2)) (q (w 0x5d43ea817f00e2 0x48c652812901f6 0x19c04b40a582e2 0x38c04e80e9024e) (w 0x1e7a04bc171014a 0x19c30c809d82fe 0x25c0808171024e 0x104c30c876e80cf)))))) (q (q (q (q (q (w 0x37c06c8407081a 0x362465640a58372 0x33616c882b0352 0x25c03380a504d9) (w 0x235a033cdad06a6 0x19a04bc8c91b6a 0xe22033cdaf0306 0x6a052c8b30d42)) (q (w 0x122423a40cf8b42 0x3a60c786fe81af 0x88a075c0291349 0x2c54441078b5e) (w 0x4762f18b1c822b 0x1b6a09ac1e11151 0x16bc60f413d8b62 0x55e2ef8bb2829f))) (q (q (w 0x2aa0b0c17906bd 0x2bfc4d940ab8786 0x59e18885ec82cb 0x66a0bdc17916ed) (w 0xc6c0734181835e 0x6362cf801a81cf 0x6a0cdc1bb0035 0xab400d419d8556)) (q (w 0x6962cc801a833f 0x6a0d3c5a30035 0x161400d41ad8b2a 0x6e62cd801a836f) (w 0x6a0ddc58f0035 0xa6400d41bd855e 0x1ee03d801a8383 0x6a03fc07f0035)))) (q (q (q (w 0x1d400d40818102 0x1be037801a80eb 0x6a0dfc1bf0035 0x79c00d41c583ca) (w 0x70e0e1801a838f 0x6a03cc0790035 0x86400d41cb83d6 0x75e10b801a83ab)) (q (w 0x7c200dc21d0035 0x7d40e741df83ea 0x7360fa81cc839f 0x15c2042c1f50109) (w 0x14443e41e58276 0xff20f3c88310f6 0x2fda0f4c081019e 0x7ae2ab8bb113ce))) (q (q (w 0x22720f2c1ad03c9 0x159c39e41ed831a 0x1c5c30c86170e92 0x1b6438c838b03d2) (w 0x1c20980a5080e 0x22cc0f687530c2a 0xf0c1ab41e9876e 0x1d242da873c83df)) (q (w 0x1c6427686190c2e 0x188c31e87530db2 0x3438d80a5076e 0x18540038413080e) (w 0x6cc32840079166 0x7ac15a813509d2 0x393439e849703f2 0x1c1c1bf8a470bc2))))) (q (q (q (q (w 0x1c542ab859d0e2e 0x1c641db80070b22 0x3438d80a50ffe 0x18543a781e903b6) (w 0x2964598d391166 0x18543a780191a71 0xedc00385910e2a 0x1c6c0f480a50622)) (q (w 0x1d44003c8b3001a 0x4d60cf837a814b 0x1aa0d9c0810035 0x72c05241e98102) (w 0x241c30a88fa83d7 0x1ef4006888483e3 0x1ddc58d41f58c2a 0x34e00180d283f3))) (q (q (w 0x2920fec52304a1 0x26009800f0012 0x67c32181ad0c15 0x2da007c4850b96) (w 0x282009c0bb008a 0x23e42dc81b70d06 0x299a022cb630c4e 0x41405240a180ea)) (q (w 0x33b20ffcd51024e 0x11c052420581f6 0x8c052420783fe 0x28410281ff041f) (w 0x13e011804e8427 0x29210ac0db0149 0x250210bc0ff01f2 0x1d450c4219837e)))) (q (q (q (w 0x165c0d0803e8437 0x8c4b141a18752 0x5b6229816c843b 0x88e1d2859311f9) (w 0x7fa113c3b50ffd 0x9e400d41ff8422 0x2502114c1d30423 0x70c05242418276)) (q (w 0x6c10f8d5100a6 0x28ac537827902e2 0xb4a124c3310572 0x2b6206fc0df037e) (w 0x19c42eb87310eea 0x1864434800d1102 0x185447385571172 0x37a40298210849b))) (q (q (w 0x37e407181190236 0x2c3416c40538192 0xc5e38c1302e2 0x14c61b84b5000a) (w 0x23b40c683150662 0x3444080ed049a 0x162ad861910d2 0x2202029c21b186d)) (q (w 0x14a08cc00d0b9e 0x28d2002c8e5000a 0x220430c886911d2 0x8c6fc4053801a) (w 0x363208dc123024e 0x21a408d852b178e 0x5c4029411b8c32 0x90400240538236))))))) (q (q (q (q (q (q (w 0x25fa002c05301c6 0x25a029c1a50276 0xc0448c40978192 0x34440809705ae) (w 0x12ec02988e51192 0x1446484971172 0x1446484971396 0x34440861910d2)) (q (w 0x87c133806a800b 0x35543af8a5680a7 0x14c0808aae8237 0x286c01b849701da) (w 0xc0698a331192 0x185400688810976 0xe00281a70102 0x15c1ff86010c91))) (q (q (w 0x1ac10f861900a6 0x188c040800d0c2a 0x9244644037834e 0x239c44d813b00a2) (w 0x20400688810c2a 0x15e0028037034e 0xf8402a80970249 0x220430a8c590876)) (q (w 0x1560d38081001a 0xc0426f8be71789 0x38c54c87e5024a 0x5c4064811881a7) (w 0x7cc07f86fb024a 0x91c295801b0fba 0x15406981d1044a 0x220430a886900ae)))) (q (q (q (w 0xdc0d38081001a 0x186425d80050006 0xbb407180968007 0x1e5425086bb1236) (w 0xcc40928127030e 0x2dac16c40058fba 0xe341d680350e42 0xba45198c130d56)) (q (w 0x3b45f380ff01f2 0xcc429587dd000a 0x12ec30c886903b6 0x34440861511ce) (w 0x9d403240058006 0x34440861511ce 0x16742cb88e511da 0x1372002c003000a))) (q (q (w 0xd62ad889101b2 0x239402882a91191 0x14ac3ee8be7006a 0x21a43ca80a50516) (w 0x1b430c807d00ee 0x220430a88e7000a 0x292002c003001a 0x35aa01ac10501f6)) (q (w 0x2e5437e80ef1a62 0x21c43258497077e 0x76c1e1833105ea 0x16c1e68794806f) (w 0x48c0928171030e 0x3b436f8ac880ab 0x38c29587dd00aa 0xcc417a80371192))))) (q (q (q (q (w 0x23a430c886903b6 0xf0c001800d1102 0x185447380051172 0x1d840fd83a0806f) (w 0x196418186cb028e 0x178c6728c150cae 0x2acc39886bb19c2 0x3cc07789c90d1a)) (q (w 0x2b2435586af1236 0xcc415c86671616 0x23a444d81db1c4a 0x19430a88e70786) (w 0xc00288b9006e 0xb62001c00d1102 0xc47740058276 0x15603d811e806f))) (q (q (w 0x15e19985e30c69 0x2c942e381b50ac5 0x87a032c3190b8e 0x71c02482350336) (w 0x37c17e871a80db 0x34e0cb837c812f 0x22036c06d03a9 0x301c00440ff88f6)) (q (w 0x11ec27e8008820b 0x65c68e8c070aa2 0x8145e382068233 0x6d60cb8212828f) (w 0x4165b08a270209 0x71e1f785270011 0x7ce01180750149 0x235a02ac0c900a9)))) (q (q (q (w 0x2bc4a941fb806e 0x1fc10f40af8316 0x2124256407f833a 0x8460678081032e) (w 0x7ca109c1fb0f71 0x28b416940f981f2 0x15b42b88951085e 0x81a123c1b70276)) (q (w 0x19c1b0420796d2 0x2c3d542499ade 0xae43c7424d90ba 0x96600587ba84a3) (w 0x220a083c1070c49 0xc440fb425984b2 0x6e40e1821e83ef 0x384003407980f2))) (q (q (w 0x1ec59f8129000f 0x341a12dc1710412 0x5dc3e8425f81c6 0x6b40e842638306) (w 0x986130855884cf 0x9c60d88ccf149d 0x22139c3311aa9 0x378a142c47d090e)) (q (w 0xa561468e430816 0x30ba14ccd510149 0x1fa40ba829d866a 0x13cc47785090a4a) (w 0x1e7a150c617061e 0x5c40bf854f091e 0xa8430f8875146a 0x13cc477890709be)))))) (q (q (q (q (q (w 0xcd420442a18c2e 0x142429281fd0fd2 0x28d2151c90b061e 0x187c2a8887502e2) (w 0x137c15086470546 0x185c477890706a6 0x13b444042a189e6 0x175c1ea42a390fa)) (q (w 0xaae27687b4854b 0x139a156c1a70c45 0x23e2157c51f0a46 0x177c20e42b38ff2) (w 0xade27c88d4856b 0x4a409180fd03e5 0x13cc47740fd975a 0x13c05082148577))) (q (q (w 0xaec0cb80fd056e 0x3f6150888d175a 0x189c485815719c1 0xbb432183bd066e) (w 0x27943b58551099e 0x1a7433282af1236 0x21d400c8cc511f2 0x186c05189010c3e)) (q (w 0x243426f80c901c2 0x13ac18d80fd032e 0x22345d684f911aa 0x235425982bb0542) (w 0x3f630b84df09f2 0x55e18483190d25 0x235210ac5dd1449 0x7242e842a19606)))) (q (q (q (w 0x1e60dc80790ade 0x16b20e4c6e10469 0x1b845df42358dc2 0xade3708ad6855f) (w 0x362215dc6e1067d 0x1b8450642bd8dc2 0xa7e370829e8583 0x33201fc6e1007d)) (q (w 0x1b840d040cd8dc2 0x1b6370806c8343 0x4c05b80ad0f99 0xd1415d825304aa) (w 0x123c0cc82b706f6 0x3dc10f40138c86 0x7c65940ad8ade 0x7e52785570cde))) (q (q (w 0x7ca05bc1b704d5 0x255418680f781b6 0x96c00841998206 0x1f1402781990fd2) (w 0x242c47788c508d6 0xdec30f80b6809f 0x5c42b0864511f2 0x6a40eb821f0a86)) (q (w 0x35407e831b07ce 0x1e7c0ce87c500f6 0x23bc485846b065a 0x5dc0ce87e90166) (w 0x235419685430f3e 0x11ac44687c5009e 0x13e48588ef118a 0x249c42b875510e9))))) (q (q (q (q (w 0x240430f808b1636 0x231423588b1120e 0x281c3af89370c36 0x5dc00840b391de) (w 0x1d1c36680b28023 0x23142358a070ece 0x38413740b391de 0x242c059804e816f)) (q (w 0x4a401780a2809f 0x64c0ce88930176 0x20422e84710f3e 0x2ce449879e805f) (w 0x142428983cf0fd1 0xa6c00887e8833b 0x1f144468081005e 0x338443a40119216))) (q (q (w 0x2c6c0ce83bd0c3e 0x175c3af89e5126e 0x240400887c5140e 0x23bc027861b1216) (w 0x9cc35d8a028023 0x444808039061e 0x4630d88ef1216 0x1fa44f1810302d9)) (q (w 0x142430f88750676 0x24dc4938b1b064e 0x3f448086290ebe 0x242c30d87c5032e) (w 0x242a017c88d0636 0x2404008802f082a 0x21d2017c61b0072 0x1dac30f86650922)))) (q (q (q (w 0xbc03488d5087e 0x2dfc64340118022 0x341c2598121021a 0x331447c80c9016e) (w 0x40c0c481990032 0x199449b891d0fd2 0xc6c503876b0ebe 0x23bc44687c511aa)) (q (w 0x311a017c90110ea 0x1be424d860d03c2 0x1c3439689890a22 0xc6c5038d170eca) (w 0x23bc06a890701fa 0x240443a88c5005e 0x38ea017c61f0c36 0x235418d887512ca))) (q (q (w 0x65c0088643020a 0x187c44687c5005e 0x32c0688000805f 0xcc41b640018572) (w 0xc3c45884bb02fa 0x3392027c1830572 0x78454e86650002 0x18a450a81750ed6)) (q (w 0xae41878331146a 0x241c07e84bb0003 0xe4480802f1162 0x2de4ff85b2805f) (w 0x21d2017c61b005d 0xa6c3f485130fae 0x187c3e2802f0102 0x38ec46a4105911a)))))))) (q (q (q (q (q (w 0x1dac47c86650052 0x21d418d8a070032 0x414480802f0022 0x4b400f410591de) (w 0x5441228131025e 0x1c943318cbf029a 0x1a8c352839913ca 0x35416782710d3a)) (q (w 0x187c082401f8362 0x24040278038820b 0x13e30d88ef020a 0x21d40b981090165) (w 0xc6c47c839b003e 0x1fa43b782110bce 0xf44553864316c2 0x241c45880fd032e))) (q (q (w 0x235406a87c50022 0x2404017804f00d2 0x223400080388023 0x22c407e84bb0022) (w 0x630d8901120e 0x4642b89670a21 0x154a000c6170001 0xf944ea401f850a)) (q (w 0xbe2eb85bb15c2 0x2192027c4150f55 0x7dc68440b38c32 0xab207ec3310622) (w 0x2a343de41058c82 0x25d443941098f86 0x283c10f410d91a6 0x106c48a412d83aa)))) (q (q (q (w 0x1464182412f883e 0x108c09741318792 0x5366ce8168825f 0x2b9a0a8c4571359) (w 0x6244aa812901c2 0x401588e281c3 0x3232015c90b118a 0x1e7c279801508e2)) (q (w 0x5a63e281710326 0x21c22e80b50f3d 0x1c4c4fc853b0a9a 0x543b587690cea) (w 0x45c02684f302ee 0x7fc0938d510192 0x16ec28781690252 0x20c07088f90fd2))) (q (q (w 0x13600088e30f8a 0x16ec03f81b911f1 0x1da40ec80150f3e 0xf9c378870d0352) (w 0x125c06a86f91a2e 0x2354276800111c6 0x563e28081009a 0x136446890b0056)) (q (w 0x26742208ae50279 0x1c4c0b784c9070a 0x1da448b89370162 0x22c42798a070ebe) (w 0x4471850d118a 0x38446a407f8bd2 0x21c2768a5c810f 0x1fc0408beb0a1a))))) (q (q (q (w 0x13400088e30f8a 0x2534366404d911a 0x20c15940b195c6 0x238c4858b0711aa) (w 0x2e9c47140b58002 0x2d401541178002 0x45c3cf402b809a 0x238c583808700fa)) (q (w 0x2fac03f87c50002 0x2b9c67688b2809b 0x624070803100ee 0x2234026802a8063) (w 0x13646f811e8057 0x11b416480550f3d 0x1da433287130a6e 0xae428686290ed6))) (w 0x62400088e3118a 0xac07687c509e6 0x55911a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,1121519462786007127),(2,125904013918248),(3,959350843269857414),(4,14631420108),(5,12953264180),(6,16711688345),(7,8892362091551488745512),(8,463924094107770953),(9,8892344059559316684945),(10,614079015128936424006115303464),(12,3800484175735572308009),(13,1044931881714384936),(14,14362550358),(15,9445746397715870515345),(16,8782545832198088765692615363829798),(17,84121834545192),(19,62871669684270893737582734),(20,132506520821961),(21,9150021944912191594518),(22,77380144857962414540718253),(23,508963389520445513),(24,9150544437794439422105),(25,508963389520199740),(26,100615582834820),(27,123155570753623),(28,16644759606),(30,11474338740137988890665),(31,594281345004088347286016917556),(32,25692293347692855668432917),(33,262464748901864310168371920935),(34,63144577396029511487874687448585224232),(35,104465886683271),(37,9445854479157917065268),(38,74961259849742472187019398),(39,6715299452102956818485),(40,125908377215129),(41,70126183859667699789512744),(42,5030532805779708703544052508172328),(43,210013633650735),(44,59847953106111429574983815),(46,1878118146628837429),(50,55531914305581),(51,100609676443681),(52,123709488275657),(53,1044926384022028328),(54,70124560519167615516966952),(55,110510113611816),(57,2292174759634201629798843172593684),(58,84121834528808),(60,594280437387332382833576550440),(61,84122371432488),(64,110511187370024),(65,136354811519177),(66,7379346223155702169641),(67,9150454342709463285844),(68,90170222338100),(69,508963389251911757),(71,1013394038529761332),(72,963854438668697652),(74,47522051017481406482645614443572109316),(75,58035376006398329739444264),(78,136349106053153),(80,8301994206003068969000),(81,1117010915356762244),(82,9798992004),(83,7600914342913118437519),(84,68010157747890537482051728),(85,31133566489232894025056287),(86,4787223139858848147768164557815848),(87,72543851117021866325246004),(88,508950741915115561),(89,136903425425462),(91,3394583751269038874677),(95,3468402264857574449207),(96,75263933814806123486085173),(97,125907034808372),(98,1491011),(102,732915817479932728776117788680),(103,132506789158952),(105,9445746381770938777753),(107,123709689569481),(108,84122639949876),(110,117107988783156),(111,846760851511083048),(112,9150544433394111160456),(113,117108257234996),(114,117107988668468),(115,414377899526201397),(116,1013430876330254481),(117,1121522216397873353),(122,8855153311843909509172),(123,959350843269783592),(124,716156463525994536),(126,414366903537410089),(127,1085491219885859020),(130,1121520015763841064),(131,940868283469601406233189138476),(132,8855473066862126227497),(133,1116993323573371012),(134,594275298640541409915592679465),(135,454899299512557600),(136,123626760025454939739078717),(137,1117009268035534935),(138,7416311780993061617716),(140,77380144799411771429888153),(141,508963388446482494),(142,56631627276335),(150,70126183859674299409661992),(151,4169459612149284053069),(152,508963389520404559),(154,9445818439365110792232),(155,7821928447342895857737),(156,255046176163273525740431646761),(157,125905154768936),(159,208913383563291),(160,569519521350397852855865434266),(162,4169419072053170143263),(163,959371186516787353),(166,74961702841846459052318865),(167,277331515718263861816842534956),(168,9150598493086475264143),(171,1783483730649063470),(172,129660762420795607546544150),(173,86441110967250403264249873),(175,136904768757953),(176,11806425149670160588817),(178,12544902946952722399284),(179,4169256928722689630228),(181,67102393472023290447044755),(189,4169387534761486180369),(192,51509734987502575441508606129801043986),(198,136905372803112),(205,95118829191208),(207,132504104607784),(208,9187559538526302838836),(209,126038634221539773659914281),(210,136904835899432),(211,136904835670056),(213,10920963413135516311560),(214,132506789388328),(217,8560194570494497988648),(218,8301994206005082398760),(220,128108474212392),(221,128108608430120),(222,132503030603816),(223,90718635196456),(224,132503030849576),(225,125905155432488),(226,100617059360808),(227,77379554494589265062920351),(228,12483674284),(229,100616522227752),(230,774709854475821097),(231,1026915284114505769),(232,1026915284114505781),(234,1044931881714614312),(235,792724804889280552),(238,391848905400557599),(239,1035923583015108649),(241,63639082472961876895771366305397448753),(242,1085493417431433256),(243,7084238830028674629696),(244,8560194564996805632040),(245,824250550828695592),(246,136905372737576),(247,3800466176182483230785),(248,876646),(249,84122438541352),(250,16710942784),(252,235303072489566),(253,123159664861280),(254,1117016417613045964),(255,959367336682528904),(257,391848905735929887),(258,959367336682528915),(259,7010586994712637522066),(260,86871083065377),(261,210562987049025),(262,4169428086949006450729),(263,689131016531509288),(264,77380144799400225215291432),(265,15034138720),(266,386579546419236493532491329589107824427025),(267,87421443301508),(268,959350842195345448),(269,959350843336859688),(270,46246947231520409346441246),(271,1044931881580167208),(272,4132530075410750677033),(273,1085493418036633736),(275,1031441422924947508),(276,1044909883629305895),(277,68915486841840082688155701),(278,47833118375967),(279,4169419059958877970480),(280,508963389520183344),(281,33551491960485439341019180),(282,106115557081140),(284,2292182188181057955843967300329516),(285,63169768658624990138630152),(287,1085491220019945617),(288,1031441422924283944),(291,72544072604080680617803816),(292,96720817586443807854297129),(293,4259594797532611233498294186314221570989867052),(294,100059853537332),(296,1387138925357015081),(299,15905955972),(300,125351036977204),(302,886396201694690895436865437737),(303,117111746928692),(304,33854018585804027250221100),(305,105563720261665),(306,32040113279997874037760032),(307,72846377589229610902921256),(308,6510272577),(310,1013410532143866004),(314,4169428086949677555753),(315,2398355982999265525792),(318,18777495591301440033581059819526348804),(320,116558433525781),(322,123709689569425),(329,277330607695589446404865884176),(330,55011954472556306771705897),(331,31133049917346786107006998),(332,720660062146707588),(334,423374103127523359),(335,132503634845841),(336,16644735029),(337,1008922877649199168),(338,508966138433634366),(339,77380144830927622167339181),(340,46733606707248),(341,116558433886301),(342,140754200109096),(343,9445746381770133438623),(346,279808000481118873212244410412),(349,106115691372716),(350,105015642783903),(351,74961702540072292561985585),(352,596755108650574818371668418696),(353,262462330902642123870004674578),(354,14227914836),(360,74961702756264319216984116),(361,103365100077108),(362,12617809972),(363,12617678900),(364,11007066164),(367,30225949719762040950767622),(368,124825649622825273462874167),(373,4169428079252424957983),(374,11437445230550093045801),(378,12654930343813439741990),(379,7261357684283166105865730734260265),(383,9150621006129561059401),(386,508963389520461894),(387,32038969464754120205443078),(399,106115557187636),(401,7084400999202712412307),(402,103916332482613),(420,860288146021327007),(422,3800466164085841895465),(423,105565935476894),(424,105015575683230),(426,1616854395546017857),(428,180758893067900761519392292881),(429,50581897404464),(430,4169419072053841461279),(434,8855468603404606578841),(441,136902083084342),(448,1892504),(449,3813571725788028242769795109485339195553800196),(451,216060880781411),(456,12101519029247312207942),(458,508962287592595504),(463,9187491968584946090036),(465,8892375595753301155976),(467,72846082630497610763542661),(472,1013427027905290373),(479,3210116318229397250103),(480,34155364430349062923083793),(482,716156463525953590),(486,31132238179526805131763720),(489,1753174),(492,1022632168001088806074351689766),(493,1035945575865450695),(494,3468280653922062172192),(495,1035945575462789254),(499,3394583748519789887508),(501,9150634525732254580777),(503,9445746396066267529375),(507,69288301455047769355612546311119028268),(513,15053020595190753755202),(519,1153045213893746848),(520,495452590369857609),(522,508963387104223285),(524,15034146912),(532,1153045214430617760),(539,15906668685),(546,9445818456959310045329),(547,128452427041132916653998094),(548,8486484173537817460935),(551,77379554422519023688474774),(553,126457260597391),(584,169330495381557),(585,8486011239493997764656),(589,841831266642862133021270769670),(596,131948912115776),(603,4169428084752600662048),(606,13208364209366274596947),(607,37728467782934947970384270282890716708979863601156),(609,1540282755446136851),(610,1396146124611772457),(617,508953491499573289),(621,1720428389808480311),(624,1085493418036633764),(625,62129185398825),(626,123314344747336098625716290),(628,14610298739071461736514),(634,508962288934993997),(635,508942495712190484),(661,5838921759),(666,4169428084752600760400),(672,391848904460853265),(677,9482639878712101863560),(688,508962289404780617),(690,1080969473349263401),(691,436896998315597879),(700,13208377720165357707305),(703,1085494519158644788),(704,136902150586440),(724,1441205211435089980),(725,3726656680789795217468),(731,4169428083102863474758),(734,508963389520265281),(745,210013231177775),(749,454910297112158281),(754,13503521126143398363182),(757,508960090045980692),(761,1724926489730007071),(777,15237474527328594370598),(790,59379332587570),(796,4169459608299785142320),(805,12581143367518601535526),(807,1769950938648330244),(812,1842008532686258180),(815,414377899324776468),(817,3514653),(818,3547445),(821,436896998315532343),(822,5704704053),(829,3514655),(830,3547423),(831,51509734935509093791522631834990166022),(834,208913383563285),(840,15384863813639971708954),(847,396187059518215414764439674916),(854,136903425441876),(858,1603343596663906372),(859,15385007946422381330458),(864,3547457),(865,59377990459440),(867,1013423726283399303),(870,1657386790648389673),(871,262472003526792244406432153644),(875,9445602248435887300709),(881,34156176199688194714189870),(882,229254751731762),(885,16644497510),(886,81919321194561),(888,3514709),(890,508963386902896681),(893,905311496703254663),(894,3800421137435886804999),(897,231453774987314),(898,31133049917338539434254367),(903,436899746759016480),(910,47834460495922),(912,3416421),(916,3984960646211910934569),(920,3481959),(923,68915856087475428927258678),(927,1396163716931960851),(931,3481969),(934,227055728476210),(939,26296534901074886106800145),(944,1387141674270367780),(959,9445746381771072995481),(960,1531277205459083284),(962,7674561691126296838279),(966,8892362091551219982469),(978,210014103363639),(980,4169419074804096884767),(992,508963389050642505),(996,103065095581754338088435767),(1001,8892375602350102446216),(1010,120960574496820),(1018,1116993323170717828),(1020,508962287257034793),(1028,25501999173),(1034,9445818456959444263057),(1036,140754200338633),(1041,117108257136773),(1045,11611045940),(1056,4169450606049742061616),(1057,1531277205459083332),(1058,72845455346594921403482248),(1059,47832447229983),(1061,105565935271988),(1062,8855401042256591233074),(1064,8892344070555909496992),(1066,136353669357618),(1067,210013633912911),(1069,1711561378957606989),(1072,1031448024424554697),(1080,1540287703517159497),(1096,3800484172986658979881),(1097,905329638242435217),(1106,117107988676660),(1107,175926222856209),(1109,47522051017484428944849675546907557905),(1111,26296424243129542303277076),(1120,8302034753246343667857),(1128,508963389520461865),(1154,227056735281246),(1156,124825391327875845084078121),(1158,67),(1163,3383639),(1164,454910297112125500),(1165,3383607),(1167,3416445),(1171,210014305050686),(1172,423372453524684838),(1174,9150274186628532019249),(1176,14647106643980540108804),(1177,11437373172956055117855),(1178,9150454302022163677215),(1179,3383679),(1182,414378998635135007),(1184,117108995465268),(1185,1720437186975506519),(1186,47834460512287),(1189,117111478329396),(1191,1400677762591023157),(1192,8560320691077555454101),(1193,1013397337601654920),(1197,31133566520768538924982345),(1199,3800484190580992712745),(1201,5645379301272462032926),(1206,21542715454),(1210,3800412120890313449513),(1212,1153021564997255208),(1214,3416405),(1215,8560320691077555454004),(1217,11363649245956488470569),(1219,229253879316557),(1220,3449173),(1221,495447641896403014),(1224,115154353777909426801123369),(1226,210013029670967),(1227,1711543784623816749),(1229,1013430326977044532),(1230,25636356143),(1231,140754200436937),(1233,1013427027905683604),(1235,8855482116401706541220),(1236,9445818456959310438560),(1238,1117016417478811854),(1240,6715303975492518330420),(1241,1116976830227316788),(1242,262470492037476332793191841836),(1244,47834460512309),(1245,117110606028852),(1248,8301967182756440096913),(1252,3416373),(1255,8855396509522657943664),(1256,508963389251969097),(1257,454910297112125505),(1258,508966138433732688),(1263,208921504677948),(1264,8449622213886123122823),(1265,1013428126947205273),(1266,3383655),(1268,905311496300437556),(1269,57429880105953286979477646),(1270,508967237810896944),(1273,72846340956972236466946222),(1278,55531914534989),(1280,414364154623983636),(1282,959351393092788276),(1284,7416307274094698725521),(1285,1080947483116707881),(1290,3394493676527376810022),(1291,1396151622304153638),(1293,108312164221061),(1295,13208377720165559361609),(1296,486439341653360657),(1302,131957301805245),(1304,3449175),(1306,477417298320597024),(1307,22065294563946132607909905),(1308,255044968012293734397047472136),(1309,3137847),(1310,711652309847171095),(1311,900803498021822473),(1312,27985092661),(1313,8892344075503443386521),(1315,495452588222111785),(1316,3449129),(1321,549703412597448901392638066830),(1323,25502064705),(1324,968361891083739188),(1327,141303351869537),(1328,3514711),(1332,208914793111597),(1337,125904350126132),(1338,391851654179627039),(1340,486424497441079328),(1343,72845455396146612939251857),(1347,12544240884268099321929),(1350,508963387104223273),(1351,77380144857964065150337196),(1356,117110606078004),(1358,3547447),(1360,1860040527677186103),(1362,53332152852512),(1363,8892344073854175944857),(1366,1062975420436095028),(1368,1044961021926613044),(1371,1585320401457291296),(1373,1540284404713824326),(1374,21542699068),(1375,414366903872970784),(1376,11437445226701668032534),(1378,8301994212603360124980),(1379,414378998500876319),(1380,31133049917338539434254358),(1381,1031445275242340485),(1382,6510092343),(1385,50581897404433),(1386,28723347516),(1388,210014103412791),(1390,53332622614559),(1392,208914793406556),(1395,1116980129031184516),(1397,96718234826099057001496593),(1398,208914457567291),(1399,436900847075967008),(1401,12886450351),(1403,508966138433749040),(1404,25637543998),(1406,46734747664449),(1408,210012559908895),(1412,47834460553236),(1413,5839167541),(1420,72846562295392469364818062),(1421,210014305050718),(1424,1153045213624926303),(1428,108203030283588564769234985),(1436,17614360255194815450199064448174727207),(1437,508963389520085030),(1438,2292174759634017162358106211352617),(1440,508963389520183334),(1443,210012559826975),(1445,34155954856778656981172262),(1449,1657386792527913008),(1453,53332153114677),(1454,9445818456959444705440),(1457,208914793406524),(1460,87971199107205),(1465,170981642264670),(1474,15385543879723760132137),(1485,53332622614545),(1486,414378998836461599),(1487,1761382),(1489,16644759654),(1492,7121168344774290874423),(1493,47834460594207),(1494,1761432),(1504,1153045214429700129),(1505,186922681647157),(1507,117108727029893),(1509,26296534932603932258861087),(1510,3210026235789811384351),(1512,1121506265894813760),(1513,210012559884319),(1514,136905372737737),(1518,2292187140848499825440391894065196),(1521,11806425149670160670752),(1524,1396163717401862163),(1525,136350045839413),(1526,13208332681418425950249),(1527,210564060848188),(1530,11437373169107428777991),(1532,508966138433749072),(1533,508963389520461884),(1535,2150170652891482066175843270770732),(1537,16711352374),(1539,9445818456958840709280),(1544,208913987674157),(1548,1013398437112299536),(1554,262470492037476332793527459884),(1556,25502916700),(1557,436899747228778528),(1563,1026937826451816580),(1568,2941239),(1577,15348154995619142377510),(1584,29319919527918515347783700),(1585,210013029621815),(1586,851233662195957792),(1588,72845455265533977341075596),(1589,1603336999258398793),(1592,7674638256168252850309),(1593,1117012568382750917),(1605,29319919527919614859411478),(1609,51682751266869),(1614,87421443252359),(1629,1855527031841275912),(1634,1387141674270367764),(1635,1396151622304153622),(1636,508962287592579113),(1640,46733606707231),(1643,1031448024021835924),(1649,62569327548896197049720968),(1652,486442092378890272),(1660,495449291633631264),(1662,3615931166605422510100),(1663,108202661339699891323461673),(1666,7084265880767993774144),(1671,56628540252207),(1672,136905372770529),(1679,1117016417277452433),(1683,11363865441279261712425),(1687,3210116308882340356127),(1688,262470492295739760873408970758),(1693,31133566520765789206003734),(1696,106113677393950),(1702,855784545655709831),(1703,72846082459332233862955144),(1707,508963389520199728),(1708,136905372770497),(1711,13134536697924534214661),(1716,10957829906074121445417),(1720,1013410532143865992),(1721,1878091761571389541),(1731,7121262956101197283358),(1742,1117016417612955807),(1745,8782545821618991665833736719728646),(1747,59379332825141),(1752,1116979574845644865),(1754,47834460594196),(1755,9150485842614597361746),(1756,508963387439824934),(1761,1117003218775326857),(1766,72846340934452039239540881),(1769,1116998823279255582),(1771,3579091736499086163988),(1774,1085497268072390820),(1775,136905304703030),(1778,34155954856764911877791785),(1779,436896998315261972),(1780,2398346975800010866708),(1781,9150274191577006022788),(1783,1026937276964839565),(1786,423374103261913120),(1787,8560302672830822645896),(1798,515045625780947561594479698065),(1800,1720437186975457367),(1801,869295344068010120),(1807,72544035579977141976752192),(1813,8855396506221370654736),(1814,53332622614560),(1816,589386673542727774707744133008072867201028),(1822,262472003526792244406902038574),(1824,508963389252026421),(1825,4169428067158266970153),(1826,51683221053495),(1829,255046176679795871702692831273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695589 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23543cf807b0099 0x72c2868b5b1736 0x15443a834505de 0xac076888d0312) (w 0x2fac00088e30f8a 0x47c06483e6809b 0x1f140c4808709e6 0x33c10f81a917d6)) (q (w 0x20400a890b033e 0x3b444687c5009a 0x76c49440158056 0x242465d404d8572) (w 0x15623680630786 0x24dc3b08c630cfd 0x1dac3af8a9d0cca 0x22c428684f30c52))) (q (q (w 0x238c07980ef120e 0x184c37540778002 0x18dc19382ef03a6 0x13cc314875f126e) (w 0x238c46280ed0a1a 0x5403b88750002 0x60416340778056 0x1fe15c80ef18c6)) (q (w 0x224c01882091855 0x238c3e280ed09e6 0x55402040318002 0x235413287811576) (w 0x18dc4ce807f0062 0x199448b89371312 0x1dac3af8765153a 0x22c428684f30c52)))) (q (q (q (w 0x223400088e3120e 0x5603b80150056 0xae2e98a3b0989 0xc612e8c411581) (w 0x1061028dc303fd 0x37d200ac31b0029 0x1de198850d0306 0x1fe146896d0491)) (q (w 0x21e286896d0b51 0x26c003c0db000d 0x2d605c811f0137 0x45e031846d1471) (w 0x238c28681831c59 0x37aa00ac0150002 0x61408b413d80e2 0x55623f8e0c822f))) (q (q (w 0x5a664e80070251 0x2d608081870169 0x2b9c10e80070245 0x23bc050819702a6) (w 0x247c02240a1911a 0xbfc3bc87710cca 0x4471851b168e 0x242c46287e90572)) (q (w 0x1f1400a80a10636 0x2fbc5a3404590ea 0x1fa4022836511f2 0x21d400088e30142) (w 0x23bc18d890b0f8a 0x2b2022c2a1002a 0x157c47c800f035a 0x1ba4332874d059a))))) (q (q (q (q (w 0x3546d38bc30de6 0xd4405088d5092e 0x21d415c800111c6 0x93c12a83010422) (w 0x34c3bf82f9064a 0x1f140228643033e 0x3e446801511de 0x1e7c72282851641)) (q (w 0x28d40b3817f0292 0x62c485890707de 0x447181dd0fd2 0x1f1400a88ef0662) (w 0x238c58588d50c8e 0x2352022c00106a6 0x11400740a18cda 0x10a463940ad90ea))) (q (q (w 0x2352069c3ef0aaa 0x26c09141539616 0x62c0de807b1a9e 0x27c4d6854e8137) (w 0x1ec6a7809b02c6 0x5fc3cf848f037a 0x21d4483818b146a 0x5447780ad001e)) (q (w 0x7743f4409b8f8a 0x3c00088e30136 0x4471815310ea 0x26e27c80e6801f) (w 0x62c13680f703fd 0x6541e0879e815b 0x448588e303fe 0x2b43f48175061e)))) (q (q (q (w 0x1f1446a81b5111a 0x39e00a88ef001e 0x7cc06d82bf1799 0x238c187817501ce) (w 0x6d4446890b0002 0x3c46a80ad0fd2 0x2c2c3e2801511de 0x1e2073c00111c6)) (q (w 0x6e41d681c31bee 0x4d449a8dd280f3 0x65c0da864311aa 0xb6c00a88ef0f8a) (w 0x6a09ac0e7001e 0x2f3413c81d704ce 0x39c00088e3069e 0x72c17787e9111a))) (q (q (w 0x2b410d8125000e 0x3c0ff830f02e2 0x22343e2801511de 0x19f44554163826a) (w 0x2f343bc84fb050e 0xcd4580851b173a 0x1e7c187816301da 0x22c40ff8171032a)) (q (w 0x223400088e3120e 0x2b43f488c5026a 0x1f1400a88ef001e 0x56c34889b482c7) (w 0x13ec13f82870cfa 0x2f343bc877109d6 0x5e419a8b01173a 0x1e7c063812b0622)))))) (q (q (q (q (q (w 0x7cc03d80db01f6 0x22c405687e902c6 0x23bc00088e3120e 0x22343e2800f002a) (w 0x238c0a988c5026a 0x190c10840ad8002 0xbbc1a781d081f7 0xa400381cb03d2)) (q (w 0x44718bab11aa 0x3ec4468d710fd2 0x1f4c0078a1b024a 0x5447787c50102) (w 0x49607380ad019e 0x1fd41d58bab11a9 0x1fa407d888d024a 0x2040678d710fa6))) (q (q (w 0x238c00780e7015a 0x5447787c50002 0x18a45ee8be8801f 0x6bc25f85f50bee) (w 0x2c448d87470ed6 0x1a7435186650d3e 0x1e7c662828f08de 0x36c09e84e30636)) (q (w 0x22c407081230192 0x3c00088e3120e 0x5447787c5032e 0x238c42387e910aa) (w 0x21d415c8001118a 0x11444640ad9216 0x13a2022c875015a 0x32c25f40ad9262)))) (q (q (q (w 0x2a743328761198a 0x137c314876b0ebe 0xc6c27188f91596 0x447189071162) (w 0x21543e28017001e 0x238c42387e915ce 0x1f1443a82b90002 0x9a00bc0451216)) (q (w 0x123c11f802d02a2 0x23e43cf85d50562 0x260c12880950c76 0x3444e4867b0ef2) (w 0x22bc35586b1153a 0x1fa4078833b1266 0x46418d85091b3a 0x22c40cb864310a2))) (q (q (w 0x3c00088e3120e 0x9e3e2801511de 0x6543f487570f3d 0x1f1400088e30316) (w 0xb6007801511de 0x324003892d1bd1 0xc3c01681270246 0x1f1443a8027111a)) (q (w 0x22344a78cc6805b 0x11615c8907004e 0x5c43a802d01da 0x12944388d30802f) (w 0xf0c24b864b05ea 0x23544dc8874805b 0x5e00088e3002e 0x18e43bc85df1b45))))) (q (q (q (q (w 0xec3f4851b17a6 0x2140648327068a 0x22c45b48123040e 0x65c00088e3120e) (w 0x54477831b002e 0x1e7c237800f051e 0xee46287c5027a 0x7fc01d88230fe9)) (q (w 0x23bc00b8197040a 0x1fa201dc7c5002a 0x238c0b8818b0406 0x5447787c50002) (w 0x191c06984b0810b 0xc3c042801511de 0x242c46a803b111a 0xc9c3608248812b))) (q (q (w 0x191c314844f0ed6 0x5c04a84df135a 0x3c146801511de 0xec446830f010a) (w 0x1fa042c90b11aa 0x5c00783350a36 0x21203fc00111c6 0x223403f87e90202)) (q (w 0x242c00b87c50076 0x44718b0b11aa 0xcd41458bca8077 0x22343f4879f061e) (w 0x5c40cb818b032a 0x3c3e2800111c6 0x111a03fc01511de 0x11740a780990bc2)))) (q (q (q (w 0x247c0d185550c4e 0x1dd426f84eb09f6 0x18dc49e82370ee2 0x1fa40a383270576) (w 0x46442885091b3a 0x17a400b88b10c86 0x2c2c46a831b0786 0xec00088e3001e)) (q (w 0x23bc462890100fe 0x92a042c7c5002a 0x18a40d584eb09f6 0x247c5c28a4900ae) (w 0x1aec35e86bf126e 0xa2c0bf88a714f2 0x235418d8085111a 0x17a448388b11616))) (q (q (w 0x240400088e30076 0x1e7c462800f00c6 0x4e1588012810b 0x15bc47c81a318a5) (w 0x10c40e985fd039a 0x16405a8257011a 0x36c003813d0f0a 0x3c00b800111c6)) (q (w 0x5341d88445118a 0x23bc3e2803b091e 0x4cc14f4059802a 0x4f463489f3018e) (w 0x335c090843107d6 0x5341ed80590972 0x123c007800101d2 0x1fc01d831b010a))))))) (q (q (q (q (q (q (w 0x1f1400a88ef1202 0x24dc57c845a80b3 0x27c3af83df064e 0x18a436385271382) (w 0x40402c84df135a 0x235418d822d0fd2 0x123c00088e31616 0xec0428013111a)) (q (w 0x1f1400a88ef002e 0xec30e80168077 0x23e41b280a0802f 0x23bc00787c509c6) (w 0xee4858017002a 0x2a46e18e130c8d 0x4042a8854f01ae 0x23bc3e280170316))) (q (q (w 0x8543194059802a 0xcf456a87710cc6 0x324c06a84f91482 0x65c02088d50636) (w 0x1f1400b89071162 0x238c28d801511de 0xc3c14e407f8002 0x2160b9807f111a)) (q (w 0x21d402c87e90a36 0x242c00088e30076 0x27ac10340598f3e 0x4041a28123014e) (w 0x25669388f8811b 0x12042aa808d0c8d 0x5c0c58d9d0a4e 0x26600a88ef0f8a)))) (q (q (q (w 0x21d404c80850fd1 0x242c02c85090076 0x5ac10340598f3e 0x65c080834504da) (w 0x1fc3f4808d0a4e 0x1b04453888d032e 0xec31488750ed6 0x3c02c84df0636)) (q (w 0x1e7c00a88ef0f8a 0x5fc51a403b9216 0x138415381cc80b3 0x12ac2ae88f90b26) (w 0x18b467e86a50de2 0x137c24b80d50922 0x36744d488d5074e 0x22345218643004e))) (q (q (w 0x3c48382b900b2 0xc6c3cf88e3002e 0x54477803b0316 0x229a03fc0010f8a) (w 0x153c44684df157a 0x268a042c4891486 0x290446a8029012a 0x5fc1b186bd1392)) (q (w 0x149c046888d0516 0x1fc43a80851b3a 0x5c007818b0636 0x1e7c00a88ef0f8a) (w 0x1504446407f8076 0x21d2046c8e31486 0x14c42078041004e 0x22340cb8aa70c86))))) (q (q (q (q (w 0x1fc3f4808d0a82 0x23bc3e28017001e 0x1e7c00088e3002a 0x1cc48040278076) (w 0xfec20083bd0b06 0x2b5437884ab071a 0x235424b80d509f2 0xc6c3fc88f906ca)) (q (w 0x238c00789071162 0x54477848b0002 0x5c3e2802700fa 0x10d46ce403b9216) (w 0x122c521823f108a 0x1c46a404180fa 0x88464e812912ea 0x1f40078041111a))) (q (q (w 0x65401d85e9002e 0x1f1400a88ef004e 0x34bc46a404190ea 0x1fa4078833b008a) (w 0x447188750082 0x164c6e640418076 0x6c404d88f9071a 0x137c4d68a0111aa)) (q (w 0x40409080c90582 0x4c446822d0fd2 0x238c007803b0636 0x5c03e80410002) (w 0x544778027032a 0x17f405a40458f8a 0x280427c88d50746 0x53411188f90362)))) (q (q (q (w 0x48406480450aaa 0x223411687e90202 0x238c18d80410026 0x5c03e848b001e) (w 0x23bc01381950076 0x3e00087c5002a 0x4e18d84f30e1d 0x5616383070595)) (q (w 0x1ef43e189d10f65 0x3c00083d30c2a 0x4a00bc0010426 0x2a9447088b708d6) (w 0xdc70f81830002 0x400b800d003a 0x5a2009c00f0c2a 0x41e9401780f6))) (q (q (w 0x1efc0068886804f 0x10600b87888077 0x2fd439f81810029 0x2dcc34e8339066e) (w 0xae40ed89051bca 0x1eac006885c802b 0x1eec0068882808b 0x1ef402888f080e7)) (q (w 0x2362868e4080ff 0x2563da800d10f9 0x12a204ccaa5004d 0x2640c181f5011a) (w 0x9c00983e3001e 0x1b5a009c0010426 0x21ac046c51b1b0e 0x14cc31181a50f82)))))) (q (q (q (q (q (w 0x266320861510da 0x145427d80651849 0xbc2ab81310066 0x188c0d28073060a) (w 0xf0c18d803b121a 0x3c0fa800107a6 0x282c1f7801e80cb 0x2cf43d08d410a12)) (q (w 0x243429982eb002a 0xf0c320803b00ca 0x41e9800d0f66 0x2c2200ac00f03ea) (w 0x1eac00a87b50502 0x41e9800f001a 0x249a00ac0130636 0x7e2eb893705c2))) (q (q (w 0x189c032c5190dc5 0x1dac58d8e110f4a 0xb2434e8665126e 0x26e2eb82b91a1e) (w 0x7d400083d3121a 0x1d468240a1801e 0x29e0c581290246 0x7e40a4814302b1)) (q (w 0x146c19d8ac701e2 0x28406480a70fa2 0x7d400083d30636 0x38c2050c00f0f5a) (w 0x1cd406580d1066e 0x2ca404d8db91a1e 0x2840ed83c30636 0xf4c43d803b121a)))) (q (q (q (w 0x4c00781f50002 0x1f0a00ac01510ba 0x3a04dc88b001a 0x186400a40a18c32) (w 0x1e6200ac00f0136 0x23340c5801700b2 0x21b40ee8b0b0fc2 0x29e30a88fb0f7a)) (q (w 0xf144a980f70245 0x8a2054c18b178e 0x1e1c5a583dd00f6 0x146c0bd833502ea) (w 0x1eac0d280a90f9e 0xc3c1a984150e6e 0x2192054c0a70786 0x2a4058c4151616))) (q (q (w 0x52451a40a7814e 0x2a643680fd09ee 0x1b3c58d40b58c2a 0x1aec2e185c1126e) (w 0xcac1468be314f2 0xf12063ce430666 0x1c091812900e2 0x31c0bf8787193a)) (q (w 0x105414a87ab0316 0x124c05a890d061e 0x2332003c615051a 0x29c58580070162) (w 0x54009800f0c2a 0x218a003c00107a6 0x185400388bd082a 0x1f82003c015001e))))) (q (q (q (q (w 0x284003407186ba 0x1641168e2a800f 0xae44268903061e 0x41e980070f86) (w 0x3c0038ddf002a 0x1eb406081e6800f 0x258a00ac31b0946 0x1c7443e40a79a0a)) (q (w 0x21fc42e82b9002a 0x12a40078001020a 0x3ac039401587c6 0x2c60fa87ab041a) (w 0x2c400684e303cd 0x112058c3e30946 0x5405880950cda 0x18641f184a9001e))) (q (q (w 0x56009800f000e 0x1fc1158365009d 0x4c1f186150182 0x54003800f0636) (w 0x21b433688cc808b 0xf144a9404f8c2a 0x20403c8bab0f9e 0x13c20a87ab10ca)) (q (w 0x9c060804f0456 0xf8c009800f008a 0x9e00a831b000e 0x1e740b880170f85) (w 0x77402c8a350fce 0x13e405b40179206 0x2384439801711a6 0x5418d8001004e)))) (q (q (q (w 0x8ac03f40178142 0x9e00786151992 0x171c176873505ed 0x76c394803d0042) (w 0x240c470887311ee 0x4075802711fe 0x1c009800f0c2a 0x1e00b80150636)) (q (w 0x197a009c8fb0151 0x105443280d509f2 0x4e00786150026 0x1c009810d11fd) (w 0x5c00a800f0c2a 0x3443d40078142 0xae438240138f66 0x28f400687d0802b))) (q (q (w 0x5615c8ac9002a 0x5e3e8800d0f41 0x2d4a010c00d1805 0x1d1c58d8e1100ca) (w 0x9e3af8767126e 0x2201ec05d0d55 0x301c1f781c716ba 0x17841e4898a808b)) (q (w 0x5c4020404f8a32 0x18fc3d68e2d1736 0xf4c2868007001e 0x25431180418002) (w 0x1660078007031a 0x176000826907a5 0x1dc059405980b2 0x188c31f837280cb)))))))) (q (q (q (q (q (q (q (w 0x7d400b83c314ea 0x1c0c6800107a6 0x16602c805d001e 0x90c19b83390525) (w 0x1543948e4b1122 0xec00385e90272 0x143400781f50786 0x300c02ac00107a6)) (q (w 0x35640394077801e 0x3c00387ad00ee 0x3402a837280e7 0x8cc0834055801e) (w 0x134015885b066e 0x1a74385841104a2 0x186442e89090ebe 0x17a4039800d00aa))) (q (q (w 0x14340fa890d000e 0x16400083d3001e 0x3600083d304d2 0x14340208add002d) (w 0x41e98013055a 0x106006805d001e 0x1604020806510f9 0x3400780070bd2)) (q (w 0x1eb2020c00107a6 0x3c30a87bd069a 0xc402f893080ab 0x80418481570526) (w 0x640d88729047a 0x76c4488d690056 0x243401d81f503ce 0x160402a800107a6)))) (q (q (q (w 0x6600780070bd2 0xae00385e90441 0xdca00cc019069a 0x1c02e85e90b02) (w 0x1040068019001e 0x84c0f68006801b 0x1eb200cc00f0002 0x54022818b0322)) (q (w 0x18f400083d303ea 0x9da00ac007001e 0x285402684df1782 0x76c18882b90662) (w 0x1060c580448063 0x18f400a80310055 0x3a00ac00f000e 0x18f4020404d9806))) (q (q (w 0x10411687ce8083 0xdcc188804d0c32 0x1c1e980150042 0x341098019001e) (w 0x2f543d940158002 0x5a010c00f000e 0x400783d30a56 0xae401e8a16809b)) (q (w 0x6401581db0622 0x3c0108041009a 0x40068213000e 0x2f544314019802a) (w 0x84c00a80190c32 0x1c0078001001a 0x25431e8030802b 0x7b430a88cd0166))))) (q (q (q (q (w 0x84c00a8007001e 0xf4c5858001001a 0x350402240018002 0x3fa003c63f002e) (w 0x13c4272400d890a 0x1ac1a4801a801f 0x29fc529401585de 0x6e00082408033)) (q (w 0x47c343805b0199 0x1fa40e981870c26 0x21c193833505de 0x45c3cf8a730fea) (w 0x4286861d1202 0xae5568ae68043 0x1f12018c01b0f89 0x2b34446403d8016))) (q (q (w 0x1e7c00c87e88083 0x2afc0b8817f02ea 0x1124229890b062a 0x24044cd84cf151a) (w 0x186c47781fd0146 0x1f9412f822709be 0x74000805105b6 0x6644680410062)) (q (w 0x106286820b09b5 0x27c04e404d911a 0xf7c26f8b19157e 0x62c6ce86c70a9e) (w 0x175418a822d0fd2 0x11ec25d8901148e 0x156000899b0012 0x28840d485b91bb9)))) (q (q (q (w 0xc540bf828b06b2 0x294c2fd802a80b3 0x1e7c04f815514fe 0x154c2a784df00b2) (w 0x8b43f4818b1b3a 0xb6c02a857f062a 0x11ec02888c50662 0x38c66b899b0012)) (q (w 0xae000804d006e 0x137c68f8ad30f3d 0x62c6ce84290aa6 0x191c18a822d0fd2) (w 0x335c4cd80090056 0x4026803701c6 0x1f140188019111a 0xf6200cc001007a))) (q (q (w 0x37416c402b9236 0x17bc28582388063 0x175c25b8857124e 0xc201bc2db018a) (w 0x12405240318002 0x67c10f81d51562 0x409d8031035a 0x20c01088c4807b)) (q (w 0x238c54c8301000a 0x2c44680e30c3e 0x86000801910ea 0x1fa4010826d0425) (w 0x19c54c83010406 0x187c471800b111a 0x1f1400c887501c6 0xef45f640198002)))))) (q (q (q (q (q (w 0x12630b80188043 0xf4a026c1090f55 0xc5414a40498092 0x28b42fd812c80ab) (w 0x15c42b683af15e6 0x4ec0d282d50c46 0x16600080190c2a 0xb541b7831f00d9)) (q (w 0x16202dc0010c46 0x28fc1e6405d86a6 0x1140b8818f0ef6 0x1ef418a822d0f42) (w 0x2b34109863d0096 0x12400084bb0c2a 0x11600c802900ba 0x165c01f886101ad))) (q (q (w 0xfe00080190752 0x273c3ce8565146d 0xe7c18a822d0fce 0x84c01f804d151a) (w 0x6430a81db159a 0x1741a980490976 0xfe00080450662 0x48c0948823042d)) (q (w 0xc5411687e10316 0x1ef456680e30006 0x12400c8615007e 0xf0c14b403f8002) (w 0x34441348002808b 0x297a001c0190f56 0x1eac028804b06a6 0xfc02480030032)))) (q (q (q (w 0x208c1e240518002 0xa540c581230252 0x21cc0288213062a 0x12ec3d580e30006) (w 0xfc436805d0092 0xe00080190c2a 0x6e00d803d0f59 0x184100802507d9)) (q (w 0x1ada01ec6d10d0e 0x127443886f7027e 0x14dc29c84630806 0x1c2c01e8659001e) (w 0x104448485e10ebe 0x3cc0ed83c30a1a 0x4c00d804501de 0xec02480c50052))) (q (q (w 0x3e00c800303ea 0x400c81a10025 0x3c04d89d10037 0xc00c804903ea) (w 0x29402d8058801f 0x694558813b0062 0x84a014c0010032 0xc625d80191a22)) (q (w 0x2cf400b80f50ac9 0xec3d680e305d6 0x6c0fa83c30136 0xaba01fc0010032) (w 0x2cf4061801704f2 0xa401f864105d6 0x84c04d801b0786 0x31400c803b03ea))))) (q (q (q (q (w 0x3c00080310976 0xc12680030092 0x186400c40038002 0x1d402940038006) (w 0x2b3443a400f814a 0x404887b68033 0x1f14005888c8037 0x2ca014c0010032)) (q (w 0xc60018095159a 0x30ac064830105ad 0x5c08a81711bae 0x13b4286852b0cd6) (w 0x9a4126403f8002 0xc430b801d007e 0x1eb2018c0010052 0x1261f18581159a))) (q (q (w 0x1eaa028c66b07a5 0xc601480310092 0x7400182690129 0x19ac00940498c2e) (w 0xc402480538ace 0x1660148617003a 0x93443681ef10c5 0x185c00e804900b2)) (q (w 0x401480310c2a 0x159c30b83d2803b 0xc43d980290f56 0x76001801d0f6a) (w 0x1ab2018c95105a5 0x12600182c513a2 0x12432488191169 0xd4c2f485330006)))) (q (q (q (w 0xa400e8003012a 0x400180308093 0x14630b80508063 0x12202cc6491031) (w 0xc2028c02900a2 0xc6000813b034a 0xf2c42184c305bd 0x16dc4be89871462)) (q (w 0x14342f587710ee6 0x185c1e984971286 0xc202dc55b07c6 0x1b3401b40319852) (w 0x1c2c49b87110e8e 0xec0fa84ed0a7e 0x247c018801308d6 0x11ac276853f0e1a))) (q (q (w 0xde0fa805b0026 0x142c2e18c250c69 0x22c4ea893710ae 0xc43af85d70a6a) (w 0x247c342849a8063 0x18d46dc8771078e 0x142c2e18c250f92 0x14d404589d50022)) (q (w 0x13b401881db0bae 0x4c235803b006e 0x12402881f500b6 0x4600e8029018a) (w 0x742f4853300b1 0x4412683530052 0x185c01440138002 0xc44e883d28063))))))) (q (q (q (q (q (q (w 0x44436801310c6 0x4600e80290c2a 0x234c4648d1111a9 0xb62009c0110006) (w 0x416b401d8002 0xc600082d28053 0x39201bc00101b1 0x44d840498002)) (q (w 0x16600089b280a3 0x8d202dc00105a9 0x4415405d8002 0x186000816480bf) (w 0x252a032c0010585 0x44f4406b8002 0x1ce0008a0480db 0x250203ac0010fc9))) (q (q (w 0x452c40778002 0x1fe0008a7280f3 0x25fa041c0011095 0x408a40878002) (w 0x24600082d08117 0x229204ec0011375 0x41cf40a18002 0x2a60008ac48147)) (q (w 0x38a058c0011335 0x404740b58002 0x2de000813a811f 0x6fa005c0010015) (w 0x403340c18002 0x30e000819a80cf 0x222025c0010095 0x400240898002)))) (q (q (q (w 0x31e0008a98800b 0x25a065c00101bd 0x405740978002 0x33600081e4815f) (w 0x91a068c0010431 0x412c40d38002 0x6000824c81ab 0x2240dc89e1001d)) (q (w 0x1064109400f816e 0xc00780868113 0x36d4446400f816e 0x2240f6800f07a6) (w 0x44005801d0192 0x3e0d680b70aea 0x21a06bc06f07fd 0x1ee43e2863d1032))) (q (q (w 0xc05b81ad001e 0x222007c0130022 0x844f140898022 0x183c3af87e913ca) (w 0x2afc50a862902ea 0x22340ed84f9062a 0x2f4a010c6170016 0x18450440d98be6)) (q (w 0xa2c3b2879f1312 0x13e418a82a90c52 0x1e3468887e9042e 0x18619880d9092e) (w 0x11437e80ef0059 0x241c46283bf09f2 0x76c19880611a22 0xaa030c3d3092e))))) (q (q (q (q (w 0x84030402b83b6 0x3e009800f0112 0x2240078d111119 0x34443e2400f8016) (w 0xb401e80ac8043 0x76c02783310056 0x3bc07983c3092e 0x843dc402d808a)) (q (w 0x16a007c011001e 0x6940438021934e 0x242c027c0b70006 0xdc0914061801e) (w 0x1bec0368217014a 0xdc01688c2806f 0x238406c87e70316 0x76c48583310c2e))) (q (q (w 0x1f0c005888b00c2 0x31400788ed1206 0x23ba007c0130022 0x3c00888e70c2a) (w 0x3341c68afc80c3 0xe1c550406d892e 0x14642f282610e76 0x1d7c49b86370c6a)) (q (w 0xaa4314827b0506 0xcc403684f9062a 0x2e7c1e984970ab6 0x3444446800f0026) (w 0x1ef2009c0610016 0x4e00780130702 0x242a030c00301a5 0x3c00988ff0c2a)))) (q (q (q (w 0x221430a888c801f 0x21cc68888748027 0x3e008800f10d2 0x2404008c3310235) (w 0x185c46a806d911a 0x3c3e280030016 0x2312056c61b0c2e 0x1ed2051c7b30146)) (q (w 0x2232066c87d0016 0x34e5d6800b0c2e 0x223406cc00b0f89 0x1fa404080ae81b7) (w 0x2dc01040af8f8a 0x17a404480a30372 0x57c43e4021801e 0x23541628597151a))) (q (q (w 0x842698003116a 0x36c06ec00f0112 0x1eb40c5808a81bf 0x21fc00982eb0fa2) (w 0x8406f859702be 0x37400780ad0112 0x1b2009c0890146 0x23543e2800b00c2)) (q (w 0xf8c00785e90006 0x69404340218026 0xf8c00180b70042 0x134c44640218026) (w 0xc46a87c50016 0x252030c00f0042 0x18426982c5151a 0x1b6001800f0042)))))) (q (q (q (q (q (w 0x7c01e833704f9 0xf0c02286f5167a 0x1b40fa803b03b6 0x8403083d3018a) (w 0x4e00780ad0026 0x21d200fc17f15d5 0x13a010c0130c2e 0x4c43a800f0bd2)) (q (w 0xccc1958026807b 0xa3418a8a571c86 0x219c00780c50002 0x21d430a886d10ca) (w 0x4c01e80030042 0xf4a009c61f001f 0xc46a40219b6a 0x82001c00f0c32))) (q (q (w 0xc00980050192 0x16007861901b6 0x31840648c650051 0x80a010c49709da) (w 0x4c1e98067062a 0x4c1e94027801e 0x862868020807b 0x11c1778af303bd)) (q (w 0xa402f811f057a 0x1fa43fa818b0dda 0x1430e802103f6 0x9c009806706a6) (w 0x1f14007807f092e 0x3c30c803d0006 0x1630c800e8007 0x1f14001800b1119)))) (q (q (q (w 0x30400e4003800a 0x6447740058092 0x5c40458262801f 0x187c007888c8027) (w 0x304018400f91c6 0x6604e80a1014a 0x3a010c0c30259 0x3e1e9861701b2)) (q (w 0x1eb43dd82750f79 0x10400740278006 0x6ca01ec88d0063 0x7140e08c37019e) (w 0x10600180b501a2 0xbec177807303d5 0xd402081c90106 0x2d406880c700be))) (q (q (w 0x171c03286e4806b 0x322c05e870d0bc6 0x2adc67c8ce915de 0x235424b84ed1bce) (w 0x241c2868557006a 0x21d403388f90f8a 0x21d43758003111a 0xd601e800f1216)) (q (w 0xf60e2834b05dd 0x30aa020c1cb1a99 0xc0461b84f30026 0x2d403b80290182) (w 0xc00780310f5a 0x21f401f80528027 0x4c00782690f5a 0x9a41b94013806a))))) (q (q (q (q (w 0x116134800e8063 0xd40098031001d 0xd6022888c8027 0xa4127806b039d) (w 0xc05a80770053 0xe446af8382808f 0x1b4438f8d3b14c2 0x33fc48481db0e66)) (q (w 0x1261e185570a1a 0x21ec20885e106e6 0x22144438877008e 0x1eb400188830c2a) (w 0xd4009800f008a 0x1eb401f80308027 0x22144ad8bd110fa 0x114441887d0546))) (q (q (w 0x143401a86150026 0x364009c003001e 0x2a3c11280208063 0x1784024819f031a) (w 0x185416d84110baa 0x3540fa803b121a 0x86001863f06a6 0x26c01086190001)) (q (w 0xc4007858106a6 0x2041ff40138026 0x12c3d94021834e 0x1ef2018c623034e) (w 0x18541f189d10096 0x12c014801c8077 0xec0188027016a 0xd400780030c2a)))) (q (q (q (w 0x7600985e90c92 0x186443689d112f1 0x11442e40278c2a 0x7601a8619003a) (w 0x14c09b80531169 0x7401a800f055a 0x9c00985e90c92 0x17a43248035001e)) (q (w 0x2344442401d8026 0x185400e80451106 0x4c007850d006a 0x9e06c801d8006) (w 0x11740d380d70031 0x2fe43d98301077a 0x27444688bfb060a 0x143406a81f50b76))) (q (q (w 0x4c00780270006 0x9e00e800b06a6 0x24dc3e2894303e9 0x3541558ae10ebe) (w 0x9c001800b06a6 0x84c0078013003a 0x23e2007c00f0976 0x4e00188d90c2e)) (q (w 0x7609180f90251 0x12c45d802d1195 0x18640f6899f10d6 0x23cc44f80d50f76) (w 0x1854478800f0c7a 0x23e447b80130006 0x2da410740138006 0x62c0818079024e))))))))) (q (q (q (q (q (q (q (w 0x2afc26f8074804f 0x334418a817511aa 0x3c01387e90053 0x185c01c40278c2e) (w 0xa2013c0270063 0x208c61b40298c2e 0x1640348121006b 0x2e8a01cc00311aa)) (q (w 0x13e4314875f0056 0x278c1de83150072 0xa43f4818b0206 0xcc4013800f0c2e) (w 0x9e1e98bad0062 0x6e01380d30035 0x72013c05d0031 0x8b200ec18b016a))) (q (q (w 0xae3f48029862a 0x2c446800f003a 0x36c444640318f8a 0xe600d87c50016) (w 0x2a1c3e280371189 0xc5431487651312 0x3c01c818b09f2 0x125c3e2800b111a)) (q (w 0x4c00d803111aa 0x72c03780148063 0x17c1918072802b 0x1400c80a1014a) (w 0x4a401b80348033 0xd600180b50316 0xe63df800b110d 0x338a01dc52b0035)))) (q (q (q (w 0x21413c879f00fa 0x2426f831506b6 0x223405484b31b3a 0x62c05880b50016) (w 0x247c4ef4009801e 0xc5405a86370ee2 0x31c201fc00b111a 0xa2c61b879f013e)) (q (w 0x137c4d6835b04f2 0x3401f85090a9e 0xec3f4818b0012 0xc400780b50162) (w 0x1f14005888d0662 0x37bc1fd40098006 0x181426c85890282 0x338c21a84370a0a))) (q (q (w 0x231403e88c10176 0xc24787c50316 0x2b6428485d50b56 0x1d7c3cf89370c6e) (w 0xaa431482790516 0x125c089831509f2 0x21d4198800911aa 0xc400984bb001e)) (q (w 0x1f14005888d0036 0x3c01a802a8013 0x2232006c00b111a 0x3446a800b1756) (w 0x28a015c01b0f8a 0xac3f4809113a6 0x2400688d5092e 0x3c3e2800b111a))))) (q (q (q (q (w 0x3a004c01b0026 0x22005c00903da 0x2ffa015c00f17aa 0x265c50b899500ae) (w 0x1c8448f877518d6 0x1cb439886c1153a 0x76c19880318e6a 0x1efc3d5855719fe)) (q (w 0xac051804b0f7a 0x18f430a801b0026 0x314005800f0012 0x33fc0ed8030807f) (w 0x6c16288cf0aae 0x2fa018c3310026 0x16c4523404589f2 0x137c11d402d805a))) (q (q (w 0x1e642a8855300c6 0x1ef43f088150316 0x25140228509005a 0x6c01884970726) (w 0xac051863d0c2a 0x4c0058009001e 0x2cc4af886c805b 0xfc01580a3005a)) (q (w 0x185400d8013001e 0xae062800b0012 0xf8c02385810f59 0x2ac00387ac805b) (w 0x14cc01680a30096 0x3c31e801b0026 0x2c00481f503b6 0x2f544af80a2800f)))) (q (q (q (w 0x7d40008007012a 0x6c009800f0056 0x22003c00b0012 0x62003c0070c32) (w 0x26002810b002a 0x242a005c0290fcd 0xd40054015800e 0x1f0c00780070036)) (q (w 0x54003809b000e 0x47471e89188017 0xdc46180450bb6 0x1f0c01d87e70316) (w 0x240c4568013001e 0x125c00a861511fe 0x6c003800b11a6 0x26c00a80071bbe))) (q (q (w 0x2a34003c007002a 0x4e14683948017 0xc435800b11e1 0x4e0098006802b) (w 0x21ac47880111195 0xad2008c003000e 0x18d45348ae115da 0x1aec35e8937123e)) (q (w 0xb12014c0070b76 0x1ea2005c8650016 0x6c00381450296 0x23e430a80148057) (w 0x1ec05c40158006 0x1e5c0498195050a 0x2f340b0815d04f2 0xc5428d817501e2)))))) (q (q (q (q (q (w 0x6c058801d0fbe 0x249c3bc867d0d82 0x23e430a88f1001e 0x1eec00180070662) (w 0xb6001886b002a 0x158c37380250c9d 0x1c842398be90d6a 0x1dc414889fd153a)) (q (w 0x2b646ab82a50ef2 0x16ec00785330662 0x287c2ab85d70262 0x1c2de83cb06aa) (w 0x152c01040258036 0x1eac4bc80510102 0xef4051802510ea 0x1c2de8355143e))) (q (q (w 0xb425180c50036 0xc540384021801e 0x1c30a87bd003a 0x21d2018c00f0036) (w 0x743f48175028a 0xb400d80070f8a 0x840184037801e 0x21d2010c02d006e)) (q (w 0x84146802d072a 0x1544364031800e 0x18540268013006a 0x8400785e90062) (w 0x38f2009c02d000e 0x8c44c885791012 0x155c1aa884111a2 0x86437886d0bae)))) (q (q (q (w 0x13e405785611189 0x3c47c88d51756 0x4c00d80070bd2 0x327414c402d8006) (w 0x1ef460c807b011e 0x2eac00f87e10f32 0x7c446683150052 0x6c0078331004a)) (q (w 0x10a00fc615000e 0x2d04199832b0512 0xc542de80330462 0x4400f886f10da) (w 0x314003802d0c2a 0x13d436740118026 0x17741fb8771132a 0x27b400fc3130bbe))) (q (q (w 0x241c43a8331045e 0xa343618497018a 0x6c009800b0b76 0x960088015000e) (w 0x16ec14680c50041 0x4400a80070036 0x7a010c0250c2a 0x9d411789ed03e2)) (q (w 0x16ec36180210662 0xa3400a800b092e 0x6c00380130022 0x12f4381400b818a) (w 0x1d7c3b282dd13ca 0x2d8c0198bfb1682 0x4e00580da8023 0x1c28d802b17f5))))) (q (q (q (q (w 0x350436b40158036 0x5c00e87ad0c82 0x14cc06a81f5002a 0x760018007001e) (w 0x1c2eb80110035 0x2c00e40118aae 0x264431401d8026 0x3c00e885d020a)) (q (w 0x4c005801b000e 0x540538016803b 0x1eb404b80cb0046 0x44180800f0a66) (w 0x4600181f501aa 0x443208ba90dad 0x14cc06a80cd03ea 0xc00d8007001e))) (q (q (w 0x2c009801d0002 0x304409786ce8003 0x264459d833715c2 0x234437a8557023a) (w 0x7d42dd85d703b6 0x31400d80d50072 0x4c00380010016 0x23446840118006)) (q (w 0x21ac30a864110da 0x4008887510ba 0x1c00785330016 0xca000c0030036) (w 0x644808041064e 0x1fa4004810b0376 0x1c1a9831506ba 0x400288f90036)))) (q (q (q (w 0x35cc02d40098006 0x2fec58d83010ee2 0xc47c80070b76 0x4630e80008017) (w 0x42c020803d004d 0x2c28d87e9068a 0x2444680111202 0x1600080050036)) (q (w 0x1dd4201811116c5 0x4bc28a891f0e82 0x2c39689e50e62 0x4c42ab8a1f005e) (w 0x22c4483801b0bae 0xc00388f90b76 0x400288c50dd6 0x2bdc0f180da800b))) (q (q (w 0x241c28d8bfb1636 0x6c09885bb1162 0x2bc001800711f2 0x235400385e9001e) (w 0x36dc00086eb000a 0x6c00288d5092e 0x16001800711f2 0x2600d800d0f89)) (q (w 0x210428a83991671 0x6c46885bd1676 0x43c00488d5120e 0xa34361800100ce) (w 0x23e400385bb000a 0x36c00086eb0006 0x10c32 0x0))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  intro h12 h14 h28 h44 h52 h58 h59 h60 h62 h63 h64 h92 h108 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695589 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3994,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1013 u28 28) u52 52),(R Z1870 u108 108),Z2905⟩,⟨⟨Z187,Z4070,Z187,Z187⟩,Z1191,Z2048,Z3491⟩,⟨⟨Z544,(R Z4151 u60 60),Z544,Z544⟩,Z1500,(R (R Z2378 u78 78) u126 126),Z3733⟩,⟨(R u14 Z792 14),(R u37 (R u1 Z1666 1) 37),Z2675,Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R u123 Z3083 123)⟩,⟨⟨Z336,Z4088,Z336,Z336⟩,Z1219,(R u57 Z2083 57),Z3566⟩,⟨(R Z613 u108 108),Z1537,Z2412,Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),Z1737,Z2692,(R Z3919 u12 12)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R u37 Z1970 37),Z3309⟩,⟨⟨(R u65 Z434 65),Z4109,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),Z2188,Z3619⟩,⟨(R u14 Z677 14),Z1582,Z2464,Z3826⟩,⟨Z924,Z1771,(R u62 Z2767 62),(R Z3935 u12 12)⟩⟩,⟨⟨⟨Z157,Z4052,Z157,Z157⟩,(R u21 Z1133 21),Z2017,Z3335⟩,⟨⟨Z500,Z4129,Z500,Z500⟩,Z1358,Z2330,Z3670⟩,⟨Z763,(R (R Z1631 u28 28) u64 64),(R (R Z2562 u52 52) u58 58),Z3874⟩,⟨Z956,Z1817,(R u63 Z2823 63),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3999,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,(R u101 Z1891 101),Z2910⟩,⟨⟨(R u14 Z261 14),Z4074,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1197,Z2054,Z3509⟩,⟨⟨Z548,(R Z4157 u60 60),Z548,Z548⟩,(R u62 Z1507 62),Z2382,Z3756⟩,⟨Z809,(R u101 (R u65 Z1692 65) 101),Z2679,Z3903⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4093,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1224,(R (R Z2141 u44 44) u58 58),Z3572⟩,⟨(R (R Z617 u92 92) u108 108),Z1554,Z2421,Z3783⟩,⟨Z883,Z1752,Z2697,(R Z3923 u12 12)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3639⟩,⟨(R u14 Z684 14),Z1591,Z2477,Z3830⟩,⟨Z928,Z1782,Z2776,Z3962⟩⟩,⟨⟨⟨Z174,Z4056,Z174,Z174⟩,(R u85 Z1157 85),Z2026,Z3351⟩,⟨⟨(R Z507 u78 78),Z4135,(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1366 u28 28) u59 59),(R u14 Z2336 14),Z3707⟩,⟨Z772,Z1641,Z2583,Z3878⟩,⟨Z969,(R (R Z1839 u44 44) u52 52),Z2859,(R Z3978 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4080,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1202,Z2058,Z3517⟩,⟨Z556,(R u62 Z1513 62),(R u63 Z2390 63),Z3761⟩,⟨Z813,Z1724,Z2684,Z3907⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),(R u101 Z1938 101),(R u63 Z3231 63)⟩,⟨⟨Z399,(R Z4097 u60 60),Z399,Z399⟩,Z1228,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3578⟩,⟨(R u14 Z622 14),(R u63 Z1560 63),(R Z2434 u127 127),Z3789⟩,⟨Z898,Z1756,(R u37 (R u21 Z2716 21) 37),(R Z3927 u12 12)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1995 101),Z3321⟩,⟨⟨(R u14 Z476 14),Z4119,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1331,Z2276,Z3652⟩,⟨(R u14 Z697 14),(R Z1605 u127 127),(R Z2484 u108 108),Z3837⟩,⟨Z934,Z1796,(R Z2803 u126 126),Z3966⟩⟩,⟨⟨⟨Z178,Z4060,Z178,Z178⟩,(R u85 Z1169 85),Z2031,Z3454⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,Z1447,(R u62 Z2343 62),Z3713⟩,⟨Z777,Z1648,(R (R Z2591 u113 113) u122 122),Z3882⟩,⟨Z985,(R (R Z1844 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u92 92),(R u37 Z1906 37),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z309,Z4084,Z309,Z309⟩,Z1215,(R u57 Z2070 57),Z3545⟩,⟨Z592,(R u62 Z1518 62),(R u63 Z2399 63),Z3769⟩,⟨Z823,Z1729,Z2688,Z3911⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,(R u21 Z1077 21),Z1958,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z404,Z4105,Z404,Z404⟩,(R u57 Z1239 57),(R (R Z2169 u108 108) u122 122),Z3595⟩,⟨(R (R Z666 u69 69) u78 78),(R u63 Z1571 63),(R (R Z2458 u44 44) u64 64),Z3816⟩,⟨Z906,Z1761,Z2753,(R Z3931 u12 12)⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,Z1128,(R u101 Z2000 101),Z3327⟩,⟨⟨Z488,Z4125,Z488,Z488⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u101 Z2311 101),Z3658⟩,⟨Z747,(R Z1627 u28 28),Z2511,Z3861⟩,⟨Z944,Z1809,Z2812,Z3970⟩⟩,⟨⟨⟨Z183,Z4066,Z183,Z183⟩,Z1182,Z2044,Z3464⟩,⟨⟨Z539,(R Z4145 u60 60),Z539,Z539⟩,(R u85 Z1475 85),(R u62 (R u14 Z2348 14) 62),Z3719⟩,⟨Z785,(R Z1655 u92 92),(R (R Z2616 u52 52) u59 59),Z3886⟩,⟨Z992,(R Z1865 u108 108),Z2899,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3996,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1014 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),Z2907⟩,⟨⟨Z188,Z4071,Z188,Z188⟩,Z1193,Z2049,Z3495⟩,⟨⟨Z545,Z4154,Z545,Z545⟩,Z1501,(R (R Z2379 u78 78) u126 126),Z3735⟩,⟨(R u14 Z793 14),(R u37 (R u1 Z1672 1) 37),Z2676,Z3900⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4017,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z343,Z4089,Z343,Z343⟩,Z1220,Z2117,Z3568⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z1550 u78 78) u126 126),Z2413,Z3778⟩,⟨(R u21 (R u1 Z849 1) 21),Z1749,Z2693,(R Z3920 u12 12)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4035,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z3310⟩,⟨⟨(R u65 Z437 65),Z4110,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1256,(R (R Z2191 u44 44) u59 59),Z3620⟩,⟨(R u14 Z678 14),Z1584,Z2465,Z3827⟩,⟨Z925,Z1773,(R u62 Z2768 62),(R Z3936 u12 12)⟩⟩,⟨⟨⟨Z160,Z4053,Z160,Z160⟩,(R u21 Z1140 21),Z2022,Z3337⟩,⟨⟨Z501,(R Z4130 u60 60),Z501,Z501⟩,(R (R Z1363 u28 28) u59 59),(R u62 Z2332 62),Z3680⟩,⟨Z768,(R (R Z1632 u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3875⟩,⟨Z957,Z1818,(R u63 Z2824 63),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,(R u101 Z1892 101),Z2911⟩,⟨⟨(R u14 Z262 14),Z4075,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1199,Z2055,Z3510⟩,⟨⟨Z550,(R Z4162 u60 60),Z550,Z550⟩,(R u62 (R u14 Z1510 14) 62),(R u63 Z2385 63),Z3758⟩,⟨Z810,(R u101 (R u65 Z1698 65) 101),Z2681,Z3904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R u101 Z1935 101),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R Z350 u69 69),Z4094,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1225,(R Z2142 u58 58),Z3574⟩,⟨Z618,(R u63 Z1557 63),Z2426,Z3784⟩,⟨Z894,Z1753,Z2698,(R Z3924 u12 12)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R u101 Z1986 101),Z3317⟩,⟨⟨(R u14 Z465 14),Z4116,(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R Z1312 u28 28) u58 58),(R Z2196 u59 59),Z3641⟩,⟨(R u14 Z687 14),Z1596,Z2481,Z3832⟩,⟨Z929,Z1785,Z2791,Z3963⟩⟩,⟨⟨⟨Z175,Z4057,Z175,Z175⟩,(R u85 Z1166 85),Z2028,Z3424⟩,⟨⟨(R Z510 u78 78),Z4136,(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1367 u59 59),(R u62 (R u14 Z2339 14) 62),Z3708⟩,⟨Z773,Z1642,(R (R Z2588 u113 113) u122 122),Z3879⟩,⟨Z970,(R Z1841 u52 52),Z2862,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z300,Z4081,Z300,Z300⟩,Z1206,Z2059,Z3521⟩,⟨Z557,(R u62 Z1515 62),(R u63 Z2392 63),Z3762⟩,⟨Z820,Z1726,Z2685,Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R u101 Z1939 101),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z400,(R Z4098 u60 60),Z400,Z400⟩,Z1229,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3579⟩,⟨Z656,(R u63 Z1562 63),Z2435,Z3791⟩,⟨Z899,Z1757,(R u37 (R u21 Z2719 21) 37),(R Z3928 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u101 Z1997 101),Z3322⟩,⟨⟨(R u14 Z477 14),Z4120,(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R Z1335 u89 89) u92 92),(R u37 Z2278 37),Z3653⟩,⟨Z724,Z1606,(R Z2486 u108 108),Z3840⟩,⟨Z936,Z1798,(R Z2804 u126 126),Z3967⟩⟩,⟨⟨⟨Z180,Z4061,Z180,Z180⟩,(R u85 Z1170 85),Z2033,Z3456⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R u21 Z1449 21),(R u62 (R u14 Z2345 14) 62),Z3715⟩,⟨(R u14 Z779 14),Z1652,(R (R Z2592 u113 113) u122 122),Z3883⟩,⟨Z988,Z1850,(R Z2883 u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4009,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),(R u37 Z1907 37),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z331,Z4085,Z331,Z331⟩,Z1216,(R u57 Z2074 57),Z3557⟩,⟨Z593,(R u62 (R u14 Z1519 14) 62),(R u63 Z2401 63),Z3773⟩,⟨Z830,Z1732,Z2689,Z3913⟩⟩,⟨⟨⟨Z88,Z4029,Z88,Z88⟩,(R u21 Z1078 21),(R u37 Z1959 37),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z405,Z4106,Z405,Z405⟩,(R u57 Z1242 57),Z2170,Z3614⟩,⟨(R (R Z668 u69 69) u78 78),(R u63 Z1572 63),(R Z2459 u64 64),Z3820⟩,⟨Z920,Z1763,(R u62 Z2764 62),(R Z3932 u12 12)⟩⟩,⟨⟨⟨Z141,(R Z4047 u60 60),Z141,Z141⟩,Z1129,Z2009,Z3328⟩,⟨⟨Z489,Z4126,Z489,Z489⟩,Z1341,(R u101 Z2317 101),Z3663⟩,⟨Z748,(R (R Z1628 u28 28) u64 64),Z2541,Z3866⟩,⟨Z945,Z1812,Z2813,Z3971⟩⟩,⟨⟨⟨Z184,Z4067,Z184,Z184⟩,Z1187,Z2045,Z3465⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,(R u85 Z1481 85),(R u62 (R u14 Z2349 14) 62),Z3721⟩,⟨Z786,(R Z1657 u92 92),(R (R Z2618 u52 52) u59 59),(R Z3895 u12 12)⟩,⟨Z1001,(R Z1866 u108 108),Z2900,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1889 101),Z2908⟩,⟨⟨Z190,Z4072,Z190,Z190⟩,Z1195,Z2051,Z3501⟩,⟨⟨Z546,Z4155,Z546,Z546⟩,(R u62 Z1504 62),(R (R Z2380 u78 78) u126 126),Z3737⟩,⟨Z797,(R u37 (R u1 Z1677 1) 37),Z2677,Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z344,Z4090,Z344,Z344⟩,Z1222,(R (R Z2138 u44 44) u58 58),Z3569⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1551 u78 78) u126 126),Z2415,Z3780⟩,⟨(R u85 (R u65 Z862 65) 85),Z1750,Z2694,(R Z3921 u12 12)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1086 21),(R u37 Z1974 37),(R (R Z3311 u126 126) u127 127)⟩,⟨⟨(R u65 Z443 65),(R Z4111 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R (R Z2193 u44 44) u59 59),Z3632⟩,⟨(R u14 Z681 14),Z1585,Z2469,Z3828⟩,⟨Z926,Z1774,(R u62 Z2770 62),(R (R Z3937 u12 12) u60 60)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4054,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1144 21),Z2023,Z3339⟩,⟨⟨Z505,Z4133,Z505,Z505⟩,(R (R Z1364 u28 28) u59 59),(R u14 Z2333 14),Z3684⟩,⟨Z769,Z1634,(R (R Z2565 u52 52) u58 58),Z3876⟩,⟨Z967,Z1819,Z2829,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u101 Z1894 101),(R u57 Z2926 57)⟩,⟨⟨Z289,(R Z4076 u60 60),Z289,Z289⟩,Z1200,Z2056,Z3512⟩,⟨Z551,Z1511,(R u63 Z2388 63),Z3759⟩,⟨Z811,Z1712,Z2682,Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R Z352 u69 69),Z4095,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1226,(R (R Z2143 u44 44) u58 58),Z3575⟩,⟨(R u14 Z619 14),Z1558,(R Z2429 u127 127),Z3786⟩,⟨Z896,Z1754,Z2700,(R Z3925 u12 12)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1106 85),(R u101 Z1987 101),Z3318⟩,⟨⟨(R u14 Z466 14),Z4117,(R u14 Z466 14),(R u14 Z466 14)⟩,(R Z1313 u58 58),Z2214,Z3645⟩,⟨(R u14 Z694 14),(R Z1601 u127 127),(R Z2482 u108 108),Z3833⟩,⟨Z930,Z1787,Z2792,Z3964⟩⟩,⟨⟨⟨Z176,Z4058,Z176,Z176⟩,(R u85 Z1167 85),Z2029,Z3427⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,(R u123 Z1386 123),(R u62 Z2341 62),Z3710⟩,⟨Z775,Z1646,(R (R Z2589 u113 113) u122 122),Z3880⟩,⟨Z972,(R (R Z1842 u44 44) u52 52),Z2863,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,(R u101 Z1901 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z305,Z4082,Z305,Z305⟩,Z1213,Z2061,Z3524⟩,⟨Z560,(R u62 (R u14 Z1516 14) 62),(R u63 Z2394 63),Z3763⟩,⟨Z821,Z1727,Z2686,Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z401,Z4103,Z401,Z401⟩,Z1230,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3589⟩,⟨Z657,(R u63 Z1563 63),Z2437,Z3792⟩,⟨Z901,Z1758,(R u101 (R u85 Z2736 85) 101),(R Z3929 u12 12)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z3323⟩,⟨⟨(R u14 Z478 14),(R Z4121 u60 60),(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2299 u61 61),Z3654⟩,⟨Z730,Z1608,(R Z2487 u108 108),Z3841⟩,⟨Z941,Z1800,Z2806,Z3968⟩⟩,⟨⟨⟨Z181,(R Z4062 u60 60),Z181,Z181⟩,(R u85 Z1171 85),Z2042,Z3458⟩,⟨⟨(R Z533 u12 12),Z4143,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u21 Z1458 21),(R u62 Z2346 62),Z3716⟩,⟨(R u14 Z780 14),(R Z1653 u92 92),Z2594,Z3884⟩,⟨Z989,Z1856,(R (R Z2884 u52 52) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R u37 Z1908 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,Z1217,(R u57 Z2076 57),Z3563⟩,⟨Z602,(R u62 (R u14 Z1520 14) 62),(R u63 Z2402 63),Z3774⟩,⟨(R u21 (R u1 Z836 1) 21),Z1734,Z2690,Z3914⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4030,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u37 Z1960 37),Z3307⟩,⟨⟨(R u1 Z408 1),Z4107,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1245 57),Z2181,Z3615⟩,⟨(R (R Z669 u69 69) u78 78),(R u63 Z1573 63),(R (R Z2460 u44 44) u64 64),Z3823⟩,⟨Z922,Z1765,Z2765,(R Z3933 u12 12)⟩⟩,⟨⟨⟨Z151,Z4050,Z151,Z151⟩,(R u21 Z1130 21),Z2011,Z3331⟩,⟨⟨Z495,Z4127,Z495,Z495⟩,Z1352,(R (R Z2325 u105 105) u125 125),Z3665⟩,⟨Z749,(R (R Z1629 u28 28) u64 64),Z2547,Z3868⟩,⟨Z946,Z1814,(R u63 Z2814 63),Z3972⟩⟩,⟨⟨⟨Z185,Z4068,Z185,Z185⟩,Z1189,Z2046,Z3467⟩,⟨⟨Z542,Z4149,Z542,Z542⟩,(R u85 Z1487 85),Z2356,Z3722⟩,⟨Z787,(R Z1658 u92 92),(R (R Z2619 u52 52) u59 59),Z3897⟩,⟨(R Z1010 u28 28),(R Z1868 u108 108),Z2903,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,(R u101 Z1890 101),Z2909⟩,⟨⟨Z247,Z4073,Z247,Z247⟩,Z1196,Z2052,Z3508⟩,⟨⟨Z547,(R Z4156 u60 60),Z547,Z547⟩,(R u14 Z1506 14),(R (R Z2381 u78 78) u126 126),Z3739⟩,⟨Z808,(R u37 (R u1 Z1678 1) 37),Z2678,Z3902⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4019,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R u101 Z1933 101),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z348 u69 69),Z4092,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1223,(R (R Z2140 u44 44) u58 58),Z3570⟩,⟨(R (R Z616 u92 92) u108 108),Z1553,Z2417,Z3782⟩,⟨(R u85 (R u65 Z868 65) 85),Z1751,Z2696,(R Z3922 u12 12)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),Z1983,(R (R Z3312 u126 126) u127 127)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4114,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3635⟩,⟨(R u14 Z683 14),Z1587,Z2475,Z3829⟩,⟨Z927,Z1775,(R u62 Z2771 62),Z3961⟩⟩,⟨⟨⟨Z172,Z4055,Z172,Z172⟩,(R u85 Z1156 85),Z2025,Z3341⟩,⟨⟨(R Z506 u78 78),Z4134,(R Z506 u78 78),(R Z506 u78 78)⟩,(R (R Z1365 u28 28) u59 59),(R u62 Z2335 62),Z3690⟩,⟨Z771,Z1640,(R (R Z2567 u52 52) u58 58),Z3877⟩,⟨Z968,Z1822,(R Z2858 u127 127),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4079,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1201,Z2057,Z3515⟩,⟨Z555,(R u14 Z1512 14),Z2389,Z3760⟩,⟨Z812,Z1723,Z2683,Z3906⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4023,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z353,Z4096,Z353,Z353⟩,Z1227,Z2161,Z3577⟩,⟨(R u14 Z621 14),Z1559,(R Z2432 u127 127),Z3787⟩,⟨Z897,Z1755,(R u37 (R u21 Z2710 21) 37),(R Z3926 u12 12)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u101 Z1988 101),Z3319⟩,⟨⟨Z469,Z4118,Z469,Z469⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2218 u105 105) u108 108),Z3651⟩,⟨(R u14 Z695 14),(R Z1603 u127 127),(R Z2483 u108 108),Z3835⟩,⟨Z932,Z1788,Z2795,Z3965⟩⟩,⟨⟨⟨Z177,Z4059,Z177,Z177⟩,(R u85 Z1168 85),Z2030,Z3451⟩,⟨⟨Z528,(R Z4138 u60 60),Z528,Z528⟩,(R (R Z1388 u89 89) u92 92),(R u14 Z2342 14),Z3712⟩,⟨Z776,Z1647,(R Z2590 u113 113),Z3881⟩,⟨Z984,(R (R Z1843 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z308,Z4083,Z308,Z308⟩,Z1214,(R u57 Z2067 57),Z3525⟩,⟨Z564,(R u14 Z1517 14),Z2395,Z3767⟩,⟨Z822,Z1728,Z2687,Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u101 Z1941 101),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z403,Z4104,Z403,Z403⟩,Z1231,(R (R Z2168 u105 105) u122 122),Z3591⟩,⟨(R (R Z665 u69 69) u78 78),(R u63 Z1566 63),(R (R Z2456 u44 44) u64 64),Z3810⟩,⟨Z903,Z1760,(R u101 (R u85 Z2742 85) 101),(R Z3930 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u101 Z1999 101),Z3325⟩,⟨⟨Z479,Z4124,Z479,Z479⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u101 Z2304 101),Z3656⟩,⟨Z740,Z1609,(R u57 Z2490 57),Z3854⟩,⟨Z943,Z1801,(R u63 Z2811 63),Z3969⟩⟩,⟨⟨⟨Z182,Z4065,Z182,Z182⟩,Z1180,Z2043,Z3463⟩,⟨⟨(R Z534 u12 12),Z4144,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1470 u61 61),(R u14 Z2347 14),Z3718⟩,⟨(R u14 Z781 14),(R Z1654 u92 92),(R (R Z2615 u52 52) u59 59),Z3885⟩,⟨Z990,Z1863,(R (R Z2885 u52 52) u64 64),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4011 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1041 u92 92),(R u37 Z1910 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z335,Z4087,Z335,Z335⟩,Z1218,(R u57 Z2080 57),Z3564⟩,⟨(R Z612 u92 92),Z1527,Z2409,Z3775⟩,⟨(R u21 (R u1 Z842 1) 21),Z1735,Z2691,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4031 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u37 Z1969 37),Z3308⟩,⟨⟨(R u1 Z411 1),Z4108,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1248 57),Z2183,Z3616⟩,⟨(R u14 Z674 14),Z1580,(R (R Z2461 u44 44) u64 64),Z3825⟩,⟨Z923,Z1770,Z2766,(R Z3934 u12 12)⟩⟩,⟨⟨⟨Z153,Z4051,Z153,Z153⟩,(R u21 Z1131 21),Z2016,Z3333⟩,⟨⟨Z499,Z4128,Z499,Z499⟩,Z1353,Z2329,Z3668⟩,⟨Z751,(R Z1630 u64 64),Z2548,Z3873⟩,⟨Z954,Z1815,(R u63 Z2815 63),Z3973⟩⟩,⟨⟨⟨Z186,Z4069,Z186,Z186⟩,Z1190,Z2047,Z3488⟩,⟨⟨Z543,Z4150,Z543,Z543⟩,(R (R Z1496 u89 89) u125 125),Z2366,Z3724⟩,⟨(R u14 Z791 14),Z1659,Z2674,Z3898⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z1869 u108 108),Z2904,Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
