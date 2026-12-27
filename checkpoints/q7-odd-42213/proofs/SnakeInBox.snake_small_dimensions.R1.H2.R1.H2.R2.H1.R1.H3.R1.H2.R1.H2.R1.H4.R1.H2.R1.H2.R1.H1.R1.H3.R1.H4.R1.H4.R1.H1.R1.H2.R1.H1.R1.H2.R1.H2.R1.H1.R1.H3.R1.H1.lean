import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2724649 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (lf 1417261) (lf 127008023044231) (lf 131407143526599)) (node (node (lf 110512261177481) (lf 12080513076) (lf 110512261177481) (lf 110512261177481)) (lf 12282405043) (lf 53331750412361) (lf 974899)) (node (node (lf 5838659603) (lf 126459138850916) (lf 5838659603) (lf 5838659603)) (lf 35738222026781) (lf 9076798002144061472918) (lf 139105067180221)) (node (lf 1351717) (lf 35738289143856) (lf 69825498701915) (lf 3309867))) (node (node (node (lf 4630585349) (lf 12885426211) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 972891882211819656) (lf 7584129097)) (node (node (lf 7674566190327676371080) (lf 116561118134336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101716973625493) (lf 114912724066449) (lf 1126035161941164210)) (node (lf 1476558856) (lf 95509714830349899919622172) (lf 14967087323) (lf 141304358887615)) (node (lf 125906229436549) (lf 141300197695649) (lf 140202833862875) (lf 3342663))) (node (node (node (lf 2617319431) (lf 1925155) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 6241755205) (lf 68727060930605)) (node (node (lf 12013756563) (lf 16913031292) (lf 12013756563) (lf 12013756563)) (lf 105015642841239) (lf 14698569875) (lf 8523800679)) (node (lf 119859250946194) (lf 139100905971869) (lf 68725987057749) (lf 141304291655872)) (node (lf 100616656707719) (lf 46734412128261) (lf 123710025179345) (lf 3178861))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 6376005711) (lf 13503521126143398363182)) (node (node (lf 83418980840616371454885892) (lf 14227996756) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105565532897448) (lf 1761367) (lf 8523833435)) (node (lf 51681207435278) (lf 8523341883) (lf 139103053766813) (lf 3277077)) (node (lf 792726454291169416) (lf 8412670172895966150788) (lf 7315693637) (lf 105562780467216)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 40136939708425) (lf 1071983720075411622)) (node (node (lf 86321394720901) (lf 13087719478) (lf 86321394720901) (lf 86321394720901)) (lf 12282388627) (lf 62128917192781) (lf 679987)) (node (node (lf 3691175943) (lf 139653278580836) (lf 3691175943) (lf 3691175943)) (lf 68723570860061) (lf 123709622509769) (lf 1153060609606910172)) (node (lf 55528894341157) (lf 106115691421873) (lf 6510338135) (lf 3178813))) (node (node (node (lf 9463472261) (lf 13422362659) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 181425459019852) (lf 6778593321)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (lf 828761849185206420) (lf 941365585509941392) (lf 958517)) (node (lf 180232) (lf 139101174472891) (lf 14967070931) (lf 9445881521099734106334)) (node (lf 8412526040113556504708) (lf 9445602264933595480224) (lf 140202699612375) (lf 3260747))) (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 14027432133) (lf 139104127590573)) (node (node (lf 1946329107) (lf 123158724870216) (lf 1946329107) (lf 1946329107)) (lf 7010591510958326464662) (lf 522468140014780484) (lf 7986798647)) (node (lf 103914654638235) (lf 1564735) (lf 68725987057693) (lf 3195139)) (node (lf 127005875298439) (lf 117111747322053) (lf 123709890961569) (lf 3244399))) (node (node (node (lf 1140924421) (lf 138549740404776) (lf 1140924421) (lf 1140924421)) (lf 106114751766697) (lf 7449862223) (lf 140203773255855)) (node (node (lf 99516339626117) (lf 125358687682646) (lf 99516339626117) (lf 99516339626117)) (lf 4094124083) (lf 423386199232135190) (lf 16980598971)) (node (lf 123708011454609) (lf 8523341871) (lf 139103322218701) (lf 3227941)) (node (lf 385069) (lf 47833655336967) (lf 130307497681093) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 114912455614661) (lf 7584145509)) (node (node (lf 918828891648401540) (lf 123157516910646) (lf 918828891648401540) (lf 918828891648401540)) (lf 270245118056103956) (lf 53331750363153) (lf 2023635)) (node (node (lf 5838659591) (lf 139653412798566) (lf 5838659591) (lf 5838659591)) (lf 35738221912093) (lf 123159866687688) (lf 1153060608667254972)) (node (lf 95119098552453) (lf 141300197744825) (lf 69825364451415) (lf 3350935))) (node (node (node (lf 11074117765) (lf 14362001443) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 1695939) (lf 598057)) (node (node (lf 5570224147) (lf 139650862661696) (lf 5570224147) (lf 5570224147)) (lf 279253416822489110) (lf 5704933395) (lf 7852564565)) (node (lf 10404369013426366930962) (lf 106115557138605) (lf 9224371956933029675162) (lf 9445881518900173848766)) (node (lf 56628540153895) (lf 1630403) (lf 1144036915530088654) (lf 3244369))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 35737416622121) (lf 14832738501) (lf 1067481769849749676)) (node (node (lf 1946329093) (lf 13422690376) (lf 1946329093) (lf 1946329093)) (lf 9076653869361651826838) (lf 121510330785941) (lf 17114783927)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 105180088500219139439820828) (lf 3293443)) (node (lf 26940786663461) (lf 117111478853765) (lf 9445746397716005191840) (lf 3252619))) (node (node (node (lf 4899086345) (lf 13087703092) (lf 4899086345) (lf 4899086345)) (lf 797232803100295312) (lf 14966972615) (lf 7584211053)) (node (node (lf 810733704834072708) (lf 138552827412566) (lf 810733704834072708) (lf 810733704834072708)) (lf 16845873339) (lf 122610110881991) (lf 9372081034554964132026)) (node (lf 303139) (lf 140200686117047) (lf 121510330736797) (lf 3211559)) (node (lf 1417379) (lf 118211393167559) (lf 129757741858980) (lf 138548129792016)))) (node (node (node (node (lf 873787397950718084) (lf 12080021539) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 972891882211819716) (lf 7584145449)) (node (node (lf 113261375774854) (lf 138550679928886) (lf 113261375774854) (lf 113261375774854)) (lf 522450545680875540) (lf 123709085573321) (lf 2056371)) (node (node (lf 118209782145159) (lf 17046683760) (lf 118209782145159) (lf 118209782145159)) (lf 68723570810925) (lf 6241869907) (lf 572024230804963390)) (node (lf 125905424130181) (lf 141300197728441) (lf 6376054863) (lf 3342661))) (node (node (node (lf 13221798021) (lf 15301640227) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 1679437) (lf 2056427)) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (lf 531458844581478422) (lf 14698586323) (lf 1040503)) (node (lf 120409073868947) (lf 139101174472877) (lf 53332555816989) (lf 141304358772929)) (node (lf 88859811084653856798556166) (lf 46734412161093) (lf 6510329936) (lf 3293533))) (node (node (node (lf 11208417415) (lf 109962437656616) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 15906480269) (lf 69826572574799)) (node (node (lf 5704425477) (lf 123159530176596) (lf 5704425477) (lf 5704425477)) (lf 106115288719529) (lf 990910679573217428) (lf 2056315)) (node (lf 6375858199) (lf 69823350956079) (lf 139103322218715) (lf 3211529)) (node (lf 101716168335525) (lf 125907840311429) (lf 1594330349893869602) (lf 10939924496))) (node (node (node (lf 110512261111943) (lf 123157382692916) (lf 110512261111943) (lf 110512261111943)) (lf 3959857203) (lf 14966972559) (lf 958547)) (node (node (lf 954862087519248516) (lf 15772418144) (lf 954862087519248516) (lf 954862087519248516)) (lf 16845856923) (lf 9076798002144061571270) (lf 563017031415988284)) (node (lf 1351843) (lf 864796144299327662) (lf 9298167940976811278492) (lf 3162411)) (node (lf 1925295) (lf 118210990497927) (lf 1892455) (lf 92369446043676))))) (node (node (node (node (node (lf 155655) (lf 109961632350236) (lf 155655) (lf 155655)) (lf 3288703013) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 756683911430455428) (lf 138550545711156) (lf 756683911430455428) (lf 756683911430455428)) (lf 12550840499) (lf 62128917192783) (lf 1007699)) (node (node (lf 188423) (lf 15772450916) (lf 188423) (lf 188423)) (lf 68723839311931) (lf 9076798001593970114710) (lf 141304224653533)) (node (lf 29140078370853) (lf 4362584124) (lf 6510338139) (lf 3326251))) (node (node (node (lf 2483200005) (lf 12886237248) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 972891882211803272) (lf 7584129065)) (node (node (lf 7674638256168252850316) (lf 117660629778496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103915996881045) (lf 123709085556881) (lf 1024117)) (node (lf 1476558856) (lf 95509714816837451367415836) (lf 14832853203) (lf 141304358756543)) (node (lf 6641602578041397330052) (lf 7121298999747529801888) (lf 123710025162959) (lf 3162443))) (node (node (node (lf 4764803079) (lf 1925283) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 7315497029) (lf 68726792429645)) (node (node (lf 14161240211) (lf 17047249022) (lf 14161240211) (lf 14161240211)) (lf 100617327796375) (lf 8043744303020015894674) (lf 8523800663)) (node (lf 1286173) (lf 139100905906333) (lf 53332555767837) (lf 141304157438144)) (node (lf 127005875314855) (lf 55531042021381) (lf 123710025179297) (lf 3309933))) (node (node (node (lf 1140924423) (lf 126455112319016) (lf 1140924423) (lf 1140924423)) (lf 91882494582086001678942224) (lf 7449747535) (lf 140203773452495)) (node (node (lf 99516339626131) (lf 138552693194836) (lf 99516339626131) (lf 99516339626131)) (lf 105565532881064) (lf 65427317907527) (lf 8523833403)) (node (lf 106113677893777) (lf 4228309039) (lf 123709890928845) (lf 3326235)) (node (lf 828755251310133384) (lf 1630279) (lf 6778560549) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 125354795368476) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 44535120453641) (lf 1108012517094375590)) (node (node (lf 95118293082253) (lf 109963377180726) (lf 95118293082253) (lf 95118293082253)) (lf 12550824083) (lf 53331750395921) (lf 4501537042519412064306)) (node (node (lf 5838659591) (lf 15772467302) (lf 5838659591) (lf 5838659591)) (lf 35738221977645) (lf 123709622493385) (lf 1153060609606910140)) (node (lf 55528894275589) (lf 106115691421857) (lf 69825498701903) (lf 3244349))) (node (node (node (lf 10000343173) (lf 13423108168) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 1695949) (lf 925769)) (node (node (lf 1543675923) (lf 15772155968) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 1728595) (lf 8389566565)) (node (lf 163848) (lf 103916399665309) (lf 16846151899) (lf 9445881521099734106302)) (node (lf 1368103) (lf 9445602264933327044768) (lf 140202699579599) (lf 3293515))) (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 14832771277) (lf 130307497500845)) (node (node (lf 3556941843) (lf 125357748158536) (lf 3556941843) (lf 3556941843)) (lf 9076653869361651925158) (lf 522468140014780436) (lf 7986667575)) (node (lf 121506840682645) (lf 35738356244535) (lf 68725718556749) (lf 3227907)) (node (lf 6715398561535624495238) (lf 125907840344261) (lf 141302345441489) (lf 3285391))) (node (node (node (lf 2751537157) (lf 139649252048936) (lf 2751537157) (lf 2751537157)) (lf 97318390276241) (lf 14027448519) (lf 1144045712696983758)) (node (node (lf 117108525670533) (lf 126458199326806) (lf 117108525670533) (lf 117108525670533)) (lf 12819341499) (lf 531476438915366934) (lf 17114816731)) (node (lf 105563922071696) (lf 106115691405495) (lf 123709890863261) (lf 3309861)) (node (lf 483373) (lf 56630687948871) (lf 130307497681061) (lf 125353990062096)))) (node (node (node (node (lf 1597575) (lf 139648446742556) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 119310502125765) (lf 843877)) (node (node (lf 9961593105863934074886) (lf 125356540198966) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 522450545680990244) (lf 62128917192721) (lf 2023603)) (node (node (lf 5838921751) (lf 1925232) (lf 5838921751) (lf 5838921751)) (lf 68723839311917) (lf 123159866671304) (lf 2089087)) (node (lf 125905692598437) (lf 106115691323553) (lf 6376087639) (lf 3178821))) (node (node (node (lf 13221601413) (lf 14362632278) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 1794255) (lf 1941739)) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (lf 531458844581576742) (lf 6107619411) (lf 7852564533)) (node (lf 102814874558611) (lf 106115557138589) (lf 1810525) (lf 9408965512754617893054)) (node (lf 30239724199943) (lf 1728707) (lf 1843297) (lf 3293521))) (node (node (node (lf 13355786375) (lf 100066832859176) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 3557007381) (lf 138551887888456) (lf 3557007381) (lf 3557007381)) (lf 9076653868811560468630) (lf 117112149942421) (lf 16577781975)) (node (lf 8117414155484147122316) (lf 4362592311) (lf 105181121531399715726917660) (lf 3326211)) (node (lf 2751782949) (lf 125907571875973) (lf 9445746397716005126304) (lf 3187075))) (node (node (node (lf 4899282953) (lf 109963242962996) (lf 4899282953) (lf 4899282953)) (lf 864788446912544912) (lf 16040714439) (lf 62129856946257)) (node (node (lf 954848892909928580) (lf 139652339056726) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819325083) (lf 122610110881943) (lf 2072701)) (node (lf 319523) (lf 140200686117039) (lf 139103053717661) (lf 3227943)) (node (lf 1532077) (lf 127007486189767) (lf 125909249589412) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 12080930868) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 7969930299079227113608) (lf 843849)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (lf 99517816152213) (lf 114912858284177) (lf 1859795)) (node (node (lf 100065692762246) (lf 139654889193596) (lf 100065692762246) (lf 100065692762246)) (lf 68723570810909) (lf 8255152219) (lf 572024230268092478)) (node (lf 99517413499013) (lf 106115557105825) (lf 8523604055) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 15302156388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 5436448837) (lf 1941613)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 105015777091751) (lf 14295916691) (lf 974951)) (node (lf 102265051635858) (lf 139101174472861) (lf 68725718605909) (lf 141304224555201)) (node (lf 100617059377319) (lf 55531042054213) (lf 6510313552) (lf 3342685))) (node (node (node (lf 13355901063) (lf 116559507521576) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 8707854109071898083468) (lf 69826572574767)) (node (node (lf 5704687637) (lf 125358553464916) (lf 5704687637) (lf 5704687637)) (lf 106115288703145) (lf 972894631594852500) (lf 8523849851)) (node (lf 34086605471758) (lf 8523358271) (lf 123709890977949) (lf 3293449)) (node (lf 101716168319113) (lf 125908377182341) (lf 15504023779) (lf 92368640737296))) (node (node (node (lf 92918464454789) (lf 125356405981236) (lf 92918464454789) (lf 92918464454789)) (lf 3557187603) (lf 16040714383) (lf 958515)) (node (node (lf 1237015) (lf 15033303136) (lf 1237015) (lf 1237015)) (lf 9224227824150620029082) (lf 8191327264458147414166) (lf 563017030879117372)) (node (lf 1368227) (lf 1144019871287689390) (lf 9298154428528259072156) (lf 3195179)) (node (lf 1532067) (lf 127007083520135) (lf 7449927751) (lf 98966515908636))))) (node (node (node (node (node (lf 1161947396767268868) (lf 116558702215196) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 4094042157) (lf 8486430125394151096454) (lf 1108016365720846534)) (node (node (lf 900799099506311300) (lf 139650057355316) (lf 900799099506311300) (lf 900799099506311300)) (lf 12148170899) (lf 53331750412305) (lf 1007667)) (node (node (lf 450583) (lf 15301738596) (lf 450583) (lf 450583)) (lf 33539064504349) (lf 123709622509781) (lf 141304224653501)) (node (lf 29139809902597) (lf 4362584112) (lf 53332690001999) (lf 3178801))) (node (node (node (lf 4630683653) (lf 1597475) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 745549) (lf 827465)) (node (node (lf 7674638256168252850312) (lf 123158187999296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846777897163571364) (lf 123709085524113) (lf 958565)) (node (lf 180244) (lf 106115557187765) (lf 16846135515) (lf 140204578824383)) (node (lf 8412526040113757855906) (lf 9445602264933595545776) (lf 140202833862871) (lf 3195211))) (node (node (node (lf 4764852231) (lf 917539) (lf 4764852231) (lf 4764852231)) (lf 16040452263) (lf 7315628109) (lf 13429734148748914294828)) (node (node (lf 7748434236364146507923) (lf 116561655005256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015642742935) (lf 1744981) (lf 8523800631)) (node (lf 414364153013288980) (lf 7084401006900703232156) (lf 68725987057741) (lf 3162371)) (node (lf 127004935774343) (lf 11953940561512800755716) (lf 141302345490593) (lf 3342701))) (node (node (node (lf 2751537159) (lf 15771959336) (lf 2751537159) (lf 2751537159)) (lf 106114751783081) (lf 6375989319) (lf 140203773452463)) (node (node (lf 117108525670547) (lf 139652204838996) (lf 117108525670547) (lf 117108525670547)) (lf 1531963) (lf 52232641372183) (lf 17114833147)) (node (lf 123705863938193) (lf 69823216672815) (lf 139103322218709) (lf 3178789)) (node (lf 828759099802173576) (lf 47834058006599) (lf 59930162274341) (lf 109960827043856)))) (node (node (node (node (lf 1597573) (lf 126454307012636) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 4899528713) (lf 1108016365720617126)) (node (node (lf 112710479126669) (lf 116560447045686) (lf 112710479126669) (lf 112710479126669)) (lf 6863008549520194945170) (lf 62127843418129) (lf 2056439)) (node (node (lf 5838921751) (lf 15435956326) (lf 5838921751) (lf 5838921751)) (lf 35738221977629) (lf 123159866687700) (lf 1153060609606779068)) (node (lf 88255274378863047984037892) (lf 141300197744829) (lf 6510338127) (lf 3277117))) (node (node (node (lf 11074084997) (lf 14227767331) (lf 11074084997) (lf 11074084997)) (lf 3154436111) (lf 1679555) (lf 925737)) (node (node (lf 3422724115) (lf 12885819456) (lf 3422724115) (lf 3422724115)) (lf 846777897163456660) (lf 5839167571) (lf 8389566549)) (node (lf 1269787) (lf 139100906021045) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 30239724216359) (lf 9445602263833815416992) (lf 1008928926708973774) (lf 3342667))) (node (node (node (lf 9597689991) (lf 17046683683) (lf 9597689991) (lf 9597689991)) (lf 8781505959783715618958) (lf 15906513101) (lf 139104127393965)) (node (node (lf 5704425491) (lf 126457259802696) (lf 5704425491) (lf 5704425491)) (lf 9076653869361651925142) (lf 522464291522641940) (lf 17114783975)) (node (lf 6936696433977169445004) (lf 4362592315) (lf 68725718556701) (lf 3252619)) (node (lf 8486285992611741450374) (lf 112713432342661) (lf 9445746397716005191888) (lf 3309935))) (node (node (node (lf 4899020805) (lf 100067638165556) (lf 4899020805) (lf 4899020805)) (lf 106114751766673) (lf 14966989007) (lf 1076488969238724782)) (node (node (lf 117110136348821) (lf 15772336214) (lf 117110136348821) (lf 117110136348821)) (lf 12685107379) (lf 531472590289027094) (lf 17114816699)) (node (lf 123156108116112) (lf 140200686117051) (lf 139103322218653) (lf 3326245)) (node (lf 1342104577880981538) (lf 56630687883271) (lf 130307497435301) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 11274616867) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 110514274869385) (lf 925799)) (node (node (lf 113259362508934) (lf 126456051843126) (lf 113259362508934) (lf 113259362508934)) (lf 522450545680990228) (lf 101553310987325458780586000) (lf 2056419)) (node (node (lf 47832446984199) (lf 17047576702) (lf 47832446984199) (lf 47832446984199)) (lf 68723839311901) (lf 1794139) (lf 572024230805094494)) (node (lf 99517145063557) (lf 141300197744817) (lf 8523604059) (lf 3227973))) (node (node (node (lf 11074183301) (lf 15033172003) (lf 11074183301) (lf 11074183301)) (lf 7449468943) (lf 1794243) (lf 1958123)) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (lf 531458844581576726) (lf 5839151123) (lf 7852433461)) (node (lf 120407060603027) (lf 139101174472885) (lf 53332555817045) (lf 141304359002337)) (node (lf 56628540203047) (lf 1859779) (lf 53332622934096) (lf 3178845))) (node (node (node (lf 10134610055) (lf 105564391079976) (lf 10134610055) (lf 10134610055)) (lf 62126769446959) (lf 13758931085) (lf 1957999)) (node (node (lf 5704491029) (lf 139651399532616) (lf 5704491029) (lf 5704491029)) (lf 106115288719541) (lf 121510330671253) (lf 16577781943)) (node (lf 8117414157133615890572) (lf 69823350956087) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 26940786663433) (lf 125908377247941) (lf 9445746397715736690848) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 116560312827956) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466419) (lf 13893165199) (lf 7584194641)) (node (node (lf 954862087519248530) (lf 125359358771296) (lf 954862087519248530) (lf 954862087519248530)) (lf 16845889723) (lf 119311441649815) (lf 563017031416119388)) (node (lf 417827) (lf 140200551866551) (lf 139103053652125) (lf 3309863)) (node (lf 1433763) (lf 113812943986823) (lf 1062975421309026468) (lf 10469269532)))) (node (node (node (node (lf 1409359877) (lf 12214255651) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 936859236700815496) (lf 843817)) (node (node (lf 44533509398537) (lf 13087801408) (lf 44533509398537) (lf 44533509398537)) (lf 103916265447589) (lf 123709085573265) (lf 1859763)) (node (lf 117657878806662) (lf 68723570745373) (lf 6376087635) (lf 572022031244836926)) (node (lf 125906229502117) (lf 141300197728433) (lf 8523604047) (lf 3227975))) (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 11879702671) (lf 6241787981) (lf 68727060930661)) (node (node (lf 12013723795) (lf 15436636262) (lf 12013723795) (lf 12013723795)) (lf 105015777091735) (lf 14698602707) (lf 974935)) (node (lf 119857237680274) (lf 103915996946589) (lf 68725718605853) (lf 141304291885280)) (node (lf 96218610196615) (lf 46734143692805) (lf 123710025212113) (lf 3318163))) (node (node (node (lf 13356032135) (lf 117659019165736) (lf 13356032135) (lf 13356032135)) (lf 35737416572945) (lf 1695823) (lf 69826438291535)) (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (lf 105565532897460) (lf 990909030104334484) (lf 8389615707)) (node (lf 51678791516174) (lf 4228341815) (lf 139103053766869) (lf 3244303)) (node (lf 6789194545579406164104) (lf 7822338331541218279556) (lf 8634112179769926238370) (lf 98965710602256))) (node (node (node (lf 110510650499205) (lf 126455917625396) (lf 110510650499205) (lf 110510650499205)) (lf 3959873587) (lf 8781650092566125265038) (lf 1007735)) (node (node (lf 188435) (lf 138553498501216) (lf 188435) (lf 188435)) (lf 1548349) (lf 9076798002144061571222) (lf 563013732344234044)) (node (lf 1466531) (lf 1144019321196298414) (lf 1826911) (lf 3244331)) (node (lf 1925307) (lf 127008023109831) (lf 7449927719) (lf 100066027552796))))) (node (node (node (node (node (lf 1106053) (lf 117658213859356) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 1646665) (lf 1108016365720846502)) (node (node (lf 42333143965709) (lf 105565330604086) (lf 42333143965709) (lf 42333143965709)) (lf 12550856883) (lf 53331750395977) (lf 811059)) (node (node (lf 712727) (lf 138553766936676) (lf 712727) (lf 712727)) (lf 68723570860085) (lf 119311441764553) (lf 139104127525053)) (node (lf 55528894308389) (lf 4362567728) (lf 69825498701911) (lf 3211569))) (node (node (node (lf 4630814725) (lf 1597603) (lf 4630814725) (lf 4630814725)) (lf 3288719375) (lf 745551) (lf 827433)) (node (node (lf 7674638256168252833928) (lf 125357211287616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846777897163571348) (lf 1008921229322191048) (lf 958549)) (node (lf 1476558856) (lf 106115557187741) (lf 14832853147) (lf 140203773386943)) (node (lf 8412490009117514285188) (lf 9445602264933595545760) (lf 140202833862863) (lf 3244363))) (node (node (node (lf 2617434119) (lf 1335408) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 3984911095072614285324) (lf 139104127590605)) (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (lf 135801968320663) (lf 51132995510293) (lf 7986798679)) (node (lf 88521223397525) (lf 9298023808194401632412) (lf 53332555702301) (lf 3187075)) (node (lf 127005875364007) (lf 11953940565910847266820) (lf 123709890961617) (lf 3211631))) (node (node (node (lf 4899020807) (lf 11275206696) (lf 4899020807) (lf 4899020807)) (lf 106114751783057) (lf 7449731143) (lf 131407143362735)) (node (node (lf 117110136283283) (lf 123159664394326) (lf 117110136283283) (lf 117110136283283)) (lf 4228358203) (lf 531476438915366982) (lf 16980599003)) (node (lf 123708011454621) (lf 8523341879) (lf 123709890928797) (lf 3195173)) (node (lf 828759099802157192) (lf 56630687899719) (lf 4280131069392286416932) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 10469900316) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 4899512329) (lf 9076870067985174806694)) (node (node (lf 112710479093893) (lf 117659958689846) (lf 112710479093893) (lf 112710479093893)) (lf 1482805) (lf 62128917192777) (lf 2023651)) (node (node (lf 47832446984211) (lf 138553901154406) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311925) (lf 119311374647496) (lf 1139548160517701820)) (node (lf 99517413531813) (lf 106115691389089) (lf 8523620447) (lf 3309885))) (node (node (node (lf 13221568645) (lf 14228414548) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 1794253) (lf 7583899689)) (node (node (lf 5570207763) (lf 138551351017536) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 6107603027) (lf 8389566517)) (node (lf 6107144219) (lf 139100906021021) (lf 14698569883) (lf 9445881521099197104318)) (node (lf 30239321546759) (lf 1614019) (lf 1144037465621479630) (lf 3211601))) (node (node (node (lf 10134560903) (lf 17046986878) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 14027432077) (lf 1135037413930598572)) (node (node (lf 46732801122323) (lf 15772221512) (lf 46732801122323) (lf 46732801122323)) (lf 9076626847213796245654) (lf 522468140014665748) (lf 17114783959)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 68725718491165) (lf 3260675)) (node (lf 1384489) (lf 125908377215173) (lf 8302034753247350751392) (lf 3342703))) (node (node (node (lf 2751602697) (lf 105565196386356) (lf 2751602697) (lf 2751602697)) (lf 106114751733905) (lf 16040730831) (lf 1144045712696787118)) (node (node (lf 117110136283269) (lf 14362214486) (lf 117110136283269) (lf 117110136283269)) (lf 12685107355) (lf 531476438915268630) (lf 16846119099)) (node (lf 1335331) (lf 106115691372719) (lf 139103053717709) (lf 3162407)) (node (lf 1433773) (lf 12027736546106405347334) (lf 129757741859012) (lf 9664593936)))) (node (node (node (node (lf 1597587) (lf 11275624488) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 119310502109321) (lf 7584145481)) (node (node (lf 113261375783055) (lf 12214730806) (lf 113261375783055) (lf 113261375783055)) (lf 522446697188851732) (lf 101553901283135817486237712) (lf 2056403)) (node (node (lf 118209782145171) (lf 16912449648) (lf 118209782145171) (lf 118209782145171)) (lf 33538661785629) (lf 6376104027) (lf 572024230805094462)) (node (lf 125906229469349) (lf 106115557171361) (lf 69825364418639) (lf 3293509))) (node (node (node (lf 13221666949) (lf 15033720928) (lf 13221666949) (lf 13221666949)) (lf 4058562945784431820814) (lf 1053962173398220994) (lf 1925347)) (node (node (lf 12013707411) (lf 14362894422) (lf 12013707411) (lf 12013707411)) (lf 531454995955236886) (lf 14430150867) (lf 2023543)) (node (lf 120409073885339) (lf 106115557073053) (lf 68725987057755) (lf 141304359002305)) (node (lf 56628540137479) (lf 1613893) (lf 6510329948) (lf 3277149))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (lf 35737416605737) (lf 15906611405) (lf 69826572574823)) (node (node (lf 3556941829) (lf 117661971955796) (lf 3556941829) (lf 3556941829)) (lf 101717107974313) (lf 990910679573217476) (lf 16577650871)) (node (lf 4228079639) (lf 4362592303) (lf 123709890978005) (lf 3178761)) (node (lf 97318121824421) (lf 117111747289221) (lf 9445746396616225063072) (lf 85771570872336))) (node (node (node (lf 110510650499207) (lf 117659824472116) (lf 110510650499207) (lf 110510650499207)) (lf 3691421747) (lf 16040845519) (lf 1007733)) (node (node (lf 954862087049461892) (lf 126458870415456) (lf 954862087049461892) (lf 954862087049461892)) (lf 12550824091) (lf 118211661586583) (lf 563017031416119356)) (node (lf 811043) (lf 140200551833775) (lf 8265136760400524181660) (lf 3326247)) (node (lf 1532079) (lf 127008023060679) (lf 129757741613220) (lf 10940022812)))) (node (node (node (node (lf 2483101701) (lf 12215148598) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 972888033719779464) (lf 925797)) (node (node (lf 6493974569610265067656) (lf 109964048269376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103916265447573) (lf 123709085556937) (lf 1728691)) (node (lf 1543675913) (lf 95507501207548606221221916) (lf 4501428942933745877018) (lf 141304358887647)) (node (lf 125905692565637) (lf 141300197695665) (lf 123710025195735) (lf 3293511))) (node (node (node (lf 1543577607) (lf 15436374118) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 7315529805) (lf 68727060930637)) (node (node (lf 14161207443) (lf 1597552) (lf 14161207443) (lf 14161207443)) (lf 101717107859607) (lf 14430134419) (lf 974903)) (node (lf 119859250954395) (lf 139100905971885) (lf 53332555767885) (lf 141304291885248)) (node (lf 127005338443943) (lf 55531042086981) (lf 123710025212065) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 123156577386536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446953) (lf 5436465223) (lf 69826438291503)) (node (node (lf 46732801122309) (lf 15772319828) (lf 46732801122309) (lf 46732801122309)) (lf 101717040857256) (lf 990910679573102740) (lf 8389615675)) (node (lf 51681207468054) (lf 69823216705591) (lf 121510733455517) (lf 3326223)) (node (lf 828759099802173604) (lf 8412634141899923931268) (lf 1876069) (lf 100065222246416))) (node (node (node (lf 110512261111941) (lf 15772057652) (lf 110512261111941) (lf 110512261111941)) (lf 3691405331) (lf 1712209) (lf 974931)) (node (node (lf 3691175955) (lf 139653010145376) (lf 3691175955) (lf 3691175955)) (lf 35738222026805) (lf 9076770979996205891734) (lf 139105067180253)) (node (lf 1859747) (lf 1581121) (lf 53332690034775) (lf 3260715)) (node (lf 1053944579064430754) (lf 127007486173319) (lf 6912794663) (lf 105563585773596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x139a48ec3530705 0x1614273491f87ce 0x185444b492187d6 0x1a4c1684923912a) (w 0x36c09242c98592 0x66c19e82ac85a3 0xa04166419b81d2 0x3a40ca82ac924b)) (q (w 0x24a636d8718924f 0x13aa495c6c506ce 0x85c0a6492d895a 0x1a0c264492f842a) (w 0xdcc0ff49318dea 0x1a0c38c436d86da 0x1ce42eb49338cfe 0x13bc33f84e8926b))) (q (q (w 0x13be22a809089d3 0xa5249bc58909d1 0x9dc35a893981b6 0x1b3c2d584f89277) (w 0x24fe2c7892a927b 0x2506349869d0c0d 0x19424a1c10d0249 0x114c1558197031e)) (q (w 0x1ca24a2c69f09a6 0x4ea4a3c6910d2e 0x5024a4c147016a 0x252e0a7815505de) (w 0x1c644a6c6850569 0x1a0434484ea929f 0x1c2434b84d892a3 0x255613b82b492a7)))) (q (q (q (w 0x1b9438449578226 0x256e25684ca92b3 0xa9a4aec6db0df1 0x13b20edc2ab03b6) (w 0x12b44afc6cb0226 0x13ec348850092c3 0x14062d183f109f7 0x3bc4b1c3d109b5)) (q (w 0x259e069829492cb 0x1c3249bc107126d 0x1e924b4c6e50e6e 0x1b94386496b8faa) (w 0x25be19a896892db 0xfdc36981c30c15 0x227c454888712e3 0x182a4b9c8a310aa))) (q (q (w 0xfdc27f497587ee 0x25e636d871492ef 0x1c524bdc277052d 0x25fe273897d8d06) (w 0x150c267c6a7099d 0x260e1e484d69303 0x7fa4c2c6e50e15 0x5e40c781971206)) (q (w 0x26261fc84fa930f 0x26224c5c3550e31 0x1cd44b649898b4a 0x263e30988f4931b) (w 0x7fa4c8c6b90e2d 0x1a4c1534993831e 0x265e13481fe932b 0x744ccc6a912f5))))) (q (q (q (q (w 0x8b4159499b803e 0xf2426f422d8462 0x26761a483848463 0xa4614c867b0521) (w 0x1eaa14cc6b90e31 0x7b421487810f7a 0x267e0e082ce8cf7 0x39c4d0c285054d)) (q (w 0x26961fc80189347 0x1e0a4d3c3350e19 0x13623c1c1ed0eaa 0x1b4416649a9896e) (w 0x26b625684cc9357 0xcd40c7836d0749 0x26c614482cc935f 0x7fa4d9c3410e19))) (q (q (w 0x15cc26c49b58dd2 0x26e610781fe936f 0xf242b880e509bd 0x26f61aa83849377) (w 0x18324dfc2890031 0xa9a4e0c1c30daa 0x6ec16449c38682 0xdd61ba81fe938b)) (q (w 0x1c324d2c3b11349 0x5ec0f145c58b8a 0x1a9c4d649c782f2 0x272e37087189393) (w 0x2736348869f059d 0x13324e7c6e70a61 0x1e040f649d18d12 0x274e2b2898c8f03)))) (q (q (q (w 0x17424eac6570e39 0x7140f249d78a4e 0xfec4df82ce93b3 0x14c24dfc1c30daa) (w 0x79a4edc4c1026a 0x13aa4eec269031e 0x1b5c16749df9266 0x5ec0be881f13c3)) (q (w 0x270e14089c293c7 0x27961fe83f3118d 0x1a824f3c63d0df9 0x15c411849e98a4a) (w 0x27b6030842293d7 0x27be36283550565 0x17ca4f8c261070d 0x1bbc35049f3879e))) (q (q (w 0x10a44b587c68ddf 0xd6c1c247c78cc2 0x27d6372872892d7 0x1df44fbc7d10e95) (w 0x86432949f9800a 0x79a4fdc5ef0be6 0x27f632982130432 0x27fe196833f03fd)) (q (w 0x10a400289f70f4d 0x264e4c982a893ef 0x1e9a500c2770525 0x161c2734a038fa2) (w 0x191c2f74a058d86 0x282632385f0940f 0x282e14586e90d41 0x1b14506c2770565)))))) (q (q (q (q (q (w 0xcbc1a181fe941f 0x1d4e3aa87528687 0x1a823aac2850189 0xedc2f74a11850e) (w 0x285603e84229427 0x270a4d0c0e31341 0xa1c0ff4a1781c6 0x286e07489c29433)) (q (w 0x283a50ec6db0de9 0x1b9c3504a0f86aa 0x224c31e8896943f 0x288e24785ba9443) (w 0x7fa4abc6cb12ad 0xc3c1c34a258dda 0x28a61278386944f 0x1322515c4930b71))) (q (q (w 0x3543fd4a2d8776 0x28c623f85ba945f 0x12519c6830995 0x1be23a5c74d0e96) (w 0x8e41d2474d8d5a 0x1a242654a358482 0x8e41d44a37852e 0x1bc0944a398482)) (q (w 0x28f6187874c9477 0x49251fc7830f9d 0x110c37a4a4181f6 0x71c50c82cc9487) (w 0x31c2674a4582f6 0x292614082a4948f 0x7fa525c2f50d41 0x36c4bd4a4d837e)))) (q (q (q (w 0x27e64fc81ec92f7 0x36c527c6850529 0x21544288a3d061e 0xc3c5274a518d5a) (w 0x36c51ec6ad147a 0x294e14586a0949f 0x1bd23bec77d03d9 0x222a52ac4cb0d06)) (q (w 0x10a252bc8590386 0xc940ff47a78f4e 0xcf419581fe94b3 0x1a6417889928657) (w 0x1a0c37c49938c72 0x4aa52ec4c914b7 0x192c2f84a5f80c2 0x298e25f8a0a94c3))) (q (q (w 0x200a532c9d1052d 0x3544074a6781aa 0x29ae10a82a694d3 0x29b635a80db052d) (w 0x28ba537c10505a1 0x3041464a2f81b6 0x123c24987e494e3 0x29d613a82aa94e7)) (q (w 0x29de03980710fb5 0x133253cc6490be1 0x41415c4a7b876e 0x1a1438c4a7d8d8a) (w 0x2a0629f84c894ff 0x1d163a387450009 0x132a3a3c36714f9 0x2fc3504a7d8a86))))) (q (q (q (q (w 0x2a162a185b69507 0x29b2512c6391449 0x1a82543c17102ea 0x15f42db4a898982) (w 0x2a361db84c89517 0x492547c1090251 0xd4c15c4a91818e 0x1b943954a938d96)) (q (w 0x2a5e0868896952b 0xac615c86810561 0x150c3fe42b98692 0x19841a78a3e9533) (w 0x28fe38a87190466 0xada54dc06d0255 0x1840944a9d84ee 0x31c29984d8953f))) (q (q (w 0x2a8e34482b69543 0xf6c2f94aa589da 0x1aac31e86f4954f 0x2aae06b812a9553) (w 0x2ab614a86850df1 0x2abe07d82750599 0x21aa558c3db09bd 0x1a82559c85d0b0e)) (q (w 0x215255ac4bb0512 0x256a55bc8870386 0x2ae606e86b50a86 0xa524c5c6c51315) (w 0xd4c5064abb81ba 0x2afe06384ca957b 0xbe617c82f70d41 0x2b0632083190ded)))) (q (q (q (w 0xd1a52cc33114b1 0x1aac4f34ac3842a 0x17cc22985f093cf 0x2b1e25b84da958b) (w 0x1c62564c315070d 0x1d32565c59b06b6 0x2623a6c31b0a9a 0x166c27442438486)) (q (w 0x99c52c4acd87ce 0x1ff2567c3ab074e 0x2cc0794ad181aa 0xeb4136836c95a7) (w 0x83c1524ad5874e 0x2b5e109870b0d32 0x132a56cc6570e29 0x1c08e4adb8a9a))) (q (q (w 0x19940ff4add8012 0x8fc108827095bf 0x13e2570c3ab074e 0x167c27c4ae38b46) (w 0x12fc27f4ae5897a 0x2ba636b811715cf 0x1b5c1b885a50e59 0x140c2e184fe95d7)) (q (w 0xc9c19b81fe95db 0x2bc61db85f495df 0xa92579c6b10999 0x2bd60f98283034e) (w 0x2bde02d805d059d 0x19ba57cc57b0b99 0x197c33d4afb88e6 0x176c3034afd8cba))))))) (q (q (q (q (q (q (w 0x2c062cd892a95ff 0xeac1d6836f15dd 0x2c1624f85d69607 0x156c2e84b078ad2) (w 0xf8c3074b098b3e 0x166c48d4b0b8caa 0xbac5614b0d91e2 0xeaa561c2a9054e)) (q (w 0x1a6415342398472 0x2c460e382ca961f 0x3ca4aec6a312b9 0x1cec38685650ada) (w 0x7fa589c007001e 0x1ae44944b1586d6 0xb2a58cc59b162f 0x13f258dc6d106e2))) (q (q (w 0x19543024b1d8b92 0x2bae39c8aea963f 0x132a590c0830841 0x2c8e2a684ad0d46) (w 0x2c96318861d1199 0x90416280590395 0x275635c89d4964f 0x182a4dcc23b1371)) (q (w 0xa0c4dc4b2980a6 0x2cae1d682a7055a 0x24b2596c6a715b5 0x2cc62cd8b2f8d7a) (w 0x182a599c69d0549 0x1a741544b358d9a 0x2ce622685d6966f 0x13ea3a9c7530009)))) (q (q (q (w 0x1b4c3054b3b8b4a 0x8e41654b3d8bb6 0x189c482423986de 0x1b0c5654b3f8c5a) (w 0xdee175837a9683 0xaa21bac37706e9 0x9141654b438342 0x1b941bb872b168b)) (q (w 0x9041674b478da2 0x7fc120c281124a 0x2c425a4c68d0dd2 0x1b544924b118daa) (w 0x2d361f184e69697 0xdee492824106f5 0x2c5a5a7c3fb0841 0xaa25a8c57d0692))) (q (q (w 0xdd44924a6b94d6 0x1b0c36d8aca96a7 0xa041bd82a69597 0x2d4e3688b5286f7) (w 0x2d561b886d11249 0x2d1e1408b4713fd 0xaa426d83cf034d 0x2d662b284d896af)) (q (w 0x7fa5adc23f1449 0x2c7a5aec3390652 0x8fc54a4b1f87c6 0x1a643954b5f96ba) (w 0x2d8e1f1841a96c3 0x2d9646983151005 0x1b6415a83490e59 0x280c3ca4b678d0a))))) (q (q (q (q (w 0x18fc501c3c50852 0x18b44684b698c7a 0x1a542fa4b6b8c62 0x18cc3854b6d8e12) (w 0xe9c1538b2b0d32 0x1a343984b2b866a 0x2b6c48b472f8e5e 0xcc2774731901e)) (q (w 0x15e02b824289df 0xa32121c17b164d 0x18e4378428d82fa 0x19ae31a866a8c73) (w 0x1012336c6350cd9 0xed42ee44058762 0x100e1d884028bbb 0xf82261c3b30985))) (q (q (w 0xebc1ee43e1875e 0xf7e1d783de87bb 0x72a280c5090a01 0x5ec0e641cb82f6) (w 0x19be31a866e839b 0x194a328c6330ca1 0x18cc32746538c66 0x69e0bc81a68c9f)) (q (w 0x6a20d1c1790345 0x5e40d241a982f2 0xbde17b8a70834b 0x26e2378c2d516a9) (w 0x18d457d49b982f2 0x6e60b981b894e3 0x26220c6c1710319 0x1e44ec49898a12)))) (q (q (q (w 0x277616d89dc93b3 0x247a4bdc6b512f5 0x1b1c490491f8d8e 0x2b360838acc9243) (w 0x2b5a549c1131525 0x1b545224ad7867e 0x27f631989fc948b 0x251257ac1fb15e9)) (q (w 0xec44df49458c66 0x2bee3628718937f 0x2d7a593c5490b6d 0x19f45b3439d873a) (w 0x26be0bc89ae96ab 0x123a8c7510009 0x1d3c00247498e92 0x1d3e3bc81ec800b))) (q (q (w 0x7b23bcc77b03d9 0x1e8c21441ed8efe 0x1dfe3d284288ef7 0x10a23d1c7a90851) (w 0x1eb421447a58f56 0x17663df85d88853 0x1d3a3b7c7d30edd 0x1f4c3bd474f8fa6)) (q (w 0x1d9e3ea87668ef7 0x1de23a4c7d50e91 0x1f543bf47798faa 0x1da63e887688eff) (w 0x1e523b9c7d10ee5 0x1f443ce47958fa2 0x163e580048f3b 0x1e8a0f6c7cb03d9)))))) (q (q (q (q (q (w 0x1ef43ad47a38f96 0x1e5e3de87968eb7 0x1eca3cfc7bd0f3d 0x1ef43dc47a98f7a) (w 0x1d463de87508f57 0x1d7a3d2c7bd0f49 0x1e443b6475f8f22 0x1d8e3c887628edb)) (q (w 0x623bbc7910eed 0xecc00c44318862 0xebe1d780188767 0x623c8c8250031) (w 0xed400c43b18762 0x10b62168018876b 0x6221ac4350031 0x22ec00c47ad90ae))) (q (q (w 0x1ee645980188f67 0x623dec8b50031 0x230400c47bf913a 0x1f4646180188f97) (w 0x623e9c8bf0031 0x222400c47d5916e 0x215e45e8018904b 0x62444c8b90031)) (q (w 0x1f8c00c487190e2 0x6640080188fc7 0x10da00bc017086d 0x3421b4801904e) (w 0x4e0098436801b 0x177221bc8431001 0x5f417b45dd82fe 0x1e460b7879085ef)))) (q (q (q (w 0x17621dac17f0769 0x205c3d645d982ee 0x1ece41d87b28f5b 0x1ef23dcc82b0f71) (w 0x208c3df47bd905e 0x1f2e42587ca8f7f 0x1f4a3e8c84f0fa1 0x20cc3ea47d3908e)) (q (w 0x200640f88248fab 0x2222412c83f10ad 0x206c4384827906e 0x1f663ec87e29087) (w 0xb2200cc7f70031 0xe241ce47e3948a 0xe7616d89ae8713 0xeca42bc35312ad))) (q (q (w 0x136426f84bb07a2 0x9e44fc48718aca 0xa540c2888984f6 0x44c15a489d8522) (w 0x1b5430548b386a6 0x4a45bc1c3116b 0x1c3245cc5a10b4e 0x22f632888bb8436)) (q (w 0x137c45fc4530d2e 0x23062b2895309b2 0x6a2139c23b04e5 0x7144ec81e3041e) (w 0x26be1b389569187 0x1bb45358347054d 0x9dc14a49f98d32 0x65c14282a8948b))))) (q (q (q (q (w 0x2d9e1ba89aa96bf 0x236a5b7c35b0705 0x1d2a5b8c6a70d4a 0x13ac27484b507d2) (w 0x16642c987a496e7 0x220432b887c96eb 0x225c13b88b296ef 0x9841c24b799102)) (q (w 0x2df60ca82a896f7 0x187c43d4b7f8502 0x187c48c4b819102 0x187c44b4b839212) (w 0x18ac4654b859126 0x18944454b878c3e 0x187c48b4b899126 0x187c4704b8b920e))) (q (q (w 0x187c4864b8d91b6 0xc543fd4b8f8c26 0x7041d94b91861e 0x22f43844b93939a) (w 0x2e561a9888a917b 0x2e5e26b84531179 0x2e66439862510f5 0x24725cdc3151239)) (q (w 0x70c3034b9d861a 0xe241b983aa973f 0x9b458a438996ba 0x2c561d683a704ce) (w 0x99c5d0c36f0755 0xe9a5d1cb1516ba 0xd415243898712 0x7fc57a8283174b)))) (q (q (q (w 0xeb41d38ad70476 0x12bc4fb4af59656 0x35426749f78962 0x2e9e24485ba9657) (w 0x2ea622b82190ca1 0x1a4c385870d054a 0x15f42814bab8d1a 0x2ebe4e88294975b)) (q (w 0x1c4438682131369 0x2ec6372872c936b 0x69a57ac33515e9 0xa9415380350432) (w 0x2ece388870d0d32 0x2ed6136826703fd 0x1d2a5dbc061014d 0x163c2db4bb981fe))) (q (q (w 0x2ef61a483a29777 0x4925dfc1050569 0x16044e54bc1820a 0x120c24484289397) (w 0x2f1607187bc9787 0x4aa5e3c69709fd 0x160c2db4bc981a2 0x2f36082894e9797)) (q (w 0x2edc0944bcf86ce 0x2f4e12f896a97a3 0x4925eac25f070d 0x2f660828bd781aa) (w 0xad25edc4af0995 0x2f7e07f8bdd84fe 0x2f8606680fd0249 0x2f0c5f1c5351795)))))))) (q (q (q (q (q (q (q (w 0x2f9e2c085b697cb 0x1b3c5d84be98a6a 0x2fb616a8a4897d7 0xad25f7c4570ca1) (w 0x1ba43864bf18d12 0xc8c0f6878c97e7 0x2fd629f8ba68647 0x2f9a002c0050ec1)) (q (w 0x41409447618a72 0x2fde28384f897cf 0x1c725fcc3530709 0x106a5fdc3670b1e) (w 0x115c3864bfd87ea 0x30061f8893c97ff 0x1d42601c56f1305 0x120c2dd4c058192))) (q (q (w 0x4c00b87be980f 0x2240534c09801a 0x303634282b29817 0x245400680130fa1) (w 0x304639b8bb0981f 0x1c62609c2d50599 0x1b8c2c78c1586c2 0x2ede5db812a982f)) (q (w 0x19460cc1030251 0x2ee60848bb89837 0x1f4260ec0730251 0x7540944c1f8232) (w 0x30862a085ba83ab 0x16ea3c4c789063d 0x16342dc4be597ca 0x1e22612cbc31847)))) (q (q (q (w 0x31c26c4c278ef6 0x30ae28384d89853 0xd5c1c24c2d81da 0x30c636f86f8985f) (w 0x8a438b4c338612 0x8a438e4c35844a 0x1cdc4c24c37844a 0x125c3bf87ae9873)) (q (w 0x88c6068c349877 0xfdc27c4c0d844a 0xb541534c3d8da6 0x141c27e4c3f8502) (w 0x45c3e54c41896e 0x88c1584c438232 0x81437e4c45844a 0x30c61818c30988f))) (q (q (w 0x4aa002c00501c1 0x2042070c06b01b2 0x30fa624c3350666 0x12043d34c4b866a) (w 0x313e19a8984989b 0x314616a83351491 0x1edc06680c90aa9 0x314e3d387a30e96)) (q (w 0x1c32615c4b71855 0x315e1558c558d32 0x1b8c14c4c59866a 0x1cdc4564c5b869e) (w 0x317e48b891918bb 0x1372630c3f70c09 0xbf41c14c63896e 0x1c52632c70d0692))))) (q (q (q (q (w 0x319e2c585b908c6 0x304a616c4b71859 0xe41d74c138502 0x31ae039812a98d3) (w 0x31b6181834d0705 0x89e112822702b5 0x1eca637c1c705a5 0x31c600680170026)) (q (w 0x1cb2623c207188d 0x141c4bb4c738e86 0x163c58b4c75896e 0x31e636b8c1298ef) (w 0x2f0263dc0ef0f95 0x3b426e4c7d818e 0x5e46344c7f896e 0x32060ac812498d3))) (q (q (w 0x320e07d857d09f5 0xada455c8ab1811 0x11442bc4c09820a 0x1bc5f34c8589b6) (w 0x322600b83b0990f 0x322e21d843f1261 0x10fc3d287c30c89 0x323e3e78660991b)) (q (w 0x90e39982430a05 0x13e2648c5410b6d 0x1b7437c4c939516 0x94412b8780992b) (w 0x32661ac8384992f 0x1f5264dc62711d1 0x23b400b800d0026 0x327e34a8732993b)))) (q (q (q (w 0xa140738a6b16ad 0x46427f4b5792ca 0x106a650c6d707f2 0x12bc2644ca38792) (w 0x1c7433e871a994b 0x1c76374870e8e37 0x262e15a86851315 0x329e19980ed187d)) (q (w 0x32a635586430de9 0x32ae28384b71879 0x10823afc75f0125 0x11441ef4cad87ee) (w 0x2407384d909b6 0x13e402d811a995f 0x3843a54cb189fa 0x31a2070cc1b17c2))) (q (q (w 0x16043d24c1b8026 0x16043d34cb38b16 0x5c6074cb58b16 0x195438d4915922a) (w 0x32de29985b6981f 0x16e265cc48b0b75 0x5e41524cbb8922 0x1a641544cbd82fa)) (q (w 0x52e0a580f2997f 0x3306281869b0c15 0x62661c5411131 0x3222662c0ed01de) (w 0x1f4a644c3f107f2 0x331e48980170026 0x18324c5c6c51315 0x33261fb8cab0e3e)))))) (q (q (q (q (q (w 0x2592665c0e70761 0x1b7437a4ccd896e 0x33461898386999f 0x10da662c0e71989) (w 0xed41d8817d143e 0x262e1aa898a99a7 0x182c30282450395 0x177631b85dc8397)) (q (w 0x3356210802f0831 0x1bf266bc0e709b5 0x2e941534cd985fa 0x336e124866c974b) (w 0x106a66ecbeb13ea 0x128420d4cdf809e 0x18e2670c07d079a 0x46427d4ce38a4a))) (q (q (w 0x12fc1d94ce587f2 0x33a6046815499cf 0x33ae076832b054d 0x4a2676c46f0cdd) (w 0x94c6174cef80ce 0x33c606a8b2c985f 0xd4c622cc450709 0x5cc0ba82b699e7)) (q (w 0x4a267bc10519eb 0xd4c15a4cf98816 0x114c1ef4cfb820a 0x33fe2408c2299fb) (w 0x19141e287970f85 0x132c10680250f87 0x190c1df89309a03 0x1840f043bf8d56)))) (q (q (q (w 0xd440da82b28c87 0x6dc15b4d038d92 0x1e043be87511772 0x341e12781e49a0b) (w 0x34260dd83770595 0x13e2685c1bb0595 0xd4c1584d0d8b52 0x1b246824d0f820a)) (q (w 0x341618786f68d93 0x69a688c5890b6d 0xd541c14d13879e 0x345e07d82c89a2b) (w 0x2a5268cc4990ba9 0x16fc2e24d1b8da2 0x34762b284de8b8b 0xe261b886d10711))) (q (q (w 0x13aa594c0511651 0x16242754d1f8d06 0x218430f88669a43 0x34962c78b269a47) (w 0x2a521c4c7370711 0x123c2dc4d278e6e 0x34ae24985ba9a53 0x2cba696c589165d)) (q (w 0x186c4314d2f8226 0x163c5424d3190b2 0x344e1e88d129a67 0x13aa69acb370be5) (w 0x1e4c1e24d378d7a 0x29ac0d347938e8a 0xcec3fc41a78552 0x34ee2c78d289a73))))) (q (q (q (q (w 0x219a69ec3370745 0x16242dc4d3f8c56 0x1ac63588a2c9a83 0x13aa516c5db0be1) (w 0x1b0c4944d438956 0x2d161248b449a8b 0x1eb26a3c4b709fd 0x344c26f4d4981c6)) (q (w 0x3bc07387ac9a97 0x2cae1dd8b2a9a9b 0x71c3328b611635 0xcec2b9896896c3) (w 0x2cc02c87ac9a9f 0x48a6a8c2cd0596 0x196438a4d5380e2 0x40408587529aab))) (q (q (w 0x2dce3d3842916e6 0x2b626abc2130749 0x1da43d346c18d82 0x356625b84d695b3) (w 0x1cbc3968b451449 0x163c4354d5b86ea 0x142c1e784d69abb 0x352e2858d4a9abf)) (q (w 0x26e24d4c5051351 0x41c59849b986d6 0x26e64dc8a489ac3 0x2e8a6b1c5650e21) (w 0x15345954ba382d2 0x35960748b429657 0x35226b3c1191a8d 0x15fc2db4d4981d2)))) (q (q (q (w 0x311c1c34d698a6e 0x1b6c4c84c478626 0x17341d085ce9323 0x132a6b5c5a30932) (w 0xad228ec5170a3a 0x1a826b6c2770d7e 0xdc26c4d6f8bb6 0xa146344d7189ae)) (q (w 0x4926b9c2ad054e 0x35cc26e4d7581a6 0x26026bbc0ed0666 0x1524688498181aa) (w 0x3ac1e884de9af3 0x35f61f986049af7 0x173a6bfc6cd0cc6 0x31826c0c5a30932))) (q (q (w 0x169c3974d838da6 0x361e36984fe9b0b 0x1c426c4c2190345 0x1b4c4bb4d8b8676) (w 0x363619d870c92ef 0x363e0cb82db0559 0x136a6c8c5ed09b9 0x15cc3874d93879e)) (q (w 0x1b9419c870a9b2b 0xc6c14a4d978c92 0x9dc67d4d9981a6 0x366e2ed89f299f7) (w 0x17526cec3cf0bed 0x11c427f4d9f893a 0x9dc5df4da189fa 0x136422884da9b47))))))) (q (q (q (q (q (q (w 0x321664284d89b4b 0x369e36283671b45 0x13f26d4c1670ba5 0x19426d5c4f900b6) (w 0xf742f94dad88a6 0x36c603881289b5f 0x336e3948cdb0e59 0x300a6d9c3cf0bdd)) (q (w 0x25326dac4b70a0e 0x6ac158494d8d7e 0x14bc29384d89b6f 0x176c0e28b349b73) (w 0x1a5c6d54b3587f6 0x2ce43884dbb8d1a 0x36f61308bf89673 0x275a6dfc0c71b25))) (q (q (w 0x3ec5eb49d78a5a 0x370e24f85ce9b83 0xd9c6e2c6571321 0x37261998d8e9b8f) (w 0x4aa459c6bf1165 0x373606a8dcb80de 0x13626e7c3cf09bd 0x8743294dd18976)) (q (w 0x375625d8d929ba7 0x273a6ebc5db0be5 0x1cec4d34dd98b3e 0x37761aa83809bb7) (w 0x377e2d086eb0a61 0x3786236846f0e5d 0xec26f1c4b91bbd 0x1a5c3844de59b56)))) (q (q (q (w 0x112422684d71bcf 0x37ae1aa82b49bd3 0x86c3294ded84ee 0x37c625e8daa9bdf) (w 0x259a6f9c30f0525 0x17da4b3c2770d52 0x11b420d4df58302 0x37e60e281e29bef)) (q (w 0x35626fdc5410991 0xd241694d59879e 0x37fe25e84fc9bfb 0x17ba700c6e515d5) (w 0x362634d85f31b12 0x78a701c58909cd 0x1b5c1694e058386 0x38262b284d69c0f))) (q (q (w 0x382e2b2873512b1 0xa52706c1c3059d 0x355c4c24e0f84ea 0x384614082a89aaf) (w 0xa9a709c2170345 0x65c7084e1585ae 0x1fc0f14e1785ae 0x386e18783829c33)) (q (w 0xf8270ec07d0835 0xf8620c8cd508a6 0x1ef270fc951056d 0x237c009800d002e) (w 0x13f42008ce69c43 0x19ba673c6d309f6 0xa0c1524e23847e 0x9944cb4e25832e))))) (q (q (q (q (w 0x389e36a82ca932f 0x1812714c4ad09d9 0x1b4c2014e2b8d9a 0x10a2716c6070c12) (w 0x31d2717c4450a2e 0x1b545084c758da6 0x38c601c81a29423 0x1c72719c5db116d)) (q (w 0x1d4a38ec1ff0686 0x297271ac0cf01be 0x39c3aa4e378a82 0x12f46ec4e398976) (w 0x127c0094dd98ab2 0x18ac4864e3b8932 0xdd468d4e3d8c36 0x1b2c4a882b49a37))) (q (q (w 0x7fa720c10d1c7f 0x1c34384821b05d6 0x203c2b988e09c87 0x331a722c0d301b6) (w 0x157c663c913001a 0xa40ee4e478ae2 0x222414a40298062 0x1b3c25e8d0c9113)) (q (w 0x392608384ea9a1b 0x17d2725c4ad0d7a 0x158c4c14e4d8c96 0x393e10586fc9307) (w 0x92e125847b0cd9 0x11ee18c8e4f0525 0x13b211cc6990471 0x393e08a82b70096)))) (q (q (q (w 0x37ca728c45f07dd 0x2064357817102ea 0x1ae41ad89de9ca7 0x17745414e558b36) (w 0x395e1b78d0a9507 0x267a5bec0ef16f9 0x141c666499f8232 0x7fc2ee8a4a999b)) (q (w 0x21040b7818f032e 0xa0417582a49497 0x297c0f34e5985ae 0x7fc15282111cb7) (w 0x5bc05c8a4b1cb2 0x249412080c71082 0xb5c14082cf0386 0x7fc1088ba49497))) (q (q (w 0x65401581e71cb2 0x24940e08a4b0f22 0x21040b782cf0482 0x78a525c2d70502) (w 0x213272cc1950056 0x26e41ba88211caa 0x78c0f282a3031e 0x1e4408c804f1062)) (q (w 0x21040b782c51cb2 0xa8e05980fb05ae 0x26e641e86151089 0x292c15182cb0386) (w 0x20e2151c2d70502 0x39760cb8a4b8c26 0x39643c8804f03c6 0x20f416b80b3058e)))))) (q (q (q (q (q (w 0x20f2163c2a30daa 0x396615186d51cba 0xa9452c836f1389 0xa04420816f1cb2) (w 0x79a163c2c705ae 0x8ec0ef4e5980c2 0x39560838e549cbb 0x20c41638e5f9042)) (q (w 0xa8c36886d7109a 0xb1e06a8b228547 0x1640e18a830239 0xe0c1a489ab0596) (w 0xa040b782fd1326 0x13841518e1705ae 0x264e72a884d0da2 0xbec0e080bb0239))) (q (q (w 0x264c1534a838596 0x342415182d70502 0xa0472a884d0da2 0x6540ef499385ae) (w 0xb2c08b823b0f22 0xb5c4cf81bb0482 0x1fd2684c2810dae 0xab4195812501aa)) (q (w 0x1e445be8195105a 0x21040b780fb022e 0xa0436b82d7133e 0xa8c4c988311a12) (w 0xb5c1518b7e96fb 0xbcc53581fe96ff 0x2dfc3c884bf018a 0x267c6848b7d124a)))) (q (q (q (w 0x5bc4c988310dae 0xa8c16b82811082 0x5bc52c82a685e7 0xa8c16b82811082) (w 0x20f2492c2f31042 0xdbc0dd8e271496 0x385c1798821124a 0xa8e14082d70546)) (q (w 0x2bfa179c57d09d5 0xfdc59e4925838e 0x292e2c488349327 0xa8c40a862d1089) (w 0x2bfe353895a8547 0x1e424bec97d09d5 0xbf448e4b3d801a 0x2dfe08982b696fb))) (q (q (w 0x34262b486510e15 0x3400980170f21 0x207435f8cf68f23 0x67453c42a38546) (w 0x33d60868cf499ef 0x163c1b3894d15f5 0x141c6c94afb820a 0xbf43874e61896e)) (q (w 0x1a8430085029cc7 0x31862ed8c609ccb 0x2502733c18f03bd 0x114c1ee4e69847e) (w 0x1b6c2c387149cd7 0x39be2a0895a9cdb 0x20e2738c6cd0e59 0x12ec5ab4e738c3e))))) (q (q (q (q (w 0x18242358e2c96af 0xb6c1928e249c5b 0x181c23984029c4b 0x394e1518e529ceb) (w 0x176c73bc6151079 0x18f441c83cf0bde 0x1abc29986f50c76 0x137273cc2a31032)) (q (w 0x39e47398e7b879e 0x1a2c2558829108a 0x20b414b80c702ee 0x20640b881750d5e) (w 0x18ac4224e798546 0x39fe73a88b69cfb 0x27ea73cce7d1cf1 0xf3c73d85db0ae2))) (q (q (w 0x185430f883d1072 0x182a740c841108a 0x3a160e28e8387f6 0x15f439687391495) (w 0x41c1b886d109d6 0x1a0c36c8cf5103a 0x394c41086db109a 0x6440f34a4b9cf2)) (q (w 0x3a1e14382ca9cf3 0xa8c40c8a871495 0xa8c54388189497 0x116410e86509d13) (w 0x5c40ba82969d17 0x3a3e15188191d1b 0xa4a748c69709b9 0x11b42eb4e9385fa)))) (q (q (q (w 0x12cc370868a9d2b 0x2064354817702ea 0x10f42aa4e978546 0x3a6e2c385b69d33) (w 0x1a3434a86051079 0x1c341f186550cae 0x1fd419d84e912fa 0x1aa44228e8f01a6)) (q (w 0x159439d82a31032 0x292c4248e89105a 0x20d274ec1070b36 0x39544108e9d1d36) (w 0x117c3418a049d3f 0x1ed43bd8ea198ce 0x3a5c2dc8e99087a 0x292c2c38e8f01a6))) (q (q (w 0xa8c40c86a91d12 0x1b544924e979d3e 0x20d474e8e5e924b 0xfcc59e48359d2e) (w 0x38cc25c84bb07f6 0x1854414883d1cf6 0x16e259ec8410c56 0x2cf272fc57d08fe)) (q (w 0x205440e8e730c8e 0x15cc422862d19ea 0x34c17e87f51b2a 0x1b9414b8293018e) (w 0x5c40ba8835109a 0x292c4248e89105a 0x20d615188190d52 0x1942525c287132d))))))))) (q (q (q (q (q (q (q (q (w 0x1af441a4b3d8426 0x1e464208790906b 0xada4b8c5db12e1 0x1aa47464cf58d7e) (w 0x2832746c2a31032 0x2a1c4164e978d7e 0xa8c40c8573150f 0x5c40ba8e929d3b)) (q (w 0x3a7e15188190d52 0x1e441fe86670c09 0x1c44324864703fe 0x1b9c30a883d1d3e) (w 0x5bc34686950dd2 0x211441a88311082 0x3a4c38647919d3a 0x1aa40b881750f22))) (q (q (w 0x1e4674e82a31032 0x12dc26e83b70bcd 0x3a3c06380db105a 0x20d4418817702e2) (w 0x18ec15188190d52 0x1e4441c8e9f0e22 0x34c14b41779d3a 0x5c40ba81770fea)) (q (w 0x5de15188190d52 0x2d623c8c5691671 0x212259cc4b70a0a 0x364c739417782ee) (w 0x211431888290a0e 0x20c4744882d096e 0x292c1654e93906a 0x205416c81c3074a)))) (q (q (q (w 0xbf406383711d26 0x394c14982971042 0x1aec40e884d107a 0x5d435b86bf0d72) (w 0x1aa40b8884102de 0x5be0bb82a31032 0xfdc0bbc62b1051 0x39dc41a88311c66)) (q (w 0x3a3c0638e93102a 0x206435488451ce6 0x302440e46b78546 0x5d40b9816f0d6e) (w 0x20a42838a8682df 0x206441a88311cfa 0x159c26c46b78546 0x12dc38986b70e7a))) (q (q (w 0x20d44188e89105a 0x3a3406380d30fea 0x20f6151881902de 0x1fd441e8e9d09b1) (w 0x12dc74680c701a6 0xa8c40c8e89105a 0x20f635b88351062 0x20a2420c0c71331)) (q (w 0x1b3c0b78e7d1992 0x21340e188351062 0x26e4744882d107a 0x1cdc55e88209373) (w 0x20f4426816f02e6 0x207435f82a31032 0x12dc740416f9372 0x20d44188e89105a))))) (q (q (q (q (w 0xc6c3fa8297018e 0x5d435481710526 0x5bc42482a31032 0x36fa0b7c84502ee) (w 0x3a244168e8f096e 0x18c431388291072 0x1aa435b816f102a 0xa8c40c88351062)) (q (w 0x5c622c8dd282df 0x35620b9c7371b2d 0x112c6f441758a0e 0xa8e2848d8082ef) (w 0x267a35bc6d71acd 0x1b145fd47f58dae 0x20662858870902b 0x2d5a40ec6e513f1))) (q (q (w 0x152c1df4821802a 0x20a62848d6a877f 0x230a1cec7370739 0x1ad45d7482d800e) (w 0x20d63568a5c9063 0x303241cc43d1951 0x19e452d483d8d8a 0x21163678cdc8cf3)) (q (w 0x2e8a424c6d516c1 0x1af4714484d8e76 0x230e3658e4e90e3 0x90a4cfc6ad1915) (w 0x96c66842438d9e 0x27e63688d5a9373 0x25f2525c6cb1c3d 0x1b4c732497d8d86)))) (q (q (q (w 0x29763668c7294b7 0x3d607a800901f1 0x3e6304868f0c19 0x39b2304c4bb195d) (w 0x1e4416460d8d86 0x2a1e3548a44905b 0x267a424c3771091 0x2cc573499f8a96)) (q (w 0x2d5e0c3899895cf 0x1b5c27f89e31725 0x63c6284b6195d2 0x1c007814a9747) (w 0x14d429f84288297 0x5bc0688c04975f 0x315c34b8d9097f7 0xd042b9870d0e22))) (q (q (w 0x5c60d4c0581da 0x8646d684dc981b 0x26cc62b87110d2e 0x306e2b980ed0682) (w 0x552592cb251a61 0xa52639c7111d16 0x62c14b4c8b8d52 0x1e4e0b787928317)) (q (w 0xada654c73513e9 0x15b43ff4caf8362 0x1b9c2b089b29993 0x34c62ee86a099bb) (w 0x175a6acc4530e21 0xba41594d5b894a 0x4340934d6785ce 0x31c64818c709ad7)))))) (q (q (q (q (q (w 0x360637286d10d41 0x16ea6cbc10109d5 0x3bc6654dbf8a66 0x137420984d89997) (w 0x12f42814dd39996 0x14ec2644de98d9e 0x5bc3a987930852 0x43c13f82b69c3f)) (q (w 0x152c52184c89c53 0x393e0868a4a9487 0x394e2c7858911e5 0x2e1c482862511a1) (w 0x39b633280f89ccb 0x39ce35e86bf111d 0x277a73bce530b6d 0x277e089859b06ce))) (q (q (w 0x2b7a2f3c63d0bcd 0x2b7e366860f0c6a 0x1246249849111a1 0x355273ece950ba1) (w 0x382233fc6830cfe 0x70c58d4d558a0a 0xa0470a4e8185b2 0x13c02984fa9c2b)) (q (w 0x1b4c1fb8ae49d13 0x38761e88e1c9d17 0x3a36083859b12f9 0x3a3e083859309d5) (w 0xfba749c94d0e2d 0x9e449c4e958f42 0x128c24e800c9273 0x22f432487089d3b)))) (q (q (q (w 0x3a8e34d84dc9d3f 0x16da752c1070251 0x28fa753c5b9087a 0x5bc57e4a3f82de) (w 0x22760b7889c95fb 0x1d223a2c16f0e89 0x5bc4fb474982de 0x1d4e0b7875293ef)) (q (w 0x1d423a5c16f0e95 0x5bc3c0475182de 0x1e0e0b787828f03 0x1d3a3bec16f0ef9) (w 0x5bc3bc474f82de 0x7b60b781ec8ef3 0x325a33dc16f0cf5 0x5bc1914c9782de))) (q (q (w 0x3860b780e08647 0x12629c16f18a5 0x5bc5dc400582de 0x1b260b786c89773) (w 0x22225b9c16f16e5 0x5bc71a488982de 0x38d6240867a82df 0x29fa754c0e50f59)) (q (w 0x197448646818d02 0x1dd40dc465d8cb2 0x1e8c3db4a7f8ea2 0x23aa756ce991d57) (w 0x3abe46388e91b36 0x1f22758c7510f01 0x19ea3e4c6610e96 0x13aa12ccc3b04b2))))) (q (q (q (q (w 0x176c5cf41118222 0xb3c0dd81fe973f 0x3ace34686990dd2 0x3ad603a87450ead) (w 0x3ade0c687510ed5 0x209a75cc5970e35 0x23e400b800d0026 0x3aee3a9842891f3)) (q (w 0xe0c1c3834b192d 0x1b5c08b84fc9d7b 0x11446ac4ebf897e 0x3b060c382969ab3) (w 0xac761c44b0835 0x3b161e48da51ae2 0x3b1e0f2802d03bd 0x2012764c6990e11))) (q (q (w 0x552765c0db01a6 0x2932766c21d0436 0x8c75b4a4d82f6 0xea2767c293052a) (w 0x17da768c21b0426 0x41c092419f833e 0x7bc0fb83449da7 0x3b5e081874a9dab)) (q (w 0x3b6635481890525 0x182a76dc2d71491 0x1b4c0e28edd8802 0x16142bf87a69dbf) (w 0x2d9c0dd8a189dc3 0x3745564a198592 0x1b547064aad8a9a 0x137c015841a9c1b)))) (q (q (q (w 0x166c7244ee387a2 0x70c3074ee58d86 0x3ba606d8afe9dcf 0x2e7a775c1ab0c0d) (w 0x15042654eed8daa 0x18dc3198db29ddf 0x219431689129b67 0x3bc61f180f890cb)) (q (w 0x3bce3d3879d07dd 0x34ba77ac6931749 0x4141584ef78afa 0x36c0934ef98362) (w 0x17dc1db84ce9df7 0x3bfe320867a9dfb 0xac2780c1b11c9d 0x1af44ef4f0386ce))) (q (q (w 0x3c160d5874693bf 0x302274ac7531d29 0x38c42f74f078356 0x43c2754f098be2) (w 0x3c363668d269e17 0x262e2c381131315 0x3c3e01b80b50761 0x3aea788c0731d49)) (q (w 0x159c2e94f1388c2 0x240c4c385f09e2b 0x18dc31981fd03f2 0x7f634082b283f3) (w 0xace0868bf112bd 0x35c24c3c4b71aa9 0x3b626aac565096e 0x14cc2644ed98616))))))) (q (q (q (q (q (q (w 0x3c6606d88309e2f 0x1e0a78dc2810595 0x19ea78ec2ff0616 0x3ec1694f1f8626) (w 0x1da43be4f218692 0x1b7429d86f49e47 0x3c9e17e8ddc9e4b 0x345a794c6930549)) (q (w 0x1742024d178692 0x3cb625284209e57 0x1bda797c541149d 0x6041484f318db6) (w 0x3cd65dc877c9e67 0x132a79bc0ff0249 0xef61dc83bd13ee 0x343a79cc2790525))) (q (q (w 0xc3c5b74f3b8356 0x3cfe29d8ca49e7b 0x1e1a3e0c74f0f81 0x98c03680670e92) (w 0x3d0e070877c9e83 0x173a7a2c0e10f4d 0x1e0c5e14f47894a 0x3d2e06c8a029e93)) (q (w 0x1d2a7a6c4c90996 0x24b27a7c77d035e 0x14dc5e14f51821a 0x1d4a7a9c5b70b72) (w 0x1bda7aac1010216 0xe027abc6df060e 0x242a7acc31304b6 0x18dc31a86151b06)))) (q (q (q (w 0x242e1db89c88c6b 0x2a926c1c53f0b75 0x434552c0430082 0x1744252850e9eb7) (w 0x1de43b84f5d8ba6 0x3d860638ed29ebf 0x322a7afcf5f0371 0x1e027b1c2fd04ea)) (q (w 0x27227b2c359069e 0x23b446f80db1426 0x233c43f86351b66 0x187c315890303f2) (w 0x244c43286370c66 0x1a8c2568a4283f3 0x1cec2b68d8a8c67 0x18de0758ab08c6b))) (q (q (w 0x1322432c4150bed 0x118c33d487f8a9a 0x237e1db89ac919f 0x22ce08989511165) (w 0x151465c48ed8b12 0x244e0898d2c9207 0xa4a4d6cbf50cf5 0x9dc1c08a0d03a2)) (q (w 0x30bc242867a83a3 0x2ac623f841a9427 0x49a65cc0fb1a41 0x1d4a690c0650216) (w 0x1cd45d84d2d822a 0x1d4c1f684ec9b67 0x3d9475c4f679eaa 0x146e28d868a9d73))))) (q (q (q (q (w 0x165c273846712f1 0x1e8c3db85528d17 0x1ede72884e68f47 0x3256353853b1929) (w 0x22aa7b4c0431d49 0x3ca7b5c55b0ad6 0x3db66258c51006a 0x16140928f55175d)) (q (w 0x3dbe25686a70996 0x3dc619a873b1765 0x59c39d856d18e5 0x3dd62c4885e9ee7) (w 0x16ea36fc6df0ded 0x3dde5d784c90876 0x3de644c896f1135 0x3dee01084090f25))) (q (q (w 0x119401084091405 0x4aa204c4ed024e 0x12b42668f6f0042 0x14742044f6f8d4e) (w 0x132c2668441125a 0x3ddc2144f7d895a 0x1b5436889109eef 0x7b43c64f7f859e)) (q (w 0xcec7b941ed8642 0x129400680908f1b 0x191c373850f0932 0x174c0aa85d1043a) (w 0x15b431a833b0e1a 0x2460fc81670e76 0xa4210ec5891c95 0xb4a7b9c30b0312)))) (q (q (q (w 0xea434689b51472 0x3e060fc873b0e1a 0x331a7b7cf6f1c95 0x303c07c4f83893e) (w 0x1b7e18186de981f 0x3e1619a873b0759 0x3bca7c3c45f1a81 0x7e45a44f8988ce)) (q (w 0x3e2e0e4860a9693 0xdac1b7817b03fd 0x3e360fc82cd059e 0x3e3e0c1830b0521) (w 0x3e02371c6e31829 0x1b441694c1598aa 0x1ff419d888698ab 0xdc441183749f03))) (q (q (w 0x14ec3d34f9183f2 0x3e4462a4f938a96 0x23242b688029f2b 0x332666488a49f2f) (w 0x1df279cc3071e71 0xe0a7ccc34d06ae 0x11043c94f9b8602 0x23f27cec4cb099a)) (q (w 0x3e7e47f887912de 0x192436883751761 0x1b943848847112e 0x1cd447d4fa183f2) (w 0x384e0188e129f47 0x304636883711821 0x3e960be817b0595 0x3e9e0c183170521)))))) (q (q (q (q (q (w 0x3ea636883710e59 0x1daa7bccf7910d9 0x1a542f74fab8f2e 0x1b343328ca89f5b) (w 0x2f760878bdc9f5f 0x331a7d8c6490345 0x3ece3668ca90cc6 0xdb27dac5db0bdd)) (q (w 0x7e40ff436d83f2 0xe760fc839c83ff 0xd0a3f1c1f90fc5 0x7e4195434383f2) (w 0x27ee0fc89fa8657 0x2bba52cc1f914b1 0x7e45814aef83f2 0xdd60fc83749607))) (q (q (w 0x27fa5aec1f916b9 0x7e45a349ff83f2 0x2d4e0fc8b52968f 0x2d9a567c1f9159d) (w 0x7e40064b6783f2 0x2bd60fc8af4801b 0x2b5258ac1f91629 0x7e44da4ad583f2)) (q (w 0x2ed60fc8bb4936b 0x5a009c1f90025 0x7e445c401783f2 0x33ae0fc8cea9173) (w 0x32221c4c1f90711 0x7e44fc4c8983f2 0x21360fc884c93f3 0x346a721c1f91c85)))) (q (q (q (w 0x7e44cb4d1b83f2 0x38ee0fc8e3a932f 0x3a7238ec1f90e39 0x7e46064e9d83f2) (w 0x29360fc8a4c981b 0x3aca50cc1f91431 0x150457f41f983f2 0x3ace006884295ff)) (q (w 0x1e227dbc3510f01 0x1a1437b47898e9e 0x3e7e7cf88a49f73 0x3eee00680171001) (w 0x38ec00680170f95 0x24527dec49f0932 0x20927dfc49f0932 0x3f0600680170026))) (q (q (w 0x3ece2ac85691f66 0x23ea7e1c0810835 0x9dc4614fc58e72 0x3f1e198836c9187) (w 0xe9a7e4c3ab075a 0x9941348a5906da 0x37244044fc99f92 0x372606380d511ea)) (q (w 0x3aca7e5c1bb14b1 0x3f3e00b8fcd8026 0xe9c1d6826906d9 0x18ec66c82aa9fa3) (w 0x33662f985f70d3a 0x31c43c878d145d 0xe7414189969fa7 0xcd465e82ad054e))))) (q (q (q (q (w 0x3400b87ac9fab 0xdb44cb83aa9faf 0x3f4419c83291fb3 0x1ba46844fdb8e6e) (w 0x2b5c4cb89b51c4a 0x2b5e19a8f8504ca 0xeb41d3836b132d 0x2d744cb8ba09a13)) (q (w 0x21b25d0cd090652 0xa1c5414f8581b6 0x2a0e3688a1903fe 0xa4a7eec30f0df9) (w 0x80c1c04fdf8d0a 0x1e027f0c2931d9e 0x1fe27f1c2ff0616 0x36c43c4fe5862a))) (q (q (w 0x3fa67ef86f89fcf 0xaa27f5c3e909d9 0x22027f6c17d02f2 0x36c43d4fef81b6) (w 0x3fae08a8fea9fe3 0xdd421681c10595 0x32f40c781970ca2 0x285c50d8edb0e1e)) (q (w 0x1b9436882810682 0x1ce40b38fc8942f 0x65c6eb4ff385b6 0x3fde39c8fc89feb) (w 0x342a7fcc0fb10e1 0xcdc7ec4ffb86ea 0xc9e39c8fd1064e 0xcde39a834312d9)))) (q (q (q (w 0x1d4c7e8c0630251 0xc9a7ecc0d9019a 0x41c6ba4ffd85b2 0xb647d28ffc9fff) (w 0x21527fec3710da2 0x400643488531822 0x3b6a067c0cf1d9d 0x9a469e5003832e)) (q (w 0x9a45414d3d9432 0x2a0e1b883a504ca 0x4ac2dc80611561 0x2a5423b85ac9563) (w 0xdd450c45ad9762 0x5c00980189433 0x8543885005801a 0x34d60cb8d34a00f))) (q (q (w 0x267228fc6dd0a3d 0x9c7ce499d849e 0x23dc71988f4a013 0x3ebe7d78336a017) (w 0x263430581bf0685 0x4036366856d0bb6 0x3f5a7d7c56d1f5d 0x4c7dd4fd78026)) (q (w 0x403e1b581fe9f77 0xe12808c2811c19 0x22da809c35104aa 0x6e280ace0d0d3a) (w 0x38a45ee90178456 0x3d5422f8428a033 0x3642dc8be91d4e 0x22dc4124be98b0e)))))))) (q (q (q (q (q (q (q (w 0x40760e18e26a037 0x212a56bc73b15ad 0x3f4a80fc17918a2 0x13140638a2f0122) (w 0x44c5984fd390f2 0xcd458789a69663 0x408617d81fe961f 0x79a811c06103b9)) (q (w 0x40960cb8e25132e 0x2b5a807c36f201d 0x3643a94ad7997a 0xed480d5027819a) (w 0x241c4e1880aa037 0x40ae1018386a053 0x1c5a816c32b0555 0x29c45cf502f8cb6))) (q (q (w 0xa4a5cfc6d51c66 0x30d41c050318416 0x26fe4df9014a067 0x63281ac7730f4d) (w 0x40e614a90378412 0x2a4a048c0910f19 0x2afc7ea478d8096 0x9945774abf8a66)) (q (w 0x182a684cd091606 0x29c43034e759cea 0x40f61bb8e42a077 0xea81fc3b70839) (w 0x354409403b82e2 0x15342a0880882e3 0x410e06a8808a083 0x2504164824914e1)))) (q (q (q (w 0x40560e190151c1a 0x12b44968be909cd 0xf3420d4be98d86 0x3e341bd5045893e) (w 0x1e22823c28114d6 0x11043d15049841a 0x413680789c4a097 0x16ea827c19314f1)) (q (w 0x33e6086895f19f2 0x7fa828c5871259 0x58c1d150538c92 0x415e5948df8a0ab) (w 0x181a2d8c5b10b99 0x12c74a50598caa 0x1b432d8a7ea0b7 0xdc735505d8e2e))) (q (q (w 0x1c5a735c5f30be2 0x1e46fc505f8d0a 0xa0c0c781fe9bf3 0x3bfa830c2a7055a) (w 0x2d7c1d74eff8c7e 0x5a69acfed1a6a 0x1322831c55b0ad6 0x10475a50658d5a)) (q (w 0x49c01084cca0cf 0x13241db8cd8a0d3 0x41ae0208a7e99b3 0x208a836c1671a11) (w 0x1b34654506fa03e 0x2ccc73550718cc6 0x15344044d8f9b1e 0x41d60cb8f28a0e7))))) (q (q (q (q (w 0x15ac2ad90631f99 0x4a403887dc9f9b 0x3f3a83cc16520ef 0x40ca83dc5590ad2) (w 0x19c093503386b2 0x2d365a6841ea0fb 0x100a83fc65501f1 0x92c39950818cc6)) (q (w 0x6641e985f6a107 0x6641e9803b210b 0x421e01388308077 0xf4c844c68f0be5) (w 0x119482d508b8332 0x12b4276892d056e 0x2bde57b83b0a11b 0x19ea847c1ab056d))) (q (q (w 0x1912848c54b0a76 0xe5474347c18f82 0x1d2c7cc4395932e 0x1ede3db85b4a127) (w 0xc9a836c2d920d9 0x1dcc770432782ce 0xfb41f58ebaa12b 0x425e53888b687d7)) (q (w 0xb2283fc3e320fd 0x70c7768b9f0492 0x3e7401384cca133 0x63284dc6b5052e) (w 0x427614a82970616 0x3ae2791cf230319 0x412c2a986590f56 0x1eae1a58fb68aa7)))) (q (q (q (w 0xa4219bc56d066d 0x1c2275cc8312012 0x3eb632383cb1f5a 0xa4275cc6b51d71) (w 0x8240f64fb7803e 0x2a0a804c2e703db 0x79a541c2d90dca 0xedc6eb504b8102)) (q (w 0xd0c386509f8302 0x428e06e8812a143 0x182a852c23b1369 0x5cc1b650a787e6) (w 0x25a2855c72d2153 0x11dc5d850ad8676 0x2eca857c6e50e56 0x42c619a8af50b92))) (q (q (w 0xa42859d027175d 0x14847dd50b585fa 0x3e9e7d3889ca16f 0x250a85cc48318a5) (w 0x3ec42f950bb81b6 0x6842f94fb18bde 0x16430550bd87a6 0x430613283a4a17f)) (q (w 0x132c3db816f0f41 0x5be35386bd095a 0x21623dbcb3f1a45 0x18b44074d2396d6) (w 0x3ccc2f950c38ff2 0x389a799c9c9076e 0x265c0f250c5850e 0x18b448c50c7938e)))))) (q (q (q (q (q (w 0x211a865c86b2193 0x433e40b90cd8c5a 0x23d2786c6651e19 0x434e47d90d18c3e) (w 0x243286ac6650c0d 0x18b442850d78c5a 0x29340ef50d99102 0x38940cb904f132e)) (q (w 0x435c43150db8bb6 0x43760cc8dd6a1af 0x40ec30550df87a6 0xfce1f980f8a1c3) (w 0x70c5d1900f1c4d 0x3c32871c2db0502 0x3c365ae833906da 0x2712872cba3201d))) (q (q (w 0x9ec7ce50e79482 0x14d47c48714a1d3 0x132c3428a050782 0x12b44e4909b1f3a) (w 0x2ec21e0c6a70d7a 0x246448286cd2152 0x392c2be8d6121ae 0x18743168627039e)) (q (w 0x42c7d34f89a19a 0x3400987b89f3b 0x6c3c94fa7802e 0x3ec4220810b0202) (w 0x27241db84cb165e 0x218486b80db0bb6 0x433635384ad10a2 0x42f467b900f1aa1)))) (q (q (q (w 0x1b5416a8c4b0502 0x218486b88530bb6 0x436c5c24d5190b2 0x24ea875c2db1246) (w 0x42da81bc97b206e 0x261439690af08ae 0x1b9436690a912d2 0x42de44d8923170a)) (q (w 0xb6c5c190db1221 0x3f4e06d8fd2a1db 0x4002877c2db1979 0x1bcc43588512176) (w 0x3584725857d1f12 0x16247e98942a003 0x3f4e725857d09c2 0x3f4c48c8a831709))) (q (q (w 0x358427085df0c3e 0x237c6eb50f1a002 0x2e0c488897b0302 0x25a246fc6a7110a) (w 0x39c2774cee90a66 0x3ba45c0887d2152 0x237e2be88df0dca 0x24441d28265173d)) (q (w 0x42dc54182d91706 0x225c5418918a1e7 0x24445cf8908a1eb 0x42dc8798a8306de) (w 0x43c47e990f50c2a 0x3f4e8008d6109c2 0x3f4c4278ee91035 0x177c3db4ee99ac2))))) (q (q (q (q (w 0x2afe55f896e9fa7 0xb6c35384ad1232 0x435a7e9c61f1fa6 0x1b9430a90a91ce2) (w 0x39c6435886710c2 0x400648c861521d9 0x3f4c73882db157e 0x2afe2be86a7095a)) (q (w 0x3ba455f90ef102d 0x2afe7c48e4b1ac2 0x358616c900f21cd 0xcd419d8a2f1da5) (w 0x21f430a88809c97 0x2afe7258abe9ce3 0x2cbc69081010781 0x436447d8fef0b0e))) (q (q (w 0x73c313862d0c3a 0x18542c390cc9a43 0x1edc433885f0bbe 0x3fbc7694d219a42) (w 0x161c7f34e4b8c3e 0xb2a774c9431a5e 0xdbc1fd83b10512 0x2e7c71986d50386)) (q (w 0x185416c887d21be 0x3fc47c288731f13 0x22427e9c0db1fde 0x1c542fd83c12016) (w 0x4041f1909b0d0a 0x12b459784e70216 0x405447b43c18d7a 0x102416c861501f6)))) (q (q (q (w 0x161c2c8889111f6 0x272426584410782 0x102635386bd095a 0x2e044368f891101) (w 0x34847e9840910e6 0x36c1e044099dd2 0x3ba4204859b1036 0x1cdc39d8d211c96)) (q (w 0x2fa476943c1957e 0x18b447d84098b0e 0x161c69788968bf7 0x1edc42388fb21c6) (w 0x1cec2ef861f171e 0x250a690c3c1157e 0x34bc2c3885f1b92 0x219c30a8d509b93))) (q (q (w 0x18544804d51902e 0x400c8718e4b920a 0x354416d8cbd21d6 0xf042fd8d211b92) (w 0x3df22fdcabf0e76 0x226c16c901501f6 0x244444280db1286 0x213c30a861f2002)) (q (w 0x1af43798c5f2196 0x2afe55f87370d4e 0x2afc1e083350bf5 0x2e7c8278d608783) (w 0x38f473288970bb6 0x18c443388470e26 0x36c85d84070c56 0x17ee1e0862b1102))))))) (q (q (q (q (q (q (w 0x2afe16d81971b1d 0x13144338d21920a 0x18ac3188335080e 0x17ee1e085fb0c4a) (w 0x211c35e88df1ea1 0x317c30d888101b6 0xf0437985fb0c56 0x219c42384e121ea)) (q (w 0x18c437985fb18be 0x225a2fdc3c10c56 0xce45ae893b1ac2 0x220406d85fb05fa) (w 0x18ac3188867108e 0xcd469045fb8782 0x18ac31288670bf6 0x13141e084070c62))) (q (q (w 0x17ee31688ac8783 0x237e4e4909f1331 0x22b2690c62b1159 0x293486a4d518c3e) (w 0x281a6b0c6cd03fe 0x13044558a078796 0x181a6c7c28b0d42 0x22ac0ff8a4d0cce)) (q (w 0x208c34686e70dd2 0x35461e08d509b93 0x7e634a904f03f1 0x1efc1448ff905a5) (w 0x1b541f183fb0492 0x2adc7198eed173e 0x437c3898b31110e 0x18b442a86151152)))) (q (q (q (w 0x3ba6456862b113e 0x35fc6b08d8f0f7d 0x22c437286cd166a 0x176c86f904f1dd2) (w 0x185442a889f1152 0x229c456862d0c56 0xf061e088231aa2 0x3546784820f0be1)) (q (w 0x363e37385610e1d 0x346a774c1ab20fd 0x19b454a4d1b8cca 0x3d463a88fe29e13) (w 0x1c227bec6e920a5 0x4a27c4c6470aea 0x113445e4fd380ca 0x1c347be87109ff3))) (q (q (w 0x42bc7844f7d8686 0x3a7c17583449e13 0x1c22800c6e5131a 0x401c53c4ff99ff2) (w 0x9547f150078c92 0x414e2b68f7ca017 0x116a84fc6651249 0xf2c2ba84a1011a)) (q (w 0x60c14950bb8c8e 0x30c29784c2a19b 0xa1c50882fb0187 0x3a2e2848e8a8a5f) (w 0x31826f4c5a91bd1 0x14146aa4c618da6 0x404616b90109aab 0x25e2714c6cb1c51))))) (q (q (q (q (w 0x1a8c50e50d58d72 0x2f763658bdc943b 0x3f527fec1671ff9 0x1b146f64fd585b6) (w 0x3a3e2598e8e9bdb 0x24e20c5c6b30315 0x1b4c66049398d6a 0x2b063578ac09983)) (q (w 0x409250bc2d7142d 0xb6c7fb502585b6 0x3f2616d8fc89fef 0x342256bc2db15ad) (w 0x1abc6824d0985b2 0x3f763578fdc9a0b 0xea7f5c6cb1fd5 0xb645d0403b80fe))) (q (q (w 0x439e2c78a2a9743 0x38da830ccbd20c1 0x1abc23d4e378d5a 0x2d861578b6088f7) (w 0x28da521c6ad1485 0x1abc5564a378d6a 0xace36582b2955b 0xe520fec6c503f9)) (q (w 0x1a8c37c4395873e 0x3d6e3658f5aa1d7 0x40624b6c56d12d9 0x1cec85840038006) (w 0x2a0e39b8a82a033 0x3a4a6e4c6951b91 0x1b1c7b34e938d72 0x42c640f90b69ecf)))) (q (q (q (w 0x268270fc9f71c3d 0x8646d650b78682 0x1c3c34f84dd0bda 0xab42b982a70d32) (w 0x306a876c34101da 0x10c7bd4c05980a 0x2b5e19a8ad69837 0x436a556c31b1559)) (q (w 0x1b0c8284f7b85b6 0x25b639a896ca0a3 0x387a001c6cb0005 0x1b2c8464e1f8d5a) (w 0xeee1dd8af2a11b 0x2bce1a0856d1765 0xeb25d9c0710255 0xb4a59ec70b167a))) (q (q (w 0x3286dc68d0d32 0x2612877c49f0932 0xa0c6b0498597fe 0x43c60c2829697ff) (w 0x26fa58fcb1f0e35 0x43482850f3a1be 0x14bc84f81fea0a3 0x16da87ac3750bb6)) (q (w 0x1fe287bc74b1dc2 0x3d6c09450f981aa 0x257c82d82b0a1f7 0x2f7425680d9021a) (w 0x22e400b8eb2a0b7 0x29a245cc5a70b42 0x3ace06388971386 0x3287ec0d51019)))))) (q (q (q (q (q (w 0x9543c1464d8c9a 0x2ffc15550ff84b6 0x4406277815497ff 0x219a5f4c58717d1) (w 0x43d2881c6150c3a 0x1b94867909f13fe 0x435c2ed8cf72196 0x23ea882c7b72206)) (q (w 0x442642f91078c5a 0x442e435861d1221 0x348e5b58d3f1a45 0xb8c1708e552209) (w 0xf041bf84c509c2 0x12b47c38a049a7f 0x14fc29a8ef29f0f 0x12b4275804902de))) (q (q (w 0x161c5028f870d7a 0x3ba438d416f895a 0x3ba62c38a0503fa 0xf727c3c6d91681) (w 0x1c6a886c4110892 0x363c606510f86b6 0x43d43248a790bde 0x427c37285db0686)) (q (w 0x16842ac8fa094f3 0x2ec2606c735198e 0x3f5c2d085592002 0x442439a8c0d0c5a) (w 0x35fc53c90c31572 0xf041bf84c509c2 0x348c2ed8a07219e 0x435c36a82af0f6e)))) (q (q (q (w 0x3cca53cd0d92206 0x225a06ec0dd061a 0x2a4a55cc8530c5a 0x21c41f1860b0356) (w 0x432c549c6cd0226 0x1edc88190d70bb6 0x3ba2606cab90782 0x1a741664d8f86aa)) (q (w 0x215c55c4ee98d1e 0x29e61e090d914f2 0xd6c2cd8b1f09cd 0x1af458fc4ad0daa) (w 0x435c2ed8a792196 0x3cce1e087b72206 0x3ccc7d0cb311571 0x303253cca792196))) (q (q (w 0x13842628a79220a 0x435c2ed8b1e94f3 0x1af453c87b72206 0x29e653c8fa10782) (w 0x244258fc3e310e1 0x3922606c9090c26 0x263c47b4f338b12 0x3e861a4871a931f)) (q (w 0x40064368d8f10f1 0x3a5287ac5331a21 0x257c09485851eb6 0x33406c8d2f021a) (w 0x184c3c95105895a 0x16ec02191050876 0x4344af8cf90252 0x132c2648025019a))))) (q (q (q (q (w 0x7fa3c9c6a7095a 0x40a25f9c9ff17e6 0x33e616b8eb30c3e 0x36c06a8b851702) (w 0x17e47699105018e 0x39942038a790de6 0x392e5c78e4a9d67 0x33e2814c6950e19)) (q (w 0x35406386f3055e 0x36ca67cc0db1702 0xd241aa8b830d9a 0x257c2be846520b6) (w 0x3b4c67c8b851a5e 0xf042568eb321a6 0x17e4732840714f2 0x187c4074cf99c96))) (q (q (w 0xa1c6b04eb39016 0xdd471391118d3a 0x187c41d51138386 0x9245cf5115908e) (w 0x1af42568e02a22f 0x33e453c8e3307c6 0x380c06d887c9c07 0x3b4c7f78fe70c2a)) (q (w 0x20042608a529c07 0x35fc6b08b351f76 0x281c44d86e50d9a 0x18ac445816f21be) (w 0x413c2fc881f112e 0x5be67c8a790bb6 0x294e0f582ff1d9d 0xf0470188ed02dd)))) (q (q (q (w 0xa2c544801682df 0x281c6bf8b351086 0x1b943668d6121be 0x4004315888510e6) (w 0x380c25688811036 0x29e42ed904f0782 0x215c4484a8999f2 0xf047018a8902de)) (q (w 0x39c442b892282df 0xf04701816f1513 0xf8c083887082df 0x380e67c8a791c66) (w 0x380c73880db1da5 0x3d943cf83ee9c07 0x2cbc27386810092 0x226c2a984270b22))) (q (q (w 0xa5c17e830b131a 0x375c31581810522 0xedc44b85330882 0x1bcc4e488df0996) (w 0x1af40b785b3095a 0x380c06e85f90d4e 0x36c1e08cf90bb6 0x2cc4549888481bb)) (q (w 0x33e42ed80dd10da 0x380c54483c11c06 0x168466340dd8782 0x3744858ff482df) (w 0xb2a213ca7919f2 0x1c1c5f981bb1cba 0x17dc844817f0e0a 0xb5c14081970be6)))))))))) (q (q (q (q (q (q (q (w 0x2ffa2a9d003067e 0x2fa4568889b0682 0x385c0cb8891103e 0x176c82780dd018e) (w 0x5c22c8ccf914f2 0x315c1a090431b1e 0x14cc0cb837f0e82 0xedc25684c90b22)) (q (w 0x33e406386a71fea 0x3b4c1e08a7901ba 0x33e42ed85911526 0x2eba2c8c3c11da6) (w 0x1e4c06680d91ece 0x12b447d890d1242 0x185488288f68e0f 0x248c383ce3d0e0e))) (q (q (w 0x3b4c0638e170b22 0x164653c8cf901ba 0xa141d78a4d1d05 0xaac86f86930506) (w 0x2b4431583411116 0x3fd40cb881f112e 0x31c70b85db209e 0x246413a8dea91bf)) (q (w 0xf8c1a0900d0556 0x43406a895f101e 0x65c35e84ad108e 0x37446f80c70782) (w 0x416a490ca7919f2 0x34bc4af846506a6 0x18ac46f85f9095a 0x33e406e83c11242)))) (q (q (q (w 0xf062c8842714f2 0x17fc1a08a75056d 0x43406a895f101e 0x248c0cb84ad121a) (w 0x37476980c71c2e 0x1af41e08a7919f2 0xd0453a908c884f 0x43f4066810d01b2)) (q (w 0x38f40cb84270c2a 0x3b4c0638e171246 0xf0453c8cf901ba 0x234430a88cc81bb) (w 0x109e22f8c3a8783 0x139a2c8c40b0b71 0x1e7c3d28e510a32 0x237c28c811091bf))) (q (q (w 0x3472088c4830f4a 0x27cc2858fb1006a 0x3f5a46fc5db079e 0x26da490c55d0ade) (w 0x288a53ac0e50976 0xdc48574a798a66 0x2a4e2b98d8a9513 0x137a568cf0d12d1)) (q (w 0xf6c5538b31806a 0xea413389b497d3 0x1b9445d8958936b 0x12cc3a98bc29177) (w 0x16e42418e95140a 0x12cc5024bff8b0e 0x12042058b73140b 0x325a62bc6bd00da))))) (q (q (q (q (w 0x122487b4cf985fe 0x16dc2dd858718be 0x363e1288c989b17 0x37ae1c1900b0709) (w 0x142c6ad4e039eca 0x22407581549ab7 0x3a0e2328e949cbb 0x3b3e2ac85691c41)) (q (w 0x17d632383d50be9 0x3ec61d390a50759 0x2d065a0859b1a3d 0x39fa68fc23b03fd) (w 0xe0a73fc1c30daa 0x190a790c1251e42 0x190e1c3812b049e 0x3c82800c25b1ec9))) (q (q (w 0x782790c30d1c1e 0x2a9a805c2190426 0x2012806c5db0332 0x181a82dc5650ada) (w 0xec445b5097a12e 0x7d484b50a5876a 0x7d60e186d502fe 0x346a84bd1171dd9)) (q (w 0x159439a83371176 0x408e8118126866f 0x43de18083110f01 0x40061c19001070d) (w 0x380c80081e91fc5 0x441612983849c07 0x445e445862b112d 0x40346af84bb2149)))) (q (q (q (w 0xb4a88cce3307f6 0xa5288dc375050e 0x1a74713511d84f2 0xf8c32a83490c1e) (w 0x13ac274897d1266 0x44862cd911f8daa 0xac45ee905d1ad5 0x253436582b307d2)) (q (w 0x3bc4159505d821a 0x36dc0868e930caa 0xb9c7af4db7821a 0x2a1c1158f5b0412) (w 0x26644ab82b71ad6 0x3bc608686cb04ee 0x40ae185902b0521 0x2b42359c6b31d81))) (q (q (w 0x12c2744ec18aca 0x448e3658115056e 0x100a850c5732141 0x3b545cf51258026) (w 0x11cc89251278ffa 0x29341ea860b0c0e 0x1a5c37486e709ba 0x373a892c5db0d1a)) (q (w 0x22fc4a94dcf8a16 0x22fe2b989b709be 0x183a4a9ce550ffd 0x2d0432a83e3156e) (w 0x1a3434a8e8d09d2 0x2ade08381cf0d86 0x22f42298d4309b9 0x15943618ab70e12)))))) (q (q (q (q (q (w 0x2ade06385df020e 0x1c325a0ce55114d 0x1fdc8939119224a 0x15942ed90070ffa) (w 0xf8c32a897ea233 0x25fe3618e331dda 0x159434b8d5f2249 0x78425c8d90a24f)) (q (w 0x11cc11f8b290026 0x38cc7768b9f1cfe 0x221a6c8c5db0daa 0x373c6c891299caa) (w 0x1c247c4832f149a 0x401c88c91270e1a 0x138455b8b410bb6 0x3b4c0698713018e))) (q (q (w 0x39544524ab78aca 0x2ade2cd8ab71b23 0x229a803c0d32185 0x44ae44f91198c42) (w 0x23042858e55115a 0x5c1d7512d818e 0xf6c1ea84370026 0x447c0e3905287b7)) (q (w 0x41c72a88871046 0x166c803912d0d86 0x2adc6c88ed305c6 0x2ade72a88a085c7) (w 0x380a171c0dd05c6 0x161c75386c30222 0x10c77941119a52 0x3a9c694846720a7)))) (q (q (q (w 0x24dc7478e8d0252 0x17e472a88ad020e 0x16e2896c6c30b0e 0x4462c38e9b0222) (w 0x254a171d12d05c5 0x10c274495381a6 0xfec34d88b6a25b 0x44be2858819136e)) (q (w 0x22b444f897f2231 0x7d4897497f9caa 0x31c4a9859b12fe 0x1c4c3a091290e26) (w 0x227a0faced305c6 0x395442a88ad0c5e 0x254c46f87b692a7 0x7d417187130e82))) (q (q (w 0x3a520fac0dd156e 0x25f423382e38086 0x32c06b811f09d2 0x281474c411f8b0e) (w 0x1e863d087bb1ca2 0x44823ddc6311115 0x1b0c0e182d9020e 0x31cc324912692a7)) (q (w 0x25fe31a81670e1a 0x1ff44488f810ae6 0x28161bf84e112a6 0x237c4604ab79a46) (w 0x3ec246fd1090a16 0x237c55b4c7382ce 0x3b4c06980c7140a 0x41c88f48df83ea))))) (q (q (q (q (w 0x161c36181c305b2 0x19542098604940b 0x13744db87150a22 0x1a3455bc6970db2) (w 0x3e042b990290e1a 0x1b0c2708a050ffa 0x3a662c385b306fe 0x32c06b810b17fd)) (q (w 0x1c325ffc11f0252 0xcec2b99029156e 0x31c27086d5200e 0x2ae42c385b30d86) (w 0x34c0fa88df1d32 0x181246fced3018e 0x1164710847108ee 0x40a40a881550a5a))) (q (q (w 0x416c0b386350122 0x2ffa048c8050676 0x236447085871a52 0x237c44686d50122) (w 0x31c2fc80dd09c2 0x11660fa8ed301a6 0x3b34277900f1369 0x4422296c33b02aa)) (q (w 0x116439d889112a6 0x281486148df83ea 0x392255bc0d30ffa 0x138428889b70956) (w 0x16e25ffc5870d86 0x42c7aa8d8b0f42 0x2ffc203811f0252 0x31c2fc80dd0de6)))) (q (q (q (w 0xdfc06580d701a6 0x47e55b85870e76 0x2384502862d10b5 0x37446f811f111a) (w 0x47e0fa84591da6 0x33ba0fac10b1fa5 0x12cc61d44598216 0x28ec275897d08ce)) (q (w 0x1e862c386c309d2 0x237e08f8e5510dd 0x237c436895321b1 0x14b4748411f823e) (w 0x1cec0b386350e1a 0x25fa296c5730676 0x237e2b9833b0e76 0x254e19d873b18e5))) (q (q (w 0x325a08fc9df023d 0x25f61c38383069e 0x204c3fb8ec11011 0x213c296889a92ff) (w 0x28164bf8d4f11fe 0x203c47d8337112d 0x47c31588471232 0x254a55bced301a6)) (q (w 0x23fc42788df05be 0x237e4bf8d4f0ae6 0x237c3158b791159 0x138455b82af0d96) (w 0x3b4c069811f018e 0x16842518e2092ff 0x5947d78e7d0bae 0x416c75280710fce))))))) (q (q (q (q (w 0x201446c850f0e6a 0x101c4bf882f11ca 0x34c08f80dd09c2 0x373c460497f9da6) (w 0x200c39a85650a16 0x2422460c8131012 0x44bc6e7886b0c46 0x31c44d884f11aa)) (q (w 0x2ade2b9811f1da6 0x15cc2858dcf117d 0x222c4158336917f 0x31c55b8735117e) (w 0x346c8504ab79da6 0x2de637285731176 0x9846178fe3070d 0x5a5ffc7511d6a))) (q (q (w 0x3e480d866313b6 0x26dc20983d10792 0x13a4255857d09ba 0x2ffc01e804309da) (w 0x15cc2fc81cf0386 0x3e62639c6bd0dca 0xe143a58cef8616 0x217c12f8065070e)) (q (w 0x32c06b812918e6 0x23fc46488a51122 0x47c4bf88c1156e 0x41c76980c701a6) (w 0x23546e78b82956f 0x227c5ca895698e7 0x15cc6398735117e 0x215c4524c73855e)))) (q (w 0x25fc4608ab718e6 0x3b4c063811f01a6 0x281415788de90af 0x23447d188be91bf) (w 0x237c42b891911f6 0x47c06384e11182 0x215e4bf8ed301a6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,25389360799403214108672004),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,6789194545579405975685),(29,9298190447976543060101),(43,13825794191),(72,348491185552452443357410465542111798919196),(97,117661972979867),(103,19275834390309587845536539256186642438),(110,16979255381),(112,26642915369),(122,116560313417877),(124,130857387475110),(136,38387564196345628800327733),(143,1139537711398379607),(165,995412076687171719),(183,9408852910117402280048),(184,1144000075715485717),(185,1148557008569901229),(186,1031445275377049801),(187,9445872495206566863053),(197,454892702778163205),(198,10773348923201055662084),(205,828761848849604741),(207,1062975419295572101),(209,810742502202318980),(210,1026919682631073957),(211,68915560935102388437680260),(212,1026919682631049348),(220,10847144907794660253702),(229,74357461319984127709347974),(230,1035923583082487942),(232,292188910518474554870438731817),(234,26940786663446),(237,6936791021115222950025),(246,37479061866046405432614940),(250,5838807047),(252,626473528423020785786737148054),(254,572008833883758630),(255,102266259734690),(270,6510272597),(275,26941189210134),(278,531454995955310607),(280,8117540287063462060180),(284,633901169285962898889598427296),(288,9076626847213997645974),(289,5172633490890096238072543470485671),(293,16040902799),(300,18611017558423014092934938014148599854),(313,864796143695265936),(326,837769598330101906),(328,32988905898004),(332,69827176415294),(337,8302025743298712903840),(344,34088551759894),(345,47833453936695),(348,105007051751446),(355,68725315903517),(356,855785096552431766),(360,5704687638),(369,30830486416546749686554628),(377,1004367593928802326),(379,100067639189659),(380,1108009767241474203),(401,37478951172067865758367772),(403,77077322904561673680732317),(405,851279847053607069),(411,631425893117043754574095335581),(417,1139514621251829917),(438,1148524020670759074),(442,1148522920622260386),(445,628947895979257966596365402260),(452,77078355922229802355146912),(458,636375536251859229494211821730),(462,77078355922228152618000549),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,454910297112125460),(478,287229897544357173685978824710),(479,68726255427661),(480,15436677192),(493,1031444175731146949),(494,954875284611965060),(495,1026932878649892996),(496,71637267500358471861739718),(501,31133160660864922755940356),(505,1071983718800367782),(513,963883583378350214),(514,1035941177416278150),(516,69825498636373),(531,33853243727976240702349328),(532,224306412503116),(534,923326993851793540),(536,932334193106534532),(538,986377388634980484),(539,119860593524899),(556,5839069191),(573,563000534513369133),(584,109957673000977),(609,981902380739747986),(615,50583239688212),(628,51682885550102),(631,108313439240333),(637,999917878962077846),(640,1013428127551529110),(653,35667591764660558150385714),(654,522469789684899860),(655,4612109407376003186714),(662,626465669814938012734572437652),(663,5071174397523272421231499501068471),(681,9335083933376122888361),(712,436900845800972297),(726,633902378470275643323539177662),(728,5192925800084979504328948749828302),(738,9335178524913900683425),(748,224307217989731),(750,15436906723),(755,37783212016544552132837412),(762,9335083949870810767524),(765,12885426217),(772,8412688192242479177875),(774,572025879535558743),(793,563017029469773901),(794,1139540463197888669),(795,8449599696438547423365),(796,1144052860663316666),(801,6235747184616287993876),(806,9335119974269313196165),(807,138554371768492),(808,130307430383788),(809,138554371571884),(814,126452360929359),(821,139654017630414),(822,131407076245678),(823,139654017433774),(828,68725651431484),(829,3320765255823988736044),(831,572019281391935567),(832,69825297104947),(837,4686036009552672604239),(856,454914145604223049),(857,454892702778335252),(859,7969961830873688367239),(864,572024230469492830),(868,255033179546539802133392408580),(879,563013732344012859),(881,69826907979835),(887,9076816018191502762162),(888,1148524020133961878),(899,8486511128057385246741),(909,69826371108926),(910,76473265944715673285705885),(919,1153061708313116862),(920,76168082542351770517651476),(930,213856219611140),(931,8523276326),(932,216055242866692),(933,218254266122244),(934,563017029335293981),(935,213858904293420),(936,222652312633348),(937,224851335888900),(938,7748447747163028619411),(941,3318025),(943,15089787958355189424134),(944,69825498669085),(945,3350811),(947,3219749),(948,3252517),(950,3350821),(951,3186983),(953,3252519),(955,3350823),(956,216057927548972),(957,213861052039244),(958,217707194990636),(959,216060075294796),(960,222105241501740),(961,224854020571180),(964,19345063877848428137775132),(966,391852204606545927),(968,77380587521266241387331744),(969,436899747228983351),(970,3252549),(971,3318085),(974,3252551),(975,3318087),(976,2576143347552223292979817356795926),(977,37480242601799905253621788),(978,222657145061452),(979,217709342736460),(980,3318097),(981,1819489987813892140),(982,756685010740740136),(985,1026900988382969956),(987,1867944),(988,900800198816596040),(989,109963377033257),(990,954843394345042004),(991,864771401797632064),(992,33853944789819433645621292),(993,277331515718200808123054522372),(995,33854018585810625662386222),(996,277332120254906584634660798468),(997,1134987379439861884),(1000,1143994578694602878),(1001,80273342496880),(1002,963850593599782998),(1004,657604719426961424),(1009,8523251547150365327510),(1018,7932928714643804070023),(1024,819735405523927094),(1034,69826371133495),(1036,76472860084835697019748486),(1038,77078282130749907755303060),(1040,65289853477490068022427795),(1042,1035908187637710950),(1043,1008886589873487968),(1044,68010194889103056108527801),(1046,69823878703367138647023751),(1048,382843355748802580),(1050,563000536661000252),(1052,563017030409265229),(1054,69822679752751),(1056,81917307691044),(1057,810728206269186100),(1058,77380661434351023514378446),(1060,77380661335251488196714671),(1062,76472859994754360032903313),(1067,76473081445753032232591413),(1074,8707894637619850805385),(1080,47834460635158),(1087,4612208482718910545949),(1092,287220224957064504800886964228),(1102,287220224957064504802296365062),(1109,981897982156210240),(1113,51682885509175),(1114,1040455772025577638),(1115,1040455772025577641),(1116,9408852910117267865652),(1117,1153061709319733421),(1118,9445872513899271258316),(1121,391858251249393671),(1127,33551012273072582468943916),(1142,53332152950839),(1148,1008926177124515936),(1153,68725986926609),(1157,108307734503444),(1161,53332153114679),(1162,1144034165945630846),(1166,4362567735),(1167,463922444504809545),(1168,9335047913926496157736),(1169,15436529718),(1170,1071983720276615343),(1171,6936804533563372576901),(1172,572025880072405054),(1173,69827377741879),(1174,531476438915391510),(1175,6383316631413488566420),(1176,4612208495363965493316),(1177,69825297276990),(1178,77077323026176458423279776),(1179,6510272582),(1180,46733271195701),(1181,46733271162933),(1182,9408812373322977894598),(1183,69827377766455),(1184,130857387319462),(1185,5838921748),(1186,71636714075510014758789289),(1187,1153061708313116883),(1188,102265387180181),(1189,66498963579883003948712076),(1190,67624126308374),(1191,4686004471159463534614),(1192,51682885394454),(1193,76472860116356497841340573),(1194,531458844581601302),(1195,47832917008437),(1196,1153061709319864540),(1197,522468140149022740),(1198,69827377725500),(1199,47834259308599),(1200,47834460635191),(1201,7969952822025367224453),(1202,7969952822025367494789),(1203,32989040255005),(1204,1148557007965921468),(1205,8523358256),(1206,1148557008301424797),(1207,1148557007965921461),(1208,8523427204579471057065),(1209,559606929959856526646206447656),(1210,9076838540038265970854),(1211,8523368657784919367830),(1212,572025880072536158),(1213,46732935602212),(1214,1819524072808611881),(1215,76473081297088064436903989),(1216,53332018757661),(1217,8302007727800893153481),(1218,9445881522749269713084),(1219,1139534415213011140),(1220,9408852905719019782279),(1221,572010484829003831),(1222,1148557008301686972),(1223,126459139850336),(1224,69827377872958),(1225,1040457422434017446),(1226,1112492474403037332),(1227,869296994543542434),(1228,30240126828564),(1229,30240126607365),(1230,12819243073),(1231,68725181653069),(1232,846777897163399315),(1233,959370087072440467),(1234,7933005284632488460420),(1235,9445872513898734166197),(1236,1013430876867567764),(1237,9408695262688423854230),(1238,279803768650418379005580656684),(1239,69824827285557),(1240,9076653869361651695763),(1241,9445872513898734067869),(1242,5192923322692747408753945948192913),(1243,9335025395928627650708),(1244,68727060570157),(1245,7969952819276588228755),(1246,69823350890544),(1247,571989053461507392895953584260),(1248,1071983718196240553),(1249,9334881264245931221140),(1250,7010591510958125162646),(1251,101166412488840),(1252,47834460618772),(1253,572022030372397118),(1254,950360688727212182),(1255,9335052421375286984858),(1256,522464290582978580),(1257,1148557008301629628),(1258,572019281996005438),(1259,9445746396066468855963),(1260,8523301086745796616327),(1261,9224371956933029240979),(1262,869294245496037512),(1263,8523538487),(1264,7932928714643804045462),(1265,968375085894385718),(1266,1040445326731427912),(1267,563012082607030332),(1268,9076816019291618558130),(1269,7969952819276588228756),(1270,972891882211803145),(1271,571992890495352870),(1272,62126769537041),(1273,1031448573777617060),(1274,9445881522749001547998),(1275,3136320334185749331972),(1276,633902377326298265033976938658),(1277,1135033015347019972),(1278,9298226478423836270728),(1279,1139514621721690274),(1280,522450545815232548),(1281,30226466255621554296102916),(1283,1139536614974398665),(1284,1139536614974398628),(1285,9335160511064274591891),(1286,531458844581601318),(1287,571992890495377446),(1288,9224412492627606724791),(1289,240187571441019951737509085201),(1290,7969930299079092478085),(1291,77078356043826442404176029),(1292,77075810226505036154028182),(1293,9334881264245931221125),(1294,69827377856604),(1295,9335160511064878760114),(1296,1026920778988101686),(1297,62128917282889),(1298,1148555905367113890),(1299,68723839246384),(1300,11878801468),(1301,62128917299217),(1302,129757876101284),(1303,98966516178965),(1304,14026547292),(1305,554006532015693844),(1306,9445602263833815408807),(1307,414377898519330836),(1308,9445602263833211363488),(1309,2751643665),(1310,4612100396326712680468),(1311,2576168112700791985351292166348844),(1312,1237012),(1313,563017029335531597),(1314,522450545815232532),(1315,81919790981188),(1316,846777897297813668),(1317,423386197419933718),(1318,1040433780048076967),(1319,563000536660975669),(1320,58035080926042198874169384),(1321,2353007121678672368489553515921414),(1322,4612208495363965493268),(1323,8523296573793340145704),(1324,869298644079460514),(1325,619042261483807790925434208406),(1326,631425591586592153365460287678),(1327,1122324),(1328,1031448573240516772),(1329,9335160511064610136211),(1330,4280027468455894876180),(1331,900805693085909013),(1332,85769423855637),(1333,828761849185280148),(1334,46732801359908),(1335,5704704053),(1336,139654017376430),(1337,900799097895395409),(1338,1139529467276009619),(1339,92368641007625),(1340,121503618965577),(1341,887272903971323924),(1342,4280081520999218257940),(1343,30829305680793252013326340),(1344,4280081520999218651204),(1345,631425892489710327135999434914),(1346,53332622876701),(1347,32989040254996),(1348,77380661434359818600587447),(1349,14966071388),(1350,887272904441110610),(1351,3691053063),(1352,1220630),(1353,9445872506201683009693),(1354,9445881522749001547966),(1355,100063075033111),(1356,6715317457704702353462),(1357,4899110917),(1358,531454996156563478),(1359,1122326),(1360,972894631594008597),(1361,531470389453570070),(1362,4353823444801081647111),(1363,1031448573777313925),(1364,563017031214735452),(1365,3556835333),(1366,68725181423645),(1367,9076653869361650884631),(1368,65289410742128091543093268),(1369,9371909852130196578344),(1370,9224480046622218576019),(1372,12215189558),(1373,4280027464057848479773),(1374,531460493849042982),(1375,69218825493250814065942697),(1376,563017031214342189),(1377,623979815286658158755778363540),(1378,125909249663140),(1379,972895731307806868),(1380,68723839205405),(1381,69827377684545),(1382,69825901289545),(1383,633883637795502616463772221585),(1384,9408979015305954599074),(1385,954848893044170884),(1386,633902376256405123706014400657),(1387,9335065917328211648672),(1388,161084493905996),(1389,4612208482718910226452),(1390,14362534021),(1391,631419243840446821342454792354),(1392,633897540553135672388972970128),(1393,74357239914028594649227462),(1394,9076811514592278274246),(1395,9076770979995400183955),(1396,972895730301067411),(1397,9408965501208202059959),(1398,74357239909522245437104278),(1399,869298643609600157),(1400,1062975421308764229),(1401,633901773084934034738583503005),(1402,5192923325110599020957758645354656),(1403,609126650177158998776142250116),(1404,42540407589477549259031706479166587036),(1405,8523620407),(1406,38387490413869084560539692),(1407,563003285574426644),(1408,69827377684535),(1409,633883637574137181230851162269),(1410,77379554481080115515695264),(1411,77380587521266241387438240),(1412,77379554476576516559077533),(1413,9076838540034976899143),(1414,1144052858179518559),(1415,77380587498735597457416340),(1416,8523251547150365376687),(1417,76473782476078181724102791),(1418,633883637721715641268445642897),(1419,69827377741886),(1420,69827377684542),(1421,9408708773487305965734),(1422,609134509597110200597730304150),(1423,109407246131222),(1424,534852968530387162199607001220),(1425,562997787881611284),(1426,15436677288),(1427,68725987065885),(1428,1108012517093875847),(1429,563005484463366173),(1430,562996688168656916),(1431,51682885672982),(1432,8117540287062857785477),(1433,1022420481855627428),(1434,9408879935013365555335),(1435,1022418282630906004),(1436,1139534415213011092),(1437,9408852906269715513494),(1438,5192923331760982391001969734385824),(1439,1867817),(1440,1026926276680384599),(1441,8449437547608159715461),(1442,9076874545743393079471),(1443,633902378470018916152197423266),(1444,626473526762809314453939830934),(1445,8523251547150365401238),(1446,534850852725456145193412255826),(1447,8523368653936024158343),(1448,122608365330557),(1449,77075810226509984157679766),(1450,77380661402821421431185430),(1451,454893802491289620),(1452,9335065929974743187604),(1453,9408970012501860516002),(1454,1139516821281816738),(1455,8449437547607555735699),(1456,534855084039827981211637301380),(1457,7969930299079092404295),(1458,9298059818841827450941),(1459,77075810226508334890238102),(1460,309519165997544756919897989124),(1461,1638441),(1462,77380587570812985120686244),(1463,8523358268),(1464,15302557813),(1465,292182262348916477983153790980),(1466,222657480679500),(1467,1035926878865449012),(1468,633902378470208083279465431197),(1469,62126769553425),(1470,12684107831),(1471,531472588476923942),(1472,15302295604),(1473,17047519358),(1474,15302311990),(1475,15302459505),(1476,125357748830262),(1477,16913301628),(1478,15302557780),(1479,1884261),(1480,810733703222796349),(1481,522466313918402277334697787524),(1482,900819985864597567),(1483,5192923331761314540496532849467602),(1484,125357748813876),(1485,68723839262749),(1486,35737819324445),(1487,9371986446864738533545),(1488,77380587377132908953485472),(1489,9334921796642577686697),(1490,846777897163571333),(1491,62128917282893),(1492,130307430523045),(1493,77380587620352029118365877),(1494,9076766473646993752159),(1495,1837521980522930254),(1496,9445881522749001416894),(1497,4899110929),(1498,869296994543485073),(1499,7674638256168252833812),(1500,218256749289476),(1501,8523620444),(1502,7121289990348714803263),(1503,64875347238962),(1504,450580),(1505,1837530776884428881),(1506,64079746868077093224218708),(1507,9261373529272213880982),(1508,1946222597),(1509,6510313563),(1510,572022030170832951),(1511,69826907979831),(1512,7674638256168252833814),(1513,69826572197929),(1514,62126769537065),(1515,5704491030),(1516,5704704029),(1517,522468140417458196),(1518,47832917008403),(1519,64875347238931),(1520,696339),(1521,6510305365),(1522,1837530776884445269),(1523,450568),(1524,8449626720235536687237),(1525,9445881522747390746814),(1526,869298094457921700),(1527,130307430523052),(1528,531470389923471382),(1529,77380587498728999716487330),(1530,62128917225549),(1531,74357129229059453252870342),(1532,4362526768),(1533,222653050953734),(1534,65289669037080275546341511),(1535,2292090568225295956429043474153476),(1536,9408812373322977894601),(1537,9335025395928628043977),(1538,1153060607123431581),(1539,62128917282895),(1540,64874877435942),(1541,62870636594536924620849285),(1542,139653413634174),(1543,8523287566048020906046),(1544,1148557008100139191),(1545,9076667383459068944534),(1546,348491185126494597327568999548712610168982),(1547,69826908004411),(1548,65543),(1549,3689691127350883926025),(1550,4899282966),(1551,76774722469722402436710526),(1552,68725986992208),(1553,6510215247),(1554,1837530776884428879),(1555,1825610005946730888148992617971740),(1556,990910679573217301),(1557,990910129817329812),(1558,8117535783463566090397),(1559,4362461201),(1560,563013731270271035),(1561,563013731270221853),(1562,572024230804594735),(1563,572022030170726447),(1564,1148557009039663292),(1565,33853243727977340482420752),(1566,8523395679932775022793),(1567,869298094457921684),(1568,9076798001594171465878),(1569,9298127387684947132540),(1570,292768064330915862),(1571,563013731270271021),(1572,869298644079050780),(1573,1139516820879220884),(1574,14610258205025279508553),(1575,9445881522748330090677),(1576,1139516820879220900),(1577,307037240588845604124800106500),(1578,9408695262138332397718),(1579,314466089897991988142162911241),(1580,77380587498735597255950484),(1581,69825297129531),(1582,1157565308946219072),(1583,1157494381789184064),(1584,1071983720276877513),(1585,990910129817288852),(1586,9445872513898734149697),(1587,572024230804987983),(1588,108312969494662),(1589,4899282964),(1590,8389140539),(1591,74357461157846294518423702),(1592,1026940575633997924),(1594,1040449725718405270),(1595,69827377766462),(1596,7932969250889076744342),(1597,76170185763930494244798588),(1598,1220663),(1599,8117535783463230546077),(1600,6375858196),(1601,972895730300346391),(1602,623989487689483388551901184148),(1603,3691323409),(1604,65894390187793823386845316),(1605,32988906012692),(1606,33853944789827131770781740),(1607,15053047628335000698926),(1608,68725987065941),(1609,74356907868128918664650844),(1610,68725584339004),(1611,1819489987478298665),(1612,69823350833199),(1613,125358687567913),(1614,981902380337037398),(1615,9408947493957323702462),(1616,7969961829224622252167),(1617,65289853509026811628535944),(1618,522468140417458244),(1619,959372835784401053),(1620,9408979023553500029150),(1621,1040453574143418569),(1622,8523368657784785150088),(1623,4353895502396998885398),(1624,74357129233564152391712914),(1625,1824027674583752780),(1626,1783495277937418316),(1627,14831853662),(1628,680108421429256274),(1629,53332622778385),(1630,103366442524835),(1631,1130504673687797908),(1632,8523395679381877997718),(1633,9297978721614351212598),(1634,959366236432547868),(1635,119860593524848),(1636,9335047902374241239068),(1637,7859209291242790887558),(1638,968391031363379333),(1639,563013732344234075),(1640,68723839205421),(1641,5132058759699407531524040141357188),(1642,972891882211819653),(1643,7969952822025031950483),(1644,4645119983101873238202779488133202),(1645,77380661420849021262217422),(1646,1153060607526084765),(1647,65289669010057028514799751),(1648,7969916788280344584325),(1649,1144052860663341242),(1650,8191327264457543311495),(1651,69823657410009289765077124),(1652,66498484090639526938181777),(1653,64382089111547529435299997),(1654,139654017458350),(1655,1783461190794977333),(1656,68725181661213),(1657,35737819275286),(1658,30239925518358),(1659,1139536614974202029),(1660,14905261979071758606377),(1661,64875548565557),(1662,1067478469435760772),(1663,6510207049),(1664,157909629654286698483545790378371950616637),(1665,463906499438460975),(1666,563017030878896181),(1667,828755251309903921),(1668,77378373722800370482413725),(1669,74355948497810652570968233),(1670,1148538315999994054),(1671,4362526758),(1672,6510313559),(1673,7859218307238809895077),(1674,69823350931511),(1675,828762947890700311),(1676,77379554490087314904653984),(1678,9335065929974743072916),(1679,860289795288826018),(1680,12885499968),(1681,1638568),(1682,69827377766429),(1683,9408979023553499766974),(1684,62128917299273),(1685,62128917282833),(1686,15089828495700107870212),(1687,51682885673015),(1688,9224480048822248685746),(1689,69825498619933),(1690,69217792390001096586739844),(1691,51682885648406),(1692,9334921799940239065116),(1693,69826572460105),(1694,42373057341170530489616977655539933334),(1695,1139512421825306709),(1696,6510272592),(1697,950324398870159382),(1698,572025878461734974),(1699,9076770979996407218326),(1700,6678478045741919027240),(1701,557139516457718221803860828308),(1702,7859128219301800099880),(1703,1148557007496159389),(1704,8707894651362471190696),(1705,40133650972689),(1706,1139534415213011077),(1707,633902378470036933849577357485),(1708,1153060606586691772),(1709,77379554481078465979482257),(1710,1144006670839177256),(1711,8449622216635707965641),(1712,77077544414110445611589794),(1713,9445872506202488479932),(1714,8449437547608159789189),(1715,531458295094239270),(1716,68725987041367),(1717,47832446959624),(1718,34088551882774),(1719,9224480049372071608498),(1720,990910679573217413),(1721,7268863942938726662278),(1722,3557007382),(1723,544758000333963606812479692934),(1724,68725987008541),(1725,8117540287063193264261),(1726,9076870067985174880457),(1727,1148544913740783817),(1728,9408979012556504359090),(1729,53332018856013),(1730,9445881514501254799550),(1731,8523368657784919343254),(1732,8449559153044570308740),(1734,9445872513898734166173),(1735,69823350825001),(1736,1008911878170869847),(1737,8449581680390569533588),(1738,9335178530960543547549),(1739,531476438915366931),(1740,563013728652902429),(1741,1040457422299799716),(1742,1062975420436652196),(1743,77379554490087314904318097),(1744,9076770979996205965462),(1745,64875347238965),(1746,972894631594926228),(1747,8523276341),(1748,77379554490089513994952861),(1749,9076798002144061571207),(1750,130307430326444),(1751,69219342056134121580953732),(1752,4899127313),(1753,9408979023552627589310),(1754,1139528917520589001),(1755,1040401338749927479),(1756,986407079945396372),(1757,1130525566757953671),(1758,62126769496081),(1759,14831853648),(1760,10134134813),(1761,68010268698602297154412704),(1762,572025879736934462),(1763,572025879736934455),(1764,626473528496897839022126473280),(1765,2751627281),(1766,46731995881489),(1767,8449622216635707891860),(1768,990910679572709523),(1769,544758000333999643855835906182),(1770,8449581680389965119635),(1771,127008962543780),(1772,1139534415481462938),(1773,9335178524913699397813),(1774,571992890830938160),(1775,9408852908469007302810),(1776,1153061706366836926),(1777,9408852908469007327386),(1778,4990022473165680938140083596443780),(1779,1153060608667254995),(1780,1148538315932745878),(1781,1819516376227233845),(1782,571992890495377430),(1783,138554371571901),(1784,9076798003793396162695),(1785,4612208471721847963684),(1786,129757741613093),(1787,67405584369311056089612424),(1788,8523301086745326813319),(1789,4612208489316181753924),(1790,9076622340864584368191),(1791,9076798003793396162710),(1792,9408979012007084171447),(1793,1819524076029878325),(1794,8523224525001905701000),(1795,7932955736241568268438),(1796,9335065929974743187652),(1797,1148557009039925461),(1798,8523224525002509721750),(1799,806208109000695828),(1800,828762948898160788),(1801,98967322140813),(1802,846777347407683732),(1803,1031424932129874068),(1804,7416419872882549883013),(1805,68723839320117),(1806,65289853509024612403519621),(1807,2535548814156867580247910194921476),(1808,981901280825409620),(1809,139654017433777),(1810,1031430430090764457),(1811,8523251547150365376678),(1812,47832447107091),(1813,1148548762367180998),(1814,71939609680760917881831558),(1815,1837528577726980174),(1816,887308094182588581),(1817,1040457421293019305),(1818,240187571441019956135555612716),(1819,563003285440069692),(1820,959366236768223379),(1821,1013429776953188487),(1822,1884233),(1823,423386197889835030),(1824,51682885484599),(1825,77380587633858430155210914),(1826,1139532209276231701),(1827,995412629462950000),(1828,64877494984786),(1829,1884388),(1830,8449626711987856973988),(1831,51682885427238),(1832,12027736547755672788998),(1833,139652338819167),(1834,8523538497),(1835,74356059178275094828277929),(1836,828759099802157065),(1837,828759099802157076),(1838,66498779238544706290983045),(1839,14966988897),(1840,1031442526463664276),(1841,1139548160517701693),(1842,1867976),(1843,6789217067426303516838),(1844,1040429932092973222),(1845,8449626715836416032917),(1846,1148544911861473446),(1847,4612208489316315996180),(1848,15436513332),(1849,14362787959),(1850,74357461319992925010313350),(1851,139652338819164),(1852,6789194547778630516869),(1853,8449599694789079015572),(1854,9445746396616225054880),(1855,69823804974946435258982534),(1856,9408879915220948369577),(1857,30831113605845255811284996),(1858,9076838540037326184583),(1859,9076653871010986516646),(1860,999917878961578119),(1861,1040455223679312073),(1862,8523726935),(1863,7919591511),(1864,1130524467044843668),(1865,572017629976780822),(1866,30830486416546749686530052),(1867,34088551882790),(1869,69825498677335),(1870,1013429776952729733),(1871,9445872513898734256301),(1872,4686004472810408910927),(1873,1022438075987951764),(1874,712712),(1875,6510329933),(1876,64381498707634834069553192),(1877,191870819483724),(1878,307037240588872628475169177628),(1879,64685390401004481809137736),(1880,2140029502323630850052),(1881,15302098972),(1882,21762140573662811898560516),(1883,30224768984008543076139012),(1884,2028451434957481460533086279319558),(1885,3320765255821304053764),(1886,1819489987612565545),(1887,999917878961954963),(1889,66801121450496542247518344),(1890,65289853518034010883276933),(1891,828759099802173573),(1892,1153060608667254963),(1893,116558701961237),(1894,8744747577974843482260),(1895,9335065932723455115348),(1896,9445800424966601416864),(1897,712724),(1898,864795044384989340),(1899,218254601764868),(1900,454899300049502253),(1901,846777347407683748),(1902,9076838540038265684103),(1903,1040455773166313607),(1904,1783478785128718412),(1905,66498890031625530464845957),(1906,8523538514),(1907,74357719596934552016576681),(1908,1022421581367271574),(1909,1108016365720846375),(1910,1071983720276615337),(1911,4612208489316181753876),(1912,3763527634444456624148),(1913,30830929165428868883472390),(1914,1112492474403037317),(1915,122601385664567),(1916,56629010030633),(1917,46732801130504),(1918,8707894617271704395796),(1919,37783101318059662709833774),(1920,463922444504588329),(1921,69822679662614),(1922,11208220727),(1923,91817140215858),(1924,77380661434359820144066734),(1925,4353854987594686193683),(1926,9408979015304142626978),(1927,7342691439533838475398),(1928,5839069225),(1929,28715308994614063085436932),(1930,77379554490085665703985309),(1931,995359295028215876),(1932,46733808074805),(1933,9076653869361651949734),(1934,1842007985816510510),(1935,309512213530320782689804173358),(1936,609121813809495950301142949908),(1937,30225285519868054475153412),(1938,563013732344225877),(1939,851250152923914288),(1940,1112492474403037348),(1941,1035941177416278183),(1942,8302007721203017588872),(1943,563003285440045109),(1944,572025879938302012),(1945,64877696311378),(1946,2140070035821533782020),(1947,3691151379),(1948,563013729055580196),(1949,11207712823),(1950,69827377504309),(1951,563013731203326020),(1952,2271810629665761341916591130017801),(1953,382837857251065897),(1954,405370700942639145),(1955,68010268698602296885641361),(1956,34155733477832074415423532),(1957,247615211824315199224088666133),(1958,2353007129840065493153653249900616),(1959,143617668984422448746939432964),(1960,19647295310230786880356356),(1961,1837537375027994718),(1962,224855966539780),(1963,563013732343963701),(1964,563012080190865453),(1965,47832446869511),(1966,633893310382813301946463813777),(1967,30829748429675369062522886),(1968,1220695),(1969,103915861745684),(1970,1819524072808636460),(1971,15089900570890291265540),(1972,5839052807),(1973,8302030241949530955840),(1974,76472380379407893694480530),(1975,53332153114644),(1976,626466576952146184164456439976),(1977,454899300049461268),(1978,1008898681883779112),(1979,123314713682215924019118158),(1980,66498041341741466231685172),(1981,76473081517817778801025186),(1982,77380587539282836839481501),(1983,55617340012335922936791142),(1985,8302016732800856170608),(1986,819754093932625941),(1987,137997232824385),(1988,9445872513899338244253),(1989,9076838540037124972679),(1990,74356059178275094828253334),(1991,292763115857453076),(1992,1148522920622260288),(1993,1783494178157273166),(1994,77075773310498890396647488),(1995,9335047906772287815708),(1996,217707664891948),(1997,35738289135645),(1998,2352974933726272281625089223614484),(1999,67707963033333395198836788),(2000,105011884179550),(2002,1107989974287311011),(2003,981897982156275784),(2004,9445881521098123124919),(2005,2662693),(2006,9445872502353862172873),(2007,77078356093389130800840861),(2009,631425892895669319290288210022),(2010,129757876101316),(2011,270245116042616837),(2012,563013732343971891),(2013,981897982156128310),(2014,9298172442926567202940),(2015,9371959419221405409406),(2016,1035947774888738918),(2017,65289669010057028514947217),(2018,1157565304919687264),(2019,9408708777335999340706),(2020,77380661164108104280064160),(2021,58337644489923968843964578),(2022,8302030241948725649460),(2023,981897982156111924),(2024,1476534279),(2025,2751643655),(2026,9408978994412616229012),(2027,981897982156013608),(2028,1842018978315280401),(2029,77078355922229801415622816),(2030,563009333223759925),(2031,554006529867948068),(2032,19275834340792590995299066704159719430),(2033,1819489987679658030),(2034,6198808639032118452264),(2035,1008905279020638229),(2036,4612208486565724725284),(2037,391858252457369607),(2038,101167217795220),(2039,98963563388949),(2040,1026919677798555669),(2041,77077322904560024413290653),(2042,1040457421158785193),(2043,77077322904560024413290656),(2044,9445872513899271258321),(2045,5172623571047844377542671662915746),(2046,9408852893623184072861),(2047,5838905373),(2048,1819524076029878332),(2049,1031427681043259561),(2050,981897982155915292),(2051,92369446150165),(2052,37479061875055253954797596),(2053,1067448230785368200),(2054,1040457422299537541),(2055,869299743725289634),(2056,1040432131384615062),(2057,62126769496111),(2058,9371986422125726867606),(2059,10847144917140509089798),(2060,5132014198391870860210784898973858),(2062,8523251547150365376681),(2063,869295345544487036),(2064,619027450555899340452879679642),(2065,55617081717386495295406100),(2066,8449478080004202184840),(2067,224855832305670),(2068,1153060608063275196),(2069,35737685041172),(2070,54710461162168716744695956),(2071,4686022498755535159343),(2072,4280135550448905371693),(2073,4686022498752313917487),(2074,162184005533772),(2075,88255274563518880117227524),(2076,5922750836580503042455890636734468),(2077,76775866384068989785850022),(2078,633902378470293655521213210786),(2079,936859236700323909),(2080,1008892086827327573),(2081,1008892084881104917),(2082,68010047270111171421732997),(2083,76775866172376166591283348),(2084,32945590042491546430193692),(2085,7416419876731041906833),(2086,477900472504155614534926876822),(2087,1139536614974136489),(2088,572010484829167671),(2089,30830929165428868883472393),(2090,58337681405931764137042065),(2091,74357461319976430255505543),(2092,1108012517094113391),(2093,1139534415614607388),(2094,2576145824943459102222158882209812),(2095,572022031244574771),(2096,6936804533563708219540),(2097,1013431426018943123),(2098,563000536661114948),(2099,21762140668239504054755332),(2100,4280027476150395764741),(2101,30829305680793252013350916),(2102,77379554359464781218594973),(2103,824258248550875200),(2104,9408979015306290381007),(2105,8264843975289668870229),(2106,9113723000093628866729),(2107,810727102663262230),(2108,68008718906355283084607510),(2109,9335065932723052249140),(2110,40133650972679),(2111,127004733988935),(2112,77077839584549018143350918),(2113,77078245480481431733387407),(2114,1062975419631083653),(2115,3136216737647807332357),(2116,135805055565988),(2117,1112515015532159109),(2118,2069021206831636285093404989341700),(2119,752166012648308758),(2120,37782363340203724858834988),(2121,2398360480549229871108),(2122,1328615222764298316),(2123,9371986446865275478185),(2124,76775312972716488426594454),(2125,2028451434957481429006239620284422),(2126,5922750836580945777829956307550212),(2127,1148544913941913775),(2129,9371648620261259255829),(2130,69822218352273219801628804),(2131,9076838540037729099942),(2132,9408979014204631015586),(2133,5192928284428645743144262272819362),(2134,1148557007965921437),(2135,9445881522749001294014),(2136,77380587377135658604675126),(2137,3579087231799477313542),(2138,103907405889556),(2139,1139511872942481555),(2140,20605326087139887136215495552870170628),(2141,9335083938325132976273),(2142,1031448572972146821),(2143,9076838540037124710535),(2144,77378373754336014710988969),(2145,11275567132),(2146,8523251548799699968166),(2147,7121280983148990349448),(2148,17046683689),(2149,17047027838),(2150,4279914870218672152617),(2151,1376419),(2152,125359358877792),(2153,15302656096),(2154,69827377872990),(2155,15436415078),(2156,12080971828),(2157,1130507972356915350),(2158,1040457421158686853),(2159,1040457421494231173),(2160,9372054001961546399910),(2161,76473081355682694657548450),(2162,76471679394125893476884642),(2163,69826572460049),(2164,19275834390316237638534209163440996356),(2165,68727664771132),(2166,1139527816062607517),(2167,1013429776953188485),(2168,4279883343371408932869),(2169,571997516569438505102979907734),(2170,14831853655),(2171,1819489987679600669),(2172,756690505009790997),(2173,47832446976007),(2174,1035913683047981077),(2175,1842034374364053553),(2176,544753163818933820264635596944),(2177,1376359),(2178,35738289037329),(2179,15033172009),(2180,15033761888),(2181,139653413142654),(2182,954878033323925636),(2183,69826371108929),(2184,77077544220451813343961250),(2185,77077544224957611994587298),(2186,1867939),(2187,13423263798),(2189,631423775873356776761120276630),(2190,522450546083667988),(2191,4685692235692474026296764409765910),(2193,423386197420032007),(2194,344407464538161138240792276410020205502612),(2197,1026930679089078336),(2198,423386195205103623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724649,get4 s2724649 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724649 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9c2be81651eb9 0x1384021806309d2 0xe1c6778384917f 0x22fc3a58bff04be) (w 0x24445081071d4a 0x2384366873520b6 0x215c472880511b2 0x31c06e84e112fe)) (q (w 0x32c06b80d3023e 0x10c5ff40919da6 0x73c42bcea5126e 0x10c2418ef2917f) (w 0x24dc2dc8ea70252 0x138472981071d1e 0x3a52460c9190bf2 0x18ac46048df8906))) (q (q (w 0x24408f86bd1232 0xd447ad8a7e9183 0x401a4bfc129056e 0x2b443ff862b117e) (w 0x203c3fb80cb01ae 0x3cca3fbd0f501a6 0x14444db84ab0d7a 0x31c2d984e1080e)) (q (w 0x3b4c04888c10fee 0x13b42c282e2917f 0x402c32842e389d6 0xf2473683431b2a) (w 0x13744db8e7b0826 0x237a502c5730dca 0x4a42dc88df8086 0x17e455bc589126e)))) (q (q (q (w 0x26dc20b8a0497ff 0x350a502c57309ba 0x23445028c738b12 0x70c35e810717fe) (w 0x208c42b884697ff 0x215e6a781cf17fe 0x13842888c73136d 0x237c49b4bff8b66)) (q (w 0x35c55b48df9a82 0x109a55bc1070196 0x3a3c49b8a3b1d4e 0x219c08385891a82) (w 0x31c2fc8857156e 0x1fdc45f80cb01ae 0x1af44608ed30122 0x144473d87b6884f))) (q (q (w 0x4a417184ab136e 0x1af42b985b309c2 0xadc46f889690af 0x1a242558a050356) (w 0x4a403082e3138e 0x215c08386bd0bf2 0x109c16e810717fe 0x35c06385f90d7a)) (q (w 0x2443fb8d4f0196 0x109e45f88c11da6 0x42e23fbc8df1d49 0x4a42dc8ea70086) (w 0x162449b8e8f1a22 0x238435e8857820e 0x35c06e86f3084e 0x2fea048c0911da6))))) (q (q (q (q (w 0x1e043fd857d225a 0xd5c12d83370e5a 0x3a944368349069a 0x1b9448e8383070e) (w 0xbf439a81070d9a 0x1594568886f131a 0x220440d80dd10ea 0x24408f88851da6)) (q (w 0x1c8408e82d2866f 0x12ec45b860707f6 0x70c502869f0d36 0x1fda213cb790d9a) (w 0x109c3fd80c901a2 0x21cc86c88b310da 0x1384568886f1a52 0x21d476980c70bf2))) (q (q (w 0x47c44280dd1036 0x220419b88790b12 0xcdc43c90f50122 0x1a54302411f8122) (w 0x12cc27543378d1a 0x1c8625a8f0a884f 0x3a9c2dc87611899 0xd940d68a0c8fef)) (q (w 0x1c6c58584e6917f 0x277c43648c19266 0x1124237801291bf 0x28167c3870c938f) (w 0x382255bc783191d 0x18ec5784b0b87be 0x2a263688a8895e3 0x2de62ae84b909ad)))) (q (q (q (w 0x203a5ffc0d31285 0x22b46a78c4d9ffe 0x323e13b8cae98e7 0x32be348869f0595) (w 0x34c09280d31f39 0xf9c42c4cef8d52 0xf9e08984e91e02 0xa92647c10d191d)) (q (w 0x1a8268dc2db031e 0x5fc21b8d438972 0x3c426e4d8b82fa 0x5c00680130766) (w 0x365632383db086e 0x1a8426e80b70519 0x39b62b98d8c851b 0x135a74cd08f0c15))) (q (q (w 0x3ffc3fc4ec18d2e 0x44c1b38e3e9de7 0x3c067b08c4a9c7f 0x3c2e2ae856f11f1) (w 0xa92799c3731b09 0x5e40be833505b6 0x15946b88b0a9ebb 0xcd416d90749617)) (q (w 0x19a63348f329f03 0xa921e0ce3d0781 0xb6c4d381970d32 0xbcc5d84f33866a) (w 0x31c26e86910956 0x1af44ab8a870692 0x12642e642f3821a 0x1cba7cec50b1f0f)))))) (q (q (q (q (q (w 0x2cc0784fa38cda 0x346c3288d629f63 0x159445e8699066a 0x142c24f85cca00f) (w 0x24e3ae8092a017 0x175a3aec5731011 0x1c347fc901b872e 0x5dc80d8d58a0eb)) (q (w 0x41d434b8b0b09ae 0x379c70441778aca 0x2c2e2b283db1b2a 0x4c6cac4370765) (w 0x29d431b86971f12 0x15941ed8b0b1c12 0x2c2e368888c8c6f 0x24426f3c5a720e1))) (q (q (w 0x120421449af935e 0x3af687b8ebc9c13 0x121c2a3c5470b75 0xd4412883849f13) (w 0x247c51f4ebd9d7a 0x3d5248fc4b30dc2 0xd3c7cd4a3f81a2 0x3e6e72a88fe869f)) (q (w 0x372a80dc1070f41 0x161c71f4a3f947e 0xa046a185ac9c7f 0x3a826a1c6e50da2) (w 0xcec7794ea18d7a 0x344c2884ef390a2 0x316426c84dd0432 0x1b9487a870ca0e3)))) (q (q (q (w 0x218a847c91920eb 0x21544358f0d2206 0x31cc44050a1902e 0x42e64568919066a) (w 0x39ea87ac0c71cf5 0x18b485c51199ec2 0x41d686590752142 0x3bce42a83351de5)) (q (w 0x1bcc7ff8e8f1d59 0x3a8475385b701ba 0x42862c386bd0b72 0x428408f8b771d19) (w 0x215a850d075066a 0x34635e8ed301a2 0x17ee77990a10bf5 0x14cc38686972231))) (q (q (w 0x161c69488590b6e 0x31aa779c86710af 0x30a646885111852 0x1a5c61484072035) (w 0x16e475385330e1a 0x3bcc2c384e10b6e 0x30a63db90750bf6 0x1c3434b91191199)) (q (w 0x47c7b090709de7 0x1a5c36c86c11de6 0x16dc29987110e1a 0x1edc2708c291a52) (w 0x30a62fd90750b0e 0x1c32779c1c91c4d 0x19546be4ec19d82 0x1b0438a88ab1152))))) (q (q (q (q (w 0x191c34686d90dce 0x14cc388870d2052 0x1af469485b7113e 0x17ec61488ad0b0e) (w 0x3ab22fdc7b720ea 0x16b428a893708be 0x16e475383490da2 0xe0c44b8cef0b6e)) (q (w 0x24341c38c8f04a2 0x13843798881023e 0x30a643386bd01ba 0x43452581d5070d) (w 0x12e42f484dc83ab 0x2d1c2d6829f1a86 0x75444b86d106ea 0x138445d89591852))) (q (q (w 0xbf448c8867108e 0x162465b87b70bf6 0x1e9448f849683ab 0x3a9c7b28ea10f52) (w 0x95c12e83830b72 0xbf42c386bd070e 0x7562fd81d510ce 0x3b5428a81431d59)) (q (w 0x1b448578f091fae 0x2564179864710a6 0x3a9c1a485330906 0x47c1c185b70b72) (w 0xdfc06e86f310a2 0x34a442c83cf05fa 0x301406887f884bb 0x21ac2c486f304ba)))) (q (q (q (w 0x9760ea85fb0f6e 0x2f5442891030221 0x1d8412d8f488223 0x8841c38c5b0b72) (w 0x44460289ff0ff2 0x2f5440b825d0b0e 0x4460ea82fd0bf6 0x161c2db85331409)) (q (w 0x7562fd8111211e 0x1c342ed8d7f1241 0x440c69186e521ae 0x4443db862d2196) (w 0x2f4c42b425d83aa 0x17ec08881d504ba 0x1eaa088d1090f6e 0x7561c3838304b6))) (q (q (w 0x2dca12ecd2910b1 0xbce35e8c571792 0x16b613a80fb1355 0x15522fdc4890a8d) (w 0x28fc61d45559d56 0x3a8417984290f42 0x161c3b08ea70b72 0x1ac7aa42f398be)) (q (w 0x1ea63908d2c8f43 0x494094806518a5 0x1ac5e447ab9eaa 0x120c5e187ab10af) (w 0x1ac55547ab8a72 0x3240328752923f 0x215c7aa81250252 0x1bcc62f85fb0852))))))) (q (q (q (q (q (q (w 0x26ae2c385850afe 0x342502cea10b71 0x47a068c8670de6 0x4344318853194e) (w 0x12cc37084eb0d82 0x28142db85b91d5a 0x21ac35e80dd0de6 0x219c27087371566)) (q (w 0x3443fc85b30222 0x1cdc5598ea710aa 0x16cc08884e110aa 0x1c54119866081a3) (w 0x16e43d582f28cc3 0xbce4d586f30b6e 0x1eae75684b31c91 0x3743798c5f0906))) (q (q (w 0x28143d549ab8d7a 0x1bcc2db85b91356 0x34417986bd01ba 0x3462c485b30222) (w 0x34606885891d4d 0x39ea15cc1ab0571 0xeca14dc6a10536 0xa6c25d84b90026)) (q (w 0x17bc6bf90bd0e06 0x1b346cd811f140e 0x435c1e786e50bb6 0x4448818d230e82) (w 0x3441bf87b70b66 0x14e45e140d1a19e 0x1c6a088c5b90b6e 0x404c87b429b86d2)))) (q (q (q (w 0x222a179c7a503aa 0x43dc0ea47ab9c2e 0xf8c2728e9883ab 0xbce2fd82f289cb) (w 0x26ae06b80cb0ea5 0x3b842dc840b09d1 0x14e4629440b9f12 0x16dc75384e908be)) (q (w 0x122c2a34a058b72 0x102c03a8a051dc2 0x3243a587490eb2 0x1e7c3ba440b803a) (w 0xcfc7fd89fe8a8f 0x1e7e368828105ae 0x281603c807f0fa5 0x10c20584b50009))) (q (q (w 0x49427584e9003a 0x3e92205c1070252 0xbf43cf83830692 0x2d9a3cfc2d70da2) (w 0x32f4063818f1482 0xa043cf8e151492 0x65c628479f85ae 0x2f2631588d4947f)) (q (w 0x20325eac625114d 0x248c639861517fe 0x2ffe08f8d4f1ce2 0x185448c8e3f1245) (w 0x21f2614cbff023e 0x2ffc6148895135e 0xd9c45849af823e 0x221c30a8c7312ae))))) (q (q (q (q (w 0x47c4d7886f1152 0x2ffe315888a935f 0x30a622684490bdd 0x35b406b80cb12fd) (w 0x21f408682771de2 0x257a43ec6bd112a 0x17fc0638e7b0956 0x203c15b81250ae6)) (q (w 0x234408682771aea 0x186c4408897120a 0x47c43e86150c26 0x3440e786bd135e) (w 0x1bcc2c4840a90fb 0x3440e786bd01ba 0x1a82205c87d051e 0x35841968283128a))) (q (q (w 0x203a43ec6e50d9a 0x24624a2c80d0c2a 0x18ac407497f9792 0x341d949af9006) (w 0x315e0698f209793 0x3a8c38780c72169 0x18544544c738d2a 0x3ec6ba4c8f915a)) (q (w 0x5cc50c8945197b 0xf3c2a98e711a9e 0x5ce16c8e4b0782 0x3e32677cd751289) (w 0x27cc324869d15ba 0xf048458199210a 0x3c2696c2d91c96 0x1a4473d8d43816a)))) (q (q (q (w 0xe947c682fb0e06 0x2d740ff81d7050e 0x271416481f913e6 0x34c09280fb1dd2) (w 0xb641e785530286 0x39ea381c649201e 0x3e3417d8691028e 0x7fc0eb82870746)) (q (w 0x271416481f913e6 0x15cc80782d91dd2 0x394c27541f98676 0x13846bece7b0956) (w 0x7e407d8a9101f6 0x192438189450ae6 0x39c435e8d2d02e6 0x392c1e083cf0aa6))) (q (q (w 0x5ce27080d10816 0x31cc07d857319dd 0x1a740c081931f1a 0x39c42f785f70d1e) (w 0x392c1e083cf0aa6 0x5fc4f941f985b2 0x5cc0fc470382f2 0x392c1e087030816)) (q (w 0x42c75b417381a2 0x494815829104f6 0x1aa418680d3052a 0x15cc0758ea283f3) (w 0x6644f981f9128a 0x39c45c781cf0036 0x392c1e083cf0aa6 0x3440b98c8f0816)))))) (q (q (q (q (q (w 0x34b67db812a99df 0x7e618680d303f2 0x9d434f90f5052d 0x31542558cb89c7f) (w 0x1b9436883750d42 0x1a5c63282d29973 0x319671f91190d22 0x3ec09280c71af9)) (q (w 0x38fc65c874118ca 0x16cc4f9818103b2 0x15cc38186a90d7a 0x5cc64781f9128a) (w 0xf041e785531ce2 0x73c5c784e10816 0x766725864901a2 0x704169899d03c1))) (q (q (w 0x4ac1da80fb00c2 0x3a8c06380e5024a 0x17ae347869d0bd6 0x1d047be81bb18c9) (w 0x192438185b31432 0x17ac4f9818103b2 0x2e3c0fc89450ae6 0x5cc6478cef039e)) (q (w 0xf3c2a98e710d52 0x34472583c10816 0x70465c8e5283b3 0x12ac25d83b309d6) (w 0x3ec09280c71cf6 0x27cc0c08e3f03b2 0x1aa435e86490bd6 0x25142b98cef0e06)))) (q (q (q (w 0x39c40b98c8f03f2 0x392c1e083cf0aa6 0x73c5c784e10816 0x60463941d981a2) (w 0x15cc0ec85ef0bee 0x5cc64781f9128a 0x2e3c1e785531ce2 0x3440e78e4b0782)) (q (w 0xdac86241738816 0x187c45341d9a18e 0x438c2a9c8ad03f3 0x5cc20580d1023e) (w 0x8ec4ff45eba22a 0x8ee16b8edb03be 0x63c8898e551705 0xb5c1408e270476))) (q (q (w 0x70c88a85eb023e 0x8ee068840b02e6 0x47a2f5c375212d 0x47a4cecd9b032e) (w 0x2674201805b2022 0x8ec7768e3308e6 0x1384068840b02e6 0xc601881a281a3)) (q (w 0x10620b9c1691ab5 0x435a11dc42300a6 0xe2c685440ba206 0x2e3e34f869116ba) (w 0x401c19a83c91d81 0x3196285873b0aca 0x365a639c30d0705 0x2fec0ea4cb9896a))))) (q (q (q (q (w 0x5947a341d5824a 0x342e39d8f3299df 0x356e6af869b13e5 0x3446bec61511f5) (w 0x227c0cb8d5a9b2f 0x169c0b74e3f90de 0x294e13c8a5282df 0x1eae6e787ab10e5)) (q (w 0x1f4c724ce3b0845 0x2de425d8199140a 0x142c1e78d5f1ab6 0x365c2b286150782) (w 0x7526cbc40b1c96 0x1e472441d5a1f6 0x2de425d8199104a 0x142c1e78d5f1ab6))) (q (q (w 0x23dc2b28e4b0782 0x356e068840b1b2e 0xd546db4d97823e 0x392606890d29b6f) (w 0x3a1634d86911d09 0x2a6e5fd8a9b0ea1 0x207a411cf5d1045 0x3a66008817f1cfe)) (q (w 0x75608681d51025 0x3a8616b86d51e35 0x3a82755c1011535 0x3aac87b4ea18386) (w 0x2a6c3c04eab824a 0xc4412a90111116 0xe1407d810b0202 0xd3e092834f0706)))) (q (q (q (w 0x20640bd90a71b15 0x1a5c34d8e850792 0x142c5ac8d1d0d22 0x2a6e06389429033) (w 0x392473287b71032 0x3cb41394d1d9ab6 0x27641fd8079031e 0xb5c75090a51bf2)) (q (w 0x319488a8d1d170a 0x1edc40c80e701de 0x3924732850b1b2e 0x17b415542739ab6) (w 0x217a40cc70f0bdb 0x319606888c91e22 0x356c4528f7b023d 0x3476068883704e6))) (q (q (w 0x3fd42f8887d1f35 0x413c68e8d97032e 0x176c068883718ca 0x2fea632cd5b04e6) (w 0x8fc0f0445988b2 0x7fc59489411a3b 0xa0c3df8df9949a 0x221a724c693050a)) (q (w 0x3a166858e1713be 0x1b54443836720b9 0x3a1406384d30d42 0x372443e88b11c92) (w 0x73c2fc8823115a 0x342c7fa904f201a 0x65c2f885f50aca 0x31946918d970bb6)))))))) (q (q (q (q (q (q (q (w 0x2462411cd5b04e6 0x8841a08db703aa 0x190c22c900083ab 0x7543fe88971136) (w 0xcb41a089ff149a 0x65c2ed904f05fa 0xa0c6fc83ae83ab 0x20621a0c693050a)) (q (w 0x138470b912503aa 0x17c443e88230aca 0x65c7fa834118ca 0x348c806904f1b2e) (w 0x11666ad82730bb6 0x1c040ea86d50d41 0x65c7fa83410be2 0x190a0eac5db209e))) (q (q (w 0x226c1a783591d56 0x400c54d87fd112e 0xebc01e81c503aa 0x31c07380ed09a6) (w 0x413c806887d08b2 0x176c0cb85f11fea 0x356c1398d231b2e 0x379c6c541d59046)) (q (w 0x36dc42786e50d9a 0x138441181d51d32 0x365c2ed81970bea 0x356c1398c651a46) (w 0x38fc6db87aa83ab 0x23542b28d0b051e 0x65c2f8882b10fa 0x365c7fa904f18ca)))) (q (q (q (w 0x356c13985db1a46 0x28a40ef434183aa 0x222a14fc2fd053e 0x71414f90031b6e) (w 0x23541a080e70f72 0x7544158e3f10fa 0x65c7fa8d0b0be2 0x40348278d97051e)) (q (w 0x176c63285651a46 0x44220eacd5b04e6 0x356c0ea899d01a2 0xfec20c40d184e6) (w 0x2de407383b31c76 0x15942858d4b1abe 0x19246cb81a101a2 0xf3c0bc85ef133a))) (q (q (w 0x9cc2ed81d51b36 0x11cc33640d19ab6 0x436c28182450c06 0x1b44396872f0d2e) (w 0x169428484f883ab 0x1b5c575869704e7 0x330439380f8853f 0xd3e0778b428683)) (q (w 0x116625b850509f1 0x34122fac1ad1e9d 0x8c79146438c76 0x1eae39a88448e4f) (w 0x2ec17781490275 0x12a2411c70d1033 0x3fe2422c42f0866 0x156437388451abe))))) (q (q (q (q (w 0x27c4477487d8972 0x28a606a8bb2933b 0x23a454dc61f11dd 0x1b9c21788bc98cb) (w 0x5246ec899c9a17 0x374373870d05fa 0xdfc2e684a502d6 0x4ea4cec5590ba2)) (q (w 0x2abc14a41fb83f6 0xe5c537888f1aea 0x1a9c06e82fd0716 0x352e5e0888e955f) (w 0x1c326adc61f11d1 0x1bc42e4d8b8dce 0x20646a5812b138a 0xe5c55786910a62))) (q (q (w 0x201c6c58b5d0716 0x269c0b38a2f10ee 0x174437388331146 0x21b2557c0dd0ab2) (w 0xbf40c082911782 0x10443868ff90be6 0x13ec517868f0dae 0x5ac41189a709fa)) (q (w 0x362e2e684a50ba2 0x37646c581490e19 0x1b9c4ce8aaf097a 0x1fb24cec5590ba2) (w 0x173425287ef0c2a 0x12944ce87e91d16 0x267606e85590b9a 0x4ec27d800f0809)))) (q (q (q (w 0x2abe38682ef1032 0x31ce639902b1f31 0x2d4c17e8b6f11e5 0x21dc16b870d1d3e) (w 0x19c07d874b18e6 0x4ac0928be100da 0x3546358d4b10ba 0x20cc45188c7100e)) (q (w 0x208c6ff4b5381ba 0x3764411caaf0da6 0x12a40b4816516a6 0x1b9c2178433133a) (w 0x26762ac85d10b9a 0x174437384331045 0x12a2411cdd90ab2 0x10bc219882302ca))) (q (q (w 0x12a62ac85cd0ba2 0x235c46281071b61 0x228a411c87d0fce 0x2522557c8a101a2) (w 0x2d6443b8531065a 0x156437380d10972 0xd4c5858bb09293 0x39541c188e50692)) (q (w 0xbf44a488d71617 0x5a455786e70e1a 0x15642e885cd1046 0x20124a4c99d0952) (w 0x31ce46b8b539ffe 0x2d646b88d430a61 0x25241478c730972 0x1734373882302ca)))))) (q (q (q (q (q (w 0x12a44ce85590ba2 0x208e4f888a08953 0x3afc44649498fce 0x34c7ff8a8711ae) (w 0x4ec4a489a710ea 0x14c41778149100a 0x129443e88e10ba2 0xbf42e684a9133a)) (q (w 0x52637385590e1a 0x5ac4d38fff10e9 0x59c411416b900a 0x235c17e87e702d6) (w 0x1b9c3868149097a 0x129443e88e10ba2 0x26742ac85cd0952 0x3f408187528293))) (q (q (w 0x1854470416b8852 0x231431588e08953 0x47c46b85091047 0x26cc0a484a911ba) (w 0x23aa43ec6e70ab2 0x2dbc4798faf0c36 0x231c3868aaf05fa 0x142c2828e6d1066)) (q (w 0x1564373887d01a2 0xb644e2487d8292 0xdbc039885d1293 0x4ec05d8d4b0256) (w 0x1c2410d81ff118e 0xd1438682ef1066 0x1c2429882ef0436 0x142c25c80d30e1a)))) (q (q (q (w 0x1b9c46b880710ee 0xd1643e81490ab2 0xd140688b5310e9 0x344585434590fa) (w 0x1c3417e8ddb155e 0x26763738559068a 0xd6c4478d8111e5 0x33f42f4838306a6)) (q (w 0x2407380c109ba 0x142c25c85310276 0xbf4196899d11ae 0x376c557870d0e12) (w 0x5242ac86e7068a 0x1414411434590fa 0xd160a483450a12 0x17a6344827b1d71))) (q (q (w 0x5f60be817f0d41 0xe2c5ae88191389 0x7ea40cc2d90e1a 0x31bc0ff41fb802a) (w 0x29dc095487da01e 0x1f946e58858933b 0x20641a28a2f133a 0x269c0b4816703f6)) (q (w 0x14243738dd90ab2 0x7ee39d859f0292 0x3c15d8e2d0809 0x19bc09d90290752) (w 0x7bc0f9833904da 0x30443e8404868b 0x306219800f0272 0x30409d82ef1829))))) (q (q (q (q (w 0x10cc27a8345201e 0x21343738aeb0dae 0x52428485d3108a 0x167c2ac873b1bb2) (w 0x4ec177870c8183 0x1b9c0608503022e 0x156425e86d71bb2 0x1b9c6c6873b0b3e)) (q (w 0x1b9c0be85590e76 0x3060fd84bd0dae 0x4e643a80dd10ed 0x1e404a866b0499) (w 0xe6c5ae81bb03ca 0x1b4436a870d0716 0x1cec37385590866 0x1e408e413b82d2))) (q (q (w 0x2714165828903ca 0xe2c1cd8b5d0376 0x3ec090417d8e1a 0x21740698dca83f7) (w 0xd1643b88070fd2 0x3040be8169134e 0x5f637385590e76 0x3740688b530271)) (q (w 0x15644d3817d09eb 0x5f6060873b0dce 0xd1439d89a709e9 0x15644d3817d0276) (w 0x5a4060873b0dce 0x5f62d08fa88277 0x1fa446380d31765 0x15644d38877100e)))) (q (q (q (w 0x5a439d86e70182 0x1f9c03888c4868b 0x269c27a83449033 0x1cec37380c10ab2) (w 0x34406e87bc868b 0x2c0088833108b 0x3041a2813b002a 0x4ec1cb870c8277)) (q (w 0x4ee39d86e70ab2 0x21741a2c62d11dd 0x1cec4198ba110fb 0x269c27a813b0182) (w 0x1cec37380c10ab2 0x1cec37385591b1a 0x2e8416a8af48183 0x13d606888748277))) (q (q (w 0x267642d862711b5 0xcd40ce900f074d 0x216a4d9cc5105aa 0x34446e8ba10c3a) (w 0x26ce39d89b3023e 0x47c46d861311b9 0x34439d89b30276 0x2bd6068882e9367)) (q (w 0x3e32585c9970749 0xcd416a8ba31756 0x35d427a4b538502 0x41c0b388051e02) (w 0x13d60688af51366 0x1b5c0598b130fa9 0x28d416582c90d1a 0x67480783a504e2))))))) (q (q (q (q (q (q (w 0xd414083350e76 0xb544268c4b18a2 0x3db24d9c6f3203e 0x15942df88d71d7e) (w 0x4ec5798f712032 0x1bcc80f82d51366 0x33f209dc4f50e76 0x26744c38d6318ea)) (q (w 0xb3c0f78339039a 0x1cec36b81171f1a 0x736144800f0012 0x7344d9cc9b10b9) (w 0xfc427c41cd89ea 0x35540788b58946b 0x26cc579c4b70a0a 0x7344ce856512a6))) (q (q (w 0x10da0e6c13b09ea 0xcec0b38d591cfa 0x14144c38af30aca 0x1cec00a8833105e) (w 0x322457483ae92a7 0x35540bb8db51942 0x1cec25b8505130e 0x14b440341778182)) (q (w 0x23aa296c0c701a6 0x1ae435d88f315a2 0x5de0bb89b295eb 0x5a43f3806f0241) (w 0x126428085d501f6 0x7340bb899c8243 0x30427a813b12a6 0x34c2d1812082ef)))) (q (q (q (w 0x142439d905b1d9e 0x191c1cb87108243 0x4844148e21160e 0x48628480c10e76) (w 0x1c445b683390061 0x127c1e5864708b6 0x168c7c340318e76 0x1cec0188e21039b)) (q (w 0x7ec28040318a12 0xc482d8ecf01a6 0x48442687e700de 0xc643a885b0182) (w 0x216c01886311189 0x13d409d895311ae 0x3792018c1770182 0x18dc2d184591d7e))) (q (q (w 0x1b5c25b85051aaa 0x21dc296812a8243 0x7ee39d80c10242 0x1cc3f48173118d) (w 0x48442e81fb00de 0xc439d85650182 0x30409d895302ee 0x32f44e2403189ea)) (q (w 0xb6409dc38b16ba 0x1cec5d0906d100e 0x2c2a0b9ca3f10ee 0x1c3432486e9201e) (w 0x254c09081731ac6 0x13d4060873b147e 0x4862b2803105b2 0x195c4758cbd1c19))))) (q (q (q (q (w 0x265c1d283490e2e 0x23cc34c86d90dd2 0x2bd416c8a830e1a 0x1cec83688070aca) (w 0x13d4018883311de 0x201c16c88770276 0x20cc39d8ba120da 0x2fca09dc4f50062)) (q (w 0xcd45d190e52182 0x13d439d88330276 0x4ee2b2803105b2 0x1cec19a8d59200d) (w 0xe2c6ac801682e7 0x45c75f82cd0b46 0x41b45d08af30512 0x14144c3817312a6))) (q (q (w 0x1cec090813b0dae 0xc416c84f50182 0x339403f84308243 0x3afc24c83f10836) (w 0x185446e413b8b46 0x3b3c323871082e7 0x206409541779c42 0x339475f87bc83f7)) (q (w 0x7ec284813b07a6 0x3045c681770b46 0x21d406982d9109a 0x1cec417906d100a) (w 0x6ec70782ca8277 0x4ec17e838b16ba 0x1b5c43a86a901a6 0x20bc5d0906d100a)))) (q (q (q (w 0x3e3209dc2d90e76 0xa045d18f6d022e 0x1b5c836813b02ef 0xb6409088d7105e) (w 0xc639d84f50062 0x48636b82d902ed 0xb34062836b027d 0x1b5c14484bf022e)) (q (w 0xec432687108277 0x140427e84ff0b7e 0x86472c413f8a12 0x13f42e487110256) (w 0x4fc5768f2b0b46 0x2e8416c86d70182 0x4fe39d906d145e 0x4fc5c981911cb5))) (q (q (w 0x3e34167838b0726 0x1b5c3fa8e0d059a 0x41b409d8a2f1742 0x4fe06082d90e76) (w 0xb641c589c516b9 0x171458e870c82ef 0x4fc34c869f02ee 0x4fe39d8ba10dae)) (q (w 0xb6414382c11615 0xe9417d899682ef 0xb06030812283f7 0xb141cbc2192045) (w 0x1c2c0fd900f0726 0x41b409e8ba105b2 0x1cec0bb80fb0182 0x644014821e82ef)))))) (q (q (q (q (q (w 0x172437f84f90762 0x3f3a014c6970b7e 0x1c420fdd0051aea 0x403c1628029072e) (w 0x5dc3748997074a 0x28bc5d082d90dae 0x46407d873b20da 0x1cec83682d90276)) (q (w 0x932014c13f0182 0xec4006847508e6 0x15a42df85c909f2 0x11ac226800c82ef) (w 0x1f7210fc4f90b9a 0x322c43943979916 0x48e091839700e2 0x254126866b12ea))) (q (q (w 0x7ea04ac21f0b46 0x28bc04a8431085a 0x1424091409582ee 0x1a740bb8ec9012a) (w 0x2e3c0dd82cb04ea 0xbf41c5839b16ba 0x4fc07d81190052 0x48407a8a2f0276)) (q (w 0x1cec8368ba1109a 0x1b5c01884c50182 0x2902014c2d91c02 0x206c4f1809581b6) (w 0xdfc379802920de 0xa616c8031055e 0xb644268a290fd1 0x20cc39d906d100e)))) (q (q (q (w 0x486014803101ba 0x28fc7b680b316a5 0x37454d41239896 0x4fe30a88ea8277) (w 0x23bc6ba80fb21e6 0x484463813b11d2 0x48c43b880705b2 0x1cec262883320da)) (q (w 0xa6014803101ba 0xc601880dd10fa 0x4862d185091469 0x339475f8cd50765) (w 0x142424c83f10242 0x40ba091c5a30dae 0xa4691413b86d2 0x14242d18d1882ef))) (q (q (w 0x15a47d6890483f7 0x1cec3168627198e 0x15a47d687b6843f 0x433c091821f1fae) (w 0x5dc01480c10e76 0x37471040298062 0x1b3c6544031993a 0x11ac00984048183)) (q (w 0x87e13b8cf482ef 0x5c21b83af130d 0x128c74e8e210026 0xe5e2d18d9e8717) (w 0x9ca23ac59f0291 0x369c40042738d9e 0x46c4bb44f58052 0x171456b452d8a12))))) (q (q (q (q (w 0x13fc77c868d1fae 0x1cec23a811b06ce 0x171619a80291002 0x210c2e2811b09f5) (w 0x14b4412850909ea 0x32243e884310052 0x13d639d850908ea 0x171635386a910e9)) (q (w 0x1082326ca2f0249 0x38ec00985a31d12 0x11d464484f50dff 0x140227ac73b0a12) (w 0x10de00884370236 0x1fd64428f1911c9 0x322427a86ff0765 0x142423a8029086e))) (q (q (w 0x59c32644378e76 0x21d46d3888c89eb 0xbf419a87f509ea 0x13c20d83b71ab2) (w 0x127c6da802901f6 0xfe4284873b160e 0x1bfe3468bc689eb 0x191c1f047f58e12)) (q (w 0x15a41fc84f50fea 0x142439d849f1b6a 0x31646d3884289eb 0x10b440087d102f2) (w 0x2c1c0b380f309ea 0x1cec21b85691b6a 0x3421bc5090052 0x290428044f5802e)))) (q (q (q (w 0x20a6003811a8feb 0x19de37d86770df9 0x162e2c586590e35 0x2b9c62085211911) (w 0x198c1fe8e2a8df7 0x46408b83ae905f 0x21f618d8966909b 0x254e4bc907f09cd)) (q (w 0x259e094801d0249 0x26766238c310ef9 0x36ca04bc479012d 0x1d0223cc6cf0b4a) (w 0x26ce388870f0dca 0x137c26d85230af1 0xf6c2b184d68a47 0xc6486649e39f4e))) (q (q (w 0x28d634f8da49453 0x28fe0d08b37154d 0x27da541c63b0ced 0x133c265803f0042) (w 0x30ea4fbc1250256 0x26a2129c25304aa 0x45c06249a981da 0x3ac254dc4bf0512)) (q (w 0x259c094827d0082 0x2f7c62282b50562 0x1a7c27c4aed8d7e 0xecc27c4af38d26) (w 0x31fc00c4af58762 0x14cc2a085490f7a 0x223c06e888c8033 0x59c57783a69617))))))))) (q (q (q (q (q (q (q (q (w 0x2c76059811c9627 0x17da59bc02f13f9 0xa540c086850c86 0x2362321c30f0522) (w 0x37ca5a9c0dd01a2 0x29648304b598d46 0x5fc3054b6d85b6 0x1b4c1fb8b8f82f6)) (q (w 0x34409c4ba39066 0x4473a413990ee 0x3025d5c17f02f6 0xd5474940c18b4a) (w 0x29f63538a7c9767 0x132a5e3c56b1b85 0x158c5824c158962 0x19e633c84ca960b))) (q (q (w 0x2b160bf81791589 0x13a2622c5f10ca6 0x7c46224c5987ca 0x24c20bfc17f02f2) (w 0x27da0f8c3b90c7e 0x2e8a622c5bb08c2 0x20ac30a883f108a 0x4400580150c56)) (q (w 0x20fe29b8cce8023 0x4430f817f1075 0x5fe3518a548023 0x35433c483b8a82) (w 0xbf4637c6a314ab 0x1a9c33c4c738a9a 0x26a62b389a88cf3 0x209264dc62b0f71)))) (q (q (q (w 0x9cc64d4ca98da6 0x326e00883b10766 0x333e27c8e5f0835 0x2bb4421879f1001) (w 0x285c421479f85a2 0x41433d880105fe 0x120c2998535200a 0x15f42dc85b7150a)) (q (w 0x2fd43cf80fb0a06 0xe0c36783b30762 0x97c3d6825504b6 0x10c464d88f9070a) (w 0x1e7e0088435085a 0x49469480fb1759 0x318c28380c70f72 0xecc1d883af09ae))) (q (q (w 0x141c7e14a178022 0x288c2dd8fa708fe 0xec41d78a170a66 0x10c464d88f90d9e) (w 0x1ef40088435085a 0x1eb45bd87d90f3e 0x1ee23cfc38504be 0x13fc2be85071a52)) (q (w 0x441d983b10a06 0xebc00c85b68fb3 0x386c3e54bad8022 0x9544d64cf58f3e) (w 0x141c3de838518da 0x160c2c68fa715ea 0x2eb451189b90afa 0xebc67a88430032))))) (q (q (q (q (w 0x10c464d88f90d9e 0x1f2c0088435085a 0x14cc50b479f8f3e 0x26b628387b91446) (w 0x288a50bc3530f3d 0x36043dc87cb0032 0xecc1d783b50a0e 0x23e450b88010502)) (q (w 0x10d421684311936 0x1e0c5f24bad8022 0x644dc834d06ae 0x10c447c879f075e) (w 0x4464d8435085a 0x36024dccbad0f7a 0x26e43e54bad8502 0xecc50b8801175a))) (q (q (w 0x646498011076a 0x285c4008bad0f96 0xecc1d883af076a 0x10c464d88f90d9e) (w 0x660088435085a 0x23e24dcca9109bd 0x10b42188c9b135a 0x443678af5086a)) (q (w 0x26b416887bc935b 0x1ef24d6c0191086 0x49406380db09b6 0xebc07d89ad09e6) (w 0x6442180110766 0x16e45f18f48935b 0x1f643de80db2056 0x10b42188c9b11f2)))) (q (q (q (w 0x15f400c8843086a 0x26b42818357069a 0x1b3c00883b30762 0x41457640198f3e) (w 0xd541c2879f84b6 0x285e00c87d1135b 0x1c6c41286551dcd 0x441d883b513aa)) (q (w 0x27561c2825f0f5a 0x10a43e5854b03e1 0x1d4c3d682d71386 0x97c0338843200a) (w 0x36c06a80cd01b2 0x4944b58129018e 0x14143dc87bd0d4e 0x16542ce88f90a12))) (q (q (w 0x140c57a80fb0b1e 0x10c41d884350afa 0x1f4400883b3085a 0x285c40086d70032) (w 0x7c41ad89d483e3 0x200436b80190fa2 0x3643a84019942e 0x141426d41f1819a)) (q (w 0x40141998c3e9387 0x36c4eac0d51086 0x270e06389c30f7a 0x182c30282450cdd) (w 0x1ece30f87b2942f 0x2eb62a086db1551 0x20925f2c50509ad 0xec41da8615142e)))))) (q (q (q (q (q (w 0x185465480110862 0x1846674c938e26 0x141c64dc0fb0252 0xecc1d883af0fb2) (w 0x15f46948fa70d9e 0x324c3e885a511f2 0x442168431086a 0x326e64d84fe8fb3)) (q (w 0x1f2c29990ad2009 0x1ef464885b7150a 0x15f42d288f90fb2 0x10d421880191156) (w 0x324c3e88011085a 0x31c16889d48fb3 0x1ee453c84dc93ab 0x1f6427c83af0a0e))) (q (q (w 0x1b3c00883b30762 0x46a53ccc930fa2 0x31c53c87bd13aa 0x10c400c88ab024a) (w 0x140c07d842d086a 0x441d983b10fb2 0x275664987d10d9e 0x3ec08d89c30249)) (q (w 0x22ac1d789d511f2 0x10b421a84310032 0xecc1d887d90a06 0x324c3e886cf0022) (w 0x270e608811a8fb3 0x1ecc1da884513f5 0x10d43ec8c9d075e 0xed6008842d0862)))) (q (q (q (w 0x322c21ac68521d5 0x211618d80d30f67 0xf961f290350371 0x36aa4eac5a31b55) (w 0x1a0c2764a798b3e 0xdcc1a3467d8cfa 0x5221a3c2eb03de 0xb420e41498e6a)) (q (w 0x86422681a306e7 0x1bda649c9fb0bde 0x32a63c18eff063a 0xb5437880591635) (w 0x255c0024ccf8502 0x42543904cf597ba 0x150448d4cfd8006 0xa9c73490609a87))) (q (q (w 0x362e2a285ba9ac7 0xe45984d8d890e 0x99e1338aee8073 0x2d62598c0cb14fd) (w 0xa1c0ff4d9784ee 0x34c4cc4d9f9f1a 0x370e2b189fa9b67 0x2cc36b804f0235)) (q (w 0x3efc28081210836 0x260c2ab8c89122a 0x372628384b7109e 0x2ac65588c830249) (w 0x204c2b7831b1235 0x1f4405980e50df6 0x266444d86d71942 0x141c25b884f0522))))) (q (q (q (q (w 0xfe455846fb818e 0x1bec44280e70fa2 0x141c0c08dc911fe 0xd40638175079e) (w 0xf6a37dc8e51cc2 0x339c27f852108e2 0x25fa558c6d3096e 0x19c60c46fb8df6)) (q (w 0x11c0944c198e96 0x45c60f4c8380ce 0x372685f81ca983f 0x376e2b8855f0019) (w 0x2b8e36983fd15c5 0xe42b185570019 0x184630889188073 0xe1a37dc6fb1705))) (q (q (w 0x2a3a6f2c20d040e 0xd244aa4a8f80ce 0x268c0e087d09be7 0x403c7508c0c9bf3) (w 0x38064278197031e 0x69e76980c7034d 0x380416a828115ba 0x23fa706c6fb11e6)) (q (w 0x39ec28585331cee 0x388625d8dd51c1f 0xb2c3488e0f1b25 0x235471087d100b2) (w 0x3b4c75280c700e6 0x38340ce81a1201e 0x21ac16a8281109e 0x239437d88f31c02)))) (q (q (q (w 0x383668888fe9c03 0x22d2707c50b0a66 0xa1c80e4e218bb6 0x38b616c81c3218e) (w 0x16c80e80bd0fa1 0x64c16c8e33201e 0x2ec0a64e3f909e 0x15404f414d8166)) (q (w 0x58c0a687d1009e 0x28ec10782170fe6 0x204c71f886b0346 0x27e44280fb1ffe) (w 0x38fe069831b0521 0x1a442b3910109b9 0x9bc0eb83950e7a 0xb648078d090746))) (q (q (w 0x240c1f589369c93 0x59c0b188ff0fe6 0x68c04f89111c92 0x38fc409884f0352) (w 0x3a3c0c080d11236 0x1e9a04fc6bd110a 0x24dc3a585b908be 0x1fcc0318e531206)) (q (w 0x59c0b1812911fe 0x396647986bd1d1e 0x5340aa85270281 0x7cc10b8e59125e) (w 0x38fc40980fb013e 0x60447980d11236 0x290406b80cb018e 0x246204fcadd110a))))))) (q (q (q (q (q (q (w 0x119428b82211dfe 0x254457786f709da 0x204c342868904f2 0x213c7f48e3f0526) (w 0x246c35186bd0302 0x221407d88f301a2 0x1bec700809f05fa 0x28ac3f9409f91ca)) (q (w 0x1cf468481631ca6 0x50648c884f0b66 0x5360aa82171c91 0x403c0c986111211) (w 0x9d40e082c91efe 0xd407282970fa2 0x159c0b3814d018e 0x1a8c427814111fe))) (q (q (w 0x246c4428e3f1026 0xb640c088f301a2 0x8548268aee8283 0x204c42782d90282) (w 0x34448d88851c7e 0x17ba0a0c18111e6 0x31c75186f70c76 0x69471885330d0a)) (q (w 0x8547f482930522 0x246c44286a305fa 0x28ea0a6c18101a2 0x58c3f981a5820e) (w 0x14cc2b38e0c842b 0x68c01a821782aa 0x85410b40359c26 0x34448d8e3f1026)))) (q (q (q (w 0x372c43542178302 0x29c25288d48527 0x394c030807311fe 0x1fcc0838951024e) (w 0x85c06382970526 0x53410a8035041e 0x204c0a0886b1c26 0x1a8c0c088851c7e)) (q (w 0xd647980d11236 0x344c26d8e0f09b9 0x31c8238a6b0d22 0x3a94039812511aa) (w 0x21ac16a8281020e 0x37e20a0c03511e6 0x403c4e282c914b2 0xb540a0818f032a))) (q (q (w 0x2394427809f006a 0x12ec66b40358df6 0x5060cb8b82813f 0x1b240a6d0fb14fd) (w 0x32c06b8319060e 0xadc4cc8a010456 0x504442827712ae 0x1a8c35e8181039e)) (q (w 0x43447280d11236 0x226c107c6fb11e6 0xc1c2fa4035806a 0x280451480cb01ae) (w 0x9dc35182b71332 0xc743208676842b 0xd601a90ca842f 0x83e864820f10d5))))) (q (q (q (q (w 0x1e1c0858fd104c5 0x8943c087790ea2 0x2462149c3870706 0x2394068891b0c7a) (w 0x3ed22fac6fb11e6 0x442c31888d5079e 0x242431d88e5039e 0x2dd44a846118bea)) (q (w 0x8943c087510216 0x11146f283870706 0x9e41488fe901ae 0x65c442830f04f6) (w 0x17d4484861110d6 0x34448d86a30302 0x22c437d88f311ca 0x3854865427b806a))) (q (q (w 0x22142fac81301da 0x1bdc68282fd062a 0x246c351868504f6 0x1bec47988e501a2) (w 0x83c44d80351162 0xbf418a85f484f7 0x2d64442820f1136 0x34448d818104f6)) (q (w 0x1bec47980351162 0xd4458838711ca 0x16dc2308496841f 0x97c48c44978b76) (w 0x83c01a88b110d6 0x9ec5ac88850282 0x2394068891b0302 0x1bec47980351162)))) (q (q (q (w 0x5062cf8dfe806b 0x27f2107c55f09b1 0xf4c8428423093e 0x12ec07384d884f7) (w 0x184619a8dee8beb 0x19de10282030521 0x16ea37dcf990709 0x15e23f9c541133e)) (q (w 0x32427c42b0866 0x2932497cc8907e2 0x413c4ba884314c6 0x176c86f8edf0da6) (w 0x25d65c090d91ce2 0x1484236844b1f9d 0x128c24e8fce933f 0x298e570872a938b))) (q (q (w 0x3c2570c6592121 0x6943ee4b75800e 0x166c4bc4c8982d2 0x344e0d8874699af) (w 0x17c42f98453166d 0x100435b4b378332 0x37e657783a88d6f 0x3f3a700c0c305f1)) (q (w 0x383629085630b4e 0x383e1af83650f11 0x25e2709caa910f5 0x99c58a4e158caa) (w 0x56486a42679606 0x14ac35041599322 0x2cc05b84fd1607 0x2ac405e86a0816f)))))) (q (q (q (q (q (w 0x2dc26c84db0a4a 0x2ac62ed86d3096e 0x21cc58ac62b1101 0xfdc4cf84189c63) (w 0xf3c0ba8e711956 0x38c2724cb811c62 0x2ac2724ce490a0e 0x19c3a54ab18012)) (q (w 0x12947184e5980da 0x12646df88789cb7 0x3ec6a94dbf88fe 0x13ec43a8a2f0fba) (w 0x171c2b2856d093a 0x11ac6df899f10e6 0x14cc518499f8272 0x267e4cf8d5390f2))) (q (q (w 0x267e4cf907b1aa5 0x1fea6dfcb91070d 0x12647e7855b058e 0x220c22588771c62) (w 0x397e6a98875133e 0x39a624c8e8b1f9d 0x354c7388e5f1c62 0x176c4fd4d538896)) (q (w 0x112c5c08e5f879e 0x39c46a98e31133e 0x2e465c8891c933f 0x24f26a9c3671321) (w 0xd547074947928e 0x11bc23589469c1f 0x39d6130896a928f 0x2f361b386b91799)))) (q (q (q (w 0x4e273bc58f221d 0x31845bb497592ea 0x42a48574b778caa 0x1b3c8554e7b8d9e) (w 0x24bc20c4e858e6e 0x3a662838db5079e 0x39ea74ec5331775 0x163c2dc4e9f8e6e)) (q (w 0x176c122860a9d57 0x19ac33786d307ee 0x1eae2d287aa8cd7 0x23e1e6808f08b5) (w 0x3352758c6e315f9 0xee45404eb788fe 0x198633087189503 0x174203dc07b1815))) (q (q (w 0x361a605c5d5133e 0x45c1674d878802 0x137275cc6d70512 0x3b261e784bb01ca) (w 0x3f3a76ac5830cf5 0x3c5ba4edb8ac6 0x135c787853096eb 0x3b9e10283849dbf)) (q (w 0xd5477ccaed1a2a 0x1fde65a87f69e03 0x3cc265ac10510d9 0x1bac66d4f098d46) (w 0x4a278dcfcf1e1f 0x8145764f219cb2 0xe1c1ab8f1e9e47 0x27d278fcc6d070a))))) (q (q (q (q (w 0x1b943968e430492 0x3cae0b285ce9c87 0x3cb60648e590f4d 0x19ba76dc5571db5) (w 0x213463a4f318492 0x176c8274f3387a2 0xcc22a83dc9e8f 0xbac1088d1e88ab)) (q (w 0x3d2625f811a9a3f 0x1b3c2d284f91676 0x266e4cd8aaa9e9f 0x201a7aec1ab20b1) (w 0x41dc4394f6d81a6 0x1aac41f4f7181a6 0x3f408190928d57 0x3b5e07e8ed6907f))) (q (q (w 0x3e1e1ab834d0e9d 0x3e6e36a83fb1f15 0x21a24f4c4c113d1 0x400c7d2c9170c5a) (w 0x176c0ce85f10436 0x130626086ee9f4f 0xaec1ba8f310c0d 0xa0436a852f054e)) (q (w 0xa9c15f87548ddf 0x92416942bf8502 0x92636a81c7124a 0xb4c23982eb0ddd) (w 0xa042ed86d5116a 0x12ec34b81f3002a 0x1bbe05f80b9097e 0xa0417582bb054d)))) (q (q (q (w 0x17c422986528577 0xcb414e87558be6 0x7cc2ed852f1696 0x2fc25f84bb0d2e) (w 0xaec3778606853b 0x176c36a80b9053a 0x289481d88b4853b 0x176c140829d0d42)) (q (w 0x7cc0fb80150daa 0x2d2c15087548577 0xbd415d82bf0166 0x1a8417c86e905e2) (w 0x176c36a81f3053a 0x35fc31c429d8502 0xc5440242a18866 0x1bd482082bb9142))) (q (q (w 0x10442e686a30dee 0x1bac39f8a170826 0xa8400b85250a56 0x39ac7d386a10db2) (w 0x2fb407180e70172 0x114c31d821b0556 0x67467b85f30be2 0x176c36a81c703fe)) (q (w 0xa8614e80150502 0xb4c35087251e61 0x11cc14080b30172 0x176c1508607116a) (w 0x86c15540b98daa 0x5a10dc19d0be2 0x23ca15fca070dce 0xbc672990d509d2)))))))) (q (q (q (q (q (q (w 0x23fc4528acb11cd 0x21c447842f185e2 0x104c2e682f111c6 0x14ac6e989fb221a) (w 0x1cfc31c8ce3085e 0x2fc20186a1057e 0x92416a80fb022e 0x86c0ff909f168a)) (q (w 0xf8c23986550172 0xa7415088b50c0e 0x1b54004800f002a 0x2d0a05cc2810bb6) (w 0xa760d090bd1cd6 0x182c50b81c90861 0x176c36a829d15ee 0x19ba14ec0b90502))) (q (q (w 0x181c02d83ff0492 0xa0436a81c9116a 0x34fc3ea42a18bb6 0xb5c05c82a10f7a) (w 0x9244ff82aa8543 0x68485e8add1cd6 0xa8614085db0542 0xa72008c011108d)) (q (w 0x22ba14ec0110542 0xcb40ff42a19caa 0xf6410d82ab0ca6 0x42f42f985f11cd6) (w 0x5ec0e483b10342 0x1b543038605124a 0x5ee05c82810bb6 0xdd406189ff2041)))) (q (q (q (w 0xa746c086e50cca 0x5ec14085db19ee 0x31a47cd83dc8187 0x194c4fd85f10342) (w 0x289435084c3085e 0x2e414085db0daa 0x3e6c1d7429d8186 0x86c2f980371cd6)) (q (w 0x2e414085db033a 0x72453888b4857f 0x335a178c17b0bb6 0x1f543e887cb0d86) (w 0x5ec32a80b905e2 0xa7615f829d0186 0xbc62f883d90ca5 0x176c14e81a10be6))) (q (q (w 0x100a061c2bf0186 0x22d402d83b1217a 0x30c0e386670492 0x5ec05c82810bb6) (w 0x1c0c5d540c38022 0x1ee431887ac82f7 0x2a9c1d7429d8342 0xec40d082f58be6)) (q (w 0x176c30386050392 0x1b54061817b0172 0xffe1da87d285f3 0x17ca208c2f50342) (w 0x1a840ce821b09a6 0xb4c538872506ea 0x72445a805b0492 0x2e414085db0822))))) (q (q (q (q (w 0xbe436a80c302f6 0x3e6c5d184108187 0x30c27080b90bb6 0xbd40cb829c82f7) (w 0x440bd85db0172 0x1b542008f8a82f7 0x17c419686528493 0xdc63483d90556)) (q (w 0x1f4a14ec5db075e 0xa742f981a10fb2 0x2e3c0e382bf03fe 0x2e414086d50c16) (w 0x176c061824902f6 0x1a843808652853b 0xf64155800d097a 0x6842f985f11cd6))) (q (q (w 0xa0436a82bf0762 0x176c124817b0172 0x30c14e83fd07ee 0x5e45628dae8173) (w 0xa741fb80b90016 0x176c061824902f6 0x30e25e8a1e8173 0x2fb20bcc19d1c99)) (q (w 0x5ee8078a59033a 0xa045358b6706f5 0xafe0638a40853b 0x1ffc17ac54d18dd) (w 0x38c07483fe85f3 0x216c06e885c86f7 0x1a8439282d28a57 0x19be1ed85ee8a5f)))) (q (q (q (w 0x427c0c9911b03fd 0x348a377c6d51bae 0x1bba3aac3ff07f6 0x64c6b047b987b6) (w 0x14bc22982870be2 0x3bb42ed86d50dde 0x238451787308a5f 0x1ee4261852e8ddf)) (q (w 0x44200805b0eaa 0x130e1ff80130392 0x14be53881f70c71 0x18e62ab85631fad) (w 0x1bf4112843f0cf5 0x311c61883870706 0x1d5617390488dfb 0x405a3dcc6cb1549))) (q (q (w 0xe5a2a3c3ef0a8e 0x1bb46b047bd82d2 0xa141da47d18d2a 0x1f4e15681a1054e) (w 0x33d23ecc01106d9 0x250c15889670096 0x38d2159c10d0566 0x3a9c2db85b90a6e)) (q (w 0xad480b82b6908f 0x249616c8e56916b 0x3a0439c85a51f45 0x249636b892506e2) (w 0x1bda37dc0e10df5 0x81e1898381040e 0x287e6a2823312f1 0x2a2204bc247012d)))))) (q (q (q (q (q (w 0x159476742478e6e 0x2a262b28f0a94e3 0x522334c7390cd1 0xdbc4a441498b42) (w 0x2a960088f7a9293 0x402a565c3311a35 0x1b2c3904add8ac6 0x28fe0778a3e8e43)) (q (w 0x5f24c1c50b1305 0x14240e6417d8dd6 0x2bde3578f56839b 0x251a53cc4bd14f1) (w 0xdbc0bd49478b56 0x2d2e3568f2482f7 0xe2a2f5c0110bd5 0x1abc514438b893a))) (q (q (w 0x2e3e24f8e689453 0x1ea22a3c04b0a8d 0x1abc7f446cb8d96 0xa767f6829c8f53) (w 0x18125d1c43d1d59 0x1fc13d46058daa 0x2eae361911e84f7 0x962271c4e309c9)) (q (w 0x394118425384a6 0x28411e809884b3 0x265c7334099814e 0x70c750836b201e) (w 0x18b448b40a18022 0x33b481f89c8847b 0x131406380f3064e 0x358c1ff80790022)))) (q (q (q (w 0x431c07c8265064a 0x392c1fd81c513b2 0x441ff8079204a 0x59c1d1432585b6) (w 0xac416383491d66 0x75c08680dd1716 0x6ac0df8a59055a 0x392c0508b850022)) (q (w 0x35456d41d785b6 0xdae0088ff31d66 0x2e141b58b011705 0x34d45c58e4b0142) (w 0xb6c25686a701ba 0x3aca1b5c325001e 0x139606e8b8b058e 0x248a4ecc615121d))) (q (q (w 0x77c4a481bf1ad6 0x2b2c4cb81ff00c2 0x13940cb8e25204a 0xdac06380b301c6) (w 0xb6c0088325050a 0x13941bd81d6864b 0x65403f81e3204a 0x4416d8325000e)) (q (w 0xe5476383fe83af 0x1b5480a906d0166 0x20b47788b850386 0x73c7258b810bf2) (w 0xc960088327018e 0x127c7aa8b1f0839 0x42141e289fd0f32 0x101c06e801b00fe))))) (q (w 0x21c21b5c5df076e 0x132c22081271836 0xe564e486a7095a 0x3dc05484e5820e) (w 0x12b4265844106d6 0x177c06389c90d4e 0x75c26280f5064a 0x1eb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10847144930335655264275),(2,25389360799403214108672004),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,7932757550916841644097),(20,139103321989303),(24,9335034403677772824780),(26,139649050722388),(28,8302007727800624390277),(29,9298190447976543060101),(43,13825794191),(61,62870636635070971340005509),(71,71334740861516989435453573),(72,1139537711398051893),(73,14610172612438741082118),(74,10134134837),(75,122608365469839),(76,62871743399174749788635270),(79,972894630655205523),(80,8523265057949247512745),(91,609134811717862121814629720211),(92,127008962437301),(96,1148557009174143191),(97,9335160511064878801074),(103,19275834390309587845536539256186642438),(104,16980287575),(110,16979255381),(112,26642915369),(122,557133773322128726522690461781),(124,130857387475110),(136,1837530776884461597),(143,139103724535895),(144,9076811512392852299977),(145,8302003220902126739618),(156,139102583685172),(157,572024230805119023),(159,126458199416918),(160,9076811514592278274198),(164,1148557008301678808),(165,995412076687171719),(166,2069021197763733339731811557851140),(172,69827377872919),(181,405366852517289988),(183,1148541615004549232),(184,1144000075715485717),(185,126458065199188),(186,1031445275377049801),(187,8486484173537817460935),(188,8449626711987857039533),(189,8449478085502700003490),(190,9445881507354026451127),(191,563009333223923732),(197,454892702778163205),(198,10773348923201055662084),(205,828761848849604741),(207,1062975419295572101),(209,810742502202318980),(210,5838807057),(211,68915560935102388437549143),(212,1026919682631049348),(220,10847144907794660253702),(229,74357461319984127709347974),(230,9445746396616157946057),(232,292188910518474554870438731817),(234,77380661294731186580938902),(235,68009493813734767543902293),(236,69822587354720234819076232),(237,6936791021115222950025),(246,37479061866046405432614940),(248,222656809050118),(250,5838807047),(252,125357211394112),(253,9445746393866841956512),(254,572008833883758630),(255,102266259734690),(259,4612235521357964099629),(263,8080646798916378140820),(266,37783285542285676479021078),(267,563012082002665501),(269,8449626698792509481108),(270,6510272597),(271,30240126844950),(275,26941189210134),(278,531454995955310607),(280,8117540287063462060180),(284,633901169285962898889598427296),(285,972891882211803271),(286,16912449577),(288,9076626847213997645974),(289,5172633490890096238072543470485671),(291,1148557007093506231),(292,1040455773166428295),(293,16040902799),(297,2271852729299684337516471925555249),(300,66498890031623881197068435),(302,7379454296350136188968),(307,633883637574137173534135525521),(313,9408852905719624179910),(317,623990999105012317271488798853),(326,41543364900656515875497789603230171316),(328,32988905898004),(329,2271845296823081182909464154619908),(332,69827176415294),(333,69826371108911),(334,74356022284786947610296468),(335,77077323003650213278130359),(336,1135012667737473111),(337,8302025743298712903840),(344,34088551759894),(345,391859351230799900),(348,105014568083478),(349,7822284264151601283133),(351,1237141),(352,9194094612),(355,68725315903517),(356,855785096552431766),(360,5704687638),(369,19608181983793746379245087631119294468),(376,76170776262429226206265477),(377,34155733477830425617817629),(378,68725181480989),(379,100067639189659),(380,7084252354571519131708),(401,37478951172067865758367772),(403,77077322904561673680732317),(405,851279847053607069),(411,138004683088070),(416,77077544364577448055324822),(417,1139514621251829917),(418,14362001449),(419,9408974489714014150812),(423,8449568153646822473861),(438,1148524020670759074),(441,7674750867053080780933),(442,1148522920622260386),(445,99516339626118),(452,77078355922229802355146912),(453,76472860107361394892087380),(458,3689740674640212295698),(459,77379554463065167384281233),(462,77078355922228152618000549),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,80273342496881),(477,454910297112125460),(478,287229897544357173685978824710),(479,68726255427661),(480,1884360),(493,1031444175731146949),(494,954875284611965060),(495,1026932878649892996),(496,71637267500358471861739718),(498,16949482578546545149634956684547121158),(499,7379454290852376666167),(501,31133160660864922755940356),(505,1071983718800367782),(511,9798992004),(513,963883583378350214),(514,1035941177416278150),(516,69825498636373),(517,1884328),(520,69219342060625074274320518),(531,531476439183843350),(532,224306412503116),(534,923326993851793540),(536,932334193106534532),(538,68725651243059),(539,628950012817067022547109953668),(554,116561655931021),(556,9076811516241478590662),(570,9445872500154771898583),(572,1148557008301646014),(573,563000534513369133),(584,109957673000977),(587,101553901355201108105560080),(596,14227923028),(608,9076816018189959184531),(609,5172586446448372684998147017162884),(615,50583239688212),(625,609136323132846051200046915634),(626,450407797197275154),(628,51682885550102),(631,108313439240333),(634,5152358504997523792227912499404993),(637,999917878962077846),(640,1013428127551529110),(653,35667591764660558150385714),(654,522469789684899860),(655,4612109407376003186714),(657,623989487615682896509439017108),(661,1139528367697362984),(662,571996308160244828024461213830),(663,9372081034555299676359),(675,30830486416546752706707495),(681,15302393920),(682,37480131907821365579317276),(709,572019281593229374),(712,436900845800972297),(726,9408695262688422813719),(728,5192925800084979504328948749828302),(738,14228553845),(748,224307217989731),(750,15436906723),(755,37783212016544552132837412),(756,247613700187344257582085865478),(757,8523427191384123474089),(758,71637304308265030409142420),(762,990910679572979859),(765,62128917159965),(770,1071983720075411639),(772,8412688192242479177875),(774,572025879535558743),(776,1067465274826399925),(793,563017029469773901),(794,1139540463197888669),(795,5192923325414011220623765154676916),(796,8302030245798761267240),(801,69218234859628143854395412),(806,98966516178966),(807,138554371768492),(808,130307430383788),(809,138554371571884),(814,126452360929359),(816,906210496653208166023113195598),(820,1148541613930717359),(821,9372022475663905243337),(822,131407076245678),(823,8707894651365021622478),(827,29140346839060),(828,563000536660934676),(829,3320765255823988736044),(830,67625804152854),(831,572019281391935567),(832,69825297104947),(837,4686036009552672604239),(853,563009333828001883),(856,454914145604223049),(857,454892702778335252),(859,8523368657785120546951),(864,572024230469492830),(868,255033179546539802133392408580),(869,15089860038491833032708),(879,563013732344012859),(881,69826907979835),(887,76170148865942593475575890),(888,1148524020133961878),(893,382841705675980841),(894,309520072064720171035324325948),(895,1130522268155822230),(897,125908377215139),(899,8486511128057385246741),(909,69826371108926),(910,76473265944715673285705885),(912,51682885427219),(915,30225285519868054475153429),(919,1153061708313116862),(920,76168082542351770517651476),(930,213856219611140),(931,8523276326),(932,216055242866692),(933,218254266122244),(934,563017029335293981),(935,213858904293420),(936,222652312633348),(937,224851335888900),(938,32945590051500394952376348),(941,3318025),(942,9335061429123893952540),(943,15089787958355189424134),(944,69825498669085),(945,3350811),(947,3219749),(948,3252517),(950,3350821),(951,3186983),(953,3252519),(955,3350823),(956,216057927548972),(957,213861052039244),(958,217707194990636),(959,216060075294796),(960,222105241501740),(961,224854020571180),(964,19345063877848428137775132),(966,391852204606545927),(968,77380587521266241387331744),(969,436899747228983351),(970,3252549),(971,3318085),(974,3252551),(975,508942496181968945),(976,1842020079101992969),(977,37480242601799905253621788),(978,222657145061452),(979,217709342736460),(980,563000534983155748),(981,9408979014756534509774),(982,756685010740740136),(985,563000534983155732),(987,1867944),(988,391843405627465735),(989,109963377033257),(990,77379554463065167384551569),(991,864771401797632064),(992,33853944789819433645621292),(993,277331515718200808123054522372),(995,33854018585810625662386222),(996,277332120254906584634660798468),(997,1134987379439861884),(1000,9408970008103478436002),(1001,69217939977471082215030897),(1002,963850593599782998),(1004,140200686117036),(1009,8523251547150365327510),(1017,68725986992205),(1018,1013428127551528980),(1019,14610393316862055751709),(1024,819735405523927094),(1034,69826371133495),(1036,954873081829687305),(1038,77078282130749907755303060),(1040,65289853477490068022427795),(1041,14228717652),(1042,1035908187637710950),(1043,1008886589873487968),(1044,100065692762245),(1046,69823878703367138647023751),(1047,1148544913740849359),(1048,382843355748802580),(1050,563000536661000252),(1052,563017030409265229),(1053,563009333559468052),(1054,69822679752751),(1055,292768613348335620),(1056,81917307691044),(1057,810728206269186100),(1058,68725651185693),(1059,37782510954685962402512940),(1060,77380661335251488196714671),(1062,7932987261437885997188),(1063,1135030266232430748),(1067,2751700997),(1074,8707894637619850805385),(1080,47834460635158),(1086,68723168157725),(1087,4612208482718910545949),(1092,287220224957064504800886964228),(1102,287220224957064504802296365062),(1109,981897982156210240),(1113,51682885509175),(1114,727944410174865749708068012038),(1115,1040455772025577641),(1116,9408852910117267865652),(1117,1153061709319733421),(1118,9445872513899271258316),(1119,4686004449718382747689),(1120,4990044759106894469259077324824638),(1121,391858251249393671),(1127,33551012273072582468943916),(1135,819754096751468596),(1142,53332152950839),(1148,1008926177124515936),(1153,68725986926609),(1157,108307734503444),(1161,53332153114679),(1162,1144034165945630846),(1166,4362567735),(1167,3557105669),(1168,9335047913926496157736),(1169,15436529718),(1170,631417430045925062423130554537),(1171,6936804533563372576901),(1172,572025880072405054),(1173,69827377741879),(1174,531476438915391510),(1175,8043748802220925706402),(1176,4612208495363965493316),(1177,69825297276990),(1178,77077323026176458423279776),(1179,6510272582),(1180,46733271195701),(1181,46733271162933),(1182,9408812373322977894598),(1183,69827377766455),(1184,130857387319462),(1185,5838921748),(1186,15436316700),(1187,9445881502405955821775),(1188,869295345141883030),(1189,66498963579883003948712076),(1190,67624126308374),(1191,4686004471159463534614),(1192,51682885394454),(1193,571978473257395703667288105042),(1194,531458844581601302),(1195,47832917008437),(1196,1153061709319864540),(1197,522468140149022740),(1198,69827377725500),(1199,47834259308599),(1200,47834460635191),(1201,7969952822025367224453),(1202,7969952822025367494789),(1203,180229),(1204,1148557007965921468),(1205,8523358256),(1206,1148557008301424797),(1207,1148557007965921461),(1208,8523427204579471057065),(1209,559606929959856526646206447656),(1210,139101711269940),(1211,8523368657784919367830),(1212,572025880072536158),(1213,46732935602212),(1214,1819524072808611881),(1215,17047289982),(1216,53332018757661),(1217,1013427028241260745),(1218,9445881522749269713084),(1219,1139534415213011140),(1220,9408852905719019782279),(1221,572010484829003831),(1222,1148557008301686972),(1223,126459139850336),(1224,69827377872958),(1225,1040457422434017446),(1226,1112492474403037332),(1227,869296994543542434),(1228,30240126828564),(1229,3691421701),(1230,14610384320109235150894),(1231,121510062096436),(1232,846777897163399315),(1233,959370087072440467),(1234,7933005284632488460420),(1235,9445872513898734166197),(1236,1013428127954018461),(1237,224853684822022),(1238,69826572197943),(1239,13423050780),(1240,9076653869361651695763),(1241,9335115473969160388796),(1242,5192923322692747408753945948192913),(1243,9335025395928627650708),(1244,990910679573102614),(1245,7969952819276588228755),(1246,69823350890544),(1247,571989053461507392895953584260),(1248,1071983718196240553),(1249,77078356052839137203601542),(1250,8302016732799110881332),(1251,1076480171736342663),(1252,47834460618772),(1253,572022030372397118),(1254,950360688727212182),(1255,9335052421375286984858),(1256,522464290582978580),(1257,1148557008301629628),(1258,74357239914028594649227399),(1259,9445746396066468855963),(1260,138553901154417),(1261,9224371956933029240979),(1262,869294245496037512),(1263,8523538487),(1264,7932928714643804045462),(1265,4645228938148338070026940875079752),(1266,1040445326731427912),(1267,563012082607030332),(1268,9076816019291618295955),(1269,7969952819276588228756),(1270,972891882211803145),(1271,571992890495352870),(1272,62126769537041),(1273,1031448573777617060),(1274,9445881522749001547998),(1275,4280059003000813355028),(1276,633902377326298265033976938658),(1277,1135033015347019972),(1279,1139514621721690274),(1280,522450545815232548),(1281,30226466255621554296102916),(1282,905316443633033328),(1283,1139536614974398665),(1284,1139536614974398628),(1285,9335160511064274591891),(1286,531458844581601318),(1287,571992890495377446),(1288,9224412492627606724791),(1289,240187571441019951737509085201),(1290,7969930299079092478085),(1291,9372054001961546662086),(1292,77075810226505036154028182),(1293,9334881264245931221125),(1294,69827377856604),(1295,4686036009553142407215),(1296,1026920778988101686),(1297,62128917282889),(1298,1148555905367113890),(1299,68723839246384),(1300,562979093835259945),(1301,62128917299217),(1302,129757876101284),(1303,98966516178965),(1304,14026547292),(1305,554006532015693844),(1306,972894631259168916),(1307,414377898519330836),(1308,9445602263833211363488),(1309,2751643665),(1310,4612100396326712680468),(1311,1031441425005715589),(1312,1237012),(1313,563017029335531597),(1314,522450545815232532),(1315,81919790981188),(1316,846777897297813668),(1317,423386197419933718),(1318,1040433780048076967),(1319,563000536660975669),(1320,58035080926042198874169384),(1321,287232314658041060605963681798),(1322,4612208486567402504221),(1323,8523296573793340145704),(1324,869298644079460514),(1325,619042261483807790925434208406),(1326,631425591586592153365460287678),(1327,1122324),(1328,1031448573240516772),(1329,42540468498610614810775367169288175760),(1330,4280027468455894876180),(1331,900805693085909013),(1332,85769423855637),(1333,828761849185280148),(1334,46732801359908),(1335,5704704053),(1336,1139534415615606868),(1337,900799097895395409),(1338,1139529467276009619),(1339,92368641007625),(1340,9076811514592278274183),(1341,887272903971323924),(1342,436895898602283028),(1343,30829305680793252013326340),(1344,4280081520999218651209),(1345,130300517253180),(1346,53332622876701),(1347,32989040254996),(1348,1139532216055480416),(1349,14966071388),(1350,887272904441110610),(1351,4899397639),(1352,1220630),(1353,9445872506201683009693),(1354,9445881522749001547966),(1355,100063075033111),(1356,6715317457704702353462),(1357,968374535534575763),(1358,531454996156563478),(1359,1122326),(1360,972894631594008597),(1361,531470389453570070),(1362,9335092958717990576297),(1363,1031448573777313925),(1364,563017031214735452),(1365,3556835333),(1366,68725181423645),(1367,1139528366354497600),(1368,571997517233665424539738456211),(1369,9371909852130196578344),(1370,9224480046622218576019),(1371,33854018585804027250196524),(1372,12215189558),(1373,4280027464057848479773),(1374,531460493849042982),(1375,69218825493250814065942697),(1376,563017031214342189),(1377,623979815286658158755778363540),(1378,15369609379),(1379,972895731307806868),(1380,68723839205405),(1382,69825901289545),(1383,633883637795502616463772221585),(1384,9408979015305954599074),(1385,954848893044170884),(1386,633902376256405123706014400657),(1387,9335065917328211648672),(1388,161084493905996),(1390,9445746397715535339721),(1391,631419243840446821342454792354),(1392,2576175538829833489089161882615852),(1393,8523409190731657134287),(1394,9076811514592278274246),(1395,9076770979995400183955),(1396,972895730301067411),(1397,9408965501208202059959),(1398,292768064330891286),(1399,869298643609600157),(1400,1031448570488528965),(1401,999917878962077875),(1402,609133602681357510002217107588),(1403,68726724976693),(1404,42540407589477549259031706479166587036),(1405,8523620407),(1406,38387490413869084560539692),(1407,563003285574426644),(1408,69827377684535),(1409,9076816020391130185906),(1410,77379554463064067738771616),(1411,77380587521266241387438240),(1412,77379554476576516559077533),(1413,1139528367697477686),(1414,1144052858179518559),(1415,77380587498735597457416340),(1416,8523251547150365376687),(1417,633893309312767021187264168093),(1418,12080193588),(1419,69827377741886),(1420,69827377684542),(1421,9408708773487305965734),(1422,117657878831238),(1423,109407246131222),(1424,534852968530387162199607001220),(1425,562997787881611284),(1426,15436677288),(1427,68725987065885),(1428,1108012517093875847),(1429,563005484463366173),(1430,562996688168656916),(1431,51682885672982),(1432,252555787978608090124245843972),(1433,1022420481855627428),(1434,9408879935013365555335),(1435,9298190461721445212293),(1436,1139534415213011092),(1437,9408852906269715513494),(1438,5192923331760982391001969734385824),(1439,1867817),(1440,1026926276680384599),(1441,8449437547608159715461),(1442,9076874545743393079471),(1443,633902378470018916152197423266),(1444,626473526762809314453939830934),(1445,68726725238869),(1446,534850852725456145193412255826),(1447,8523368653936024158343),(1448,122608365330557),(1449,139103254085719),(1450,77380661402821421431185430),(1451,454893802491289620),(1452,562985691106394148),(1453,9408970012501860516002),(1454,1139516821281816738),(1455,8449437547607555735699),(1456,534855084039827981211637301380),(1457,7969930299079092404295),(1458,9298059818841827450941),(1459,77075810226508334890238102),(1460,309519165997544756919897989124),(1461,1638441),(1462,7121258459653295325332),(1463,8523358268),(1464,15302557813),(1465,292182262348916477983153790980),(1466,98966516703367),(1467,69218936178211705030828084),(1468,1139531116745236676),(1469,62126769553425),(1470,12684107831),(1471,531472588476923942),(1472,15302295604),(1473,17047519358),(1474,15302311990),(1475,15302459505),(1476,125357748830262),(1477,16913301628),(1478,15302557780),(1479,69823768085966836477624372),(1480,810733703222796343),(1481,522466313918402277334697787524),(1482,900819985864597567),(1483,5192923331761314540496532849467602),(1484,125357748813876),(1485,68723839262749),(1486,35737819324445),(1487,9371986446864738533545),(1488,77380587377132908953485472),(1489,37480131907821365780660252),(1490,846777897163571333),(1491,62128917282893),(1492,130307430523045),(1493,571983915489803958286568579094),(1494,4686036006804833181781),(1495,1837521980522930254),(1496,9445881522749001416894),(1497,572017630178107414),(1498,869296994543485073),(1499,7674638256168252833812),(1500,218256749289476),(1501,8523620444),(1502,7121289990348714803263),(1503,64875347238962),(1504,450580),(1505,1837530776884428881),(1506,64079746868077093224218708),(1507,68010268680581851062206621),(1508,65894242622850079749456006),(1509,6510313563),(1510,8523595831),(1511,69826907979831),(1512,7674638256168252833814),(1513,69826572197929),(1514,125357211066432),(1515,5704491030),(1516,5704704029),(1517,522468140417458196),(1518,47832917008403),(1519,64875347238931),(1520,696339),(1521,6510305365),(1522,8302025743299115630788),(1523,450568),(1524,8449626720235536687237),(1525,9445881522747390746814),(1527,130307430523052),(1528,531470389923471382),(1529,77380587498728999716487330),(1530,62128917225549),(1531,74357129229059453252870342),(1532,4362526768),(1533,222653050953734),(1534,65289669037080275546341511),(1535,109963377516598),(1536,9408812373322977894601),(1537,9335025395928628043977),(1538,1153060607123431581),(1539,62128917282895),(1540,64874877435942),(1541,77379554490087313092378676),(1542,139653413634174),(1543,8523287566048020906046),(1544,1148557008100139191),(1545,9076667383459068944534),(1546,522468140014272531),(1547,69826908004411),(1548,218257957208068),(1550,4899282966),(1551,9371914363979785339006),(1552,68725986992208),(1553,6510215247),(1554,1837530776884428879),(1555,1825610005946730888148992617971740),(1556,125909249695949),(1557,990910129817329812),(1558,8117535783463566090397),(1559,4362461201),(1560,563013731270271035),(1561,563013731270221853),(1562,572024230804594735),(1563,572022030170726447),(1564,1148557009039663292),(1565,33853243727977340482420752),(1566,8523395679932775022793),(1567,869298094457921684),(1568,9076798001594171465878),(1569,9298127387684947132540),(1570,35062427865067093559443476),(1571,563013731270271021),(1572,869298644079050780),(1573,1139516820879220884),(1574,85769423872053),(1575,9445881522748330090677),(1576,1139516820879220900),(1577,307037240588845604124800106500),(1578,9408695262138332397718),(1579,74355690162291986120744989),(1580,423386199030833174),(1581,69825297129531),(1582,1157565308946219072),(1583,1157494381789184064),(1584,1071983720276877513),(1585,990910129817288852),(1586,15302574166),(1587,572024230804987983),(1589,4899282964),(1590,8389140539),(1592,1026940575633997924),(1593,103912238129181),(1594,1040449725718405270),(1595,69827377766462),(1596,7932969250889076744342),(1597,76170185763930494244798588),(1598,1220663),(1599,8117535783463230546077),(1600,6375858196),(1601,4899266567),(1602,623989487689483388551901184148),(1603,3691323409),(1604,68009198607271792415768617),(1605,32988906012692),(1606,33853944789827131770781740),(1607,15436611648),(1608,68725987065941),(1609,5111734264969938942165281173471397),(1610,68725584339004),(1611,1819489987478298665),(1612,69823350833199),(1613,609131789255712103356866003041),(1614,981902380337037398),(1615,9408947493957323702462),(1616,7969961829224622252167),(1617,65289853509026811628535944),(1618,522468140417458244),(1619,959372835784401053),(1620,67959316887796713064781268194364342301),(1621,1040453574143418569),(1622,8523368657784785150088),(1623,950363987329343654),(1624,74357129233564152391712914),(1625,1824027674583752780),(1626,100067638149143),(1627,14831853662),(1628,64877494984723),(1629,53332622778385),(1630,10133872669),(1631,1130504673687797908),(1632,8523395679381877997718),(1633,9297978721614351212598),(1634,959366236432547868),(1635,119860593524848),(1636,9335047902374241239068),(1637,7859209291242790887558),(1638,968391031363379333),(1639,1148524020133961863),(1640,68723839205421),(1641,5132058759699407531524040141357188),(1642,972891882211819653),(1644,4645119983101873238202779488133202),(1645,77380661420849021262217422),(1646,1153060607526084765),(1647,65289669010057028514799751),(1648,7969916788280344584325),(1650,8191327264457543311495),(1651,69823657410009289765077124),(1652,66498484090639526938181777),(1653,64382089111547529435299997),(1654,139654017458350),(1655,68010268698602296885616785),(1656,68725181661213),(1657,35737819275286),(1660,14905261979071758606377),(1661,64875548565557),(1662,292184680458810123172515741715),(1663,6510207049),(1664,157909629654286698483545790378371950616637),(1665,463906499438460975),(1666,563017030878896181),(1667,828755251309903921),(1668,77378373722800370482413725),(1669,1153060608130384091),(1670,1148538315999994054),(1671,4362526758),(1672,6510313559),(1673,69825901027369),(1674,69823350931511),(1675,828762947890700311),(1676,77379554490087314904653984),(1678,8818331890087829471368),(1679,105016045478050),(1680,12885499968),(1681,1638568),(1682,69827377766429),(1683,9408979023553499766974),(1684,62128917299273),(1685,62128917282833),(1686,32988905766917),(1687,51682885673015),(1688,9224480048822248685746),(1689,69825498619933),(1691,51682885648406),(1692,9334921799940239065116),(1693,69826572460105),(1694,42373057341170530489616977655539933334),(1696,6510272592),(1697,9372080965826292457557),(1699,9076770979996407218326),(1700,6678478045741919027240),(1701,117659958689812),(1702,7859128219301800099880),(1703,1148557007496159389),(1704,8707894651362471190696),(1705,69827377872951),(1706,1139534415213011077),(1707,633902378470036933849577357485),(1708,1153060606586691772),(1709,125358687789142),(1710,1144006670839177256),(1711,8449622216635707965641),(1712,77077544414110445611589794),(1714,8449437547608159789189),(1715,531458295094239270),(1716,68725987041367),(1718,34088551882774),(1719,9224480049372071608498),(1720,990910679573217413),(1721,7268863942938726662278),(1722,3557007382),(1723,544758000333963606812479692934),(1724,68725987008541),(1725,8117540287063193264261),(1726,15033229408),(1727,1148544913740783817),(1729,53332018856013),(1730,9445881514501254799550),(1731,8523368657784918950023),(1732,8449559153044570308740),(1733,68725986951245),(1734,68725986926665),(1735,69823350825001),(1736,1008911878170869847),(1737,8449581680390569533588),(1738,65894242622850078675615876),(1739,562985691240636452),(1740,563013728652902429),(1741,1040457422299799716),(1742,1062975420436652196),(1743,609124836788429574634028155030),(1744,9076770979996205965462),(1745,64875347238965),(1746,972894631594926228),(1747,8523276341),(1748,77379554490089513994952861),(1749,9076798002144061571207),(1750,130307430326444),(1752,4899127313),(1753,30240126828573),(1754,1139528917520589001),(1755,1040401338749952055),(1756,986407079945396372),(1757,1130525566757953671),(1758,62126769496081),(1759,810733703222796336),(1760,10134134813),(1761,76170776262444622657790148),(1762,572025879736934462),(1763,572025879736934455),(1764,74357461319984127709347991),(1765,2751627281),(1766,46731995881489),(1767,8449622216635707891860),(1768,990910679572709523),(1769,544758000333999643855835906182),(1770,8449581680389965119635),(1771,127008962543780),(1772,1139534415481462938),(1773,995412629462950021),(1774,571992890830938160),(1775,9408852908469007302810),(1776,1153061706366836926),(1777,9408852908469007327386),(1778,7315398701),(1779,1148557008704381135),(1780,1148538315932745878),(1781,1819516376227233845),(1782,571992890495377430),(1783,138554371571901),(1784,9076798003793396162695),(1785,860252403705225238),(1786,129757741613093),(1787,67405584369311056089612424),(1788,633883637795466583818462560413),(1789,4612208489316181753924),(1790,9076622340864584368191),(1791,9076798003793396162710),(1792,9076816015442857910427),(1793,1819524076029878325),(1794,8523224525001905701000),(1795,7932955736241568268438),(1796,15052980062794308747337),(1797,1148557009039925461),(1798,77077323039690006419898420),(1799,38385719337267581029810204),(1800,828762948898160788),(1801,68915413108917429611495476),(1802,1076430138319487070),(1803,1031424932129874068),(1804,7416419872882549883013),(1805,68723839320117),(1806,65289853509024612403519621),(1807,2535548814156867580247910194921476),(1808,1040457421293019302),(1809,139654017433777),(1810,1031430430090764457),(1811,8523251547150365376678),(1812,47832447107091),(1813,1148548762367180998),(1814,8523265061247782297736),(1815,1837528577726980174),(1816,13423247412),(1817,1040457421293019305),(1819,563003285440069692),(1820,959366236768223379),(1821,1013429776953188487),(1822,1884233),(1823,68723033800733),(1824,51682885484599),(1825,77380661434359819607441570),(1826,1139532209276231701),(1827,995412629462950000),(1828,118211795648564),(1829,1884388),(1831,51682885427238),(1832,12027736547755672788998),(1833,139652338819167),(1834,8523538497),(1836,218257957208073),(1837,1013424827204247604),(1838,66498779238544706290983045),(1839,9298199470571913838793),(1840,1031442526463664276),(1841,1139548160517701693),(1842,1867976),(1845,8449626715836416032917),(1846,9445872513898264404125),(1847,4612208489316315996180),(1848,15436513332),(1849,14362787959),(1850,69826572197905),(1851,69826371133505),(1852,6789194547778630516869),(1853,633902378470199077181333184674),(1854,9445746396616225054880),(1855,69823804974946435258982534),(1857,30831113605845255811284996),(1858,631425893818038048723517841570),(1859,9076653871010986516646),(1860,999917878961578119),(1861,1040455223679312073),(1862,8523726935),(1863,7919591511),(1864,1130524467044843668),(1865,572017629976780822),(1866,30830486416546749686530052),(1867,34088551882790),(1868,626466878925324163788406595746),(1869,69825498677335),(1870,14832099425),(1871,77078356084376432981581986),(1873,1022438075987951764),(1874,712712),(1875,6510329933),(1876,64381498707634834069553192),(1877,8523620432),(1879,64685390401004481809137736),(1880,314472437385806328193257930796),(1881,15302098972),(1882,21762140573662811898560516),(1883,972888033719263313),(1884,968375087236694163),(1885,3320765255821304053764),(1886,1819489987276906525),(1887,999917878961954963),(1888,77380587498748243787415740),(1889,66801121450496542247518344),(1890,65289853518034010883276933),(1892,8449599694788474675347),(1893,116558701961237),(1894,8744747577974843482260),(1896,9445800424966601416864),(1897,712724),(1898,29319956358351318570876972),(1899,26642407428),(1900,454899300049502253),(1901,8302030245798761365556),(1902,9076838540038265684103),(1903,340319257460493890709275695937201821098118),(1904,1783478785128718412),(1905,66498890031625530464845957),(1906,8523538514),(1907,35738289152045),(1908,1022421581367271574),(1909,1108016365720846375),(1910,1071983720276615337),(1911,4612208489316181753876),(1912,3763527634444456624148),(1913,8523251547150365376647),(1914,1112492474403037317),(1915,122601385664567),(1916,571992890965155862),(1917,46732801130504),(1918,8707894617271704395796),(1919,37783101318059662709833774),(1920,69823350890518),(1921,69822679662614),(1922,11208220727),(1923,91817140215858),(1924,69827377856572),(1926,9408979015304142626978),(1927,77380661402825826122817742),(1928,5839069225),(1929,28715308994614063085436932),(1930,77379554490085665703985309),(1931,995359295028215876),(1932,46733808074805),(1933,5192928282312287580956676186341428),(1934,1842007985816510510),(1935,4612091385279905538096),(1936,218257957240850),(1937,2398355986297934716950),(1939,851250152923914288),(1940,1112492474403037348),(1941,68010268698602297355378833),(1942,27203708975718360921841673),(1943,563003285440045109),(1944,139654017433791),(1945,69823399142073764716929186),(1946,2140070035821533782020),(1947,3691151379),(1948,563013729055580196),(1949,11207712823),(1950,69827377504309),(1951,563013731203326020),(1952,2271810629665761341916591130017801),(1953,382837857251065897),(1954,405370700942639145),(1955,1139537714687090857),(1956,968389930576437382),(1957,247615211824315199224088666133),(1958,2353007129840065493153653249900616),(1959,77077323008161509486805126),(1960,19647295310230786880356356),(1961,1837537375027994718),(1962,224855966539780),(1964,563012080190865453),(1965,47832446869511),(1966,1108012517093662759),(1967,30829748429675369062522886),(1968,1220695),(1969,103915861745684),(1970,1819524072808636460),(1971,15089900570890291265540),(1972,5839052807),(1973,8302030241949530955840),(1974,963856087936049173),(1975,53332153114644),(1976,7379508356583530872853),(1977,454899300049461268),(1978,1008898681883779112),(1979,123314713682215924019118158),(1980,66498041341741466231685172),(1982,77380587539282836839481501),(1983,55617340012335922936791142),(1984,9335165016312028504233),(1985,8302016732800856170608),(1986,819754093932625941),(1987,213859374194732),(1988,53331481927709),(1990,74356059178275094828253334),(1991,292763115857453076),(1992,1148522920622260288),(1993,1783494178157273166),(1994,77075773310498890396647488),(1995,9335047906772287815708),(1996,217707664891948),(1997,1040455772226904199),(1998,77379554490089514330611913),(1999,67707963033333395198836788),(2000,105011884179550),(2002,16912810108),(2004,9445881521098123124919),(2005,2662693),(2008,810733704968315012),(2009,631425892895669319290288210022),(2010,129757876101316),(2012,563013732343971891),(2013,981897982156128310),(2014,9298172442926567202940),(2016,1035947774888738918),(2018,1157565304919687264),(2019,9408708777335999340706),(2020,77380661164108104280064160),(2021,58337644489923968843964578),(2022,8302030241948725649460),(2023,981897982156111924),(2024,1476534279),(2025,2751643655),(2026,9408978994412616229012),(2027,981897982156013608),(2028,1842018978315280401),(2029,77078355922229801415622816),(2030,563009333223759925),(2031,554006529867948068),(2032,19275834340792590995299066704159719430),(2033,1819489987679658030),(2034,6198808639032118452264),(2035,1008905279020638229),(2037,391858252457369607),(2039,98963563388949),(2040,1026919677798555669),(2042,1040457421158785193),(2043,77077322904560024413290656),(2046,9408852893623184072861),(2047,5838905373),(2049,1031427681043259561),(2052,37479061875055253954797596),(2054,1040457422299537541),(2055,869299743725289634),(2056,1040432131384615062),(2057,62126769496111),(2058,9371986422125726867606),(2059,10847144917140509089798),(2062,8523251547150365376681),(2066,8449478080004202184840),(2067,224855832305670),(2068,1153060608063275196),(2069,35737685041172),(2070,54710461162168716744695956),(2072,4280135550448905371693),(2073,4686022498752313917487),(2075,88255274563518880117227524),(2076,5922750836580503042455890636734468),(2078,633902378470293655521213210786),(2081,1008892084881104917),(2082,68010047270111171421732997),(2085,7416419876731041906833),(2087,1139536614974136489),(2088,572010484829167671),(2089,30830929165428868883472393),(2090,58337681405931764137042065),(2091,74357461319976430255505543),(2092,1108012517094113391),(2095,572022031244574771),(2097,1013431426018943123),(2098,563000536661114948),(2099,21762140668239504054755332),(2100,4280027476150395764741),(2101,30829305680793252013350916),(2102,77379554359464781218594973),(2105,8264843975289668870229),(2108,68008718906355283084607510),(2110,40133650972679),(2111,127004733988935),(2112,77077839584549018143350918),(2113,77078245480481431733387407),(2114,1062975419631083653),(2115,3136216737647807332357),(2116,135805055565988),(2118,2069021206831636285093404989341700),(2123,9371986446865275478185),(2124,76775312972716488426594454),(2125,2028451434957481429006239620284422),(2126,5922750836580945777829956307550212),(2127,1148544913941913775),(2129,9371648620261259255829),(2132,9408979014204631015586),(2134,1148557007965921437),(2135,9445881522749001294014),(2136,77380587377135658604675126),(2137,3579087231799477313542),(2139,1139511872942481555),(2141,9335083938325132976273),(2142,1031448572972146821),(2145,11275567132),(2147,7121280983148990349448),(2149,17047027838),(2152,125359358877792),(2153,15302656096),(2154,69827377872990),(2156,12080971828),(2158,1040457421158686853),(2159,1040457421494231173),(2160,9372054001961546399910),(2163,69826572460049),(2164,19275834390316237638534209163440996356),(2165,68727664771132),(2166,1139527816062607517),(2167,1013429776953188485),(2168,4279883343371408932869),(2171,1819489987679600669),(2172,756690505009790997),(2173,47832446976007),(2174,1035913683047981077),(2175,1842034374364053553),(2177,1376359),(2178,35738289037329),(2179,15033172009),(2184,77077544220451813343961250),(2185,77077544224957611994587298),(2187,13423263798),(2190,522450546083667988),(2193,423386197420032007),(2197,1026930679089078336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724649 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280c07bc00109c9 0x27242658441080e 0xc9625686a7018e 0x2e142ef80c701ed) (w 0x21c42328b2e81ef 0x3dc1e287991eaa 0x177c44c853b064a 0x132c2208943170a)) (q (w 0x12b435380dd1392 0x101c06380f505b2 0x3744a1889881eb 0x42328a0281ef) (w 0xc964388395165e 0x2e142ef836b820e 0x133422084071286 0x12b426580f70a76))) (q (q (w 0x10c09444e58d4e 0x1194565ce9513fb 0x3340868d2f12be 0x3fbc30a84ad01b2) (w 0x2fb606d888295b7 0x101c2728adb1f09 0x2f471344e583ae 0x70c84b8f9b0762)) (q (w 0x442ed8e332132 0x2b6c06d8e7095b7 0x3ff430f8ff10076 0x28be16c8a2f1fde) (w 0x4232851d1405 0x41c4388395165e 0x12b426684cb0882 0x28bc20385df0d4e)))) (q (q (q (w 0x3740eb80f509ca 0x41b41c681508003 0x2ec05e8e2702ce 0x26fc0e18eb307fe) (w 0x2e2c7258b23105a 0x14cc16c80110002 0x3d42728a2f0996 0x1a9c25680dd03ae)) (q (w 0x38b40c8900e8003 0x1fc01d8e4b1c0a 0x37427282d90002 0x3bc2000c0f50022) (w 0x9dc15b899903a6 0xee08686bd01b6 0x2f606c80cd1595 0x21c4697894308ca))) (q (q (w 0x101c8818ab9021a 0x14ec1b540f58002 0x75e4e484cb0882 0x3d405c90d901b6) (w 0x1edc2058fa50bbe 0x12b435380dd0002 0x18b442a4001880e 0x242c32140f5915a)) (q (w 0xe521b5c6a701b6 0x9d413f82a7018e 0x1b3433284e30656 0x36dc1f190cb1c56) (w 0x2ae40868d2f12be 0xdac86c80b905c2 0x4425682c72186 0x176c2ef80dd1f4a))))) (q (q (q (q (w 0x3d607a87b70816 0x3f743d4863b1be9 0xb1e18783b7098e 0x245a07ac00101e9) (w 0x9d4846436b93b2 0x31c06c80cd0436 0x226407b8653021a 0x3fd405c85f10796)) (q (w 0x245c30a8407032e 0x3745c5836b0bb6 0x3dc5f68ed281ef 0x12b40eb40f781ba) (w 0x101c06d85df0d4e 0xc920ebc0f501ee 0x11042f185e90216 0x325414882951392))) (q (q (w 0x154c18780db149e 0x3dc353840703ae 0x2e120ebc00101ea 0x392c07d810d2022) (w 0x14ec82981268437 0x12b44e484cb0882 0x392c2fc80f7080e 0x21c43538b2f08ca)) (q (w 0x3d40eb8b810436 0x3347b48e94872b 0x2cbc232839501b2 0x2e042fc821b10e2) (w 0x75c07a84071c96 0x152c7b48e1e8437 0x272426480d9019a 0x1a9c5978465095a)))) (q (q (q (w 0x2f44a1439590e2 0xe541db8ff510da 0x17e459784650bbe 0x101c43883e31c66) (w 0x86c0eb80f501ee 0x152c3c68e1e817b 0x385c4918cd908ca 0x12b406380d9019a)) (q (w 0x1a9c59788710bbe 0x11041924395832e 0xe544e484cb0a3a 0x2cbc05e8c8f1ce2) (w 0x3dc3538407095a 0x177c0eb800101ea 0x20a000c1070436 0x34046524083805a))) (q (q (w 0x109429d8c951696 0x2bb205ec6a7095a 0xdd474340f58626 0x75e008837481ef) (w 0x2d2c05e85e11949 0x3b4205ec6a70a76 0x1c261421b86fa 0x176c7198e7f001e)) (q (w 0x245a192c42f0856 0x1cb21bec8d30c56 0x38c21cacfc506da 0x445c2fc8ff50076) (w 0x348c73283c1064a 0x36a201dc00109c2 0x2e545bd44258e72 0x33a261c1650fca)))))) (q (q (q (q (q (w 0xcf471882771186 0xbf41778d610402 0x227c261814f02aa 0x13242a689af084a) (w 0x1a9c46889c9018e 0x2dac6918011095a 0xf0473285db0bbe 0x488b80dd06fa)) (q (w 0x38c413b80ce8987 0xbbc6b08201067a 0x440a7815505fa 0x176c2ef8b6b1a46) (w 0x31c88b83c11cca 0x1fbc54b8db0819f 0x27247f580cf02ca 0x488b84ad0d4e))) (q (q (w 0x26ba067c4c30c56 0x114422480cf10fe 0x131401d83b708aa 0x3741be84ad0d4e) (w 0x348c73283c1064a 0x3fd201dc4e10002 0x348c5568e31151a 0x33e2a683c11cca)) (q (w 0xc9488b8ef70075 0xf047328d2309c2 0xae4303403b8002 0x27ea0a7c6cd0e5e) (w 0x176c73f800707ba 0x445c1f189608573 0x39941e0803b0572 0x138426280dd1a46)))) (q (q (q (w 0x341ff42ef8002 0x65c1bd902c864b 0x348c13a82771c62 0x7140df8b7f1cca) (w 0x445c177860b0356 0xec06789af0572 0xf042ed86cd06fa 0x13840088d231cca)) (q (w 0x1a9c06e84c50d7a 0x445a01dc001095a 0x348c2708e7f1602 0xdf41e08e650bb6) (w 0x166c4a940cf81ba 0xdf44bf80cf038a 0x37435e8d230782 0x401d80cf895a))) (q (q (w 0x32a42a88a1c8077 0x10a436d86a31dfe 0x1be215cc77b0f6a 0x390a177c6dd0a2e) (w 0x236a22ac5a50e6a 0x42481344c381ba 0x360a271c12b0252 0x409c79b44e5890e)) (q (w 0x138c03680670ea6 0x39642ce809289c7 0x89c0af815b00ce 0xd6c5bd812917c2) (w 0x403c165409392d6 0xec451415b85aa 0x118c55b415f9142 0x16d457e82330ce6))))) (q (q (q (q (w 0x3662113cb1721aa 0xf4c2f9451d8d5e 0xba417382b48aa3 0x169439a85d085cf) (w 0x1b3c2d28daa8bc7 0x19ce0728dd08bd3 0x49a3bdc5ff2119 0x3f023c6c06b01b2)) (q (w 0x34446e47b58946 0x2c241c547e581ba 0x21fe0b2856d0bae 0x2344b5824f176d) (w 0x178c4888fc10716 0x12dc26c80c702ca 0x1cec45488dd0ada 0xe2e3f288eb10fe))) (q (q (w 0x167c2e784a50781 0x5943f288eb0716 0x1b5c44a438b8ada 0x24c07d81050282) (w 0x1cec25288a9119a 0x376458485cf025a 0x178c488890d0b3e 0x59406e88eb0ada)) (q (w 0x4b624e87b48127 0x24041db864708b5 0x19743d186b10992 0xa6438d89330dc2) (w 0xd6c35384390de6 0x42ec7254299919a 0x23439d88a90532 0x175c2be85a31f82)))) (q (q (q (w 0x2444049812d0b9e 0x15b40a185b30bc6 0x24e06e88eb02ca 0x4b62848e3d1199) (w 0x24e06e88eb0126 0xe2c24e85a30b9d 0x23740b2856d0a0a 0x34447542998126)) (q (w 0x24e04988dd0532 0x22a214cc7e511d5 0x1e440b3890d1cea 0x10121c5c0930fda) (w 0x17346dd84f9093e 0x173e34b868d0856 0xbf419d8b6f1151 0xa642d289110716))) (q (q (w 0x9844b589108717 0x59c454890d0f56 0x15b4215838b0ba2 0xe2e14c80930fda) (w 0x5dc27d80fb1b61 0x168c0e685cd119a 0x15b423a838b1f82 0xe2e14c80930fda)) (q (w 0x24c3f68e751219 0x1cd4488873b1152 0x24e14c812d0716 0x4b6232846721a9) (w 0x10f421485370929 0x118c23090d48717 0x119e137904a88cb 0x259c09287210009))))))) (q (q (q (q (q (q (w 0x15242c481290f72 0x18fc61340058a82 0x1be437a82e7041a 0x21a4068885a892b) (w 0x19762b38d7a8bc7 0x1ac625c85571abd 0x65c712899703bd 0x1fc73c47a385b6)) (q (w 0x234c7708b4c8f6b 0x103c010853f0e96 0x132c080810b00c2 0x27241db81250256) (w 0x1384262850d095a 0xec47e86bd0d4e 0x117c29a8c528203 0x16e449685b70092))) (q (q (w 0x23f425684e71d4e 0xb8a024c0d90076 0x3d9c0948871081a 0x3ddc35e84ad1eaa) (w 0x33402485850afe 0x23f4256810101b2 0x12635e86a70076 0x17fc2a38a8119f9)) (q (w 0x43c7148bdd10e2 0x9c2080c6bd095a 0xe9c1088a630472 0x324a085c3710756) (w 0x43e2ed8d9b079e 0x14247458fbd19a9 0xef4267423991fa 0xb8e14089e084e3)))) (q (q (q (w 0x1e9a1dec367129d 0x65c825440f8b1a 0x1d445fd8f3689cf 0xbca286c8571d7a) (w 0x4ac03482630b16 0x1d3c3a88bfb0f0a 0x26f44e5883d21ee 0xc04188810901fe)) (q (w 0xd5435f8d151e02 0xbce78081090a1a 0x355a180c3f50841 0x70c0ec43118672) (w 0x4943d0812a83b3 0x95e12b8cd08673 0x10a41facbc31b15 0x14367a985850afe))) (q (q (w 0x161c2a3c5370b6d 0x1e862c38a1e8bff 0x2b923dcc9751c61 0x1a2a3f2cfcf080a) (w 0x1aac5e1468b8d86 0x41c27446ab8c7a 0x21fe1eb84de8fdb 0x128c24e8a790fc9)) (q (w 0x12042dc47e5938a 0x19b451287328903 0x242e0c88e189187 0x3942496cde51e11) (w 0x19840ae848f008a 0x1d8c3ce87cd0262 0x3aac21487a70f4a 0x161c65c893718ce))))) (q (q (q (q (w 0x1ae42fc8361020e 0x15242a285370db6 0x1ae438c811f1106 0x47c44185870db6) (w 0x1be2022c5870b6e 0x1b6c3518a1d0eaa 0x11602288848263 0x10ac4c180391b11)) (q (w 0x176c6cd83cf13f6 0x142c428862310f6 0x14bc55a88428073 0x403471986b11f36) (w 0x2e0436a85db1dda 0x220458a88730072 0x11443c803b10ea 0x25c45c04039823e))) (q (q (w 0x436401c8e3110ee 0x1161ac874e8073 0x2cdc0c990571085 0x1a741448b811e8e) (w 0x17e440d8f7f1432 0x70c01c87130daa 0x214017819e82bb 0x3814135821310ca)) (q (w 0x16c889819303be 0x2e64042c1c31c66 0x67e40d803902ba 0x4a41c280611a0d) (w 0x2c6c80e886f0692 0x444c48588430512 0x3ec042819f105a 0x70c01c881b02ba)))) (q (q (q (w 0x7840c98b80810b 0x67e094806102bb 0x1f747cc80630e95 0x67c127826b070a) (w 0x70c07d812912ce 0x80404282d910de 0x93c0ae419f8152 0x41c094838500c2)) (q (w 0x576437834910ee 0x574135c3f70681 0xe4144819f18aa 0x21604282d90386) (w 0x57601c8b351701 0x78410990851701 0x574421819100fe 0x21d2042c1c3010a))) (q (q (w 0x40341f1887710e2 0x315407d8e3312e2 0x2141ba81c32222 0x35ba0aec0391036) (w 0x2cd40ae8843017e 0x444462a87d10daa 0x206c04283750386 0xe67188b810072)) (q (w 0x4362042c5490b75 0x289450840398072 0x180c399415d83fe 0x40c813419f8a06) (w 0x1e9c72c812b0252 0x13945f18be10852 0x1bf42dd434199fe 0x180e2a4831506b3)))))) (q (q (q (q (q (w 0x1bd2311c96707d5 0x10fe2a285b5087e 0x24dc0838cb90c45 0xd0443946238b12) (w 0x185461d475592ea 0xc9c133810a8ec7 0x16747a2410b8e72 0xfc449242678b2a)) (q (w 0xc9e575829f0d32 0x3d3201cc0391ce1 0x1e765a586f50d06 0x13a422f80050b69) (w 0xe44368585021a 0x21e427081391106 0x1dd431190168b6b 0x1a0c259843f0f4a))) (q (q (w 0x390427484eb0096 0x43640e786bf1496 0x21e408685b50d46 0x4e4441803910da) (w 0x12e43c858909c2 0x21dc724875510e9 0x220a2dac8790096 0x392443a85b51922)) (q (w 0x1d56025887710f2 0x16d444186751841 0x21dc43c8e4910ea 0x187c3ce46758096) (w 0x308451184610cea 0x220c2a087550fe6 0x39242e288750b6a 0x19d643c804b10ee)))) (q (q (q (w 0x4142148fd91875 0x11844fb85830682 0x150433a87f31842 0x16d443a85c51106) (w 0x21e401c886d1c92 0x12e3aa804b10ee 0x15f42d28e4110ed 0x16d6025803910da)) (q (w 0x3d648e810501e9 0x41f22e2c03911bd 0x1d5613886758212 0x13623bac8b90095) (w 0xec43a899f0972 0x12647e7804b10ee 0x250c43980c7093e 0x21dc086804b1b62))) (q (q (w 0x1f723cec03910da 0x1e76025879d1cb6 0x21b45c885671e55 0x21d409c88830072) (w 0x1e7402588770076 0x1f342be88b28f9b 0x1f3643b803910da 0x5a46058e0d1269)) (q (w 0x21ba3e8c04b0e72 0x21d43ce87d10f9a 0x1f3602588770076 0x220401c8dbd10d9) (w 0x1f363e687d18fba 0xd8c7ad83eb14fd 0x292c2748e8f0e42 0x10e42da812912ce))))) (q (q (q (q (w 0x32242be87750226 0x1e7443b89350b9a 0x1ce401c886d0d7e 0xfae02587cd10de) (w 0xd8c31f894d0de9 0x1d443a987810852 0x259c74780c91eb6 0x85c08681250252)) (q (w 0x159c22e87fb1866 0x1afc1f585331db6 0xec43a803910da 0x220c351804b10ee) (w 0x21ba09cc8810272 0x1fec7b881691736 0x21cc0259079024a 0x2bb210bc03910da))) (q (q (w 0x38c21f5c3531eb2 0xec43a81390a16 0x4e6442804b10ee 0x38c21f5c3eb10dd) (w 0x16d60258139171e 0x1b3c02584a50fc9 0x3c6a3bac8850272 0x21cc39c849f0932)) (q (w 0x1f746de8db110de 0x220401c886d0eea 0x4e4367804b0b4a 0x21ca3bac8850b6a) (w 0x12c3ba85091b62 0x1274787479d8272 0x172c3ce87dd138a 0x12c2d285b50eea)))) (q (q (q (w 0x16d644281390d9e 0xfaa2e5c4331e1d 0xe443685d502d2 0x12c09c85a51102) (w 0x53a3bac8850b6a 0x19320a7c5db0cc6 0x14cc709814f1f9a 0x142443a82170ba6)) (q (w 0x21b45aa87750a0a 0x1b3c02585a50072 0x16d444088850272 0x1ce41f547759ce2) (w 0x221401c886d0eea 0x21ba1f5c8810096 0xe443684251b7a 0x12c44281390b4a))) (q (q (w 0xfac3ee85b51102 0x174c2848216884b 0x4e42d287390b9a 0x85e2da804b110a) (w 0x85c43782611b7d 0xfac3ee8881084a 0xfae1f587d0842f 0x156c7e7814f1ce1)) (q (w 0x2d54554887b0ad6 0x21bc39c86cf0b4a 0x2214025813907d6 0x85c299803910da) (w 0x392443a864d1102 0x1ee4441404b8272 0x32d2025c04b0273 0x2e02025c04b0072)))))))) (q (q (q (q (q (q (q (w 0x85e0258e3116ee 0x85c43b85c50095 0x4e46a9804a842f 0xe601c886d042e) (w 0x12e4738a85100d 0x3a9c2dc8205119d 0x39dc61b89cb0dc6 0x4e61ad838516de)) (q (w 0x39f422681491939 0x1594705850b0bae 0xfae6f3813e842f 0x10964b78a6f0071) (w 0x23bc1f58c9d0ab2 0x85c46b8029111e 0xfac2b4842487d7 0xa4447821711ae))) (q (q (w 0xc6c543421791ce 0x109652c803887d7 0x39b22dacf6d150d 0x369c44745c59d22) (w 0x15a464e464d8052 0xcd401c47758ab2 0x16842d38c9c8f3b 0x1f2c0738b5e8f73)) (q (w 0x28fc3d181e700a2 0x212c0cb8e25132e 0x3445c582db01a2 0x1f360738c7a8f97) (w 0x4a3e8c0ff0d91 0x2cfa3eeca7913aa 0x1cb23f2c0c71cc2 0x238a3fdc6cd0dd6)))) (q (q (q (w 0x344261481b8a86 0x20b6799841e8987 0xffa421c36320d5 0x158c43f48519b0e) (w 0x207640e803890cb 0x21b6478804911c5 0x21be0b78d19198d 0x3e0a439c56b0ab6)) (q (w 0x7ec2e885d70b3e 0x21de2d485ca90eb 0x3ac43cc0e507fd 0x2206075896290f7) (w 0x39ba441c31915f9 0x38fa442c6b501b6 0x73466348b3830e 0x1cec23a85651b6a))) (q (q (w 0x21060c088409173 0x2ee2467cda71231 0x242e6ba88df9336 0x197c0da883d046d) (w 0x331a116c365045a 0x142423a81fb0f22 0x34406e88e0846f 0x20f622b8cc68cbf)) (q (w 0x36c7228c2b11c1 0x23bc5e08925818e 0x24ba4a6c65f1267 0x1694139887715ba) (w 0x1b3c00888fb1f8a 0xfe464d494f896e 0x1b3c1e4825907fe 0x12dc6008e471af6))))) (q (q (q (q (w 0x276c4d249538a0e 0x34344b1c6eb0b52 0x391c6bd8953198e 0x30044a7851d101e) (w 0x245c0088507096e 0x17942fb8904929f 0x60431d84cf076e 0x245c2a0899902fe)) (q (w 0x59c439887492e3 0x21f440748738a12 0x25c447d8fc510e6 0x9dc4a788e101b6) (w 0x5ba4a7c94d122e 0x159c2eb85d1093e 0x142c43e880f02ce 0x3f14000c00111c2))) (q (q (w 0x10fc311497591f6 0x1aa427586830966 0x25d42c486bf021a 0x253448b894f11de) (w 0x2536468890d119e 0x35c53f85892245 0xadc1158ef10196 0x1afc4ab8277021a)) (q (w 0x61c6cd8904929f 0x23844a782150302 0x17e4468810d110a 0x331a10ac6bf122e) (w 0x32ac4a988858b52 0x238406d8970929f 0x6ac07c8663129e 0x1afc28e880f056e)))) (q (q (q (w 0x23441fb891704ee 0x85610a88ef020a 0x234410a80911265 0x115210ac94d051e) (w 0x379c47785a51f66 0x17e414780110122 0x32f440744558d9a 0xfdc43985091676)) (q (w 0x59c2b385d090e7 0x21cc00088ee9267 0x23ec7e28455122e 0x64a688d1042a) (w 0xad4173822b03d9 0x446741ed856e 0x85622187c28003 0x110e36785a91bfd))) (q (q (w 0x197c48b8b011231 0x3f14582886e88ab 0x158c11847c391f6 0x257c0168b628463) (w 0x1b6c87582fd0556 0x1f0c29984991232 0x12ac25c84df198e 0x25941e888650d3e)) (q (w 0x197c48b85b301de 0x1eda432c03b11c2 0x43ac17e89a305b6 0x155c3e189190db6) (w 0x39c2fa8dd50a66 0x245c470886507fe 0x16cc01c865f0076 0x2432432c8d10002)))))) (q (q (q (q (q (w 0x331c571886f8c26 0x37544c18557120a 0x21ce25f80e70bea 0x245c832836717e1) (w 0x140448c873b01f6 0x24bc663827303f6 0x233e25f86bf0022 0x149c5348a410189)) (q (w 0x12fc46785278ab6 0xa1429348cf8a66 0x76c4334527897e 0x15ec78183330362) (w 0x106c486873b01f6 0x2b8c0fd85011232 0x24bc66382730932 0x4446783b70a4e))) (q (q (w 0x21cc47084bf050a 0x409c521842883b7 0x6dc2ce81250d12 0xd9c3a3892b056a) (w 0x245c48686db020a 0x1cec28a8e8b1232 0xa8c43a8cc70e72 0x21cc47086bf03b6)) (q (w 0x2f1c534873083b7 0xad438c86890afa 0x1ce448c83670db6 0x245c08286a70d7e) (w 0x1cc65ec880e8a4f 0x127c29385d70ad6 0xcd439d82368a4f 0x76c1bd8730846f)))) (q (q (q (w 0x21cc47082370a4e 0x243411686c883b7 0x1a2425584b10a5a 0xbd410683090996) (w 0x1a8c35f82af02fe 0x153453483ff0036 0x7ec663422d901e 0xb6c77a452d9612)) (q (w 0x8b430e833310ce 0x110c0a0890d1232 0x149c280800d1d16 0xffc66688e10236) (w 0x23bc11b891703b6 0x401c82af10ca 0x41a43a941db91a2 0x16545218429204e))) (q (q (w 0xad449586890b3a 0x24641b386db17be 0x2384293852d0e72 0x245c35186bf1352) (w 0x1c5a116c105046e 0xd9c35f87470bfa 0x1f72293c90d0db6 0x246429389830da6)) (q (w 0x1cc447084b70bd2 0xe411b8917045a 0x155c6f1422d807a 0x16cc7e287c313ae) (w 0xec4708455046f 0x40ed822d11de 0xf244dc41db91a2 0xe3c535422d8ac6))))) (q (q (q (q (w 0x3e741ca872d09a2 0x3f14116816f198e 0x12e447789df1232 0x1a4434b869f096e) (w 0x5be08285b30022 0x2db4116ca3b10cd 0x30044778f610022 0x1fbc2ab8cc70cd2)) (q (w 0x23ba1c7c98302d2 0xffc06385e91da6 0x25941c785f509b2 0x16fc6558526871f) (w 0x23bc45c891709b2 0x5bc1c7891913be 0x1b4c2934395820a 0xe5407383ff0fba))) (q (q (w 0x277c47788b9122e 0x25944c1838f1232 0x5be082803902de 0x5bc4708a690249) (w 0x40ed8167020a 0xec470416f91a2 0x5bc284850b11de 0x14688416f91a2)) (q (w 0x197c48b8001021a 0x160b788fb11de 0xccc48b82f5101d 0x3c4a0edc2fd066a) (w 0x12bc010843b0212 0x4942dd812b0962 0x35453e8981150a 0x2f843a9438f8a86)))) (q (q (q (w 0x2f8c2c680690852 0x245c64889030252 0xf400882db1fb6 0x41457d8919045a) (w 0x300457d8918872b 0x141c25b8c2d1c8e 0x2b1a1cac39511c2 0x2cfc43344559ae6)) (q (w 0xffc0d081950963 0xb6c1bd82ad1342 0x4141998395045a 0x1d2c48187a6872b) (w 0x16dc03180690b1a 0x15e448b85150252 0x369419a80a90a66 0x12dc22a83ff09b2))) (q (q (w 0xe3c4708507199a 0x23ec1ca880f020a 0x7dc0de90c6872b 0x219c0308b6d072a) (w 0x49451d8129018e 0x8b21cac1050022 0x8b6082839505b6 0x30e473d85211079)) (q (w 0x31744b486e51d0a 0x125a1cac01106fe 0x1ec448b85410fe6 0x23840ed80e1072a) (w 0x41409280c71cc2 0x1457d8919045a 0xe40b788fb11a2 0x139a0edc8670002))))))) (q (q (q (q (q (q (w 0x1fbc0ed82db04de 0xe40b78005045a 0x203a0edc8d10002 0xccc34286f90a92) (w 0x6ac1d18c0905fa 0x1afc4ee81e50fb2 0x447e48c5f05b6 0x2041bf8afb1232)) (q (w 0x2cfc352886704de 0x8b43f781db120a 0x23ec000803911a2 0x30ea0edc00502de) (w 0x30242dd86851072 0x15242db858d0b06 0x7941ce81ab122e 0x241457d891908ce))) (q (q (w 0x58c040880f204a 0x1afc46880110136 0xb6c0ed816f11f6 0xbea116c0010072) (w 0xe760ff87d9144a 0x7940de8a9116d9 0x249c4d08a0507fe 0x44082816d0666)) (q (w 0x76c0b788d105b6 0x6f611680010072 0x2db448c81470739 0x9bc141816d15f6) (w 0xe6c132899704d2 0x401c8011037a 0x60ed816f11f6 0x51e0b18c870fdd)))) (q (q (q (w 0xe3c47087e50249 0x51c4078867020a 0x2ea4156414790ce 0x6f619a8c3912de) (w 0x140ed8001028d 0x6468816f11f6 0x45c1ff8a911685 0xb5463c80fb0232)) (q (w 0x16008817b0502 0x1e8a0a3c0b90815 0x440a390031f96 0x2860508e4a828f) (w 0x225c01c814705aa 0xe40a387b70002 0x10d20a3c001112e 0x5be28e831b0a92))) (q (q (w 0x3847538be30f4d 0x10cc22e8e9911c2 0x246450b8ced0b1e 0x264c0e38b5d072a) (w 0x197c47783f718c2 0x76e36a85db0022 0x203c0b18dcb0fdd 0x8b643380db155a)) (q (w 0xf8c1fb893711dd 0x245c11688e1021e 0x23443db840b03b6 0xa3c47d8001112e) (w 0xffa087c14710ce 0x5d472541db8512 0x15f42db8533045b 0x225c36b8c751882))))) (q (q (q (q (w 0x34c52088d10002 0x22041ff433591f6 0x27ac09a892e8737 0xe6c0728a9b15d2) (w 0x12dc6508335101e 0x225c46880110a0e 0x3ac438d41358002 0x163c4e585b70a7e)) (q (w 0xd241b886bb1232 0x3e34166890d0402 0x241448117137e 0xcd636b82d90022) (w 0x17c16480970a05 0xffc5c981c107f2 0x1ed202fc6d70022 0xb64008900f0726))) (q (q (w 0x265c3da81fe812f 0x17c04b82cd050e 0x1b5c16c80111292 0x2540b18335140a) (w 0x40c00f8eb480bf 0x28dc6ba8be10256 0x203c0b685430136 0x4d447080db00be)) (q (w 0x225c0a3810f039e 0x17e47d88d10002 0x117c02186231d29 0x32e404bc5b91d4e) (w 0x35a4094896709d2 0x197c2c48107122e 0x23ec02f88ef0d7a 0x35a404b893680bf)))) (q (q (q (w 0x259c09486bd0b12 0x137c4268442812f 0x30047238cc71af6 0x23bc4a98507096e) (w 0x238406380cb012e 0x234400882d1024a 0x26e48b816f101e 0xdc404d80fb1a79)) (q (w 0x4416c8d090e7a 0x203c02f8001112e 0x43e47d891702de 0x150464887f31889) (w 0x102a09ac6a901b6 0x3ec08388ef18ea 0x3aac231838a866b 0x1ae42c789791776))) (q (q (w 0x1d243a989190f5e 0x259c04d80cb00ca 0xcd451d81250252 0x43c433813511c2) (w 0x245c000889711a2 0xb64258409b91f6 0x23bc0088389072a 0x426a087c33b0cbe)) (q (w 0x319c34286830d66 0x3a9c5f080e10f4e 0x4940818be30b1e 0x2bf47d083a2866b) (w 0x24346cf820104d2 0x219c16c8949202a 0x3a9c5f180fb066a 0x1ae42c781250dc6)))))) (q (q (q (q (q (w 0x4419d810f1232 0x249400088970dae 0x43e468865f11de 0x1eda19acd3318bd) (w 0x445d08b5d072a 0xe2644b865f11de 0x9147ca8f630751 0x3ec1c481ef047e)) (q (w 0x23bc36b8d2706fe 0x49444b83710cbe 0x203c19a8d331232 0x1bcc000837f021e) (w 0x234432f88ef124a 0x91c4428c10821f 0x177405b83fe866b 0x5d46158d710b5e))) (q (q (w 0x14cc63a8c411b42 0x163c09285b701f6 0x36d465083351232 0x43c4708507096e) (w 0x197c47786d7124a 0x444b88d10136 0x1eda02fc05f11f6 0x51a04dc2d50142)) (q (w 0x409404d405f80be 0x2852050c011140a 0x238428583d1094a 0xb5401c40b78076) (w 0x2dc0d287ee821f 0x51e7ff8038816f 0x2adc0d2c6131209 0x12ac0968a291abe)))) (q (q (q (w 0x13ac2748951143e 0x41c2cd8e8d0dc6 0x59c2b382371232 0x245c01c8147101e) (w 0x142c35e88970052 0x69a0a3c03b11c2 0xa0416a81cf0bbe 0x174028841a834f)) (q (w 0x13c02d841a80bb 0xf3c71d805d0592 0x69c482817b0d62 0x4416a882107fe) (w 0xec470850b039e 0x2de44b80b7028e 0x24342b181750349 0x2ba44bb8141125e))) (q (q (w 0x1b5c2848011022e 0x22cc4824147896e 0x203c6668039122e 0x331a0bdc5090cba) (w 0xffc0bd86b11306 0x12dc0908ca1028e 0x51e36b85090052 0x3c2457b8b4b1105)) (q (w 0x23c2be863b12f2 0x203c0b38bc70ad6 0x1aec24f8439155a 0x59c2b589351232) (w 0x1472047c49f0a12 0x23c40786ef0d12 0x1a8c48680050072 0x23e4708029122e))))) (q (q (q (q (w 0x127c04783f719a9 0x3ec54f408f8a12 0x24bc24c85010836 0xf4c2848011198e) (w 0x147f7812482f7 0x23c0bd814101f6 0x1647086d70a12 0x14047c86f1209)) (q (w 0x3fbc0954005828e 0x106c1a480611826 0x15f424f83cd162e 0x142428084fb198e) (w 0xa7c48b89190dae 0x12ac78b417b8052 0x331c1db81210546 0x5a403e8ce10836))) (q (q (w 0x3ec51d87ef094a 0x1474583f702f6 0x142401489170d46 0x160a388e10dae) (w 0x5ee08c811707fd 0x73c25f89770815 0x3fbc53d41a58a12 0xd247038c1300ba)) (q (w 0x15f435c86db0e32 0x339434f84ab1232 0x6941ff8ca11312 0x14040a08cc7093e) (w 0x51c470800502f6 0x2dc47785090dae 0x225c01489170d46 0x3afc5a882cc800b)))) (q (q (q (w 0x2d841fc83ff0512 0x142436b817b1232 0xb640148917064e 0xdc458c891880bb) (w 0x203a05bc9170692 0xe407281479aea 0x31625d8e39018a 0x2db42b381470071)) (q (w 0x41c06280b509b2 0x7041ff82890976 0xb6400889490592 0x2dc01d88e10a16) (w 0x2d6014805d11de 0x2cc80e8d931c95 0x142c16c8289017e 0x23bc05b803b11c2))) (q (q (w 0x219c05a802900ba 0x155c71d8420817f 0xec470850b09b2 0x70402d8caf1ec2) (w 0xb6405f83ff140a 0xa402e88ef016e 0x23a02ec867016a 0xa416c850904f6)) (q (w 0x2d616c81d8811f 0xe4285865d1899 0x23bc01d80a111c2 0x2403f80b5011e) (w 0x225c002886700ba 0x6468800100be 0x168c0e684590af5 0xfc42d1847c800b))))))))) (q (q (q (q (q (q (q (q (w 0x17e54f904480bb 0x10ac21983f10009 0x201c6e687e8800b 0x175a047c8d710ba) (w 0x28da050c5d50a42 0xec47240b781b6 0xedc6fa40bf91e6 0xec40240c58c76)) (q (w 0x13c1644147900e 0x504497405180a2 0x1b5c284811715d2 0x29e428080128283) (w 0x69636b85090232 0x23720d3c50b0461 0x24a20ecc8eb0076 0x329c01c42318b1e))) (q (q (w 0x9ee1058290846f 0x34da166c3191e12 0x41c04b8125015e 0x21b43e58fa4815f) (w 0x10fc113432791e2 0xc7418485ff143a 0x152436d86a312ba 0x15042a48804844f)) (q (w 0xc7649785028613 0x155219ac02b0861 0x2d4c47343899d4e 0xe4e26188e88717) (w 0x25f21cac2ff1271 0x5a1cdcd8f1fc6 0x3cbc470439d8982 0x427c0ae43cd922e)))) (q (q (q (w 0x10d627b8e068863 0x34121ecc3d90019 0x16843fd44558d0a 0x117e06e88e688b3) (w 0x119e6bd86730769 0x1e0a23ec4a30bad 0x115414a43138626 0x12960b3810a892f)) (q (w 0x2142258c32b054d 0x7244e644c182f6 0xc421dac4c1076a 0x12c487c431186e2) (w 0x156c00644b1818e 0x47c46344c38ad6 0x1e0c5d744d191a6 0x20140748bc489cf))) (q (q (w 0x149e0828db08a43 0x14b614280e70555 0x2dca213c57f084d 0x376c43f455598b2) (w 0xfa4274457f801a 0x271c2104115822a 0x181a1f4c41f01f2 0x17f652681ff1a3a)) (q (w 0x283c07d81ab1981 0x117c46c45ff9bda 0x1a463318d8488bf 0x4c00b80190061) (w 0x662b48565001a 0x1ace56a8fc7159d 0x2d3a107c4b9041d 0x88c1c046ef9652))))) (q (q (q (q (w 0x1c668778cd48703 0x22aa398cf3101f1 0x2f2239ec49f0932 0x1e8e24f84991c76) (w 0x1ebe1fd8b29083d 0x21a2006c00d1b29 0x1641f447b19fca 0x134c2f643e9809e)) (q (w 0x1ec442a44d38d3e 0xc9600983248bdb 0x1ed62b590630ab6 0x11f2192c0170649) (w 0xe5c192447d82ca 0x3dac0b2847d1612 0x1b9c0184397872e 0x228406e88a28f87))) (q (q (w 0x198c2d589f48f97 0x124624887ee8fcb 0xc92006c0130019 0x3d7a009c5610aea) (w 0x15bc192483985fe 0x2146568883d8aba 0x438240cc8190251 0x17e40d58f5f0442)) (q (w 0x21be686832490cb 0x235a1cec28b0739 0x179c47748739e5e 0x127c19245e791d2) (w 0x21fe74184ea90eb 0x39f4441c5a10649 0x1bda23ec47d0ba2 0x221635783192062)))) (q (q (q (w 0x1ca4215846f15f1 0x190a459c5cb19b6 0x159c3394643876e 0x108c25d87a28ce7) (w 0x22e61e786b11abe 0xc061928e3b0601 0x172a467c4ad1bf5 0x3b7c26c45cb8d9e)) (q (w 0xe2492c6e70aba 0xf6c26b492b8666 0x1ed24a4c6391273 0x34e43884947928e) (w 0xa924a6c5330a86 0x342a4a7c19d0662 0x11cc4fa49538aba 0x25a636785ab127a))) (q (q (w 0x135c2d483db1b59 0x24844ac8e431176 0x217436784b712d2 0x248640b873701a2) (w 0x25a643485491515 0x148e6a68da50a45 0x25c643089e710cd 0x21a24bac16f0071)) (q (w 0x18042ee497982de 0xa1429686a1033a 0x1cb41b683310236 0x321426c85250e52) (w 0x205c4bc80391a9a 0x24840a182af0b66 0x1b3c27e84f91b56 0xe346b94601896e)))))) (q (q (q (q (q (w 0x92c052438d8722 0x21643ed847f1956 0x1845118d2b0b76 0x15241cf83a10252) (w 0x208408d424b90ce 0x35cc52c8665080a 0x14941c687330496 0x35342918c8509b2)) (q (w 0x50c15785b3102e 0x13e46d5892110d2 0x12dc36784fd01f6 0x248443489750c02) (w 0x92e435892112d2 0x32146b88ccb1f61 0x16ac6d0893d1b56 0x12dc1258433109e))) (q (q (w 0x50c2d988170d9e 0x2172125c86b1242 0x2484434824b1af2 0xe3c42d424b90d6) (w 0x35e42f1424b8496 0x4a21c6c38f10ba 0x4142c181251e5a 0x152459385bb08c2)) (q (w 0x14cc5e543919f12 0xe472c896f0f4e 0x4946ba81290192 0xe44434810519fe) (w 0xe3428388591f12 0x21ac125838f10b6 0x3f5c3f2840a8497 0x1cdc4b78cdd0aea)))) (q (q (q (w 0xe366a7852b0d9e 0x3f5c85783491b45 0x1b3c39b85750ac2 0x1afc1c680390a56) (w 0x187c430438d9a9e 0xe361c690ac8723 0xf240ba864f08b5 0xf475d439f8ae2)) (q (w 0x2645f18be112ce 0x216c21c842b020a 0x234053826d073e 0x124c24187db02c6) (w 0x1fe41c6886708fe 0x216a202c86b0496 0x29c136839f1842 0x9b64348163011a))) (q (q (w 0x216c1e485070845 0x9b43ed8d2b0a82 0x36ac3d6426d90d2 0x12dc2838d7b04b2) (w 0x15042dc885b0afa 0x112c25087db1a56 0x219c367840504da 0x92c3fc838d10d2)) (q (w 0x141c12c426d90d6 0x1845f342598ae2 0x14dc75d426d84da 0x288c5478cff12ce) (w 0x24ec01c439f820a 0x552202c2fd0666 0xe40b1808d0666 0x32c29980c714ee))))) (q (q (q (q (w 0xe7c51181250252 0x216421c8869020a 0x219c3fc838d04da 0x3022136c86b0496) (w 0x3ad424a80410d0a 0x4d45f08be31a56 0x1afc4b381290a82 0x2fda22dc1050d46)) (q (w 0x24bc22d885b096e 0x11741bf881710b2 0x3f5c2d5862b1fae 0xe3443488670d9e) (w 0x420c05244a18ff2 0x22d45da83490bf2 0x1ddc09b80ad17be 0x58c2148531073e))) (q (q (w 0x33fc25385330a8a 0x101c5118a8f14ee 0x145421985b3102e 0x4a403081250dd6) (w 0x4141c688690d7e 0x276c6f8811a814b 0x2b62af85071882 0x3244610846108b5)) (q (w 0x29442c80ad10b6 0x219c36782af06fe 0x12f43fc838d10d2 0x9b425085a90dd6) (w 0xf92052c86b0496 0x25a056c85907ce 0xd8c21f80ad080e 0x13a452582b50d06)))) (q (q (q (w 0x254489184eb084e 0x1afc2c481130e42 0x9b61c688690d46 0x18cc37a85e11e99) (w 0x1dec15b438d895a 0x21c4012838d0d0a 0x15044678f6f0202 0x2172080c6a30d7e)) (q (w 0x92c3fc80a504da 0x34429540a590d6 0x191c3db424b90ba 0x3f5c6da885b129a) (w 0x304412587370b52 0x41c04b424b848e 0x101c05740979972 0x214c691824b10d2))) (q (q (w 0x110c497426d8b12 0x1eb408b8ae904b2 0x12dc2838ca11af6 0x216c136885d04b3) (w 0x21a42a485410ff2 0x205c2998d230496 0x205c12c424b90a6 0x1bc409a803884b3)) (q (w 0x1eb2136c25910b6 0x9b61368119022e 0x352416a87d30135 0xcce01c80010666) (w 0x216c1368007026a 0x966203885304b2 0x4d401c8ccf0665 0x157c6008fd684db))))))) (q (q (q (q (q (q (w 0xcce25b85070ae2 0x101c12c826d10b6 0x288c433425990a6 0x96612c88590496) (w 0x9644348a8b1821 0x97212cc24b10a6 0x219c542885b1b6a 0x30442be85a91fae)) (q (w 0xbf44b8425d848e 0xa0416a8ba5069e 0x31e408b8ccf0f5a 0xdc43fc816f0072) (w 0x9b45eb885a84db 0x5bc01c8c7901f6 0x1fe412e886906e2 0x966125885304b2))) (q (q (w 0x136a12ecba50071 0x344442e426d8d2e 0x21ac052824b04b2 0x216c25d84dc814b) (w 0x4ac06380db1296 0x1124227885914ee 0x1ed47eb84a3093e 0xdc439c817d1bc2)) (q (w 0x1b4408582d50072 0x29442f816710d6 0x35c093424b902e 0x2164747855500da) (w 0x1af4083885b0a16 0x217449a84390076 0x169c2d287b51fae 0x217c0b3886b0afa)))) (q (q (q (w 0x35444304259814a 0x2bbc31d863d0752 0x1ed406d866902fe 0x174c34a885b0a66) (w 0x92c12c872d1e2a 0xdc443482d50072 0x1b44014810b02fa 0x59c4358739102e)) (q (w 0xac2085c0a510be 0xa3c3c48363036a 0x2b540a782df10c6 0x1f6c173820d10c2) (w 0x36c487586f51552 0x1b3c42c810516aa 0x19a442e8aef0a12 0x1ed401d86a710d2))) (q (q (w 0x174c42d85330ada 0xdfc40b85d51e2a 0x59c0a1886b0e72 0x214c35f80a510be) (w 0x454056414f8216 0x393c1b18e8f09d2 0x216c28588591c82 0x24d421c803b0226)) (q (w 0x16943da8fd710ba 0x53c2be85a10b4e 0x29442f816710d6 0x2b608588530d7e) (w 0x1f6c08acdb110b1 0x217423e849f0226 0x16942e085bd1fae 0x21ac39c85a10b4e))))) (q (q (q (q (w 0x44e052885f02ce 0x24cc0a7c50b1a45 0x29442f886b0e72 0x42c42980ad0226) (w 0x1a842ed886082fb 0x9d434480c70776 0x2bbc5df808b02aa 0x1ca4332834906da)) (q (w 0x12f437588770e5a 0x1f6c251849d1fae 0x142442c81051b62 0x59c39c88170b8e) (w 0x217436781130d7e 0x21ac052885f0076 0x6d44a385d0836b 0x5f442d803b10ba))) (q (q (w 0x21ac39c80ad0226 0x214c052885f02ce 0x2d6c1d440ad8216 0x19e443082fd02f2) (w 0x43e42288b2b0072 0x216c2bd88590e9a 0x14cc34a86d90dd6 0x1cb443485050a12)) (q (w 0x11e42ea85d30e5e 0x1ce440b85a50d9e 0x1fe443580a510be 0x155442c410b815a) (w 0x10e449a89670a16 0x3f5c31c8e8f020e 0x21ac2be85a10b4e 0x217c01d885b0d7a)))) (q (q (q (w 0x53c2ea4113814a 0x21ac39c811302f3 0x42c42e803b10b6 0x2172085c0a510be) (w 0x21ac2be85a51c82 0x1ce40bc80a510be 0x214c1a480a510be 0x44e435810b06e2)) (q (w 0x44c42d90f91781 0x21ac085837110a6 0x29040ea410b815a 0x1ce45e0885306e2) (w 0x21ac052885f0b4a 0x217c01d885d21f2 0x452056c0ad014a 0x1ac47eb4113820e))) (q (q (w 0x348c3db849f0932 0x5e6056885b022b 0x42e052885f0216 0x5e6052817910bd) (w 0x176c21187af0105 0x102c1e78d9b0d9a 0x217c08581690f6e 0x2b442d8179014a)) (q (w 0x2172041cd2310d6 0x20c282850b0226 0x5a43ed80ad10b6 0x20e052885f0216) (w 0x219a052c03b10b5 0x2bec42940838106 0x326a085c083015b 0x12dc40b83f71e66)))))) (q (q (q (q (q (w 0x163c36041138dae 0x20c433811310c6 0x217455980ae8227 0x101c389811302f3) (w 0x42e08580830db6 0x1c4c085850702f1 0x2182085c083080e 0x2874299861f1abe)) (q (w 0x1b8c2758eff0956 0x41c747865b0cb2 0x219c35c8e8d0b36 0x44e041810b10be) (w 0x48431c81750721 0x44c42e84b70dae 0x5e6085885f10ce 0x14cc2fa8da70071))) (q (q (w 0x219c430863d143a 0x3ec4280417d8106 0x39844a48673013e 0x1eb40be86b1079e) (w 0x214c085885f0a16 0x1fe20bec4b702f2 0x333432e803910fa 0x42c42f850b02fa)) (q (w 0x218a0bec17910a6 0x6d643380831b8a 0x38ec7eb804f1945 0x6d47458ae318ea) (w 0x142c04183f906ce 0x5e4429810b10be 0x2172085c17d096e 0x68a085c10b0226)))) (q (q (q (w 0x192c2b187ad0bea 0x108c2f789fb005a 0x4541e78d9b0bb6 0xb628587b70816) (w 0x1cec0e684751fad 0x21746da85070aca 0x42c43484c50bc6 0x177436b8ab48227)) (q (w 0x2cc57d8c7510a6 0x44c42f80830f5a 0x141c25b8d7102ea 0x36d47eb86e71856) (w 0x131443485e310ba 0x328405641798216 0x141c25b817902fb 0x178c42e811310be))) (q (q (w 0x5e604184c50216 0x141c25b817d0105 0x131408585e310ba 0x1e9a0bec11310be) (w 0x214c2fd87611216 0x35343fc8ae90072 0xfc40be84670f5a 0x35c4615817908ba)) (q (w 0x141c25b808310ce 0x131408585e310ba 0x20a085c11310be 0x14cc089885f1776) (w 0x42cc266410b8216 0x12ac20e83b70992 0xc7401e8b2910be 0x205c6e481cb0a02))))) (q (q (q (q (w 0xfdc085885b0d4e 0x11bc23b85db0da6 0x19ac22e84330856 0x1c4c3db840b18c2) (w 0x12fc3d641138106 0x5e640b817b063a 0x107403080db0255 0x2e401c817907a6)) (q (w 0x10ac21981130492 0x176c335847708de 0x102c1fb86d318c2 0x216c04187130f6e) (w 0x3a2c38c41138216 0x1ae42c7813882f3 0x5f64968f648273 0x1bf20e6c0db13ed))) (q (q (w 0x3ac75441d585de 0x2be2c480ae8497 0x1eb2016c02d1a45 0x12dc6d28ec515ce) (w 0x135c0278ec284b3 0x3f5c6a383c904b2 0x12dc2838c010d9e 0xe212cc5071a1a)) (q (w 0xd4c07a42d59352 0x3b6076803881eb 0xe216fc5850901 0x29c44b74285850a) (w 0x277c4728de7023e 0x20405a8172823f 0xa422f8a2b0fce 0x3444ef8b0b01ba)))) (q (q (q (w 0x34c81540b589c2 0x34141018fde863b 0xc2c3548de5070e 0xe0c0ab812486db) (w 0xe20a2c315028a 0x63c01c4157867a 0xa961528038831f 0xe2154c2a90071)) (q (w 0xa9c01c419b8336 0xcc61988038854f 0xe2155c2ab0071 0x249c01c42ad855a) (w 0x3c614780f0867b 0xe2074c0e90071 0x39c01c40e381c6 0x3be077803881cf))) (q (q (w 0xe216dc2db0071 0xb5c01c4195832a 0xa06140803885af 0xe2141c2830071) (w 0x65c01c432d865a 0x6760ce8038832f 0xb720d0c1a10071 0xa3c0d142dd851e)) (q (w 0x6a614781a88347 0xe219fc33f0071 0xa3c528438d9492 0xe7e50d80388723) (w 0xbda195c32b0071 0x2b0c01c42f7851e 0xeee4ff80388753 0xe21f2cb470071)))))))) (q (q (q (q (q (q (w 0x2ccc01c42418482 0x10765af803887cf 0xe2219cc790071 0x314401c44499896) (w 0x116e63f8038889f 0xe2233cc3f0071 0x259401c447d8c12 0x12764b780388903)) (q (w 0xe2250cc490071 0x331401c44a399d6 0x13766168038894f 0xe228acd490071) (w 0x359401c4523934e 0x15566bb80388a4b 0xe22bdcccd0071 0x374c01c45a19c22))) (q (q (w 0x170666e80388b7b 0xe22e3cc050071 0x3ca401c45e19996 0x18265a480388c03) (w 0xe2319c28f1fcd 0xa3c7f746399fea 0x193e80180388c97 0xe2334cff70071)) (q (w 0x2c3c01c467995ae 0x1bc64ca80388dc7 0xe237ecfd50071 0x43b401c47219342) (w 0x1cce55280388e53 0xe23a6cabf0071 0x42f401c4777a16e 0x1ed67c080388ef7)))) (q (q (q (w 0xa32048c28f0121 0x2fcc01c428d851e 0x18de14786368fb7 0xe2410c28f1f61) (w 0x184401c45f58bea 0x27e04f80388c23 0xe2427c9a30071 0xa7401c48cf999e)) (q (w 0x10462088038853b 0x2dd21bdc37b0071 0x1f4c01c490b851e 0xd3e1a780388fa7) (w 0xe205cc0b90071 0xb8c01c415b82b6 0x248665f803885c7 0xe2193c3270071))) (q (q (w 0x14b401c409b8136 0x1f363e680388a5b 0xe2290c5210071 0x313c01c44b18962) (w 0xa3e14784d0924f 0xe20dec1bd0071 0x134c01c44d18d66 0xe64a7803889a7)) (q (w 0x62e1e189d10315 0x86010801f14c9 0x352a1e1c2771575 0x1f0c38646b381aa) (w 0x1acc46b47c39cfa 0x24b62b681470052 0x2c2a2a8c5db0aa1 0x2fa499c0291b4e))))) (q (q (q (q (w 0x1cec2d98933042e 0x186430788ea842f 0x28e42e9847108ee 0x192401887db0932) (w 0x19e442e88330c8e 0x1a343ce90290e22 0xc639d85230dce 0x174c2be90590e29)) (q (w 0x19443ed849f1472 0x1a343ce90290e22 0x174e39d85230db2 0x23ac2e981ef0435) (w 0x2fc47780310c32 0x127442e87110dd2 0x85c33c879d0a46 0xa4739873b1066))) (q (q (w 0x1e443e14031925a 0x85e39d879d0a1e 0x17443dc864d017d 0x24b401882170e76) (w 0x1e4210dc0310a1e 0xc439d821b0a1e 0xcec1e181468437 0xc410b821b05fa)) (q (w 0x2c2c46b86a7125a 0x1acc0a340318052 0x235c014803102ce 0x51c63988d68063) (w 0x85e018886d02ce 0x23a431e86250001 0x5fc0b4808f0c9e 0x2ab4359854d01aa)))) (q (q (q (w 0x21b40b3814711ae 0x2047c2170062 0x223a10bc6250c3e 0x143e46b821b94de) (w 0x49c20e84c70bcd 0xf402087d506f6 0x1dc437b82090372 0x1dfc77f84950cf6)) (q (w 0xcf44778dc50b2a 0x33c45218147080a 0x11a4343868904fa 0x24a415a82b1045e) (w 0x39cc447837f0e2e 0xb6c0e788d70d4e 0x143c33480bf0db6 0xc44368833011e))) (q (q (w 0x19a405f888f06ce 0x414419808f0a1e 0x18b442e408f911e 0x223a047c8ef011e) (w 0x421c14841b9820a 0x18b4000422f81be 0x3ff442e863104fb 0x21b45568147011e)) (q (w 0x2aaa19ec8d70062 0x235c06f86a70042 0x125676b8f92883b 0x133c26584af16d1) (w 0x36c3538495143a 0x21b432c8158892b 0x235a0acc8ef0062 0x1074018886d092a)))))) (q (q (q (w 0xcf405f815911de 0x235c31580db024a 0x23a405c813e8063 0x23bc04780310c3e) (w 0x157c2b883248063 0xadc45f8f34817f 0x35c878413f84ee 0x28341af813e82b3)) (q (w 0x23a209fc1850306 0x185430f88eb1cbe 0x1e4473e8324867b 0x90c07c435f8e76) (w 0x198c4e086950d36 0x90e1fe85ab105e 0x11e43d582bd0a01 0x3d3c7448300883b))) (q (q (w 0x11cc21584750b4a 0x30439a85090f56 0x11ce24c88748603 0x32b223ccb450cd9) (w 0x3a2c2e544958a12 0x131e2d285d508e6 0x143e28284b71271 0x1784208869b1b25)) (w 0x27c20c842300a6 0xa7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12952928328),(1,10847144930335655264275),(2,633901471517561934779009015964),(6,981900731069595794),(8,163),(9,139103053660317),(11,119860593524883),(12,76472860120873842840051777),(16,4280027460207342854149),(20,139103321989303),(22,9298172440175036121128),(24,1013427578131193942),(26,139649050722388),(28,8449478081654073696308),(29,15100207189),(34,14352138882237063446572),(36,138546787311701),(37,8265105201110352314453),(40,855785096552194183),(41,567041827846213190516068335668),(43,13825794191),(46,71939388270291888180371598),(47,68010047270111171421708310),(61,62870636635070971340005509),(65,106114147401768),(66,68725986951197),(71,8301998720050741559382),(72,139103723774005),(73,1139537164662710374),(74,10134134837),(75,4612217496516040515656),(76,62871743399174749788635270),(77,125357279076404),(79,972894630654926900),(80,9445746396066469249184),(82,1013426475665907752),(86,819747499681783848),(87,68725987008584),(90,626458415522042444830470815831),(91,50583239565348),(92,127008962437172),(94,4612190471619271630920),(95,121510330744989),(96,1148557009174143191),(97,9335160511064878801074),(98,125901396811813),(103,139651399213141),(104,16980287575),(110,16979255381),(112,26642915369),(113,86321663205428),(115,117107988783156),(116,86321663090740),(118,117108525670452),(119,117107988668468),(120,702643465285042229),(122,8389140535),(123,631423775873361286408464285858),(124,130857387475110),(128,20771155050726369070395988754315935766),(133,959377234501894184),(135,106115288719412),(136,1837530776884461597),(137,968384433756635176),(138,1013427028173848616),(143,626467483646474866332808151095),(144,9076811512392852299977),(145,8302003220902126739618),(150,69827377619015),(152,314474552304838721562902642716),(154,68725986992181),(156,8523620417),(157,572024230805119023),(159,38387748452092991066390565),(160,68010010372119423368839315),(162,563000535318503444),(163,1013427578130890780),(164,1148557008301678808),(165,995412076687171719),(166,2069021197763733339731811557851140),(167,123709622493352),(171,103915459944500),(172,522446697188892677),(173,609124836751513567388557918260),(174,631419243840500862888850063522),(175,1013427578131185728),(181,405366852517289988),(183,68725986730013),(184,1144000075715485717),(185,126458065199188),(186,1031445275377049801),(187,8486484173537817460935),(188,69823768090473734640025733),(189,118209782145156),(190,14905541237433833087036),(191,563009333223923732),(197,4280099535395781509125),(198,10773348923201055662084),(199,95119098552372),(202,92919806599220),(203,125905424130100),(205,828757449729155124),(206,125905692565556),(207,42374213577181429352227435052864430230),(208,125905155432500),(209,774711505958502453),(210,8302003219252859297927),(211,1013427027905683604),(212,1026915284114505781),(218,8486371561001842098216),(220,117659958689815),(222,77078356079860737182433332),(229,74357461319984127709347974),(230,4280059003000813355061),(232,292188910518474554870438731817),(234,309520072175409642676836376636),(235,140200551833772),(236,1035951623716372582),(237,100617327526020),(246,2515310964047142346650864492707862),(248,222656809050118),(250,5838807047),(252,125357211394112),(253,9445746393866841956512),(254,572008833883758630),(255,102266259734690),(259,4612235521357964099629),(263,986407079945412756),(266,33853944789817235360546820),(267,1581157),(269,963870381587472437),(270,6510272597),(271,30240126844950),(275,4686035998008270315549),(278,1035948875004420297),(279,46733271146501),(280,572025880072429630),(283,959372835784204340),(284,623991603198919687464784199776),(285,972891882211803271),(286,16912449577),(288,9076626847213594787892),(289,1148544913002586295),(291,1148557007093506231),(292,1040455773166428295),(293,7859069666459330330664),(297,2271852729299684337516471925555249),(299,68723839180841),(300,77076954059761539832152104),(302,846777896961876020),(307,572009385183248425),(309,77077544364579097322766486),(310,1130522268021588116),(312,35062243352582662803062790),(313,9408852905719624179910),(317,490925348289355796),(318,12952600617),(320,12282388532),(321,12550823988),(322,12013690932),(326,41543364900656515875497789603230171189),(327,8523359642333554999349),(328,32988905898004),(329,2271845296823081182909464154619908),(332,139103657705574),(333,69826371108911),(334,74356022284786945529905204),(335,77077323003650213278130359),(336,1135012667737473111),(337,8302025743298712903840),(338,846777896962129972),(339,846777896961998900),(340,828760198978109492),(341,846774597487591476),(342,846777896022474804),(344,34088551759894),(345,391859351230799900),(348,21104030014089462360109902238228889646),(349,7822284264151601283133),(351,1237141),(352,9194094612),(355,69215615241799853479993365),(356,855785096552431766),(358,572025875709927444),(360,5704687638),(362,1013428127953821748),(363,101717107875892),(365,106115288604724),(366,105565532897333),(367,53332153065545),(369,7932928714642998607924),(371,531458295094239254),(375,563013731471810620),(376,76170776262429226206265477),(377,572010483352526877),(378,68725181480989),(379,100067571884085),(380,7084252354571519131708),(384,77078356088885530704027830),(388,954848891298914397),(392,77380661434330679998865581),(393,15089999637986056552494),(398,35737685041181),(401,37478951172067865758367772),(402,14631420108),(403,1135024766794563636),(405,851275997957562420),(406,139100906020916),(408,106115557072948),(409,631416221120136977388387147816),(410,7637681711578803675270),(411,138004683088070),(412,224855966687252),(414,76170222801564070000336982),(415,139100905906228),(416,6510256201),(417,1139514621251829917),(418,14362001449),(419,9408974489714014150812),(423,8449568153646620778548),(428,309520072249196623919476908092),(431,626465670073305037901212909728),(437,16913318012),(438,68723839246381),(441,7674750867053080780933),(442,1148522920622260386),(445,86321663098932),(446,16913072252),(448,292768064666460199),(452,307038449662306733038871625756),(453,139103255052384),(454,846777897297674292),(455,53332018651165),(456,58034638010511503456116776),(457,139103523487844),(458,46733606740021),(459,5192853996842433273574971399086144),(461,1819524072808554537),(462,9076816011044274528403),(463,9334881264244320411700),(468,623979815286658157105034461236),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,4685771473527059182557219704045681),(477,1139514621251829812),(478,572022030170775574),(479,68726255427661),(480,1884360),(481,4280027464057982722077),(486,9298113837849777807413),(492,1031444175261311109),(493,1031444175731146949),(494,954875284611965060),(495,1026932878649892996),(496,71637267500358471861739718),(498,633902378470018916152197267508),(499,1022420481855488052),(500,69823509836049005923197063),(501,562980193548083220),(505,1071983718800367782),(506,15053106176229332697165),(511,9798992004),(513,963883583378350214),(514,869298642468118583),(516,69825498636373),(517,1884328),(519,1783478785128742988),(520,69219342060614627840016436),(526,631425893080150267527396008119),(530,869298643609600052),(531,531478088451285014),(532,224306412503116),(534,923326993851793540),(536,631419243951253399769156255906),(537,7932969250889076490292),(538,64987548226606215304986790),(539,628950012817067022547109953668),(543,4612235521360111845453),(545,1148538315999994006),(548,1139516820878950452),(551,1139516820879081524),(554,563009331411722291),(556,9445881510652964200638),(557,8117535783463230349364),(559,1139533865390080096),(562,69827377635407),(563,869298094457651252),(569,123709689569481),(570,9445872500154771898583),(572,74357756485908103752507570),(573,563000534513369133),(574,8412688192242478899252),(576,7969952822025367101492),(584,900799097828286545),(586,8523409190181431484552),(587,37783211994006760236425236),(590,1148557007965921332),(592,869298640253255708),(593,64382089098034530724585524),(594,631423777275354368957530521757),(595,959348643239198748),(596,14227923028),(600,3732404126320364942259166202101781),(608,69823436044574058253271172),(609,1013431426018943109),(611,77380661308242536896733344),(615,50583239688212),(616,633902376256387097212742672436),(617,71637304380335269904613428),(622,8117535783463565893684),(625,224855832731703),(626,53332018831433),(627,29319882602901320635891756),(628,51682885550102),(631,108313439240333),(634,5152358504997523792227912499404993),(637,999917878962077846),(640,1013428127551529110),(646,1837537375027994711),(647,69219305198682468769243342),(650,6198813155830515793960),(653,35667591764660558150385714),(654,68723033915421),(655,4612109407376003186714),(656,7822090597270244720668),(657,9445872513898734166068),(658,8449437545957482864692),(659,4899397649),(661,1139528367697362984),(662,959370085729984564),(663,9372081034555299676359),(675,68725987065947),(680,1040457421494190213),(681,15302393920),(682,544758000333963606810868891700),(701,968391031362986036),(703,65894427121817113412665477),(709,572019281593229374),(712,436900845800972297),(720,828762947757178932),(726,9408695262688422813719),(728,5192925800084979504328948749828302),(730,7895909072372584865845),(734,544758000333999643854560608308),(736,1153060607525888052),(738,633901772789732092961577214100),(739,1153060607123234868),(743,5192918373956085552022920585994445),(748,224307217989731),(750,15436906723),(752,7859209280796557885492),(753,756672912958324776),(756,9408852906269715611783),(757,8523427191384123474089),(758,9298023796647515365416),(762,990910679572701236),(765,62128917159965),(766,4990044759107632541712051183304840),(767,571995401465826033167269027893),(768,1112492474402897972),(769,37783211944480909438754845),(770,1071983720075411639),(772,626473526762809309505466318900),(774,572025879535558743),(776,1067465274826399796),(785,4353895525489427800140),(793,1008859098793811989),(794,1139540463197888669),(795,5192923325414011220623765154676789),(796,1040457421158686772),(801,69215615381411441928478740),(805,61578355843093),(807,1031427681043161140),(808,130307430383788),(809,138554371571884),(814,8302007727800288780421),(815,16979460183),(816,906210496653208166023113195598),(821,9372022475663905243337),(822,131407076245678),(823,8707894651365021622478),(825,1013428677709635731),(826,40135865565191),(827,29140346839060),(828,9335065917327406268468),(829,3320765255823988736044),(830,67625804152854),(831,572019281391935567),(832,69825297104947),(837,572025877991931983),(840,9445881510652964102334),(853,15053106176229601189969),(856,1031448024424554697),(859,8523368657785120546951),(864,572024230469492830),(868,255033179546539802133392408580),(869,15089860038491833032708),(879,563013732344012859),(881,77380587498735597457145908),(887,74357461319994025059098759),(888,1112492474402766900),(893,382841705675980841),(894,9408978994411810750516),(895,1130522268155822230),(897,125908377215139),(899,8486511128057385246741),(908,8302016736648811298949),(909,69826371108926),(910,76473265944715673285705885),(912,846777895552704564),(915,30225285519868054475153429),(916,1139527816062410804),(919,1153061708313116862),(920,9371986434221361586342),(921,9335092958717990477876),(926,8302016732800520552512),(930,213856219611140),(931,8523276326),(932,216055242866692),(933,218254266122244),(934,69218825493250814065844276),(935,213858904293420),(936,222652312633348),(937,224851335888900),(938,35062243352582662803349524),(941,3318025),(942,9335061429123893952540),(943,15089787958355189424134),(944,69825498669085),(945,31133160633844424839331856),(947,3219749),(948,3252517),(950,3350821),(951,3186983),(953,3252519),(954,9335065932723589333078),(955,1139511871331786804),(956,216057927548972),(957,1031448572971753524),(958,217707194990636),(960,222105241501740),(961,224854020571180),(964,19345063877848428137775132),(966,46731995824133),(969,436899747228983351),(970,3252549),(971,3318085),(974,139101174472756),(975,508942496181968945),(976,4686036009553343733807),(977,68010121084113462272213138),(978,222657145061452),(979,217709342736460),(980,563000534983155748),(982,756685010740740136),(983,74357461319994024589295751),(984,9297915703653281800232),(985,563000534983155732),(986,9335165016312028405812),(987,1867944),(988,9408852910117939150934),(989,109963377033257),(990,77379554463065167384551569),(991,864771401797632064),(992,33853944789819433645621292),(995,33854018585810625662386222),(996,277332120254906584634660798468),(997,1139528367697559616),(998,9298118361792853803060),(1000,255033179546539802133392449540),(1001,69217939977452939333476404),(1004,140200686117036),(1006,74357239914028594649202823),(1009,8523251547150365327510),(1010,77380661434359820211380431),(1014,6308945990),(1017,68725986992205),(1018,1013428127551528980),(1019,14610393316862055751709),(1021,9445881510652762874046),(1024,819735405523927094),(1034,69826371133495),(1036,954873081829687318),(1037,9298113844446847803421),(1038,77078282130749906077515828),(1040,702644564997996597),(1041,14228717652),(1042,1035908187637710950),(1043,1008886589873487968),(1044,100065692762245),(1046,4685771473528129174804678913048712),(1047,1148544913740849359),(1048,382843355748802580),(1050,563000536661000252),(1052,2068966730215651793863039443591174),(1053,563009333559468052),(1054,139103053717710),(1055,292768613348335620),(1056,90719708962869),(1057,252558810625198520023753236484),(1058,68725651185693),(1059,37782510954685962402512940),(1060,77380661335251488196714671),(1062,7932987261437885997188),(1063,959370087072161844),(1064,77078356093382532657586338),(1067,2751700997),(1074,5152341175650656967076974080352262),(1078,138552828133500),(1079,9408812373322709434566),(1080,47834460635158),(1081,64685353331873199203819573),(1083,9445881518899636953303),(1084,959353042293014660),(1085,117108525670534),(1086,68723168157725),(1087,19608181959033434067323578772849999876),(1088,7969952822025367298181),(1089,1148541615004565708),(1090,563017027187785773),(1092,287220224957064504800886964228),(1102,287220224957064504802296365062),(1109,981897982156210240),(1113,348491517981192895277232465837911055171740),(1114,727944410174865749708068012038),(1115,1040455772025577641),(1116,567044548187597775858069422216),(1117,1153061709319733421),(1118,9445872513899271258316),(1119,4686004449718382747689),(1120,4990044759106894469259077324824638),(1121,5172623584951930275257692554887330),(1127,1148524020133584948),(1135,218256749535255),(1142,53332152950839),(1148,1008926177124515936),(1153,68725986926609),(1157,85771907293237),(1161,53332153114679),(1162,1144034165945630846),(1166,4362567735),(1167,3557105669),(1168,1130504672546816052),(1169,15436529718),(1170,5131999341297973902823682334802054),(1171,9445881522748330090548),(1172,572025880072405054),(1173,106115556941876),(1175,8043748802220925706402),(1176,4612208495363965493316),(1179,6510272582),(1181,46733271162933),(1183,69827377766455),(1184,130857387319462),(1185,5838921748),(1186,15436316700),(1189,66498963579883003948712076),(1192,51682885394454),(1193,1153060608130375893),(1194,531458844581601302),(1195,47832917008437),(1196,1153061709319864540),(1197,522468140149022740),(1198,69827377725500),(1199,47834259308599),(1200,47834460635191),(1201,5172559208745083154613084496306308),(1203,180229),(1205,8523358256),(1206,1148557008301424797),(1209,559606929959856526646206447656),(1211,8523368657784919367830),(1213,46732935602212),(1215,17047289982),(1217,1013427028241260745),(1218,9445881522749269713084),(1219,1139534415213011140),(1221,572010484829003831),(1222,1148557008301686972),(1223,126459139850336),(1224,69827377872958),(1225,1040457422434017446),(1228,30240126828564),(1229,3691421701),(1230,14610384320109235150894),(1234,7933005284632488460420),(1237,224853684822022),(1238,69826572197943),(1239,13423050780),(1240,9076653869361651695763),(1241,9335115473969160388796),(1242,5192923322692747408753945948192913),(1243,9335025395928627650708),(1245,7969952819276588228755),(1246,69823350890544),(1249,77078356052839137203601542),(1255,9335052421375286984858),(1257,1148557008301629628),(1261,9224371956933029240979),(1263,8523538487),(1265,4645228938148338070026940875079752),(1266,1040445326731427912),(1268,9076816019291618295955),(1269,7969952819276588228756),(1270,972891882211803145),(1271,571992890495352870),(1272,62126769537041),(1273,1031448573777617060),(1275,4280059003000813355028),(1276,633902377326298265033976938658),(1277,1135033015347019972),(1278,4764909575),(1280,522450545815232548),(1281,30226466255621554296102916),(1283,1139536614974398665),(1284,1139536614974398628),(1285,9335160511064274591891),(1286,531458844581601318),(1287,571992890495377446),(1288,9224412492627606724791),(1289,240187571441019951737509085201),(1294,69827377856604),(1296,1026920778988101686),(1297,62128917282889),(1299,68723839246384),(1300,562979093835259945),(1301,62128917299217),(1302,129757876101284),(1304,14026547292),(1305,554006532015693844),(1306,972894631259168916),(1309,2751643665),(1310,4612100396326712680468),(1312,1237012),(1314,522450545815232532),(1315,81919790981188),(1318,1040433780048076967),(1319,563000536660975669),(1321,287232314658041060605963681798),(1322,4612208486567402504221),(1323,8523296573793340145704),(1325,619042261483807790925434208406),(1326,631425591586592153365460287678),(1327,1122324),(1328,1031448573240516772),(1330,4280027468455894876180),(1331,900805693085909013),(1332,85769423855637),(1334,46732801359908),(1335,5704704053),(1337,900799097895395409),(1338,1139529467276009619),(1343,30829305680793252013326340),(1345,130300517253180),(1346,53332622876701),(1347,32989040254996),(1348,1139532216055480416),(1351,4899397639),(1352,1220630),(1353,9445872506201683009693),(1354,9445881522749001547966),(1356,6715317457704702353462),(1358,531454996156563478),(1360,972894631594008597),(1361,531470389453570070),(1363,1031448573777313925),(1365,3556835333),(1366,68725181423645),(1367,1139528366354497600),(1368,571997517233665424539738456211),(1370,9224480046622218576019),(1371,33854018585804027250196524),(1372,12215189558),(1374,531460493849042982),(1376,563017031214342189),(1378,15369609379),(1379,972895731307806868),(1380,68723839205405),(1382,69825901289545),(1384,9408979015305954599074),(1385,954848893044170884),(1388,161084493905996),(1391,631419243840446821342454792354),(1392,2576175538829833489089161882615852),(1393,8523409190731657134287),(1395,9076770979995400183955),(1396,972895730301067411),(1397,9408965501208202059959),(1400,1031448570488528965),(1401,999917878962077875),(1402,609133602681357510002217107588),(1403,68726724976693),(1405,8523620407),(1406,38387490413869084560539692),(1407,563003285574426644),(1409,9076816020391130185906),(1410,77379554463064067738771616),(1411,77380587521266241387438240),(1413,1139528367697477686),(1414,1144052858179518559),(1416,8523251547150365376687),(1417,633893309312767021187264168093),(1420,69827377684542),(1421,9408708773487305965734),(1422,117657878831238),(1423,109407246131222),(1424,534852968530387162199607001220),(1426,15436677288),(1427,68725987065885),(1428,1108012517093875847),(1429,563005484463366173),(1430,562996688168656916),(1431,51682885672982),(1432,252555787978608090124245843972),(1434,9408879935013365555335),(1435,9298190461721445212293),(1436,1139534415213011092),(1437,9408852906269715513494),(1438,5192923331760982391001969734385824),(1439,1867817),(1440,1026926276680384599),(1449,139103254085719),(1451,454893802491289620),(1452,562985691106394148),(1458,9298059818841827450941),(1459,77075810226508334890238102),(1461,1638441),(1463,8523358268),(1464,15302557813),(1465,292182262348916477983153790980),(1468,1139531116745236676),(1470,12684107831),(1473,17047519358),(1474,15302311990),(1475,15302459505),(1476,125357748830262),(1477,16913301628),(1478,15302557780),(1483,5192923331761314540496532849467602),(1486,35737819324445),(1487,9371986446864738533545),(1489,37480131907821365780660252),(1491,62128917282893),(1493,571983915489803958286568579094),(1494,4686036006804833181781),(1496,9445881522749001416894),(1497,572017630178107414),(1498,869296994543485073),(1500,218256749289476),(1501,8523620444),(1502,7121289990348714803263),(1503,64875347238962),(1504,450580),(1505,1837530776884428881),(1509,6510313563),(1510,8523595831),(1511,69826907979831),(1512,7674638256168252833814),(1513,69826572197929),(1514,125357211066432),(1515,5704491030),(1516,5704704029),(1517,522468140417458196),(1519,64875347238931),(1520,696339),(1521,6510305365),(1522,8302025743299115630788),(1523,450568),(1524,8449626720235536687237),(1525,9445881522747390746814),(1527,130307430523052),(1530,62128917225549),(1532,4362526768),(1534,65289669037080275546341511),(1535,109963377516598),(1536,9408812373322977894601),(1537,9335025395928628043977),(1539,62128917282895),(1540,64874877435942),(1542,139653413634174),(1543,8523287566048020906046),(1544,1148557008100139191),(1546,522468140014272531),(1547,69826908004411),(1548,218257957208068),(1550,4899282966),(1551,9371914363979785339006),(1552,68725986992208),(1553,6510215247),(1554,1837530776884428879),(1556,125909249695949),(1557,990910129817329812),(1559,4362461201),(1560,563013731270271035),(1562,572024230804594735),(1563,572022030170726447),(1564,1148557009039663292),(1565,33853243727977340482420752),(1566,8523395679932775022793),(1568,9076798001594171465878),(1569,9298127387684947132540),(1571,563013731270271021),(1578,9408695262138332397718),(1579,74355690162291986120744989),(1581,69825297129531),(1584,1071983720276877513),(1585,990910129817288852),(1586,15302574166),(1587,572024230804987983),(1589,4899282964),(1590,8389140539),(1592,1026940575633997924),(1594,1040449725718405270),(1595,69827377766462),(1598,1220663),(1600,6375858196),(1601,4899266567),(1602,623989487689483388551901184148),(1605,32988906012692),(1606,33853944789827131770781740),(1607,15436611648),(1608,68725987065941),(1611,1819489987478298665),(1612,69823350833199),(1614,981902380337037398),(1615,9408947493957323702462),(1616,7969961829224622252167),(1618,522468140417458244),(1621,1040453574143418569),(1623,950363987329343654),(1624,74357129233564152391712914),(1625,1824027674583752780),(1627,14831853662),(1628,64877494984723),(1629,53332622778385),(1633,9297978721614351212598),(1636,9335047902374241239068),(1641,5132058759699407531524040141357188),(1642,972891882211819653),(1645,77380661420849021262217422),(1647,65289669010057028514799751),(1650,8191327264457543311495),(1651,69823657410009289765077124),(1652,66498484090639526938181777),(1655,68010268698602296885616785),(1657,35737819275286),(1660,14905261979071758606377),(1661,64875548565557),(1663,6510207049),(1665,463906499438460975),(1666,563017030878896181),(1670,1148538315999994054),(1671,4362526758),(1672,6510313559),(1673,69825901027369),(1675,828762947890700311),(1679,105016045478050),(1680,12885499968),(1681,1638568),(1682,69827377766429),(1684,62128917299273),(1685,62128917282833),(1686,32988905766917),(1687,51682885673015),(1688,9224480048822248685746),(1689,69825498619933),(1693,69826572460105),(1696,6510272592),(1697,9372080965826292457557),(1699,9076770979996407218326),(1703,1148557007496159389),(1706,1139534415213011077),(1708,1153060606586691772),(1709,125358687789142),(1710,1144006670839177256),(1711,8449622216635707965641),(1712,77077544414110445611589794),(1715,531458295094239270),(1718,34088551882774),(1719,9224480049372071608498),(1720,990910679573217413),(1722,3557007382),(1725,8117540287063193264261),(1726,15033229408),(1727,1148544913740783817),(1734,68725986926665),(1735,69823350825001),(1736,1008911878170869847),(1737,8449581680390569533588),(1739,562985691240636452),(1741,1040457422299799716),(1742,1062975420436652196),(1745,64875347238965),(1746,972894631594926228),(1747,8523276341),(1749,9076798002144061571207),(1752,4899127313),(1753,30240126828573),(1754,1139528917520589001),(1755,1040401338749952055),(1756,986407079945396372),(1757,1130525566757953671),(1760,10134134813),(1761,76170776262444622657790148),(1763,572025879736934455),(1764,74357461319984127709347991),(1765,2751627281),(1767,8449622216635707891860),(1771,127008962543780),(1772,1139534415481462938),(1773,995412629462950021),(1774,571992890830938160),(1775,9408852908469007302810),(1779,1148557008704381135),(1780,1148538315932745878),(1781,1819516376227233845),(1782,571992890495377430),(1783,138554371571901),(1785,860252403705225238),(1787,67405584369311056089612424),(1788,633883637795466583818462560413),(1790,9076622340864584368191),(1792,9076816015442857910427),(1793,1819524076029878325),(1795,7932955736241568268438),(1796,15052980062794308747337),(1799,38385719337267581029810204),(1802,1076430138319487070),(1805,68723839320117),(1806,65289853509024612403519621),(1808,1040457421293019302),(1809,139654017433777),(1811,8523251547150365376678),(1815,1837528577726980174),(1819,563003285440069692),(1822,1884233),(1825,77380661434359819607441570),(1829,1884388),(1833,139652338819167),(1834,8523538497),(1836,218257957208073),(1838,66498779238544706290983045),(1840,1031442526463664276),(1841,1139548160517701693),(1842,1867976),(1845,8449626715836416032917),(1849,14362787959),(1854,9445746396616225054880),(1855,69823804974946435258982534),(1858,631425893818038048723517841570),(1860,999917878961578119),(1861,1040455223679312073),(1863,7919591511),(1865,572017629976780822),(1867,34088551882790),(1868,626466878925324163788406595746),(1869,69825498677335),(1870,14832099425),(1871,77078356084376432981581986),(1873,1022438075987951764),(1874,712712),(1875,6510329933),(1877,8523620432),(1879,64685390401004481809137736),(1882,21762140573662811898560516),(1883,972888033719263313),(1884,968375087236694163),(1885,3320765255821304053764),(1887,999917878961954963),(1888,77380587498748243787415740),(1892,8449599694788474675347),(1893,116558701961237),(1894,8744747577974843482260),(1897,712724),(1898,29319956358351318570876972),(1899,26642407428),(1900,454899300049502253),(1902,9076838540038265684103),(1905,66498890031625530464845957),(1906,8523538514),(1907,35738289152045),(1908,1022421581367271574),(1909,1108016365720846375),(1910,1071983720276615337),(1911,4612208489316181753876),(1912,3763527634444456624148),(1913,8523251547150365376647),(1916,571992890965155862),(1917,46732801130504),(1918,8707894617271704395796),(1919,37783101318059662709833774),(1922,11208220727),(1923,91817140215858),(1924,69827377856572),(1926,9408979015304142626978),(1928,5839069225),(1932,46733808074805),(1934,1842007985816510510),(1935,4612091385279905538096),(1936,218257957240850),(1937,2398355986297934716950),(1939,851250152923914288),(1943,563003285440045109),(1944,139654017433791),(1945,69823399142073764716929186),(1946,2140070035821533782020),(1948,563013729055580196),(1949,11207712823),(1950,69827377504309),(1951,563013731203326020),(1952,2271810629665761341916591130017801),(1953,382837857251065897),(1954,405370700942639145),(1955,1139537714687090857),(1956,968389930576437382),(1957,247615211824315199224088666133),(1960,19647295310230786880356356),(1965,47832446869511),(1966,1108012517093662759),(1967,30829748429675369062522886),(1974,963856087936049173),(1975,53332153114644),(1977,454899300049461268),(1978,1008898681883779112),(1980,66498041341741466231685172),(1982,77380587539282836839481501),(1987,213859374194732),(1988,53331481927709),(1990,74356059178275094828253334),(1991,292763115857453076),(1992,1148522920622260288),(1995,9335047906772287815708),(1996,217707664891948),(1997,1040455772226904199),(1998,77379554490089514330611913),(1999,67707963033333395198836788),(2004,9445881521098123124919),(2005,2662693),(2010,129757876101316),(2012,563013732343971891),(2013,981897982156128310),(2018,1157565304919687264),(2024,1476534279),(2025,2751643655),(2027,981897982156013608),(2032,19275834340792590995299066704159719430),(2033,1819489987679658030),(2047,5838905373),(2052,37479061875055253954797596),(2054,1040457422299537541),(2055,869299743725289634),(2057,62126769496111),(2067,224855832305670),(2069,35737685041172),(2073,4686022498752313917487),(2075,88255274563518880117227524),(2076,5922750836580503042455890636734468),(2078,633902378470293655521213210786),(2081,1008892084881104917),(2087,1139536614974136489),(2088,572010484829167671),(2090,58337681405931764137042065),(2095,572022031244574771),(2098,563000536661114948),(2099,21762140668239504054755332),(2105,8264843975289668870229),(2111,127004733988935),(2112,77077839584549018143350918),(2116,135805055565988),(2126,5922750836580945777829956307550212),(2127,1148544913941913775),(2129,9371648620261259255829),(2132,9408979014204631015586),(2134,1148557007965921437),(2135,9445881522749001294014),(2136,77380587377135658604675126),(2152,125359358877792),(2153,15302656096),(2154,69827377872990),(2158,1040457421158686853),(2159,1040457421494231173),(2160,9372054001961546399910),(2163,69826572460049),(2164,19275834390316237638534209163440996356),(2165,68727664771132),(2172,756690505009790997),(2173,47832446976007),(2174,1035913683047981077),(2175,1842034374364053553),(2177,1376359),(2178,35738289037329),(2179,15033172009),(2187,13423263798),(2190,522450546083667988),(2197,1026930679089078336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724649 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35fa189c3030625 0xfdc36984f90d36 0x12dc2838c008847 0x125e35784968b97) (w 0x1064485802b0761 0x22e46e784bb0f46 0xec63588d5f079e 0x3966bd80e50859)) (q (w 0x142457383f70459 0x540a081a70dae 0x12dc2848d70802b 0x142425b8ca107fe) (w 0x3a2c1164015802a 0x22a421b890e845b 0xd9c32a8bb31322 0x2cc412805500ba))) (q (q (w 0x3ec771889509b2 0x126457183f11222 0x12dc28485cb0a02 0x8b41924015802a) (w 0x5625b8983002a 0x392a02eccdf1a8d 0x5600a81750bf2 0x392a116ce630705)) (q (w 0x140457180b31cc2 0x155c25b8509002e 0xcd200bc0150ac6 0xf3c6c9841b1d12) (w 0x44564335896e 0x4419a8e4a885b 0x11cc49785a315c6 0x12dc2848011064a)))) (q (q (q (w 0x5c00a85630aae 0x15642b4892e802b 0xcd64ef88d6802f 0x235c08fc11f11b9) (w 0x14cc24e88e48ba7 0x16244708d11016a 0x2a4437e40b591ae 0x223408389df11ca)) (q (w 0x2d446b88d90052 0x1d2c75387a6816b 0x37402445e781ae 0x1cfc66482a28093) (w 0x5ec75b8eaa8547 0xe5c15180988c1f 0x1f840b2808900fa 0x1cf45eb8a3b0ffe))) (q (q (w 0x229400a8e8b1142 0x1c4c42a80fb0c1e 0x1f608c81170f7e 0x227a044c0b9167d) (w 0xa8e00a81659a42 0x227c1cbc66b18c1 0x168c456862b0aa6 0x73c4b9460f8b4a)) (q (w 0x13e427d869b00fa 0x348444f83f70a12 0x183c36985f909c2 0x17c0bd407d855e) (w 0x108c59d88ab01f6 0x227c1fb85091d16 0x18ac03e88b10c1e 0x1a4c154407d915a))))) (q (q (q (q (w 0x4ee35c813a8c33 0x3d7a188c7370621 0x19365298fe10616 0x239a222c4450c89) (w 0x191626285410062 0x28f418782c71c6d 0xa0c56f42c78a82 0x12e729804a8cd3)) (q (w 0x1112343c13911cd 0x7ac79c8af7030e 0x111657d88e683d7 0x2ff22bcc44b0af1) (w 0x41c0dc449b8936 0x12ec25c800c8373 0x12e607a88a4801b 0x2ba359c2850d41))) (q (q (w 0x1a3c64f46f7880e 0x1bf654185f68d1f 0x126a39ec6a30de9 0x5ec219407780ee) (w 0x126e07383fe8867 0x26aa39fce610af6 0x188a19cc33903ea 0x1c8c81e46239d1e)) (q (w 0x142c67747238dca 0x89e2c382268ee3 0xe0a2f1c0490bc5 0x54691417d82fa) (w 0x4541e7823a8eff 0x3440168d230f6e 0xb60a7877f10ba 0x1af42c282df012d)))) (q (q (q (w 0x25e016885f0bc6 0x259c09480430ea5 0x14dc214810709d2 0x1af465c85b71d4e) (w 0x25c016885f0bc6 0x4560ce82aa812f 0xb442f8589012d 0xb40b7885e812f)) (q (w 0x43ac67f8e2e829f 0x1e0c423830f1a0a 0x184c0c6419d844a 0xa5452e80d710c6) (w 0x67434286d916b2 0x211c3be857d0ed2 0xd2443586a30de6 0x386c1878387044a))) (q (q (w 0x20c42a885f06da 0x178e6368854833b 0x92c6c9861310c1 0x12dc6558dab10c6) (w 0x92e04b885d0a0e 0x2f0c129848504c5 0x15f42a385b91d4e 0x6743c288590496)) (q (w 0xdb42f1874f0f06 0x1fe470d8387044a 0x1b3c42a830f029e 0xb442f886b0106) (w 0x8c20a7c09710ba 0x10a43c1819d86d2 0x1ae436d8c670a8a 0x32c60c42318a6e)))))) (q (q (q (q (q (w 0x1e9c11882cd01ae 0x216487585450a6e 0x319c79e88550216 0x1ae4016885f0db6) (w 0x1ae40ce4231829e 0x217c36d8c670cf6 0x67618c86b9005a 0x672125c5810a8d)) (q (w 0x2164118824b1b1a 0x53c79e88550216 0x305a0cec02d10be 0xb442f814f0d72) (w 0x3574593414f833a 0x33a20cec0830e26 0x8dc05642318ae2 0x217c041819d0ff2))) (q (q (w 0x1372056c14f005a 0x4e44358d230666 0x217c0a7809710ba 0x53e0568855005a) (w 0x16ec3018461164d 0x6762a486f90dba 0x21540a787f90bda 0x1bcc016885f015a)) (q (w 0xd6c42a40ad8d46 0xcec0b18e5c829f 0x4e442f42538ae6 0x16a4492402d805a) (w 0x205c12c83f9125e 0x141c05688691806 0x25c42e84b71a46 0x42c0168854812f)))) (q (q (q (w 0xb604b886b1a46 0x214a04bc4730b99 0x190c78c40ad81ea 0x42e18786ad01b6) (w 0x216a12cc34110bd 0x2802166c02d1922 0x44c29543338406 0x38546304485805a)) (q (w 0x121443480830d72 0x287433887148a57 0x217401d885f0a82 0x121443486db0a56) (w 0x216c04188670d72 0xb3442f4485805a 0x216c42e80490076 0x4dc4e7452b805a))) (q (q (w 0x19247eb81ff097a 0x1d044d98d7f0e3e 0xd0c7be85db140e 0x264c6308245102e) (w 0x440c43184850a56 0x217c54287f91a46 0x5021a1c02d10b6 0x10643d681cb0796)) (q (w 0x142423987190dde 0x1b4c2ed88171d16 0xd0c43441cb87ee 0x14ac0e5885f059a) (w 0xb3688188631a46 0x163c43586eb0d41 0x12f42818dc90586 0x264c36985db0afa))))) (q (q (q (q (w 0xb0e0e5885f07ee 0x281c7eb882f1ab9 0xb0c0e5885f0bb6 0x12c477742c3859a) (w 0xb84281869f0956 0x44c1c880b91b92 0x217c16188690a82 0x264c1fb81cb048a)) (q (w 0xb342be881718c2 0x216c35386d30bb6 0x214a161cd23005a 0x604532434386ce) (w 0x36c2f785f1076e 0x12c657884ce890b 0x5da295cee70705 0x1a5c27c85cd0b9e))) (q (q (w 0x16542ce842882ef 0xb0e161840a8a8f 0x3b5c09480630ec5 0x1e9c4fb80d9204e) (w 0x3dd2031c6a70852 0xb0c42e82cd0076 0x2c92161c02d10b6 0x133c1db863b1f6a)) (q (w 0x216c161853302fe 0xb442d90f9005a 0x4ac01f8270859b 0x216c87c86a7024a) (w 0x15647eb845d005a 0x216416688690ad2 0x292166c2c30a66 0x2e405640a5805a)))) (q (q (q (w 0x14cc2b688690722 0xb0c016885b06fe 0x145401e8270815b 0x9c6016885b018e) (w 0x1b5c25f81170a05 0xb340568b248723 0x14cc1388466815b 0xee456c42718586)) (q (w 0x133c013818d095e 0xee606d80b70996 0xb9c15881b30f11 0xba45df41b38212) (w 0x6cc0f8878f063e 0x9c44298e0f0eaa 0xbf40a185df0772 0x287436d90eb041a))) (q (q (w 0x20c35c82c30a66 0x2154016885b0d5a 0x283402389548367 0x117405681b2808f) (w 0x15ac2ad88691fae 0x216416182cd0ada 0x2164016885b04b2 0x132c21d8f4a815b)) (q (w 0x10ec4fb41b38992 0x2748334259899e 0x3645f38d0f17f2 0x16dc2308259019a) (w 0x2b420382c30a66 0xb442d86a710a6 0x27616185330b76 0x336230830f03a9))))))) (q (q (q (q (q (q (w 0x11844338bf50399 0xb0c29985bb0b6e 0x756016885b0d4e 0x219c5fa858300c5) (w 0x16ec23080ad080e 0x216c16185330b6e 0x18e05c8863005a 0x18a138ca470555)) (q (w 0xb0a031c09d03aa 0x18c42a80831d3a 0x18c052885e80c7 0xd0c087814e813b) (w 0x218c43386571322 0x217c04e885d0396 0x1402052c0ad00c6 0x15643fc8fd71b82))) (q (q (w 0x294434856d0ad2 0x2174161802d10b6 0x2b4031885f013a 0x53e20e8300814b) (w 0x130c31d90f902fd 0xf4c0d081230bee 0xb846728ebf0f5a 0x20c2d2814f10d2)) (q (w 0x216c40b80a510d6 0x72c1618533005a 0x2b404e885d0a12 0x2952052c06310be) (w 0xb442d87f90f62 0x156c7eb414f8de6 0x18c42f82c30ad6 0x12ac00b84fe8343)))) (q (q (q (w 0x494265886901f6 0x14cc40b90f9029e 0x216c35385090586 0x217c04e885d005a) (w 0x1eb200bc0ad00c6 0x15ac29281a50282 0x217c05682c3102e 0xa0404e885d00c6)) (q (w 0x5c08988548283 0x217405286d70282 0x1c5a00bc0ad013a 0x219c32b86c11902) (w 0x1a9c26586830106 0x21740e588630d76 0x2b4031885f013a 0xb442d82c30a66))) (q (q (w 0x15642808fd6814b 0x49443480fb0ad2 0x43e40528855029e 0x216c35382c30a66) (w 0x217c04e885d005a 0x4c2052c0ad00c6 0x215404181b506ca 0x50c2b6886901ea)) (q (w 0x14cc00b8853014a 0x27442e81cb0586 0xb44056806310be 0x140407d802d10b6) (w 0x18c42f80ad0342 0x1edc052809d10ba 0xb606f818a802f 0x43459785850201))))) (q (q (q (q (w 0x52404b40638092 0x20e28485a50e6a 0xc9200cc5590031 0x30418085690cc6) (w 0x2c1c48a40838106 0x25e284847503f6 0x25c0b381710249 0x11d404188e5020a)) (q (w 0x1cec15780150a12 0x37406888e48107 0xc204bc08311e6 0x16d204ec4c501ba) (w 0x274c6a7849d05fa 0x23e157808f0aca 0xbf4052cecb150d 0x2b64c6849d215a))) (q (q (w 0x102a060cecb0249 0x4342b680c1016a 0x274068811f0bf2 0x2b40418097011e) (w 0x20c04b808f01a2 0x1a5c2df84f88107 0x23e38587110d1a 0x17342be8bcd0105)) (q (w 0x1cec24f85090ad2 0x142423a84f4812f 0xfc41f040ad8e76 0x5428480ad0932) (w 0x260048828816b 0x1ed476582c10841 0x3c25f81211642 0x59c0048437016a)))) (q (q (q (w 0x14040fd87bd01f6 0x25c05683f10932 0x20c389873b055e 0x1e72007c509002a) (w 0x23c04bc2fd014a 0x5439d83f103f6 0x23e00786350a12 0x2b42b480970e21)) (q (w 0x540078635011e 0x3e04187130e76 0x3c04189df0061 0x15f40dc83bc811f) (w 0xabc0688c9d1f3a 0x1b9c00780830d8a 0x1e7476083c90a46 0x23c285873b0aca))) (q (q (w 0xe4c3098298812f 0x22f40078471066e 0x1cec2158f9d08ee 0x441d8808f0aca) (w 0x159439d8e7d02ce 0x29604b808f0a16 0x2d628586b10c6d 0x1cec4a984730b61)) (q (w 0x29405a850b0aca 0x3c04187130e76 0x492007c097011e 0x23e15780838372) (w 0x25e15785a30105 0x23c6aa882109f5 0x59c04b85cd08d6 0x31c39d85651cfa)))))) (q (q (q (q (q (w 0x25e0688f6c811f 0x12dc052c1b9024a 0x39f40b3808f09b2 0x23e39d8565055e) (w 0x141415781670149 0x37cc4da40a5811e 0x55427780110372 0x1714549833b1d9a)) (q (w 0x2945e080c7012e 0xabc04785051ce6 0x25b2047c73b0aca 0x369c76588e50676) (w 0x23e537808f1782 0x1b942d28e851cc9 0x231c4158da711aa 0x399204bc00f01ba))) (q (q (w 0x12dc282847513c6 0x29639d80d1118e 0x3c05280971189 0xbdc0614097811e) (w 0x36cc4d740a59bb2 0x191c50486350302 0x176c36980a5064a 0x3c1578e650782)) (q (w 0x2742e940a5811e 0x29604b861b014a 0x399205ac0d111dd 0x2d428284750c6e) (w 0x3c39d862b014a 0x5a047c097011e 0x206204bc8c5183a 0x23c04b867902d2)))) (q (q (q (w 0x20a04bc105001e 0xabc16d86e3018e 0x25c39d808f0aca 0x1cc0dc81288107) (w 0x34400782af118e 0x20e04b8083002e 0x35642fa87dd075d 0x20c4c38d550a0a)) (q (w 0x148c34686970022 0x1e7439d80970aca 0x2b8c0bb4083811e 0x25e34b868d0b46) (w 0x1afc5e08bcf02e1 0xc9422685cd0afa 0x1274041835f02ce 0x23c3ce873b0e22))) (q (q (w 0x23c0078523012e 0x1f5a04bc73b08ea 0x299c06a81051b62 0x15a419287bd1782) (w 0x1cec23a80970ada 0x1b8a04bc00f0106 0x19e416d85c918fa 0x23e04b808f0e76)) (q (w 0x348a04bc6470649 0x20c04e800f011e 0x20e1a88380801f 0x23e3858bef0e19) (w 0x27648f87510735 0x2964568a27122d 0x1ea205ac64f002d 0xc3c61887b30e4e))))) (q (q (q (q (w 0x211c67f8ed48183 0x176c1788dd681ab 0x13dc62a40df8332 0x44e77589ee8203) (w 0xb741278f270555 0xdfc0f181e11282 0x66401780371e0a 0x9dc08940379dda)) (q (w 0xdc2ed86392112 0x258447240378332 0x1b4c36683e311e6 0xdc79d860701f2) (w 0x1d1201bd00d0bb6 0x22d2089c0ff0212 0x44c54e8efb0082 0x1afc81b87650ede))) (q (q (w 0x47e31588c48227 0x17e413b81131045 0x403400d85df039e 0x12b48324131a1be) (w 0x21b450e88e511e6 0x22320a0c6d30d9a 0xd4406041499986 0x9dc357847b141a)) (q (w 0xc2440d8810829f 0x62e09c891a82ef 0x234a0d0c36d0525 0xf4c80688e30682) (w 0x3d40a441a5a1ba 0x6942a088a10172 0x70c16e41b5a01a 0x289a0dcc1e103ce)))) (q (q (q (w 0x22840da81b9049e 0x437401781a50a82 0x2cda0d2d00d0332 0x37a0dac5db05b2) (w 0x1fc08f41b984d2 0x6640dc81e0823f 0x3c1c80688e1023e 0x177c0e785f90226)) (q (w 0x52413b86bf0036 0x47e80681a5036a 0x47c3bd892b0e99 0x40342ed8177034a) (w 0x1a4c14185fc823f 0xbc2ed904f0016 0x1f2a0d2c1991bae 0x1b4c11f8b0b006e))) (q (q (w 0xcb40df85fd03c2 0x1ccc0d282ab0776 0x39ac827800b0172 0xbc80685db21be) (w 0x2c2a01bc1991bae 0x1b4c36a81a58262 0x72e01b900d0373 0x6ac50790a311c9)) (q (w 0x14a41ec41d5a1c2 0x8fe54a8bb10cc6 0x75445083c30ffd 0x7dc8068277052a) (w 0x176c005904f0bfa 0x1aa40cc8dd7005e 0xa4e54c888c83ab 0x2e7c14981d5006d)))))))) (q (q (q (q (q (q (q (w 0xbb417586a1047e 0x17f40fb832f0652 0xbf438287010396 0x17c4827900d0016) (w 0x47c6eb802f0bb6 0x4c401b41cb8332 0x20bc19241d5823e 0x4de0a981371c02)) (q (w 0x17ac73f82870869 0x176c45b81c31422 0x4dc69d889a82a7 0x54c14988971116) (w 0x2c2fe86e903aa 0x28248278533000e 0x40342ed90df1cd6 0x6646eb8033005e))) (q (q (w 0xdc0dc81cb023e 0x23ca019d00d023e 0x1f2a08fc8e501ba 0x784127826517f2) (w 0x413c5858a4d03fe 0x1b4c806800b0bb6 0x664844802f0daa 0xcc8068140826f)) (q (w 0x17c431d9089076e 0x4de09b81990bb6 0x7cc06f81a5006d 0x403436986d5026e) (w 0x181c840860a81bf 0x225c511888a826f 0x17f437481530262 0x413c86f8dd7005e)))) (q (q (q (w 0x664003800b0bb6 0x3bf2003c0df0066 0xf34456400b8c76 0x3340e688e281bf) (w 0x16ec2db84890906 0x22bc09a88a0819b 0x40340da80df019a 0x33635480070066)) (q (w 0x66406d800b02fd 0x2264806888d0066 0x44a005c0cd000e 0x6c2ef81cf0bf2) (w 0x1ea066c00b04ee 0x1f9c13781631462 0xcc0b78d2b100a 0x334470800711c6))) (q (q (w 0x20c060407ba01a 0x1ec450830f029e 0x1afc06688e308f6 0x1c00582770d52) (w 0xcc80685df039e 0x231451188e0800f 0x40342ed877b0066 0x1a0c39e400b800e)) (q (w 0x1394704407ba0ca 0x234c65284e30b76 0x176c3bd803300f6 0x28b431d83b7006e) (w 0x1a9c00386390332 0x24c444c40838016 0x2e401986a70106 0x28b431d83b7006e))))) (q (q (q (q (w 0x2c00386390332 0x223401d888e800f 0xfdc139400b9122 0xde13b81128067) (w 0x3e240368bb90fed 0x223a041c12b024a 0x3262060c00f0052 0x10a40be8313186a)) (q (w 0x1ae4481824b0f4a 0x6dc75d40cd8db6 0x4c60f3801681bf 0x30e209ac92b0559) (w 0x5063ce849d08ae 0x5a0a7c69d054d 0x29cc2484153832e 0x5fe2cc84ea82fb))) (q (q (w 0x5a0cbcb970e11 0xd2c79a41a583c6 0x249449741b586a2 0x6de1fc84b71b6a) (w 0x22220dcc469156d 0xfc1c1831d044a 0x1aa40958125070e 0x19720e5c0d3061a)) (q (w 0x142c33941cd8a16 0x6dc6aa88c883ab 0x12dc6d584f915ea 0x35841ce880083c7) (w 0x3d1c59a8a071afe 0x2e1455c86cd0bb6 0x26120f3c81f1246 0x1c0f341f78dca)))) (q (q (q (w 0x248c5c28ab9222e 0x223c0688b0a800f 0x16a42d5832483cf 0x3c74612867a847f) (w 0xd04446424b8616 0x15d42b08fba84e7 0xac609c88868557 0x1624747896716e5)) (q (w 0x1b5c6fe42c1820e 0xb3625385208587 0x249a170c5a50f71 0x1b1445f42e78e6e) (w 0xbae367887685d3 0x3ce2075c0eb0afd 0x142c58242ed8d5e 0xc4e36687e485e3))) (q (q (w 0x108a18ec5670ee1 0x1424263431f8b56 0xcbe3568f3e865b 0x56a19bc6e51d09) (w 0x1b0c3d0415b8502 0xd2e5d680488687 0x1042023c6bf008d 0x2f4024435f8022)) (q (w 0xd963818e98817b 0x22e2016c6b50059 0xc3c24b43818e06 0x4de36681368737) (w 0xed20cfc6cd033d 0x1b6c819439d82f6 0xed601d8706875f 0x188a010c0d90041)))))) (q (q (q (q (q (w 0x142c1d843b98d8e 0x9a613480168763 0x5a0c8c191002d 0x99400b418f831e) (w 0x9be137801684cb 0x5a16cc2d9002d 0x20400b42db85b6 0x1e603c80168103)) (q (w 0x5a0cac195002d 0x6ec00b42d785ae 0x6fe0df80168377 0x5a0e2c1c5002d) (w 0x64c00b41c38386 0x6660cc80168327 0x5a03fc07f002d 0x77c00b41c18382))) (q (q (w 0x7760ee801683bf 0x5a0f2c1e5002d 0x73c0d1401783c2 0xd540828ef88347) (w 0xe147918382839f 0xef629b8bca83c3 0x68a1e1c1530be5 0x68e2f985ef0432)) (q (w 0x17ca1f0c1c30c15 0x11545ac43e39082 0xf8636a83e08817 0x10460e182d90591) (w 0x2bc160ccff0581 0x267220ec5450d7a 0x1d443a58c9703d6 0x247c3e2889d0196)))) (q (q (q (w 0xc3c357833903ea 0x1184177835883d7 0xbbe2db81f58b76 0x35c093801f052d) (w 0x70c1fd8e20803f 0xdf41b58b8b0c5a 0x1a248744127922e 0x133422083c48673)) (q (w 0x12ec218852e86b3 0x27ec1ff842f156a 0x366c1e781990326 0x176c4c9860710da) (w 0xdac31686d51c42 0x2e2c1be884b122e 0x11dc1358f308847 0xffc621839105a6))) (q (q (w 0xfdc305869d01f2 0x692215c86d0dae 0x9ac0eb82bd0322 0xb4416b42bd80fe) (w 0xaf416982cb01f6 0x182c34e88e30316 0x62e43686d707ee 0x6947138191201d)) (q (w 0x62c11c419185b2 0x10ac03f8191115e 0x212c1fb860b0d3a 0x72a0c5c86d0dae) (w 0x72e069830d1a5a 0x49e0e181270845 0x7c60f88c150ea1 0x8e6281841309f9))))) (q (q (q (q (w 0x1d2186c2db0749 0x10a43ac84870916 0x36402090270e92 0x70c16c8b1a8083) (w 0x108e25b8be48827 0x10ae477862b118d 0x2fa461483b30476 0xf5426b869b0976)) (q (w 0x142c215423b958a 0x158c1ea84230476 0xf5616c82ca8477 0xb64201805b0fc5) (w 0x2ef2201c3e1201e 0x9d414182b5176a 0x29c02680a2856b 0x29e0768134809b))) (q (q (w 0x7240ff813307fd 0x24414c4133838e 0x1a74460413589c2 0x3ec16482cf0692) (w 0x71e36a81c31756 0x6320e4c0d11189 0xbb414a80238046 0x1d9c3bc830704f2)) (q (w 0x10c60cc81de8847 0x10d60e081190591 0x191c50481930e39 0x1bbc66a83fe886f) (w 0x31842ed866b08de 0x137a21dc3f70da6 0x12dc2838ca110f2 0x113668688f88883)))) (q (q (q (w 0x11562bd809f104d 0x17741448b03125d 0x3ccc11c88271a8e 0x20dc1e883c9109a) (w 0x8e625b8ca10dae 0x23e21e8cddb1af5 0x119e07689eb041e 0xf44686855f12c5)) (q (w 0x66455344698b96 0x20844bb446b8bb6 0x434c47b8e6108d6 0x20b2238c4b70c2a) (w 0x11c4464447587ee 0x10ce1b8843288e3 0xf2426b85790835 0x12dc68688f91b6a))) (q (q (w 0x17744f4447b8b96 0x2a241428c8507ee 0x16f44d285e10e7e 0x20dc240847b07f2) (w 0x11ee2e584b70d9e 0x120647d88c908e2 0x172c1e484150899 0xfe40278d46882b)) (q (w 0x1b3c23d841508aa 0xd9c82f8bbe882b 0x8e611c8454889b 0x6a40ff82870321) (w 0x7940d2826904ca 0x1cfc11c41918386 0x23f211cc4b71942 0x6ec0ff445596a6))))))) (q (q (q (q (q (q (w 0x2d9c1ba82870592 0x121e0a985a088f7 0x2662244c1c303c9 0x4472013c027004a) (w 0x1b4407b4307860e 0x122e0e18e2081ef 0x12461658d1f03bd 0x23e224bcd7d11ed)) (q (w 0xc4c19b81f70b52 0x132a24cc8371e1a 0x170434485332086 0x1afc4aa8bbf0a46) (w 0x3ea407d83491122 0x1b942d48de917d6 0x7dc47c449f8716 0x23d435283f7093e))) (q (q (w 0x3c341c583130932 0x6ec0ad4499906e 0x22820adc331084a 0x63c3ec449f94de) (w 0xdc416c8434894f 0xc3425382ac8957 0x25c4ac430d85b6 0x3a7c19b883d0b52)) (q (w 0x20f42798196894f 0x91c608831108f6 0xb6425384b70dca 0x114c194828c832f) (w 0x127445e89590e1a 0xc4c42842478dca 0x15a42ac8324851b 0x12ee01488948653)))) (q (q (q (w 0x130e00780291115 0x228400780291119 0xe616d8038898f 0x2982264c16909a1) (w 0xc9433281ff0326 0x1cb43fd872f0dda 0xe92266c5db0022 0x19940ff842504d2)) (q (w 0xb6c396872f0dda 0x1a4422c8324874b 0x242c2e18a3488b3 0x2bac134811d0756) (w 0xa2414381ff0e5a 0x212425282c90d32 0x4416c81c30826 0x11661b884590d9a))) (q (q (w 0x138e487887d1019 0x28d2272c1671bf1 0x11ca078c28901e2 0x142c2ea85d10aae) (w 0x13be2d3888289d7 0xc92178c2f109d6 0x7ec05085d708ae 0x1a6423c40a18a12)) (q (w 0xb64575872f07ee 0x1b3c2d28371053e 0x19240c985f083f7 0x84c10c813088f3) (w 0x13ae0c7838c8433 0x222a27ac1950551 0x2282139c89104e6 0xd0444f44f785a2))))) (q (q (q (q (w 0x70408c82e289fb 0xcfc275411985ae 0x2d4047433f85ae 0x352047c3e5067e) (w 0x386c1b68c6d06ae 0x44372808e81ab 0x43fc214408f85ae 0x782275cf1f07cb)) (q (w 0xcba0f0c353020a 0x1e7a06cc0d9078a 0x2292197cbf906a6 0x40ac3e8450183c2) (w 0x146628c851a8a2b 0xaee18482bb05dd 0x2dc41d80c5099d 0xbbe2a080db018b))) (q (q (w 0x20fa28dc1cb1021 0x4ac092825b00da 0x1df2290c383070e 0x121a291c83f1e42) (w 0x14a608c82d706f6 0xdb406580d70a45 0x1486290834d06ae 0x390a166c2cd0559)) (q (w 0x1f641d343298652 0xb6425243a784d2 0x148e13487d8894b 0x59c49583a70759) (w 0x308a1d3c2db0e72 0xf941c3452f8906 0x37ac1ab834d0496 0x2f8c5fa852f0f4a)))) (q (q (q (w 0x3ad461787808497 0x40ac08180210ea2 0xe541688be10256 0x1e9c0108ed68ab3) (w 0x2f8c2978bf50256 0x13de06d86a909ee 0x3b5c75a8c2f0ef9 0x15622adcbe10206)) (q (w 0x101c354855f81b6 0x158e46f81248ac3 0x17941e28fab0319 0xa44418854b0416) (w 0xc3c527839b045e 0x15841e0420b81b6 0x12a446e4561991e 0x3f443a544a98ac2))) (q (q (w 0xc1c3e0839a8ac3 0x1da40c6840a8737 0xdb46368f990f82 0x98c481839b01ae) (w 0xe0c11284230f0e 0xc3c1b686a9070e 0x23bc1638048831b 0x82c47e42c791f6)) (q (w 0xaec450440b8716 0x344421e83b88577 0x78444643b99a82 0x9740dd83ba8847) (w 0x2d9c0eb817b0596 0x1b3c14082d7067e 0xab406389f6887b 0x11844fc82fd031e)))))) (q (q (q (q (q (w 0x16dc2dd857d03ea 0xa04008854117ea 0xc5417a41f585ae 0x225a2b4c8090acf) (w 0x15ae0088917087a 0x441e0843d0601 0x48c336868e8603 0x6ec00885a50ef6)) (q (w 0xa0436782d70596 0x15d468f81308aeb 0x1fc16b8011016a 0x1a741384575832a) (w 0x9c62fb85f1076e 0x46475f857507fd 0x9c22bac5090b4a 0x6ec19542718c76))) (q (q (w 0xa040a980b50922 0x864329432b85ae 0xf0c2f883cb082e 0x784491441782a6) (w 0x323c294c5290aff 0x5141b545819c96 0x150c1c78923087a 0x23dc2c0894521fa)) (q (w 0x12a430a8011191e 0x14a62948e4a828b 0x2a142dd846104b1 0x14a44a28a690a86) (w 0x11863538c8f11f6 0x23f444c838f1021 0x93c03081308a53 0x31c2c0c3870256)))) (q (q (q (w 0x54c05a848705fa 0x514230458385ae 0x15d42bf41458952 0x5141e084a91c96) (w 0x18544774145991e 0x15d606e829908c3 0x23dc47585410f25 0x23bc1da89428aff)) (q (w 0xed6491857f0c2a 0x441da86d10655 0xedc37e432b9c96 0x153418a83b5906a) (w 0x15d4436832b128a 0x5142548e4b02a6 0x18e05e80628657 0x229445785411a21))) (q (q (w 0x51419587cb1146 0x15d607a800a8657 0xcac01d846103b1 0x184c46d4145828a) (w 0x23e39a808e83b3 0xb161628d1f03b9 0x762195c4231141 0x228446e832b0b06)) (q (w 0x3120a2c4a9028a 0x42b2062c8990292 0x36c0628e9f0556 0xbac0fb832483b3) (w 0xaae00887371d3e 0xb442978be302d5 0x12a653789228657 0x41522bfc61511ed))))) (q (q (q (q (w 0x84195458384de 0x169e5fa812b0b43 0x16c600080db0d4e 0x11ec77482190909) (w 0x49409580fb00c2 0x101c2d886330d4e 0x12a416c83710022 0x11ee72583c1028a)) (q (w 0x1ce414f83f103f5 0x12a40a283c108f6 0xa7e01d803083f7 0x7ee0a281fb08f6) (w 0x21ba155c79d0555 0x1a7c1e589a51802 0xa941e1877b082e 0x4449583e70e42))) (q (q (w 0x4c21e5c15305b6 0xfc613780818102 0x11ee35d86bf1129 0x160a138c2fd04e1) (w 0x2512254c18f0fb2 0x23dc155838f0796 0x430a8e4b1246 0x5140fd83c1080e)) (q (w 0x56c05a809a8557 0x5140fd80110556 0x17bc72542ab8d9e 0xc942e6845708a2) (w 0x22cc00284730d2a 0x1694284830105d6 0x1b3c1558739074e 0x160a281fb0782)))) (q (q (q (w 0x15fc30a821d11d5 0x101c0a28001000a 0x514002829f0782 0x302429780de800b) (w 0x4002817281bf 0x161e08407028a 0x1aa414a85ad0249 0x1e9c76b8560828b)) (q (w 0x99458941fb8a5e 0x2e9a155c1670756 0x31f415643018a8a 0x225c12588908757) (w 0x11c295883888a3 0xd4c5fc891d0446 0x127a22bc6bf157a 0xb1a24fc27303c2))) (q (q (w 0x4c21b42c78496 0xc9412583cd101e 0x49407d844318ae 0x427c06d86a70022) (w 0x1b342ed81c30486 0x1a7c0804243800a 0x176c23c81d702ba 0x4060e18e21213e)) (q (w 0x404121810b11f9 0x399428980050022 0x227c1a088a48487 0xa3a121c49f0486) (w 0x23ea125cf2f0682 0x10de46483cd8c56 0x1412181650496 0x90e537911682cb))))))))) (q (q (q (q (q (q (q (q (w 0x42e315810b122d 0x404085820b11a5 0x399412180050022 0x4ac2ad81248217) (w 0x110e0168f730497 0x90c0b2810b00f9 0x59401d842b000a 0xffc0cc85508217)) (q (w 0xc940ff84bd1416 0x7142ed8a0708f2 0x1df20b2c993037e 0x6ac74b83510ac6) (w 0x8240c08a5f034a 0xe54228893b1332 0xb4a121c2dd01b6 0x36c52086cd04d6))) (q (q (w 0x90c0e183e10d3a 0x13dc452424387ee 0x140858243115a 0x101c163840a8487) (w 0x3192135c2430216 0x9ac8698f2f0092 0xbbc457426b8486 0x9ac45287cb0aa6)) (q (w 0xfa41d942438486 0xcc59d8719097e 0x9ae2848e8b07ee 0x6450382e11c85) (w 0x82c43640198e6a 0x1b342ed8d7f0032 0x14135803b080e 0xe5422140198022)))) (q (q (q (w 0x101c06d801911d2 0x14085826b11de 0x57c121803b0022 0x44085824304d6) (w 0x2541644019800a 0x9cc1b882d90386 0x15da04ac019000a 0x2b440fb85a90026)) (q (w 0xc4c0088f0d066e 0x29bc04a40138e6e 0x4c1f08898812b 0x1a741f0410b8bb6) (w 0x42c5c241f78826 0x6404a83f703ee 0x3c1c4c9410b800a 0x6ac6b383208417))) (q (q (w 0x29bc08542438f16 0x20ec0ec8a208217 0x2ab400880db0ffa 0x1400c83f703ee) (w 0x18f4013811283b3 0x150406d883b099e 0x42c0ec802784ee 0x6420380010bf2)) (q (w 0x82a085c005012a 0x7dc44882770d7e 0x408590d107ee 0x640028095080e) (w 0x1a74188815c812b 0x70c2098849195e 0x42e39b837105b2 0x44024886d0436))))) (q (q (q (q (w 0x44e04a8019000a 0x4da0ecc3f10fbd 0xdc416481f700b6 0x104c34e82d90386) (w 0x64002911700b7 0x36c0628b84826f 0x82e13481e4818b 0x19941ff815d00fe)) (q (w 0x1a74144894107f6 0x70c20981f7195e 0x4dc062837105b2 0x1bcc00c80050022) (w 0x3ec58f83e0818b 0x70c20982c90d3a 0x2244473837105b2 0x25400c8005018a))) (q (q (w 0x9c47740c58226 0x3bc447340279226 0x44c06280270c66 0x9e00285f9012a) (w 0x256209869915d5 0x1ce43898f0d2161 0x59c1969116818b 0x31444c8aad0ffa)) (q (w 0xa7c04a87390022 0x29bc0028019004e 0x288c0cd81768033 0x389c47e88d306ea) (w 0x70c75c843d073a 0x9cc289828105ae 0x642b580050022 0x176c6bf8164804f)))) (q (q (q (w 0x1c44840c58d9a 0x1e00c8011087a 0x22640e181190315 0x640028027000e) (w 0x1a9c0fa912a800f 0x44e2b488a4804f 0x9c4568567101d 0xffc1ba819b0226)) (q (w 0x2e475c81191c4e 0x9cc14082d70386 0x1d0c00c80050022 0x1ea013c0070de6) (w 0x17c42f9863b076e 0x2e1403dc5db02a6 0x1bcc44881490227 0x389c15e83fe826f))) (q (q (w 0xb5c0e18eb90232 0x1c01381370502 0x2262003c019000a 0x78427e4027824e) (w 0x22ba09bc0070a02 0x1fc1ff416583c2 0x784003418b80f2 0x1409b80c50aa6)) (q (w 0x31600381650022 0x19ec3ca86ab01b1 0x120c4ce878304b2 0x308480987f3188e) (w 0x36635385411862 0x78409bc07b0aa5 0x1c00c80050a82 0x1c06284b9018a)))))) (q (q (q (q (q (w 0xcfc0eb8e26800f 0x31614082d70386 0x228c06281e103cd 0x64002804910da) (w 0x1ec7324165800e 0x1e458e41f58a82 0x63c24881a5055a 0x70c1678e2706ea)) (q (w 0x7de366828105ae 0x101c06c806311dd 0x7d40fb8113026e 0x1400881650a82) (w 0x2242003c0070032 0x434c05c806383c2 0x640028007114a 0x3661408412800f))) (q (q (w 0x39ac22986110559 0x176c0a985f10be6 0xd04465411385b6 0x189430f88d0826f) (w 0x640038113026e 0xf2c2944137800a 0x1c00280d90026 0x2cc4e141658032)) (q (w 0xc940a585a91bd2 0x1e740de8b3d0626 0x3de439b86e50282 0x1fc20a5c7131132) (w 0x31c0fd82ad0952 0x4145e08be112ce 0x14fc24e84a11022 0xb6c29985350a86)))) (q (q (q (w 0x7ee25483f083eb 0xb6c29487f11256 0x31c5208de88437 0x5040de8313064a) (w 0x7d4695821b0e6e 0x36416d81650296 0x400283f70032 0x52e0038137080e)) (q (w 0x105c6bf845310dd 0x176c0a985f10be6 0x104551416587ee 0x16ec09281290366) (w 0x2f8c0828be1180e 0x5945c286bf0c3e 0x40a586f30a82 0xb6c3538137080e))) (q (q (w 0x1400c800701b2 0x4de31588c88083 0x12620a5c041086d 0x1c02088fd0e6e) (w 0x7ea0d9c14b000a 0x434a0dec92b05b6 0x52c0d986f302ca 0x6400382db0082)) (q (w 0x44c7324041800a 0x52e0028019000e 0x201c0de8d2b0fd1 0x12740f38533071e) (w 0x62a0b2c3270092 0x194c01c8219050a 0x54c2f885f308a6 0x23a201cc2db0bb6))))) (q (q (q (q (w 0x150430f80391a22 0x101c00081650de6 0x6400380d90296 0x44a0a5c041000a) (w 0x52c1c590d30072 0x1040038019000a 0x1cd46f38328800f 0x67a020c5a50d9a)) (q (w 0x12f400b83790012 0x7bc0f982130dd6 0x194c1ee802f07b2 0x17c42f9882f08a6) (w 0x16942ed80b902a6 0x64003804104d6 0x3992017c011000a 0x14003802f04d6))) (q (q (w 0x2df44c6402f8022 0x23c6f3877503ce 0x1c01d8019000a 0x23a431088c6811f) (w 0x1400880b903ee 0x15d4003803b0032 0xec477808f10da 0xbc0af80070b66)) (q (w 0x149c469402f800e 0x224a047c8990fe2 0x2f0444587fd1656 0xcc418680c7011e) (w 0xe9408987d904d2 0x13242d2826b0082 0x36439c83a7053e 0x64003802f05b6)))) (q (q (q (w 0x1e00286cd0022 0x4408084571119 0x238c45080050bf2 0x1c5c64019800e) (w 0x15141f240198032 0xe1c1a685170b1a 0x123c1c18d290b76 0x23144c98b8c805f)) (q (w 0x238400281c3005e 0xbc4704041800e 0x236400c88a1061e 0x2043f3402f800e) (w 0xb741c389f1049e 0x365c0c0802f118a 0x641878041111a 0x1c45088e111b2))) (q (q (w 0x6404888d68033 0x8a017c005000e 0x1b7c17683070c7a 0xdb412a876d0f06) (w 0xc3c35483870a1a 0x6446b802f10da 0x1c47088d91142 0x1dcc001874a8033)) (q (w 0x18ac4c988c48007 0x8e0e188e1171a 0x8c02d8f9b0239 0x104c164869d0512) (w 0x141b882d90386 0x32c4214023800e 0x41460489670252 0x17e4017cbc11b46))))))) (q (q (q (q (q (q (w 0x223413b86bf000a 0x6600380190046 0x8e13b86bf005d 0x4d446b81011719) (w 0x1c00285f90022 0xc3c2908382805f 0x9ac03e88c50083 0x238400c8011012a)) (q (w 0x1c01788e3000a 0x6043448b5880b7 0x93c021801709da 0x32c1c380611d6a) (w 0x3b4c0208ea512ce 0x1af418789f1020e 0x238c00281c311c2 0x1c02d88d7005e))) (q (q (w 0x9d428e8146802f 0xdc416c8b1b0556 0x16c00b88a10e72 0x440e1802f11c6) (w 0x5e00c8007000a 0x1afc00c8cfb098d 0xbe0038017111a 0x9bc397866509c9)) (q (w 0x149c6d187e70692 0x1afc00380050022 0x33ec45080190e72 0x442d2826b118a) (w 0x201435f8019000a 0x238c00b888d10fa 0x53200cc007005e 0x35c065821f0456)))) (q (q (q (w 0xbe4ab8ef1021a 0x5c446801911ae 0x5e00380050bf2 0xdd40bd819b0575) (w 0x389c1678b7111c6 0xb5c0e180b9087a 0x1436680110502 0xdfc2118017000e)) (q (w 0xc3200cc00711b2 0x4c328821318fa 0x1cdc0a082e70f3a 0x6445080d9111a) (w 0x4e0038005002e 0x228400281131719 0x16e00380170032 0x16c01cc0391719))) (q (q (w 0x5c00c88a10026 0x1272009c007000a 0x162447688a1196e 0x1400b80c5111a) (w 0x1c46b88d9000e 0x2e45c640198026 0x16e0038017000a 0x6447186f71045)) (q (w 0x1c46c801311ae 0x1c02d84228027 0x9ac29388c48033 0x1f9c02d888d000a) (w 0xb6c00987390992 0x4400b80191142 0xe440c4081800e 0x132404088d7021a))))) (q (q (q (q (w 0x228426382db0e72 0x4c02d888d0032 0x5c00380050022 0xe1467c8382800b) (w 0x4e7c786fa800f 0x4a00bc62d0009 0x3e64003401384be 0x1ac3a587512056)) (q (w 0x49409580fd0206 0x143258c6b085a 0x176c5034007802e 0x14bc5f18f448033) (w 0x12c441d403997ea 0x55c08a405b8a82 0x23e1bd87d28103 0x1404ac61d1219))) (q (q (w 0x1c44b8089002e 0x22b40f08005002e 0xd040004089802e 0x22600b88fb0112) (w 0xecc19280fb00bd 0xc7c6728ebf1676 0x14241fb80331d16 0x2e4482862911a2)) (q (w 0x16940028011012a 0xce00b80070112 0x225c02fc1e11159 0x2019c0170066) (w 0x1400b80330c62 0x226495808e8067 0x16140bf86cb0f31 0x9421c8a03078a)))) (q (q (q (w 0x41941db8f6f13f6 0x176c05c8897017a 0x189c59f8541121a 0x37447d861d0c62) (w 0x1af401d8049095a 0x1c019801711de 0x1943a54007800a 0x1431688e0802f)) (q (w 0xfd43d34005800e 0x194065874b0ea6 0x14bc48f8129024a 0x14bc1de816b077a) (w 0x23d2003c301123e 0x187431388f70172 0x1fcc1de840e804b 0xada019c0e11922))) (q (q (w 0x22ba047c27f0156 0x1bd2055c89906e2 0x7aa05ed0eb041a 0x5aa062c25704a2) (w 0xef460e8cff1b1a 0x492039c0731556 0x36613b8d030a2a 0x225a038c0711e81)) (q (w 0x6dc27c410183c2 0x12dc3678db5047e 0x9b208ac5070022 0x310466d80fb1522) (w 0xc941e485070d9e 0x106a08ec5cb05d6 0x15e44d283ff00f2 0x15ec26b809f017e)))))) (q (q (q (q (q (w 0xf242838011096e 0x3f8c4444147864a 0x40c07e806d0ea2 0x1aa481581250256) (w 0x3f663684ea80db 0x5bc0ba80bf1289 0x51c0a5c36b1c96 0x4542e5874305d6)) (q (w 0x55e24b80050782 0x3620b2c3150339 0x3664cd8a8705fe 0x5ec14082d709e9) (w 0x9943ec88c282d7 0x10ca0cdc01104d2 0x676140815b04ba 0x67e44580f511a5))) (q (q (w 0x6ce448816f0ff9 0x32c1de830101bd 0x1aa40828bc1003e 0x1b3c0ce41b784ee) (w 0x23a0cec01105b6 0x9bc72c81e50356 0x4a43f787a700c2 0x2f0467f83bd1b1a)) (q (w 0x23e16d81050a4e 0x200c13a80c901bd 0x232c0a980a70552 0xc044b380c70c3e) (w 0xb6c0828bc1077a 0x8040d481dc81bf 0x4a43648d9300c2 0x2405480b31336)))) (q (q (q (w 0x1428384b70236 0x87c11581ab04ee 0x226407d8d6d06ba 0xe6405f81508013) (w 0x35d408e88110742 0x2408d80b30176 0x141c6d58115121e 0x55c2e5819b096e)) (q (w 0xf0462080fb002a 0xc92004c0050d9e 0x141c234811b1376 0x2a600880050b96) (w 0x240d981b709c5 0x11ec2038001022a 0x12dc2838dab0152 0x1b3c620801502ae))) (q (q (w 0x5424b83c1000a 0x2042004c3c1000a 0x187c40540a99aea 0x5bc09280c71b26) (w 0x12dc07d81150152 0x55c203800108e2 0x240bd83d1002a 0x141c2e586cf1882)) (q (w 0x1aca004c0050782 0x1cfc4d286eb0bba 0x13e4004857b028e 0x141c2e581151b56) (w 0x12dc36783c1002a 0x4c2004c011000a 0x2292059c07f0332 0x191c33740bb80c6))))) (q (q (q (q (w 0x35bc17b89cf064a 0x46e2ed86e5107a 0x64c2f8821303bd 0xffc6b7828b03fe) (w 0x1004332872505ba 0x3ec0d585030c0e 0x12dc3678d6d141a 0x176c002846b0d7e)) (q (w 0x1d0c26680110692 0x39942ed882f0236 0x32ac25b86cf222e 0xa3208dc0050012) (w 0x318a08ec0110e6e 0x35ba0a3c3db07c6 0x51c375853105ee 0x176c00284b70d9e))) (q (q (w 0x21f405f89ae828f 0x46c08e837d028e 0x39942ed882f222e 0x46e00280091956) (w 0x11ac1928ab107fd 0x17a45718e650476 0x12dc270811b0a0a 0x4400280091956)) (q (w 0x315420081da8237 0x70c367817b0a06 0x93c03081dc828f 0x1c941448a5a8333) (w 0x51c124860707fe 0x399423585db02f6 0x12dc367811b0386 0x46e00280091956)))) (q (q (q (w 0x14bc44c830101f9 0x288c6948517065e 0x3f6031819f0202 0x53c0e284010cd1) (w 0x2fc2aa818f054e 0x12dc053892b01da 0x5aa080c01105b6 0x3ae417183ff01de)) (q (w 0x51e0e182d70232 0xffc0a7c1c51db9 0xf6c3758d6f050a 0x54c2ed882f0be6) (w 0x32ac08d8e6508d6 0x1425b86cf0012 0x26944dd892e8013 0x172c28383d108d2))) (q (q (w 0x2ee410f411b8022 0x20fc038812882d7 0x1b41b680d70196 0xc3c5138383044a) (w 0xaa40ca8c4280db 0xb5c14087cd053a 0x46c054419b8232 0x45462084f901f6)) (q (w 0x1425b86cf0a0e 0x1c054c00916d6 0x1cc46841158012 0x1ce0548009022a) (w 0x46c0b78007101d 0x1b3c039850709f2 0x2a40028009096e 0x1cc883800880e7)))))))) (q (q (q (q (q (q (w 0x5bc313880a80e7 0x4565b580088153 0x141c6d5873f167d 0x1425b86cf022a) (w 0x452004c0730012 0x260028009002a 0x2244039cd29112d 0x45600485a50afa)) (q (w 0x16940ab85f90045 0x91a0cfc1150012 0x1cdc08e84a70bba 0x4425b86cf0ade) (w 0x23f46948916823b 0x140cf811d0353 0x16a419285a50afa 0x65a0d9c0090b56))) (q (q (w 0x22ea0cbc0110e6e 0xa1c3028adf0e3e 0x13c42798e070d3a 0x16a4192856f0e46) (w 0x381a0dbc0110b56 0x1adc43d817b01e2 0x70c0db84d91ae2 0x15bc0cb872302ae)) (q (w 0xc942d28005096e 0x4400485ab0b52 0x6f61ed8c6281e3 0x15f40d980f10351) (w 0x8b2078c0090b4a 0x4940638c6308a6 0x15bc372810506a6 0x242d585a9064a)))) (q (q (q (w 0x34a445641b3800a 0x15bc08a81b31f3e 0x16942be87130282 0x242d585a9064a) (w 0x16942be81a9000a 0x10f20d4c0f10012 0x6740cd41c58022 0x1407881a9038a)) (q (w 0x58c5e840f18d9e 0x11fc082826f011a 0x32ec69485b90fde 0x67c2d585a9064a) (w 0x26bc004857d022a 0x45413b851d080e 0x242d283cd01e2 0x34a406a88ac8337))) (q (q (w 0x16a419284390afa 0x35600480f10b56 0x28c4a580571d71 0x11fc137808d02c6) (w 0x21ec65d85b90fde 0x15f4694880f017e 0x242d585a9064a 0x35425582d9000a)) (q (w 0x15e0cd80f102de 0x28e0bd89b107fd 0x35605f887b18c5 0x202418d80d30289) (w 0xdc405183d701aa 0x10445282d90956 0x1b3c002805711f6 0x16ac2d483250b4a))))) (q (q (q (q (w 0x1060cd80f10012 0x4a406581030bcd 0x34a402f40578256 0x15f40ab8147022a) (w 0x1400480410b4a 0x140a381568147 0x224406ac0090b4a 0x169405188a501ea)) (q (w 0x28e004804101e2 0x674004857d00e5 0x23a039c0a30082 0x242be86bf1a52) (w 0x1cc051804101e2 0x242d283cc8083 0x98a020c6310082 0x3e1c3c187851786))) (q (q (w 0x284c1c3838306ae 0xef41878c6d06da 0xf040e181b680e7 0x16e4445807311a6) (w 0xc9421c857d03c2 0x2400285ab0b52 0xa24703408f8082 0x35c40e1884d0982)) (q (w 0x234c1e0872309ae 0x16e4445853300e6 0x15f425b81e10b6e 0x16ac2d483250872) (w 0x23c0208009000a 0x1ce020889f0022 0x137c06389ed0255 0x16dc2dc853308fe)))) (q (q (q (w 0x23e1e485070afa 0x242d585a9064a 0x39441040a3800a 0xfa403f844b09b2) (w 0xfdc63a841f0832 0x441e48507096e 0x1ce051807281cb 0x46c054851b115d)) (q (w 0x31c09280fb09fe 0x16dc299817509be 0x141c2be84b70d9e 0x1cc5b583c91b6a) (w 0x242d585a9064a 0x65c08e4073800a 0x18402680988147 0x200c02b8163011a))) (q (q (w 0x28c469816f077a 0x40be852f04de 0x1cc2d585a9064a 0x142dc847f0082) (w 0x52a026c0090afa 0x140268db501ca 0x242d585a9064a 0x16a4192808f16d6)) (q (w 0x13600280090b56 0x35407e81b31115 0x10402685a5113e 0x40440140738012) (w 0x37c2db8549119a 0x50444588d30d7e 0x15f44688073033a 0x1342d585a9064a)))))) (q (q (q (q (w 0x1ce0208009000a 0x3b5c3d3848311a1 0x200c09288570a72 0x14cc0de845b018e) (w 0x10e42be85b70b72 0x1cc59f83db064a 0x142d48041009a 0xffa039c0090b56)) (q (w 0x3b42bc89a500ba 0xf246d284d7013e 0x1cc283857b1b6a 0x1425b86cf009a) (w 0x16ac2d483250b4a 0x2242026c0110012 0x3ac22080c71782 0xf24283857113d6))) (q (q (w 0xc9400280411192 0x169402685ab0b52 0x34c52f405d8012 0x141c02e88090902) (w 0x1694020804d1192 0x441a02ec0050012 0x17402680090b4a 0x174233841480bb)) (q (w 0x10402688c90a0e 0x1400485a50b56 0x241a088e48013 0xd0447040419a76) (w 0x36c2d340418082 0x1aa446288d1009b 0x3bac0fe40418082 0x163c40a83670caa)))) (q (q (q (w 0x9d4161868080bb 0x7440238f5080e7 0xba435f86a906aa 0xa548048296811b) (w 0x15c00b87a6811f 0x24c47b40178a5e 0x22942a088ae8127 0x238204fc8a10133)) (q (w 0x2392051c9170a82 0x168c28740a99a86 0x388c21840d58b3e 0x3ae430383fd07fe) (w 0x176c0e183e10492 0x4425240df8dae 0x3ae32d8ae081cb 0x85204bc3fd012d))) (w 0x133c37a868902b2 0x28cc06d86b50996 0x78c0db0d6a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12952928328),(1,119989651124386389173518340),(2,2089172),(3,563012082338275369),(4,2089175),(5,963886880704430134),(6,117112150016204),(7,139103321989175),(8,163),(9,4169347002364370165780),(10,123709488275657),(11,2292152473993337638859134640209924),(12,1139537714687353033),(15,522446697188737029),(16,522464289576001541),(17,56078784438312),(18,1008906928287809577),(19,1135034108012314664),(20,139103321989303),(22,55531041890309),(23,459414994439020584),(24,1013427578131193942),(25,68725986992169),(26,139649050722388),(27,30831298131823994318684164),(28,62128917225513),(29,15100207189),(32,968390481539768373),(34,14352138882237063446572),(35,34088551882759),(36,8322211925),(37,76775054650730063147483221),(38,522479685692203061),(40,855785096552194183),(41,567041827846213190516068335668),(43,3579091738147884015624),(45,69219341839917901845012500),(46,9076838540032359538743),(47,12885819447),(49,123157516910657),(54,4612190461722190323752),(56,277320633504121257558177628169),(57,64986515060297305875529779),(59,7969925795479465107591),(60,110510113611816),(61,69823915254531130474790952),(62,8523409190180357595200),(63,110510113595432),(64,8449410521610939695156),(65,4685909884021946687508),(66,68725986951197),(68,69218124444898624231317556),(70,38385793097221177853755396),(71,2515306012287058983098861083656212),(72,139103723774005),(73,1139537160098857056),(74,15435956265),(75,76473302887773656263090375),(76,9298167925025503092800),(77,125357279076404),(78,4685765757837814939654),(79,9298167936027263213632),(80,77379997225455333127299232),(81,1135023661846896733),(82,1135012666730258480),(83,7859182271294428389428),(84,9372081013107238641757),(85,9408974489709651165238),(86,628950012817067025296627671233),(87,68725987008584),(89,8449514110450958114856),(90,1031427681042202664),(91,50583239565348),(92,127008962437172),(93,123158188703840),(94,563017031415988269),(95,121510330744989),(96,1139534415145738326),(97,9335160511064878801074),(98,37783064325478577915437097),(102,4686035998007196393489),(103,139651399213141),(104,16980287575),(106,8449622218285445210325),(108,463906499438485524),(110,16979255381),(111,76775312972733530924048424),(112,26642915369),(113,86321663205428),(114,77078097811932906299564072),(115,117107988783156),(116,86321663090740),(117,314474553079813658336079331372),(118,117108525670452),(119,117107988668468),(120,2535578529251798802295830041952297),(122,8389140535),(123,77075920911479125554020514),(124,130857387475110),(133,77078356093371535997550632),(135,106115288719412),(136,1837530776884461597),(137,69823915646403678931681320),(140,968374534258720808),(143,1144053407936053374),(144,9076811512392852299977),(145,8302003220902126739618),(147,1135034111972311080),(150,69827377619015),(152,828759099466383400),(153,571983612852525207852974039172),(154,139095066730549),(155,123158725009504),(156,8523620417),(157,69827176570927),(159,38387748452092991066390565),(164,9298113876332685008950),(166,2069021197763733339731811557851140),(167,9076838540038265430056),(169,125905154768936),(172,522446697188892677),(173,74356059200793091890380840),(174,631419243840500862888850063522),(175,1013427578131185728),(178,563013731605815325),(181,1787959292192931844),(183,68725986730013),(184,1144000075715485717),(185,126458065199188),(186,1031445275377049801),(187,1135023664799686749),(188,69823768090473734640025733),(189,118209782145156),(191,531472590289100822),(197,110510717607976),(198,37783064384042966062637096),(199,95118829191208),(200,4685801177438910023809953220173864),(201,125905692565544),(202,90718635196456),(204,6789149506826500636681),(208,20771459279436133595304899728837328900),(209,8449626707035758698537),(210,828753601908244520),(211,1013427027905683604),(218,2398360486598288793604),(220,33854018585813373099032620),(221,100617059360808),(223,127005338427432),(224,100616522227752),(225,127005875298344),(227,571983915489628312953298804776),(228,1139520662726672456),(229,4362510365),(230,1013427027636887685),(231,8523358263),(234,1013427027636887699),(235,140200551833772),(236,497710233252740840788001619984),(237,100617327526020),(238,6789194543930004275240),(239,828759099600830504),(240,532535),(241,42041825389171130161534528821805187144),(243,139102583701558),(246,2515310964047142346650864492707862),(248,14942385167844750966788),(252,125357211394112),(255,102266259734690),(259,4612235521357964099629),(261,7121271969902220083240),(263,986407079945412756),(267,1581157),(268,1067454278367510568),(270,6510272597),(271,30240126844950),(275,572025878663061533),(279,46733271146501),(280,64382863906313925882445969),(283,959372835784204340),(284,554662427527168882059179196468),(286,16912449577),(288,9076626847213594787892),(289,8032247712500236932813742634532892),(292,1040455773166428295),(293,210471569741605672610565357572),(297,9335011874131072393349),(302,846777896961876020),(306,106114751782952),(307,572009385183248425),(308,106114751766568),(312,69217054195936639607873588),(313,1008922878186799158),(317,490925348289355796),(318,12952600617),(320,12282388532),(321,12550823988),(322,12013690932),(327,8523359642333554999349),(328,32988905898004),(329,7822239228153448603702),(332,139103657705574),(333,69826371108911),(334,74356022284786945529905204),(335,1013427578131193941),(336,1135012667737473111),(337,1013428127954108480),(338,846777896962129972),(340,828760198978109492),(341,633893309312767021186458820648),(342,846777896022474804),(344,864791192536883254),(345,391859351230799900),(346,262729227853272037890109266130839248732182),(348,21104030014089462360109902238228889646),(351,1237141),(352,531478088182759497),(354,3874408231249658874001166062125096),(358,56826302662370708131577884),(360,5704687638),(362,1013428127953821748),(363,101717106917416),(364,106115288719400),(365,106115287646248),(366,105565532897333),(367,53332153065545),(369,7932928714642998607924),(376,9445881507353623863456),(377,572010483352526877),(378,68725181480989),(380,7084252354571519131708),(384,68727060832333),(387,563013729055580180),(388,954848891298914397),(398,8302034749398053003409),(401,37478951172067865758367772),(402,14631420108),(403,1135024766794563636),(405,4169401056556558491652),(407,7583834167),(409,4279914871318385139757),(410,963886877013344311),(412,2353007127723781081909164251332612),(414,76170222801564070000336982),(415,1139511322648936488),(417,572025878663061551),(418,14362001449),(419,9408974489714014150812),(421,4685981957011966451797),(423,8449568153646620778548),(428,6571787943898832393197178492977156),(431,8449626716382547722292),(434,76473007681313984837451977),(437,16913318012),(438,68723839246381),(441,7674750867053080780933),(446,16913072252),(448,69219305198681369123299464),(452,307038449662306733038871625756),(453,139103255052384),(454,846777897297674292),(455,53332018651165),(456,999917328065290387),(457,139103523487844),(458,46733606740021),(459,9371986446866886279369),(461,20771540470982128857504572824577474580),(463,9334881264244320411700),(468,623979815286658157105034461236),(469,846777896021712948),(471,4686036009551196028975),(472,567044548187584258459500249141),(474,8449347444823514849340),(476,6913007703),(477,1139514621251829812),(478,8389402715),(479,68726255427661),(480,1884360),(481,1031448572635545640),(486,15033172041),(490,74356059205296692592427048),(495,1026932878649892996),(496,1040455772025577512),(499,1022420481855488052),(501,562980193548083220),(504,7416460413525399052328),(505,1071983718800367782),(511,9798992004),(513,38386042732760474981033076832469270568),(514,869298642468118583),(516,69825498636373),(520,8523265061247782141992),(521,9408879915220948369448),(526,68725987057751),(530,869298643609600052),(531,531478088451285014),(532,224306412503116),(534,7516782656),(538,7932955736791659372584),(541,76775312972734082760384658),(543,4612235521360111845453),(546,1008923972798693431),(548,1139516820878950452),(550,69826908110903),(551,1139516820879081524),(554,123153624596567),(556,5192928277778631249421534803435560),(559,1139533865390080096),(560,14362140758),(562,69827377635407),(565,1040457422299242536),(569,123709689569481),(570,571993588077164205907767476360),(572,1139536614974136360),(574,8412688192242478899252),(578,8707894651358175469621),(579,8449437548705657290792),(580,8523224525002375233576),(581,1040457421293019176),(584,4989940759450500810370859561926696),(586,8523409190181431484552),(587,15436873824),(589,959348643239854132),(590,1148557007965921332),(593,64382089098034530724585524),(605,9335088452919339302966),(608,69823436044574058253271172),(609,1139534414206214216),(611,1139534415010627648),(612,633902377437019262421562433588),(615,50583239688212),(616,633902376256387097212742672436),(617,71637304380335269904613428),(622,8117535783463565893684),(627,29319882602901320635891756),(628,51682885550102),(631,140202833862860),(637,999917878962077846),(652,4353954072834540789810),(655,4612109407376003186714),(657,1148524020670799912),(658,8449437545957482864692),(662,959370085729984564),(663,7584096335),(675,224308895670348),(680,1040457421494190213),(681,15302393920),(684,35061985039611687545929748),(687,4280027470655723577384),(701,968391031362986036),(703,126458870505568),(704,6789140445202158518292),(705,58337681405931762861875240),(709,572019281593229374),(712,436900845800972297),(720,35063018169880802624970761),(739,1153060607123234868),(748,224307217989731),(750,15436906723),(765,62128917159965),(767,571995401465826033167269027893),(768,1112492474402897972),(772,626473526762809309505466318900),(774,572025879535558743),(775,8523409194579947683904),(780,1112490274037334068),(794,1139540463197888669),(802,7896075727001489162325),(806,1293582073337148342558435469907224824335450118),(808,130307430383788),(809,138554371571884),(815,16979460183),(816,906210496653208166023113195598),(821,9372022475663905243337),(826,40135865565191),(827,29140346839060),(829,3320765255823988736044),(830,67625804152854),(831,572019281391935567),(835,1008923972798693441),(837,572025877991931983),(856,1031448024424554697),(888,1112492474402766900),(895,1130522268155822230),(909,69826371108926),(916,1139527816062410804),(920,9371986434221361586342),(926,68727664902236),(927,8449577176790337634356),(930,213856219611140),(931,8523276326),(932,216055242866692),(936,222652312633348),(937,224851335888900),(941,3318025),(942,9335061429123893952540),(943,15089787958355189424134),(944,69825498669085),(948,3252517),(955,1139511871331786804),(957,1031448572971753524),(958,217707194990636),(960,222105241501740),(961,224854020571180),(966,46731995824133),(969,436899747228983351),(971,3318085),(974,139101174472756),(979,217709342736460),(983,74357461319994024589295751),(989,109963377033257),(995,33854018585810625662386222),(996,277332120254906584634660798468),(997,1139528367697559616),(1000,255033179546539802133392449540),(1014,6308945990),(1018,1013428127551528980),(1038,77078282130749906077515828),(1048,382843355748802580),(1054,139103053717710),(1055,292768613348335620),(1058,68725651185693),(1063,959370087072161844),(1074,5152341175650656967076974080352262),(1078,138552828133500),(1080,47834460635158),(1081,64685353331873199203819573),(1087,19608181959033434067323578772849999876),(1088,7969952822025367298181),(1090,563017027187785773),(1127,1148524020133584948),(1167,3557105669),(1168,1130504672546816052),(1169,15436529718),(1172,572025880072405054),(1173,106115556941876),(1179,6510272582),(1181,46733271162933),(1183,69827377766455),(1185,5838921748),(1192,51682885394454),(1195,47832917008437),(1197,522468140149022740),(1198,69827377725500),(1199,47834259308599),(1203,180229),(1205,8523358256),(1213,46732935602212),(1215,17047289982),(1221,572010484829003831),(1223,126459139850336),(1224,69827377872958),(1225,1040457422434017446),(1228,30240126828564),(1229,3691421701),(1234,7933005284632488460420),(1238,69826572197943),(1243,9335025395928627650708),(1246,69823350890544),(1261,9224371956933029240979),(1263,8523538487),(1266,1040445326731427912),(1271,571992890495352870),(1272,62126769537041),(1273,1031448573777617060),(1278,4764909575),(1280,522450545815232548),(1281,30226466255621554296102916),(1287,571992890495377446),(1294,69827377856604),(1297,62128917282889),(1299,68723839246384),(1300,562979093835259945),(1301,62128917299217),(1302,129757876101284),(1304,14026547292),(1309,2751643665),(1310,4612100396326712680468),(1312,1237012),(1314,522450545815232532),(1323,8523296573793340145704),(1327,1122324),(1334,46732801359908),(1335,5704704053),(1337,900799097895395409),(1338,1139529467276009619),(1343,30829305680793252013326340),(1347,32989040254996),(1351,4899397639),(1352,1220630),(1360,972894631594008597),(1366,68725181423645),(1367,1139528366354497600),(1370,9224480046622218576019),(1376,563017031214342189),(1379,972895731307806868),(1380,68723839205405),(1382,69825901289545),(1384,9408979015305954599074),(1385,954848893044170884),(1396,972895730301067411),(1401,999917878962077875),(1405,8523620407),(1406,38387490413869084560539692),(1407,563003285574426644),(1414,1144052858179518559),(1416,8523251547150365376687),(1420,69827377684542),(1427,68725987065885),(1428,1108012517093875847),(1430,562996688168656916),(1432,252555787978608090124245843972),(1436,1139534415213011092),(1439,1867817),(1440,1026926276680384599),(1451,454893802491289620),(1458,9298059818841827450941),(1461,1638441),(1463,8523358268),(1468,1139531116745236676),(1473,17047519358),(1474,15302311990),(1475,15302459505),(1476,125357748830262),(1477,16913301628),(1486,35737819324445),(1489,37480131907821365780660252),(1493,571983915489803958286568579094),(1500,218256749289476),(1501,8523620444),(1504,450580),(1510,8523595831),(1513,69826572197929),(1514,125357211066432),(1516,5704704029),(1517,522468140417458196),(1519,64875347238931),(1520,696339),(1521,6510305365),(1530,62128917225549),(1535,109963377516598),(1540,64874877435942),(1542,139653413634174),(1543,8523287566048020906046),(1547,69826908004411),(1551,9371914363979785339006),(1557,990910129817329812),(1562,572024230804594735),(1563,572022030170726447),(1565,33853243727977340482420752),(1566,8523395679932775022793),(1569,9298127387684947132540),(1581,69825297129531),(1584,1071983720276877513),(1585,990910129817288852),(1586,15302574166),(1587,572024230804987983),(1590,8389140539),(1592,1026940575633997924),(1594,1040449725718405270),(1595,69827377766462),(1601,4899266567),(1605,32988906012692),(1606,33853944789827131770781740),(1616,7969961829224622252167),(1621,1040453574143418569),(1623,950363987329343654),(1624,74357129233564152391712914),(1625,1824027674583752780),(1629,53332622778385),(1641,5132058759699407531524040141357188),(1651,69823657410009289765077124),(1657,35737819275286),(1665,463906499438460975),(1666,563017030878896181),(1673,69825901027369),(1675,828762947890700311),(1679,105016045478050),(1682,69827377766429),(1684,62128917299273),(1685,62128917282833),(1687,51682885673015),(1688,9224480048822248685746),(1689,69825498619933),(1693,69826572460105),(1699,9076770979996407218326),(1703,1148557007496159389),(1706,1139534415213011077),(1709,125358687789142),(1719,9224480049372071608498),(1720,990910679573217413),(1722,3557007382),(1727,1148544913740783817),(1734,68725986926665),(1735,69823350825001),(1736,1008911878170869847),(1739,562985691240636452),(1741,1040457422299799716),(1742,1062975420436652196),(1747,8523276341),(1752,4899127313),(1754,1139528917520589001),(1755,1040401338749952055),(1756,986407079945396372),(1757,1130525566757953671),(1761,76170776262444622657790148),(1763,572025879736934455),(1765,2751627281),(1771,127008962543780),(1774,571992890830938160),(1775,9408852908469007302810),(1782,571992890495377430),(1783,138554371571901),(1787,67405584369311056089612424),(1793,1819524076029878325),(1799,38385719337267581029810204),(1805,68723839320117),(1806,65289853509024612403519621),(1811,8523251547150365376678),(1822,1884233),(1829,1884388),(1833,139652338819167),(1834,8523538497),(1842,1867976),(1849,14362787959),(1860,999917878961578119),(1861,1040455223679312073),(1863,7919591511),(1865,572017629976780822),(1869,69825498677335),(1870,14832099425),(1873,1022438075987951764),(1874,712712),(1875,6510329933),(1877,8523620432),(1879,64685390401004481809137736),(1882,21762140573662811898560516),(1884,968375087236694163),(1892,8449599694788474675347),(1897,712724),(1899,26642407428),(1900,454899300049502253),(1906,8523538514),(1912,3763527634444456624148),(1913,8523251547150365376647),(1919,37783101318059662709833774),(1924,69827377856572),(1928,5839069225),(1943,563003285440045109),(1945,69823399142073764716929186),(1950,69827377504309),(1953,382837857251065897),(1956,968389930576437382),(1965,47832446869511),(1966,1108012517093662759),(1967,30829748429675369062522886),(1974,963856087936049173),(1987,213859374194732),(1990,74356059178275094828253334),(1991,292763115857453076),(1992,1148522920622260288),(1995,9335047906772287815708),(1997,1040455772226904199),(2012,563013732343971891),(2018,1157565304919687264),(2025,2751643655),(2047,5838905373),(2055,869299743725289634),(2069,35737685041172),(2076,5922750836580503042455890636734468),(2081,1008892084881104917),(2088,572010484829167671),(2105,8264843975289668870229),(2111,127004733988935),(2126,5922750836580945777829956307550212),(2127,1148544913941913775),(2132,9408979014204631015586),(2135,9445881522749001294014),(2152,125359358877792),(2153,15302656096),(2154,69827377872990),(2160,9372054001961546399910),(2163,69826572460049),(2173,47832446976007),(2178,35738289037329),(2187,13423263798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2724649 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109207ec01103fd 0x441dd41018022 0x46e00884a2822b 0x182208ec01119cd) (w 0x4480741418022 0x51e00890a8828b 0x48a0a5c01115a1 0x4468f41238022)) (q (w 0x5f60088f3282af 0x13420aec01102b9 0x441d841978022 0x14e00880528337) (w 0x78a0cec0111349 0x44201419f8022 0x6ce00882aa8353 0xad20dbc0110589))) (q (q (w 0x4423a41bd8022 0x6460088190838b 0x42a099c0110265 0x44264410b8022) (w 0x56e008815a83a3 0x3da0f1c0110921 0xfdc0bc40118022 0x5e612281dc81ef)) (q (w 0x181c0f786670351 0x176c36a81c321c2 0x2c4405981da8353 0x3e6c870836f04ca) (w 0x2ce36a81c30bb6 0xb640c8c18b0321 0x776209828903b7 0x5720f2c63b1459)))) (q (q (q (w 0x1ce4178415d8326 0x164c097851e83d7 0x7be33183f2825f 0x4c42f882690ca5) (w 0x2de403b832483e7 0x7d61c485b680ef 0x5aa0fbc87311cd 0x8a0b5c77d1ebe)) (q (w 0xb6406f41fb8c36 0x445c45680df8352 0x101c31583c11cca 0x25fc09c81fb0353) (w 0x7ee31883cd080e 0x23bc35e8d8d0581 0x4d448b81fb0012 0x7ec004862b11de))) (q (q (w 0x7f614c890e83f7 0x7fe40880d1100d 0x228a0fdc61b03f5 0xf32106c8f11a9e) (w 0x25c24241fb83f6 0x25e35485db0916 0x232060c0c11145 0x238a046cded01fe)) (q (w 0x6ec1654213898e 0x30606088f0842b 0x31c06d8b3911c9 0x3c014889a8437) (w 0x8b639c8458844b 0xa52072c6d101c9 0x225a11dc6a91f72 0x219211fc00f0052))))) (q (q (q (q (w 0x2a1c33a830b05fe 0x9162ed827713de 0x12dc6aa8a750981 0x2ce447042478a0a) (w 0x1c2128c0c701b6 0x25ac815812b17c2 0x91c87088e10442 0x176c12288970386)) (q (w 0x72c40782511cca 0x101c48b823f115a 0x246448686d303f6 0x6a2038c62b0012) (w 0x24646d3837f0012 0x3cf445641a98012 0x2448c80710352 0x71a038c6310c56))) (q (q (w 0x8b416c89190b36 0x243477881a9912e 0x8fe35e803b11c2 0x87c1158c8314fd) (w 0x32c06b810d12ae 0x238448681a9047e 0x22b20d4c6bd0076 0x197c48b81a900da)) (q (w 0x18ac03888ef03f6 0x19ea036c61b0c62 0x435432c80eb17b6 0x1aa418387830a8e) (w 0x223c004889a80e3 0x244400488ea81d7 0x11c111864c8353 0xd5450789bd17be)))) (q (q (q (w 0x11e35c86a904ee 0x7ee48d800911e1 0x14dc23282330f8d 0x3aac21f90d51252) (w 0x1b6c35c858f1776 0x6e449442238d52 0x22c400488a28373 0x239c00488fe8457)) (q (w 0x16242c881288467 0x322a11fc107126e 0x2dba122c2ff04f2 0x340c3e842578616) (w 0x2410d425984ee 0x79e0f388988437 0x8ee18c827b0475 0x82654382091331))) (q (q (w 0xc2c35483331bb9 0x45c1448f8c84c7 0xa448342698dae 0x24c406426b91ea) (w 0x163c14d4093921e 0xa52137c65b04db 0x9e63548279060a 0x1e0c3c08cb30221)) (q (w 0x9e606985fb04f2 0x239a081c1030249 0x84c46c40c18182 0x9fe75c81da84f7) (w 0x42c0e188f311aa 0x15cc615428785b2 0x204c46a88e50517 0x89447f428d91e6)))))) (q (q (q (q (q (w 0x8960fd80c10012 0x13e421084bf0315 0x142474584730c1e 0x125214ac3f70da6) (w 0x232214bce8b08e6 0x200c462888b048e 0x242400488e8848f 0x11ac76483fe8533)) (q (w 0xa9e00088a88537 0x30aa155c0011145 0x4942db80c70a66 0x31d465580fb0afa) (w 0x23bc0048918856b 0xd448828eb48577 0x234400a88e0857b 0x157451883648583))) (q (q (w 0xda161c1750a66 0x13446e40379336 0x1b446686a90586 0xb0e00784ba809b) (w 0xb0c47b804d1c95 0x13603682a71152 0x4e404942c5921e 0xb1616282c78396)) (q (w 0x37c2ed805d1115 0x1b4c004889f170e 0xb26245888c80bb 0xb945dd826d09cd) (w 0x1954446845d01fa 0x122c3358479037e 0xfdc2ed899318c2 0x70c16c827e837f)))) (q (q (q (w 0x369c0df8553170a 0x176004805d056a 0x11dc01b8cab11c5 0x3184245866b1132) (w 0x1744698b8b07ee 0x228201bc0090c3e 0xdc216405d8002 0x236a01bc2c500da)) (q (w 0x4e401b41bf8592 0x334c00d909c806f 0x1df44ed82750ed2 0x167c25e86e70186) (w 0x25c4f28221085e 0x92487080db072a 0x222c52b82470916 0x187c5c385db008e))) (q (q (w 0x3e5c36986a90012 0x130c44f81cb1006 0xb412540479192 0x2342016c0db072a) (w 0x10ea023c8d3008e 0x2244869809795d2 0xfdc00480150a0e 0x154c1358b848187)) (q (w 0x122c3fa88908443 0x36c1108c610cd6 0x187c6d380c304f6 0x10b402383f70012) (w 0x6ac2be8c0e8493 0x92e1aa8a0f0bfe 0x9843b280450709 0x8403a8339213a))))) (q (q (q (q (w 0x494095875b007e 0x1aa41ca80db1c06 0x187c06181bf008b 0x1562130c3f70496) (w 0x1aa447088fb04a2 0x98401380c300da 0x11c1fb82490496 0xde03682c5006e)) (q (w 0x1b400482b511a9 0x11c53788e4808f 0x30e01b81a90012 0x30c075848b050d) (w 0x23541fb81fb1162 0xdc0d4806d0012 0x5ac15e812a8187 0x36c1ca810901fe))) (q (q (w 0x11c47282d11336 0x11e00481a900da 0x11c075848b1705 0x2446a83f70186) (w 0x11e01b81a900da 0x3a2c2398a5f0929 0x235402388ff0436 0x2401b81a903f6)) (q (w 0x2cc474403780da 0x223c15582d90c3e 0x1b457d88a3118e 0x11e389803711d6) (w 0x30e2ed8f9b0535 0x3192023c139008d 0x142c0ea818b0702 0x11447740ff8ada)))) (q (q (q (w 0xb447440458bbe 0x201c07f88d7008a 0x239c03688c70396 0xdc47880470182) (w 0xa640a390ae805b 0x1cdc0a5861f107a 0x14366822b11de 0xffa022c1e111e6)) (q (w 0x176c2358f9b156a 0x1b34477861f0532 0x11e47980050dca 0xb4023804501d5) (w 0xdc47588c711e2 0x2c340e3402d80da 0x22bc4ef81e705b2 0x13840fe87130d7a))) (q (q (w 0xbc01640379caa 0x427c0ae8d9a805f 0xb640ee8caf0bb6 0xbc0f380ab0386) (w 0xdc48d886d115e 0x1b427081fd051e 0x532017c02d026a 0x35c065821f06a2)) (q (w 0x116778810d12ae 0x176c0618d7f017d 0x162429781f4808f 0x72c02489171d1e) (w 0x83c19240ab8d7a 0x3b4c06381a703de 0x70c05584550a16 0x72c0ff804503ce))))))) (q (q (q (q (q (q (w 0x21b401b891b005e 0x138409a81fd051e 0x2032016c06d005a 0x36c06988dd0516) (w 0x3a746b8402f818e 0xcaa01bc4b70a0e 0x6c01b88dd17ea 0x23dc21a826907fe)) (q (w 0xa9c161814505b2 0x225448788cd1152 0xe1a00dc4e10352 0x82433b801b0616) (w 0x804466890f005e 0x246d388d48037 0x94c401403780da 0x5ec7558d7514e6))) (q (q (w 0x2324208804101f6 0x227c01481450002 0x95c00488d51116 0xdc00488d50402) (w 0xde036802d0036 0x36c0698da70519 0x13840368209018e 0x31d2022c02d0012)) (q (w 0x5f43fe40ab9482 0x31c0698ac7136e 0x2ae25b85070156 0x20c41db8dd70441) (w 0x6040c481bf1a66 0xf5205fc3170522 0x168421640c3828a 0x3a9c09586a9111a)))) (q (q (q (w 0x23c38d40ff8b1e 0x70c07c80730caa 0x163c09280fb01fe 0xfdc05f81e90d52) (w 0x11cc050408f8036 0x3a2c31a873b02ce 0x28644888870ffa 0x1a7406182951149)) (q (w 0x23c05081c307c2 0xfdc3698201017e 0x187c0df408f8036 0xfdc04780db00ba) (w 0xdc05582570036 0x114036802d0036 0x71403f8c1e811f 0x40aa03fcc750a0e))) (q (q (w 0x8ac03f88e501b6 0x23c075848b050e 0x138401b83f7008a 0x1b4016801b0012) (w 0x13846d381fa806f 0x6c01b8027008b 0x3aba00dc02d00da 0xc2c76c8a010302)) (q (w 0x235c6d388f3041a 0x1aa410480db1eda 0x7f4048806d005a 0x642013c2770036) (w 0xb6406180b30512 0x223c36a81c31146 0x244100871304ae 0xc2c12d8386806f))))) (q (q (q (q (w 0x23cc08588a311de 0x244013888f006e 0x7f4036828f005a 0x53410f40278036) (w 0x3bc408680d70196 0x3f201bc8f103d2 0xb640ee8011213e 0x49c0f340118386)) (q (w 0x6c0fe8027006e 0x74c09f401b805a 0x23340d4802f1332 0x2322013c6bf09c2) (w 0x227c007802d95f6 0x1b400488d5005f 0x1aa40ac808c806f 0x2446a803704ee))) (q (q (w 0x264a01bc06d0036 0x7b414c8bb90486 0x24ec4bd838f16ae 0x89415a88e501b6) (w 0x240ac86bf1162 0x78413b86a909c2 0x1b401380371b4e 0x34c14640278036)) (q (w 0x369c4cc80c701b6 0x6c03680270306 0x132013c00909c2 0x9bc13c4037858e) (w 0x1b8409d877c809b 0x247c09281f51dae 0x23660b858f0a5e 0x232400086b9009a)))) (q (q (q (w 0x23e262888b0052 0x1cc2ef85d90a31 0x22c09983df0f06 0x544118817b0276) (w 0x58c12986e102aa 0x163c2978a7303ea 0x318c60b8bbb1d56 0x34c401833b0ae6)) (q (w 0x6c262808f018e 0x232401b86a90d72 0x9c44580010052 0xa4464804100da) (w 0x106013806d1116 0x4e4262806d048d 0x40c04e40738396 0x231406d808b97c2))) (q (q (w 0x1b4020889f00e6 0x10601b80270036 0x172047c75d09ad 0x1df2026cd33009a) (w 0x17661d846304da 0x23601c86b90119 0x1df43a88ed71fa5 0x2e8c370813b0f02)) (q (w 0x305c5dd8eab0a5e 0x23406d80d70196 0x23635c806d0002 0xe40708ea700b9) (w 0x305c755858f17c6 0x23445080db1b96 0x13635c806d009a 0x1fd40568019167d)))))) (q (q (q (q (q (w 0x36c00488871122 0xf4c1b985508033 0x11bc23b839107fe 0x176c63083971f36) (w 0x24014862711ea 0x1f4452402987ee 0x13413d80190052 0x5f404740198156)) (q (w 0x141c15a88910396 0x2382014c4b7002a 0x3d0a026c96b04be 0xa4122804d1b1e) (w 0x13606d804c80bb 0x10400c802900ba 0x66013801b006e 0x4055803911c9))) (q (q (w 0x2446a88b1044a 0xafc26d404189c2 0x12dc63a850702fa 0x36c009891880bb) (w 0x3ac020805d11ca 0x1b400c81a911aa 0x9c27080090036 0x1cc06d88c48027)) (q (w 0x18b4000889f1f1e 0x18b4216401980da 0x3e3c014804c8083 0x1b401b80190082) (w 0x6600980270036 0x17447280db1f1d 0x3ac31680010456 0x1b400c81a911aa)))) (q (q (q (w 0x4c013800909c2 0x11fc70e40138036 0x23f451d8eab0fe2 0x5428380fb1886) (w 0x13840fd83f718ea 0x9f200cc0451132 0x9e457801b00da 0x238c06d808b0026)) (q (w 0x234c48781fb0032 0x6c03684e10026 0x6c04883448027 0x23c200cc01303fa) (w 0x6401340299da6 0x644788e55004f 0x3a9c00b40378026 0x35c0658e8f0b12))) (q (q (w 0x23c435e801b0052 0x6448b80130032 0x69c277831c802f 0x3b4c51d80c70fe2) (w 0x7fc00b8455020e 0xdc48d80270396 0xa3c00c88f110da 0x1b400d801303fa)) (q (w 0x5e30a842c8027 0x1b421686150025 0xe0c17f82588033 0x6e1aa8ded04c6) (w 0x36406380db0519 0x13845ce899b0036 0x4e400c401b8012 0x328453a83fe804f))))) (q (q (q (q (w 0xa625b85071102 0x204c014855f11c9 0x9c46a80eb0396 0x1aa427080090036) (w 0x6600c801300da 0x47a00dc0d108c1 0x64013801b000a 0x66009861d0026)) (q (w 0x1aa419c903914d9 0x2c41ac401b81b6 0x1dac3a2879703e2 0x36c354801b0eca) (w 0xec06882128037 0x8aa013c38b0182 0xb0424b4029844a 0x185403680190bf2))) (q (q (w 0xfc00d40198026 0x1aa4092812b0042 0x1b400c801b81b6 0x23ba00cc0130c26) (w 0x4c30a80190cbe 0x860e488c68033 0x66009861d0031 0x235447f801511c9)) (q (w 0x17e41b540378012 0x4e00c8013007f 0x2b0418083bd0cf5 0x88c60b852f0276) (w 0x6600986db0d72 0x106463800911a9 0x1164098009100d 0xb640e1899304fd)))) (q (q (q (w 0x1402381dc809b 0x8c075804d11e6 0x1b402081a90456 0x4c0b78019008a) (w 0x266c0da81288047 0x80c09880611c36 0xb741c38181049e 0xc3c1bf82af1b2e)) (q (w 0x1fc472405d8026 0x187c14c40738012 0x1fe02388ef00fb 0x3ac03981f711e6) (w 0x1140118f2f00ba 0x16cc03681a90082 0x6600c801302de 0x440ee81931b35))) (q (q (w 0x8e00288e48023 0x64009806d015d 0x6403680168033 0x1854309818c80bb) (w 0x6600c801300ba 0x1763548951003d 0x223c47482d90165 0x2244008800480e7)) (q (w 0x23dc46488a511fe 0x22e000889e8023 0x235444580e51005 0x134448408d913e) (w 0x23dc46488a511ce 0x222c06f8b86811f 0x24638988cd113e 0x6fa039c07311d5)))))))) (q (q (q (q (q (q (q (w 0x27600a88dd07ee 0x187c04e80731145 0x187c00d40738e26 0x369c047809100e6) (w 0x1b4216806d0032 0x228c00a88a08037 0x5c00d40738002 0x3db41f5401b80da)) (q (w 0x23cc0f58167100e 0x1b402080370046 0x4c08282d10466 0x8b4479408f8032) (w 0x23c075804d0062 0x64119806d0082 0x5c0d4404d8456 0x5e036801b009a))) (q (q (w 0x22143c089fd0ea1 0xd841b487ed00ba 0x2c642cd8689096a 0x6e08386db1dca) (w 0x226c3fe816703d5 0x204c0ea81da809b 0xb64011822d0166 0x2444072880c811f)) (q (w 0x136011804d011e 0x221c3ff80470aa5 0x8c02688a91162 0x1854008808d0076) (w 0x43ea008c01b1ffe 0x2cc4778401b820e 0x7c1b1801b0c2a 0x4413b89571812)))) (q (q (q (w 0x10b435e81070d52 0x64009806d002e 0x166477f8d048023 0x1d402184e90cfa) (w 0xe0c12a8f870eae 0x3a3c00e8a2706da 0x3a946368ed3020e 0x5e18786bd13e2)) (q (w 0x35c1878c6d0341 0x4c00880170196 0x4a00bced300da 0xcf200dc0111e7a) (w 0x10401b8023034e 0x64379806d0036 0x36c06380170026 0x7479e82ba803b))) (q (q (w 0x7600b80110026 0x4c00e8f3d0465 0x7600b80110032 0x176c0cd83cf1b85) (w 0x4c379861f0532 0x64119801511de 0x5c036801b0082 0xde30a81a8803f)) (q (w 0x10400a88ef003e 0x5c00d823300da 0x239200fc1430032 0x4c00f8005155a) (w 0x1fc075401f8036 0x23cc18786a9148a 0x544778037002a 0x8bc41f8382806f))))) (q (q (q (q (w 0x239418781250476 0x7c0228037000a 0x7400d80410466 0x1b400c8011002e) (w 0x14cc0cd40118026 0x50c313884511d2 0x5e0098011002a 0x23ac1e785db0345)) (q (w 0x10b4313861511d2 0x3cf400b8807039a 0x44009806d002a 0xe6a00bc01116d6) (w 0xa441d781870c5a 0x36c51e854b0476 0x6618786b90d52 0x228a00dc3f7012d))) (q (q (w 0x18b4039401d8062 0x152c0f8401f9e7a 0x1e04038806b00ca 0x10b4018c13b0256) (w 0x7c06d823b060e 0x4403686a91e7a 0x22a00fc0130db6 0x6411d83070062)) (q (w 0x5c00f88c501b6 0x1b6c008806d0d52 0x6c47b40178026 0x10b4313861511ea) (w 0x1c4c47388910a0e 0x15a00ccda71e7a 0x14dc2c78c3b00de 0x3aac2328bbb0a8a)))) (q (q (q (w 0x6600c8007800e 0x195457e8c6111ed 0x6c13390d48037 0x19fa00dc53b0a96) (w 0x6142578a030b3a 0x132c26780f10c7e 0x23d400d8a1d016e 0x36c313823b060e)) (q (w 0x6435488e711b2 0x5c008806d000e 0x1c46440198026 0x4c03680170032) (w 0x18b433040078022 0x4b43a887cf07da 0x1fb451487810f06 0x254425a836106d2))) (q (q (w 0x3b9458c859b00ba 0x5e36d86b9020e 0x662cb867f0d15 0x1c00880170025) (w 0x1e008862d0576 0x1bcc1bf80c50149 0x10b400380110026 0x1e008862d00da)) (q (w 0xe5c21d84bf0241 0x7ea008c5090da6 0x2e41b540138272 0xee40fe401783ce) (w 0x2a8200dc1e70172 0x37bc511812509a6 0xf0c229851111a6 0x7f42ed8a2d1b36)))))) (q (q (q (q (q (w 0x13842d98153007e 0x1c009810d122e 0x138400d89170c5a 0xdf2009c0070026) (w 0x4c47e88f1002a 0x13840f080168027 0x1132009c0070026 0x6e35c80178cae)) (q (w 0xffa00fc91703f6 0x37bc0f9884f1652 0x28b423583c308a6 0xb6c0a986d30bb6) (w 0x56c05a4031800e 0x243c00f88990dae 0x23c400988af0062 0xc9a00fc23d000e))) (q (q (w 0x7c00988af09c2 0x1e420f4013800e 0xf3c39f850707f2 0x1c046b7401f800e) (w 0x200a01bc2850a5a 0x23243a085c705e6 0x7c06880410012 0xf0201fc00706fe)) (q (w 0x39c06a819f0da6 0x16cc59c85650a0a 0xbc003801f007e 0x7c00980d10082) (w 0xde0038036805f 0x28b401b814f06bd 0x54c71e86d30bb6 0x3f201bc007096e)))) (q (q (q (w 0x5c47b403f84ca 0x4c01b802e802f 0x121c1a7849a805f 0x1c14082d70232) (w 0xbe00f802f222e 0x2abc3ce82db07cd 0x131401089f303c2 0x1c009802f02a6)) (q (w 0x23cc299849c8043 0x201c06380831446 0x1e7416d8729055a 0x23bc0f08aaf004e) (w 0x4c06884c50042 0x86003802f02a6 0x6ec1c18d170249 0x2abc17e8115018e))) (q (q (w 0x113c16b80b5090e 0x54c017802103ce 0x860038013098a 0x141c36985db0f5d) (w 0x2dac48683cf0e7e 0x84003862d0c3a 0xbc1a28020805f 0x17c2009c01301a2)) (q (w 0x11cc029402187ce 0x1c1e786b10a16 0xde49f8012805f 0x10e259853d025d) (w 0x11e477801f11a1 0x1854757801f0059 0x1c02381530bbe 0x31c16d82a8805b))))) (q (q (q (q (w 0x1c1978bc10456 0xb402089f30d3a 0xb60038153008e 0x11e14280e70551) (w 0x29a01bc03711f5 0xdc15d404d85b6 0xdc315802c806f 0xde003804c805b)) (q (w 0xb4026c0af0025 0x19c00187a680a7 0x363416f812912ce 0x43435f84270c36) (w 0xe01680530026 0x15c4329402d91f6 0x1bcc07680811d46 0x14e003869d0026))) (q (q (w 0x1c0a98d9b092d 0xe0168003026e 0x23ba016cb650705 0x23ba02bc4c50582) (w 0x17600181e10546 0x23bc018c0310781 0x1bcc02b840700ba 0x234202bc0030026)) (q (w 0xd4c159405d805e 0x1c0de82a480cb 0x3c240f2890c80cf 0x1c0a980130c36) (w 0x24647e2819680d7 0x5a403382fd00d6 0x22b416d8db10fde 0x15c086805d03c2)))) (q (q (q (w 0xc2d986bf02a6 0xd540164057800e 0xc444f402d8de6 0x231c02082d5005a) (w 0x1c01780130de6 0x2a3c53f402d8c56 0x1d1c09d896717be 0xc635f810506ce)) (q (w 0x4a02ec4c500c9 0x277c016406581ea 0x1cac132817880cf 0x248430c8101068e) (w 0x4a40638061055a 0x1ce416d80371286 0x1c08688d5113e 0xb403280670c56))) (q (q (w 0x1bcc0018057005e 0xe00381530026 0x3232016c007008d 0x2143b08a1d017a) (w 0x1b6c3518c670a92 0x18b4318842c808f 0x2872001c1e10006 0x74202bc63f0a9e)) (q (w 0x1f1a032c0070e72 0xb7c1a185370c36 0x161c306843f0b6e 0xac2033c6db0d46) (w 0x3ac0a98891006e 0x11a01bc0070006 0xdc3fe85491446 0x223c35c801f1116))))))) (q (q (q (q (q (q (w 0x224400985df01d6 0xb6c0ec401f8006 0x5942a488871a56 0x225c4f980530ffa) (w 0x4c35183cf1b3a 0x19a009c00702a6 0x222a01bc5871a52 0x224400f8013047e)) (q (w 0x3a740ba40138006 0x4c3dd888f01d6 0x132009c0031122 0xc4488013047e) (w 0xc01791168027 0x55c02840038026 0x70416b81df034a 0x6640954013800e))) (q (q (w 0x7e00382d71592 0xb41a7801307fd 0xa040a982d7016a 0x5411c4013800e) (w 0xae200ac0070a0e 0x2c64021813b06c2 0x6600c80570db6 0x2e4009862d0129)) (q (w 0x2872001c0070006 0x4e00383b504e2 0x82017c13901d5 0x54c09882110432) (w 0x262c4724021800e 0x41440544047800a 0x1402380dd0f26 0x2234204889a808f)))) (q (q (q (w 0x2392023c005008e 0x136001800515f6 0xc02381e1005d 0x152449582cc805f) (w 0x16a023c0070612 0xb6c15683e7018e 0x2642028c00702a6 0x28743208e0f0ce2)) (q (w 0x22bc456838f12ba 0x142d988b10132 0x204a029c0070006 0x246c1c78051080a) (w 0xbc026805315f6 0x246a028c003000a 0x1340288afb0066 0xeaa019c003000a))) (q (q (w 0x2bec458879d05b6 0x1c001800502a6 0x2bec01c891880a3 0x14026803300a2) (w 0xfa019c02f0006 0x1e414181310042 0x54c4958089054a 0x16ea010c00705b6)) (q (w 0x1f7c24980210526 0x225c0a982db07e2 0xbc44385b304e6 0xe400380030066) (w 0xcc001888d112e 0xce00382a4805f 0x43a01cc0070551 0x1c156403f800e))))) (q (q (q (q (w 0x14600380ec809b 0x3ba029c00701cd 0x1c1424057800e 0x19e003828080b7) (w 0xe32035c0070f39 0x1c1cf406d800e 0x1c600383a880df 0x902039c0070229)) (q (w 0x1c1f34075800e 0x1fe003881c80f3 0x113a040c0070891 0x1c23e4083800e) (w 0x2260038322810b 0x972045c0070235 0x1c26e408d800e 0x2460038524811f))) (q (q (w 0x180204ac0070af5 0x1c0a04097800e 0x27600386f08133 0x1dea050c0070eed) (w 0x1c42740a5800e 0x2a600388ce814f 0x2e2055c0070539 0x1c17140ad800e)) (q (w 0x2ce00383268163 0x8da04dc0070135 0x1c39440b7800e 0x2f600380e28173) (w 0x3a205fc0071255 0x1c0a940c3800e 0x32e00382da818b 0xb5a069c0070329)))) (q (q (q (w 0x1c0c740d5800e 0x2d600380b481af 0xcfa06cc007090d 0x1c08c40db800e) (w 0x37e003815a81bb 0x44a03dc00700f5 0x1c01240e1800e 0x9601788fa800f)) (q (w 0x1f22061c0c307fd 0x2f7c0d781ad0b3a 0x1d1c5e6878d1d26 0x38e689810506ce) (w 0xf02072c37f00bd 0x38c001840701c2 0x1b1407288ad085a 0x138415d800311c2))) (q (q (w 0x39601d88ee81c7 0xc01288e101c6 0xbc0314025912e 0x8405280f280c7) (w 0x38400b40a58006 0x134019805b014a 0x229403580cb00f2 0x1b1401280c500c6)) (q (w 0x23da00bc02f0006 0x1d1c0d581b11326 0xbc47e801700b7 0x38e31788c8814b) (w 0x23f400b8025014a 0x41cc0094017805e 0x23640e788a50042 0x9400b802f0006)))))) (q (q (q (q (q (w 0x371c47b40a5818a 0xc03188a501c2 0xbc0528025002e 0x38c017805b002f) (w 0x5e00b8025005e 0x36dc40480211149 0x15fc03d80cf0a9a 0x21b447388d90e26)) (q (w 0x94001801708be 0x5e012862d005e 0x18ec17e80790be1 0x237202dc73d0df2) (w 0x18e30a809317b2 0x18a00dc01b0049 0x18e012802f0006 0x84406854d0025))) (q (q (w 0x73c00d88a911ba 0x314012800300c6 0x18e4d680248027 0x3c48786db0061) (w 0x6c46680631152 0x3e0098017004a 0x1b142268f5d0e8d 0x3e00785db0da6)) (q (w 0x3c009c62d0049 0x6e0018334801f 0x6c01d81cf0039 0x3e00780170006) (w 0x16a00bc1e10051 0x1142a68b2d0d06 0x22c4065802102e2 0x104353801703c2)))) (q (q (q (w 0x940178003000a 0xc01180c5001e 0xec47f4017801e 0x8c0178017000a) (w 0x244200bc003001e 0x78445880e10c2e 0x101c0018025000a 0xeb2007c00f002e)) (q (w 0x2fc0b381b30a46 0x4c00740178e72 0x140088922801f 0xc007802f1122) (w 0x3c5ff80248023 0xbc007800b0022 0x6ec0f1400b8006 0x3142c0400f80e6))) (q (q (w 0x36406380b505fa 0xffa008c00b01aa 0x3640338091017a 0x2382009c00b01aa) (w 0x3c457401b8006 0x354062806701be 0x3e008800b016a 0x1b5c43680831145)) (q (w 0x2c0018049001e 0x3e00d8011018a 0x37406f801305f1 0x2c05a82fd0dae) (w 0x76007801b0022 0x23ec47780a312b5 0x35406c80c70006 0x3c35686f30016))))) (q (q (q (q (w 0x74072801d0036 0xac0db400f8036 0x2c05681728037 0x5ea00ec003001e) (w 0x6ec03a82cb0036 0x6e36b80d500ce 0x6c03982f5115d 0x37c00988a10ffe)) (q (w 0x31400186d701ba 0x2d417e80d501b2 0x1f2a009c0110016 0x31400580030106) (w 0x257200dc0130022 0x8645188f30c8a 0x8430a8aff11ed 0x9600180048043))) (q (q (w 0x2d417e80ad0041 0x2c06a80d9018e 0x6c4368011001e 0x9400e80030026) (w 0x3c14f815e801f 0x7400980110006 0x2b4486861d0007 0x18b4001400b8016)) (q (w 0x395446b40038016 0x3e57d88988017 0x2232008cafb110d 0x4e4008401395f6) (w 0x2341ff40118176 0x15c1ff401b814e 0x34c01c401d80a6 0x45c055402180ae)))) (q (q (q (w 0x37401083ff00a6 0x9636b806701aa 0x239c00a86251191 0x4409c88f511b2) (w 0x2cfc01240158006 0x4400a88a11146 0x1a1c45140158006 0x24a461b80888053)) (q (w 0xae10286b918b6 0xbe050806f07fd 0xc0c1df8c350cf5 0x165401788fd0db6) (w 0x2dbc102802b0b3a 0x1ae40a1835b12d6 0xc06e80d511ea 0x2c40e1898e8057))) (q (q (w 0xac821812501f6 0x4e4003800301aa 0x2eea015c0150022 0x2294262802f013e) (w 0x1ffa018c0dd01aa 0x229459f80311a66 0xc00880150056 0x194438740118052)) (q (w 0x20f200ac00300d6 0x35c00a84d51bee 0x13ec37f809d012e 0x29c0ce818b1a8e) (w 0xa604a80cb00d6 0x3f423b82650499 0x1b9c3748dbb0b5e 0x32c1054015802a))))))))) (q (q (q (q (q (q (w 0x9940b683a28057 0xbec26a80fd00ee 0x32c45798dbb013a 0x164015819d096e) (w 0x62c04a83ff0052 0x1ac053855d027a 0x11b421040318196 0x67400a883d0062)) (q (w 0xa402c802b00aa 0x29c0c5809507fe 0x13200ac0cb00d6 0x37c00d402b81a6) (w 0x32c03386d701ba 0x44411a875e8037 0x58438d858b1456 0x457d87fd0b1e))) (q (q (w 0x5401e80fb0692 0x141c6da83ff0052 0x6c3898407012a 0x32c03580a70172) (w 0x222c69d8896802b 0x6c007801515f6 0xffc02b802a801f 0x3e0078010802b)) (q (w 0x2347c6802f15a5 0x1b5c06e808101b6 0xa603580cb00ce 0x4400788e30026) (w 0x4e74e808e801f 0xd242c18cbb0fbd 0x2fc009888b18ee 0x32c57d87fd0b1e)))) (q (q (q (w 0xffa009cd250036 0x32c06b80d304d2 0x11c5dd401b81ba 0x2bec44680dd0036) (w 0x4400780130196 0x4e00190d2801f 0x4a00ac0a70029 0x3e0018b3f001e)) (q (w 0x2eea009c1491775 0x2f4061402b82ee 0x4c06e801b009a 0x131401580cb017e) (w 0xc0148b848027 0x3c57d84c50026 0x85c47a400f8022 0x3e0018011001e))) (q (q (w 0x3e0078003167d 0x394c5934013888a 0x3bcc725401b8e26 0x1ac06d8015028a) (w 0x2dc403801b11e2 0xc0338b3f0196 0x21b43228bba8037 0x4c447801b11ae)) (q (w 0xa6007801111ce 0x32c2c190e70fd1 0x36c0a288ef00d6 0x6c46b80290096) (w 0x239c59f8013111e 0xc0088713001e 0xa82008c9df001f 0x2c450401381a2))))) (q (q (q (q (w 0x3c02484e10026 0x33429b8c3a8017 0x319c74d85b9006e 0x3c2c386c3087e) (w 0x2c45686a30db6 0x4e06888ae8017 0x6e2c3841d0b6d 0xa627080d10165)) (q (w 0x3c00d800f0016 0xc10e88da8037 0x3c00d80010c4a 0xe4c483400b8016) (w 0xc5a0401b8006 0xae005800f0c3e 0x202a014c00f0052 0xc44980b7044e))) (q (q (w 0x2c0078afb0c3e 0x236a014c0290056 0xcd2017c0031a5e 0x161c270802f0696) (w 0xc04d8892805f 0xac014802f0c3e 0x3644005c00f0016 0x2eac47b4029801e)) (q (w 0x7042cd8107159a 0x2c007802107fe 0x214788803f00ce 0x224400084070a22) (w 0x2c00784e10022 0x23d430f80030052 0x2642014c0030016 0xd2407d887120fe)))) (q (q (q (w 0x70c36a8e27059e 0x124003898f01aa 0x19c007802911b2 0xc00580111122) (w 0x2e0018904800f 0x34c2007c57d1799 0x45c75c80990386 0x36c04683ff097e)) (q (w 0x19c36b80d501ba 0x81c0dc40118006 0x25ac4c8822918da 0x2c35286b906b6) (w 0x93c24440298db6 0x3ec094838500c2 0x70c1658349059e 0xae03380d50daa))) (q (q (w 0x225c5c582fd0021 0x189c02f802916de 0x101c000842d0c26 0x399400188ef0016) (w 0x3a247a440018006 0x2008cc3d023a 0x2cc00940019caa 0x13842d98213004e)) (q (w 0x189400540278076 0x224a000c001085a 0x2e0018001135a 0x2c014c61f0001) (w 0xfdc3988e268017 0x1c4c72581230386 0xc06a8067000e 0x2e1c000400b8016)))))) (q (q (q (q (q (w 0x45e9800b0006 0x2c01488e88017 0x1854000400b8006 0x3dc0078010805f) (w 0x224c0038509052e 0x44808b870006 0x3e0148003005e 0x3c005809b114d)) (q (w 0x356c000861f0006 0x6a005c0030002 0x400584e10c3e 0x4672a800a801f) (w 0xc00589df1125 0x202a017c0010c3e 0x229c46d80b70032 0x1c01d80010b66))) (q (q (w 0xbc008800f0016 0x52000c0290006 0x3d400d400781be 0xc44989090012) (w 0x784075400b8002 0x78444d400f8002 0x2e309800a8023 0x561ff807f1569)) (q (w 0xdfc01286130035 0xddc10a40198016 0x6e36880d500ce 0x7a00ac01d0029) (w 0x14400e88130382 0x19c01a8039018e 0x7600084c501aa 0x1c200ac6d10029)))) (q (q (q (w 0xb3c16580fb1522 0x6c04580150382 0x64379801d0da2 0x17e42ee837f0042) (w 0xc00580d500ce 0x2c0028c0c8017 0x2e00180010bf2 0x75c06b81b700d9)) (q (w 0x70416782cb009e 0x19c010808b002a 0x5600d86d101aa 0x12008c0010021) (w 0x21fc4af401980ba 0x3d6c53f82b70d12 0x4a467989670192 0x101c0868019024a))) (q (q (w 0x24739800b170a 0x6e0018011001e 0x6600780190021 0x257c0bf840d07dd) (w 0x29fc3cd82b70d12 0x259c0648f5b0e92 0x64092812919e6 0x24739800b021a)) (q (w 0x6c5c48011001e 0x54002400f8006 0xc00085dd1222 0x3c1bf800b0056) (w 0xffc02781b68017 0x354033802d0066 0xc0008b82801f 0x4e05780128023))))) (q (q (q (q (w 0x6600080230016 0x6400dc0af0165 0x4400488ef01a2 0x228a00cc0010046) (w 0x24011800b0026 0x62009c0010022 0x66001800100fa 0x4c00c80d10035)) (q (w 0x401180110012 0x2411f88ee8027 0x4e009862b0022 0x2f5200cc00b0859) (w 0x1fba00dc0030016 0x23ec08680651b62 0x6400d80cb112e 0x4c008800911de))) (q (q (w 0xc00581f88033 0x5c868401b8032 0x5e00180cb0022 0x4c00c800321a1) (w 0x7e01380c0803b 0x96001800100f9 0x153c043848d088d 0x36e46ef40278c7e)) (q (w 0x1174638800d0aae 0x1e641e380270852 0x32402181a70ea6 0x4940348f5b018e) (w 0x1fac086850b0252 0xc44988cb1016 0x19400f80250c3e 0x6c0658017003a)))) (q (q (w 0x6400980230016 0x18ac00080110012 0x35c00740098032 0x70c71382cf1f22) (w 0x19c01086d10016 0x2a4003400b81aa 0x1b4400585dd002a 0x44011800901aa)) (q (w 0x12000c0010006 0x2cfc0088001098a 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h44 h52 h53 h60 h64 h76 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724649 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3948,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,Z1811,Z2632⟩,⟨⟨Z186,(R Z4046 u120 120),Z186,Z186⟩,(R u121 Z1265 121),Z2016,(R u57 Z2922 57)⟩,⟨⟨(R u12 Z516 12),Z4141,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1503,Z2221,Z3193⟩,⟨Z883,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2385,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3987,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R Z1869 u116 116),(R u52 Z2659 52)⟩,⟨⟨Z401,Z4068,Z401,Z401⟩,Z1328,Z2050,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z1524,(R u101 Z2304 101),Z3246⟩,⟨Z929,Z1651,Z2411,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),(R u37 Z1910 37),Z2768⟩,⟨⟨(R u65 Z449 65),Z4100,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1379,(R u121 Z2109 121),(R u57 Z3010 57)⟩,⟨(R (R Z670 u69 69) u79 79),Z1545,Z2341,(R (R Z3315 u120 120) u124 124)⟩,⟨Z970,Z1730,Z2466,Z3810⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,Z1202,(R u37 Z1960 37),(R Z2829 u53 53)⟩,⟨⟨Z484,(R Z4120 u120 120),Z484,Z484⟩,(R (R Z1445 u76 76) u124 124),Z2170,(R u57 Z3117 57)⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u15 Z1569 15),Z2365,Z3417⟩,⟨(R Z1038 u116 116),Z1763,(R u52 Z2553 52),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3952,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),Z1822,(R Z2643 u116 116)⟩,⟨⟨Z284,Z4052,Z284,Z284⟩,(R u121 Z1277 121),Z2025,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z520 12),Z4147,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1510,Z2254,(R Z3205 u122 122)⟩,⟨Z901,Z1634,(R u15 Z2389 15),Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3993,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u52 Z2663 52)⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,(R Z1338 u122 122),(R Z2060 u120 120),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1530,(R u101 Z2313 101),Z3258⟩,⟨Z934,Z1656,Z2420,Z3666⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u101 Z1932 101),Z2797⟩,⟨⟨(R u12 Z460 12),Z4105,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1388,(R (R Z2138 u44 44) u170 170),(R u57 Z3014 57)⟩,⟨Z700,Z1553,Z2345,Z3319⟩,⟨Z982,Z1749,Z2474,Z3821⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4032,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1219,(R u37 Z1972 37),Z2852⟩,⟨⟨Z502,Z4125,Z502,Z502⟩,(R u21 Z1452 21),(R (R Z2192 u44 44) u171 171),(R u121 Z3138 121)⟩,⟨Z823,(R u15 Z1573 15),Z2369,Z3491⟩,⟨(R u21 Z1044 21),Z1774,Z2573,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),Z1845,(R u52 Z2648 52)⟩,⟨⟨(R Z296 u69 69),Z4056,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1309 u28 28) u154 154),Z2029,(R u121 Z2937 121)⟩,⟨⟨(R u15 Z530 15),Z4153,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1514,(R (R Z2274 u76 76) u124 124),(R Z3210 u122 122)⟩,⟨Z921,Z1639,Z2394,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3997,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R u101 Z1894 101),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨(R u1 Z421 1),Z4078,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1362 u28 28) u155 155),(R u57 Z2074 57),(R u57 Z2954 57)⟩,⟨(R Z643 u5 5),Z1537,Z2325,Z3262⟩,⟨Z945,(R u101 (R u65 Z1698 65) 101),(R Z2434 u79 79),Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1187,(R u101 Z1936 101),(R Z2802 u120 120)⟩,⟨⟨(R u12 Z470 12),(R Z4110 u120 120),(R u12 Z470 12),(R u12 Z470 12)⟩,Z1392,Z2150,(R u121 Z3038 121)⟩,⟨Z720,Z1558,Z2351,Z3325⟩,⟨Z990,Z1753,Z2484,Z3854⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4037,(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1231 u120 120),(R u101 Z1995 101),(R u52 Z2860 52)⟩,⟨⟨(R Z506 u76 76),Z4131,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u85 Z1482 85),Z2201,Z3155⟩,⟨(R u21 (R u1 Z836 1) 21),Z1586,Z2373,Z3500⟩,⟨(R u85 Z1061 85),Z1796,(R (R Z2589 u116 116) u122 122),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3983,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),(R Z1865 u116 116),(R u52 Z2654 52)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4063,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1314 u28 28) u154 154),Z2042,(R u121 Z2941 121)⟩,⟨⟨Z558,(R Z4164 u120 120),Z558,Z558⟩,Z1518,(R u37 Z2281 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z925,Z1645,(R u15 Z2400 15),Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),Z1905,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z441 65),Z4086,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1366 u28 28) u155 155),(R u121 Z2096 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z663,Z1541,Z2333,Z3300⟩,⟨Z959,Z1723,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4022,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,(R u101 Z1941 101),Z2814⟩,⟨⟨(R u12 Z474 12),Z4115,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1425,(R Z2166 u122 122),Z3105⟩,⟨(R u15 Z743 15),Z1562,Z2358,Z3352⟩,⟨Z1017,Z1757,(R (R Z2511 u33 33) u53 53),Z3899⟩⟩,⟨⟨⟨Z177,Z4041,Z177,Z177⟩,(R u57 Z1242 57),(R u101 Z1999 101),(R u57 Z2917 57)⟩,⟨⟨(R Z511 u76 76),Z4136,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u85 Z1493 85),Z2217,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1600 u79 79),Z2379,Z3517⟩,⟨(R u85 Z1068 85),Z1800,Z2594,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3949,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1077 21),Z1813,Z2639⟩,⟨⟨(R Z188 u76 76),Z4048,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 Z1268 121),Z2019,(R u57 Z2924 57)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4143,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z1504,Z2222,Z3198⟩,⟨Z894,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u15 Z2386 15),Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3988,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R Z1870 u116 116),(R u52 Z2660 52)⟩,⟨⟨Z403,Z4069,Z403,Z403⟩,Z1331,Z2052,(R u60 (R u57 Z2947 57) 60)⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z1525,(R u101 Z2307 101),Z3247⟩,⟨Z930,Z1653,Z2413,Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4008,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R u37 Z1911 37),Z2770⟩,⟨⟨(R u65 Z450 65),Z4102,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1381,Z2112,(R u57 Z3011 57)⟩,⟨Z671,Z1546,Z2342,(R (R Z3316 u120 120) u124 124)⟩,⟨Z971,Z1732,Z2468,Z3816⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4027,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1205,(R u37 Z1961 37),Z2849⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,(R (R Z1446 u76 76) u124 124),Z2187,(R u57 Z3118 57)⟩,⟨Z817,(R u15 Z1570 15),Z2366,Z3449⟩,⟨(R Z1039 u116 116),Z1765,(R u52 Z2557 52),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3953,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),Z1825,(R Z2644 u116 116)⟩,⟨⟨Z287,Z4053,Z287,Z287⟩,(R u121 Z1280 121),Z2026,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R u12 Z521 12),Z4149,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1511,Z2260,(R Z3206 u122 122)⟩,⟨Z903,Z1635,Z2390,Z3601⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3994,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1140 21),(R u101 Z1889 101),(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨(R u1 Z408 1),Z4074,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1339 u122 122),Z2064,(R u57 Z2951 57)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1532,(R u101 Z2316 101),Z3259⟩,⟨Z936,Z1657,Z2425,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4014,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u101 Z1933 101),Z2798⟩,⟨⟨(R u12 Z462 12),Z4106,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1389,(R (R Z2140 u44 44) u170 170),(R u57 Z3015 57)⟩,⟨Z710,Z1554,Z2346,Z3321⟩,⟨Z983,Z1750,Z2478,Z3823⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4033,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1220,(R u101 Z1985 101),(R Z2853 u120 120)⟩,⟨⟨Z503,Z4126,Z503,Z503⟩,(R u85 Z1475 85),(R (R Z2193 u44 44) u171 171),(R u121 Z3143 121)⟩,⟨(R (R Z824 u76 76) u79 79),Z1580,Z2370,Z3495⟩,⟨(R u21 Z1046 21),Z1782,Z2574,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),Z1846,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R Z323 u5 5),Z4057,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1310 u28 28) u154 154),Z2031,(R u121 Z2938 121)⟩,⟨⟨(R u15 Z531 15),(R Z4155 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1515,(R (R Z2275 u76 76) u124 124),Z3211⟩,⟨Z922,Z1640,(R u15 Z2395 15),Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3998,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1363 u28 28) u155 155),(R u57 Z2076 57),(R u57 Z2955 57)⟩,⟨Z650,Z1538,Z2329,Z3263⟩,⟨Z953,(R u101 (R u65 Z1703 65) 101),Z2435,Z3694⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1190,(R u101 Z1937 101),(R Z2803 u120 120)⟩,⟨⟨(R u12 Z471 12),Z4112,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1393,Z2152,(R u121 Z3039 121)⟩,⟨Z722,(R u15 Z1559 15),Z2353,Z3327⟩,⟨(R u52 Z993 52),Z1754,Z2485,Z3866⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4038,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1232 u120 120),(R u101 Z1996 101),Z2862⟩,⟨⟨(R Z507 u76 76),Z4132,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u85 Z1487 85),Z2203,Z3158⟩,⟨(R u21 (R u1 Z842 1) 21),Z1588,Z2374,Z3501⟩,⟨(R u85 Z1062 85),Z1797,(R (R Z2591 u116 116) u122 122),Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3984,Z35,Z35⟩,(R u85 Z1111 85),Z1866,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,Z1322,Z2044,(R u121 Z2942 121)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4167,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1519,(R u37 Z2284 37),(R (R Z3235 u64 64) u191 191)⟩,⟨Z926,Z1646,(R u15 Z2401 15),Z3644⟩⟩,⟨⟨⟨Z87,Z4002,Z87,Z87⟩,(R u85 Z1157 85),(R u37 Z1906 37),Z2753⟩,⟨⟨(R u65 Z443 65),Z4088,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1372,(R u121 Z2100 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z665 u69 69) u79 79),Z1542,Z2335,Z3306⟩,⟨Z967,Z1726,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,Z1957,Z2815⟩,⟨⟨(R u12 Z475 12),Z4116,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1431,(R Z2167 u122 122),(R u57 Z3106 57)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u15 Z1563 15),Z2359,Z3357⟩,⟨Z1029,Z1758,(R u121 Z2516 121),Z3900⟩⟩,⟨⟨⟨Z179,Z4042,Z179,Z179⟩,(R u57 Z1245 57),(R u101 Z2000 101),(R u57 Z2918 57)⟩,⟨⟨Z512,(R Z4137 u120 120),Z512,Z512⟩,Z1496,Z2218,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1603 u79 79),Z2380,Z3519⟩,⟨(R u85 Z1069 85),Z1801,(R u52 Z2600 52),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3950,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u21 Z1078 21),Z1814,(R Z2641 u116 116)⟩,⟨⟨(R Z189 u76 76),Z4049,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 Z1271 121),Z2020,(R u57 Z2925 57)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4144 u120 120),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z1506,Z2250,Z3199⟩,⟨Z897,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2387,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u37 Z1875 37),(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨Z404,Z4070,Z404,Z404⟩,(R Z1336 u122 122),Z2055,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1527,(R u101 Z2310 101),Z3252⟩,⟨Z931,Z1654,Z2414,Z3663⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4009 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1168 85),(R u37 Z1913 37),(R Z2776 u53 53)⟩,⟨⟨Z455,Z4103,Z455,Z455⟩,Z1384,Z2117,(R u57 Z3012 57)⟩,⟨(R (R Z694 u16 16) u142 142),Z1547,Z2343,Z3317⟩,⟨Z972,(R Z1735 u33 33),Z2471,Z3817⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4029,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1213,(R u37 Z1969 37),Z2850⟩,⟨⟨Z492,Z4123,Z492,Z492⟩,Z1447,Z2188,(R u121 Z3132 121)⟩,⟨Z818,Z1571,Z2367,Z3488⟩,⟨(R Z1040 u116 116),Z1770,Z2560,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u52 Z1828 52),(R Z2645 u116 116)⟩,⟨⟨Z288,Z4054,Z288,Z288⟩,Z1282,Z2027,(R u121 Z2935 121)⟩,⟨⟨(R u12 Z522 12),(R Z4150 u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1512,(R (R Z2272 u76 76) u124 124),(R Z3207 u122 122)⟩,⟨Z906,Z1636,(R u15 Z2391 15),Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3995,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1141 21),(R u101 Z1890 101),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨(R u1 Z414 1),(R Z4075 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1340 u122 122),(R u57 Z2067 57),(R u57 Z2952 57)⟩,⟨Z618,Z1533,(R u101 Z2317 101),Z3260⟩,⟨Z941,Z1658,(R Z2430 u79 79),Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4015,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1180,(R u101 Z1934 101),Z2799⟩,⟨⟨(R u12 Z463 12),Z4107,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1390,(R (R Z2141 u44 44) u170 170),(R u121 Z3036 121)⟩,⟨Z718,(R u15 Z1556 15),Z2348,Z3322⟩,⟨Z985,Z1751,Z2482,Z3824⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4034,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1222,(R u101 Z1986 101),(R Z2855 u120 120)⟩,⟨⟨Z504,Z4128,Z504,Z504⟩,(R u85 Z1478 85),(R (R Z2194 u44 44) u171 171),(R u121 Z3144 121)⟩,⟨(R (R Z825 u76 76) u79 79),Z1583,Z2371,Z3496⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z1785,Z2586,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1107 85),Z1848,(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4058,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R (R Z1311 u28 28) u154 154),Z2033,(R u121 Z2939 121)⟩,⟨⟨Z532,Z4161,Z532,Z532⟩,Z1516,Z2276,(R (R Z3232 u64 64) u191 191)⟩,⟨Z923,Z1641,(R u15 Z2398 15),Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3999,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1145 21),(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z437 65),Z4082,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1364 u28 28) u155 155),(R u57 Z2080 57),(R u57 Z2956 57)⟩,⟨Z651,Z1539,Z2330,Z3293⟩,⟨Z954,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4019,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1191,(R u101 Z1938 101),Z2806⟩,⟨⟨(R u12 Z472 12),Z4113,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1421,Z2161,(R u121 Z3040 121)⟩,⟨Z723,Z1560,Z2354,Z3328⟩,⟨Z995,Z1755,Z2486,Z3868⟩⟩,⟨⟨⟨Z164,Z4039,Z164,Z164⟩,Z1235,(R u101 Z1997 101),(R u52 Z2871 52)⟩,⟨⟨(R Z508 u76 76),Z4133,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u85 Z1488 85),Z2205,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1592,Z2375,Z3505⟩,⟨(R u85 Z1065 85),Z1798,(R Z2592 u122 122),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3985,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),(R Z1867 u116 116),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z372,Z4066,Z372,Z372⟩,Z1325,Z2046,(R u121 Z2943 121)⟩,⟨(R (R Z560 u76 76) u79 79),Z1520,(R u37 Z2287 37),(R (R Z3236 u64 64) u191 191)⟩,⟨Z927,Z1647,(R u15 Z2402 15),Z3645⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,(R u85 Z1158 85),(R u37 Z1907 37),Z2764⟩,⟨⟨(R u65 Z446 65),Z4090,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1373,(R u121 Z2102 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z666 u69 69) u79 79),Z1543,Z2339,(R (R Z3311 u120 120) u124 124)⟩,⟨Z968,Z1727,Z2463,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4024,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1199,Z1958,Z2823⟩,⟨⟨Z478,Z4117,Z478,Z478⟩,(R (R Z1443 u76 76) u124 124),(R Z2168 u122 122),(R u57 Z3111 57)⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u15 Z1565 15),Z2361,Z3385⟩,⟨Z1036,Z1760,Z2537,Z3901⟩⟩,⟨⟨⟨Z180,Z4043,Z180,Z180⟩,(R u57 Z1248 57),Z2009,(R u57 Z2919 57)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4139,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z1500,Z2219,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1605 u79 79),Z2382,Z3521⟩,⟨(R u85 Z1073 85),Z1808,(R u52 Z2601 52),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3951,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z1818,(R Z2642 u116 116)⟩,⟨⟨Z262,Z4050,Z262,Z262⟩,(R u121 Z1274 121),Z2022,(R u57 Z2927 57)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4146,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z1507,Z2251,Z3204⟩,⟨Z898,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2388,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1132 21),(R u37 Z1879 37),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z405,Z4071,Z405,Z405⟩,(R Z1337 u122 122),(R Z2058 u120 120),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1529,(R u101 Z2311 101),Z3257⟩,⟨Z932,Z1655,Z2416,Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4010 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R Z1931 u166 166),Z2796⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,Z1387,Z2135,(R u57 Z3013 57)⟩,⟨Z698,Z1550,Z2344,Z3318⟩,⟨Z980,(R Z1736 u33 33),Z2472,Z3820⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4030 u120 120),(R u12 Z150 12),(R u12 Z150 12)⟩,Z1216,(R u37 Z1970 37),Z2851⟩,⟨⟨Z495,Z4124,Z495,Z495⟩,(R u21 Z1449 21),(R (R Z2191 u44 44) u171 171),(R u121 Z3137 121)⟩,⟨Z819,(R u15 Z1572 15),Z2368,Z3489⟩,⟨(R Z1041 u116 116),Z1773,(R Z2566 u178 178),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3957 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u52 Z1834 52),Z2646⟩,⟨⟨Z291,Z4055,Z291,Z291⟩,Z1288,Z2028,(R u121 Z2936 121)⟩,⟨⟨Z528,Z4152,Z528,Z528⟩,Z1513,(R (R Z2273 u76 76) u124 124),(R Z3209 u122 122)⟩,⟨Z920,Z1638,(R u15 Z2392 15),Z3603⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3996,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),(R u101 Z1891 101),(R u52 Z2666 52)⟩,⟨⟨(R u1 Z415 1),Z4077,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1341,(R u57 Z2070 57),(R u57 Z2953 57)⟩,⟨(R u15 Z622 15),Z1536,(R u101 Z2320 101),Z3261⟩,⟨Z944,(R u101 (R u65 Z1692 65) 101),(R Z2432 u79 79),Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4016,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u101 Z1935 101),(R Z2801 u120 120)⟩,⟨⟨Z469,Z4109,Z469,Z469⟩,Z1391,(R (R Z2143 u44 44) u170 170),(R u121 Z3037 121)⟩,⟨Z719,Z1557,Z2349,Z3323⟩,⟨Z989,Z1752,Z2483,Z3825⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4035,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1225,(R u101 Z1987 101),(R Z2856 u120 120)⟩,⟨⟨Z505,(R Z4129 u120 120),Z505,Z505⟩,(R u85 Z1481 85),(R (R Z2195 u44 44) u171 171),(R u121 Z3150 121)⟩,⟨Z830,Z1584,Z2372,Z3498⟩,⟨(R u85 Z1060 85),(R Z1788 u33 33),(R (R Z2588 u116 116) u122 122),(R Z3914 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3982,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),Z1859,(R u52 Z2653 52)⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z4061 u120 120),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R (R Z1312 u28 28) u154 154),Z2034,(R u121 Z2940 121)⟩,⟨⟨Z554,(R Z4163 u120 120),Z554,Z554⟩,Z1517,(R u37 Z2278 37),(R (R Z3233 u64 64) u191 191)⟩,⟨Z924,Z1644,Z2399,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1154 u151 151),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z440 65),Z4084,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1365 u28 28) u155 155),(R u121 Z2093 121),Z2999⟩,⟨Z654,Z1540,Z2332,Z3294⟩,⟨Z956,Z1712,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3746⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1193,(R u101 Z1939 101),Z2811⟩,⟨⟨(R u12 Z473 12),Z4114,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1422,(R Z2164 u122 122),(R u121 Z3041 121)⟩,⟨(R u15 Z736 15),(R u15 Z1561 15),Z2356,Z3351⟩,⟨Z1016,Z1756,Z2487,Z3896⟩⟩,⟨⟨⟨Z174,Z4040,Z174,Z174⟩,(R u57 Z1239 57),(R u101 Z1998 101),(R u57 Z2915 57)⟩,⟨⟨(R Z509 u76 76),Z4134,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u85 Z1490 85),Z2211,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1597,Z2377,Z3506⟩,⟨(R u85 Z1066 85),Z1799,(R (R Z2593 u116 116) u122 122),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,(R Z1868 u116 116),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z400,Z4067,Z400,Z400⟩,Z1326,Z2048,(R u121 Z2944 121)⟩,⟨(R u12 Z567 12),Z1521,(R Z2299 u173 173),Z3245⟩,⟨Z928,Z1650,Z2409,Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4004,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),(R u37 Z1908 37),Z2767⟩,⟨⟨(R u65 Z447 65),(R Z4096 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1375,(R u121 Z2106 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z668 u69 69) u79 79),Z1544,Z2340,(R (R Z3312 u120 120) u124 124)⟩,⟨Z969,Z1729,Z2465,Z3774⟩⟩,⟨⟨⟨Z139,Z4025,Z139,Z139⟩,Z1200,(R u37 Z1959 37),Z2824⟩,⟨⟨Z479,Z4119,Z479,Z479⟩,(R (R Z1444 u76 76) u124 124),(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1566,Z2362,Z3390⟩,⟨(R Z1037 u116 116),Z1761,Z2541,Z3902⟩⟩,⟨⟨⟨Z183,Z4045,Z183,Z183⟩,(R u57 Z1251 57),Z2011,(R u57 Z2921 57)⟩,⟨⟨(R u12 Z515 12),Z4140,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1501,Z2220,Z3192⟩,⟨(R u85 (R u65 Z875 65) 85),Z1606,Z2383,Z3522⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1810,(R u52 Z2604 52),Z3946⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
