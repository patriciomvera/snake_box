import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2600429 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 188022797295686) (lf 1884355) (lf 9518817198302440767492)) (node (lf 972865490711117960) (lf 1941739) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106114751783081) (lf 141304358904001) (lf 106114751783081) (lf 106114751783081)) (node (lf 140200551833775) (lf 2064414) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 11208302727) (lf 14698569883) (lf 139652339056726) (lf 11208302727)) (node (lf 319523) (lf 140203907735759) (lf 319523) (lf 319523)) (node (lf 103366241173668) (lf 3506487) (lf 103366241173668) (lf 103366241173668)) (node (lf 1630279) (lf 1966243) (lf 1630279) (lf 1630279))) (node (node (lf 14161207443) (lf 69825498701911) (lf 14161207443) (lf 14161207443)) (node (lf 96218610196615) (lf 2056371) (lf 96218610196615) (lf 96218610196615)) (node (lf 12685107355) (lf 3285391) (lf 12685107355) (lf 12685107355)) (node (lf 15906513101) (lf 2064552) (lf 15906513101) (lf 15906513101))) (node (node (lf 47830433718279) (lf 1585320401323032608) (lf 47830433718279) (lf 47830433718279)) (node (lf 1433773) (lf 1139548160517701820) (lf 1433773) (lf 1433773)) (node (lf 139100905971885) (lf 139648178307096) (lf 139100905971885) (lf 139100905971885)) (node (lf 132506252353681) (lf 117659958689846) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 1597573) (lf 119311441649815) (lf 2064579) (lf 1597573)) (node (lf 8117414157133615939732) (lf 16980517101) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 132503030833321) (lf 1157564758318907584) (lf 132503030833321) (lf 132503030833321)) (node (lf 1441187618913386528) (lf 1474595) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 13356032135) (lf 53332555702301) (lf 1884267) (lf 13356032135)) (node (lf 1859747) (lf 140203773452463) (lf 1859747) (lf 1859747)) (node (lf 103366241058964) (lf 3244363) (lf 103366241058964) (lf 103366241058964)) (node (lf 963883583311200390) (lf 1474728) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 15944596496389) (lf 69825364418591) (lf 15944596496389) (lf 15944596496389)) (node (lf 127004935774343) (lf 17114833147) (lf 127004935774343) (lf 127004935774343)) (node (lf 1548349) (lf 3441023) (lf 1548349) (lf 1548349)) (node (lf 5436465223) (lf 1474627) (lf 5436465223) (lf 5436465223))) (node (node (lf 100615582834823) (lf 1892579) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685025453) (lf 210015244632126) (lf 12685025453) (lf 12685025453)) (node (lf 9298023808194401632412) (lf 123155772080156) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 14295916691) (lf 139650191573046) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 1597587) (lf 999917878962077846) (lf 1884372) (lf 1597587)) (node (lf 35736342749209) (lf 139104396091565) (lf 35736342749209) (lf 35736342749209)) (node (lf 12282405043) (lf 3547567) (lf 12282405043) (lf 12282405043)) (node (lf 1614019) (lf 1597603) (lf 1614019) (lf 1614019))) (node (node (lf 92919001391241) (lf 139103053766869) (lf 1966187) (lf 92919001391241)) (node (lf 12148088997) (lf 141303419363565) (lf 12148088997) (lf 12148088997)) (node (lf 105015642742935) (lf 3424599) (lf 105015642742935) (lf 105015642742935)) (node (lf 12175328519692063703106) (lf 1597608) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 117108525703317) (lf 140202833862871) (lf 117108525703317) (lf 117108525703317)) (node (lf 8486322024707295297670) (lf 17114816699) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 139100906021045) (lf 12080840728) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040730831) (lf 15033860192) (lf 16040730831) (lf 16040730831))) (node (node (lf 963870385950048390) (lf 15168209060) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1433647) (lf 1153061709118554334) (lf 1433647) (lf 1433647)) (node (lf 69823350956063) (lf 1474590) (lf 69823350956063) (lf 69823350956063)) (node (lf 117112149942421) (lf 15436611648) (lf 117112149942421) (lf 117112149942421)))) (node (node (node (lf 13221666949) (lf 123159866687640) (lf 17047388286) (lf 13221666949)) (node (lf 53330676293661) (lf 1957999) (lf 53330676293661) (lf 53330676293661)) (node (lf 12282388627) (lf 3522841) (lf 12282388627) (lf 12282388627)) (node (lf 14295867589) (lf 1884195) (lf 14295867589) (lf 14295867589))) (node (node (lf 12013707411) (lf 139103053717709) (lf 17047715966) (lf 12013707411)) (node (lf 6641602578041397330052) (lf 9445818464107209818288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 104465886920854) (lf 3375457) (lf 104465886920854) (lf 104465886920854)) (node (lf 1794255) (lf 1884328) (lf 1794255) (lf 1794255))) (node (node (lf 117110136348821) (lf 1008928926708973774) (lf 117110136348821) (lf 117110136348821)) (node (lf 792726454291169416) (lf 139104127525053) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 139101174472885) (lf 123155503644696) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510223439) (lf 2064564) (lf 6510223439) (lf 6510223439))) (node (node (lf 88520954929289) (lf 130857387704518) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819226791) (lf 141304359002353) (lf 12819226791) (lf 12819226791)) (node (lf 106115691372719) (lf 14362001438) (lf 106115691372719) (lf 106115691372719)) (node (lf 972894631594852500) (lf 1736899) (lf 972894631594852500) (lf 972894631594852500))))) (node (node (node (node (lf 1106053) (lf 188022797295638) (lf 1966147) (lf 1106053)) (node (lf 102265051635858) (lf 1958123) (lf 102265051635858) (lf 102265051635858)) (node (lf 132503030849705) (lf 141304224686305) (lf 132503030849705) (lf 132503030849705)) (node (lf 1144019871287689390) (lf 17046683678) (lf 1144019871287689390) (lf 1144019871287689390))) (node (node (lf 13355786375) (lf 9224371956933029675162) (lf 15436873824) (lf 13355786375)) (node (lf 1351843) (lf 140203907735727) (lf 1351843) (lf 1351843)) (node (lf 103366241173652) (lf 3375425) (lf 103366241173652) (lf 103366241173652)) (node (lf 127008023109831) (lf 2064419) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 14161240211) (lf 53332690001951) (lf 14161240211) (lf 14161240211)) (node (lf 127005338443943) (lf 1859763) (lf 127005338443943) (lf 127005338443943)) (node (lf 16845873339) (lf 3449251) (lf 16845873339) (lf 16845873339)) (node (lf 14832738501) (lf 17047027838) (lf 14832738501) (lf 14832738501))) (node (node (lf 47832447000599) (lf 9445746397716005191888) (lf 47832447000599) (lf 47832447000599)) (node (lf 1532079) (lf 1153060608667254972) (lf 1532079) (lf 1532079)) (node (lf 139100905971869) (lf 10469228572) (lf 139100905971869) (lf 139100905971869)) (node (lf 1080978823360118928) (lf 15436529718) (lf 1080978823360118928) (lf 1080978823360118928)))) (node (node (node (lf 1335431) (lf 999917878962176198) (lf 17047249022) (lf 1335431)) (node (lf 8117414157133615890572) (lf 16175177933) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 132504104607917) (lf 3227907) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115557105825) (lf 1474723) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 1677795335) (lf 1567303803656044572) (lf 1966310) (lf 1677795335)) (node (lf 99517413531813) (lf 131407143362735) (lf 99517413531813) (lf 99517413531813)) (node (lf 170428463505446) (lf 3260747) (lf 170428463505446) (lf 170428463505446)) (node (lf 663623) (lf 12215189558) (lf 663623) (lf 663623))) (node (node (lf 99516071190675) (lf 123710025195735) (lf 99516071190675) (lf 99516071190675)) (node (lf 127005875364007) (lf 16980599003) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115557187765) (lf 85772107743256) (lf 106115557187765) (lf 106115557187765)) (node (lf 7449747535) (lf 1597620) (lf 7449747535) (lf 7449747535))) (node (node (lf 118207768879239) (lf 15906414757) (lf 118207768879239) (lf 118207768879239)) (node (lf 15906250925) (lf 210015244501054) (lf 15906250925) (lf 15906250925)) (node (lf 1564735) (lf 15436316700) (lf 1564735) (lf 1564735)) (node (lf 14698602707) (lf 13087801408) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 873787397950718084) (lf 123709622509781) (lf 1925332) (lf 873787397950718084)) (node (lf 53328528793625) (lf 16980484301) (lf 53328528793625) (lf 53328528793625)) (node (lf 12550840499) (lf 3383707) (lf 12550840499) (lf 12550840499)) (node (lf 1630403) (lf 1736867) (lf 1630403) (lf 1630403))) (node (node (lf 918828891648401540) (lf 123709890928845) (lf 2064619) (lf 918828891648401540)) (node (lf 11342749829) (lf 132507192107185) (lf 11342749829) (lf 11342749829)) (node (lf 104465887019174) (lf 3490135) (lf 104465887019174) (lf 104465887019174)) (node (lf 1679555) (lf 1736872) (lf 1679555) (lf 1679555))) (node (node (lf 99516071190661) (lf 140202833862863) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318121824421) (lf 16846119099) (lf 97318121824421) (lf 97318121824421)) (node (lf 139100906021021) (lf 105563317338136) (lf 139100906021021) (lf 139100906021021)) (node (lf 14966972615) (lf 1884340) (lf 14966972615) (lf 14966972615))) (node (node (lf 1261025489527685140) (lf 129757540286628) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11879702695) (lf 1153061709118554302) (lf 11879702695) (lf 11879702695)) (node (lf 69823216672799) (lf 12214255646) (lf 69823216672799) (lf 69823216672799)) (node (lf 121510330671253) (lf 16107700288) (lf 121510330671253) (lf 121510330671253)))) (node (node (node (lf 13221798021) (lf 14967087323) (lf 15436791894) (lf 13221798021)) (node (lf 53330676293657) (lf 140203907735783) (lf 53330676293657) (lf 53330676293657)) (node (lf 12550824083) (lf 3309863) (lf 12550824083) (lf 12550824083)) (node (lf 13758931077) (lf 1884323) (lf 13758931077) (lf 13758931077))) (node (node (lf 14161191059) (lf 139103053717661) (lf 14161191059) (lf 14161191059)) (node (lf 1368103) (lf 1153054011731607728) (lf 1368103) (lf 1368103)) (node (lf 855784546461073558) (lf 3490145) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794243) (lf 1376363) (lf 1794243) (lf 1794243))) (node (node (lf 117110136283269) (lf 1843297) (lf 117110136283269) (lf 117110136283269)) (node (lf 92919873962120) (lf 1153060609606910172) (lf 92919873962120) (lf 92919873962120)) (node (lf 139101174472877) (lf 15436283928) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510223437) (lf 17047126142) (lf 6510223437) (lf 6510223437))) (node (node (lf 119307280507017) (lf 130857387704486) (lf 119307280507017) (lf 119307280507017)) (node (lf 16040452263) (lf 141304359002337) (lf 16040452263) (lf 16040452263)) (node (lf 140200686117047) (lf 15033171998) (lf 140200686117047) (lf 140200686117047)) (node (lf 990909030104334484) (lf 14362894422) (lf 990909030104334484) (lf 990909030104334484))))) (node (node (node (node (lf 1204357) (lf 188022327394326) (lf 1966275) (lf 1204357)) (node (lf 88521223397525) (lf 1925347) (lf 88521223397525) (lf 88521223397525)) (node (lf 132504104607919) (lf 141304224686273) (lf 132504104607919) (lf 132504104607919)) (node (lf 1581121) (lf 1376291) (lf 1581121) (lf 1581121))) (node (node (lf 11208417415) (lf 1810525) (lf 16913268832) (lf 11208417415)) (node (lf 1368227) (lf 132507191861423) (lf 1368227) (lf 1368227)) (node (lf 99517749035156) (lf 3440961) (lf 99517749035156) (lf 99517749035156)) (node (lf 127007486173319) (lf 2064547) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 1220629) (lf 69825498701903) (lf 1220629) (lf 1220629)) (node (lf 100616656707719) (lf 1728691) (lf 100616656707719) (lf 100616656707719)) (node (lf 16845889723) (lf 3359103) (lf 16845889723) (lf 16845889723)) (node (lf 15906480325) (lf 12215287862) (lf 15906480325) (lf 15906480325))) (node (node (lf 47832447049751) (lf 9445746397716005191840) (lf 47832447049751) (lf 47832447049751)) (node (lf 1053944579064430754) (lf 2089087) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 139100905906333) (lf 11275567132) (lf 139100905906333) (lf 139100905906333)) (node (lf 14430150867) (lf 16107618358) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 1597575) (lf 999917878962176150) (lf 14363033686) (lf 1597575)) (node (lf 1318945) (lf 16175177901) (lf 1318945) (lf 1318945)) (node (lf 106114751733905) (lf 3252619) (lf 106114751733905) (lf 106114751733905)) (node (lf 1153027620231151792) (lf 12215148598) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 92919001325703) (lf 123709890978005) (lf 2064614) (lf 92919001325703)) (node (lf 11611218085) (lf 140203773255855) (lf 11611218085) (lf 11611218085)) (node (lf 170428463505430) (lf 3293515) (lf 170428463505430) (lf 170428463505430)) (node (lf 581641) (lf 12886278208) (lf 581641) (lf 581641))) (node (node (lf 117108257235091) (lf 140202833862875) (lf 117108257235091) (lf 117108257235091)) (node (lf 127005875298439) (lf 16980598971) (lf 127005875298439) (lf 127005875298439)) (node (lf 139101174472891) (lf 10200793112) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449731143) (lf 1736884) (lf 7449731143) (lf 7449731143))) (node (node (lf 118209782145171) (lf 15839543492) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992677) (lf 1720444884026638398) (lf 12684992677) (lf 12684992677)) (node (lf 35738356211743) (lf 16107405340) (lf 35738356211743) (lf 35738356211743)) (node (lf 14430134419) (lf 14228652096) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 10000343173) (lf 119311441764505) (lf 1966292) (lf 10000343173)) (node (lf 53330676293663) (lf 16980484269) (lf 53330676293663) (lf 53330676293663)) (node (lf 12148170899) (lf 3375385) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 14362632278) (lf 1728707) (lf 1728707))) (node (node (lf 10134659219) (lf 139103322218709) (lf 2064624) (lf 10134659219)) (node (lf 12148121765) (lf 1153054011731837136) (lf 12148121765) (lf 12148121765)) (node (lf 104465887019158) (lf 3277149) (lf 104465887019158) (lf 104465887019158)) (node (lf 1794253) (lf 14362673238) (lf 1794253) (lf 1794253))) (node (node (lf 117108257235077) (lf 140202699612375) (lf 117108257235077) (lf 117108257235077)) (node (lf 792726454291169416) (lf 139105067180221) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115557138605) (lf 14228324376) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040714439) (lf 1925300) (lf 16040714439) (lf 16040714439))) (node (node (lf 1261025489527685128) (lf 15839297700) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819243183) (lf 1153061709118423230) (lf 12819243183) (lf 12819243183)) (node (lf 106115691405495) (lf 12885426206) (lf 106115691405495) (lf 106115691405495)) (node (lf 990910679573217476) (lf 16913006656) (lf 990910679573217476) (lf 990910679573217476)))) (node (node (node (lf 2617434119) (lf 16846135515) (lf 16107880534) (lf 2617434119)) (node (lf 123705863938201) (lf 132507192058063) (lf 123705863938201) (lf 123705863938201)) (node (lf 103915996995749) (lf 3359031) (lf 103915996995749) (lf 103915996995749)) (node (lf 14295801989) (lf 1925283) (lf 14295801989) (lf 14295801989))) (node (node (lf 10403111059) (lf 9298167940976811278492) (lf 10403111059) (lf 10403111059)) (node (lf 1324083581831888902) (lf 2056419) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 12819341499) (lf 3514795) (lf 12819341499) (lf 12819341499)) (node (lf 1925339) (lf 1925288) (lf 1925339) (lf 1925339))) (node (node (lf 30238650343447) (lf 1585320401457348640) (lf 30238650343447) (lf 30238650343447)) (node (lf 96768366002312) (lf 1153060609606910140) (lf 96768366002312) (lf 96768366002312)) (node (lf 139101174472861) (lf 16107372568) (lf 139101174472861) (lf 139101174472861)) (node (lf 132506252353743) (lf 105565330604086) (lf 132506252353743) (lf 132506252353743))) (node (node (lf 720660063086346376) (lf 127008761233574) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16040583343) (lf 141304359002305) (lf 16040583343) (lf 16040583343)) (node (lf 140200686117039) (lf 1884190) (lf 140200686117039) (lf 140200686117039)) (node (lf 990910679573102740) (lf 15033983072) (lf 990910679573102740) (lf 990910679573102740))))) (node (node (node (node (lf 1335429) (lf 1540282755446259734) (lf 2064451) (lf 1335429)) (node (lf 103914654638235) (lf 2056427) (lf 103914654638235) (lf 103914654638235)) (node (lf 106114751766697) (lf 141304224555201) (lf 106114751766697) (lf 106114751766697)) (node (lf 1441187619047702560) (lf 1376419) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 13355901063) (lf 53332555816989) (lf 139653010145376) (lf 13355901063)) (node (lf 1466531) (lf 140203773452495) (lf 1466531) (lf 1466531)) (node (lf 846776247694688404) (lf 3506497) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 127008023044231) (lf 17046986878) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 15944596496403) (lf 69825498701855) (lf 15944596496403) (lf 15944596496403)) (node (lf 127005875314855) (lf 137454121795762) (lf 127005875314855) (lf 127005875314855)) (node (lf 9224227824150620029082) (lf 3383707) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906611405) (lf 12886376512) (lf 15906611405) (lf 15906611405))) (node (node (lf 100615582834835) (lf 9445746396616225063072) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686309) (lf 210015244632158) (lf 11879686309) (lf 11879686309)) (node (lf 7084401006900703232156) (lf 12080873500) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14698586323) (lf 16912924726) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 1335443) (lf 972895731106496662) (lf 15034122336) (lf 1335443)) (node (lf 53328528793629) (lf 139104396091597) (lf 53328528793629) (lf 53328528793629)) (node (lf 132504104607913) (lf 3449251) (lf 132504104607913) (lf 132504104607913)) (node (lf 1153027620096835744) (lf 12886237248) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 92919001325701) (lf 139103322218715) (lf 17047535742) (lf 92919001325701)) (node (lf 99517145063557) (lf 9372026984762365821102) (lf 99517145063557) (lf 99517145063557)) (node (lf 1396149973036613654) (lf 3359063) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 663561) (lf 1376323) (lf 663561) (lf 663561))) (node (node (lf 117110136283283) (lf 123710025162959) (lf 117110136283283) (lf 117110136283283)) (node (lf 8486285992611741450374) (lf 17114816731) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 103916399665309) (lf 11275534360) (lf 103916399665309) (lf 103916399665309)) (node (lf 14966989007) (lf 14362771542) (lf 14966989007) (lf 14966989007))) (node (node (lf 118209782145159) (lf 15839543460) (lf 118209782145159) (lf 118209782145159)) (node (lf 15906349229) (lf 140204578824383) (lf 15906349229) (lf 15906349229)) (node (lf 69823350956087) (lf 1376286) (lf 69823350956087) (lf 69823350956087)) (node (lf 8043744303020015894674) (lf 123158187999296) (lf 8043744303020015894674) (lf 8043744303020015894674)))) (node (node (node (lf 11074183301) (lf 123709622493337) (lf 2064596) (lf 11074183301)) (node (lf 35736342732825) (lf 9298240007368015970476) (lf 35736342732825) (lf 35736342732825)) (node (lf 12550856883) (lf 3424537) (lf 12550856883) (lf 12550856883)) (node (lf 1859779) (lf 15033720928) (lf 1859779) (lf 1859779))) (node (node (lf 10403094675) (lf 139103322218701) (lf 17047617662) (lf 10403094675)) (node (lf 12148056197) (lf 1153054011731837104) (lf 12148056197) (lf 12148056197)) (node (lf 100617260679318) (lf 3318163) (lf 100617260679318) (lf 100617260679318)) (node (lf 1695939) (lf 15033761888) (lf 1695939) (lf 1695939))) (node (node (lf 117110136316053) (lf 140202699579599) (lf 117110136316053) (lf 117110136316053)) (node (lf 96768366002340) (lf 141304224522429) (lf 96768366002340) (lf 96768366002340)) (node (lf 106115557138589) (lf 117657945423896) (lf 106115557138589) (lf 106115557138589)) (node (lf 1712209) (lf 1966260) (lf 1712209) (lf 1712209))) (node (node (lf 1261025489527668744) (lf 131407143297191) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16040468655) (lf 1153061708313116862) (lf 16040468655) (lf 16040468655)) (node (lf 140200686117051) (lf 1736734) (lf 140200686117051) (lf 140200686117051)) (node (lf 990910679573217428) (lf 139650862661696) (lf 990910679573217428) (lf 990910679573217428)))) (node (node (node (lf 10134560903) (lf 16846151899) (lf 16913186902) (lf 10134560903)) (node (lf 123708011454617) (lf 132507192058031) (lf 123708011454617) (lf 123708011454617)) (node (lf 103915996881045) (lf 3424567) (lf 103915996881045) (lf 103915996881045)) (node (lf 954875284410613892) (lf 1966115) (lf 954875284410613892) (lf 954875284410613892))) (node (node (lf 12013723795) (lf 69825498701915) (lf 12013723795) (lf 12013723795)) (node (lf 100617059377319) (lf 2056403) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685107379) (lf 3539297) (lf 12685107379) (lf 12685107379)) (node (lf 1053962173398220994) (lf 1966248) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 47830836387863) (lf 1585320401457250336) (lf 47830836387863) (lf 47830836387863)) (node (lf 96768365985928) (lf 1153060609606779068) (lf 96768365985928) (lf 96768365985928)) (node (lf 103915996946589) (lf 16912678936) (lf 103915996946589) (lf 103915996946589)) (node (lf 132506252353741) (lf 14228570166) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 972861642219094152) (lf 130857387475110) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1450033) (lf 141304358904033) (lf 1450033) (lf 1450033)) (node (lf 140200551866551) (lf 1966110) (lf 140200551866551) (lf 140200551866551)) (node (lf 1761367) (lf 1884227) (lf 1761367) (lf 1761367))))))
set_option maxRecDepth 65536 in
private def p2600429 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbaa21dc1110269 0x5f4072443d82e6 0xd1c197417782ee 0xc761a3831c887f) (w 0x110e0968441862a 0x9ea21ec2470879 0x2c409344458586 0xbc2223c2c503e2)) (q (w 0xa2416d4449857e 0x20a226c2cb0897 0xc5201bc085006e 0x21603a8203087e) (w 0xcc4187834905d5 0x113e032812c861f 0xd12228c2c905b5 0xc3c1014453868e))) (q (q (w 0xf5c14483d888ab 0xb2417e82de88af 0x116e02b81f688b3 0x116222ec2c905bd) (w 0xd1c19c445f82b2 0x97c1a2c345068f 0xd1e1a3832e88c3 0xcea231c0c704f9)) (q (w 0x1196193833b867a 0xbaa233c2c905b9 0xbec22e446982de 0x11ae18e832288bb) (w 0xea2236c10701c9 0xb8a237c3b300ae 0x45409144718512 0x43c0c64473809e)))) (q (q (q (w 0x11de0ac82de88eb 0x4e223cc1e503ed 0x8ec0fb4139818a 0x11f6088812288f7) (w 0xf1a0bfc17f01c9 0x37a23fc3d1013e 0x29406d4481821e 0xb2c11144838146)) (q (w 0x121e11b8262890b 0x80a244c289056d 0xce4245c313065e 0x11ae2358186891b) (w 0x4aa247c19d03f1 0xb4c163449182de 0x124e04a834c85a7 0xd24198c3430661))) (q (q (w 0x125e16482f0892b 0xc7e1a48343063d 0x12660a8816101c9 0x80224dc1110249) (w 0x594072449d8482 0x2c4137415382a6 0xcce19e833282cb 0xcf615d80eb0569)) (q (w 0x3921a3c34704b9 0xc4418c449f85a2 0xc3418580008623 0x3e4079818c8003) (w 0xb4e0f582d28617 0x392186c1110241 0x46c16343198186 0xca40d8411b85a2))))) (q (q (q (q (w 0x12860a580e48653 0x53e0af814f01c9 0x9ba0afc0ed0245 0x17409744a3852a) (w 0xa1c24f412f82e6 0xc5e1a18316850f 0xd0e12083470939 0xdca179c2c905e5)) (q (w 0xcbc24e434780be 0xc4e12f83390626 0x6a2197c19d04e1 0x9041e141a98326) (w 0x4641634373876a 0x554250449f83d2 0x129605b81248943 0x129e13881c504dd))) (q (q (w 0xbaa254c1e503f1 0xada0b8c24902e2 0x4820e0c2bb0382 0x3ac16e82c101ce) (w 0x3ae127820a81cf 0x82e0ac84330941 0x10ce0138029026d 0x9ea250c1d5055d)) (q (w 0x125410144ab84d2 0x12b614482dc892b 0x482257c02304f9 0xb0c09244b18586) (w 0x12d6134827c8967 0x5fa0c1c13d0305 0x3ec099417f8302 0x10ec07c81368303)))) (q (q (q (w 0x10ec0c184b78222 0x57e0af81248307 0x5c225cc143058d 0x48a0b8c249092a) (w 0x7da0c1c1110306 0x5340724249846a 0x9a413c449582b6 0xb6c15e82728977)) (q (w 0x7be0ca81ee897b 0x3420cfc191033d 0x29406740d1814a 0xabe14182ae819f) (w 0x2e214bc281052d 0xa0c25040b98146 0x28605080bc8507 0x6c205ec16101cd))) (q (q (w 0xcb40d840e78656 0x39e1a080e68363 0x4a0d8c3370361 0x65400941b7836e) (w 0x6460c88012832b 0x4a0c9c1930025 0x6cc0094197832e 0x6ee0dd80128367)) (q (w 0x4a195c3b10025 0xfac009432d87f2 0xd062048012866f 0x4a1d8c40b0025) (w 0xfec00943eb880a 0xfee200801287f3 0x4a1fec3fd0025 0x440df40138796)))))) (q (q (q (q (q (w 0xe461c881be8023 0x6fa004c009037d 0xe741c8400d801a 0x65e0548196837f) (w 0xcb2195c3870655 0xe3c19b432d8726 0xd061d28340866f 0xfaa1c8c3a70761)) (q (w 0xe541fc439d8742 0xe6e1cd83fa872b 0x4a1d8c39707f9 0x19c0c840138716) (w 0x5b422743cb80d2 0x44c146816887d7 0x12cc094812504de 0x77c15a41698162))) (q (q (w 0x3bc16f43f98516 0x2c408a812487f7 0x10060bf813487fb 0x98a202c29b056d) (w 0x5c090440983ba 0x102e11f825c802f 0x102a227c2cd05bd 0x1640fb440b844e)) (q (w 0x17409644a18476 0xbac2298314897f 0x130617c849685d7 0x130e037806d0681) (w 0x119a262c29b0575 0x11c11544c782b2 0xca40738001066a 0x11e0f281fa8003)))) (q (q (q (w 0x91412f81cb05cd 0x72e00d819081cf 0x82a115c05b0681 0x72a105c159074a) (w 0x70c11e41cb8146 0x32c13d432983f2 0xb341704335853e 0xb2c11882de8993)) (q (w 0x1d4220812e8997 0xc7c21e412f80ba 0x110616682dc887b 0x6c2266c00d0395) (w 0x97211fc245047e 0x414072424588ca 0x5c09141058216 0x42e0f68194802f))) (q (q (w 0x7b612e834505cd 0xa3e147823908a1 0xd16144830305b5 0x12ba0fec23503f9) (w 0xbf417944658042 0x133e2598270895f 0x134614680b504dd 0x602269c26904dd)) (q (w 0x16c252418181fa 0x135e0f2820e89ab 0x812067c025019d 0x9a4163420580c6) (w 0x48c08a81ca89b3 0x5bc18744db8252 0x85c22d430f8482 0x1376058812888b7))))) (q (q (q (q (w 0xbda26fc29b05e1 0x57417144e184a6 0x139611d82e089c7 0xa54164815b05b9) (w 0x8340e9820e85bb 0xca619481f689cf 0x12fa274c09504b9 0xa2413744bf82e6)) (q (w 0x13b60cf827089d7 0x110223dc05108f5 0x9a413844418512 0x1216125848489df) (w 0x13c612682cf0445 0x13ce0e781d105ed 0xbb227ac0ef052d 0xa9415b446188c2))) (q (q (w 0x9bc05883c889ef 0xa241d783ff04d2 0xae21e4c4070806 0x85423c43ff89e6) (w 0x7ac106440380ae 0x11e61818470880f 0xb2414482f905b5 0x13ee11a81f489f3)) (q (w 0x13f611a82fb08a1 0x49227fc0c7026d 0x4da280c0b10096 0x2c424d45038222) (w 0x24008832c8a0b 0x42a209c413001a 0x42e108820d034e 0x84605881130241)))) (q (q (q (w 0x2e2236c10108d9 0x2e613680ed0036 0x124a076c26908c5 0x54c26444938136) (w 0x7ac242415381ca 0x5fc1794485845e 0x141e031812c8993 0x4f40724509863a)) (q (w 0x142e16f82db01de 0x5c2101c2410405 0x32c255405f80be 0x143614484d28957) (w 0xe7c1cc850f8162 0x2d42514385870a 0xbce14d82f28733 0xba21cfc05709b9))) (q (q (w 0x67a174c16f063e 0xe141d1431f838a 0xe8e0a58210870b 0x144613d81d50351) (w 0x18c101c30f0405 0x14560e782668a27 0xe2200dc01b033d 0xbf416e4385870a)) (q (w 0xbce17c82f285bb 0x14021c4c2310899 0x44266444d822a 0x12b415e826e899b) (w 0x13c1fe45018512 0x6e0e1801a8a2f 0xb8a28cc2c9058d 0x20228dc29102c2))))))) (q (q (q (q (q (q (w 0xcba040c217013e 0x15c057809f8966 0x64411e81fa815f 0x10820d9c1b30376) (w 0xe0a0ddc2470486 0x6ee0dd83790482 0x9406a81010415 0x49405382c50366)) (q (w 0x15c03d844d0162 0x960ab8159015e 0x62c06a80c10415 0xb140d9802d00fa) (w 0x11340588125014e 0x55c0ac80af00ae 0x9602b84dd004a 0x11b407280c101a9))) (q (q (w 0xca40d981bd005a 0x49405382c5022a 0x5640a581570162 0x2bc02b839f02aa) (w 0x14541324025804a 0x61c2800080f7 0x2be13480c704f5 0x9fc080c0a50631)) (q (w 0x55e0d3827c8297 0x8c0d4418b8192 0x4cc06781348367 0x4d60d08278819f) (w 0x6f6120830f040d 0x596142828102c9 0xef2103c46b0a0d 0x9140c4416582ca)))) (q (q (q (w 0x8f601381a88313 0xb9a0b2c16507a9 0x9f20e6c201039a 0xa6c25d4201819a) (w 0x9ce16c8272848b 0x9a4140c29b04f5 0xb1615e826c850b 0x115c187c26904d9)) (q (w 0x5940bb431987a6 0x3960b280e482ef 0x5fa0a7c165029d 0x59424a417f82ca) (w 0xde60b284988653 0x221c1c1650801 0x594006400982ca 0x460b28010801b))) (q (q (w 0x142a082c1650209 0x594264438582ca 0xef60b2846c873f 0x13320a9c16502a5) (w 0x5940a543d582ca 0x4060b281008297 0x133a0b2c0090025 0x340b244018162)) (q (w 0xa3413741658022 0x28c0924421815a 0x44195446b814e 0x58c26e446d8012) (w 0x1266058830c892b 0x4e2264c0b109dd 0x424072406980d2 0x46427f41098206))))) (q (q (q (q (w 0x11b6006846c8273 0x13fa0bac17501c9 0xb0c23144cd8222 0x51c07244cf89fe) (w 0x5d60bc8174828f 0x5e61eb8457056d 0x2ba283c0c901b5 0xb12285c0ed0506)) (q (w 0x9f2162c44b0512 0x6cc06e45118a22 0x2b605684a28367 0xae228ac29f04f5) (w 0xde416c8103054a 0x128e25180e48a3b 0x5c20cfc1c3033d 0x12c4251417180ca))) (q (q (w 0x37c07983790422 0xb41a041c381b6 0xc7c1374211805e 0x70a28fc2710947) (w 0xc7a0e1c0b10906 0xc7e138826f0032 0x4a408980ab01c9 0xde2055c14f0246)) (q (w 0xb40cb414f896e 0x11340e184eb005e 0x12c418f44838162 0x40428a44dd89ba) (w 0x148615e82cd01ca 0x11140ea81090365 0x31c27f84cf022e 0x133e016839c8367)))) (q (q (q (w 0x342121c24309d1 0x29406b40d181e6 0x13ac1d044e98146 0xb740bb44ff8146) (w 0x4cc18580ce85bb 0xc2e14c82b6819f 0x1226194829f0911 0x6ca291c4410209)) (q (w 0x13a406380dd00f2 0xca415484ae80f3 0xaa413d42dd85ba 0xef408080d6895f) (w 0x9a41d180b1015a 0x43c2748488877b 0x5d60ba81328913 0x4ca26ec0b109b9))) (q (q (w 0x4fe084813f027a 0x12be0728101095d 0xb8c292c29101c9 0xb7c15e82cd066a) (w 0x14a607982b68a4f 0xa9415a452b8a2a 0x3ee07d8528856b 0x9fa1b4c09706d1)) (q (w 0x68424882990176 0x10fc229849d05da 0xb3419a80e484ff 0x4f40b342ed857a) (w 0x10c11081ee8923 0x8860d2827c8087 0x2aa27fc0a909fd 0xb3429240ab88d6)))))) (q (q (q (q (q (w 0x13aa171c2df05c6 0x75411e45258162 0x6ce05780ed0366 0xd2a11ec09700e5) (w 0xa121a5c0990136 0x6a207cc2f301f2 0x2e426942ab8556 0x34c20240b984d2)) (q (w 0xa2426982f9050a 0xde422780e481a7 0x2a414083a6880b 0x3f42854281814a) (w 0x6b40d78312889f 0x6ac12f41ad8482 0xc4421f833f093a 0x9040d68077062a))) (q (q (w 0xa2405c847880ef 0x8c411c846c8173 0xc4e11d84e28623 0x114216ec2dd08b1) (w 0x104a19fc2c907f6 0x39211bc22f046e 0x2cc19740f581ea 0x64c23140b384d2)) (q (w 0x113c05743fb832e 0xf5419484ca8827 0x43c0bc829d053e 0x9a42758199060a) (w 0xf341c5831907ae 0x904031848a82f3 0x75400681a88633 0x4040cc827d04f6)))) (q (q (q (w 0xafc16682cb03f6 0x440c8444f84d2 0x6740cc81bf001a 0x114602f837a8333) (w 0xdc2155c2ab04f9 0xea202fc3c700be 0xd1a02fc05f02f2 0x8e40b2417980c6)) (q (w 0x8d41a283d6868f 0x17c1ed82c9079a 0x52410383c488b3 0xcfc16f83c7073e) (w 0x24c164838b05ba 0xbe41b8845907a2 0xf5c179816b0536 0x9120b5c05f07b6))) (q (q (w 0x5ac118825903a6 0x11641eb82f909be 0xf6c16483cd03fe 0x8c41a3405f80be) (w 0x59e0a0816682d7 0x9fa103c05f06a1 0x9fe0b78241063a 0x1152033c0670271)) (q (w 0xfea032c17300ca 0x77c0df800d0012 0x8d4133807b0712 0x19e0338303042e) (w 0x19c293813f00f1 0x19e1818235018e 0x6fc0ca819109f5 0x34004801100f3))))) (q (q (q (q (w 0x99c03d838903be 0x4fe1818217046a 0x5c41e280670751 0x81c1b8838b03fe) (w 0xf6c1e8813f08fe 0x962033c20707ae 0xbdc11882d907fe 0x5dc08282a309f2)) (q (w 0x56c0a6838b0652 0x12b40ff825b02b2 0xa7c072413f8592 0x148c22082b70732) (w 0xe9c217828904d2 0xfc20a6c3db02b2 0xfcc1c7837901f2 0xfcc16484ad078e))) (q (q (w 0x56e18e83ea81f3 0x2a40df81e7058d 0x3a415c4177814e 0x6620dfc1cf0522) (w 0x96622582c50596 0xa841cf81bf092d 0x93612684de837f 0x392133c32905c5)) (q (w 0xb34056810909ee 0x1382148c289057a 0xa4412c417d82fa 0x96611a84ff0896) (w 0x13c422d847b02cd 0x85c11a845d03ce 0x5f6156817c82cf 0x117c0be838b0651)))) (q (q (q (w 0x12420bec23508ba 0x744279844908b6 0x85c03d8263013a 0x5dc16e407b84a6) (w 0xb2427e82930856 0xb04090409d846a 0x5de0ac84770162 0x9820e8c51b0809)) (q (w 0x3e20edc1db0452 0x4fc1e140f9827e 0x5641d44261875a 0x148c18542a388e2) (w 0xa241d4815903da 0x23c1b742ad870e 0x9041518225055a 0xeb4189836504c2))) (q (q (w 0x47c0fd42618512 0x14ac1dc411f897a 0x74408f8199054a 0xaf414483870752) (w 0x11c422582cb057e 0x74604c8362823f 0x90c1d5815b0671 0xf0c1b78311037e)) (q (w 0x56e08f8225070e 0xf0a04ac09503a1 0x56e144815b08ce 0x3fc229830b05cd) (w 0x90412e81890672 0x8ec1128149012a 0x68413c83b881ff 0x9040f682990686)))))))) (q (q (q (q (q (q (q (w 0x12b415e80950313 0x89411d815b01fe 0xedc1448261023e 0x440cb8272812b) (w 0x8c400680090332 0x2541df40ff8472 0xd24198849c812b 0x97c07381c9023f)) (q (w 0x114c0e640e78482 0x9040738339087e 0x56e18283c681cf 0x96c04a8305077d) (w 0xafc27241bf875a 0x53a0e4c1630942 0xeac08881230796 0xdbc0b883a908de))) (q (q (w 0xee4134826d033a 0xbe41e18289070e 0xefc0df825b012a 0x89c1148000829f) (w 0x9a404280610312 0x1dc0d683b90092 0x26c07383bb075e 0x6fc1a783650786)) (q (w 0x96c04a82f9029e 0x8640e482068003 0xa2400081ff0772 0x61df814f04b6) (w 0x41df82f906e5 0x612d809503fe 0x89415d829f04cd 0xc1412f825d03ae)))) (q (q (q (w 0xc1409f814c8093 0xdb424a83d680c3 0x32401e807080ef 0xf5c17e813e80e3) (w 0xdf4032842e810b 0x8e41ea409587c6 0x13ac13683890522 0x9a414484ad08e2)) (q (w 0x6ec04a83050912 0x40ff810f09d2 0x2161e3808507ae 0xf5c00080d307a5) (w 0xcc40d5849c812b 0x11a419c834904be 0xf6c1e9824104fe 0x21604a8085078a))) (q (q (w 0x12c204ac2f901f1 0x2c4292835302b2 0x73c24b40e78906 0x12b407f851d0542) (w 0xb2405884ff09f2 0x207cc00105f2 0xdf207fc08501ce 0x196217824100ca)) (q (w 0xce403a81af04bd 0x18c1208319062a 0x4fc03083f6827f 0x5e4246804880c3) (w 0xfa41f1810f0482 0x3fc030838d07ba 0xd6a024c001012a 0x428780618906))))) (q (q (q (q (w 0x80c21740ff810a 0x4287806301f2 0x3e428783e281f3 0x214000804901fe) (w 0xfcc1d083bc8093 0x21400080f98856 0x133c0e140ff8092 0xb1a09fc35d089a)) (q (w 0x12bc0a88113088e 0xe8421b814d8592 0x2cc1cc813f0a26 0x421584c904d2) (w 0x21402480ff07ca 0xf8c04a80648093 0xc14244818e80cb 0x39c04683c7021e))) (q (q (w 0x21603280010092 0x194042850f00bd 0x1841e9405f8002 0x12402f809b0002) (w 0x68408f846880c3 0x54c071829f0296 0xf6c1b382410476 0xa2427f8269015a)) (q (w 0xf1404c800101a6 0x143c030804900be 0x10ac02fc00100c2 0x196047837e80c3) (w 0x43403e807101b9 0x139414980330062 0x574227808b0112 0x1941b6823b00a2)))) (q (q (q (w 0x2cc10380ad07e6 0x7fc03080f904d2 0x17c024808d0002 0xdb402880768063) (w 0x17c02480310132 0x2cc09f40338002 0x26c2158033040e 0x4024805f0062)) (q (w 0xce27f81b28063 0xde408480bf01ad 0xf4c058849902a2 0xcc018800109fe) (w 0xce018800103fe 0x5fc20940498856 0x1334005820700d2 0x75405681a9004e))) (q (q (w 0x12405780ed04d2 0x7fc00080310066 0xeda018c3d10003 0x5f404e40338002) (w 0x59c0cc81fc8093 0x117417d821700f6 0x14627e8295046a 0x13402a800d00f1)) (q (w 0x85c028807b02ce 0xa4c11a845d05f6 0x962026c4fd052a 0xc1c0bb40518606) (w 0x186228842680bf 0xee421180510855 0x5bc28440658002 0xb84135812680d3)))))) (q (q (q (q (q (w 0xfbc1de83d080e3 0x1de000839700ca 0x11340e1802d0761 0xd640a6806080f3) (w 0x1dc01884c900f2 0xe5c01980b3015a 0xc603282690002 0x8d403280b9077d)) (q (w 0x18623c83be8067 0xcc11a83ad02b2 0x13403340338062 0x1360328001040e) (w 0x9a414480fb0a29 0x1941bc83bf0606 0xc40198185009a 0xe1c018823500c2))) (q (q (w 0x13417e80488067 0x144032800100ce 0x882000c0310066 0x79c0ca81990192) (w 0x9a412481fd03d2 0x85c02b846b0166 0x111407b80d88093 0x13608080e508ca)) (q (w 0x8d402f805107e5 0x17e01880330002 0x1861b081710699 0xc8c0c3809706d9) (w 0x18421b816f00d2 0x1861f281630292 0x454089804d0321 0x113c0308070809b)))) (q (q (q (w 0x12411a81ff0a0a 0xc4028814d00be 0x405884c9009a 0x9a401980b3015a) (w 0xb54163404980ca 0x2c4264804d04de 0xdb2030c269015a 0x10dc0348315047a)) (q (w 0xf94022813f00c6 0x1640f880610932 0x2cc028814d0092 0x413484c9015a) (w 0x17c03280310066 0xa7425d400189fe 0x7940cc81f48063 0x10a428784308067))) (q (q (w 0x21c04140498776 0x101c16f803d0282 0x8bc13282cb090a 0x6e41a281e2807b) (w 0x146165822f036a 0xf3c1118151006d 0xb2c00081e70492 0xb2c16f8415045e)) (q (w 0x994131805103c2 0xb1a01bc03d045e 0xf3201ec0a70152 0x419640518002) (w 0xde125803680b3 0x17e15381a304f1 0x186037806d0321 0xa612280290509))))) (q (q (q (q (w 0x1960cc823303e9 0x412033c0b7013d 0x2a413e4069822e 0x4bc1b84071814a) (w 0x1de1e283db06a2 0xf2028c051079d 0x2c288403d83ca 0xf203cc0a9014a)) (q (w 0x28c137403d8592 0x28c253407b8152 0xbc1ca407d8152 0x68c0184083805a) (w 0x216145826c8063 0x31c07281450275 0x1b419a8119093e 0x86c0e98198810f))) (q (q (w 0x2260f2810b041e 0x76015801d00e9 0x101a015c1a301d5 0x43c06b408b8496) (w 0x23e17f84c4811b 0x592034c0690319 0xd40fb406580ca 0x4c032822d0116)) (q (w 0xac1d4818b0166 0x79410983d304d2 0x83410f82c68057 0xb1a01cc0350072) (w 0x7e410e8089007e 0x9a40f2803903ee 0x664145830e8073 0xe40188165007f)))) (q (q (q (w 0xf5c0c580b30026 0xe2c1e982690752 0x1dc0d784608073 0xa64123809302e6) (w 0xdc41e280bb07b6 0x1b425a824504f2 0xf5c13483510412 0x174175807480cb)) (q (w 0x4e41e2407582e6 0x2cc009837100ea 0x8541a882690316 0x5ac0ad82da80eb) (w 0xf6422b84690a42 0x6bc12f833908a6 0xf14032803100ea 0x2cc0098421010e))) (q (q (w 0x9a41eb83a90316 0xe410a838b07a6 0xd441b882470126 0x12ba01cc039042a) (w 0xe41ed40658236 0x2cc009842100ca 0x9a41d483d70316 0x4e0f2838b07a6)) (q (w 0x4e009802b07a1 0x142015c30109bd 0x4e1ec83cd0026 0xe617082b105bd) (w 0x14615082570981 0x15410a81e5091d 0x19617c828e80ab 0xbd41c280fd092d))))))) (q (q (q (q (q (q (w 0xcb203ac2f90592 0x5601a8015003e 0x7e09e80e901e9 0x1de13480b50a3d) (w 0x32c25580fd0275 0x22609e847c810f 0xec04480410875 0x11f401a843a8077)) (q (w 0xec1638143028a 0x1da01dc11104d2 0x9bc0778127009e 0x9a406580e5016a) (w 0xec00780050222 0x44401a8136800b 0x3bc0934035800a 0x392020c0b504de))) (q (q (w 0x9ec01a80410302 0x9a4007803b000a 0xc7c25240058222 0x7bc25c4035816e) (w 0xa340dc812701ca 0x2dc13781a9063e 0x67c136403b8006 0xde414482ed0072)) (q (w 0x9c0d28087055e 0x444066827d04f6 0x1419682690732 0x28c28683a08073) (w 0xaac2554077874a 0xc7c09383790196 0x9a401c8003016e 0x54407240038222)))) (q (q (q (w 0x66c0208127052e 0xec138826f063e 0x2940668193016e 0x9a413d82790956) (w 0x51a01cc0050222 0xaa40bf804306f2 0xe6400185190592 0xe01c811104d2)) (q (w 0x9a405a831f0081 0x10cc13e40398222 0xd040888269019a 0x9a401a8003000a) (w 0x32001c0770222 0xb1c0f38199010a 0x6a4013813b028a 0x1344072811104ee))) (q (q (w 0xc03c8269066a 0x2dc1a04035853a 0xcbc0c8403b819a 0xa2401d404384e2) (w 0xd413e80cd0086 0xc03c8269000a 0x33402181cb04da 0x14134803504fa)) (q (w 0x10a01ac00300f2 0x9e40668193016e 0x1e4002826904f6 0x2dc1ce403b8006) (w 0x7c413840778086 0x5fc16380b50082 0x21c09d828305de 0x1dc066827d004e))))) (q (q (q (q (w 0x1e4002811104d2 0xec01a803b0006 0x2c405b832a8007 0x9e13480050086) (w 0x9ec15980d70655 0x28c05283a100f6 0x9a40028027000e 0xd60d38200804f)) (q (w 0x240a8829d052d 0x72c0cd812704de 0xee13481910032 0xec13880b70659) (w 0x32c01c80e505a6 0x44413e827900e2 0xc01a8027000a 0xb5414b403b84d2))) (q (q (w 0x39416380cb0a2a 0x49c00482d303d6 0x9c4137831f0336 0x44401c8193016e) (w 0x9a401a8027000a 0x16001803b0346 0x1c051807d09d9 0xc01a8027000a)) (q (w 0xe0c0c1400384d2 0x1432002c11102be 0x6e144830f0036 0x1641ca803d0725) (w 0x9e0058007001e 0xa041d04035874a 0xee11a82368073 0x1201ec05b00cd)))) (q (q (q (w 0x29c026400588d6 0xe8c080808c8083 0x10e13484d10162 0x13617f82cf0499) (w 0x9ea01ac03502fd 0x16615e828701e6 0x9a426480b10945 0x19e000841080b7)) (q (w 0x1c61e080010765 0x105a03cc0b107b1 0x10d203dc2110a2e 0x1ec040407d82d2) (w 0xf0420b807d004a 0xf4020402580ae 0x10b413484ef024a 0xf0405580e100f2))) (q (q (w 0x9620b8057004a 0x4a020c1d904bd 0x56400940798416 0x1f6027822a80f7) (w 0x121a040c26909a1 0xc00940858606 0x21e21e84be8007 0x12a2044c0010829)) (q (w 0x1b41ce408b89b6 0x1a4067406d80de 0x236012835e80d3 0x49a033c0670835) (w 0x4a049c115009e 0x48c009408b8116 0x136408e82e0812b 0x25e165823103ce)))))) (q (q (q (q (q (w 0xe5401c80630379 0x6840c983370762 0x71c26380128133 0x117c009409b85fa) (w 0x5c009409b8136 0x2762018012802f 0x21204fc0310771 0x10ec009408583be)) (q (w 0x29608a80128147 0x4a053c1210025 0x55400940a9824a 0x15e02b80128157) (w 0x4a056c1270025 0x12c00940af8252 0x13e02780128097 0x4a029c0530025))) (q (q (w 0x44c00940b38222 0x2ee0a880128173 0x4a058c0b10025 0x2dc00940b5816a) (w 0x31e0b18012816f 0x4a065c1610025 0x126c00940cd861a 0x2f605e8012819f)) (q (w 0x4a069c3790025 0x12c400940d9896e 0x386259801281bb 0x4a071c3fd0025) (w 0x140c00940e7889a 0x3ae200801281d3 0x4a076c4990025 0x149400940ef89ba)))) (q (q (q (w 0xf601e801281e7 0x4a024c0490025 0x10c00940f588e6 0x1600280128087) (w 0x4a03bc0770025 0x1354009405b80b6 0x96012801281ef 0x4a046c08d0025)) (q (w 0x1f400940938126 0x206040801280fb 0xb1a009c0970025 0xca04bc2d10172) (w 0x95417840338426 0x67407540f9859e 0xe54283841a81d7 0x2c407380eb0106))) (q (q (w 0x20e20683b500ae 0x34a034c47500d1 0x28a073c2d7056a 0xfc23640a380da) (w 0xed41df83b9013e 0x4c286403f80e2 0xefc1dc803f0512 0x3bc009c3b30782)) (q (w 0x1c60768012807f 0x135a04fc0b10025 0x15c035807f0046 0x37c0094023842a) (w 0x37e03d802480ff 0xe741cd80430025 0x38e07180128087 0x12c075c0a50151))))) (q (q (q (q (w 0x854011808a81db 0x9403d803f00ae 0xb0404a40238106 0x940448022807f) (w 0x9418284ac8047 0x8e06f8023007e 0xfe01680b10901 0x4c01f805b0855)) (q (w 0x12c02b80530086 0xb400940238046 0xfe06d8012805b 0x95c02f82bd0055) (w 0xdec04883588057 0xda41ac40438926 0x41ef405b8696 0x3cc009408987c2))) (q (q (w 0x22e1a0839d032e 0x1da048c0b302e9 0xb6407340778742 0x2c60838012812b) (w 0x4a06dc10f0025 0xbc00940df8206 0x2fe05f8012805f 0x4a060c0c10025)) (q (w 0x32400940c38186 0x31606280128193 0x4a06bc0d70025 0x27c138401381aa) (w 0x1a60bd806881ab 0xa6c01c819304f1 0xe61c88197073a 0x39e13480b7065d)))) (q (q (q (w 0x2ba051c17b0145 0xfa029c053016e 0x33a057c07f01a2 0x2fc04840cf813e) (w 0x1fa03cc0ab00f2 0x30401080e5016a 0x2ae15e84ea8123 0x22a068c0c30a29)) (q (w 0x26004800d0022 0x9d2006c24f0811 0x6641458011813e 0x23c19e805881df) (w 0x24406b40598536 0x24605a80cc811f 0x1be062806f01d1 0x22a048c0cb0121))) (q (q (w 0x1e00780070016 0x2e180807900d1 0x4cc00b80bf01a5 0x2441c1803500da) (w 0x7c009400f8166 0x6c27c40138262 0x3e401580088037 0x29a00fc29b0602)) (q (w 0x70400f402b8172 0x7e06d83010536 0x105c208801b0829 0xd604b80e48037) (w 0xfb2034c0b905a5 0xfe400440238046 0x13614d82ff009a 0x1d4036c2310011))))))))) (q (q (q (q (q (q (w 0x6c013806500a2 0x28a013c42b085a 0x1c0598079002e 0x1460648156802f) (w 0xb3c26c80a50072 0x9a402f82710332 0xb9421580e7013e 0xd201cc01b03ca)) (q (w 0xa1413480810186 0x7940138035800e 0x130a013c01b0072 0x1f400280a9016e) (w 0xf92002c06f0166 0x2400d83e700ca 0xe6013825704aa 0x1cc0228199008d))) (q (q (w 0x8e402e816d0886 0x9c12b82550012 0x944021837f0036 0x95c12a800900ca) (w 0xd741f9801b004e 0x26c11c809d0072 0x95c12a800900ca 0x10d201cc01b004e)) (q (w 0x2400d803901de 0xe6013825704aa 0x2400d8065001d 0x1c013825704aa) (w 0x5c00f800a801f 0x6c01c800f000a 0x340044005800e 0x261818085006e)))) (q (q (q (w 0x2e125824f0065 0x34a006c00701c9 0x1c0db400f800e 0x7e0038060802f) (w 0x4a013c0070129 0x1c0474013800e 0x1e00380588067 0x84c11a800b0011)) (q (w 0x5c03584e68013 0x9bc05882968017 0x2ac225401780fe 0xe6033842c806f) (w 0x10e21c8005083d 0x6c2022c08907cd 0x76c205823f0082 0x11e11c806c8083))) (q (q (w 0x774129800709bd 0x2a003c2ff009a 0x79410a805701c6 0x9404e804700aa) (w 0x11e06384e48017 0x2c01280010105 0x664034800c8017 0x20401880d101aa)) (q (w 0x21c1c0402584d2 0xc6021800b06be 0xc41f380030859 0xc0ff80388063) (w 0x2c1af8513008a 0x262021c03103fe 0x914073803503d2 0x96c0c280390052))))) (q (q (q (q (w 0xc40ff800b06be 0xe2014c0430872 0xa4001c0450006 0xa621a803103fe) (w 0x107c21a80250859 0xa6409a82048063 0x4b419082e90666 0x5bc0ff803904d2)) (q (w 0x2c1af803100c6 0x10940038038806b 0x10e401881ff0052 0x7fc0018435006a) (w 0x3ac04540038062 0x35c03f802100fa 0x1e04f80db007a 0x5c07a84650115))) (q (q (w 0x39c06a81c509ea 0x10b404f826909a6 0xe00183f5000e 0x41ab802506b5) (w 0x1e005800306ba 0x136200bc1f30159 0x86052809305aa 0x28200bc01705c1)) (q (w 0x104095831b003a 0x12418e83170676 0xc94193836b0846 0x5bc02d81870646) (w 0x21c1ba401d8792 0x94004801d07de 0x3c0788149008e 0xaf4161801700f6)))) (q (q (q (w 0x27c144801109d6 0x160028025085e 0x134c010805100ed 0x79404f842b04d2) (w 0x1c001800b000a 0xf8c00f80d8800b 0xb0c0ce8017001e 0x942758011057a)) (q (w 0x22a003c09f0512 0x1bc06780f7009e 0x1400383e50166 0x143401c40058006) (w 0x10740018005013e 0x600280030002 0xe04f8303006d 0xcc045804b06a9))) (q (q (w 0x3c05d801901be 0x13ac00880dd01c2 0x1604f80010512 0x1e045802f015d) (w 0x32002c0050119 0x2f4060800f0056 0x26016807f007e 0x14c01f80c3001d)) (q (w 0x240458007005e 0xc2404f808d01da 0x6c12d8185000a 0x1600083550002) (w 0x8a003c001082d 0x41aa80050002 0x10640438376800b 0x141ef80010036)))))) (q (q (w 0x420740058002 0x7740134005800a 0xc0c00185010076 0x10540028007013e) (w 0x5400940038002 0x405f80d90266 0x33c038809f0166 0x3c20b40058006)) (w 0xc0388001000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2600429 : (runProg 5 (evenMask 217) (s2600429,get4 s2600429 0) p2600429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h59 h60 h64 h79 h92 h100 h114 h123 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u52 := (R (R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u36 Z2655 36) 52) 60)
  have u56 := (R u60 (R u52 (R u36 Z2664 36) 52) 60)
  have u20 := (R u60 (R u52 (R u36 Z2667 36) 52) 60)
  have good : Claims4 f s2600429 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z4090 u51 51),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z617 u92 92),(R u101 (R u85 Z2736 85) 101),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1213,Z3299,Z1213,Z1213⟩,⟨Z1597,(R (R Z3979 u62 62) u79 79),Z1597,Z1597⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z2320 101),Z4132,(R u65 Z117 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2840,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1336 u92 92) u122 122),Z3578,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z1765,(R Z4010 u56 56),Z1765,Z1765⟩⟩,⟨⟨(R u65 Z447 65),Z2388,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z968,(R u121 Z2941 121),Z968,Z968⟩,⟨(R u85 Z1481 85),Z3823,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z1934 101),(R (R Z4032 u20 20) u62 62),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z521,(R (R Z2461 u44 44) u64 64),Z521,Z521⟩,⟨(R u85 Z1060 85),(R Z3209 u122 122),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1544,Z3939,Z1544,Z1544⟩,⟨Z2057,Z4055,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2205,(R Z4100 u62 62),(R u65 Z23 65)⟩,⟨Z720,(R u114 Z2790 114),Z720,Z720⟩,⟨Z1221,(R Z3315 u124 124),Z1221,Z1221⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z3983 u26 26),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z130 65),Z2344,(R Z4148 u51 51),(R u65 Z130 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2850,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z3665,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R Z1813 u100 100),(R (R Z4017 u20 20) u26 26),(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨Z470,Z2401,Z470,Z470⟩,⟨Z972,(R u121 Z3132 121),Z972,Z972⟩,⟨Z1500,Z3883,Z1500,Z1500⟩,⟨(R u37 Z1959 37),(R Z4036 u26 26),(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z546,(R u121 (R u114 Z2516 114) 121),Z546,Z546⟩,⟨(R u85 Z1104 85),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1550,Z3952,Z1550,Z1550⟩,⟨(R u121 Z2100 121),Z4064,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2221 u123 123),(R (R Z4117 u42 42) u51 51),(R u65 Z32 65)⟩,⟨Z783,Z2794,Z783,Z783⟩,⟨(R u121 Z1265 121),Z3339,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3992,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z184,Z2361,(R Z4154 u56 56),Z184⟩,⟨(R u114 Z924 114),Z2887,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1384,Z3719,Z1384,Z1384⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4021 u20 20),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z498,Z2414,Z498,Z498⟩,⟨Z988,(R u121 Z3144 121),Z988,Z988⟩,⟨Z1533,(R Z3923 u26 26),Z1533,Z1533⟩,⟨(R u101 Z1987 101),(R Z4041 u26 26),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R Z564 u79 79),(R (R (R u114 Z2591 114) u116 116) u122 122),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1129,(R Z3258 u123 123),Z1129,Z1129⟩,⟨Z1563,(R (R Z3964 u26 26) u79 79),Z1563,Z1563⟩,⟨Z2152,(R Z4072 u51 51),Z2152,Z2152⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2274 u100 100) u124 124),(R Z4123 u42 42),(R u65 Z70 65)⟩,⟨Z793,Z2806,Z793,Z793⟩,⟨(R u121 Z1277 121),Z3439,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u114 Z1755 114),(R Z4003 u51 51),(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩,⟨⟨(R u65 Z440 65),Z2372,(R Z4167 u62 62),(R u65 Z440 65)⟩,⟨Z930,Z2909,Z930,Z930⟩,⟨(R (R Z1392 u92 92) u123 123),Z3758,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u101 Z1895 101),(R (R Z4027 u20 20) u51 51),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z504,(R Z2430 u79 79),Z504,Z504⟩,⟨(R Z1038 u116 116),Z3204,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1539,Z3931,Z1539,Z1539⟩,⟨(R u36 Z2016 36),(R (R Z4048 u26 26) u62 62),(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨Z596,(R (R Z2641 u116 116) u123 123),Z596,Z596⟩,⟨(R u85 Z1166 85),Z3292,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1584,(R Z3971 u79 79),Z1584,Z1584⟩,⟨(R Z2167 u122 122),(R Z4082 u42 42),(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z4095 u56 56),(R u65 Z19 65)⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 (R u85 Z2742 85) 101),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,⟨Z1215,Z3304,Z1215,Z1215⟩,⟨(R Z1603 u79 79),(R Z3980 u79 79),(R Z1603 u79 79),(R Z1603 u79 79)⟩⟩,⟨⟨(R u65 Z118 65),Z2325,(R Z4134 u51 51),(R u65 Z118 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2841,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1337 u92 92) u122 122),Z3614,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z1808,(R Z4013 u62 62),Z1808,Z1808⟩⟩,⟨⟨(R u65 Z450 65),Z2389,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z969,(R u121 Z2943 121),Z969,Z969⟩,⟨(R u85 Z1482 85),Z3861,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z1936 101),(R Z4033 u20 20),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z522,Z2482,Z522,Z522⟩,⟨(R u85 Z1066 85),(R Z3210 u122 122),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1545,(R Z3940 u79 79),Z1545,Z1545⟩,⟨(R Z2060 u100 100),(R Z4058 u51 51),(R Z2060 u100 100),(R Z2060 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2217 u123 123),Z4102,(R u65 Z26 65)⟩,⟨Z723,(R u114 Z2791 114),Z723,Z723⟩,⟨Z1223,Z3321,Z1223,Z1223⟩,⟨Z1646,(R Z3984 u26 26),Z1646,Z1646⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z2354 u42 42) u62 62),(R (R Z4150 u51 51) u56 56),(R u36 Z150 36)⟩,⟨Z920,Z2851,Z920,Z920⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z3666,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z4018 u20 20),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩⟩,⟨⟨Z488,Z2409,Z488,Z488⟩,⟨Z980,(R u121 Z3137 121),Z980,Z980⟩,⟨Z1527,Z3918,Z1527,Z1527⟩,⟨(R u37 Z1961 37),(R Z4037 u26 26),(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨Z547,(R u114 Z2586 114),Z547,Z547⟩,⟨(R u85 Z1106 85),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1553,(R Z3954 u51 51),Z1553,Z1553⟩,⟨(R u121 Z2102 121),Z4066,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2250,(R Z4119 u42 42),(R (R u65 Z34 65) u69 69)⟩,⟨Z784,(R u114 Z2796 114),Z784,Z784⟩,⟨(R u121 Z1268 121),Z3341,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z3996 u42 42),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R Z296 u69 69),Z2366,(R Z4159 u62 62),(R Z296 u69 69)⟩,⟨(R u114 Z925 114),Z2889,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R (R Z1389 u92 92) u123 123),Z3722,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u101 Z1890 101),(R (R Z4023 u20 20) u42 42),(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z499,Z2416,Z499,Z499⟩,⟨Z1016,(R u121 Z3150 121),Z1016,Z1016⟩,⟨Z1536,Z3925,Z1536,Z1536⟩,⟨(R u101 Z1995 101),(R (R Z4043 u26 26) u51 51),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R u114 Z2592 114) u122 122),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u85 Z1156 85),(R Z3259 u123 123),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1572,(R Z3965 u79 79),Z1572,Z1572⟩,⟨Z2161,(R Z4075 u56 56),Z2161,Z2161⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z2304 101),(R Z4126 u51 51),(R u65 Z71 65)⟩,⟨Z796,Z2837,Z796,Z796⟩,⟨(R u121 Z1280 121),Z3505,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u114 Z1757 114),(R Z4004 u51 51),(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩,⟨⟨(R u65 Z441 65),Z2374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z936,(R Z2910 u116 116),Z936,Z936⟩,⟨(R Z1393 u123 123),Z3762,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u101 Z1898 101),(R Z4028 u20 20),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z505,Z2435,Z505,Z505⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z3205 u122 122),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1541,(R Z3933 u51 51),Z1541,Z1541⟩,⟨(R u36 Z2022 36),(R Z4049 u26 26),(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩,⟨⟨Z600,(R (R Z2642 u116 116) u123 123),Z600,Z600⟩,⟨(R u85 Z1168 85),Z3293,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1586,(R Z3972 u79 79),Z1586,Z1586⟩,⟨(R Z2168 u122 122),Z4084,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z4096 u56 56),(R u65 Z21 65)⟩,⟨Z698,(R u101 (R u85 Z2745 85) 101),Z698,Z698⟩,⟨Z1217,Z3305,Z1217,Z1217⟩,⟨Z1606,(R Z3981 u20 20),Z1606,Z1606⟩⟩,⟨⟨(R u65 Z128 65),Z2329,(R Z4139 u62 62),(R u65 Z128 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2842,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1338 u92 92) u122 122),Z3616,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z1810,(R Z4014 u62 62),Z1810,Z1810⟩⟩,⟨⟨Z459,Z2390,Z459,Z459⟩,⟨Z970,(R u121 Z2944 121),Z970,Z970⟩,⟨(R u85 Z1488 85),Z3880,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z1937 101),(R Z4034 u26 26),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z531,Z2484,Z531,Z531⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3211,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1546,(R Z3943 u20 20),Z1546,Z1546⟩,⟨(R u121 Z2093 121),(R Z4061 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2219 u123 123),(R Z4114 u42 42),(R u65 Z27 65)⟩,⟨Z777,(R u114 Z2792 114),Z777,Z777⟩,⟨Z1225,Z3322,Z1225,Z1225⟩,⟨(R Z1654 u92 92),Z3986,(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩,⟨⟨Z175,Z2356,(R (R Z4152 u51 51) u62 62),Z175⟩,⟨(R u114 Z922 114),Z2852,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3668,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z4019 u20 20),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩⟩,⟨⟨Z489,Z2411,Z489,Z489⟩,⟨Z982,(R u121 Z3138 121),Z982,Z982⟩,⟨Z1530,(R Z3919 u79 79),Z1530,Z1530⟩,⟨(R u37 Z1970 37),(R (R Z4039 u26 26) u42 42),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z554,(R (R (R u114 Z2588 114) u116 116) u122 122),Z554,Z554⟩,⟨(R u85 Z1107 85),(R (R Z3236 u59 59) u64 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1559,(R Z3957 u56 56),Z1559,Z1559⟩,⟨(R u121 Z2106 121),(R Z4068 u42 42),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2253,(R (R Z4120 u42 42) u56 56),(R u65 Z63 65)⟩,⟨Z787,(R u114 Z2797 114),Z787,Z787⟩,⟨(R u121 Z1271 121),Z3432,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3998,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u65 Z434 65),Z2367,(R (R Z4163 u56 56) u62 62),(R u65 Z434 65)⟩,⟨(R u114 Z927 114),(R Z2906 u116 116),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R Z1390 u92 92) u123 123),Z3746,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u101 Z1891 101),(R Z4024 u20 20),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z500,Z2420,Z500,Z500⟩,⟨(R Z1036 u92 92),Z3193,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1537,(R Z3929 u42 42),Z1537,Z1537⟩,⟨(R u101 Z1996 101),(R Z4045 u26 26),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R (R u114 Z2593 114) u116 116) u122 122),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u85 Z1157 85),(R Z3260 u123 123),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1580,(R Z3966 u79 79),Z1580,Z1580⟩,⟨(R Z2164 u122 122),(R Z4077 u62 62),(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z2310 101),(R Z4129 u56 56),(R u1 Z102 1)⟩,⟨Z816,Z2838,Z816,Z816⟩,⟨Z1319,Z3572,Z1319,Z1319⟩,⟨(R u114 Z1758 114),Z4008,(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩,⟨⟨(R u65 Z443 65),Z2379,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z959 u20 20) u51 51),(R u121 Z2939 121),(R (R Z959 u20 20) u51 51),(R (R Z959 u20 20) u51 51)⟩,⟨(R u85 Z1475 85),Z3763,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1901 101),(R Z4029 u20 20),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z518,(R (R Z2458 u44 44) u64 64),Z518,Z518⟩,⟨(R (R Z1040 u92 92) u116 116),(R Z3206 u122 122),(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1542,(R Z3936 u56 56),Z1542,Z1542⟩,⟨Z2045,Z4050,Z2045,Z2045⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z2644 u116 116) u123 123),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u85 Z1170 85),Z3294,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1588,(R (R Z3974 u51 51) u79 79),Z1588,Z1588⟩,⟨(R Z2169 u122 122),Z4086,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2195 u44 44) u59 59),(R Z4099 u62 62),(R u65 Z22 65)⟩,⟨Z700,(R u101 (R u85 Z2746 85) 101),Z700,Z700⟩,⟨Z1219,Z3306,Z1219,Z1219⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z3982 u20 20),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z129 65),Z2333,Z4140,(R u65 Z129 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2849,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1339 u122 122),Z3618,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1811,Z4016,Z1811,Z1811⟩⟩,⟨⟨Z460,Z2392,Z460,Z460⟩,⟨Z971,(R (R (R u121 Z2945 121) u122 122) u123 123),Z971,Z971⟩,⟨Z1496,Z3881,Z1496,Z1496⟩,⟨(R u101 Z1939 101),(R Z4035 u26 26),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z541,Z2487,Z541,Z541⟩,⟨(R u85 Z1103 85),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1547,(R Z3944 u26 26),Z1547,Z1547⟩,⟨(R u121 Z2096 121),(R Z4063 u62 62),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2220 u123 123),(R Z4115 u42 42),(R u65 Z31 65)⟩,⟨Z781,Z2793,Z781,Z781⟩,⟨Z1226,Z3333,Z1226,Z1226⟩,⟨(R Z1658 u92 92),Z3988,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨Z181,Z2358,(R Z4153 u51 51),Z181⟩,⟨Z923,Z2856,Z923,Z923⟩,⟨(R (R Z1366 u28 28) u59 59),Z3716,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z4020 u20 20),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩⟩,⟨⟨Z495,Z2413,Z495,Z495⟩,⟨Z985,(R u121 Z3143 121),Z985,Z985⟩,⟨Z1532,(R Z3922 u20 20),Z1532,Z1532⟩,⟨(R u101 Z1986 101),(R Z4040 u26 26),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z558,(R (R (R u114 Z2589 114) u116 116) u122 122),Z558,Z558⟩,⟨(R u85 Z1111 85),Z3252,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1560,(R (R Z3963 u20 20) u79 79),Z1560,Z1560⟩,⟨Z2112,Z4070,Z2112,Z2112⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2262,(R (R Z4122 u42 42) u62 62),(R u65 Z69 65)⟩,⟨Z789,Z2803,Z789,Z789⟩,⟨(R u121 Z1274 121),Z3434,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4000,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u65 Z437 65),Z2369,(R Z4164 u56 56),(R u65 Z437 65)⟩,⟨(R u114 Z929 114),(R Z2907 u116 116),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R (R Z1391 u92 92) u123 123),Z3756,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u101 Z1894 101),(R Z4025 u20 20),(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨Z501,Z2425,Z501,Z501⟩,⟨(R (R Z1037 u92 92) u116 116),Z3200,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1538,Z3930,Z1538,Z1538⟩,⟨Z2011,(R (R Z4046 u26 26) u56 56),Z2011,Z2011⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z2639,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1159 85),(R Z3262 u123 123),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1583,(R (R Z3970 u42 42) u79 79),Z1583,Z1583⟩,⟨(R Z2166 u122 122),Z4078,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u101 Z2316 101),(R Z4131 u62 62),(R u65 Z116 65)⟩,⟨Z822,Z2839,Z822,Z822⟩,⟨Z1331,Z3575,Z1331,Z1331⟩,⟨(R Z1760 u100 100),(R Z4009 u56 56),(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩,⟨⟨(R u65 Z446 65),Z2385,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z967,(R u121 Z2940 121),Z967,Z967⟩,⟨(R u85 Z1478 85),Z3764,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z4030 u20 20) u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z519,(R (R Z2460 u44 44) u64 64),Z519,Z519⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z3207 u122 122),(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1543,(R Z3938 u62 62),Z1543,Z1543⟩,⟨Z2051,(R Z4054 u42 42),Z2051,Z2051⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z2645 u116 116) u123 123),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1182,Z3298,Z1182,Z1182⟩,⟨Z1592,(R (R Z3977 u56 56) u79 79),Z1592,Z1592⟩,⟨Z2170,(R Z4089 u51 51),Z2170,Z2170⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2600429 ok2600429)
