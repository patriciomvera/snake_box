import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2694931 : Store4 := (node (node (node (node (node (lf 57349) (lf 792726454291169416) (lf 1761491) (lf 3375425)) (node (lf 86321394720901) (lf 106114751766697) (lf 122610245099679) (lf 117657945423896)) (node (lf 30238247673875) (lf 139100906021045) (lf 8855504637150434525356) (lf 126455917625396)) (node (lf 7010483411371519295630) (lf 5839052807) (lf 210014103650366) (lf 7010483411371519295630))) (node (node (lf 4630683653) (lf 3288703013) (lf 1540282755446259734) (lf 3359063)) (node (lf 113810124955783) (lf 12550824083) (lf 1876069) (lf 100066161770526)) (node (lf 100615582834823) (lf 35738356244535) (lf 7584211025) (lf 126456722931776)) (node (lf 106113677893785) (lf 1794253) (lf 3449251) (lf 106113677893785))) (node (node (lf 10134560903) (lf 7449468967) (lf 68725987057755) (lf 3211631)) (node (lf 10403094675) (lf 105015642742935) (lf 1108016365720617126) (lf 14362632278)) (node (lf 10268893321) (lf 105015642808479) (lf 2056403) (lf 125358687682646)) (node (lf 95119098552453) (lf 8707854109071898083468) (lf 3375389) (lf 95119098552453))) (node (node (lf 1677860873) (lf 35737416622121) (lf 14832738461) (lf 3539327)) (node (lf 10268876947) (lf 35738222026805) (lf 925737) (lf 117659019165736)) (node (lf 1286173) (lf 1153027620231053472) (lf 16980599003) (lf 15435915366)) (node (lf 88859811084653856798556166) (lf 6510223437) (lf 3178801) (lf 88859811084653856798556166)))) (node (node (node (lf 1335429) (lf 96768366002312) (lf 14430134419) (lf 3522881)) (node (lf 112711552966797) (lf 132504104607917) (lf 1585320401457348688) (lf 10201530392)) (node (lf 47830836387863) (lf 139101174472885) (lf 7584211023) (lf 138550545711156)) (node (lf 8191210140627843072142) (lf 127008023044231) (lf 141303419248833) (lf 8191210140627843072142))) (node (node (lf 11074084997) (lf 15906250925) (lf 9076798001593970114710) (lf 3277149)) (node (lf 10035389090457605734408) (lf 103915996995749) (lf 125909249589412) (lf 125354929586206)) (node (lf 100615985488007) (lf 4362592311) (lf 132507057660081) (lf 14362894422)) (node (lf 123708011454617) (lf 1679437) (lf 3211535) (lf 123708011454617))) (node (node (lf 13355835527) (lf 11879702695) (lf 68725987057693) (lf 3482023)) (node (lf 7748434236364146507923) (lf 1107986125593821334) (lf 925799) (lf 1925283)) (node (lf 10404369013426501148690) (lf 1441187619047702576) (lf 1728691) (lf 138552827412566)) (node (lf 125905424130181) (lf 14027448519) (lf 3490079) (lf 125905424130181))) (node (node (lf 92918464454791) (lf 35737416605713) (lf 1826911) (lf 92368640737296)) (node (lf 86321931657349) (lf 35738221977645) (lf 1941739) (lf 11275165736)) (node (lf 121506840682651) (lf 1630403) (lf 1711436585126035516) (lf 16107044971)) (node (lf 100616656707719) (lf 62128917192721) (lf 3375413) (lf 100616656707719)))) (node (node (node (lf 1597575) (lf 1433773) (lf 1810581) (lf 3424585)) (node (lf 1171471) (lf 132503030800529) (lf 193520556818512) (lf 100066027552796)) (node (lf 47832446984211) (lf 103915996946589) (lf 110620845065368920025317422) (lf 123157516910646)) (node (lf 106113677910173) (lf 663623) (lf 3162371) (lf 106113677910173))) (node (node (lf 11074183301) (lf 15906349229) (lf 15034138776) (lf 3375457)) (node (lf 7674638256168252850316) (lf 99517749035156) (lf 7449927751) (lf 11274616867)) (node (lf 7896026205551422750854) (lf 4228309039) (lf 9445818464107209818288) (lf 876611)) (node (lf 319523) (lf 14832771277) (lf 3277079) (lf 319523))) (node (node (lf 7305658333200028598407) (lf 12819226791) (lf 139103053766813) (lf 3187075)) (node (lf 15944596496389) (lf 4228341787) (lf 8121098341) (lf 1335416)) (node (lf 102814874558611) (lf 175926223011888) (lf 991285) (lf 15033368672)) (node (lf 8412490009117514285188) (lf 14966972615) (lf 3457321) (lf 8412490009117514285188))) (node (node (lf 92919001325701) (lf 62126769446929) (lf 6510338135) (lf 125353990062096)) (node (lf 12147957909) (lf 68723839311917) (lf 68727060930637) (lf 138549740404776)) (node (lf 6936696433977169445004) (lf 11953940561512599404548) (lf 1153060609606910172) (lf 16107110512)) (node (lf 127005338427527) (lf 132506252353741) (lf 3522869) (lf 127005338427527)))) (node (node (node (lf 1089541) (lf 1532067) (lf 1761367) (lf 3244363)) (node (lf 96217938927759) (lf 12550840499) (lf 15101304993) (lf 131951865233436)) (node (lf 87421443301523) (lf 7084401006900703232156) (lf 131407143362735) (lf 12214796342)) (node (lf 106113677910161) (lf 647245) (lf 3252619) (lf 106113677910161))) (node (node (lf 1543577607) (lf 3288719399) (lf 14967070875) (lf 3490145)) (node (lf 1543675923) (lf 170428463505446) (lf 1108016365720846534) (lf 12215148598)) (node (lf 1261021641035644936) (lf 106115691372719) (lf 2023651) (lf 1597560)) (node (lf 1859747) (lf 15906480325) (lf 3473689) (lf 1859747))) (node (node (lf 13745036271621) (lf 16040583343) (lf 139103322218701) (lf 3359103)) (node (lf 10182728842672787832836) (lf 16845889723) (lf 8120999977) (lf 100066832859176)) (node (lf 120409073901723) (lf 869299194305052832) (lf 1675407239156629556) (lf 15772450916)) (node (lf 30239321546759) (lf 16040714383) (lf 3260715) (lf 30239321546759))) (node (node (lf 756688309476966532) (lf 132503030849705) (lf 6376087639) (lf 98966247473176)) (node (lf 12147925125) (lf 106115557187765) (lf 139104396091597) (lf 13087703092)) (node (lf 8117414155484147122316) (lf 1026932878448541828) (lf 1153060608667254972) (lf 8117414155484147122316)) (node (lf 8486322024707295297670) (lf 1080987069898670284) (lf 3506487) (lf 8486322024707295297670))))) (node (node (node (node (lf 9518817198302440767492) (lf 96768366002340) (lf 1794259) (lf 3408193)) (node (lf 95118293082253) (lf 97318390276241) (lf 122609976598687) (lf 125354526933016)) (node (lf 47830433718291) (lf 139100906021021) (lf 9298240007368015970476) (lf 15772057652)) (node (lf 8191075032088930599054) (lf 127008023109831) (lf 141304224686305) (lf 8191075032088930599054))) (node (node (lf 4630814725) (lf 4094042157) (lf 1540282755446259734) (lf 3424599)) (node (lf 113811198828687) (lf 1482805) (lf 130307497435301) (lf 105563719991326)) (node (lf 100615985488019) (lf 4362592315) (lf 13577312605488510795824) (lf 131954281152576)) (node (lf 123705863938193) (lf 1794255) (lf 3514795) (lf 123705863938193))) (node (node (lf 11208302727) (lf 4228243471) (lf 53332555816989) (lf 3285391)) (node (lf 14161191059) (lf 855784546461073558) (lf 9076870067985174806694) (lf 15301640227)) (node (lf 10805780617) (lf 864796144299262110) (lf 2056371) (lf 126458199326806)) (node (lf 125905692598437) (lf 1695823) (lf 3391773) (lf 125905692598437))) (node (node (lf 2751602697) (lf 35737416622097) (lf 16980353181) (lf 85771570872336)) (node (lf 99516339626131) (lf 35738222026781) (lf 991273) (lf 123156577386536)) (node (lf 51131384569877) (lf 1153027620096835744) (lf 16980598971) (lf 131956831289446)) (node (lf 100617059377319) (lf 7584096337) (lf 3211569) (lf 100617059377319)))) (node (node (node (lf 1597573) (lf 96768365985928) (lf 1728709) (lf 3547567)) (node (lf 918820095555379332) (lf 132503030833297) (lf 1585320401457348688) (lf 138548666662936)) (node (lf 30238247673863) (lf 106115557073053) (lf 7449927759) (lf 105565330604086)) (node (lf 8191210140077751713934) (lf 1035945575865442498) (lf 141304157569248) (lf 8191210140077751713934))) (node (node (lf 13221568645) (lf 12684992677) (lf 1843415) (lf 3293533)) (node (lf 6493974569610265067656) (lf 103915996881045) (lf 1062975421309026468) (lf 126454441230366)) (node (lf 118208171532423) (lf 4362592303) (lf 1153054011731837136) (lf 15301640259)) (node (lf 123708011454609) (lf 6241787981) (lf 3522833) (lf 123708011454609))) (node (node (lf 11208417415) (lf 12819243183) (lf 12839492372788972978204) (lf 3309941)) (node (lf 1220629) (lf 1107989974220062870) (lf 991335) (lf 16107044899)) (node (lf 87421711769747) (lf 175926223028284) (lf 1126035161941164210) (lf 125359358771296)) (node (lf 125906229502117) (lf 14966989007) (lf 3211559) (lf 125906229502117))) (node (node (lf 92919001325703) (lf 62126769446957) (lf 53332690034775) (lf 98965710602256)) (node (lf 99516339658901) (lf 35738221977629) (lf 1958123) (lf 15771959336)) (node (lf 103914386186389) (lf 1728707) (lf 139105067180221) (lf 983147)) (node (lf 127005875314855) (lf 132506252353743) (lf 3391797) (lf 127005875314855)))) (node (node (node (lf 1335443) (lf 1532077) (lf 1613973) (lf 3457353)) (node (lf 9961593105864873598982) (lf 132504104607889) (lf 193520556802128) (lf 117658213859356)) (node (lf 47832447049751) (lf 139100905971885) (lf 132507192058063) (lf 125356540198966)) (node (lf 123705863954589) (lf 581641) (lf 3187075) (lf 123705863954589))) (node (node (lf 13221798021) (lf 15906218125) (lf 1794139) (lf 3408225)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 6912794663) (lf 11275624488)) (node (lf 1253401) (lf 4228309023) (lf 1153054011731607728) (lf 16107044931)) (node (lf 1351843) (lf 15906513101) (lf 3375385) (lf 1351843))) (node (node (lf 1122313) (lf 11745419407) (lf 15101305037) (lf 3219847)) (node (lf 29139004497941) (lf 12819341499) (lf 925797) (lf 16912449571)) (node (lf 120407060603027) (lf 106115691421857) (lf 1024101) (lf 138553498501216)) (node (lf 8412526040113556504708) (lf 16040714439) (lf 3162411) (lf 8412526040113556504708))) (node (node (lf 92919001391241) (lf 91882494582086001678942224) (lf 53332690001951) (lf 9664659472)) (node (lf 99516339626117) (lf 68723839311901) (lf 139104396091621) (lf 100067638165556)) (node (lf 8117288054694580748428) (lf 15369609413) (lf 1153060609606910140) (lf 138554572243056)) (node (lf 127005875298439) (lf 123709085556881) (lf 3359031) (lf 127005875298439)))) (node (node (node (lf 1409359877) (lf 1925307) (lf 188022797295686) (lf 3260747)) (node (lf 113810124972175) (lf 12148170899) (lf 17248821457) (lf 10469965852)) (node (lf 100615582834835) (lf 9298023808194401697964) (lf 1080995317913600174) (lf 138550679928886)) (node (lf 123705863954577) (lf 12175328519692063703106) (lf 3260675) (lf 123705863954577))) (node (node (lf 2617319431) (lf 4228259887) (lf 16846119067) (lf 3514795)) (node (lf 1812111379) (lf 170428463505430) (lf 1108016365720846502) (lf 12886237248)) (node (lf 153933305790472) (lf 106115691372703) (lf 2023635) (lf 16912449603)) (node (lf 1351717) (lf 13758931085) (lf 3490073) (lf 1351717))) (node (node (lf 22541666164741) (lf 16040452239) (lf 123709890863261) (lf 3383707)) (node (lf 10182836931262867980292) (lf 16845856923) (lf 827433) (lf 105564391079976)) (node (lf 981886983952629915) (lf 1153027620231151792) (lf 16577781975) (lf 131956697071716)) (node (lf 56628540153895) (lf 8781650092566125265038) (lf 3309867) (lf 56628540153895))) (node (node (lf 756688309946753158) (lf 106114751783057) (lf 6376054815) (lf 100065759117336)) (node (lf 6641530511650192507012) (lf 106115557187741) (lf 139104396091565) (lf 117659824472116)) (node (lf 8117414157133615890572) (lf 1630279) (lf 25636487262) (lf 8117414157133615890572)) (node (lf 1384489) (lf 1008921229322190992) (lf 3522871) (lf 1384489))))) (node (node (node (node (lf 1106053) (lf 792726454291169416) (lf 1728659) (lf 3440961)) (node (lf 112710479126669) (lf 132503030833321) (lf 1008928926708973774) (lf 126454038577176)) (node (lf 17044108140551) (lf 106115557138605) (lf 1957999) (lf 131953475846196)) (node (lf 8191210140627843104918) (lf 118211393151111) (lf 141304224686273) (lf 8191210140627843104918))) (node (node (lf 9463472261) (lf 11879686309) (lf 14967038151) (lf 3490135)) (node (lf 44533509398537) (lf 33538661720085) (lf 129757741859012) (lf 117658348077086)) (node (lf 118208171532435) (lf 35738356211759) (lf 132507192107217) (lf 12885884992)) (node (lf 123708011454621) (lf 1794243) (lf 3547567) (lf 123708011454621))) (node (node (lf 13355786375) (lf 7449600047) (lf 68725987057741) (lf 3342703)) (node (lf 10403111059) (lf 1107989974220161190) (lf 7584145509) (lf 15302156388)) (node (lf 720660063086346376) (lf 860289795624386718) (lf 1859795) (lf 131955757547606)) (node (lf 99517145063557) (lf 5436465223) (lf 3440925) (lf 99517145063557))) (node (node (lf 2751668233) (lf 62126769446959) (lf 139103053652125) (lf 86871082516496)) (node (lf 10537312403) (lf 68723839311931) (lf 13282196226605658701864) (lf 125355600674856)) (node (lf 10478020865789331144716) (lf 565315) (lf 16846119099) (lf 15436021862)) (node (lf 96218610196615) (lf 6510223377) (lf 3244337) (lf 96218610196615)))) (node (node (node (lf 1204359) (lf 385069) (lf 14161584277) (lf 3227973)) (node (lf 918828891648401540) (lf 106114751733905) (lf 193520556818524) (lf 86871887822876)) (node (lf 47830433718279) (lf 139101174472877) (lf 7449927727) (lf 13087719478)) (node (lf 88521357631641) (lf 963883583311200390) (lf 141304157438144) (lf 88521357631641))) (node (node (lf 11074117765) (lf 15906218149) (lf 1761433) (lf 3342685)) (node (lf 7674566190327676371080) (lf 103366241173668) (lf 129757741613220) (lf 131951999451166)) (node (lf 118209782210711) (lf 4362592287) (lf 1153054011731837104) (lf 15302418532)) (node (lf 8264866511433774596240) (lf 6241755205) (lf 3178773) (lf 8264866511433774596240))) (node (node (lf 13355901063) (lf 11879702671) (lf 16980353243) (lf 3252619)) (node (lf 15944596496403) (lf 9076653868811560468630) (lf 8121016361) (lf 16107462768)) (node (lf 102815008792731) (lf 1441187619047702576) (lf 1024121) (lf 126458870415456)) (node (lf 125906229436549) (lf 16040730831) (lf 3309863) (lf 125906229436549))) (node (node (lf 84122371432581) (lf 35737416572945) (lf 6510338139) (lf 13087408144)) (node (lf 10537345173) (lf 68723839311925) (lf 1925347) (lf 131952670539816)) (node (lf 121506840682645) (lf 1859779) (lf 141304224653501) (lf 1925240)) (node (lf 127004935774343) (lf 123709085573265) (lf 3424565) (lf 127004935774343)))) (node (node (node (lf 1597587) (lf 1532079) (lf 14832672917) (lf 3539273)) (node (lf 87420906365063) (lf 8855234388183685070992) (lf 17248821471) (lf 125354795368476)) (node (lf 47832446984199) (lf 139100905971869) (lf 132507192058031) (lf 126456051843126)) (node (lf 88521357598865) (lf 663561) (lf 3195139) (lf 88521357598865))) (node (node (lf 7231862348606289805445) (lf 8707709976289488437388) (lf 6241869851) (lf 3440993)) (node (lf 7674638256168252833928) (lf 103366241058964) (lf 61029808136231) (lf 12080021539)) (node (lf 1261021641035644936) (lf 106115691405495) (lf 1153054011597390000) (lf 16107724912)) (node (lf 1368227) (lf 14027432077) (lf 3408153) (lf 1368227))) (node (node (lf 22541666164743) (lf 16040452263) (lf 16980386013) (lf 3391869)) (node (lf 29138736029701) (lf 12685107355) (lf 7584129065) (lf 16912769148)) (node (lf 102815008776339) (lf 106115691323553) (lf 1024053) (lf 126459138850916)) (node (lf 1368103) (lf 13893165199) (lf 3195179) (lf 1368103))) (node (node (lf 684626317392527492) (lf 106114751783081) (lf 6510338127) (lf 86871619387416)) (node (lf 10537312389) (lf 33538661785629) (lf 132507057823949) (lf 105565196386356)) (node (lf 8117414157133615939732) (lf 13758931077) (lf 1153060609606779068) (lf 16912449656)) (node (lf 6715398561535624495238) (lf 132505178579089) (lf 3424567) (lf 6715398561535624495238)))) (node (node (node (lf 1409392645) (lf 1053944579064430754) (lf 188022797295638) (lf 3293515)) (node (lf 113811198713999) (lf 12550856883) (lf 9445746397716005126304) (lf 92369580261406)) (node (lf 87421443301511) (lf 9298023808194401632412) (lf 1076488969238724782) (lf 117660629778496)) (node (lf 123708011454623) (lf 1695949) (lf 3293443) (lf 123708011454623))) (node (node (lf 2617434119) (lf 7449485359) (lf 9224371956933029675162) (lf 3539297)) (node (lf 1812127763) (lf 170427993604118) (lf 1071983720075411622) (lf 548899)) (node (lf 153933305774088) (lf 106115691307167) (lf 2023603) (lf 16913031292)) (node (lf 55528894308389) (lf 15906611405) (lf 3522841) (lf 55528894308389))) (node (node (lf 1677795333) (lf 8781505959783715618958) (lf 139103322218653) (lf 3441023)) (node (lf 86321931657363) (lf 9224227824150620029082) (lf 991345) (lf 11274838056)) (node (lf 981886983818403986) (lf 1153027620231151776) (lf 16577781943) (lf 15301804132)) (node (lf 56628540203047) (lf 1712209) (lf 3326251) (lf 56628540203047))) (node (node (lf 756688309946753156) (lf 132504104607919) (lf 123710025195679) (lf 105563317338136)) (node (lf 1237015) (lf 139101174472891) (lf 139104127590605) (lf 123157382692916)) (node (lf 1302559) (lf 5839118407) (lf 25636487230) (lf 1302559)) (node (lf 10920688686960707141640) (lf 1080987069898670224) (lf 3277117) (lf 10920688686960707141640))))) (node (node (node (node (lf 1204357) (lf 92919873962120) (lf 14698602707) (lf 3506497)) (node (lf 95118293049477) (lf 106114751766673) (lf 1843297) (lf 131951596797976)) (node (lf 30238650343447) (lf 106115557138589) (lf 7584211047) (lf 12080578612)) (node (lf 8191210140627843104910) (lf 127007486173319) (lf 141304224555201) (lf 8191210140627843104910))) (node (node (lf 10000343173) (lf 12685025453) (lf 14430036119) (lf 3539287)) (node (lf 10035389073414974177288) (lf 1387141674136010772) (lf 129757741858980) (lf 123155906297886)) (node (lf 118209782145171) (lf 35738356211743) (lf 132507192107185) (lf 138551351017536)) (node (lf 106113677861009) (lf 1053962173398220994) (lf 3383707) (lf 106113677861009))) (node (node (lf 11208351879) (lf 91277957943850287122137102) (lf 53332555702301) (lf 3457393)) (node (lf 14161207443) (lf 1107989974220161174) (lf 843877) (lf 15435874339)) (node (lf 1269787) (lf 1581121) (lf 1859763) (lf 14362280022)) (node (lf 125906229469349) (lf 7449747535) (lf 3522845) (lf 125906229469349))) (node (node (lf 84122371432583) (lf 35737416605737) (lf 9298167940976811278492) (lf 10939924496)) (node (lf 12147925139) (lf 33539064504349) (lf 909419) (lf 126455112319016)) (node (lf 10478164998020038606868) (lf 1614019) (lf 2072701) (lf 138553901154406)) (node (lf 127005338443943) (lf 7583965201) (lf 3326257) (lf 127005338443943)))) (node (node (node (lf 1335431) (lf 10994736881380318609442) (lf 1810629) (lf 3375433)) (node (lf 918828892453707908) (lf 132504104607913) (lf 1585320401457348688) (lf 92369446043676)) (node (lf 47832447000599) (lf 139101174472861) (lf 7449731119) (lf 117659958689846)) (node (lf 88521357631633) (lf 1035941177349128326) (lf 141303352131776) (lf 88521357631633))) (node (node (lf 13221601413) (lf 12684992653) (lf 1843353) (lf 3318163)) (node (lf 7674638247921714299016) (lf 103366241173652) (lf 1892455) (lf 10604183582)) (node (lf 118209782145159) (lf 4228341815) (lf 1085498367919390896) (lf 15435874371)) (node (lf 8265006124671490523280) (lf 14027432133) (lf 3277077) (lf 8265006124671490523280))) (node (node (lf 13356032135) (lf 16040468655) (lf 14832853149) (lf 3449251)) (node (lf 29138736029715) (lf 4228358203) (lf 843817) (lf 983075)) (node (lf 120407194837147) (lf 175926223028272) (lf 991333) (lf 131956428636256)) (node (lf 6641602578041397330052) (lf 14027448463) (lf 3326247) (lf 6641602578041397330052))) (node (node (lf 92918464454789) (lf 62126769446953) (lf 53332690001999) (lf 117657408552976)) (node (lf 10268876933) (lf 35738221912093) (lf 1941613) (lf 11275272232)) (node (lf 121506840682637) (lf 1613893) (lf 139104127525053) (lf 16913358972)) (node (lf 127005875364007) (lf 132505178595473) (lf 3506485) (lf 127005875364007)))) (node (node (node (lf 873787397950718084) (lf 1925295) (lf 120960373522580) (lf 3195211)) (node (lf 113809185431687) (lf 12282405043) (lf 141302345490641) (lf 126454307012636)) (node (lf 84023517546408279781031942) (lf 139100905906333) (lf 132507191861423) (lf 131953610063926)) (node (lf 106113677910169) (lf 1477224662940811272) (lf 3227907) (lf 106113677910169))) (node (node (lf 1105927) (lf 1433647) (lf 14832853147) (lf 3473761)) (node (lf 1204243) (lf 1499191) (lf 131407143297191) (lf 12080930868)) (node (lf 153933305790484) (lf 106115691405471) (lf 2056439) (lf 983107)) (node (lf 1466531) (lf 14832738501) (lf 3424537) (lf 1466531))) (node (node (lf 1677795335) (lf 12819226767) (lf 15101304989) (lf 3416479)) (node (lf 29139004465157) (lf 16845873339) (lf 991333) (lf 98967321215016)) (node (lf 120407194820755) (lf 106115557105825) (lf 827445) (lf 15301697636)) (node (lf 30239724216359) (lf 16040845519) (lf 3244331) (lf 30239724216359))) (node (node (lf 756683911430455428) (lf 97318524493969) (lf 6510338079) (lf 10939990040)) (node (lf 12147990677) (lf 95509714816837451367415836) (lf 132507057823917) (lf 12080144436)) (node (lf 8117414157133615939724) (lf 15369543813) (lf 1139548160517701820) (lf 8117414157133615939724)) (node (lf 8486285992611741450374) (lf 132506252353681) (lf 3473719) (lf 8486285992611741450374)))) (node (node (node (lf 2483134469) (lf 1417261) (lf 188022327394326) (lf 3342667)) (node (lf 96217938911367) (lf 12282388627) (lf 15504023779) (lf 98966650126366)) (node (lf 100615985504407) (lf 1564735) (lf 1974385) (lf 125357211287616)) (node (lf 88521223381137) (lf 1679555) (lf 3350935) (lf 88521223381137))) (node (node (lf 4764917767) (lf 3154436111) (lf 1810525) (lf 3342697)) (node (lf 10134659219) (lf 1396149973036613654) (lf 1108012517094375590) (lf 1597603)) (node (lf 10805780631) (lf 105015911309471) (lf 2056419) (lf 123159664394326)) (node (lf 99517413531813) (lf 15906480269) (lf 3293467) (lf 99517413531813))) (node (node (lf 22541666230281) (lf 1450033) (lf 16980353229) (lf 3506559)) (node (lf 99516071190675) (lf 1548349) (lf 8121098281) (lf 13087604776)) (node (lf 981886983952621714) (lf 9445602264933595480224) (lf 16577650871) (lf 138553766936676)) (node (lf 56628540137479) (lf 6510223439) (lf 3457327) (lf 56628540137479))) (node (node (lf 1155085) (lf 132503030849681) (lf 123710025097375) (lf 13087473688)) (node (lf 17044108140563) (lf 103916399665309) (lf 139104127590573) (lf 125356405981236)) (node (lf 10551960982613777399830) (lf 6912925767) (lf 25636356158) (lf 10551960982613777399830)) (node (lf 92919941079177) (lf 1080987069898653840) (lf 3350935) (lf 92919941079177))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a6a3bbc37f0835 0xb7c175857708c6 0xb0c29e82ca8ef3 0x16dc32786348587) (w 0xb1a3bdc48d0597 0xccc2bf477d852e 0x62402683da8eff 0x92c127815f08fe)) (q (w 0x18842104781842a 0x1e0e09d85b30b4e 0xeec046478588e6 0x1e2618382ae8f0f) (w 0x17ca3c5c65b0c41 0x1e3e2d9878d8cb6 0x1e4e09b87918576 0x19523cac4770efd))) (q (q (w 0x151c25d46558cae 0x43c09b47978a7a 0x1e6e283857c8f33 0xe9c0478097015d) (w 0x1e763c585b2812f 0x19742bf479f883a 0xe9a2d0c6230b42 0xaea3d0c47f08fa)) (q (w 0x196c32c47a38226 0x1e9e2d0841c8f4b 0x16023d4c11308f6 0x1bfa3d5c5a70cb2) (w 0x1eb6382870909e6 0x8723d7c5370ae1 0x170a3d8c337067a 0x67439245c38cae)))) (q (q (q (w 0x185a3d9c7510d5e 0x196c31846178ca6 0x12443dac6590cb7 0x169c32c857e8f6f) (w 0x193c2f647b98c02 0x1eee31884908bdb 0x18823dec4f30949 0x1efe20d865b8cb6)) (q (w 0x18e23d5c7ab0c61 0x1f0e30387c18c76 0x1f1e1a687c58922 0x197a3e4c55f058d) (w 0x1edc2bf47cb8b46 0x1f3e3e283508f9b 0x6fc0e387590439 0xca42bf47d18366))) (q (q (w 0x169c300834e8fa7 0x1e3430046598cb2 0x1f5e0c681808fab 0xaba247c471091d) (w 0xa0410e47d98a7a 0x90c11f82b88fb7 0x90e194834e847f 0x60a3eec28f06c5)) (q (w 0x3c436b4183831a 0x1f8607887068fbf 0x15ca3f1c4f30af1 0x1efc24847e58a86) (w 0x176c317861c8fcf 0xaba3f4c20f0736 0x15d23f5c0e70536 0x167c2ee47ed8612))))) (q (q (q (q (w 0x7a4161459f841e 0x1fbe14f82c68bbb 0x8723f8c3150ae9 0x1f141a747f38ac6) (w 0x1fde112821c8feb 0x1f4a3fcc6570bd5 0x5a31cc6390f96 0x15e239cc6d10e72)) (q (w 0x1a0a3fdc46509f2 0x5a3fec68709a2 0xc5415747ff8296 0x19642c04801852e) (w 0x196632c857e9007 0x20160d981b5040d 0xb22295c4f30a55 0x10f2403c53b0a92))) (q (q (w 0x176c10748098ac2 0x13ec14285348bb7 0x169c310841c9017 0x1244407c631101b) (w 0x204e2af82c89023 0xd8a408c4711021 0xd2a40ac1a1061e 0xca41a547d58faa)) (q (w 0x206619482b8902f 0xd6240dc6010695 0xae240ec2510492 0x121240fc3290faa) (w 0x6041e888218872 0x169431343d18312 0x152a411c5fb0846 0x11c420d48258aca)))) (q (q (q (w 0xe6c30b8640904f 0x189420d46178a22 0x11c415c85f90b46 0x193c31145a38652) (w 0x106c320c65d0c47 0x20ae196834e9053 0x18862d386210835 0x17d2308c64f0c21)) (q (w 0x20b632e85f58c9e 0x19d2417c57f0572 0xf8c3dd46758226 0xc04189821c9063) (w 0x20d614b82b09067 0x20de0a784510879 0x20e618183170439 0x1f3241dc7b50afd))) (q (q (w 0x20f619687cd88ee 0x87241fc29b0191 0xac4157833f0456 0x1222420c2970efa) (w 0x1e5423b865f0f82 0x211631d86249087 0xc7c2bf48478bf2 0x872425c2c71093)) (q (w 0xca4417484d853a 0x21461f18490909f 0x1234429c7c30695 0x1efe3df848c90ab) (w 0xaf242bc3e30925 0x4243c24847908e 0x16f62d285bc8f0b 0xd8c1b0830b0f61)))))) (q (q (q (q (q (w 0xfa424848598322 0x16642cb800290b7 0x944124835a8b2f 0x1dee3bd813c8b33) (w 0x4ea42ec14d0309 0x11dc352485f80be 0x101c412486188e2 0x7bc42682c6904b)) (q (w 0xa5c156484d836a 0x17ee2d285fa90c7 0x17c2432c1e70439 0x175c10745a58b4a) (w 0x17c630c839a8baf 0x87230cc2f90439 0x191a188c31105fe 0x53c21e46478c92))) (q (q (w 0x17ac32b85b490cf 0x195e11582ae8bd7 0x5ea309c6490c25 0x18141a748698102) (w 0x21b6165849290d7 0x13fc253486f827a 0x21ce08382be90e3 0x21d615f878f0275)) (q (w 0x16462c985910005 0x17422c9c33310e5 0x1f2c2bd45d18c92 0x3f421046258c4a) (w 0x21de085813a90e7 0x16da43cc14f074d 0x193e30285b78c9e 0x1efa43dc34f026e)))) (q (q (q (w 0x424350487d88e2 0x21fe11883188d43 0x1aa2440c05d0279 0xddc25448838aae) (w 0x221e032813a910b 0x4f2444c4710919 0x17cc15e488b81aa 0x52c0ba45a78b4e)) (q (w 0x5d404087fe8be7 0x1ffe209840f02f6 0x2236210865b0921 0x15fa447c28b0161) (w 0x152a448c32d08ee 0x322449c405053e 0x225e07288958296 0x222244cc405053e))) (q (q (w 0xed41fc48898c62 0x1ea244dc0b30156 0x53c0ba47a98666 0xc6e16a831a913b) (w 0x186244fc26d06a1 0xf5443c4619860a 0xda43d08189030a 0x11ec196857e8f43)) (q (w 0x14cc1d9852c90f3 0xdfc23d84209143 0xd7413d86189147 0x89415648a586c2) (w 0x229e11485730a86 0x228c454c79d0269 0x22ae04c80b29147 0x15fa456c5070af5))))) (q (q (q (q (w 0xd0a3e5c5bb0f96 0x1ce2457c2110426 0x1dbc30c48b1824e 0xc2c10e48b38612) (w 0x74415642fb85f6 0x146a185c2130532 0x127c25d48b587a6 0xd8c14487b0916f)) (q (w 0xdec26148b986ba 0x22f612483609177 0x22fe18286190f62 0xd741b182870f61) (w 0x230e04c825c9183 0x186445f87b104f6 0xaba45fc8c1060a 0xa2410e48c58a86))) (q (q (w 0xd741b183350672 0x23260f782c4918f 0x232e2c384550ae9 0xb72466c3350439) (w 0x190420e48cf829a 0x234e0a6817491a3 0x1fda46ac4f30ae5 0x11425f47f78496)) (q (w 0xad414c87f691af 0x12a246cc363055e 0x151c15648db8056 0x237e2a382b091bb) (w 0x14c2470c3bf011d 0x238e13e836104b2 0x239624f855b097d 0xb12473c27d0c31)))) (q (q (q (w 0x186245ec339117a 0x23a61b183610672 0x622475c7a90d5d 0xb4c1a148ed8132) (w 0x23be0e682b08687 0xb22478c2550589 0x23ce14b877d04a2 0x232247ac5370ae5)) (q (w 0x15743be48f78aba 0x1df4479834291f3 0x195e32b82b08687 0x622304c60b0c11) (w 0x1df61a082c304a6 0x5ea47dc2490585 0x234443c48fd805a 0x21041a148d188f6))) (q (q (w 0xd0e14b82af11e6 0xd8247fc22d0af1 0x872480c19d0f62 0x12e2481c30d05fa) (w 0x23ec1b04905893e 0x239c46348fb8672 0xa241b148e791d2 0x14fc25548e9860a)) (q (w 0x13a42b949078ae2 0xd7415788d90a86 0x44c38a48d98612 0xa6c09849098d56) (w 0xbc3c34131852e 0x1476275851c8f0f 0xe3a1c5c3690715 0xda41c6438f86d2))))))) (q (q (q (q (q (q (w 0xde61b38378871b 0x7e20fac1b503e9 0x6d40fb41f9836a 0x146e275851a83ef) (w 0x140a280c4e90a01 0x6cc0e8450389d2 0x73e0d981ce83a3 0x1fda0e9c1b303a5)) (q (w 0x13ac45a47f78366 0x1e26075878889d7 0xdc20d8c1b103c1 0x139c28841e186ca) (w 0xdc618988a686cb 0x1e82288c55d1099 0x86418547a18326 0xc2e0cc88c08433))) (q (q (w 0x1e02426c199117d 0x23cc4204781849a 0x1ffe1b387fe9083 0xa04bc011012d) (w 0x1654001459d8b3a 0xe2cd80028b2b 0x83a2cdc5d3041d 0x176410745d38baa)) (q (w 0x91e2ef8246841f 0xe6a2eac61b0735 0x187c1cd45d98c3a 0x156632585588737) (w 0x16ea123c649048d 0x18ec2e445bb8c76 0x171e30585c68b93 0x166a2d5c60b0b55)))) (q (q (q (w 0x194c2ca459b8ca2 0x174e32985d28b2b 0xa2efc64d0c19 0x190c10740038c86) (w 0x175632185d4841f 0x18aa2dfc62f0b7d 0x18bc2ce460b8c5e 0x176631785d88b3b)) (q (w 0x179a2e7c5ff0b9d 0xdac00b45e78bfe 0xd9e1b3801686d7 0x5a1b4c369002d) (w 0xe7c00b436d86da 0xe961d28016873f 0x5a2ffc6df002d 0x1cf400b460d8e5a))) (q (q (w 0x187639a80168c37 0x5a30fc729002d 0x19fc00b462b8e1a 0x18ee37c80168c5f) (w 0xe9a00bc66d002d 0x1afc1d34015802a 0x2e00583a68c87 0x190a008c011074d)) (q (w 0x6e41b643a78d92 0x17fe35985fe86db 0x186a306c6c50c19 0x1b3430e461b8daa) (w 0x187e360861e8c3b 0x18ba315c6b90c55 0x1adc31d462f8cee 0x5e33380168c77))))) (q (q (q (q (w 0x1e02288c5110585 0x63c3ff4643801a 0x25e00280968c93 0xac432b802903a1) (w 0x4400a87388c97 0xd9a326c76d0016 0x1ce2328c1210236 0x1e8a329c1210236)) (q (w 0x157425f4667864e 0xaea33fc1eb0cdb 0x1b2633086bf8bf6 0x14d42b182850631) (w 0x1b7e27985790ae2 0x129c14c84f70639 0x71c46f82b50562 0x140411885748df3))) (q (q (w 0x1ca619987a28e1b 0xac2396c29b0561 0x134438b4735838a 0x135c38944d18e26) (w 0x201c0f4836a8e7b 0x1c3638685708f03 0x1ffe2a6854f0ebd 0x201e2a785510dfd)) (q (w 0x2332453c4d70dfd 0xd8c1ae827b050e 0x22fe19c8360916b 0x22d645a890304f6) (w 0x230612582570155 0xa64466c0310559 0x92c10e82198432 0x23641b1835d06e2)))) (q (q (q (w 0x243623484289217 0x15e42ba82290fe5 0x242e184890a8fe7 0xabc018822d03a1) (w 0x15e42ba8543055a 0xa6410c82ae921f 0xa1c13d821c8433 0x24460808596850f)) (q (w 0x15da489c46d0afd 0x34409e49158a86 0x24661378350922f 0x15842408407106d) (w 0x102409280c8906f 0x38c0a5829b1237 0x1db41438672923b 0xc2d842878da2))) (q (q (w 0x1ed42464117822e 0x247e08082ba8b63 0x135626f84d50eb9 0x15d2490c46d0919) (w 0x83c2fe49238ac6 0xc2d7420f85ee 0xbde22189208007 0x4ea2d7c3bb011d)) (q (w 0x153c3a045fd820e 0x120c240864c9243 0x249e066859c924b 0x24a604a80830155) (w 0xaea488c10b1221 0xde2495c1070666 0x5ec20b83bb005e 0x154c3ae43bb81ee)))))) (q (q (q (q (q (w 0x1ce2497c775125b 0x22c2498c1250256 0x8f42be48b1825e 0x166c2f049338476) (w 0x24de14b82ae926b 0xe6a461c3411185 0x8e415f45e78bce 0xc06d42bf8476)) (q (w 0x36e18489368007 0x17c22f2c5970bc9 0xc24431493987be 0x18a4066844a9277) (w 0x24f62f885d50b2e 0x24fe15985430ae9 0x105a4a0c3230afd 0xf1c2bd49438802))) (q (q (w 0x251e23a89458922 0xa4a4c3230695 0xcc1b340b98172 0x21de02a88769297) (w 0x250a4a6c4770919 0x3e430d494f86de 0xc2436a88b292a3 0x57e0c8815e9167)) (q (w 0x254e20080f7082d 0xb324a5c1b31295 0x11d42bf4955825a 0x26c1f780b092af) (w 0x144c1c183da92b3 0x256e241809b07de 0x4ea4aec64506c9 0xb944a4495f8596)))) (q (q (q (w 0x98413385da9293 0x14540f784ba92c3 0x259619c835a92c7 0xd2a4b3c2f30d35) (w 0x1ee41a549698c12 0x1fa24b6c2e312d7 0x136c3ae49419282 0xd2a4b8c4e312df)) (q (w 0x1f4a4b9c5b70c0a 0x193c09e49758f4a 0x1194228864c8c9f 0x25e62b1857692ef) (w 0x18044bdc78d0575 0x15d24bfc34f12fb 0x19324c0c561089a 0x1f2c09d498388be))) (q (q (w 0x4ea4c2c333020e 0xea432649878f22 0x262e2b0864c9313 0x2636149819906bd) (w 0x15ea4c7c5530ee9 0x1e3c2c949918a0a 0x95410e45938276 0x14fc2b184bf0972)) (q (w 0x1e3e2bc857509f6 0x1e522c9c1070b25 0x63c0564795905a 0xe8c04d83ef08ce) (w 0x26562b185729327 0x13022d8c5b10afd 0x444a549978a2a 0x266e00583789333))))) (q (q (q (q (w 0x1e344cec3290575 0x17624d0c5b3133f 0x17c24d1c47508da 0xae24d2c47508da) (w 0x1f0c24649a78bf6 0x229412c86189353 0xc2e0cc830b109a 0x872426c4490919)) (q (w 0xab2144c28904fa 0x12424d5c1b70366 0xad24d6c13d0596 0x39c1b449af860e) (w 0x12e412a81f49363 0x16dc43549b3897e 0x25fe194897e90d7 0x15ea466c8cd055d))) (q (q (w 0x5ea4dac48d0f6a 0x26405849b7810a 0xd0446449b984fe 0x3dc18882ae9193) (w 0x26f604a80aa9377 0xaea4dfc1070d49 0xde24e0c107064e 0x24d413949c38772)) (q (w 0x24440ef82bc926b 0x27162ed85d70b3a 0x271e05980250161 0x12424e4c26906a1) (w 0x9404749cb87ca 0x2362012c0b10166 0x160c2b849cd8b0e 0x27462798570939f)))) (q (q (q (w 0xbf44818289117d 0xf241c648c7918e 0x235e02188d693a7 0x12324eac4f50a69) (w 0x161446349d7901e 0x2766089841c918f 0x12a24edc4cb0dcd 0x15740fb49dd91be)) (q (w 0x13fc2bb41f784a6 0x2786201841693bf 0x129a4f1c5510dad 0x1bb24f2c4f70396) (w 0x11cc24849e789ba 0x27ae24f84a693d3 0x27b6074806d0289 0x1072478c25911e1))) (q (q (w 0x1e2c20f49ef821e 0x27ce22a857893e3 0x275a45ac1ab1169 0x107a220c44108d6) (w 0x127c2a5446b821e 0xabc14d894a93eb 0x16824fbc417056a 0x189a4fcc4710652)) (q (w 0x96c0c446bf8d7e 0x44c23989d693f7 0x1cee2a6873a93fb 0x205a37bc5510ded) (w 0xfdc24e49ff85d6 0x71c15a4a018b06 0x1b7627186dc9407 0x15d2502c30f0af1)))))))) (q (q (q (q (q (q (q (w 0x128c20b4a07861e 0x282e23185769413 0x1cba506c30d0ae5 0x13cc253849f0996) (w 0x1b740e384dd0e66 0x1bdc39d854f0e56 0x1bde3ce81368dbb 0x108a395c3270b61)) (q (w 0x145429744238dee 0x1cbe4be834a8def 0x1cda399c26d069d 0x17242fc46dd8dba) (w 0x41c4e0832702fe 0x1726095842882ff 0x4ea39dc4f3094d 0x76c2d1479d80c2))) (q (q (w 0x168e23887d283b7 0x26724e0c06b0411 0xe142144a0f8bf6 0x28463d88358870b) (w 0x284e0d2830702e9 0x2652193c3270695 0x127c254499589e6 0x285e2c387ec942b)) (q (w 0x1ca608988230e51 0x140a411c10f1339 0x191c2914a198462 0x191e194857c8a47) (w 0x1dda50dc7b70b01 0x21405a4a1d88e2 0xf342964a1f87ea 0x1af449a43cd8a6a)))) (q (q (q (w 0x145c29646bd8e62 0x3bc14b88ee8e63 0x28862c187e2926b 0xb22511c55f0599) (w 0x3c41584a2583d6 0x71c06f82b0944f 0x5560aa82dc81bf 0x146a16ec1c71069)) (q (w 0xa641564a29849e 0x9d43ed4a2b838e 0x145413c852c8fb7 0x822516c5791072) (w 0xb12517c1e704f2 0x156c1c64a318aba 0x73a519c4bb097a 0x12941158a358066))) (q (q (w 0x28e624f867e946f 0x28ee18785850af1 0x25e610e883912f1 0x28f620280e7107d) (w 0x28fe26584dd0ec5 0x1e34520c10f0575 0x2916169821c9487 0x1bc0e082830409)) (q (w 0x2926238841c948f 0x44c2fc88450839 0x19843cd47a38f46 0x1e9443c479b8bf6) (w 0x106a526c6011497 0x4da527c4910722 0xdfc3c2497392e6 0x3e439a478580ca))))) (q (q (q (q (w 0x29462a686ce8e6b 0x22da529c10911a1 0x138c35848b783de 0x2956238857a8d63) (w 0x71c52bc4f313d5 0x132c36186c714b3 0x14042b946c389ae 0x1b0c365445988b2)) (q (w 0x1072358c6b109ba 0x72c43846c3908e 0x1b2e0cb835c8d8f 0x15f2358c6b10d9d) (w 0x2432416c329105a 0xf94249484786f6 0x265e0f38996921b 0x284252dc0fd0851))) (q (q (w 0xbe45154a11832e 0x1ac452886d294bb 0x12ec1e9838c8d63 0x1b3a528c67f0da7) (w 0x8cc28046cf8aa2 0x150420b4a5f877e 0x298e13b88aa94c3 0x22da532c32d0695)) (q (w 0xa7446748b78aba 0x299e1ee8490919f 0x29a627c83f10a69 0x1ad23fdc30f0ff5) (w 0x1fea358c6b10d9e 0x157446446b58b0a 0x190e1d186428d9f 0x264a3fdc5871169)))) (q (q (q (w 0x1403e48b5873a 0xe741fe407b80f6 0x14e4260407d87fe 0xa6c06f43fd897a) (w 0x1ac4068892681bf 0x12f600a899887ff 0x3dc18a88c50fe1 0x138c4ed44c188c6)) (q (w 0x232652f817a8fe3 0x1e7c09b49278af2 0x9cc35e85e49327 0xb3c15c45e58d62) (w 0x192c035836a859f 0x192e0d985490052 0x15e235ec10f0271 0x10724ccc4fb0626))) (q (q (w 0xdfc20f49db8206 0x26c607c89b094bf 0x1d72535c7ff0ee9 0xc2453585530ffe) (w 0x29be2a6876c94db 0x29b415a4a718ede 0x71446f8885038a 0x119c20b4a7381e2)) (q (w 0xe7c1d2836708cf 0x29d61bc8416874b 0x1d6a53bc5530fa1 0x1ffa53cc4dd09ae) (w 0x29bc4594a7b8612 0x80413a87db1167 0x6dc2a483a50096 0x29b406f81c70562)))))) (q (q (q (q (q (w 0xc2453980f10282 0x1862536c30705f2 0x8040f288b39166 0xe94035814506ae) (w 0x71c15881b70a92 0xc2453980f101be 0x82a537ca6d060e 0xe94035814506ae)) (q (w 0xac40db85490536 0xc1c1848a7301e2 0x29c61848a7086af 0x1124421c3e51085) (w 0x1dd434d87190ce6 0xc2453d8a7d8d5e 0x1e063c08a7b860e 0xe940f282c314f5))) (q (q (w 0x186418383090f02 0xd5c0d98a7314e2 0xd4c0cb81a714de 0xd4e0788a6d028a) (w 0x56c1d0843714e9 0xd4c0adc405147a 0x29cc0788145032e 0x29bc536830705f2)) (q (w 0x3c432583a486a7 0xde423344378366 0x192e184858a88cf 0x1e06297848513f5) (w 0xd841de83b10c96 0x1e042c543b1873a 0xec420b83b9075e 0x1ec41b08467073a)))) (q (q (q (w 0x101451e815b02ae 0xd4c0a1806b086e 0x6cc53886190fb6 0xc1c5368a6f06ae) (w 0x3c4182830905f2 0x1ce20adc42d14e6 0x275a1a9c60d0a9e 0x1c4c3a086a90226)) (q (w 0x27643a343578a9e 0x1e2c1ab86af0e32 0x21841d8c48d0c62 0xee42bb858a877b) (w 0xef421f841706f2 0x29cc10b82751422 0x24dc4d58a03085a 0x6fc15785490a86))) (q (q (w 0xef6078815b056a 0x1f4421bc54f0ed9 0xa644d583bd043a 0x56c15a81bf055e) (w 0x29dc3b743bd81e2 0xd8c46c82750fb6 0x11243ba4619856a 0x10fc3f687ff0d36)) (q (w 0x6840cb88610762 0x150c4d58a030c32 0x56c49b82af0532 0xec61de842d01e2) (w 0x56c50184370eb1 0x1cc10443bd81e2 0x1c644218672886f 0x105c21f83570d5e))))) (q (q (q (q (w 0xabc2a48a0306f2 0x10b443080f1126e 0xdfc1f2888c8c33 0x1ffc3a387650ce6) (w 0x1ac517814501fa 0x207421b8619073e 0xabc14d89ab1406 0x21842c2828f01e2)) (q (w 0x1ffc53e439f885a 0x16141cf81a1034e 0x87449b8a0314e6 0xef450882af0532) (w 0xad40df83b1051e 0xe7e0ad89ab01e2 0xe2c1ce83a308cd 0xd5a1c5c3a500a2))) (q (q (w 0x196c210435790c2 0xf94089837f0916 0x1c643a387650ce6 0x1fb421f83570d5e) (w 0x95c51788610716 0x6840d3813f0286 0xe7c3ee835b0b32 0xa3c1de821d1422)) (q (w 0xa6c14c81bf0762 0x24dc15a85430a92 0x56c50182af1356 0x50e2168a7301e2) (w 0x56e089847b0839 0x1d441abc54f0e95 0x50c0788a030717 0xe8e2a68752873f)))) (q (q (q (w 0x50c3a8839f0612 0xe7e22e85768287 0xe961f8845b0939 0xd221d8c7b71159) (w 0x29121dec32912fa 0x5cc0ba8257045e 0x105a0c1c1850306 0x42409d44378a8a)) (q (w 0x12441d5848c88b7 0x119e35885908757 0x165a245c6b10b29 0x1ac42ce45458d62) (w 0x165635885da8b23 0x175a2cbc6b10b3d 0x1ac42cd459d8d62 0x167e35885d28b37))) (q (q (w 0x250208bc6b1022d 0x1ac43f445d38d62 0x176e35889608baf 0x24f2107c6b1041d) (w 0x1ac400146198d62 0x2e635880b88007 0x2712325c6b11221 0x10b43a3465b8d62)) (q (w 0x17340d846b18d12 0x1754314474b8b22 0x127c0f584ba8bab 0x22444b486608c53) (w 0x894297476f865a 0xc842ed4781845a 0x80a3dbc34b06a2 0x15c23f4c2090052))))))) (q (q (q (q (q (q (w 0x8c40bd48438a86 0x6d443248918466 0x264a46cc3fd10cb 0x85418c49118212) (w 0xe2425f493d8422 0x25862ad81ed1283 0x1db24b4c55d1449 0x1574314497d8aa2)) (q (w 0x2766022838c938b 0x280e25d804f0971 0xff22e4c3890b91 0xdec4394a2586f6) (w 0x21ce2ae84c3059a 0x28d62538a350949 0x1c0a0a3c1470309 0x43c4bf470392fa))) (q (q (w 0x11c44fc842092fb 0x1d643e884a692ff 0x13b4274821b042e 0x86e1bf89f0842f) (w 0x13a617082e90b2d 0x175a276c78b0eed 0x1e0a172c2e505e2 0x14f415647598212)) (q (w 0x1f563ea8a408fa3 0x295432f87c110a1 0xaba428c4710a0e 0x1b242c049f181e2) (w 0x28f6238810f0652 0x11c44bf84b5105d 0x12d60878329147a 0xec24bfc1bb054d)))) (q (q (q (w 0xf8c2474a4588ee 0x26a64d4835094db 0x22b2537c64f06a1 0xe3a414c37f1052) (w 0x85c3754a718092 0x11d4285857a842f 0xa7c09188968dd7 0x122c2f14897880a)) (q (w 0x122e139805d00ae 0x27ba2f1c04d0719 0x167c2e549ef8f16 0xc8c2ca45cb8362) (w 0xcec1b04a738656 0x161c22e8a0494eb 0x29ee017817a94ef 0x1db427184d7042d))) (q (q (w 0x164453942178e06 0x1db607588008e07 0x2006184858706c5 0x212a53ec1f3097d) (w 0x6d410e484b8a6e 0xb1c16483350672 0x6a44004a7f842e 0xcbe197857e9503)) (q (w 0x241a541c09500a1 0x13cc3f182df12fe 0x11e02381f692ff 0xd2a0fbc53f0949) (w 0x127c2524a8582c6 0x1bfc38087ad150f 0x87610b821c9513 0x1ec204bc217012d))))) (q (q (q (q (w 0x85c28847b1842e 0x210610b88408a23 0x20e242cc21710b1 0x85c1884839842e) (w 0xbee10b82fa8623 0x22e23d0c2170f41 0x85c47348b9842e 0x1fde10b87f691cf)) (q (w 0x240a480c2171201 0x85c4194903842e 0xd0e10b83429067 0x2a452c2171149) (w 0x85c485400b842e 0x1fce10b87f29217 0x52008c2170021 0x85c3c74015842e))) (q (q (w 0x266e10b899a8f1f 0xc2a4ddc2171375 0x85c144430b842e 0x231e10b88c68513) (w 0x1f6a3fdc2170ff5 0x85c51647db842e 0x25e610b8978945b 0x28420c1c2170305)) (q (w 0x85c25e4a11842e 0x236610b88d8897b 0x239a10bc21710c9 0x2c31d48658b12) (w 0xb1c023818891cf 0xa5c08f833b0586 0x2a2e1928594808f 0x2a3600580150c55)))) (q (q (q (w 0x7bc13f85151185 0x2a3e1bd841e9187 0x239a4eec1c713b9 0x129a473c0150022) (w 0xac2548c1c309ee 0x1f6a549c1b70366 0x542ff4a9585fa 0x1f6c1b04a978016)) (q (w 0x29742b184589533 0x9d41b887db0fe6 0xdc618488010fba 0xd8c1ae83350fb5) (w 0x240c3ed88be88b3 0xd23eec45905fa 0xba42ca40358102 0x654331480185c2))) (q (q (w 0x67c3324663831a 0x2852331c6630d1a 0x2640554665838e 0x177609085dc8d1b) (w 0x22fe13c82850439 0x5d4041814d0439 0x218a54dc83902f6 0xcfc10e4a9d838e)) (q (w 0x2a5453a433f8682 0x1a3c3b686d694eb 0x22442bb476d8db2 0x2a7e1158578952b) (w 0x5a0c1c14b0305 0x1cc038867101be 0xa7c31d401780d6 0x2a8e14f89689543)))))) (q (q (q (q (q (w 0x2a3254bc011152d 0xcd410e4a8d8022 0x2a9614b8968866b 0x234e41c88d30439) (w 0x2a9e4b485470cfd 0x1b521b8c58706e1 0x116236ac1b31276 0x23143f6445994ea)) (q (w 0x67422c48c58612 0x4640c144598b0e 0x29d614087b08307 0x2402365c6cb06c6) (w 0x2aa618682fd0fb6 0xdc219ac3390669 0x1eb429643719356 0x157447949ab8e0a))) (q (q (w 0x60e00981829557 0x18a2556c1ed040d 0x18a62ae8a3909d6 0x1272557c52507f9) (w 0x872558c58307d6 0x2a5242ec33f10ba 0xb341a0833f1072 0x27ea54ac53f0a8e)) (q (w 0x19fc25d84eb0682 0x274427981f693f7 0x1fa40e9820283ef 0x2ad6144835e9567) (w 0x2ade0d988350d6d 0x1ce2420c11f1081 0x12fa091c1290246 0x13ac25d46d38da6)))) (q (q (q (w 0x2aee08685909573 0xa5c32b8a7f0685 0x22b632f88ac94ff 0x21c255ec9d90411) (w 0x47439c4abf8386 0x145425d4ac18232 0xfb41f9864c9587 0x27f64fe86ae958b)) (q (w 0x2ac2563c47f0c99 0x145c2984ac988fe 0x275e23889d69597 0x1072566c06b0e71) (w 0x43c4fcc47113f2 0x2b460218738959f 0x2742494c0691251 0x13fc10e4ad38b06))) (q (q (w 0x2b5e438821c95ab 0x2b5a468c11311a1 0x9244198a2b11ba 0x18aa515c2070416) (w 0x201451541198232 0x6fc10e462b838e 0xc4415782b50532 0x24a61418928900b)) (q (w 0x1932515c00503a5 0x21ac09d4ad7829e 0x2b66030827110d7 0xdb256dc265069d) (w 0x18ac39d807100d6 0x2b0a56ec1c701be 0x14fc2b1821d042e 0x1afe35f8a5e95bf))))) (q (q (q (q (w 0x1e5c1e988bf1579 0x7ac4b48aa7053a 0x297e035861c92d3 0x462553c0570271) (w 0xfa42494119823a 0x2b861f5864c957b 0x29be030827114dd 0x1c62571c3410599)) (q (w 0x95c1b04ae591d6 0x193e327834a95cf 0x80a0a7c14f02e5 0xd3a574c1b3036a) (w 0xfa61f487c504e2 0x130a575c47b0d5d 0xc845454aed871a 0xbf43d88a988643))) (q (q (w 0x1b2e0cb86cb061a 0x2a2e569853f0e75 0x1abc54cc47b1221 0xa74561821c95df) (w 0x157419f82cd0a8e 0xfac1f884bc95e3 0x2a2c36f81f70ac2 0x20e43c746df95a6)) (q (w 0x42409b478f932e 0x6cc39d86cc932f 0xd8c53a835c95e7 0x1fca53ac19d1552) (w 0x1241c64aa98496 0x242c24c890e95eb 0x2fc16444998612 0x22a6454841c95ef)))) (q (q (q (w 0x15cc1ad84fb0f61 0x27e04f821c95f3 0x2bee3ae84d30ee1 0x14b2025c04b097d) (w 0x1cec3624afd8a0a 0x6cc0dc86b309b2 0x1c463d4871089b3 0x1a3e34784df0d31)) (q (w 0x2afc3ed82170405 0x297624f8a5d038e 0xf2434189c10719 0x14cc29688d909e6) (w 0xa3c57489030a2a 0x270617e830d042e 0x12fa57fc24f116d 0x11c43d34ab99572))) (q (q (w 0x136436647a7821e 0x2ad226cc4df03f6 0x78c55944df8f62 0x17ae2f582a69567) (w 0xa2222cc4590d3d 0x11442ba4995932a 0x2ad627d821c88a3 0x14fc2b189630af2)) (q (w 0x9fc4554b018aea 0x2bc4094838c9157 0x64c0f78ac907fa 0x9242964b039072) (w 0x872582cac30493 0x95412448cf919e 0x28d411284a68493 0x76e1bf81da844b))))))))) (q (q (q (q (q (q (q (q (w 0x206428281d507f9 0x1e94413858106f6 0x258c10e42558f16 0x2c0a51ac53f0ac6) (w 0x2c0e41c83170a2a 0x1442583c33f0311 0x16444004b09867e 0x8dc2eb41d783ae)) (q (w 0x2b52585c3c30baf 0xcfc4674ad58ac6 0x15c2467c57709fe 0x4ea232c4fd08ca) (w 0xecc3864b0d80aa 0x15d456a8578961f 0x2c3c2b84ad59072 0x2b8e0f78ae2961f))) (q (q (w 0x12ec25c81f30719 0x2a7c4384b118a36 0x9944004a9f89fe 0x2c5622e8ad49627) (w 0x1e7e084879f08b5 0x2b8a074c0e910d1 0x19c39c48698aba 0x16be01785ae95c7)) (q (w 0x46239ac2970e69 0x160c5344119823e 0x2bce0dc8af294d3 0x2a224b1c55d12c5) (w 0x2a4c4024a898ace 0xd0e5498342900b 0x1262425c5431095 0x14e454a44998b0e)))) (q (q (q (w 0x27dc00289c2952b 0x15dc2a484170946 0xad423182af0a86 0xdc24fbc31501ee) (w 0x63c49443718612 0x11e0cb80469253 0x29d206ec0dd0305 0x20e446741838b0e)) (q (w 0x29d60dc8a94919f 0x1e6235ec0650d79 0x1ee41a44a958f22 0x138426787628693) (w 0x15e42b18ab48ec7 0x2ad641c87b98aea 0x14fc2b18abf0439 0x188c4134b17919e))) (q (q (w 0x71c39d4b198cba 0x2c76030813c9637 0x27ee0f5855d13f5 0x2c7e29b85430599) (w 0x2b5a563c47d158d 0x2b1c0c481850146 0xd0458f839f09fa 0x11740c98b1703c6)) (q (w 0x1b4416f82eb0d36 0x25a41e985e28147 0x21722f1c9c51472 0x16ca42ec33f11da) (w 0x17c43545a78b4e 0x21ae1f6849c80bf 0x23b60c98ac70939 0x1b924b4c5190719))))) (q (q (q (q (w 0x279a372c4e309ae 0x13643594ad789c6 0x2c5e29b8ac289b3 0x28de24f8a3713d5) (w 0x16020acc1590879 0x151c28282cd063e 0xdec07e84bf07fa 0x1e2c3d28827083a)) (q (w 0x28b2590c4710aba 0x147c57984f308ba 0x9043a54b238b06 0x20cc491821c8483) (w 0x135c26587549247 0x28bc4ec88d8964b 0x1b1246cc2150a2a 0x14fc2ba46c589ae))) (q (q (w 0x2c9e12c8628945f 0x1f9a594c5570eb9 0x1f9e2388393072a 0x16f43c5863d149d) (w 0x11c43f3813d0b66 0x293e08189928fcf 0x1dc244ac4051129 0x28dc5104b2b89c2)) (q (w 0x15243674b2d89e6 0xddc07a841711a6 0x2cbe3688b090246 0x2812598c2cb026d) (w 0x14542994a0588c6 0x2cd620c84309667 0xcd42884b37890e 0x2cb65968b288a23)))) (q (q (q (w 0x1fca59cc4550e0e 0x2caa59dc35f04f6 0x2cdc3a886ef1672 0x2cf62a886f29673) (w 0x240a59fc5510de9 0x2ce25a0c1890132 0x2ce659c89e309c6 0x2d0e0db81b50591)) (q (w 0x19e25a2c5510e09 0x2c4c1a74b478aa2 0x2d265398b138696 0x2c225a5c4e313c5) (w 0x6225a1c55d1686 0x2ca5a6c47f0136 0x2d3e04d81890796 0x2d4627e83730955))) (q (q (w 0x2aa61ae8aa906c5 0x80c3f4822d03a5 0x1414312841a83a7 0x1d7451c89c506f6) (w 0x11344c147e988e2 0x2ce42ab87e89307 0x92e125821c8fd3 0x1c6438387e90ea1)) (q (w 0x29a41f5898a8fd3 0x8c4142880b0ae2 0x7ac2ae8b0115e2 0x21a4275498b8da2) (w 0x28bc2a184bb0cfe 0x2d4e0f5855d0aea 0x127c5a88ac713f5 0xa9c2ab81bb0eba)))))) (q (q (q (q (q (w 0x2d4608486af01fa 0xd2c02e826b0e05 0x16ec301813d06a2 0x1c32381c5ef0ff2) (w 0x127429f849f07e6 0x2d421f9c19b13f6 0x40c39b876b0e06 0x29bc339819b021a)) (q (w 0x1c0e08486af0ee2 0x11544c58b5305be 0x1abc07e87070e4a 0x1b7c594470d8212) (w 0x157420c8b011606 0x262e38384550da2 0x19cc1f984691325 0x11545a982df14de))) (q (q (w 0x157452843f38ee2 0x134c3ae4a5183d6 0x4a4528849f1607 0x262c3b883f316a3) (w 0x1abc38687250832 0x29d452843f39532 0x1c360f5800501ea 0x1dc438380a31605)) (q (w 0x151c5318b108147 0x21741668b4d092e 0x1ce44948069067e 0x7ac2ae88990e1a) (w 0x66c2c184550da2 0x3f40518702892f 0x1de2381c7070b06 0x3d429f849f1192)))) (q (q (q (w 0x4a4091819314a2 0x1c1c17580a30d36 0x151c4fd40a388aa 0x264c18f8469059a) (w 0x66c0f5855d12e6 0x160c3b88a6f0ce6 0x146c1c683fc8e1b 0x140424d839d14c6)) (q (w 0x1bc29f849f0aee 0x4a40918a51148e 0x29bc339819b0e1a 0x7ac20c87030146) (w 0x28e2c1877108aa 0x125c49e86291651 0x1dc453786730832 0x28c16f87070b06))) (q (q (w 0x1dc420c8b510e4a 0xbc53040a38b06 0x3d4464817b0aee 0x2bba24bc4550326) (w 0x1fa438c83f30146 0x2acc48140a39672 0x2c0414785e3061a 0xfce2c384550aba)) (q (w 0x42423d80611151 0x60c3fd86af0ce6 0x28c38c86d1166a 0x9ac53940a39672) (w 0x15443f386fc8a03 0x127c0e488848a37 0x146e28d80a28e07 0x1c361b683690cfd))))) (q (q (q (q (w 0x19aa3f3cb271389 0x2bc44058b1d07ee 0x19ae2c186b703d6 0x19ae33580fd026d) (w 0x6041dc816b082d 0x210c33f825b0f42 0x21a42a385490f2e 0x64c18b8839067e)) (q (w 0x1c120b5c45503d6 0x19ae335867f89ba 0x107c07e8af10cfd 0xdec33585b30f16) (w 0x201c24f8a39157e 0x107e2a886b703d6 0x1bfc3c58a8f1471 0x4244cb854f0b66))) (q (q (w 0x28c2a8841f0d3e 0x165220fc51b1672 0xd4228dc2e305de 0x1652280c34b0a02) (w 0x2a82173c2e705ea 0xcd41618a31009a 0x127c51c8abf0e06 0x83440042f583d6)) (q (w 0x1644106cb490a02 0x28c20f8b3c8a03 0x141445d841a8147 0x28c5a3441f8b02) (w 0x2a52051c0a30d12 0x43c2a886f50652 0x240c4c045958146 0x26ac2898515097a)))) (q (q (q (w 0x1cec1b98585051e 0x201c5448705093e 0x12bc2b3854f09ba 0x16542a884bd8d6e) (w 0x3942f945959696 0x19ae3cc80a28be7 0x16cc3c6899d0e49 0x1654051810f0cd6)) (q (w 0xa9c11083508cd7 0x11c44f7422185d2 0x56c0c186ae8dff 0x1b443cc85b30f16) (w 0x1fa637f85b28f43 0x19ac3d087510f32 0x1af23d0c0a30b2a 0x202e37785f90b76))) (q (q (w 0x210e08789a1026d 0xd8417e82891655 0xc7c19987b31552 0x1bbc1a3880b1482) (w 0x1b4422a8587090e 0x1d443f486bc9017 0x1e842ca86ef1016 0x11aa051c66b0146)) (q (w 0x1544344459586f6 0x28e051866b8cf2 0x1a4235ec5190985 0x6d40f581e7156a) (w 0x8144ec83fc8f43 0x127455885290a4a 0x3c45f8a688a4b 0x105c289838d1336))))))) (q (q (q (q (q (q (w 0x158c2b084bb097e 0x115429b853f0a82 0x1494515838c8a53 0x149624e8aaf1562) (w 0x18a23f4c0110719 0x5aa348c691127a 0x1abc36887030246 0x1344fd416b8e32)) (q (w 0x202e24f8a3914a2 0x1fa20b5c55102d5 0xdcc25f84bb07a6 0x158c2b08417042e) (w 0x1fa624f85370a82 0x2bc4299812913a5 0x2ad418b82790a2a 0x7ac2ae8b010f1e))) (q (q (w 0x15443a8478f88c6 0x150c4c8887290d3 0x1e2c3d288490a7e 0x21ce2a8875c9093) (w 0x2a7c34887e90ae9 0x15d2348c455093e 0x127c54f87e902d6 0x155c439869108aa)) (q (w 0x106405180cb01a6 0x226622a87e882d7 0x4410284031411 0x29441e9824f11ae) (w 0x157451c89c50c52 0x294c3854629893e 0xc0c10b816b0c52 0x22642ba857108ca)))) (q (q (q (w 0x21cc24f8a9f0d22 0x34c06584190aae 0x1a6a0b5c4550146 0x1e3c54643038aa2) (w 0x2b24292847d074e 0x13e42ba83170326 0x220c22a85290ae2 0x294c39244658832)) (q (w 0xc0c59184650aa2 0x32c22a816b0f42 0x5ae43480a301a6 0x1b3a232c0d30605) (w 0x127441c8b0f0a86 0x1b443578193124e 0x11f622a8b4b0e32 0x2c540c98211165d))) (q (q (w 0x154438c86d10d5e 0x1154065846508fa 0x2802232c47b08d2 0x1e5c367447d8336) (w 0x1abc55a81ef0a2a 0xc0c2a887190da2 0x28c069847b08ca 0x1a3c34d446588aa)) (q (w 0x2d2c594452581a6 0x4400a83668a53 0x18a61bb8373074e 0x1a3e22a8193165d) (w 0x1a3c348c79f0d5d 0x1bbc58a80650422 0x14a42a887190da2 0xdac20b45258a4a))))) (q (q (q (q (w 0x44005899b002a 0x4a45764529874e 0x1b3c5a18ac90a8e 0x7bc108855d0326) (w 0x194348868f8a2a 0x1c6436886ef156a 0xc0c22a84190aa2 0x28c06984650a4a)) (q (w 0x35402a85008607 0xc0c2184055819e 0x2c820b5c41902d6 0x9e40e9430383d6) (w 0x5ae59b816a88cb 0x1541068abb0275 0x33c06a86010b66 0xe7c1bc8a608a4b))) (q (q (w 0x125c464817b0112 0x2260c9883911a6 0x1abc0c9880b1605 0x1dc420c846908f6) (w 0x202a1cfc0d30d36 0x10640c98b29092a 0x1e0a24bc0d30d36 0x8321c0c0570702)) (q (w 0x4241c08591149a 0x1dc41cf84970d5e 0x1c643b587370e4a 0x28c06780d50aa2) (w 0x12fa1cfc16b0b1e 0x151c3cb812912d2 0x15740f786cf0efa 0x7cc0948050892f)))) (q (q (q (w 0xd9c03d83870142 0x105c04380830c52 0x15042b0817b0be6 0x1ee467883911a6) (w 0x4a420b837706cd 0x1b3c3be8549053e 0x125c044407b80f6 0x1ee24a819300f6)) (q (w 0x42423d880d0a49 0x32c20c807b0d5e 0x1b4439b876b08aa 0x1dc437780d30d36) (w 0xe7c2a887190e4a 0x1ee051816b0b1e 0x5ac03d858310d1 0x21e243843080f7))) (q (q (w 0x226203dcb3700f5 0x6942ba892709fe 0x694554408994ee 0x1e1c19a8b3a8143) (w 0x4a6187817b1122 0x105c09481a50861 0x118c50285750a82 0x1c64368869b061e)) (q (w 0x34c06584190aa2 0x18f2094c07b0146 0x10c2054c0a90b56 0x106403d81290b0e) (w 0x1ec33f870680f7 0x115436f88068253 0x1ec38381291696 0x4a43478ab482d7)))))) (q (q (q (q (q (w 0x1adc20c845502d6 0x1bd4529869f0de6 0x2cdc37e416b80f6 0x2c320b5c07b02d6) (w 0x4341c0439f821a 0x4a42c18b348703 0x116437e416b82d6 0x116635b847108f6)) (q (w 0x299a24bc1ef1091 0x74c18185350c62 0x11641f982f50dfa 0x1adc20c81eb051e) (w 0x5ac0948b4b0b0a 0x1ee03d87070de6 0x118c2b0840310cd 0x1464512846a8253))) (q (q (w 0x26405880850c9a 0x127c55f88d304ee 0x64c23186d11652 0x1abc2348129158a) (w 0x19842fc884510f2 0x19cc34d899d0bf6 0xca43b8810f15b2 0x64c54d81e70ea2)) (q (w 0x1dc456c86730ea2 0x198443c86af0652 0x118c087899d0bf6 0x211420e86d10d36) (w 0x2924087899d0bf2 0x1c944ce85f9108a 0x75a0b5c10f0aa2 0xa9402a81fd03b2)))) (q (q (q (w 0x1e341de85d10c02 0x1bbc4ce826f0bee 0x15443b587250ee2 0x1b7408780cb02d6) (w 0x15606780d501a6 0x2ad451681e708c9 0x29220b5c5831646 0x2b8447641d3821e)) (q (w 0x1d440b58b2c83af 0x26742fc884503a6 0x1b4434d872508c6 0x43c06980550aa2) (w 0x115444c8ad280ab 0x17e442281d30dfa 0x201c15d849f157e 0x2d2c194810f0832))) (q (q (w 0x15438386f50cfe 0x15603d80a30196 0x118c18785870111 0x1d2c01d813a8113) (w 0x16cc3d383310d86 0x11c436e810f0dfe 0x10640fd80890ea2 0x161c050403b895e)) (q (w 0x9ec54d4089861e 0x217c0c8867306b2 0x1e9c18f83330d5e 0x2243a8830f021e) (w 0x20342d986d108c6 0x1bbc044875108e2 0x1b4434d84630076 0x15408780cb0aa2))))) (q (q (q (q (w 0x33c06a80d300f6 0x69453d403b8146 0x150420b84311386 0x118c50287e30aea) (w 0x16142a8869b061e 0x32c20c80d30076 0x2d2a01dc0550146 0x15401d8707097a)) (q (w 0x15637f88308077 0xd441a583230bb5 0x28608786a080f7 0x28e226845f11cd) (w 0x3620b5c4790839 0x6c36e84670b5a 0x74e0c78a9a81b3 0xeac24882f71271))) (q (q (w 0x7f601d866a83b3 0xca4238878d04a9 0xf8c13787ce84ab 0x7f42178868854b) (w 0xc0e08d8aa285eb 0x15d42b8829d10fd 0x1421decb1f059a 0xfce1c384c307b2)) (q (w 0xbd437e842f03f9 0x2b604a80ac85eb 0x1e8a22cc0711599 0x154439c44658666) (w 0x12f62cb895c88cf 0x15e42b184fb09bd 0x94448144df8aea 0x2442292c36106c6)))) (q (q (q (w 0xa3c1ad45ad81a6 0x17de2798a368ba3 0x137e231819109bd 0x2d3c0c088210311) (w 0x103c252466b8132 0x19fe279849f0fc6 0x1ec42a181bf0559 0xc2414785d115f2)) (q (w 0x199e3c686668d1f 0xd12348c0610ce5 0x270a350c2110426 0x2ec0bf4007800e) (w 0x17ae2f5813c8177 0x281a361c2eb01a6 0x158431446df88c6 0x14c20fbc9d103ee))) (q (q (w 0xa24565477d87ae 0x1ee23c7c2fd1206 0x1cc410e479f9206 0x14fc2b18abf117e) (w 0xc24156473189e6 0x1ca23d0c1b3036e 0x1cc40fb472988f6 0x61c062815c8f47)) (q (w 0x150c15640c58312 0x57618487ed038e 0x5e20c3c0bf01f5 0x16cc22d415f82be) (w 0x6f4361445b9486 0xe9e1d3836a837b 0x1d8c37684c90dcd 0x116e194845a8d87)))))))) (q (q (q (q (q (q (q (w 0x16cc1fe878b0b29 0x43c43a813b03aa 0x1d8e4cc89228b2b 0x137a3d3c27d1205) (w 0x69c46344df861e 0x84413f80248f73 0x1ede28d87b68f9f 0x202e1f084470925)) (q (w 0xc94130c261069d 0xcac13047b78f6e 0x1f8c18489e284c3 0x26d44ca8afc9043) (w 0x13cc2a886d70612 0x11c4410843f0d66 0x92410c6e50db6 0x2082012c0b1045e))) (q (q (w 0xaac20b40b189c6 0x2c143f8422f920e 0x1d8c11786290a2e 0x14dc27986b30dae) (w 0x27442b085410a7e 0x1c02155c5510fc6 0x15443f185f7099a 0x144c58242ab8556)) (q (w 0x18a426c87f10ec6 0x15042b082ab045e 0x27443f185370a7e 0x2bf42bd42ab89e6) (w 0x26a4318825f0f4a 0x10fc16f8471091a 0xdec25c87f0899b 0x11c44da850510fa)))) (q (q (q (w 0x133446a85370a7e 0x13cc05882ab087e 0x138c37140b18dca 0x872058c0b10557) (w 0x2c456b44cd84fe 0x17de07888408163 0xd441a5826b0641 0x17562ea844a84d7)) (q (w 0x245a359c0670289 0x16c44546e380b6 0x20863d2894680b7 0x1bda2fbc55d0bed) (w 0xf1458c46f784fe 0xf162388491128e 0x2106177826706a1 0x2c436d858513cd))) (q (q (w 0x141429740b1890e 0x13cc24f82250af6 0x1b6e23884ec844b 0xd962bd824506c9) (w 0x1c02058c4e30161 0xa8c3b648498aa2 0x89637387d3044a 0x20ca373c27f0cd5)) (q (w 0xa5c15786511556 0x234436b87df0db2 0x28ca328c69d0aa2 0x2ac40f806703aa) (w 0x9fc28a83ef0db2 0x20cc4dc86cf0132 0x8ac51b85af0552 0x127c25289eb05be))))) (q (q (q (q (w 0x872033c19509e6 0xfbc28987cf0f02 0x158c2b086290136 0x27ac0ca80670aee) (w 0x13cc24f84a506e6 0x1b6408c8b0880cf 0x18c45a586c704aa 0x19c3344119893e)) (q (w 0x1234248843f07ca 0x12941bb86510232 0x13cc26c87f1093e 0x19e27180b10dca) (w 0x58446885510ed9 0x106c32082248457 0x46424883dd0722 0x1364058822b0d3a))) (q (q (w 0x12941bb84af02c2 0x13cc03387f1093e 0x2cdc56b84e30dca 0x14543cf406788e2) (w 0x12341ee843f0a66 0x2b6a058c5850922 0x466135851b064a 0x1adc38285850d95)) (q (w 0x1c7a112c1430d3e 0x146c135422b8286 0x9fe2c2868e84d7 0x24ea192c54f0d05) (w 0x153c3aa441b838e 0x19460fe86848c83 0x119638a84650d55 0x121c0ad85510449)))) (q (q (q (w 0x270433f415b80ce 0x56c2c284d70e7a 0x119405886310f16 0x161457486cb10c2) (w 0x194420c851f051e 0x13742658b4500ce 0x132c424415b967e 0x56c099803b044b)) (q (w 0x119626e871682b7 0xebe1d983af0949 0x12443118391104d 0x9543e986310cba) (w 0x1544379870108e2 0x1a0a0adc4cb02b6 0xc2446e422b8456 0x2b740e38b1b0cfa))) (q (q (w 0x50c390422b8456 0x135c11543918d0a 0x8ae0ad8067090e 0x18c409d83950921) (w 0x43c23886ff0b66 0x28440780b08ca3 0x1c5413f828f08e2 0x8ac32886b90e16)) (q (w 0x2c6265815b00ce 0x8ae3428add0c81 0x124410483e5002d 0x954417863103aa) (w 0x196412f854f0d06 0x296403384710652 0x132c0ad80670456 0x2b7439e40178162)))))) (q (q (q (q (q (w 0x56c03380170cf6 0x153c52c8712802f 0x2c400b8acf0e2a 0x5e0ad80670996) (w 0x1c8a058c4af147d 0x1ff2115c14309ba 0x8ac33b867d14ba 0x1892058c0b10722)) (q (w 0x153c3ad841d0a42 0x11c437f86310922 0x121c03380b1021e 0x1c8c3668a5c8163) (w 0x1342115ca3f09ba 0x56c033822b0162 0x297c31540b1802e 0x95626e868701be))) (q (q (w 0x29e451f8703159e 0x5c058846500ce 0x132c38a401782b6 0x56e26b86948163) (w 0x2cca13fc4cb0e41 0x178a1c8c76304f2 0x132c380441d95e6 0x1486265868489a3)) (q (w 0x20cc45f81e30405 0x8940e38a9d0602 0x5c0338b2515e6 0x48438642258a3e) (w 0x2a9421883030d8a 0x121c20c88070e6a 0x10740338017044a 0x19c20c851f044a)))) (q (q (q (w 0xc0e51f8225802e 0x177220ec22514f1 0x13455281fd0fce 0x271451c83d3071a) (w 0x5c1128303083a 0xc9200bc41900ce 0x5c1ab4067885e 0xc0e2a786a8844b)) (q (w 0x146a20ec19b0939 0x19c11245dd87fe 0x178e3d086b680cf 0x9aa312c0f90c5d) (w 0x2b4a315c13707fe 0x147c57984550f46 0x2c9451f862f8b06 0x5c3f884cb0e9a))) (q (q (w 0x12ec027838c8c83 0xbd4320404f8972 0x23fc4914651802e 0x22042c846599066) (w 0xee42bb466987fe 0x19ee2a7860c8cef 0x1d8c1c883eb11b1 0xec36285831332)) (q (w 0x29e437280670266 0x89422a86410832 0x15dc25182b280cf 0xaae00b82aa844b) (w 0x194452c84dd0e9d 0x190403380170556 0xaae5108ad6802f 0x2b4c2798249162d))))) (q (q (q (q (w 0x20cc56b8583093e 0x194422a80670c82 0x5c22a82ab002e 0x812155c4d900ce) (w 0x87446b8797049e 0x18bc1154205842e 0x19c00b82ab0ca2 0x95419487d4842f)) (q (w 0xd9a115c46505be 0x14f414d8299040a 0x1fa41158224840b 0x85c22a841905ba) (w 0x199410280170c5e 0x1c0c55f8651038e 0x1904033849f0556 0x8ac2ae854a844b))) (q (q (w 0x199410284a70ad6 0x8ae24f8abf038e 0x1194065884304a9 0x894206822b153a) (w 0x194433287030c5e 0x190403380170556 0x13745794017842e 0x1c9200bc067002e)) (q (w 0x166c2f040678b0a 0x131c3ae421784e6 0x1d94115c017044b 0x25bc3774255802e) (w 0x230c0e942ab802e 0x103628d834a8723 0xcb438c85f70d5d 0x19ca26cc6d10652)))) (q (q (q (w 0x12422cdc3e51182 0x68c24e45e18c72 0x127607c88ee8347 0x1da22fbc5131209) (w 0x1374374876114b2 0xa22317c4e30996 0x23a445c890105f2 0x190600b871c8c73)) (q (w 0x15e2328c5510df5 0x1d1a332c4fb061a 0x19fe37d867d8aa2 0x242a342c4c90ee1) (w 0x7f412a468f8fba 0x1a3e2c382558d1e 0xc240e5833506b9 0x274436146959276))) (q (q (w 0x1a3c34a81fd08aa 0x240a347c5870fba 0x161c2a18537117a 0x1a1634287648d3b) (w 0x5c22a869d1442 0x1a3c2c3869503fa 0x1b4212ac58704aa 0x125c32c468f802e)) (q (w 0x1d9417a8a171276 0x1e743c185b306fe 0x19cc22a858700c2 0x11ec34481090356) (w 0x5c24383470f66 0x232a12ac68f04aa 0xa542cc82c50a6e 0x72c19a835b132a))))))) (q (q (q (q (q (q (w 0x24ec14b83090b0e 0x12642b386d50ff6 0x1d0217ac5670daa 0x10ac3a344978aae) (w 0xbd4215867e8933 0x106c32842f584aa 0xbd412a84990856 0x1d042a7874685eb)) (q (w 0x10ac17a82550837 0xbd61e9853084ab 0xe3a12ac42f04a9 0xd9a24cc3c90022) (w 0x4da2ccc12f024e 0x1cba00dc13b0036 0xc343d846518652 0x196619d87c8861b))) (q (q (w 0x5562b182fd02a9 0x84e10982150529 0xbf60e688df1109 0x102414f81270191) (w 0x19fe11c82b88813 0x186a306c5570c19 0xbac3b7468f8a9a 0x1de03b81448d2b)) (q (w 0x16ca34ec2ed0edd 0x86e06981370436 0x1a7a354c9710dc1 0x164e37986790b26) (w 0x289a355c0170df5 0x1b4a35cc1b3036e 0x1b0e0dc81b5001e 0x6e60dc81b3094d)))) (q (q (q (w 0x29ca362c3c9071d 0x137439c46cb9346 0x3c00980090da7 0x1aee2f186ba8dab) (w 0xaea36cc12d10b9 0x1b242bf45f58bea 0xd743fb83628d93 0x1bee34787388dd3)) (q (w 0xede29f83b70ced 0x19de03580710c3d 0x9ae080866904d5 0x11161f084450925) (w 0x2aa2fbc3830bed 0x12921e7c0b5079e 0xf7c446470189ea 0x169c09d446f88de))) (q (q (w 0x288a0efc05703be 0x224c0f5821d05b2 0x156c0938963053e 0x3262a180c88b4f) (w 0x1c3602b803d0275 0x2a025c04b1365 0x372389c461089e 0xc6c0bd40dd831a)) (q (w 0x1204314417382e6 0x16bc1df84ac8637 0x25d430043bf811e 0x1c864ac851c8b5f) (w 0x1c8e1f2886d1639 0x1c2239ac00501f5 0x9f417d47558a9a 0xbee42c81911172))))) (q (q (q (q (w 0x2652355c6ab0ea9 0x5c23adc27d1206 0x156c2fb4171829a 0x18a427a8a868bef) (w 0x1da659884928ec3 0xccc2c983951435 0x1bcc0ea850508ee 0x49c47284b90d3e)) (q (w 0x127c2ad8427024a 0x261455186f2824b 0x55c064843c8b27 0x104c20786290902) (w 0x2a243aa40c98802 0x164c34f80c90827 0x2584381863b0bee 0x10b433c849f0e0a))) (q (q (w 0x15c42c286f4887b 0x1eb43e98adf0146 0x18c43d2854d0e12 0x135c21e83950922) (w 0x4942fb855b0996 0x18ec54885a70de6 0x138c36b89610e06 0x134424f84dd0e0a)) (q (w 0x11dc21686b7114e 0x135c20980c90d3e 0x18ec09285f70996 0x138c36b89610e06) (w 0x134424f84dd0e0a 0x1bf2051c42d114e 0x10a2051c0a30856 0x1512064c12d0abe)))) (q (q (q (w 0x4f2092c05d00ae 0x7602c80a7003a 0x9202cc5850eb5 0x29e13d81990132) (w 0x1e7a209c4770921 0xd942bf443d8b0a 0x13460c786d886cb 0x122623a83df0911)) (q (w 0xb2226bc3331435 0x15c62af829f024e 0x164e23b83330b61 0x53a006c00d0e69) (w 0x26940ec414f889e 0x169e0ab891a83b3 0x250a051c0a30e0d 0xca4399463b86ee))) (q (q (w 0xb4c113824a8cf3 0x1a040698692844f 0x3fc08285448497 0x22dc12c82cc8d27) (w 0x24da34fc55d03de 0x31c47c42d385a6 0x23e2061c0c305a6 0xb5c16c8937017e)) (q (w 0x127c2ae80c30a96 0x39c15940bf852e 0x72c25382310187 0xa5c24f81ef043a) (w 0x2bda063c0bf0026 0xb4e2ae80c7052e 0x72c25382310565 0x8c4478821c8463)))))) (q (q (q (q (q (w 0x2fc06384bb05a6 0xa5c24f855d0026 0x31e2a68748817f 0x42118c54d0e8d) (w 0x152c20186290e02 0xe3402682cd05b2 0x279410e8297096e 0x1574361849f12c6)) (q (w 0x73437d42cd8a26 0x22141b342d383e6 0x13cc16942d78952 0xb3425f81f305ae) (w 0x1574361849f017e 0x7cc16b894b094a 0x2fc24f82cd097e 0xb5a166c55d0d86))) (q (q (w 0x12e40f98369039a 0x1b0c05f849f0976 0x1b4c30e42d38aba 0xda616b81cd05b3) (w 0x19b4026869f09d5 0xa5c24f836903e6 0xb4c2ae86c3017e 0x1ce2166c2d3059a)) (q (w 0x71c0e685ff09c6 0xb4e24f80bf05ae 0x1b4427182030bfd 0x1b340dc84bb0a4e) (w 0x240d981b50daa 0x157424f80bf05a6 0x15741c48a7c817f 0x127c16680bf0373)))) (q (q (q (w 0xb3636a86cc817f 0xb4e00b854d0ee5 0xb5e00b854d0de1 0x1dd225bc6290949) (w 0xa743fb44eb8aaa 0x152e07386248a4f 0x84c14a824d0189 0x84e069813c818b)) (q (w 0xa561ce83a10909 0x1216371839f0a89 0x1b4a08ec11d0d65 0xad40e682af0536) (w 0x68e1fb81a28bff 0x9162bf82450af5 0x152a30ec6d515e5 0x67c074454b81e2))) (q (q (w 0xbf607c82fc81d3 0x552312c12d0cb1 0x157c4aa4155866e 0x187630e8730866f) (w 0x2220dac1b50a49 0x161426f408988ba 0x137e29b8ade88bb 0x29fa25ec4e70979)) (q (w 0x14dc51a44e79526 0x19662c2878e8a4b 0x11ba31cc5890c71 0x9b402f446f86fa) (w 0x8be117857880bf 0x812336c3310cfd 0x42c0ef41b7836e 0x816265876683bf))))) (q (q (q (q (w 0x1a5a178c2f11391 0x13743b9467f8996 0x1a7e00582d88d2f 0x135a359c4e30de1) (w 0xcd416244d788ee 0x1ade092859c858b 0x1afa361c8391415 0x71c38446bf8652)) (q (w 0x19e2366c5510ffe 0x18f441046798c12 0x1dd2369c5b30b7a 0x1be43ff46d58d2e) (w 0x50a36ac7750daa 0x97236ac6d5085e 0x1260f883fd0092 0x1dd236ac6d50d65))) (q (q (w 0x3c436a46b38d66 0xbf40db46d58eea 0x81424f8a150562 0x201410887ff0d9a) (w 0x1dd407886d50d66 0x1ace3048732836f 0x204a366c1950239 0x118c4a946d5852e)) (q (w 0x1b66032877a8daf 0x1332122c4710489 0x19e433044cd8516 0x1ace359863c8cf3) (w 0x180430387c11041 0x19e633c85a28de7 0x124237ac083111d 0x28c35546f987be)))) (q (q (q (w 0x42421040a38e0e 0x8ce11988e08d57 0x2a9a0fcc04303f1 0xf5453846fb8216) (w 0x2cc1da808e8dfb 0x9ee108827b1182 0xed618f88610b61 0x86602c82190511)) (q (w 0x6a41848a8106e2 0xa3c18482188e03 0x1c0e3f1890e8433 0x1cfc1b181970769) (w 0x1b0410c835b0e02 0xc242c28703087e 0xed636087010286 0x8c61da8231036d))) (q (q (w 0x28a1dac5830a55 0x298436f452b9166 0x1c1618480a28e03 0x5c10247078aa2) (w 0x1cc607389508e13 0x1ec445981cb0569 0x127c4f24733867a 0xfb432180b28e6b)) (q (w 0x190e227889c87db 0x289a3aac85310ad 0x8641b1475b852e 0x39416c43098612) (w 0x192c4d240e581ea 0x1db63ca892a8ecf 0x1dce2d9878d1255 0x14340ee8933048d)))))))))) (q (q (q (q (q (q (w 0xb620eec331047e 0xb0a11fc12f024e 0x31a020c0430082 0x1c0af424784aa) (w 0x150421d82db082e 0x6dc345400782f2 0x5e61d585d482bf 0x1d0216dc0170e7d)) (q (w 0x200403d4331802e 0x1eac246407b84c2 0x1dee4ed84848877 0x10a219cc33911ed) (w 0x20aa3c0c3830906 0x1b623c7c4770f8a 0xe0c1fe479588ee 0xa6c061479f8a26))) (q (q (w 0x28c07b89ae8187 0x112417987548f43 0x199c31889e88f47 0xf8c23885e08ccf) (w 0x1eae3d286468bc3 0x28a3d6c1990311 0xabc05147b3919a 0x199e1f18666855f)) (q (w 0x100c4fa82a90aed 0x26fa154c561089a 0x2c1d347c9821e 0x1bfe37f8888874f) (w 0x1a7e00a80110d3d 0x286a049c5a90125 0x296c43a45098a12 0x1f3e4fb80a28b53)))) (q (q (q (w 0xe9a07bc0f70145 0x143c50d43a78022 0x17e42dd81388fab 0xccc41d84128273) (w 0x1dcc09b441388ee 0x1cb6073872c8ee7 0x562266c4cd138d 0x28a0acc4070902)) (q (w 0xfbc32c4307860e 0x72c18282ac880f 0xd843d3835c8fbb 0x1fc42fb86e48f4f) (w 0x9144a286168fbf 0x53c294424594aa 0x2044a1863b06ea 0x2a1a294c18f0e26))) (q (q (w 0x28a30bc4f30c52 0xa6c05140eb81d6 0x1c4e276881a8537 0x882332c5850cc9) (w 0x6fc05147e781a6 0x1e263c480a2837f 0x28a156c2ad0145 0xbe405142b18562)) (q (w 0xc1618280a285f3 0x28a078c0f10145 0xad405142b38566 0x3ee15180fa856b) (w 0x28a079c0f30145 0x39c05140e381c6 0x3e607c80a281cf 0x28a0e2c1c50145))))) (q (q (q (q (w 0xa8c18c4297852e 0xa6614c80a28633 0x28a17fc2ff0145 0x71c05143018602) (w 0x72e0e580a2838f 0x73a0e6c1cd0145 0xc5405141cf8546 0xc4e18980a2862b)) (q (w 0x28a3f4c8630145 0x20d405143118622 0x195e32b80a28ff7 0x28a3fec8330145) (w 0x23cc05143438686 0x201e45280a2900b 0x28a407c8dd0145 0x2474051481391be))) (q (q (w 0x4c609880a29037 0x28a06dc0db0145 0x24dc05143bb8776 0x20ce49f80a29043) (w 0x28a41ac9bb0145 0x284c051430b8616 0x1fb63f680a29087 0x28a41fc83f0145)) (q (w 0x37c05142dd85ba 0x1f663ec80a281bf 0x28a0a1c1430145 0x26c405144c18982) (w 0x1f463e880a29093 0x28a42cc9350145 0x11c05144e789ce 0x217655580a2808f)))) (q (q (q (w 0x28a431c9dd0145 0xdc40514867953a 0x21a64e680a286e3 0x28a432c8650145) (w 0x1b1c051486d918a 0x21ce58d80a28d8f 0x28a43ac9f10145 0xa8c01d415d82ba)) (q (w 0xef615183bc8077 0x28a117c22f0145 0x136405147638ec6 0xbf617e80a289b3) (w 0x28a31cc6390145 0x18bc05146b98d72 0x7f615181fc8c5f 0x5ca0c3c2a3030d))) (q (q (w 0x1fac05141738546 0xda61b480a28fd7 0x322a5c54b0145 0x17fc051400d8546) (w 0x127624e80a28547 0x28a05fc0bf0145 0x6dc05145ff8daa 0x1b5636b80a2836f)) (q (w 0x28a36bc75b0145 0xc24051415f82be 0x8c611880a28613 0x28a399c7330145) (w 0x1cc405140c38186 0x86610c80a28e63 0x28a381c7030145 0xaa405147358e6a)))))) (q (q (q (q (q (w 0x1cb639680a28553 0x2d2051c7dd0145 0x2b943a3475b87ea 0x21e603082128fbb) (w 0x15342e887050e91 0x1e743c8831f0aa2 0x6ac0ce866f0f92 0x91c38787450b12)) (q (w 0xd8c38380c6848f 0x1d141478589048e 0x1d142a88230848f 0x8c412386808463) (w 0x4e415e42318dc2 0xa6417f82b28273 0xaf6053852a848f 0x9f40cb895900ed))) (q (q (w 0x874047831d0c9a 0x20fc16a814b02ae 0x1de39c86d11582 0x1240e683730816) (w 0x1d9428289eb150e 0x15a43bb857b09de 0x18c432a878b0f4a 0x9f4238848f0c66)) (q (w 0x50c39983050a56 0x154c3ae85670da2 0x15543f086b1090e 0x1c62024c2df0d12) (w 0x1d92047c0bf0b46 0x1d742aa808f143a 0x18c43c587a50aa6 0x112402487250926)))) (q (q (q (w 0x1562024c6b10d36 0x202c22185d9098e 0x1dac42687bf078a 0x1e2c318837f0e6e) (w 0x1d7442c8652811f 0x23e047875082af 0x18143c585b70ef5 0x2104539427d8c02)) (q (w 0x17642f8827d0696 0xb56223844308e2 0xe7c2a283ff149d 0x1b8c1918a730b3a) (w 0x1b4c1a5884104c2 0xb5623882d50de6 0x18f417b83ab0ba5 0x16cc2de86d30f4a))) (q (q (w 0x293a17fc2611082 0xbfc242431d819a 0xc7439b876b04fa 0xbfe192868884fb) (w 0xaba192c1930749 0x10ac3a4439f8e0a 0x14f415843a58ea6 0x102e2c287a687ff)) (q (w 0x123e099854d0d61 0x16143d3830d1171 0x151614d8894861b 0x218a2acc4e30e8d) (w 0x132c3a1457b86ee 0x19dc2bd861f155a 0x156437081c701be 0x18e22acc0f10e8e))))) (q (q (w 0x13d4012457b833a 0x14ac18388e304ae 0xfdc0d5880706c6 0x1e4442f866f0526) (w 0x1a943e483330836 0x1b8438786c10af6 0xd6c10c80c6804b 0x1c1406342198d82)) (q (w 0x8d41b9808a818f 0x72c07c85470956 0x1ec439980a309ee 0x31c45c821906aa) (w 0x1db435282fb0616 0x1b04012873f0d52 0x1d1433e87470e1e 0x4b))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(3,41709335863394956913749609676515999884),(5,119860593524869),(6,702645114753835061),(8,119860593524871),(10,119860593524883),(11,16979533911),(13,153933305790469),(14,84634842762101855451463685),(18,633889984766727043359760367641),(26,59243416400319521383055493),(29,9335092916379678318617),(32,104465886683271),(35,67102504256075472540213300),(36,4888528703875459722763637132754968),(37,74357461319984127709347991),(39,9076870067985174937806),(42,4169401061505099030553),(44,9335137994714264248482),(45,1261037035473543173),(47,2398355975300804952081),(51,1157564208629350464),(59,188590803465250662507140981372994252901920467154042932),(61,14906410421716555046953),(62,131956429430928),(67,14362542177),(68,1139534413736198301),(71,849294571223351787949379715101),(73,14462598659850004193286),(75,4422080338314117699579800034803847),(79,6862963503626974257287),(80,819741999438700567),(83,515044718680813029445344657553),(84,13023761630398553096200),(86,62870046294216368882516103),(88,126456051998774),(92,19949194611138482535448580),(93,28412155085388391460806675),(95,127008962437172),(97,103365100068916),(98,326707962743019720652619255306788776673424),(100,8191322758108935544991),(108,1033125766064871907334),(109,1139516820878950452),(110,8191345248066774179987),(111,1031417233669251124),(113,86321663205428),(114,131951932645510),(115,10000425012),(116,8117414155484079988869),(117,86321931657268),(120,10268876852),(121,86321663090740),(123,10537312308),(124,10000310324),(125,5756068780064155664437),(139,212945636025492529259076435972),(140,122113314206249757130022941),(142,5903674260050381250695),(145,824246153117728888),(146,1787965337627672585),(148,1139532766213562525),(152,7896012694752540540980),(156,2029312998639262662664),(161,1008912430745722932),(163,8191210140627843072027),(167,8080394567646874599564),(170,9334921798841399500947),(171,6752197464741865357364),(172,9224362949183750496415),(173,125354795540508),(174,77380587539282838114607156),(175,138546787024920),(181,188022595969046),(184,56826413324834500674486412),(185,5111711971772292256281481385705525),(188,58488547095799759462933123253595029532),(191,3468280650071825137689),(193,9335065917327406284959),(195,5756068781163868618805),(209,77380144799411771899355281),(216,10847144907794660253702),(218,9445872482559699771552),(219,138548733771828),(220,1040455773166428295),(222,30527775260712291088408584),(223,95119098552372),(226,92919806599220),(227,125905424130100),(229,125905692565556),(230,125905155432500),(231,774711505958502453),(232,1026915284316102788),(233,626464157218677831915835392145),(235,5192893613643958084435200611426424),(236,119696643127111071736283165),(237,3800466176181140906025),(238,15681453008141989371951),(239,56628540022791),(240,1459221259950268420),(250,819750800968704134),(251,9445872508951536042190),(252,1035927981531652233),(254,1139537709519003701),(258,138553901154425),(262,14906410425567597305909),(263,307041168527758110209454997532),(265,1261037034668236808),(267,277330607474187983474303238160),(269,3800421121490753363990),(270,102266259734690),(272,11807303351597028188180),(274,15301804135),(275,105016045478050),(277,139103522578519),(279,633901773380099974109601497140),(280,68009973429047694818197544),(281,130302598029444),(287,1080982120351064196),(288,274853518764904977228000968708),(289,175926222970928),(290,520009944958900858198947247677957363826754),(291,842263300809064500),(292,1153054011597119655),(293,7895909108658213396501),(298,139103321989303),(304,175926222905385),(309,3568500366793346693032449944603238202729488390),(317,3914977999496187675971710406951044),(318,8052413747579061154962553893527577),(319,126456723087424),(323,869296994543140880),(324,1085473625552068770),(330,123160269340877),(331,12282388532),(332,12550823988),(333,12013690932),(337,8449455543861774262324),(338,4169401061503622676521),(340,626472017524212379006811807796),(341,139103523110999),(342,103366039732276),(343,103366039601204),(344,97867541938228),(345,846774597487591476),(346,103365100077108),(350,4219246335433220278669468278857780),(351,1396146124343336982),(353,104465886920854),(354,74356059173768746019111074),(357,2892057),(358,1966243),(359,1396149423549374502),(361,131949516423255),(362,17614238568164833406926900441416704025),(363,92367097618472),(364,131951194325124),(365,1139533865389334624),(366,1031424931324395572),(370,2535563670948496279326200072478766),(371,14905446626656480772125),(376,1441220604597739537),(378,77380144848943670346965168),(379,193520556793885),(380,106115557187636),(382,15369019444),(383,15302066200),(384,139100906020916),(385,125354929758238),(386,106115557072948),(387,106115556941876),(388,77380587593311188155629620),(390,9335137974920974434463),(392,851275997957562420),(393,139100905906228),(394,139100905775156),(396,7084401006900166230069),(397,8449613206687204286623),(398,423386195674996755),(400,14905446628856175190060),(402,77380144799411770892738717),(403,1441187618913443871),(407,210013029621815),(408,1139536064412590180),(410,869299743725289634),(411,7932955736241568268447),(412,1040437629077045423),(415,860288145685758111),(417,9076662876008936013876),(420,423374103261970480),(425,125354124558468),(427,125359358943328),(434,14094960851357212065870),(435,887298196832829572),(436,72543998803566095483584564),(437,950348591616016516),(438,124804368744580),(440,9335065917327406268468),(444,125358017388676),(448,51682885181447),(450,74357129229057803783684231),(453,15302656096),(454,117661570228358),(455,126457663250566),(456,42041723999407240355317562715971682449),(461,15053020595190753755202),(463,1139516820543406132),(465,138553498476640),(466,138546787385430),(467,981900731069595794),(469,193520556818509),(471,125909249695949),(472,508963389252026448),(474,9335137999664482885840),(475,1139535514053419196),(477,68916889231285581740482612),(478,348491185552425198702022601020603205074997),(479,8449383495065305981060),(482,193520556761167),(486,1153054011597381808),(487,7637744768020833730696),(488,554661822473859659052858130574),(500,4169401061503622692881),(502,4564054720894298257203219592708231),(505,609136323133350497794323972231),(510,130857387475110),(511,135800693096500),(515,626470506366829754536063942801),(516,968374535534575763),(517,9335137974922853499040),(518,122113314174702019548659741),(521,53331683106847),(525,15302574166),(526,77379554490089513994674321),(527,7748727293939270622022410609287230),(529,3468379737509561810964),(539,124809335308436),(541,495449291633688638),(542,9335137989766461898914),(544,563003285842878486),(546,193522435891277),(552,9445872513898667016349),(556,761192459464155256),(557,3210026233039891406856),(558,9335137974920974426269),(562,131953610137654),(563,80273342496821),(565,1540278906014588953),(567,53332153065494),(574,76473450434700800018342033),(578,983009019209995691254937231378),(580,193520556802127),(581,18610530701354691351287750754771795977),(583,10268680278),(587,125358687567925),(588,1035947775090065607),(590,125906027847732),(602,3800466176181140906009),(603,1062975421309206734),(606,33854018585804027250196524),(608,140754468184116),(614,596749969941091719748711989381),(616,549710363957796167558068674705),(618,15301746729),(619,495449290693861407),(620,8523084878771860791348),(623,76473819441644812828483746),(627,1107986123714625588),(628,15089914069593136472110),(629,16912416821),(630,227056064118871),(640,6490650879656382514373764449353732),(641,1135039063399170220),(644,4169401061504629465150),(648,8523265057398753345686),(653,14905446628856040898589),(654,131407076245678),(656,126454038732824),(657,15680241429891399680048),(658,76473819441644813566705826),(659,860288146155643045),(660,64987363579003348823711877),(661,869298643609600052),(674,5866771763054439981108),(677,81922609283096),(684,1031441972680376372),(696,118209782268051),(701,8892344059557907259444),(712,1823994134176776196),(713,53332488413215),(714,71939609054679745840750600),(715,1842030525603495980),(716,7932987261437885997188),(717,472945991415212087347591782481),(718,1783483730447679532),(719,1769972931565568044),(720,23019110462),(721,1720428389808480311),(722,3547445),(723,8080642276071874658451),(724,40878264097695866566059376236701097992),(725,3547409),(726,3468379728164115685401),(727,176477925023799),(728,53332622934078),(731,3449113),(733,3514649),(734,3547417),(735,3318043),(737,3416349),(739,3547421),(740,74357461301979076927676551),(741,262474118076930293647676858374),(743,3350823),(746,307041169708493860410606764060),(747,433311053604868139712348897324),(748,14942340130748496445506),(749,14905446628855839596585),(750,2150098845719558013830939430526982),(751,3252549),(752,508960090045816887),(753,139101174259764),(754,18610368442077862137924355328336510980),(755,11252991316006586122306),(757,2213847999418284015624),(758,3449141),(760,14610298737421724516418),(761,8117414157133750182035),(762,231451358846998),(763,1085494519158989007),(765,3547447),(766,1261038134314082312),(767,968374536339898420),(772,3547457),(773,3318109),(774,1026900988382969909),(776,3449161),(777,3481929),(779,9335137995816192131278),(780,168797668150216573936684183442075429158916),(781,1134987379439861884),(782,77380587638373577205080233),(784,227055460081734),(785,3449175),(786,968380035039117471),(788,125908712800453),(789,3568500366793346693032449944603238202729480198),(791,1139536607927164980),(797,1031445275376517253),(800,1139528366354800704),(801,8080520668986331078804),(803,210014103412791),(804,59546533321462762991394950),(805,14647012062339038109700),(806,119860593524856),(807,2398355985746165399560),(808,35738154885142),(809,824242854582845560),(810,3416445),(811,97868145918004),(812,626470506366834265832541364386),(813,421967749342159459622661945971799740268548),(817,725163654659670032),(818,1139543211641413805),(819,4169401057655331938335),(820,122414069709916001290829830),(821,37222724788103240020365959704943403144),(822,170427993694255),(826,5829855722268025618455),(828,3579060199205053472785),(829,1026900988382969977),(831,126454307168284),(834,16108011640),(838,53199193144132843315757192),(839,1134987379439861881),(840,79172890468361),(841,14647012049144898576388),(842,436884901539864605),(843,138554572243065),(846,563003284097769503),(847,131956026753228),(848,105015575683230),(853,12617996332615759814681),(856,8053768216),(857,1589806406750773265),(858,1139543210634780829),(859,262463237744553761984097697801),(860,10939998260),(861,139099160182836),(862,74357461319989076585472166),(863,463918594737496086),(865,9335178530957926088861),(866,126457864577158),(867,1139536614974136372),(868,51681207705622),(869,262472608284849956900842233900),(870,716156463324733575),(871,1040432131183337631),(874,1139528916379344948),(875,100616321048628),(876,3579091739244912386068),(877,227056064143447),(878,67),(879,1153060609606557853),(882,15302197369),(883,40047537162667575893057693577821429896),(884,9445602263833949544608),(885,210013633912911),(889,21542740047),(890,72845455256526777952116878),(891,8892393620047616401553),(892,193520556818511),(893,1261038133911388167),(894,15436669071),(895,436899747228737561),(896,77380587498737247328641172),(897,77380587593326033307500596),(898,139101174472756),(900,126452159684695),(902,153934245339143),(904,1008906378532282399),(905,3800452665382258851900),(912,4888652519338559649412119413268620),(913,436899743067701265),(916,47833453879327),(917,3579091739246523244575),(918,11007057972),(919,292768064666525718),(920,1134989028707237940),(922,1085494519158644788),(924,80273342496888),(925,1139543212245663908),(926,125356540370998),(933,252559716987521837668862312452),(938,4169401060404111065148),(940,3468379737509964488712),(941,72845344589573133771571336),(944,8892371100950639263949),(945,77380587593326032367927348),(947,2150175607069490846926199471661060),(948,3579082725447514112020),(950,53330005188633),(951,53330676514847),(953,247715023613509652),(955,188023401332823),(956,76473782525577637195653173),(958,77380144848951916751347888),(959,210013029589023),(960,74357461270451130555687062),(961,3468379737509561810952),(962,3800466176179530096665),(963,108313439240333),(964,869292595154722868),(965,3383639),(966,3383607),(967,436893148682518559),(968,154485544902678),(969,279253415144636436),(970,3579082704007440048148),(971,130857387319462),(972,1261055728110739476),(973,170981642264638),(974,153933305790481),(975,1085494518219399334),(976,106113879220276),(977,4612194978515957301277),(978,3383679),(980,5838921759),(981,227056533643319),(982,67102504287595721525436558),(983,1153060609405583580),(984,869299742987010207),(985,103366039478324),(986,3137889),(987,122113314174702019078856733),(988,76473450290564167573381265),(989,226505905651792),(990,1139543212245663940),(992,3514721),(993,2892097),(994,176478126587984),(995,29319919473864323361112112),(996,963857185367072791),(997,18858360894),(998,53331683164191),(999,16979828788),(1000,135802303840308),(1001,210013029670967),(1002,3579091732650393059375),(1003,57429843203460139597349006),(1004,135802303709236),(1005,869296994543542434),(1006,117659959279736),(1007,1085485721589186681),(1008,84122639728692),(1009,9445872508951536042172),(1010,1153060608666992819),(1011,96725429056282854917644313),(1012,103366375276596),(1013,12617670708),(1014,9445872513898734166068),(1015,1107989974219931795),(1016,15436415097),(1017,77380587498732848208527522),(1018,3579091732649453535280),(1019,105015844151461),(1020,3416373),(1021,100616321007668),(1022,1139514621251829812),(1023,16913301625),(1024,14905446628856040955950),(1025,495447640419844144),(1026,1107986125392363572),(1027,77378373754321719448969268),(1028,9335052421375286984858),(1029,193520556679197),(1030,227055460081686),(1031,124807187562548),(1032,53332153073686),(1033,124805576818740),(1034,9445872482559699689625),(1035,175926223011895),(1036,170428664832038),(1037,968361341596360756),(1038,869298093920936096),(1039,35738154885158),(1040,103366375145524),(1041,1396163717603188761),(1042,9076816018191838306482),(1043,188022998622278),(1044,62129319952471),(1045,175926222913567),(1046,170981440626743),(1047,51681207705638),(1048,226506979418206),(1049,77380587498732847335899188),(1050,801736402056486964),(1051,1139531116677685405),(1052,1139514621251829917),(1053,23690199102),(1054,53331683188767),(1057,68010194789996373361197108),(1058,3514711),(1059,9076766473643772076103),(1060,896305396288897076),(1061,1720513058646966366),(1062,1585335794821480477),(1063,51681409032230),(1064,62129319977047),(1065,194068164886588),(1066,3579091739246523301948),(1067,193521630584924),(1069,1585329197751713809),(1070,1040432130981806132),(1072,117658348167263),(1074,72846082535909921343668276),(1075,1031427681043161140),(1076,76472859994742263861379124),(1077,77379554490089513927573649),(1078,9445872497404247441460),(1079,3579082725447514095624),(1080,1139536614974136484),(1081,9335137994716478775348),(1082,103366039642164),(1083,1261038134985170951),(1084,1261037034668236817),(1085,2398355979149095649300),(1090,125909249327237),(1091,153934379556886),(1094,3579091736498750930966),(1099,100615985537171),(1101,594278926303732231058777817224),(1103,1441187618913329169),(1104,1153054011731583152),(1105,31133049728170860531056648),(1109,72845455265533977341075592),(1110,235303072489566),(1111,105565935476894),(1112,968374535333118072),(1114,5111763974927156791759565879345288),(1123,9335137974922383736992),(1129,5131994375935777747448446611333268),(1131,1108012517093875847),(1133,1031448570488758405),(1141,86869472370743),(1142,633893310308972276954982228088),(1146,1153060609405583548),(1147,1040435979809603759),(1149,9445602261084432236694),(1150,66497856797758229383905413),(1153,1139516821281816738),(1156,8486322015906839584791),(1158,193520556802065),(1161,210013231210558),(1162,1139540462862303411),(1164,1441214007528095785),(1167,1396149973036507155),(1168,125358687854678),(1170,1004420928095117432),(1173,170427993546777),(1174,15301845112),(1175,16913301624),(1176,968361341193584760),(1177,25635987503),(1184,9076838540038265684103),(1185,120960709066900),(1188,175930249584699),(1189,108312969494662),(1190,193520556802079),(1191,120960708673605),(1195,210013231112254),(1196,72845418376549429549342860),(1197,8892371093253319286929),(1199,194065480204296),(1200,1040455773166313607),(1202,9445602263833748308143),(1203,702630269400129597),(1205,51681409089596),(1206,423374103261962269),(1208,1867817),(1211,1139532215585316984),(1212,76473265944715673285705885),(1213,227053312335894),(1214,391848905400516633),(1215,6247616059698279057990599152410644),(1217,139103053660280),(1219,279253415144636424),(1220,119860592836685),(1222,77380144655278989489987729),(1223,16912416869),(1227,1261055726500126740),(1230,170428664832022),(1231,227053513662486),(1233,14942340134597927993410),(1234,14610298741271156064322),(1235,238048428613670),(1236,3579091739246523285552),(1238,3579091732646768836616),(1243,66498484090639526938181777),(1246,53198639737299335484866695),(1253,193520556818449),(1255,9335178533710866424028),(1256,9445872513900143747292),(1258,9445818459157528420528),(1259,53332488675350),(1263,9335178527112722612397),(1264,120960977502356),(1268,1585320400987488287),(1269,129757876101284),(1270,5903665252851260727429),(1273,1153060608667295932),(1274,9224480049372071608498),(1276,436896996973273110),(1278,5829711612579991445559),(1279,1441187618577883165),(1281,1108016365720846471),(1282,1153060608667033757),(1285,1139548160517439645),(1286,9445872513899807908013),(1287,238048629940246),(1288,58337607564905675761115289),(1292,1135039063399170237),(1293,495449291633590334),(1295,72845344589573134576918664),(1296,9335137994716412084412),(1300,131957436039345),(1303,1153060608063275196),(1309,9335137998564367016093),(1310,4058720593213074628633),(1311,16108011641),(1314,508963389251911711),(1317,227054990139423),(1321,47833118138393),(1323,1139543212379906212),(1330,175926223011871),(1332,1139543211977056432),(1333,16913301628),(1334,1585329197751697495),(1337,1819512527936544812),(1340,16107995257),(1341,66498188942734347585355909),(1345,59847953106111429574983815),(1346,11806335077677747380245),(1347,129757876101316),(1349,9335137994716412084388),(1355,981897982156013608),(1364,77380587498735597725696160),(1370,77380587593326032367927453),(1371,100616253898804),(1372,9076879075184429351078),(1374,1585329197751697425),(1376,716156463525953656),(1377,9076883578784056729766),(1379,1013432525396369528),(1383,436896996973273113),(1384,752181411314696312),(1385,9335178533710396661980),(1386,77380587539282836839481501),(1387,16107503737),(1388,4169256928720676110353),(1393,5645361291824506896504),(1395,9445602257236141539471),(1397,86869472436311),(1400,596756921153919078720158818454),(1402,117661570228367),(1405,16107995256),(1407,1040457420286337199),(1411,549700692145365843807275499662),(1413,512560070679870683213390626860),(1417,122113314206249757130080309),(1422,153933305774097),(1423,1130507972356915350),(1426,15436906617),(1428,15301804085),(1429,16107110441),(1434,15033630807),(1435,10201342039),(1437,5192923322692747408753945948192913),(1440,42041338539532261265604426541458178193),(1447,512564606734553706001419346056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694931,get4 s2694931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e05087c90e1d 0x2862028403074d 0x2b0a051c2db0745 0x1f2433a40c783e2) (w 0xb6e2c78ad48433 0x1fe40b2801f054d 0x1d8454b401f8b86 0x5963f886e50fbe)) (q (w 0x2b5a17dc65b0b95 0x11844db416582ca 0xb5c0b286e08617 0xaa61548a5682cb) (w 0x1fc40b284f30ab6 0x15442a686f10dca 0xb5c37084dd0dda 0xb5e1f18a1a82cb))) (q (q (w 0x10720b2c1650ddd 0xf415d435587ee 0x5c34d43a38572 0x21aa125c0d30496) (w 0x11ec21143a788fe 0x60c04486af0496 0x133c1bf81650da2 0x7f43448765021e)) (q (w 0x10bc21585510e8e 0x178c07888688113 0x106a0c1c0890352 0x27cc27f824b8556) (w 0x1c140ce842b06e2 0x92a20ec5870112 0x31423f869f09fa 0x10743d8835f1676)))) (q (q (q (w 0x27cc26082cd0856 0x11543f685610e0a 0x2240ce83710b0e 0x161c0ce83710e06) (w 0x31622a80890e0a 0x9615580250d01 0x1d920cec2310e8d 0x1a2435786911146)) (q (w 0x32c0ce80170432 0xdc426f81ab10da 0x288401281fb0d76 0xadc28f842b0cca) (w 0x1fb43828183068e 0x3142c3808908aa 0x4d423d87ca804b 0x86434486af0d22))) (q (q (w 0x29e43a3419d802e 0xd6c065831f033a 0x5743ed81ab10da 0x158c382818306e2) (w 0x161c04484550fda 0x9601282cd018a 0x1940458333130d 0x60c15b86810d4a)) (q (w 0x5c4754089818a 0x31401281650112 0x15c2ee40258856 0x4ec1a582431266) (w 0x16ec30086610f32 0x1b742fc878d0bf6 0x1a6c15d8329021e 0x1c9408783290f9e))))) (q (q (q (q (w 0x106c00b86890ed6 0x208a044c025085e 0x22e3b883290f36 0x1084339846906a9) (w 0x17e42d988450f3a 0x1ea4411897b0d5e 0xdfc04585830652 0x7f43448765021e)) (q (w 0x22424b8455085e 0x2242a880250e4a 0x22e27c85308113 0xaaa062c10f0d7d) (w 0x25840b2415d80e6 0x41c3b9418389b6 0x16c2c8807a833b 0x1bc034873880f7))) (q (q (w 0x97c13780ab02ca 0x6ae07a85288157 0x59210cc54d0d11 0xcfc163423190ce) (w 0xfe01f81168497 0x202c02e864b03b1 0x16ec3e0813d026e 0xd5620885748667)) (q (w 0x7de4e8861d03ed 0x24840fb84e302c9 0x24820fbc58308aa 0xdc621687470ab2) (w 0xad2208c20b02c9 0x15340db441d860e 0x151c157447f8e0a 0x12ae0e38164892f)))) (q (q (q (w 0xac2075c0eb0839 0x1614184441d8536 0x1c5c2c986ac8613 0x71c22c820a89bf) (w 0xa643fb40df81be 0x3ac3c4836306ba 0x7c426140eb8342 0xa545608188838f)) (q (w 0xdc420c82bd099a 0x14ac04c82f9060e 0x65c36888070b16 0xbf403b41f18e0a) (w 0x7c41f783f50142 0x162c06f87e1023a 0x121c3398287100e 0x1b4417c87b1032e))) (q (q (w 0xf9402440778e0a 0x1c143ba83070266 0x1dc427081648093 0x121c02480df8286) (w 0x12403b892c8093 0x12638283050eea 0x65c368830d01bd 0x72c4964077890e)) (q (w 0x1ba42c582891422 0x65c36888750532 0x1dc3ba8487056a 0x6dc2a680778ea2) (w 0x1de03b8371002e 0xdc206fc543055d 0x71c10e411d802e 0x72c151850506f6)))))) (q (q (q (q (q (w 0xaac3b284d7111a 0x125c3ec885107c6 0x1c6408984710366 0xa640a187510d5e) (w 0x36c15a811d073e 0x4743b881b706e2 0x112426f40db836e 0x1c6208ec74f0d32)) (q (w 0x1a6a0e3c6af0efe 0x197c3e08a6d0892 0x1d441b88471038e 0x153441080db023a) (w 0x162c07540db81b6 0x36e06d87cf01b6 0xdc420c854d0fb9 0x6cc43481b71042))) (q (q (w 0x36e06d81a9056a 0x36e06d842f00ed 0x10841bf86c90e29 0x3ac3bb890881d7) (w 0x21842bf865d0c46 0x1c4435340eb8832 0x47456180ea823b 0xd6418f8345103a)) (q (w 0x21d427382990512 0x6cc24b87d90282 0xdc415a807701b6 0xc7c02580ea8283) (w 0x474144804d06b2 0x21d441082990262 0x1dc0a081450286 0x125c3ec83710832)))) (q (q (q (w 0x12e06d82b50366 0x1abc34d84490b25 0x4742a6804d8e32 0xdc402581970342) (w 0x27f43a84077852e 0x15d421f80170e32 0xa5c03b81b70b0a 0x12c0cb80db01be)) (q (w 0x1d42025c2af06e2 0xa641574077809a 0x12c0d485890dd2 0x1d42025c2b501b6) (w 0x6dc2a680498092 0x36e217804b0e0a 0x1dc06fc47f0095 0x12c38281b7060e))) (q (q (w 0x209a03bc0db085e 0x10640248861011e 0x1d941bf83070d36 0x12c35c852b0672) (w 0xdc406f8077052e 0x23ea024c0df0ea2 0x1c140db855302ae 0x6a455b804b0a56)) (q (w 0x2baa047c0770092 0xb7424a8829008e 0x21943b8876506e2 0xa5c025852b0672) (w 0x1dc02481a9156e 0x1c140db892d011e 0x1c140db854d0096 0x1ac0b240478096))))) (q (q (q (q (w 0x11e07880468093 0x165a025c20702c9 0xd2c1a8832304ce 0x2832035c26109d2) (w 0xb5c3b8407789f6 0x132426e8764811f 0x37e2a6815e81b7 0x38e0a580e302e9)) (q (w 0x1c3a075c8730cf5 0x67c4f6411d802e 0x252c39d868e8263 0x1b441a982d906da) (w 0x118c380414186ce 0x138c07581648287 0x186c16c873906da 0xdb43de82d881d7))) (q (q (w 0x186c075860d0282 0xee099803a81d7 0x5620a0c2a102a9 0xe743b041558aca) (w 0x5660cd83a682af 0xda20d0c2970589 0x2741f641a9859a 0x6ce12b827a813b)) (q (w 0x5ea00fc0d7003d 0xa040b24007800e 0x71e141816481af 0x5920e5c28502c9) (w 0x6fc0b241c18382 0x7c613a8164837f 0x592103c28d02c9 0xa440b2420b851e)))) (q (q (q (w 0x9e613c816484eb 0x59213bc27702c9 0x1c40b2407380e6 0x1be037816480e3) (w 0x592034c06902c9 0x78c0b241c5838a 0x7960f2816483c7 0x5920f3c1e702c9)) (q (w 0x7ac0b241ed83da 0x70e0e1816483d7 0x5920e4c1c902c9 0x7a40b241ff83fe) (w 0x80e101816483d3 0x592100c20102c9 0x7ec0fa41658412 0x7460fd81d083eb))) (q (q (w 0x1e20e7c1fb039d 0x1534075407983f6 0x7ee25584a881d7 0x21d2075c0eb0e71) (w 0x24cc10b4209852e 0x72c0e1820084f7 0xa42b880ea8503 0xa1613a875a8507)) (q (w 0xa1e2b0830f08a1 0x1f8a144c4770e55 0xdfc355428d80ce 0x3d420b428f8e8e) (w 0xe744bb840106ea 0x13d41b984ac81eb 0x82c2c485348523 0xa442a884aa852b))))))) (q (q (q (q (q (q (w 0xb4c3a242a189c6 0xa8621584dd0542 0x138427e84eb0955 0x127c3b884a50952) (w 0xa841b983a102ae 0x96c12c818a8547 0x14d428e80c1092a 0x9d407d81870a5e)) (q (w 0x2c743578673010a 0xa9c2f785bb132e 0x1a241ce872505da 0x1dd414a80cb07e2) (w 0x12dc29f8437139e 0xf040dd81c90956 0x1dc41f8829109ea 0xa8c3b280db099e))) (q (q (w 0xe841ce82a10e8e 0x10bc22983730856 0x3ee26787648183 0xee344803b09d5) (w 0x7cc10e815101d5 0x5c345415183de 0xc7c2a3841e830f 0x203407e82c30592)) (q (w 0x1e943c5855d03d6 0x7ce0e082008317 0x9660f4812f0585 0x221214ac1c50dad) (w 0x592150c49f0392 0xa8e16182c90a4e 0x3aa155c1cb0821 0x6240a5814d013e)))) (q (q (q (w 0x46c075409f830a 0x12ac3fd411b8242 0x1d4420c80a28243 0x6160f581648147) (w 0x12a157c0691379 0x14342be42a38546 0x132c3a642bd8656 0xb361e482f4858b)) (q (w 0xb341f7877d0851 0xb5e105881485a7 0xc1429581e30341 0x8740df84108343) (w 0x1a16ec1e50086 0x150c1aa402f805e 0xab638282b5055a 0x2b0a17ac3cb0851))) (q (q (w 0x5407542f983ce 0x12b2005c00b0022 0xb7410140118956 0x70c27b89ea802b) (w 0x20c0e38234860b 0x70c25343398386 0x1c4233434589fe 0x8b420840718092)) (q (w 0xa7c038422d8452 0xd4e0df87e8853f 0x17fa1b3c5911625 0xd4a097c1e9025e) (w 0x28c39f43138626 0xda6274839a86a7 0xd9e36e891f06cd 0x3aa1b6c09b0015))))) (q (q (q (q (w 0x260098009001e 0xaaa007c4ff0671 0x13c42b44013837e 0xecc1fc42ab8be2) (w 0x20c05a83cf046a 0xce626e8686816b 0x59613c81e702c9 0x7b4034812b1505)) (q (w 0xee450c43718712 0x3cc47e82b286eb 0xe7e14c882481e7 0xe8638f80470d05) (w 0x122a1c2c12b0709 0x1bc16c43a780c2 0x113400543b380d2 0x3ac04282ae8783))) (q (q (w 0x8020d5c1ab0016 0x63c0d543cf8956 0x9ae135862a87db 0xa121f8c1ed1281) (w 0x3bc0754085810a 0xa16314894281df 0x8fe11f87ef08cd 0xb5a12cc33b04b1)) (q (w 0xdb405942d78b0a 0xc321b6c18f143e 0x2a1fcc009032e 0x9d450f836d07de) (w 0x107e004830c86db 0x2c1a210c1e31205 0xfbc04d86f50906 0x26e004818f025a)))) (q (q (q (w 0x11b41f0806b0735 0x114e23a850888a3 0x88630485a50441 0x14c1b6c18f06d9) (w 0x198411c89a688b3 0x11d428785811006 0x116433944678652 0x286a22ccb1d027a)) (q (w 0x11fe23a83df0a16 0x15dc4bc853f0689 0x2441c875d09e6 0xb6e00482da8917) (w 0x14fc28b83af0015 0x17921d7c5350a5a 0x13a4429449581aa 0xf7c233862d0922))) (q (q (w 0xca42ea844b08ea 0xb8411c849488cf 0xd3c22c89cb05d2 0x16f43e086af0696) (w 0x5fc080810b0c12 0x1b2441786610cbe 0x10cc2368913086a 0x2bc20bfc3290a3e)) (q (w 0x1abc539812d043e 0x243b5876f0696 0x13a453987d4843f 0x87e0f5821f05d2) (w 0x272c17482e1042d 0x18243e0834b069e 0x11b448986610cbe 0x9d404d83ec842f)))))) (q (q (q (q (q (w 0x8f425e409b912e 0x286c17482e107db 0x11dc196876f0f1e 0x1e9437544358d5e) (w 0xf7c23a84910c62 0x125410f8764892b 0x182c248863d0c12 0x1c6423a83df0c5a)) (q (w 0x1dac23385d50896 0x18441cb421f8e6e 0x207c1a584b30c0a 0xcc49844678652) (w 0x14fc214873b094a 0x1a4423387790a6e 0x145c29783ef0932 0x1d7424584f304f2))) (q (q (w 0x1a242008765098e 0x20dc3268925085a 0x1a440ea85a888cf 0x256c1c1879f0ab6) (w 0x20dc492864d08ce 0x100419487cd0d5e 0x14ba233c42d0d12 0x193421485170792)) (q (w 0x1abc41b812d124a 0x122c2798279107a 0x157c20084c70eba 0x193441b8434892f) (w 0x125c3b281eb0f3e 0xeb41f084670e32 0x10fc28f83990752 0x12dc1ce84968753)))) (q (q (q (w 0xcdc339854707ca 0xc7c19686af0136 0x13cc11b81e3042e 0x1dac263875d0916) (w 0x2c7a10bc4330a3e 0x1dbc3bc8525115e 0xcde004834702fa 0x8440c1853f0d85)) (q (w 0x1abc44b8af101d6 0x55c458875d066e 0x1e7c32684f901ea 0x1c6410b876503d6) (w 0xea410f843302fe 0x1a240b08567087e 0x202207ac009085a 0x3ac1428153084a))) (q (q (w 0x12fc1c1838901ca 0x127c16d855b03ce 0x1dc457d80db0542 0xd1c21f840101ea) (w 0xccc30340f5890e 0x6bc583417f902e 0x6be00482750396 0xf4c59484f30a5d)) (q (w 0x1c64064838f0d8a 0x72e34d86950d5e 0x15840aa83190aed 0x2ca427982850502) (w 0x341c281e9008a 0x121c37e81af0396 0x1c64064812d0abe 0xbac1a380d302fe))))) (q (q (q (q (w 0x1abc200876b0e6e 0x2ca2006c69b0d2a 0x3260f58af1060a 0x12dc0e185470495) (w 0x13e42ab875d0522 0x157c49284810906 0x320aac009025a 0x1c6409681550192)) (q (w 0x1ac421680d302fe 0xbac39b876b0832 0x2434d86950d5e 0xcfc0f583bc801b) (w 0x5fc35787191262 0x127c1a2858f0d2a 0x36c57d855b0542 0xd1c20c86b101a6))) (q (q (w 0xbac39b876b090e 0x3400487710d36 0x205a006c0f5087e 0x3d617580c98b5e) (w 0xb1a006c00d09d5 0x2419f821d053a 0x17dc0ab864c82ab 0x136c31d875c82af)) (q (w 0x33c08b803701d6 0x16c443813d0196 0x19439b84190b6e 0x6be241831a80b7) (w 0xf7c30585db0f1d 0xfb20e1c5d50896 0xf8450d878f09c2 0x1dc20e5c32d0732)))) (q (q (q (w 0x136c270875d02ae 0x87e3578837042f 0x72c0e18433042d 0x11dc3b782e905c2) (w 0x1d9439b876b0aaa 0x343b2821f001a 0x70e34d85550eea 0x72e30485bd00f5)) (q (w 0x70e0e184cf0019 0x295c30389190ee1 0x4f40dd875d0b76 0xbac03285eb037a) (w 0x340e180fb01a6 0x1ac2006c5550eea 0x3600681bd8832 0x2d2007c317001d))) (q (q (w 0x52c1d980eb0062 0x63c0e98177055e 0x20c0e383170422 0x10ac3a8414b8012) (w 0x802006c00d02ef 0x3ac57f81c911b6 0x157c24f81b91572 0x4cc0de41b983d6)) (q (w 0x2160398084837b 0x70e4e884f3075d 0xf6a0e4c2770d19 0x1f42418189084e) (w 0x2cec005824d049e 0x15e419e84fd06be 0xc3c1438ad50322 0x10fc52286af0012)))))))) (q (q (q (q (q (q (q (w 0x1f63a8877107c6 0x1d941c181ef0d79 0x2b5427e864d00fa 0x2814143855f051a) (w 0x10fc392830f145e 0x1f60068b290012 0x166416682f50cb1 0x25fc2b083770c52)) (q (w 0xa34279805913a2 0x157c200800d087e 0x16d43fc8b2b0012 0x343928065027a) (w 0x1f434d80d31652 0x1db4357407d8d12 0xc3c55481ef8322 0x10a210bc009087e))) (q (q (w 0x18a40d78931059a 0x25fc3d7856106ee 0x1004279805913a2 0x16d43fc8b2b0012) (w 0x1940ce813d0d5e 0x85c34d8b2901a6 0x1d4421f807d0e32 0x1f6344800d0e4a)) (q (w 0x3403e80671655 0x85e0f8896480fb 0x87e0c8833d06bd 0x87c125c4130d5d) (w 0x1dc41f182170e32 0xc3c56a828d03e2 0x1aba10fc0090e4a 0x87c594424d833a)))) (q (q (q (w 0x15c210fc00d087e 0x36c0dcc1b903d6 0x18ec075424f8ee2 0x26242ea428181ca) (w 0x11a42368475070a 0xa1e20087370ed6 0xec434883710ec9 0x6aa157c3e3135a)) (q (w 0x81c1d987b1169e 0x2441b8191001e 0x250c0d785c8801f 0xa1c4d680cb01b6) (w 0x1a441f18401087e 0x1ec4492809e850f 0x14dc2bb89df09fa 0x14095800f050e))) (q (q (w 0x64441b85f30502 0xc3c0b08567087e 0x1c6412580090ee2 0x1dc41f18725049e) (w 0x1d44006821f00ce 0x3ac53d8942801f 0x3c594409f81ca 0x27442b081c2801f)) (q (w 0x24033843d0416 0xe5c01181e081cb 0x16e41738613054e 0x49410e813d046e) (w 0x3ac1bd80b70282 0x26942e484290bbe 0x34c20084691346 0x872011c0090ab6))))) (q (q (q (q (w 0x226c07580990282 0x6641038371169e 0x8c4d680530d22 0x127c49883450f62) (w 0xccc2f780db0542 0x34c39b876b0e4a 0x1d443b883e30942 0x240c4ef40238012)) (q (w 0x150c14e81e3043a 0xcec09686250586 0x8c38c412b8012 0x3c34d84470256) (w 0x3439280e50ea2 0x29143b24023887e 0x1abc0ce87190372 0x3943b883e30046))) (q (q (w 0x1d440068725087e 0x3e007869b01a6 0x8b4013802b1285 0x78c4818155122a) (w 0x189412c82c3047e 0x2ca2011c33b025a 0x3e344807d001e 0x8e004855f0045)) (q (w 0x3aa007c00f09d5 0x156c2e480278542 0x192c09d402b8802 0x156c2e4407d824a) (w 0x9412a87188257 0x1c940aac4eb004b 0x360de800f001a 0x18f42de86910425)))) (q (q (q (w 0x1abc0cc8673157a 0x1dc4069800d033a 0x226a007c6890d36 0x5045a7821d0132) (w 0xa841a280eb0f62 0x2ca40048207093e 0x19cc02980fd06e2 0x16f443c813d026e)) (q (w 0x67442b86af0c7a 0x3c3b880d3001a 0x13ac3a886890d36 0x1c640dc8b28801f) (w 0x2bea007c685001e 0xa1457d41b98372 0x11a424182af0196 0x20dc2f9809f0b92))) (q (q (w 0x17ec49586af0322 0x1dc400688570c7a 0x156c2318401061e 0x1d9204fc7510d0a) (w 0x1f040dc8477115a 0x1c6401186af129a 0x1d440068463013e 0x13ac344800f0ee2)) (q (w 0x29c4ea875c801f 0x19cc4c685571206 0x82c3b483dd07ca 0x674357834700ce) (w 0x8e004869b01a6 0xb9c0cc814702cd 0x77443c86690ce6 0x18f431b85bd0b8e)))))) (q (q (q (q (q (w 0x77c06987370ed6 0x26340cc8b40813f 0x27c24983e50ce6 0x674357834700ce) (w 0x1dac199865f0bf2 0x27e00480d30e6e 0x120c4c180e51651 0x40404f40a7868e)) (q (w 0x8e34d802301fa 0xb34214890311e9 0x10f427d80fd1306 0xc7c19e87b10f26) (w 0x82c00680a70046 0x674357834700ce 0x24200869b01a6 0x13cc1e689828047))) (q (q (w 0xd1c033820b01ca 0xb3429b8428813f 0x117c4c18573124a 0x240c21e84fb01fa) (w 0xc7c19e87b10f26 0x24200834700ce 0x8e01184ea814f 0x396161842106b5)) (q (w 0x51e004812d0676 0x260a072c00901c9 0xcd433284fb05a6 0x19c2af820b01ca) (w 0x6e60048401068e 0x250c4c1856f080d 0x78c10080310066 0x22c4037820b1206)))) (q (q (q (w 0x7ca019c0090372 0xcc1ad83350582 0x82c0dc88b100de 0x6b4004834700ce) (w 0x82c1a38067028e 0x1c642758009118e 0x1a243a887650046 0x2641fd4023801e)) (q (w 0x1e7c450853304ba 0x4e2019c1e70a2a 0x1e7c21481d501fa 0x260c34889250706) (w 0x240c21e898d08be 0x156c20080a70066 0xd1c03381470e32 0x1a6c06980090416))) (q (q (w 0xce00780230d12 0x80c0d680690505 0x82c0f58185118e 0x67438c40a78012) (w 0x34c01986af014e 0x3c01186890d36 0x64420f402389d6 0x29e011800f0067)) (q (w 0x1c1bc80810f0d 0x281404f81430cca 0xc3c06584630dbe 0x1e35a834700ce) (w 0x8c00380a70499 0xb22003c689001e 0x70445880eb03d2 0x5a43f282350812))))) (q (q (q (q (w 0x199427d816d02de 0x157c463835b066a 0xc3c03380070e32 0x8c007820b068e) (w 0x113c00540078012 0x1c275400f88c2 0x1a441f2886e800f 0x256432640238ce6)) (q (w 0x16441908b12813f 0x4f437d810100ba 0x18241f187690442 0x29e42b863d0b7a) (w 0xca44ce810b06cd 0x18f430485fb01aa 0x1c943b880a710ae 0x343b587370ea2))) (q (q (w 0x1ada053c0070d12 0x4f411d82d1017a 0x1f9c0b383510ed2 0x40617580d30696) (w 0x6ac13b88390fe5 0x20dc0a584d10906 0x13ac004818f08c6 0x164405b80ff0d5e)) (q (w 0x1cdc3b5820d0b1e 0x1dc442b863d0c12 0x17400687250ea2 0x8c3b4813d0072) (w 0x16942e381010d36 0x215c31e86090b7a 0x1d44392877107c6 0x2de006876b0e6e)))) (q (q (q (w 0x225c3ae802701b5 0x4ec08286af09a6 0x33c280803700ae 0x1a6c38c80b701aa) (w 0x16f42d285c70202 0xf8c42b863d0c12 0x1cdc3a887250ee2 0x1c053800d0ed6)) (q (w 0x1dac0bf40278d12 0x34c39282eb0e6e 0x1b2a01bc6890d36 0x1f9c1a5848d1016) (w 0x16f43fc86070c7a 0x29e17585b50b76 0xd2c1a8832304f5 0x1e942f686030fce))) (q (q (w 0x59c2e085c50b86 0xe402e8117017a 0x1a540538137027a 0x1064069872305d6) (w 0x147c39b876b001a 0x1c392869b006e 0xde01387510d12 0x122411c83e106d1)) (q (w 0x244c1a582430926 0x1e94303863d1032 0x16cc2dd85bd0f1a 0xf8424940398652) (w 0x192c30389a50f82 0xca4397834b10aa 0xf842eb81d2816f 0x124c244867308da))))))) (q (q (q (q (q (q (w 0x1cdc3b5890d091a 0x42c17d40bd8012 0x90c4ce88191266 0x18c430485fb0f4a) (w 0xba417080bd0c7a 0x32c06a80cf016e 0x1dd4231883708b2 0xa2435780390aaa)) (q (w 0x1c9439b876b001a 0x20dc04d41018ea2 0x8f407f83a68137 0x16f41a78137027a) (w 0xba421d863d0c12 0x1dbc1968477129a 0x1abc04d84ea81ff 0x1cdc006802301fe))) (q (q (w 0xfc1cb40ff8a3e 0x18d42de86110f3a 0x1a4448683e50c7a 0x10640be809b0ce6) (w 0x4ea01fc7190e6e 0x8f41d3859d0d26 0x18f430485bd1056 0x253417482e10876)) (q (w 0x26e3b7832d08ee 0x13ac231894f007d 0x354067809b0d5e 0x1dac00680ff0196) (w 0x147c3a887250e6e 0x9c01b81010e32 0x1384003c689000e 0x66418640278ee2)))) (q (q (q (w 0x253405386af0e4a 0x16f42aa863d0eea 0x340118065027a 0x9c00387370ed6) (w 0x2434480d30ea2 0x1e5435740238d36 0x8c275800908ba 0x1a243a88007004e)) (q (w 0x114201bc725001a 0x18f401fc49307be 0x4f42dd85bd0c0e 0x1dac00680650db2) (w 0x1d4434480370e6e 0xbc1bc4037800e 0xa3451d89430dbe 0x1ad42318067061e))) (q (q (w 0xbe39280cb09d6 0x2f204dc95f1299 0xba417086070f82 0xe405b887700f6) (w 0x123201cc7370ed6 0x16c3028635007e 0x118c01c8719112e 0x5f439b876b001a)) (q (w 0x4140e5403989d6 0x1abc4a6809b0c7a 0x1dac00680650072 0x354067802f0e6e) (w 0x1a2401180370196 0x1e01380070ea2 0x1ec2006c0090439 0x2441c40238012))))) (q (q (q (q (w 0xbe0048310804f 0x240a01bc0090c91 0x243fe40398012 0x16e004836a807f) (w 0x25e203dc0091069 0x24424409b8012 0x2f6004833e814f 0x234a06ac0091569)) (q (w 0x2421e40ff8012 0x41600481d28203 0x144208bc0090f71 0x243b141398012) (w 0x51e00483908287 0x1620a5c0090b31 0x2411340598012 0x5a6004830882cf))) (q (q (w 0x15ea0b6c0090815 0x2400a416f8012 0x5460048150802b 0xb720c2c0090341) (w 0x10ac00340098012 0xc40d94007837a 0xd8c0a282010072 0x69c03981b502da)) (q (w 0x4c439c40318416 0x5c4006416d8d9a 0x2d20b8c1c9004e 0x5c401381c70382) (w 0x1a8a013c0810392 0x7e420840b58eda 0x5543a841718406 0x1dd40fe80da82ab)))) (q (q (q (w 0x155400387470ee2 0x1c21187468323 0x1d4434d80d308e2 0x1c3a380250066) (w 0x13ac39281910d12 0x1c3a3876506fe 0xe741f588ec8067 0x1c01d87468333)) (q (w 0x392019c033033b 0x644275820b00ce 0x43c38c833b01fa 0x1d1c39286890066) (w 0x6743b284cf000e 0xdfc1ca888c8067 0x1a2408480d3026a 0x1d1c01986af08e6))) (q (q (w 0x1ca435740e5800e 0x1c3a3837f0066 0x118c10b80d4826b 0x1c642758067061e) (w 0x644072869b026a 0x189c2de87850e4a 0x11cc3448765051e 0x1c3a380330d5e)) (q (w 0x55400387470076 0xdb434840338e4a 0x1c218403b80a6 0x16440a4801e81cb) (w 0x29cc23c83230b7e 0x16ec3fc86070fce 0x193c08681030b6a 0xbac069821b10f2)))))) (q (q (q (q (q (w 0x7f43b2876b0e6e 0x19cc348817d0e8e 0x1c22a846908fa 0xcc344819101ca) (w 0x4a419281d6803f 0x160c22a801f0d36 0x2bac234819101ca 0x7e00387470eea)) (q (w 0x2b1a081c6210b65 0x11f4455851d0116 0x66c1fb815904ea 0x21e409e867300a6) (w 0x1a2434d80d30206 0x644072858308aa 0x1dd40fe876506fe 0x22e00f80070e8e))) (q (q (w 0x43656381290c99 0x3540cc827914d2 0x3942c184550116 0x2992045c7750322) (w 0x18242c882371002 0x189c02e80cf01aa 0xe043c184230d36 0x1abc08485ad051e)) (q (w 0xcc3b587370116 0x3942c184550d12 0x7f43b2837f0322 0x7c00387470eea) (w 0x34c081813c8067 0x1a2400387470d36 0x434060822480bb 0x22e2c184550332)))) (q (q (q (w 0x17404587590d5d 0xdfc00f803300ca 0x1d1c3ba81fd0eca 0x39434480070322) (w 0x20443a3401f8aaa 0xb62019c3e3000e 0x79c0f6800d0282 0xa8424f83fd10e2)) (q (w 0x2b040ff814480bb 0x65c150805d07fa 0xce019877080bb 0x1cc07486530289) (w 0x3840f680ea8117 0x176150805d07fa 0x33e1e883d515e9 0x1cc0d38ae70165))) (q (q (w 0x1244080867307ba 0x275c318843f1396 0x19c238820b101a 0x1c00f87470e4a) (w 0x1454207810081a7 0x1642798a870a5a 0x34c26787651652 0x1c943ba803300ce)) (q (w 0x3b40a240338aaa 0xd840f8803880b3 0x10e425b40d386ba 0x96c28c81890302) (w 0xe624f80390ada 0x28a41ec83d70311 0x174069803906b2 0x127c1a28023019e))))) (q (q (q (q (w 0x44c3578b29032e 0x1d1c3b888510eca 0x7c24380fd0eea 0x1c40a24039800e) (w 0x1c640c587ba80bb 0xf8c42887650072 0x1c3a384710ee2 0x62c27687648073)) (q (w 0x19cc38c89cb0c62 0xb5c35780310226 0x11c401c806707f2 0xcc07e87250eea) (w 0x15540038747003e 0xe633581048063 0x33e3b884e10061 0x7c0cb841f09d5))) (q (q (w 0x1c3a381130d5e 0x1d9403b813881a7 0x18c43d2884b099e 0x19c08b86731396) (w 0x155423887250eea 0x1c3a380fd003e 0xc406780d30e32 0x27fa018c7250066)) (q (w 0x37416c40338f8a 0x226c1e483cb1506 0x9c13b81e70166 0x41404c819500e6) (w 0x1a6c23180ed09c2 0x1abc07e86730066 0x199c4fc83e90eca 0x11c400f885107c6)))) (q (q (q (w 0x1c3a387750652 0x9e24380310ee2 0x272a019c47101e9 0x3641cb406790a6) (w 0x13b42f4860f054e 0x18fc272407786fe 0x1dc42781b10b9e 0xde425082010376)) (q (w 0xf74201841706de 0x22ac1b682510102 0x1cc01c82370392 0x19cc13a8105010a) (w 0xca4238813300ce 0x44407e80270a3e 0x3b423189f9022a 0xcc34d818d0eea))) (q (q (w 0x1d1c24387a90d5e 0xe600f8031000e 0xd3c40c82630b95 0x18c430485fb09da) (w 0xdb433989cb0c7a 0xb842f9864300e2 0x11c401c82df05d2 0x27e408a80270652)) (q (w 0x6343ba80ed08c6 0x1abc3b580330d36 0xc400387470f52 0x73c52b4039803e) (w 0x414098815d0422 0x634076814508c6 0x19cc35989ca80cf 0xe40ed876500ce))))))))) (q (q (q (q (q (q (q (q (w 0x3f435780330d36 0x11c400f89f90f52 0x1dd401883290e8e 0x9e2aa8027000e) (w 0x124431882a50315 0xce1f1847105d6 0x1abc039811f00b1 0x216c4f486730cc6)) (q (w 0xf8c238818b0c62 0x1a6c3a388510eca 0x21443b280331656 0x1c64018801f0ee2) (w 0xce0038747004e 0x7ac164829f0545 0x38407740398aba 0x2cc0a2809500b3))) (q (q (w 0x19cc1ee819500e6 0xd344e5849104be 0x11c427686010c62 0x1cc02c814480cf) (w 0x18c44e58673032a 0xc7c16181e909da 0x47c01c876500ce 0xc417586950d5e)) (q (w 0x1c64003874708e2 0x17201cc01f004e 0x3b408f818d112e 0x19cc0cf808a80b3) (w 0xb7c31884631396 0x1a743b78a4b0eea 0xc407680590d5e 0x1c64003874708e2)))) (q (q (q (w 0xe434d801f004e 0x1c36d87468073 0xbdc1e2839a80b3 0x1804318806b1016) (w 0x272c3e1889e80bb 0x202c17b824480cf 0x1c602e87a508e2 0x11c41b2837d104d)) (q (w 0x1e2c3d2806b0c8a 0x164038863d0c12 0x1dac019851f00ba 0x1d1c01880390e6e) (w 0x1b45714059800e 0x1ae45a800e80bb 0x5cc1458a1f013d 0x1b600f80ed029e))) (q (q (w 0x412038c3410dcd 0x1ac036407388c6 0x1ae0188347090e 0x3404a814d0fad) (w 0x2040418739017a 0x174038807300d6 0x198c08f80ed112e 0x1dbc03386af0ce6)) (q (w 0x9c38c8471003e 0xcc24380070e8e 0x16434d80310072 0x272c13680a880bb) (w 0x19cc03f806307ca 0x18e0c6814702f6 0x19e1f2826d0f1d 0x101405083f300b5))))) (q (q (q (q (w 0x5741bc8417086e 0x20c0e7815114ae 0x3a40ba817b0ca6 0x19c339819f0616) (w 0x11c42ae80630d5e 0xe401980270e32 0x3b4231874705be 0xc402e82ed0eea)) (q (w 0x7c02c869b000e 0x7a003c03901f6 0x1e0038751085e 0x1c9200fc42f0ea1) (w 0x140a013c775004a 0xc620884a701ae 0x2a019c1790919 0x1c84296403987ea))) (q (q (w 0x84414584f70106 0x16e36e833280b3 0x172a003c551000d 0x4ac075405d8746) (w 0x19e08e871a80c7 0x1762035c6410e4d 0x202c17b89a30df2 0x1c62fb861680db)) (q (w 0x2a039c45f0781 0x1cea03bc6430616 0x1fe00384ab1026 0x20600383151415) (w 0x10b40db80170ab1 0x79c3cb4083800e 0xca450d87650a0a 0xfc1f1847110a2)))) (q (q (q (w 0x1dc438c801f000e 0x1fc3fd82b1056a 0x7e00380f10956 0x14dc28a8a031295) (w 0xc5404d818d01c6 0x1fe003808108c6 0x18f425e860904c1 0x12341e182ef05c6)) (q (w 0x10fc03988550876 0x11c416f896a810b 0xb8c585408b8652 0x34223844305de) (w 0x158c2d8896b0c9a 0x21404585770ac2 0x2a1c1b9807f0d36 0x1abc24f873514ae))) (q (q (w 0x147c23886dd0eca 0x1dac3d4832909e6 0x1fe003801f03b6 0x1c6400380bf01f5) (w 0x1fd203fc01f00fe 0xf8c428876509b2 0x11c400f877104de 0x7e3a3800700fe)) (q (w 0x1c9400f842f06a5 0x11c0db842d0106 0x1c1cf401f800e 0x7ec314800d00ff) (w 0x127c39a85f705f2 0x814041c0070ab6 0x812042c4e30e92 0x21434b408b817e)))))) (q (q (q (q (q (w 0x19c05f8708810b 0x106400f868b159e 0x2161d28007010a 0x211423583930275) (w 0xca43c882bb0bf2 0x7c3458085021e 0x26404580668133 0x21600380850832)) (q (w 0x10c398841d01d5 0x82c17e82030822 0x1c9c34b80070956 0x235c0754085810a) (w 0xee450c80310fd6 0x127c4f582a103f6 0x22e00384ab0ab6 0xab2042c4e30109))) (q (q (w 0x20c29040998b0a 0x21419c80170d02 0x1054159409b803e 0x30c2b589f4813f) (w 0x6bc01580a18536 0x15da015c9eb0952 0x6c204fc007013e 0x1b415c85cd0e1a)) (q (w 0x18bc3c685b70f82 0x181c33f82c50996 0xca41a586010c0a 0x10ac13f80070dba) (w 0x8dc16f80810106 0x151c04f8705007e 0x13cc008873b0a7e 0x282054c0070956)))) (q (q (q (w 0xfc40d440a1800e 0x156c24f89eb0142 0x1c20084ab147e 0x26e04d80850152) (w 0x2860f688d70095 0x2a6003814b1009 0x9e40f28069079d 0x2a405840b3800e)) (q (w 0x151c1bb809f007e 0x1cec00885390a7e 0x1c25584f30106 0x127407380ea8153) (w 0x1c14b812f0242 0x26c05484650163 0x7dc218409b810a 0x21400b809b003e))) (q (q (w 0x2a426e87448153 0x21604d8085002e 0x13cc2ad82a900e1 0x6bc0314071800e) (w 0x212031c40106ee 0x1c3e7408589c6 0x26600380988137 0x1ac2054c0850ee9)) (q (w 0x17c2067c419010a 0x1f04489880b00fa 0x33406887a50b6e 0x5fc30086050c0e) (w 0x27c34d82df0696 0x14fc2a3847f0102 0x20c008873b0eca 0x1c943b8832909e6))))) (q (q (q (q (w 0x1c36e84ab0ed6 0xaca008c0b10e32 0x1c29e853706aa 0x111c0858618813f) (w 0x5fc3aa865101a2 0x23c236809f05be 0x1dac2ad87650a0e 0xf8c19484530a3e)) (q (w 0x23e00384c10d36 0x2a406780db0021 0x127c015409f810a 0x1f34357808f013e) (w 0x12ac20083290b1e 0x121c05887190dba 0x441f187250a3e 0x1c04280a9019e))) (q (q (w 0x12ac04c86848023 0x3e439c80a1000e 0x30c40787d1056a 0x2a404280110e0a) (w 0x2140bb80070956 0x2a403880fa8023 0x2145958011010a 0x156c3c040118022)) (q (w 0x9e400a87388057 0x127401f830101ce 0x1dc414b82310242 0x12ac25a88510e32) (w 0x1543b84015800e 0x1d9405f8a570e32 0x1c2558471002a 0x1c2558a8a802b)))) (q (q (q (w 0x1c622a868500ab 0x1dc07f83b30139 0xc542f9803702ea 0xde003819b08aa) (w 0xecc39c849b0159 0x15425580c31066 0x23e003819b08aa 0xefc04782df0ca1)) (q (w 0x12ac22a8055006e 0x7ec05f87190542 0xde003849f0d8e 0xefc39c80950155) (w 0x32c07b80e710f6 0x1b1c15084ab006e 0x2b64339819b093e 0x1dc405f87190652))) (q (q (w 0x1abc003845500aa 0x2fc38c810f0f52 0x1a2400a875100e2 0x1dd40088747003e) (w 0x2143928007010a 0x4400f8086802b 0xfac28b83b4806f 0x15042b0822f0c52)) (q (w 0x13cc2c18ad30286 0x1dd401b875108aa 0x545958007010a 0x942184015810a) (w 0x21400f8775002a 0x156434040118022 0x10b410c4015800e 0x32200ac011002a))))))) (q (q (q (q (q (q (w 0x1534392401f88e2 0xad416f801f006f 0x1c255801101e2 0x7e00a80110432) (w 0x7c1a9842f0431 0x5600a84190022 0x5400fc0470431 0x4200ac0070022)) (q (w 0x123c00840558a9a 0x5b4003854480e3 0x213434d800701e2 0x1abc33980fd0f82) (w 0x153433c86c90cbe 0x1ea423883290b46 0xde00880370022 0x1c401b842f0145))) (q (q (w 0x560088219002a 0x5201bc29b0b4d 0x560038011003e 0x159c4f583750951) (w 0x7e00384ab0022 0x1c600381cd1109 0x3ac1bb806f0069 0x63c02c800d0166)) (q (w 0x12ac07b881b048e 0x1c3d04035800e 0xd2c22282e480b3 0x167c049406f9226) (w 0x2524178801d04c6 0x21630485ab0486 0x19841cb84b10c8d 0x2e401080850c2a)))) (q (q (q (w 0x19cc34883e5163a 0x41c08586af006a 0x1d9424a876b0dba 0x1a6c00a80110106) (w 0x92a010c00700aa 0x543488395006a 0x4ea01ac08300aa 0x1a6c01a80150042)) (q (w 0xaf4037402180aa 0x16f43d286070c7a 0xd624a85b30b76 0xbcc0bf80d1016d) (w 0x163401a80210892 0x1b742b383470652 0x20c3b280150ed6 0x8602a87510022))) (q (q (w 0x24c449287ad00e9 0x85419e800904a6 0x80c17e8411009a 0x1c9402c820b02e2) (w 0x4cc15b80110042 0xa4402a80150ea2 0x1dc400380830956 0x18c0fd400980aa)) (q (w 0x1a6c40d80db093e 0x104c19486af0f46 0x1d4400483e30022 0x36a010c00700aa) (w 0x147c01087250116 0x15400885670012 0x2602a87470856 0x1543a88015159e))))) (q (q (q (q (w 0xd6003872c8043 0xbf42088ad10405 0x1c25580350416 0xb7c09282aa80c7) (w 0x16f432a82b50276 0x18f431980cb019a 0x215c220846f0ed2 0x1124031877107c6)) (q (w 0x8439280590d36 0x12ac36e80110ea2 0x154004810f0ed6 0xea010c007002a) (w 0xd2c09d82df0c86 0x25ec0c986010b66 0x43c3d483290d5e 0x1cba02cc00701ee))) (q (q (w 0x44087805912ce 0x8419480150012 0x31400a402180aa 0x16602a87650012) (w 0xf9c13885050a45 0x4ec33983fd0b72 0x80402983b3008a 0x30c11481a903da)) (q (w 0x7ec27783b90a06 0x16424f89eb003e 0x43c25580110ace 0x843b88009002a) (w 0xc2004c00700aa 0x6a41dc87d111ae 0x127c4f5801f03f6 0x12ac01a80110ace)))) (q (q (q (w 0x18c3b880db000e 0x2602a80090e4a 0x54c00680c701d5 0x3c142817500fe) (w 0x1c439a80f7060e 0x1c2ad85f7093e 0x1ce42518034803f 0x14545618a030492)) (q (w 0xbf403f89e1001a 0x156c39a8157001e 0x133c3b2849f0bee 0x3dc00885670b1a) (w 0x241a380550856 0x7bc00f400f800e 0x3c39284cf0eca 0x1a6c21587510012))) (q (q (w 0x22007c055002a 0x154007877109c2 0x7e2678008801f 0x10a4053803701d5) (w 0x1c424089310b92 0x156c24f840102ae 0xadc0268b2b000e 0x3c00881610012)) (q (w 0x1543a3801f0eca 0x3e02a874702ee 0x1e4021838707f9 0x4cc59b800e803f) (w 0x14143d54021802a 0x43c09d85950b66 0x128c37b40318652 0x14f41ff841700f6)))))) (q (q (q (q (q (w 0xde00380f70a76 0x7c25d88ab03e9 0x1da00fc04f1406 0x7c28a8513005e) (w 0x64c33983f7006e 0x116c19486af00be 0x43c0328133056e 0x127c038845701ee)) (q (w 0x1d9401087510832 0x2400a800f099e 0x2a00fc00700aa 0x68c29984390a26) (w 0x5ec046829307ee 0x162418381a51086 0x1cd4038801f0e4a 0x242678765093e))) (q (q (w 0x843a880c108ae 0x2cac00380f700aa 0x1bfa00fc0550012 0x5bc3a840218892) (w 0x1c943d486af0042 0x1d9400f869b0062 0x24032800f099e 0x1c02a8011002a)) (q (w 0x2602a80091656 0x80c02581670081 0xd424e873903d2 0x1c6414b84ab0462) (w 0x133c00380550012 0x2438c80bf0eca 0x1eda004c00700aa 0x3e30487c100da)))) (q (q (q (w 0xac2008c00701bd 0x1c1594015800e 0x8600382b4803f 0x39a017c00701ed) (w 0x1c07c4031800e 0xde0038296806b 0x1c12020c0070531 0x1c18a4043800e)) (q (w 0x12e00387e0808b 0xfa026c0070cad 0x1c40d403f800e 0x14e00383ba809f) (w 0xa02ac007041d 0x1c3d94003800e 0x17e00387ec80b3 0x2172031c0070981))) (q (q (w 0x1c0a14065800e 0x1c600384d880df 0x1faa03ac00710e9 0x1c1a14077800e) (w 0x1ee003854a80f3 0x1b5a03fc0070da9 0x1c0af4083800e 0x21e0038168810b)) (q (w 0x712023c007008d 0x1c0df408b800e 0x23e0038208811b 0x4a049c0070625) (w 0x1c0974013800e 0x2760038184812b 0xe8204fc0070529 0x1c07940a1800e))))) (q (q (q (q (w 0x2bc1f78038800f 0x1c7c2a787248073 0xbfa054c009014f 0x2420d8009085a) (w 0x2b62a6892c8157 0x1db439e40af8012 0x24058c3030012 0x2ec02b80028167)) (q (w 0x17f400d813702c6 0x18042d983270512 0x1abc0838477133e 0xe36e80b30e32) (w 0x2ac00180b50e15 0x1ffa001c0090716 0x235c028401b8012 0x3ac04883b70712))) (q (q (w 0xac00c801d0016 0x3f408581d50e96 0x16ac507891f0572 0x156c19485fb0b7a) (w 0x252c00f401d84c6 0x141425c812b0a8e 0x272c323837b08d2 0x185431e8661072e)) (q (w 0x156c1f2836f0802 0x182400e824280a3 0x132c1f2806100a2 0x63c2a78671164a) (w 0x11441b807f00a6 0x25c4017804f08c6 0xae200ec0090802 0x15e194866d00ba)))) (q (q (q (w 0x20b4330895707d9 0x88c17180570bf6 0x1d5c19482430696 0x90202bc0090a9e) (w 0xaec32380d1007a 0x1e9402d891f0572 0x15c30086070f1a 0x56c257854f0eae)) (q (w 0xca400d801d164a 0x1b7439e800912e2 0x24496401d8012 0x4ec000864a807b) (w 0x146c1d3859d0cd2 0x17ec2de891f1266 0xd2c17182430446 0x24cc28d40018652))) (q (q (w 0x1d9c15f405780da 0x344542851b091a 0x1f0402d806d1016 0x3ac1db818280bb) (w 0x1d2c01580190016 0x247c16780fd0216 0x15402885fb141e 0xec0c7867304c6)) (q (w 0x118c41b807f00a6 0x10040b0802f009e 0xb7c11187750ed6 0xca43ae84c70eca) (w 0x17432f400b8012 0xd2c12185fb0002 0x198402b40018652 0x2c34d80010c7a)))))))) (q (q (q (q (q (w 0x1dc43b582430696 0x762000c03d0652 0x16c40580d100fa 0x211c1cb400b8f82) (w 0x3f42ad83e51396 0x63c09d87650ce6 0x14c01d836f098e 0x118c022883700fe)) (q (w 0x1f0448f800b0d36 0x181c3c686110b6e 0x1dd400086010c0a 0x1d743b88329007a) (w 0x100400e87190ed6 0xc05589710dba 0x6004841b0012 0x29a001c46300a5))) (q (q (w 0xa000c0090002 0xe2a001c009008a 0x3aa000c0090002 0xc0a00cc07700b2) (w 0x25400c82df0ede 0x76004803712e2 0x1e4018803501d5 0x4b42af8971012a)) (q (w 0x5200ec01d0012 0x1e200ac0350116 0x5445880eb0062 0x157c00e8971012a) (w 0x760048001006e 0x78c0f4803f0031 0xdc04980bd0586 0x2400e841a8057)))) (q (q (q (w 0xc40938078803b 0xdc04a801501d6 0x741c5402f8abe 0x25c4017401d8012) (w 0x400e871d005f 0x7626e80018012 0x46413582cb00d9 0x16dc48f800a8063)) (q (w 0x180430286070f1a 0x18d408585f48017 0x464132806d0062 0x2e194800b0486) (w 0x2c34d8063131d 0x1c643b5875d0d62 0x1b7428f858f003a 0x241c580090002))) (q (q (w 0x106c004802f0152 0x29409d40018012 0x18042d98491069e 0x2e194899f1076) (w 0x7624887b5065d 0x10c105858506b5 0xbc0468022805f 0x22c01040238132)) (q (w 0x1dc03d80eb0043 0x25404e80188063 0x28200cc0370abe 0xee00483470a9e) (w 0xf600480190161 0x8607580350041 0xf400d802314f1 0x6e00480010076))))) (q (q (q (q (w 0xd5a010c0770041 0x244b880090036 0x24ba00dc0091242 0x26c01ac01b0012) (w 0x11341f780968077 0xe201ec07308be 0x15e412b85610466 0x1a401e810100be)) (q (w 0x6401086a1000a 0xbc2c2820b0086 0x8c04381ad0046 0x2457d4005808e) (w 0x401a8747000a 0x244b8801b0076 0x1d7400b80108003 0x426380058012))) (q (q (w 0x1c942a9806a8023 0x106400884b50e3e 0x1d2008c0090002 0x4c01f800d0082) (w 0xf0c1c6400d82ca 0x145413483fd097a 0x286c3e3823703ce 0xf9416f803f003a)) (q (w 0x57402486730062 0x1c943b28329001a 0x442388419002e 0x5c34480090002) (w 0x1dc2006c001010a 0x4042800d002e 0x1600080050aa6 0x3620c8acf00d5)))) (q (q (q (w 0xeac0b583c70bcd 0x20ec2d0849104e6 0x19440058223047a 0x1c944be8a3d0652) (w 0x43c36e84710ed6 0x2c2a6800c8017 0x212002c001000a 0xcb4389400b802e)) (q (w 0xac03286af0eca 0x23c08d82df007e 0x1c943448719013e 0x423880850016) (w 0x10c2002c0af000a 0x2e00084190266 0x13ec0e84005800a 0x1524040801f000e))) (q (q (w 0x11423180030a82 0x197a001c18d0012 0x1a6c3e98661001e 0x11c43d486af0006) (w 0x5c02587710ed6 0x2411540038002 0x4fc2cd883c800f 0x1b3c03288f70d5e)) (q (w 0xb401480070eca 0x20c026803f03a2 0xc38c8037011e 0x5c39286890096) (w 0x400286dd010a 0x38012 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1835094),(1,8265006104327572168728),(4,229),(5,1835033),(10,11946467368),(11,16979533911),(18,139103321989240),(19,123703380607040),(21,1139511321710215208),(25,7139715221655244075063428449320988),(27,1499315),(35,1581209),(49,17181941917),(51,963870384137904182),(55,1153060609002799278),(56,1040415634615705663),(66,16912449560),(68,1139536065151549495),(71,12617965721),(81,15033172055),(86,1867901),(87,125),(145,824246153117728888),(195,684615321202122776),(197,15238051037009635106856),(304,175926222905385),(318,8052413747579061154962553893527577),(362,17614238568164833406926900441416704025),(398,423386195674996755),(408,1139536064412590180),(420,423374103261970480),(448,51682885181447),(469,193520556818509),(518,122113314174702019548659741),(578,983009019209995691254937231378),(618,15301746729),(718,1783483730447679532),(731,3449113),(752,508960090045816887),(760,14610298737421724516418),(820,122414069709916001290829830),(889,21542740047),(978,3383679),(992,3514721),(1030,227055460081686),(1048,226506979418206),(1064,62129319977047),(1161,210013231210558),(1206,423374103261962269),(1223,16912416869),(1236,3579091739246523285552),(1321,47833118138393),(1333,16913301628),(1434,15033630807)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0xeac01984850be1 0x1e0048a6a800b 0x99c17782d51351 0xc8c2ce400d88e2) (w 0x244c002400f8656 0x1bcc3d285b70f82 0x98430086050c0e 0x11c418e896d0b3a)) (q (w 0x9f4006800f001a 0x163b5873708e2 0x3639280170e4d 0xe057800b0005) (w 0x1c62005c1870d11 0x11c59a400f80ce 0xe00080030023 0x4e000800d0bc2))) (q (q (w 0x243ae83310ebd 0x1d940c588308033 0x11c40038017098a 0x4c00780190006) (w 0xd2200dc0010832 0xb7c428876500e2 0x2c042808f002e 0x1a6a00ec26f08e2)) (q (w 0x1c00b8063000a 0x163c006801b003a 0x4c00780030a3e 0x4405780010832) (w 0x28c00040038002 0x10ac3a040018006 0x62001c0090002 0x1d742a680030832)))) (q (q (q (w 0x162a780038012 0x143a3842b0001 0x360028770800f 0x1a24007c42f0001) (w 0x48c0154011800a 0x16cc334840c8027 0x203418e83810c02 0x1abc23d8109065a)) (q (w 0x1c6401b80150026 0x18c11b869b0112 0x9422a872500de 0x106400087750b06) (w 0x2bc00487370ed6 0x460038011000a 0x44c780090111 0x1438c84190006))) (q (w 0x136c0014017800e 0x1a001c00d0022 0x5400986af14a6 0x2c0138017006e) (w 0x140008775001e 0x2400184d5000e 0x9015a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h52 h58 h59 h63 h64 h92 h106 h108 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2694931 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1036 u92 92),(R u121 (R u106 Z2093 106) 121),Z3614⟩,⟨Z284,Z1219,Z2421,Z3930⟩,⟨Z515,Z1533,Z2802,Z4043⟩,⟨Z771,(R u36 Z1774 36),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z771⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1077 21),(R (R Z2195 u44 44) u59 59),Z3716⟩,⟨Z344,(R u121 Z1280 121),Z2541,Z3965⟩,⟨Z546,Z1554,(R u52 Z2865 52),Z4072⟩,⟨Z815,(R u101 Z1891 101),Z3333,Z815⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1142 21),Z2332,Z3820⟩,⟨(R u65 Z437 65),Z1384,(R Z2645 u116 116),Z3998⟩,⟨(R u108 Z600 108),Z1596,(R u121 Z2940 121),Z4125⟩,⟨Z921,Z1957,Z3451,Z921⟩⟩,⟨⟨(R u36 Z159 36),Z1187,(R u106 Z2373 106),Z3886⟩,⟨(R u106 Z489 106),Z1501,(R u52 (R u36 Z2666 36) 52),Z4024⟩,⟨Z671,(R Z1657 u92 92),(R u121 Z3137 121),Z4148⟩,⟨Z959,(R u36 Z2022 36),Z3545,Z959⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1040 u92 92) u116 116),(R u121 Z2106 121),Z3619⟩,⟨Z293,Z1223,(R (R Z2456 u44 44) u64 64),(R Z3937 u124 124)⟩,⟨Z519,Z1539,(R u63 Z2814 63),Z4048⟩,⟨Z775,Z1811,Z3310,Z775⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1106 85),Z2222,Z3746⟩,⟨(R Z379 u16 16),Z1319,(R (R Z2591 u116 116) u122 122),Z3973⟩,⟨Z555,(R u63 Z1560 63),Z2901,Z4084⟩,⟨Z822,Z1905,Z3384,Z822⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1156 85),Z2345,Z3830⟩,⟨Z455,(R Z1391 u92 92),(R u52 (R u36 Z2653 36) 52),Z4008⟩,⟨(R Z644 u5 5),(R (R Z1628 u28 28) u64 64),(R u121 Z2944 121),Z4131⟩,⟨Z925,(R u101 Z1985 101),Z3465,Z925⟩⟩,⟨⟨Z173,Z1196,Z2382,Z3900⟩,⟨Z496,Z1511,(R u101 (R u85 Z2736 85) 101),Z4028⟩,⟨Z701,(R u101 (R u65 Z1698 65) 101),(R (R Z3182 u61 61) u64 64),Z4154⟩,⟨Z970,Z2031,Z3563,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1060 85),(R u108 (R u106 Z2156 106) 108),Z3654⟩,⟨Z300,Z1227,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3945⟩,⟨Z528,Z1543,Z2829,Z4056⟩,⟨Z806,(R u52 (R u36 Z1824 36) 52),Z3317,Z806⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1111 85),(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3758⟩,⟨Z403,(R (R Z1338 u92 92) u122 122),(R u52 Z2600 52),Z3981⟩,⟨Z564,(R u63 Z1571 63),Z2909,Z4091⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),Z3427,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z139,(R u85 Z1166 85),Z2365,Z3866⟩,⟨Z470,(R u21 Z1461 21),(R u52 Z2658 52),(R Z4012 u124 124)⟩,⟨Z650,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u58 (R u57 Z2950 57) 58),(R Z4138 u124 124)⟩,⟨Z932,(R u101 Z1995 101),Z3512,Z932⟩⟩,⟨⟨Z181,Z1202,(R u63 Z2388 63),Z3910⟩,⟨(R u106 Z501 106),Z1515,Z2767,Z4032⟩,⟨Z718,(R Z1737 u42 42),(R Z3205 u122 122),(R Z4162 u124 124)⟩,⟨Z981,Z2051,Z3570,Z981⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1069 85),Z2170,Z3665⟩,⟨Z334,(R u121 Z1268 121),(R u108 Z2474 108),Z3957⟩,⟨Z539,Z1547,Z2851,(R Z4062 u124 124)⟩,⟨Z811,(R u37 Z1873 37),Z3322,Z811⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1130 21),(R u101 Z2317 101),Z3762⟩,⟨(R u1 Z408 1),(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2641 u116 116),Z3986⟩,⟨(R (R Z589 u28 28) u44 44),Z1584,(R u121 Z2936 121),(R Z4098 u124 124)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),Z3436,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨Z152,(R u85 Z1170 85),Z2369,Z3880⟩,⟨(R Z481 u42 42),(R u85 Z1488 85),(R u52 Z2662 52),Z4018⟩,⟨Z660,(R Z1653 u92 92),(R u58 (R Z2972 u42 42) 58),Z4143⟩,⟨Z944,(R u101 Z2000 101),Z3522,Z944⟩⟩,⟨⟨(R Z191 u100 100),Z1215,(R u63 Z2394 63),Z3923⟩,⟨(R u106 Z505 106),Z1527,Z2793,Z4037⟩,⟨Z722,(R Z1761 u100 100),(R Z3210 u122 122),Z722⟩,⟨Z988,(R Z2058 u100 100),Z3578,Z988⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1037 u92 92) u116 116),(R u121 (R u106 Z2096 106) 121),Z3615⟩,⟨Z287,Z1220,Z2426,Z3932⟩,⟨Z516,Z1536,Z2803,Z4045⟩,⟨Z772,Z1808,Z3304,Z772⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1078 21),(R (R Z2196 u41 41) u59 59),Z3719⟩,⟨Z346,Z1288,Z2586,Z3966⟩,⟨Z550,(R u63 Z1557 63),(R Z2883 u64 64),Z4075⟩,⟨Z818,(R u101 Z1895 101),Z3337,Z818⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1143 21),Z2333,Z3823⟩,⟨(R u65 Z441 65),(R Z1388 u92 92),Z2646,Z4001⟩,⟨(R u108 Z609 108),(R Z1603 u127 127),(R u121 Z2941 121),Z4126⟩,⟨Z922,Z1958,Z3452,Z922⟩⟩,⟨⟨(R u36 Z160 36),Z1190,(R u106 Z2374 106),Z3896⟩,⟨Z491,Z1503,(R u52 (R u36 Z2667 36) 52),Z4025⟩,⟨Z690,(R Z1658 u92 92),(R u121 Z3138 121),Z4150⟩,⟨Z967,(R u36 Z2028 36),Z3546,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1041 u92 92) u116 116),(R u108 (R u106 Z2145 106) 108),Z3620⟩,⟨(R Z295 u69 69),Z1224,(R (R Z2457 u16 16) u44 44),Z3938⟩,⟨Z520,Z1540,(R u63 Z2823 63),Z4050⟩,⟨Z776,(R Z1812 u100 100),(R (R Z3311 u124 124) u127 127),Z776⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1107 85),(R u108 (R u106 Z2250 106) 108),Z3747⟩,⟨Z400,Z1331,(R Z2592 u122 122),Z3974⟩,⟨Z556,(R u63 Z1562 63),(R Z2906 u116 116),Z4087⟩,⟨Z823,(R u37 Z1907 37),Z3399,Z823⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),(R Z2354 u42 42),Z3848⟩,⟨Z459,(R Z1392 u92 92),(R u52 (R u36 Z2655 36) 52),Z4009⟩,⟨Z645,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R u121 Z2945 121) u122 122),Z4133⟩,⟨Z927,(R u101 Z1986 101),Z3500,Z927⟩⟩,⟨⟨Z175,Z1197,Z2383,Z3901⟩,⟨Z497,Z1512,(R u101 (R u85 Z2742 85) 101),Z4029⟩,⟨Z703,(R u101 (R u65 Z1703 65) 101),Z3193,(R Z4156 u124 124)⟩,⟨Z971,Z2045,Z3564,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1062 85),(R u108 (R u106 Z2158 106) 108),Z3656⟩,⟨(R Z326 u5 5),Z1228,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3951⟩,⟨Z531,Z1544,Z2838,Z4057⟩,⟨Z807,(R u52 (R u36 Z1828 36) 52),Z3318,Z807⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1112 85),Z2276,Z3759⟩,⟨Z404,(R Z1339 u122 122),(R u52 Z2604 52),Z3982⟩,⟨Z565,(R u63 Z1572 63),(R Z2910 u116 116),Z4095⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1934 101),Z3432,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z141,(R u85 Z1167 85),(R u106 Z2366 106),Z3868⟩,⟨Z471,(R u85 Z1475 85),(R u52 (R u36 Z2659 36) 52),Z4013⟩,⟨Z651,Z1635,(R u58 (R u57 Z2951 57) 58),Z4139⟩,⟨Z934,(R u101 Z1996 101),Z3517,Z934⟩⟩,⟨⟨Z184,Z1205,Z2389,(R Z3915 u124 124)⟩,⟨Z502,Z1516,Z2790,Z4034⟩,⟨Z719,(R u106 Z1755 106),(R Z3206 u122 122),Z4163⟩,⟨Z982,Z2052,Z3572,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1073 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3666⟩,⟨Z335,(R u121 Z1271 121),(R u108 Z2478 108),(R Z3958 u124 124)⟩,⟨Z541,Z1548,(R Z2856 u127 127),Z4063⟩,⟨Z812,(R u37 (R Z1888 u5 5) 37),Z3323,Z812⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1131 21),(R u101 Z2322 101),Z3763⟩,⟨(R u1 Z411 1),(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2642 u116 116),Z3988⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1585,(R u121 Z2937 121),Z4099⟩,⟨Z883,(R u101 Z1938 101),Z3437,Z883⟩⟩,⟨⟨Z155,(R u85 Z1171 85),Z2370,Z3881⟩,⟨(R Z484 u42 42),(R u85 Z1493 85),(R u52 (R u36 Z2663 36) 52),Z4019⟩,⟨(R Z668 u69 69),(R Z1654 u92 92),(R u121 Z3039 121),Z4144⟩,⟨Z945,Z2009,Z3524,Z945⟩⟩,⟨⟨(R Z192 u100 100),Z1216,(R u63 Z2401 63),Z3924⟩,⟨Z506,Z1529,Z2794,Z4040⟩,⟨Z723,Z1765,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z723⟩,⟨Z989,(R Z2059 u100 100),Z3579,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1038 u116 116),(R u121 (R u106 Z2100 106) 121),Z3616⟩,⟨Z288,Z1221,(R Z2429 u127 127),Z3933⟩,⟨Z517,Z1537,Z2806,Z4046⟩,⟨Z773,Z1809,Z3305,Z773⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1103 85),(R u108 Z2201 108),Z3722⟩,⟨Z372,Z1305,(R (R Z2588 u116 116) u122 122),Z3971⟩,⟨Z551,Z1558,Z2888,(R Z4076 u124 124)⟩,⟨Z819,(R u101 Z1898 101),Z3339,Z819⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1144 21),Z2343,Z3825⟩,⟨(R u65 Z443 65),(R Z1389 u92 92),(R u52 Z2648 52),Z4002⟩,⟨(R Z612 u92 92),(R Z1605 u127 127),(R u121 Z2942 121),Z4129⟩,⟨Z923,(R u37 Z1959 37),Z3454,Z923⟩⟩,⟨⟨(R u36 Z161 36),Z1191,Z2375,Z3897⟩,⟨(R u106 Z492 106),Z1504,(R u52 Z2669 52),Z4026⟩,⟨(R Z692 u16 16),(R u37 (R u1 Z1666 1) 37),(R u121 Z3150 121),(R Z4151 u124 124)⟩,⟨Z968,(R u36 Z2029 36),Z3547,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1044 21),(R u106 Z2152 106),Z3635⟩,⟨(R Z296 u69 69),Z1225,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3940⟩,⟨Z521,Z1541,(R u63 Z2824 63),Z4052⟩,⟨Z804,(R Z1813 u100 100),(R (R Z3313 u124 124) u127 127),Z804⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1109 85),(R u108 (R u106 Z2253 106) 108),Z3749⟩,⟨Z401,(R (R Z1336 u92 92) u122 122),(R (R Z2593 u116 116) u122 122),Z3977⟩,⟨Z557,(R u63 Z1563 63),(R Z2907 u116 116),Z4088⟩,⟨Z825,(R u37 Z1910 37),Z3412,Z825⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1158 85),(R u106 Z2361 106),Z3854⟩,⟨Z460,Z1393,(R u52 Z2656 52),Z4010⟩,⟨Z647,(R (R Z1630 u16 16) u64 64),(R u58 (R u57 Z2947 57) 58),Z4134⟩,⟨Z929,(R u101 Z1987 101),Z3505,Z929⟩⟩,⟨⟨Z178,Z1199,(R u63 Z2385 63),Z3905⟩,⟨(R u106 Z498 106),Z1513,(R u101 (R u85 Z2745 85) 101),Z4030⟩,⟨Z710,(R u101 (R u65 Z1704 65) 101),Z3199,(R Z4157 u124 124)⟩,⟨Z972,Z2046,Z3566,Z972⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1066 85),(R u106 Z2161 106),Z3660⟩,⟨Z331,Z1231,(R u108 Z2467 108),Z3953⟩,⟨Z532,Z1545,Z2839,Z4058⟩,⟨Z808,(R u52 (R u36 Z1837 36) 52),Z3319,Z808⟩⟩,⟨⟨Z87,Z1128,(R u37 Z2285 37),Z3760⟩,⟨Z405,(R (R Z1340 u92 92) u122 122),Z2613,Z3983⟩,⟨(R (R Z587 u16 16) u44 44),Z1580,(R Z2911 u116 116),Z4096⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1935 101),Z3433,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z149,(R u85 Z1168 85),(R u106 Z2367 106),Z3874⟩,⟨Z473,(R u85 Z1481 85),(R u52 Z2660 52),Z4014⟩,⟨Z656,Z1640,(R u58 (R u57 Z2953 57) 58),Z4141⟩,⟨Z936,(R u101 Z1997 101),Z3519,Z936⟩⟩,⟨⟨(R Z189 u100 100),Z1213,(R u63 Z2390 63),Z3919⟩,⟨(R u106 Z503 106),Z1517,Z2791,Z4035⟩,⟨Z720,(R u106 Z1756 106),(R Z3207 u122 122),(R Z4165 u124 124)⟩,⟨Z983,Z2053,Z3575,Z983⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 (R Z1075 u69 69) 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3668⟩,⟨Z336,(R u121 Z1274 121),Z2485,Z3963⟩,⟨Z543,Z1550,(R Z2858 u127 127),Z4069⟩,⟨Z813,(R u101 Z1889 101),Z3325,Z813⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1133 21),Z2325,Z3764⟩,⟨(R u1 Z417 1),(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2643 u116 116),Z3989⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1587,(R u121 Z2938 121),Z4100⟩,⟨Z898,(R u101 Z1939 101),Z3439,Z898⟩⟩,⟨⟨(R u36 Z156 36),Z1180,Z2371,Z3883⟩,⟨Z486,Z1496,(R u52 (R u36 Z2664 36) 52),Z4020⟩,⟨(R Z669 u69 69),(R Z1655 u92 92),(R u121 Z3040 121),(R Z4145 u124 124)⟩,⟨Z954,Z2011,Z3525,Z954⟩⟩,⟨⟨(R Z193 u100 100),Z1217,Z2412,Z3925⟩,⟨Z512,Z1530,Z2796,Z4041⟩,⟨Z724,(R u36 Z1770 36),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z724⟩,⟨(R Z1010 u28 28),(R Z2062 u100 100),Z3602,(R Z1010 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1039 u92 92) u116 116),(R u121 Z2102 121),Z3618⟩,⟨Z290,Z1222,Z2435,Z3936⟩,⟨Z518,Z1538,(R u63 Z2811 63),(R Z4047 u124 124)⟩,⟨Z774,Z1810,Z3306,Z774⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1104 85),(R u108 Z2205 108),Z3724⟩,⟨(R Z375 u16 16),(R (R Z1309 u25 25) u28 28),(R (R Z2589 u116 116) u122 122),Z3972⟩,⟨Z554,Z1559,Z2889,Z4077⟩,⟨Z820,(R u101 (R Z1904 u69 69) 101),Z3341,Z820⟩⟩,⟨⟨(R u65 Z126 65),Z1154,Z2344,Z3829⟩,⟨(R u65 Z447 65),(R Z1390 u92 92),(R u52 (R u36 Z2650 36) 52),Z4003⟩,⟨Z618,Z1606,(R u121 Z2943 121),(R Z4130 u124 124)⟩,⟨Z924,(R u37 Z1961 37),Z3458,Z924⟩⟩,⟨⟨Z172,Z1193,Z2379,Z3899⟩,⟨(R u106 Z495 106),Z1506,(R u37 (R u21 Z2716 21) 37),Z4027⟩,⟨(R Z694 u16 16),(R u101 (R u65 Z1692 65) 101),Z3158,Z4152⟩,⟨Z969,(R u36 Z2030 36),Z3551,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 (R Z1059 u5 5) 21),(R u108 (R u106 Z2154 106) 108),Z3652⟩,⟨(R Z298 u69 69),Z1226,(R (R Z2459 u16 16) u64 64),Z3943⟩,⟨Z522,Z1542,(R u63 Z2826 63),Z4055⟩,⟨Z805,(R Z1814 u100 100),(R (R Z3315 u124 124) u127 127),Z805⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1110 85),(R u108 (R u106 Z2262 106) 108),Z3756⟩,⟨Z402,(R (R Z1337 u92 92) u122 122),Z2594,(R Z3978 u124 124)⟩,⟨Z558,(R u63 Z1566 63),(R Z2908 u116 116),Z4089⟩,⟨Z829,(R u101 Z1932 101),Z3417,Z829⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),(R u106 Z2362 106),Z3861⟩,⟨Z462,(R u21 Z1449 21),(R u52 (R u36 Z2657 36) 52),(R Z4011 u124 124)⟩,⟨Z648,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u58 (R u57 Z2948 57) 58),Z4137⟩,⟨Z930,(R u101 Z1988 101),Z3506,Z930⟩⟩,⟨⟨Z179,Z1200,Z2387,Z3908⟩,⟨(R u106 Z500 106),Z1514,Z2753,(R Z4031 u124 124)⟩,⟨Z712,Z1712,Z3204,Z4159⟩,⟨Z980,Z2047,Z3569,Z980⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1068 85),(R (R u106 Z2168 106) u122 122),Z3663⟩,⟨Z333,(R u121 Z1265 121),Z2469,Z3954⟩,⟨Z538,Z1546,Z2842,Z4061⟩,⟨Z809,(R (R u36 Z1840 36) u44 44),Z3321,Z809⟩⟩,⟨⟨Z88,Z1129,(R u101 Z2311 101),Z3761⟩,⟨Z406,Z1341,Z2639,Z3984⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1582,(R u121 Z2935 121),(R Z4097 u124 124)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),Z3434,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1169 85),(R u106 Z2368 106),Z3875⟩,⟨Z476,(R u85 Z1482 85),(R u52 (R u36 Z2661 36) 52),Z4017⟩,⟨Z657,Z1646,(R u58 (R u57 Z2955 57) 58),Z4142⟩,⟨Z941,(R u101 Z1998 101),Z3521,Z941⟩⟩,⟨⟨(R Z190 u100 100),Z1214,(R u63 Z2392 63),Z3921⟩,⟨(R u106 Z504 106),Z1525,Z2792,Z4036⟩,⟨Z721,(R u106 Z1758 106),(R Z3209 u122 122),Z721⟩,⟨Z985,Z2057,Z3577,Z985⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1076,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3670⟩,⟨Z343,(R u121 Z1277 121),(R u121 Z2516 121),Z3964⟩,⟨Z544,Z1553,Z2859,Z4071⟩,⟨Z814,(R u101 Z1890 101),Z3328,Z814⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1141 21),Z2329,Z3800⟩,⟨(R u65 Z434 65),(R (R Z1366 u28 28) u59 59),(R Z2644 u116 116),Z3992⟩,⟨(R u108 Z598 108),Z1591,(R u121 Z2939 121),Z4124⟩,⟨Z920,(R u101 Z1941 101),Z3447,Z920⟩⟩,⟨⟨Z158,Z1182,(R u106 Z2372 106),Z3885⟩,⟨Z488,Z1500,(R u52 Z2665 52),Z4021⟩,⟨(R Z670 u69 69),Z1656,(R u121 Z3041 121),Z4146⟩,⟨Z956,(R u36 Z2016 36),Z3540,Z956⟩⟩,⟨⟨Z247,Z1218,Z2417,Z3927⟩,⟨Z513,Z1532,Z2797,Z4042⟩,⟨(R Z747 u16 16),(R u36 Z1773 36),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z747 u16 16)⟩,⟨Z1018,(R Z2063 u100 100),Z3613,Z1018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
