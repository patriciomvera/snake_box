import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2600980 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15771877406) (lf 155653) (lf 155653)) (lf 12148056197) (lf 745551) (lf 1657385143260479536)) (node (node (lf 110511187435657) (lf 138550679928886) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 1008921229322191048) (lf 3416479)) (node (lf 117108525703317) (lf 136901614297241) (lf 121510733455517) (lf 3490121)) (node (lf 102815008792731) (lf 21475328048) (lf 1892455) (lf 9663963152))) (node (node (node (lf 4630585349) (lf 14362001443) (lf 4630585349) (lf 4630585349)) (lf 127005875298439) (lf 14027432133) (lf 696373)) (node (node (lf 113809185431687) (lf 16912449603) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 121510330671253) (lf 3473689)) (node (lf 17044108140551) (lf 16845873339) (lf 53332690034775) (lf 3178845)) (node (lf 103914386186389) (lf 13490495621) (lf 8121032807) (lf 85772107743256))) (node (node (node (lf 4764803079) (lf 1597608) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034107016) (lf 5302181903) (lf 141304224768221)) (node (node (lf 1812111379) (lf 138552693194836) (lf 1812111379) (lf 1812111379)) (lf 103916265447589) (lf 122060220809366) (lf 3244331)) (node (lf 100615582834823) (lf 95509714816837451367415836) (lf 123710025162911) (lf 3506535)) (node (lf 7010483411371519295630) (lf 98531217821735768159698950) (lf 1941739) (lf 136349643374616))) (node (node (node (lf 13745036271621) (lf 123157382692916) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 5436465225) (lf 210014103650366)) (node (node (lf 29139004497941) (lf 16643981419) (lf 29139004497941) (lf 29139004497941)) (lf 101717107957927) (lf 53332555817045) (lf 3244349)) (node (lf 1261021641035644936) (lf 516143) (lf 1153045214564942032) (lf 3506553)) (node (lf 1335331) (lf 44535120437257) (lf 909391) (lf 15771861020)))) (node (node (node (node (lf 1335429) (lf 1376419) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 1794253) (lf 2056419)) (node (node (lf 7379454317793297612932) (lf 14228676692) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819226791) (lf 14698586323) (lf 3383707)) (node (lf 99516339626117) (lf 136901614182553) (lf 123709890928797) (lf 3244363)) (node (lf 981871590655615122) (lf 1614019) (lf 1612349146718330918) (lf 100065222246416))) (node (node (node (lf 13221568645) (lf 15435874339) (lf 13221568645) (lf 13221568645)) (lf 101716168335525) (lf 14832738501) (lf 140754200363192)) (node (node (lf 113810124955783) (lf 123158724870216) (lf 113810124955783) (lf 113810124955783)) (lf 12550840499) (lf 990909030104334484) (lf 3391773)) (node (lf 47830433718279) (lf 16845856923) (lf 53332690001951) (lf 3211615)) (node (lf 121506572181645) (lf 14295801989) (lf 16712016103) (lf 11275534360))) (node (node (node (lf 9597689991) (lf 15033761888) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 14966989007) (lf 141304224653533)) (node (node (lf 12013707411) (lf 15772336214) (lf 12013707411) (lf 12013707411)) (lf 846777897163571364) (lf 1794139) (lf 3375413)) (node (lf 118208171532435) (lf 103915996946589) (lf 1008928926708973774) (lf 3285391)) (node (lf 88521357631641) (lf 127008023060679) (lf 1941613) (lf 10940022812))) (node (node (node (lf 84122371432583) (lf 136351522422836) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 6510223437) (lf 17249042656)) (node (node (lf 46732801155093) (lf 138555109113976) (lf 46732801155093) (lf 46732801155093)) (lf 101717107859607) (lf 68725987057749) (lf 3408193)) (node (lf 101715631349911) (lf 4228309039) (lf 1153045214564843680) (lf 3391869)) (node (lf 1466531) (lf 12101532526851584983048) (lf 7449731119) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 1794243) (lf 1859763)) (node (node (lf 9887797121270329483268) (lf 15033983072) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 14698569875) (lf 3293453)) (node (lf 6641530511650192507012) (lf 1116994424494424216) (lf 121510330736797) (lf 3359055)) (node (lf 51131384569877) (lf 1613893) (lf 128108608413863) (lf 116557896908816))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 101716168335497) (lf 14832738445) (lf 16980599003)) (node (node (lf 6493974569610265067656) (lf 136352864600136) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824083) (lf 188022797295686) (lf 3522847)) (node (lf 47832446984199) (lf 4094124061) (lf 6376087583) (lf 3440993)) (node (lf 8117414157133615939724) (lf 56630151028807) (lf 136904835915945) (lf 13087473688))) (node (node (node (lf 13355835527) (lf 16644374648) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 16040714439) (lf 1153060609606910140)) (node (node (lf 14161207443) (lf 15033262176) (lf 14161207443) (lf 14161207443)) (lf 846777897163456660) (lf 16846135515) (lf 3522869)) (node (lf 118209782210711) (lf 851282596235411612) (lf 193520556818524) (lf 3482023)) (node (lf 123705863954585) (lf 118211393151111) (lf 16980484301) (lf 10469531676))) (node (node (node (lf 110511187370119) (lf 109963377180726) (lf 110511187370119) (lf 110511187370119)) (lf 12684992653) (lf 6510223377) (lf 3187075)) (node (lf 86321931657363) (lf 828762948696850582) (lf 68725987057693) (lf 3522881)) (node (lf 720660063086346376) (lf 105015642808479) (lf 15906709669) (lf 3408255)) (node (lf 99517413531813) (lf 110514274869385) (lf 131407344681134) (lf 10603749406)))) (node (node (node (node (lf 1089541) (lf 13422362659) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 5436448781) (lf 991317)) (node (node (lf 95118293049477) (lf 1597547) (lf 95118293049477) (lf 95118293049477)) (lf 401455) (lf 1531274456545656852) (lf 3211543)) (node (lf 1237015) (lf 4228341787) (lf 9298167940976811344028) (lf 3424599)) (node (lf 10478164998020038557708) (lf 117111747322053) (lf 1044962122311188646) (lf 9664552976))) (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 5436465223) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 126458065109076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101716973740197) (lf 122609976631495) (lf 3309863)) (node (lf 118207768879251) (lf 8389107765) (lf 105784551419033653416149022) (lf 3539297)) (node (lf 10551960982613777399830) (lf 56630687948871) (lf 15638012073) (lf 123155503644696))) (node (node (node (lf 7305658333200028598407) (lf 13087703092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 16040714383) (lf 7449862207)) (node (node (lf 15944596496403) (lf 15435915366) (lf 15944596496403) (lf 15944596496403)) (lf 170428463505430) (lf 14698569883) (lf 3473719)) (node (lf 1253401) (lf 516155) (lf 141302345490653) (lf 3375481)) (node (lf 123705863938193) (lf 8486430125394151096454) (lf 1135037413930401964) (lf 117658213859356))) (node (node (node (lf 92919001325701) (lf 126456051843126) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 123709085556937) (lf 3260675)) (node (lf 117108525670547) (lf 101717107974297) (lf 123709890978005) (lf 3293511)) (node (lf 828750302635262088) (lf 175926021685296) (lf 129757943185572) (lf 3539327)) (node (lf 12148088997) (lf 1044945627757707400) (lf 7449747505) (lf 117658348077086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136350046027806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1657385143260282928)) (node (node (lf 110512261177481) (lf 13422362691) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 941365585509941392) (lf 3449251)) (node (lf 99516071190661) (lf 101716973658265) (lf 139103053766813) (lf 3539273)) (node (lf 120407194837147) (lf 1597507) (lf 57731273252903) (lf 10939924496))) (node (node (node (lf 9463472261) (lf 14362632278) (lf 9463472261) (lf 9463472261)) (lf 6715398561535624495238) (lf 14832771277) (lf 2039929)) (node (node (lf 96217938927759) (lf 16913031292) (lf 96217938927759) (lf 96217938927759)) (lf 97318457409704) (lf 120960574963908) (lf 3490073)) (node (lf 30238650343447) (lf 12819325083) (lf 6510338139) (lf 3277149)) (node (lf 88521223348365) (lf 14295867589) (lf 7047274569) (lf 86871619387416))) (node (node (node (lf 2617434119) (lf 13423149128) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 7449862223) (lf 141304224768189)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 103916265447573) (lf 118211594469526) (lf 3260715)) (node (lf 118207768879239) (lf 103916399665309) (lf 123710025097375) (lf 3539303)) (node (lf 8191075032088930599054) (lf 118211393167559) (lf 1958123) (lf 138548666662936))) (node (node (node (lf 40133852209157) (lf 126455917625396) (lf 40133852209157) (lf 40133852209157)) (lf 11879686309) (lf 6510223439) (lf 210014103650366)) (node (node (lf 46731190542357) (lf 16644923512) (lf 46731190542357) (lf 46731190542357)) (lf 101717107957911) (lf 68725987057755) (lf 3277117)) (node (lf 153933305790472) (lf 516127) (lf 1013431976714698912) (lf 3539321)) (node (lf 319523) (lf 57729259970569) (lf 909359) (lf 136349911810076)))) (node (node (node (node (lf 1597573) (lf 12080021539) (lf 1597573) (lf 1597573)) (lf 56628540137479) (lf 1695939) (lf 2056403)) (node (node (lf 7379454317793767399558) (lf 14362001475) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11745419407) (lf 14295916691) (lf 3178761)) (node (lf 117108525670533) (lf 833265998702641304) (lf 139103322218701) (lf 3260747)) (node (lf 981886983952629915) (lf 1630403) (lf 1612345848116068390) (lf 9664225296))) (node (node (node (lf 10000375941) (lf 15436374118) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 15906480325) (lf 17181909176)) (node (node (lf 113811198828687) (lf 126457259802696) (lf 113811198828687) (lf 113811198828687)) (lf 12148170899) (lf 120960574849172) (lf 3490077)) (node (lf 47832447000599) (lf 9224227824150620029082) (lf 6510338127) (lf 3318163)) (node (lf 6936696433977169445004) (lf 7822338331541218279556) (lf 15638257865) (lf 98966247473176))) (node (node (node (lf 10134560903) (lf 15436415078) (lf 10134560903) (lf 10134560903)) (lf 1532077) (lf 16040730831) (lf 141304224653501)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (lf 846777897163571348) (lf 6376104027) (lf 3391797)) (node (lf 118209782145171) (lf 139100905971885) (lf 1008928926708908190) (lf 3375473)) (node (lf 88521357631633) (lf 118210990497927) (lf 8389501005) (lf 11275567132))) (node (node (node (lf 92918464454791) (lf 138550545711156) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 6510223433) (lf 17249009888)) (node (lf 46732801187861) (lf 105015642742935) (lf 53332555767837) (lf 3440961)) (node (lf 101715631349909) (lf 4228309023) (lf 1153045214430625952) (lf 3416479)) (node (lf 1859747) (lf 12101532530700077023240) (lf 131407143362735) (lf 11275583518)))) (node (node (node (node (lf 1335443) (lf 1597475) (lf 1335443) (lf 1335443)) (lf 96218610196615) (lf 1053962173398220994) (lf 1728691)) (node (node (lf 86321394720901) (lf 15435874371) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 8043744303020015894674) (lf 3178773)) (node (lf 7822122132367603810436) (lf 1531963) (lf 139103053717661) (lf 3375445)) (node (lf 10478020865789331144716) (lf 42336097181701) (lf 127008828350631) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 16643981347) (lf 13221666949) (lf 13221666949)) (lf 128104447402121) (lf 15906480269) (lf 16980598971)) (node (node (lf 7674566190327676371080) (lf 138551887888456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6863008549520194945170) (lf 188022797295638) (lf 3178789)) (node (lf 84023517546408279781031942) (lf 8389107771) (lf 6376054863) (lf 3473761)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 128108608430249) (lf 109961363914776))) (node (node (node (lf 11208417415) (lf 16912810108) (lf 11208417415) (lf 11208417415)) (lf 1532067) (lf 13893165199) (lf 1153060609606779068)) (node (node (lf 14161240211) (lf 15772418144) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 14832853147) (lf 3359031)) (node (lf 118209782145159) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3506545)) (node (lf 123705863954577) (lf 127007486173319) (lf 16980484269) (lf 13087506460))) (node (node (node (lf 110512261111943) (lf 116560447045686) (lf 110512261111943) (lf 110512261111943)) (lf 15906349229) (lf 123709085573321) (lf 3219847)) (node (lf 99516071190675) (lf 855785096552431766) (lf 105181121531399715726983196) (lf 3547567)) (node (lf 828750302635278484) (lf 105015844192430) (lf 15637979301) (lf 3441023)) (node (lf 95119098552453) (lf 1044949476249747652) (lf 7449976913) (lf 13087522846)))) (node (node (node (node (lf 872488965) (lf 13423108168) (lf 872488965) (lf 872488965)) (lf 127004935774343) (lf 6241755205) (lf 991285)) (node (node (lf 918828891648401540) (lf 1925315) (lf 918828891648401540) (lf 918828891648401540)) (lf 401453) (lf 121510330785989) (lf 3375385)) (node (lf 17044108140563) (lf 1414164371881811994) (lf 9298167940976811278492) (lf 3473751)) (node (lf 88521223397525) (lf 13758963909) (lf 1071984270166769830) (lf 15771762704))) (node (node (node (lf 1006706695) (lf 12080971828) (lf 1006706695) (lf 1006706695)) (lf 8560081976655523119240) (lf 6376005711) (lf 68726792364093)) (node (node (lf 7674638256168252833928) (lf 14227955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973740181) (lf 118211661586583) (lf 3326247)) (node (lf 87421443301511) (lf 4094009373) (lf 123710025195735) (lf 3359079)) (node (lf 10551960982613777367054) (lf 56630687883271) (lf 136904835670185) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 8781650092566125265038) (lf 25636487262)) (node (node (lf 29138736029715) (lf 15772467302) (lf 29138736029715) (lf 29138736029715)) (lf 170427993604118) (lf 16846119067) (lf 3506487)) (node (lf 1261021641035644936) (lf 4228309039) (lf 141302345490641) (lf 3424633)) (node (lf 123705863905425) (lf 8486466157489704943750) (lf 1957999) (lf 123155772080156))) (node (node (node (lf 110511187370117) (lf 12214689846) (lf 110511187370117) (lf 110511187370117)) (lf 3288719399) (lf 114912724066449) (lf 3293443)) (node (lf 117110136283283) (lf 136901614297269) (lf 139103322218715) (lf 3375433)) (node (lf 1269787) (lf 21475344444) (lf 127558517031076) (lf 83572547584016)) (node (lf 11342749829) (lf 1044949476249747592) (lf 7315529777) (lf 123155906297886))))) (node (node (node (node (node (lf 1106053) (lf 138549069316126) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1695949) (lf 1657385142991847472)) (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 1008921229322190992) (lf 3514795)) (node (lf 117108257235077) (lf 136901614280873) (lf 123709890928845) (lf 3162443)) (node (lf 120407060603027) (lf 565315) (lf 61029808136231) (lf 11275468816))) (node (node (node (lf 10000343173) (lf 15033172003) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 15906513101) (lf 25233924200)) (node (node (lf 113810124972175) (lf 116561655005256) (lf 113810124972175) (lf 113810124972175)) (lf 97318457409680) (lf 120960574963860) (lf 3522841)) (node (lf 47830836387863) (lf 16845889723) (lf 53332690001999) (lf 3293533)) (node (lf 103914654638229) (lf 117111747289221) (lf 66527500755017) (lf 10200834072))) (node (node (node (lf 4764917767) (lf 14228455508) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 139105067180253)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 101716973625493) (lf 122060220711062) (lf 3309867)) (node (lf 118209782161559) (lf 139100906021045) (lf 122610245099679) (lf 3309933)) (node (lf 8191210140627843104918) (lf 127007486189767) (lf 1925347) (lf 86871887822876))) (node (node (node (lf 40133852274697) (lf 12080472116) (lf 40133852274697) (lf 40133852274697)) (lf 12685025453) (lf 53331750395977) (lf 141304224751841)) (node (node (lf 29138736029701) (lf 16912449643) (lf 29138736029701) (lf 29138736029701)) (lf 105015777091751) (lf 53332555816989) (lf 3350935)) (node (lf 153933305774088) (lf 4228341815) (lf 1153045214564941984) (lf 3187075)) (node (lf 1351843) (lf 12101532530700077023300) (lf 7449927759) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 12080930868) (lf 1204359) (lf 1204359)) (lf 10846928735012479320070) (lf 1794255) (lf 2056371)) (node (node (lf 7379454317793767399556) (lf 14362894422) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 16040452263) (lf 14698602707) (lf 3227913)) (node (lf 117110136348821) (lf 1116994424628740264) (lf 139103322218653) (lf 3293515)) (node (lf 981886983818403986) (lf 1728707) (lf 13208364209916567142438) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 13758931085) (lf 16712007864)) (node (node (lf 927837191354310790) (lf 13422649416) (lf 927837191354310790) (lf 927837191354310790)) (lf 12550856883) (lf 1761367) (lf 3522845)) (node (lf 47832446984211) (lf 1548349) (lf 6510338079) (lf 3375457)) (node (lf 8117288054694580748428) (lf 1630279) (lf 15638257833) (lf 100065759117336))) (node (node (node (lf 11208302727) (lf 1376363) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 14027448463) (lf 139104127525053)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 828761849185206420) (lf 6241869851) (lf 3424565)) (node (lf 100615985488007) (lf 139100905971869) (lf 1843297) (lf 3441009)) (node (lf 123705863954589) (lf 127007083520135) (lf 8389500973) (lf 98966515908636))) (node (node (node (lf 110510650499207) (lf 12214362166) (lf 110510650499207) (lf 110510650499207)) (lf 11611185293) (lf 53331750363153) (lf 141304157634784)) (node (lf 83418980732527781374738436) (lf 855785096552530086) (lf 68725987057741) (lf 3473729)) (node (lf 101715094446217) (lf 4228243487) (lf 1892579) (lf 3359103)) (node (lf 1351717) (lf 12101532530700077006856) (lf 131407344877774) (lf 98966650126366)))) (node (node (node (node (lf 1597587) (lf 1335363) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 1679437) (lf 137454121795762)) (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 1744981) (lf 3227925)) (node (lf 7822230220957885309074) (lf 4228358203) (lf 139103053652125) (lf 3391829)) (node (lf 10478164980977407000588) (lf 46734143692805) (lf 1071984270166999238) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 16644333688) (lf 13221798021) (lf 13221798021)) (lf 101716168319113) (lf 8707854109071898083468) (lf 16846119099)) (node (node (lf 7674638247921714299016) (lf 117661971955796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 188022327394326) (lf 3211559)) (node (lf 87421443301523) (lf 4094074925) (lf 6376054815) (lf 3490145)) (node (lf 8117414157133615890572) (lf 47833655336967) (lf 16712016073) (lf 116558433779736))) (node (node (node (lf 13355901063) (lf 100067638165556) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 16040845519) (lf 1139548160517701820)) (node (node (lf 7748434236364146507923) (lf 136354475212896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036613654) (lf 16846151899) (lf 3408183)) (node (lf 6715326495144419672198) (lf 1564735) (lf 193520556818512) (lf 3539313)) (node (lf 88521223381137) (lf 127008023044231) (lf 15906480301) (lf 109961632350236))) (node (node (node (lf 84122371432581) (lf 117659958689846) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 114912858284177) (lf 3227907)) (node (lf 117108257235091) (lf 855784546461073558) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 828746454143238280) (lf 105015844126878) (lf 15906414757) (lf 3473791)) (node (lf 11611218085) (lf 936859236700815496) (lf 7449944145) (lf 109961766567966)))) (node (node (node (node (lf 1409359877) (lf 14227767331) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 7315497029) (lf 1024085)) (node (node (lf 918828892453707908) (lf 16643981379) (lf 918828892453707908) (lf 918828892453707908)) (lf 401425) (lf 121510330785941) (lf 3408153)) (node (lf 30238247673875) (lf 12819341499) (lf 9298167940976408625308) (lf 3490135)) (node (lf 103914654638235) (lf 14295834821) (lf 1071983720075411622) (lf 136349106503696))) (node (node (node (lf 1543577607) (lf 12215189558) (lf 1543577607) (lf 1543577607)) (lf 8560118005452542083208) (lf 7449747535) (lf 1711436585126035516)) (node (node (lf 1204243) (lf 15772319828) (lf 1204243) (lf 1204243)) (lf 103915996995749) (lf 122609976533143) (lf 3162411)) (node (lf 100615985504407) (lf 8389107757) (lf 123710025195679) (lf 3424615)) (node (lf 88521357615255) (lf 98530627489893313900199942) (lf 893035) (lf 10201423896))) (node (node (node (lf 13745036271623) (lf 116560312827956) (lf 13745036271623) (lf 13745036271623)) (lf 4094042157) (lf 1712209) (lf 25636487230)) (node (node (lf 46730922074131) (lf 136354877866086) (lf 46730922074131) (lf 46730922074131)) (lf 1396149973036613654) (lf 9224371956933029675162) (lf 3522871)) (node (lf 1261021641035644936) (lf 4228309023) (lf 141302345474257) (lf 3449251)) (node (lf 725166411895472272) (lf 1646665) (lf 909415) (lf 126454307012636))) (node (node (node (lf 110512261111941) (lf 15772074038) (lf 110512261111941) (lf 110512261111941)) (lf 4228259887) (lf 123709085556881) (lf 3326211)) (node (lf 86321931657349) (lf 101717107875993) (lf 123709890977949) (lf 3424585)) (node (lf 10404369013426501148690) (lf 175926021685296) (lf 129757540286628) (lf 85771570872336)) (node (lf 12148121765) (lf 1044949476249731208) (lf 7047094321) (lf 126454441230366))))) (node (node (node (node (node (lf 1204357) (lf 1376291) (lf 1204357) (lf 1204357)) (lf 30239724199943) (lf 1679555) (lf 1657384043480219696)) (node (node (lf 7379454313395251101828) (lf 14227767363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 14430150867) (lf 3547567)) (node (lf 117110136316053) (lf 136901614280857) (lf 139103322218709) (lf 3195211)) (node (lf 837756402579759250) (lf 581699) (lf 1612349146718330950) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 14027432077) (lf 17181909224)) (node (node (lf 96217938911367) (lf 117661166649416) (lf 96217938911367) (lf 96217938911367)) (lf 12282405043) (lf 117112082825364) (lf 3326235)) (node (lf 30238247673863) (lf 12550824091) (lf 6510338135) (lf 3342685)) (node (lf 121506840682637) (lf 13758931077) (lf 8121032777) (lf 10939990040))) (node (node (node (lf 4765048839) (lf 14362673238) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 14027448519) (lf 139105067180221)) (node (node (lf 10403094675) (lf 14362173526) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 999917328870719638) (lf 3326251)) (node (lf 100615985488019) (lf 139100906021021) (lf 122609976598687) (lf 3342701)) (node (lf 8191210140627843072142) (lf 113812943986823) (lf 2056427) (lf 10469269532))) (node (node (node (lf 9740205138888510980100) (lf 15772057652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686285) (lf 5436448841) (lf 17249042680)) (node (node (lf 46730922074117) (lf 16913358972) (lf 46730922074117) (lf 46730922074117)) (lf 105015777091735) (lf 53332555767885) (lf 3375425)) (node (lf 101715094462613) (lf 4228341791) (lf 9445746397716005126304) (lf 3219847)) (node (lf 1368227) (lf 12101424440460528091144) (lf 7449927727) (lf 10603487262)))) (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 10847144907794593103878) (lf 1925327) (lf 1859795)) (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (lf 12819226767) (lf 14430134419) (lf 3178765)) (node (lf 117110136283269) (lf 1116994424628641944) (lf 139103053717709) (lf 3342667)) (node (lf 1286173) (lf 1859779) (lf 1612349146650951718) (lf 109960827043856))) (node (node (node (lf 13221601413) (lf 1335403) (lf 13221601413) (lf 13221601413)) (lf 101716705222823) (lf 15906611405) (lf 140754200363192)) (node (node (lf 114910844690577) (lf 15772221512) (lf 114910844690577) (lf 114910844690577)) (lf 12282388627) (lf 52232641372183) (lf 3490079)) (node (lf 47832447049751) (lf 4094124085) (lf 6376087639) (lf 3408225)) (node (lf 8117414157133615939732) (lf 47834058006599) (lf 136904835915977) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 1925288) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 14966972615) (lf 1153060609606910172)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 846776247694688404) (lf 14967087323) (lf 3506485)) (node (lf 118208171532423) (lf 139100905906333) (lf 53332690051153) (lf 3457393)) (node (lf 88521357598865) (lf 127008023109831) (lf 13429788191944845393964) (lf 100066027552796))) (node (node (node (lf 92919001325703) (lf 13087719478) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 5436416017) (lf 3162371)) (node (lf 83418980840616371454885892) (lf 855785096552530070) (lf 53332555702301) (lf 3506497)) (node (lf 6789122479188201341064) (lf 105015911309471) (lf 15906709701) (lf 3383707)) (node (lf 1315075282931302404) (lf 114912455614661) (lf 131407344877742) (lf 100066161770526)))) (node (node (node (node (lf 873787397950718084) (lf 1597603) (lf 873787397950718084) (lf 873787397950718084)) (lf 100616656707719) (lf 6241787981) (lf 1024121)) (node (node (lf 112710479126669) (lf 1925187) (lf 112710479126669) (lf 112710479126669)) (lf 3288719377) (lf 51132995510293) (lf 3277077)) (node (lf 7822230220957885309060) (lf 4094124059) (lf 8265136760400524181660) (lf 3359063)) (node (lf 10478164998020038606868) (lf 11953832472922519257092) (lf 1071984270166999206) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 16912449571) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 1695823) (lf 1135045110511911098)) (node (node (lf 7674638256168252850316) (lf 123159530176596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136010772) (lf 1540282755446259734) (lf 3227943)) (node (lf 100615582834835) (lf 4094074909) (lf 6375989279) (lf 3514795)) (node (lf 1302559) (lf 56629748359175) (lf 16712016041) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 12080144436) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430754) (lf 14966972559) (lf 1153060608667254972)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (lf 170428463505446) (lf 14967070875) (lf 3424567)) (node (lf 7895918115861830975622) (lf 4228341815) (lf 193520556802128) (lf 3252619)) (node (lf 123705863938201) (lf 7896134315035445444742) (lf 139104127393965) (lf 116558702215196))) (node (node (node (lf 92918464454789) (lf 123157516910646) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 123709085573265) (lf 3252619)) (node (lf 99516339626131) (lf 101717107974313) (lf 105181121531399715324264476) (lf 3227975)) (node (lf 828750302635278472) (lf 175926021685296) (lf 129757943185604) (lf 3506559)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 7449944113) (lf 116558836432926)))) (node (node (node (node (lf 2483101701) (lf 14228414548) (lf 2483101701) (lf 2483101701)) (lf 127005338427527) (lf 7315628109) (lf 1024053)) (node (node (lf 87420906365063) (lf 16644595832) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 117112149942421) (lf 3424537)) (node (lf 47830433718291) (lf 12685107355) (lf 1826911) (lf 3539287)) (node (lf 121506840682651) (lf 117111478853765) (lf 1908841) (lf 138548129792016))) (node (node (node (lf 2617319431) (lf 1376323) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 6375989319) (lf 141304224768237)) (node (node (lf 1543675923) (lf 136353669906516) (lf 1543675923) (lf 1543675923)) (lf 103915996995733) (lf 122060220809414) (lf 3195179)) (node (lf 118208171548823) (lf 8389107741) (lf 123710025162959) (lf 3457383)) (node (lf 122608365609119) (lf 98531217785703672605851654) (lf 909419) (lf 15771828248))) (node (node (node (lf 40133852209159) (lf 117659824472116) (lf 40133852209159) (lf 40133852209159)) (lf 7315267629) (lf 53331750412361) (lf 25636356158)) (node (node (lf 15944596496389) (lf 138553901154406) (lf 15944596496389) (lf 15944596496389)) (lf 1396149973036613654) (lf 1810525) (lf 3440955)) (node (lf 153933305790484) (lf 516151) (lf 141302345474209) (lf 3473785)) (node (lf 1008894837821505680) (lf 40136939708425) (lf 7449927759) (lf 10469859356))) (node (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 3288719375) (lf 123709085524113) (lf 3350935)) (node (lf 99516339658901) (lf 136901614297257) (lf 139103053766869) (lf 3457353)) (node (lf 87421711769747) (lf 21475344432) (lf 129757942939812) (lf 86871082516496)) (node (lf 11611185285) (lf 745549) (lf 1657385143260479568) (lf 10604077086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12c2475c35d06f5 0x168443c48ed8766 0x1a7c3ae873091df 0x23ce15382ee91e3) (w 0x23d608481f705a1 0x5a47bc36b0cbd 0x12da47cc07100f6 0x23ee34d86890e2e)) (q (w 0x10b404d48fd82c6 0x23fe29484b68137 0x1bec480c76f0e2d 0x24163b786d29207) (w 0x242616c89078d36 0x2436074890b82be 0x1da247bc52d11ed 0x18442cb47698ed6))) (q (q (w 0x2446095815e921f 0xb3a489c5dd0cb9 0x2456309849f03f2 0x104c04e80a10169) (w 0x66c0638186922f 0x2466480869a8337 0x1dcc32f491b8966 0x214248ec7190d06)) (q (w 0x14f4209491f80de 0x3e400b49218a86 0x248e25184a50066 0x193c492c60b0949) (w 0x24a609782d8924f 0xb2a495c76f0ed9 0x5a496c2cf046a 0x12d2497c1350276)))) (q (q (q (w 0x24742594931825e 0x24ce0978535123b 0x24d629f83c30989 0x24de087839f094d) (w 0x18b247fc12511fd 0x7440bb4939860a 0x24f63b586a89277 0x41c252493f8e5e)) (q (w 0xc242dd862e9283 0x218441d886b0cca 0x1ba24a1c86910b6 0x1dbc39649458ed6) (w 0x15544a4c76d128f 0xc0c18388509297 0x1b363ae86cc929b 0x253e39f87510e35))) (q (q (w 0x1cbc4a8c76b0e29 0x25561ce83f892a7 0x1c5a4abc5b90aed 0x25662588947928e) (w 0x16624adc2190b31 0x1cdc39a495d8792 0x15544b0c6ef12bf 0x154a4b2c37d12c7)) (q (w 0x130a4b3c77712be 0x150426049698792 0x25b6342877692d7 0x21a24b7c3990945) (w 0x25c64a6883b0612 0x197a4b9c3cb0989 0x1dbc373497586be 0x25e6319832a92ef))))) (q (q (q (q (w 0xb5c4bdc9050dcd 0xc243e5497d86fe 0x41c3eb497f8fc6 0xe6425549818f9a) (w 0x26160e481c29307 0x155a4c3c6d305ad 0x20ea0cac195127e 0x216a49fc845020e)) (q (w 0x1d2a4c4c8a5020e 0x16ec316498b8ede 0x263e3068650931b 0x1aaa4c8c97b06fd) (w 0x1cb42aa46ab8d0a 0x1b14395870c9327 0xbc24cac2450806 0xaac1654997842e))) (q (q (w 0x266e07d80169333 0x1b1a220c4410961 0x1292363c2450cfe 0x85c179499d890e) (w 0x26861a68652933f 0x21724d1c63304ad 0x26064c080ff0202 0x104a4d2c5130949)) (q (w 0x1faa4d3c5010a22 0x25841bf49a98392 0x20ec17e88549357 0xc0c17c883c935b) (w 0xbf43e749ad935a 0x10841fd49af8f96 0x98c12b49b187f2 0x1dae3b586ca9367)))) (q (q (q (w 0x227e41a889f002d 0x26d617e830910fd 0x130a4a9c9530aad 0x3e425549b78796) (w 0x26ee1a682ca9373 0x1db24dec21105e5 0x26fe1bf897792ee 0xe7416786130951)) (q (w 0xc1431449c183f2 0x7940f3823c9387 0x1d6e3ae875a938b 0x14ec4b949c78dd6) (w 0x272e0eb81709393 0xbc239dc76f0e75 0x18c426e49cd8c26 0x27462818412939f))) (q (q (w 0x1db2362c6c50489 0x10a4209476d9316 0x61426e498b899e 0x25dc48941858922) (w 0x1fa43f9801693a7 0x4fc0a181390fe7 0x223449787f893ab 0x26ea497c9d51046)) (q (w 0xf1445349bb854e 0x25ec1bd49d5879e 0x33c1d4801693af 0x10a420984d10c2a) (w 0x22bc0f384a5094e 0xcc018857a93b3 0x2764062801713b7 0x276624381e70982)))))) (q (q (q (q (q (w 0x266a4d3c9a71245 0x10a42bb499b821e 0x22bc2678413085e 0x13541d1841293bb) (w 0xcc00b80c90c2a 0x27644ee84a50946 0x22bc1eb88a5090e 0x164402b81e70716)) (q (w 0x10bc20949d98b26 0xc425384ab0912 0x15ec114826f0406 0x23240f3839d0aee) (w 0x9c16749dd8c5a 0x143c211835307fa 0x104c00b83990956 0x277e30984890916))) (q (q (w 0x104c15584d10c29 0x12941cf8399002e 0x277e4cd89df094e 0xbec1118247049e) (w 0x79c0c789dd060a 0x12aa4eec62d1192 0x14441cc89e18216 0x12242458413002e)) (q (w 0x27743ec89e3934e 0x260e288898293bb 0x12aa4f2c4890826 0x23e41cc83fd0846) (w 0x23e6244848b0826 0x23e44f3c39d094d 0x3d400b48f98716 0xe2c47c89e9820a)))) (q (q (q (w 0x117402d83fc91f3 0x129c4c584a493d7 0x135431b498b93d2 0xb524f4c251049e) (w 0x262c26042d592f6 0xbec3d6498b890e 0xc1c42a49ed8f56 0x1f0a4f6c9ed0602)) (q (w 0x190430a49ef8c3e 0x4e425282b313e3 0x59e243898b02ce 0x25f24c3c689130d) (w 0xe8c251497d86be 0x27ce1af82d69317 0xb5a4fac6e706f5 0xcdc4fbc35f13ae))) (q (q (w 0x27ee07e817893f3 0x70422784d70a91 0x190425244d7838e 0xf1447c49fd8c2a) (w 0x23e62c8805703ce 0x104a4ffc39d0af5 0x10ac4f04a018912 0x122c32a8413002e)) (q (w 0x18cc4d385130912 0xce419b87c30f42 0x27fa4f0c7bf065a 0xe6428784ab0062) (w 0x18d631a86149407 0x277c4d3810d13c9 0x277e1118247049e 0x277a4f2ca0313dd))))) (q (q (q (q (w 0x18b40f3830505f6 0x27964f287aa93bf 0x122c251850f13dd 0xe2c1cc89e5002e) (w 0x27963d5805703ce 0x279a501c63113dd 0x27844fb4a058912 0x1eb450280c90566)) (q (w 0x1224501861505c2 0x277c3d589e50826 0x79c1c583c50c5a 0x164c2c88057040a) (w 0xbfc3d449e18f7e 0x27944fb87ac93cb 0x279619b862d040a 0x2792501c2e10615))) (q (q (w 0x269a4f2c7ab0b22 0x79c1c583d7090e 0x1c742584a0580ae 0x149c16b86db0d0a) (w 0x8643d68a0786be 0x28141e787b70f52 0x8141d689e50f42 0x1c624f0c9e10f7e)) (q (w 0x28263b989e58eba 0xc143d44a0b8962 0x27862c8862d13c2 0x12c2506c36306fd) (w 0x1bf2507c6890e2e 0x284e3988a118eba 0x1d7436b4a1587d6 0xb5c50bc7730daf)))) (q (q (q (w 0x1d5c33a4a198cbe 0x176250dc0030d82 0x28762bb857b04de 0x1764134826f0481) (w 0x28861a58256943f 0x2882511c4df0951 0x1c642584a21868a 0x257c2aa4a258d06)) (q (w 0x1a2436982da944f 0x28ae1d48a1c9453 0x12c2516c2a70599 0x18743e14a2f8a4e) (w 0x264a519c7b51463 0x12c451ac7170d12 0x149c51cc46b146f 0x1b9c1bf4a3b875a))) (q (q (w 0x60c28184dc947b 0x1e840c187a2947f 0x137c275852d09ba 0x1cb2520c5570aaa) (w 0x1eb41af8a41130e 0x123431887a90432 0x1efc102838b0826 0x1edc1e789e10f6a)) (q (w 0x15da4c3c46b1476 0xd7c1bf4a3b8ba2 0x290e2e885789483 0x164431687a90452) (w 0x18cc30a4a458b26 0x5c12b8a478562 0x15dc2bc83a703ea 0x29144c34a498ba2))))))) (q (q (q (q (q (q (w 0x29162128576930f 0xd1e1a3834f04ad 0x10d24e8c51513a1 0x95c00b85d70066) (w 0x60c0c080c70826 0x27441a381b50362 0x5c31881849497 0x292c04b80930826)) (q (w 0x197a0c2c1cb13a2 0x29362aa8a4b9292 0x29461b18a4f8a5a 0x71c0e1832306e5) (w 0x19f633f867c86e7 0x95a33fc2ab01a9 0xb34165836f04d6 0x1852529c2a711e6))) (q (q (w 0x261c5184a55855a 0x1c724c3c9e10f6a 0x295e36d8a318e6e 0x28ca501c2b91405) (w 0x149c2a84a3393c2 0x266252dc7b714b3 0x23d400b899981ee 0x29761d68a0691eb)) (q (w 0x197a52fc0f71375 0x1e8a530c2ef06aa 0xd541b182ef028e 0x27b2531c2af0cbe) (w 0x1a0c3b98a630c42 0x298e3d684b10e32 0x104c0d984d90c29 0x15dc2e8802d0c7e)))) (q (q (q (w 0xb844ed83a10af6 0x6ce3d687bf0716 0x18b24edc1091375 0xd1c53180170366) (w 0x1e8452e87ad043a 0x1cb452d84df09d6 0x149c25887170d12 0x8140f3838b1466)) (q (w 0x1efc2c9859100ae 0x1ecc1e487b7078a 0xeb44f087b5130e 0x261e1af8a188367) (w 0x147c310862d13da 0x1ed42c882050366 0x18c430a41b393c2 0x104c2eb825693c3))) (q (q (w 0x195c32986310c66 0x1ed22ebc9d1068e 0x16443134a338c42 0xdea0d9c1b314b7) (w 0x298e2a88a5d92c2 0x155a4acc9590aa1 0x187c42e4a6588d6 0x1a1438e84b494cf)) (q (w 0xb6a534c2dd0db6 0x29ae38e86850db6 0x1a92380c7370e01 0x4640b146a58d0e) (w 0x29be238855494db 0x155a538c0e30f99 0x19d40014a7388ba 0x6040e246758cee))))) (q (q (q (q (w 0x18d624686348cef 0x57a53ac0350405 0xe442bd4a778232 0x29ee15382c894f3) (w 0x95a36ec6870db9 0xd5432e4a7d842a 0x1a1e34386d094ff 0x29ea368ca1b0489)) (q (w 0xbec5164a1b83fa 0x2a0e23583e49503 0x100a360c6c10489 0xd0c12b47098e12) (w 0x1d443a743498692 0xf92542c7330e9f 0x60c26e4a879426 0x2a2e33486269513))) (q (q (w 0x280a523c48f148d 0x188441d4a038452 0x2a3e11482fb151b 0x108421680890169) (w 0xa743c28577006a 0xa2c141883d12fa 0x18c42098a8f0446 0x79c1c586150b8e)) (q (w 0xf3c2c9859100ae 0x8141e482291406 0x5c01a8576951f 0x79c1c58a8f091e) (w 0x2a3e2c9859100ae 0x185424685d10825 0x280c54785c10c7e 0x296c1e785930716)))) (q (q (q (w 0x2a3e01882ca9407 0xb2a044c0270111 0x280c3164a9184d6 0x1b4c4f94a038b22) (w 0x1bfa54ac6891527 0x2a5e35086ff8ea2 0x2152538c0e914e1 0xc9c12b4a998c42)) (q (w 0x18fc2e984dd0c2a 0x29242bc84130c92 0x2a6e54b81649493 0x292254ec5910c59) (w 0x29261c585790b82 0x79c00b83a70af5 0x25f254fc38b00ae 0x2a7c2094aa1853a))) (q (q (w 0x12341c5862110ce 0x15c0f38a49091e 0x8541e785930b22 0x155454a872c9493) (w 0x2a62551c46b153f 0x11c43c74aa5953e 0x2d45528aa788d6 0x12042098545015a)) (q (w 0x290c2e083ab005e 0x292428f85790af6 0x2a741178231060a 0x15c102854d0716) (w 0xf3c1e484950b26 0x164410a82191406 0x175c4fc87d4815b 0x79c457887110b6)))))) (q (q (q (q (q (w 0x254c24c49f9840a 0x188453c87cd09d6 0x27da4a9c46b14e2 0x171c43e8651065a) (w 0x27e44a985d70b82 0x86410a80ad1386 0x164410281e70716 0x6cc1e783c90b26)) (q (w 0x72c3c240ad9406 0x25f408c829d038e 0x1e124a9c35f121a 0x27e60e381cb1542) (w 0x1e140e580930369 0x25f400b829d0212 0x20ec1a689f90292 0x2a7c29687eb12a6))) (q (q (w 0xe2c4e8846b0716 0x1a0438a849892a7 0x155c2bd872f0722 0x11ac3e584eb01c6) (w 0x27e617d8a7a93a3 0x104a524c6eb06fd 0x213c1c5848d1486 0x185431f857894f3)) (q (w 0x2a742eb82e114f2 0xf3c0f3838b043a 0x213c2c8859313a2 0x2a7c28f89528baf) (w 0x88c41e828b0512 0x79c4e8884f0bae 0x164c2c88057040a 0x280c0d9846b079e)))) (q (q (q (w 0x1943c245d7815a 0x2746478855692a7 0xbec4794a0382ca 0x2a862e9857894f3) (w 0x210a552c12305b9 0x2b605683c90bae 0x3a416b890702c9 0x241e4a8869c8baf)) (q (w 0x2aa6338866f0005 0x21aa47ac30511e9 0x8644294aab8c42 0x2a961b58aa4955b) (w 0xcd419782990da1 0x25f402f8063023a 0x21ac2eb890d13ee 0xd7c3148853060a))) (q (q (w 0x1644102854d0cd2 0x20dc47283c91166 0x2b455688811142 0x12d2056c1b30c3a) (w 0x1b4609585d794d6 0x29ae10283ad1102 0x1644556c2fb0c59 0x23340d98a6b155f)) (q (w 0x246425a4a6b815a 0x2ac609589199222 0x25b638e896d0cb5 0x1542535ca6b1555) (w 0x18745354aab89d6 0x2ace0c1841294d7 0x1bac55ac75d0d3d 0xdfc55cc15f156f))))) (q (q (q (q (w 0x215410c883a9577 0x8141d6885f140e 0x297c4ed8016957b 0x297e06b815e93b7) (w 0x86417d89db0f95 0x276e02b81e70716 0x29b255fca070f9d 0x2e426b8a6d80b6)) (q (w 0x117423887890396 0x1a2434d872d0aaa 0x281c51787ef0e2e 0x2b062a683ad0a4e) (w 0x20f4561c35d05b9 0x49438e86850db6 0xa241418ac111fe 0xd3447a82230516))) (q (q (w 0xeb41c589db157e 0x2af402b820503ce 0x6cc0568a6b0c42 0x23fe29389588e3b) (w 0x1c761d6871d09d6 0x2b43108aaf1579 0x276c4f9887493b7 0x1b4c056871d040a)) (q (w 0x19c437a839693b7 0x148c23484030e0a 0x155c01083e10a56 0x1cb40b284990aa2) (w 0x276c344869b0e26 0x222c0d984eb01c6 0xe5e056871d118e 0x1f641a688f5108d)))) (q (q (q (w 0x188455e871d072e 0x29ac02b81e70716 0x251438a40ad815a 0x1bd627587ce872f) (w 0x592382c1250fdd 0x1c56072871380c6 0x120238ec6e70701 0x1fdc27a8185082a)) (q (w 0x147c291852d0e42 0x1af454f85570ce2 0x9143c8846b0e5a 0xa644ec86890fae) (w 0xcd419b832f053a 0x25f41e483cf0da6 0x85445a82d713ee 0x21cc1858a0706be))) (q (q (w 0x79c2a683ad0716 0x207431c8057040a 0x2b442e88bd1176 0x1a2438b8a2e830b) (w 0x1c861d68a2e8e2f 0x2b40c282191089 0x6141828844830b 0x6162c8862d015a)) (q (w 0x72c1b98a6d0171 0x1a243ec87930d36 0x1b4c19b8295053a 0xb5c4fb897d042a) (w 0x114c223835f108e 0xf5c42f88750ff2 0x147c02b82050716 0x129247ac52d0a4e)))))))) (q (q (q (q (q (q (q (w 0x57c2ab80d709be 0x104a4a2c69b0e5a 0x13fc4ecc2b304aa 0x27f42528429019e) (w 0x276430a49db894e 0x128c320850f09fe 0x276c06280170066 0xe2c1e784870982)) (q (w 0x27662c9805703ce 0x232447a83c513b9 0x15c0f3838b13b2 0x149c28f85930b22) (w 0x276e24384c091eb 0x164431682e9108e 0x149c47a89dd8432 0x28e442148f58a3e))) (q (q (w 0x262c20949fd875a 0x18542e386310c82 0x2774423844f0972 0x23d42c9838b13fa) (w 0x8640d98a5b030a 0x12e62c8862d05c2 0x18c4320896f0825 0x27ac2aa49dd8c2a)) (q (w 0x143c25580d702ca 0x27724f5c72d0d36 0x17042bb49dd9402 0x1c5c1ce89eb13ba) (w 0x12e41e483c5108e 0xe2c10c862d05c2 0x23d42c98591075a 0x12e60d98a5b030a)))) (q (q (q (w 0x27fa38bc5f90aa9 0x1f524eec5930b22 0x216a4f5c7cf1546 0x1b9c1bd833708d6) (w 0xd7c5498a9f0d12 0x4cc061819293fb 0x105434786990122 0x1afc20986710ce6)) (q (w 0x1fbc12285450d7a 0xd8c1ac83610536 0xe0400f803d00ca 0xadc0af816506f6) (w 0x1aa4365869f0dde 0x1cd434086830d0a 0x11ac2aa872f0e62 0xf3c4ec833701c2))) (q (q (w 0x21ec43e885510e2 0xe2c4fe8875101e 0x4ce10288f513d6 0x121c4538aa310e9) (w 0xe2c09985131246 0x23d402b820503ce 0x1644316822913ba 0x19c651c88708267)) (q (w 0x8a44ee8133140e 0x8141d6862d0616 0x12e40c288f50b22 0x1aca099c1b314b6) (w 0xc0f7866f0eca 0x7c08e81270536 0xadc0af81650702 0x1a14365869f0dde))))) (q (q (q (q (w 0x1cc439a86810d06 0xcdc23585550e5e 0xf144ef41ef81c2 0x164c2c880570716) (w 0x10a427f84128973 0xf5c24384a7094a 0x149c51b466f8716 0x19bc23583cf108e)) (q (w 0xeb442784b91086 0xe2c0f380571336 0x16440c281331272 0x6162c889388267) (w 0x1c64341877312e9 0x19ce29384b70973 0x211a340c72d0aa1 0x1a161d68683940e))) (q (q (w 0x1f2c347c33f13ed 0xe2c1e78487134e 0x213c02b820503ce 0x2a7417d883d0d0a) (w 0x4cc0c2820510a6 0x1a161d4857a830b 0x1a661c08ab702c5 0x6142c889391089)) (q (w 0x23045338185815a 0x592056c0ad0266 0x187c440469f81ca 0x1ace0bf81ae8d53) (w 0x79c1c589e307ad 0x25405b46bd80ae 0x1af41e48a048d97 0x1c6609986a88d7b)))) (q (q (q (w 0x155408c851f0981 0x1d96243872d128a 0x1b4c260811905b5 0x1d940f786890a3e) (w 0x22cc35e846b0fca 0x8141e483cf090e 0x20dc47381b3015a 0x23320f7c1331142)) (q (w 0xeb430f81ef0da2 0x1c6409981b3040a 0x7be51a84b68367 0x12aa344ca9702c5) (w 0xe741fe46d18752 0x86409988528e33 0x211a3b2c61f0366 0xabc30a48f58a4e))) (q (q (w 0x5fc06a49238916 0x20ea4cdc0f9128b 0x21524d3c1850eca 0x8640d9885f140e) (w 0x6141d68205134e 0xbfc41d41b3879e 0x21ac102868e934f 0x1af43e689a710aa)) (q (w 0x4cc316876510ce 0x164405681b3030a 0x4ce4b08556815b 0x2b40c2c62312e1) (w 0x19c20d9c5910c5a 0x188446046718a4e 0x2b41808a9c8d1f 0x1d96180862c8d7b)))))) (q (q (q (q (q (w 0x17445218a750aed 0x80c1d5857a92c3 0x18c430a82b3000e 0x12024d3c9610826) (w 0x276605c80b1084e 0x25844d3848d0825 0x91c127825102ce 0x18b431383090446)) (q (w 0x15c1c581e7079e 0xad405685930b22 0x20f20b3c6bd0366 0x281c33845938d06) (w 0x2e2338c3ad040a 0xa5414e879300fe 0x7543c9468386fe 0xdfc19b829d0fb2))) (q (q (w 0x1dbc373868313ee 0x21d41af89f30da6 0xf5c22984470ce2 0x2b410280570716) (w 0x164c0b386bd0366 0x59c35e83ad040a 0x164e1b5893282cf 0x281c338c62110e5)) (q (w 0x1b4e31088b48d07 0x94447c83c90366 0x79c35e83090446 0x2b42c8862d00ae) (w 0x94447c83ad0d06 0xc2402b81e70446 0x1af40b385910c5a 0x2b610280ad0366)))) (q (q (q (w 0x189c056854d0cd1 0xc2431740ad8b22 0x2040e7817682cf 0x1a0e1b1865e8367) (w 0xc9e19483270c29 0xe02194c08502f1 0x155c39a87370dde 0x1cd6183862c8d7b)) (q (w 0xd4a47cc61d10b9 0x149c4ba496184d6 0xb5616a837e934f 0x2aca4eec621116d) (w 0x24840e381c508a6 0x15042b149218716 0x15ec215857893bf 0x27ae0718ab093c7))) (q (q (w 0x129a4fecab90701 0x14d43414a01890e 0xc0409e82ee8d07 0x183413182c8940b) (w 0xfaa131c2690ca2 0x28c05c465188de 0x28d62ee865a940f 0x1dca51bc76d0c09)) (q (w 0x92c1ba4a398eba 0x15b42cc4a5b848e 0x14fc25f4a678b52 0xa9c54789f894d7) (w 0x123429d84be94db 0x2a3e24784c294eb 0x52c44f4a938296 0x2a762378786952f))))) (q (q (q (q (w 0x12d254fc5b50c59 0xbc24a7c58d129e 0x17c2551c05500ae 0x15b42cb4aaf88a2) (w 0x2ae62d7862c9567 0x5da55ec75d0e99 0x9c1664abf809a 0x198a560c10302f2)) (q (w 0x198e39e875d0ee6 0x2b1628584790ad5 0x15f251cca390e79 0x1d4439f42c7858e) (w 0x14ec27e85648e7f 0x176c1d6859c89fb 0x2b1e2d4862c8ea3 0xb34165831d12c1))) (q (q (w 0x2b2607f82d092c3 0xbb237ecabd0df9 0x24043ac4abd843a 0xcaa566c4b31597) (w 0x28242594acf8302 0x2b462ed85949413 0x2302569c181035d 0x2b5e30b8ad58c32)) (q (w 0x26ca56cc5dd1171 0x13c2cc49b3850a 0x2b7608384a695b7 0xb3256fc6110591) (w 0x121c56e4ae18c22 0x19f633e800295c7 0xdd2572c0a3038d 0x93c1a94ae7863a)))) (q (q (q (w 0x2bae10082cc95d3 0xbc2576c28d05d9 0x2bbe15388f30512 0xfaa578c9770cc1) (w 0x11bc2ee86050dfa 0x23cc5778ae68dfb 0x2bce1e683fa95cf 0x1802548ca910599)) (q (w 0x1bcc3784af58bba 0x2bde3bc837d0de3 0x71a57cc36306f9 0xa2e1b882f30516) (w 0x2bee29a8a090d05 0xb2c5778a5315cd 0x29422d4a53854e 0x17741d9894e88b7))) (q (q (w 0x2b9e02982ec929f 0x129239ec75d0e79 0xa4253475d8a0e 0x1dcc29a8a2495fb) (w 0xd8c57b8682944b 0x1ac637986b095ff 0x26fa580c56f0c9d 0x15f24dfc68306c6)) (q (w 0xbc04d4b038c12 0xace0f482b28137 0x17b231bc5c70c6d 0xe2c1ed45ed8b86) (w 0x17be2e185ee87b7 0xf5a1ecc38b07b1 0xe3424943d78716 0xeae1c483aa8927))))))) (q (q (q (q (q (q (w 0x89a111c1e70445 0x79c112422783ce 0x17c62e185f0844b 0x80a2ecc5c10bb1) (w 0x7944d9420383ca 0x2abe2e18aae9367 0x8322e7c5bd0b9d 0x78c107420d83c6)) (q (w 0xef61c383bc841f 0xefa1e0c3870781 0xbec53643bf870e 0x2c1617f898c94db) (w 0x98a561c12f1585 0x170450f42638696 0x24860e68920943f 0x253a220c5330881))) (q (q (w 0x168c37e494f8b46 0x245e00889168dfb 0xa33dc67b0005 0x1afc12240038cf2) (w 0x91636182448cf3 0x100a18dc6df0635 0x1c2c20146bf8e0e 0x1b7e38684028d87)) (q (w 0x1112201c70f0805 0x1a8a222c76f0e22 0x1cdc35746a38e6e 0x1ab637986ac8d5f) (w 0x1afa33cc7670cf1 0x1d5c34646bf8ece 0x1a563ab86948d1b 0x1bda35bc7570d6d)))) (q (q (q (w 0x1d2400146f38eae 0x9163a482448007 0x1a42361c7490d85 0x1cac37c46918e56) (w 0x1be639587248def 0x1b7a33dc72b0cf5 0x1b9435346df8e56 0x1aee37286ba8d4f)) (q (w 0x5a372c89b002d 0xe3400b440b8816 0xe261c48016871b 0x5a383c813002d) (w 0xe0c00b470b9132 0xe2e1c580168707 0x5a1c7c38f002d 0x104400b4407880e))) (q (q (w 0x1c3642080168823 0x5a387c885002d 0x228c00b47119112 0x1cae44680168e4b) (w 0x5a39bc86f002d 0x1ec400b4749912a 0x1d9e44880168eaf 0x5a3b7c859002d)) (q (w 0x1f4c00b478d8f1a 0x5600a8412802f 0x104a3d8c8170825 0x44209400b8016) (w 0x104e41887b08023 0x1c1a372c8310dc9 0x20bc385470783c2 0xe0e40a83828e17))))) (q (q (q (q (w 0x1c321c7c1eb071d 0x206c387470d9012 0x1c4640f87108e1f 0x1caa392c8390e49) (w 0x204439b472b9046 0x1d2641587488e6f 0x1d9a3abc7a70ead 0x20343b74767904e)) (q (w 0x1e0e3c1878c8edf 0x245a00bc7c9002d 0x25ec1bb478d800a 0xe321bbc35d1252) (w 0x12ac24587b1873e 0x1f923e9c507094a 0x227a409c3370672 0x238c0058011002a))) (q (q (w 0x50409b8388902f 0x50409b889e9063 0x21661ae89289083 0x1de4437c6dd05b1) (w 0x7e415582cc910b 0x22364e3837a9113 0x224607a81050e19 0x225642d83b310c5)) (q (w 0xb3244cc5dd10c5 0x228e153889b83ee 0x245e19c833f0f99 0xdda4e3c48b0711) (w 0x4dc3b74377866e 0x8642cb4b078282 0x16742ed865c9613 0x11ac1f64b0b8c12)))) (q (q (q (w 0x5944838498961b 0x268a483c4eb01c6 0x268e32b865304d2 0x197a587c11d0ce9) (w 0x11a42014b118a46 0x3dc3884b1388c6 0x2c5e30584c2962b 0x18c42a2848d147d)) (q (w 0x2c663528754947f 0xaac247814901a9 0x173a58dc0f702fe 0x15423a2c6df0e8a) (w 0x148c5888b1d9292 0x47416c4b1f89c2 0x2c8e29185509643 0x18cc3294b2589c2))) (q (q (w 0xd0412286e2964f 0xe0018696848b 0x27234bc4e51645 0x43425246e3885a) (w 0x1982594c5131647 0xe0a595c36b0a5a 0xfd2596c0fb021e 0x143c4b74b2f878e)) (q (w 0x2cc608784a492df 0x2cce2a38545102d 0x36433d4b358982 0x2ce63788380966f) (w 0x17fa59dc6250ec6 0x11a42ab4b3d8b92 0xd9e1b3865e967f 0x2d062de85bf0bfd)))))) (q (q (q (q (q (w 0x2c3a5a1c4430bfd 0x35c5114b0f824e 0x2d1609182d89447 0x197a4b9c14f12e5) (w 0x35c2524b479256 0x2d2e2fd85569693 0x13125a6c14f136d 0x53c44f4b4f8a8e)) (q (w 0x54c54b4b518292 0x9f41408660952f 0x2d5606b816496a7 0xb4416782a7061d) (w 0x2d661e484be96af 0x79c2e1828d1441 0x54c0a5872496b7 0xe00180ee96bb))) (q (q (w 0x2d7e21f84430b0d 0x1c225b0c6a50ec5 0x36427a4b6388be 0x1b0c33a872301ba) (w 0x18343294b658e12 0x16fc32d4b67859e 0x2dae1ac865e96d3 0x9fe13e827f0375)) (q (w 0x16525b0cb610c49 0x121c2544b6d8792 0x2dc61ac837a96df 0xe225b9c4871645) (w 0x2d240af4b75806a 0x2dde08787249693 0xbd25bcc7010ec1 0x7945ba4b7b8442)))) (q (q (q (w 0x2df60a882f496eb 0x146a5bfc52b0cbd 0xe2a5c0c4a70852 0xccc5b84b83802a) (w 0x2c008872a96e3 0xfb25c2c8c9002a 0x2dc2509c5551426 0x2d1c3734b878de2)) (q (w 0x2e2e54b84c09713 0x2e361e581530985 0x131a5c7c6f106f5 0x28542ab4b91890e) (w 0x2e4e5c4837a942b 0xe443528b5516dd 0x284e2aa8a130e72 0x2d5655a86eb06f5))) (q (q (w 0x5925cac92b12e9 0x24ac3304ab7956e 0x2e66578837e972f 0x2e6e28a8503102d) (w 0xdfa5cec6330ca9 0x241416c4b9f9712 0x2d662438b589743 0x4645d1c3ad0989)) (q (w 0x2c7658e865e974b 0xb625d3c2fb0c55 0x14b432f4ba986be 0x2eb636e82d69757) (w 0x2ebe29585230dbd 0x2ec629585230e11 0x19725d9c7790cb9 0x2e5c3964bb59256))))) (q (q (q (q (w 0x2ede3bc8660972f 0x56e36d86a302b5 0x15425dcc4470901 0x13c42a84bbb89d2) (w 0x7a40f282c8977b 0x4641d684c6977f 0x59447885549783 0x131c30785989787)) (q (w 0x2f1e1ea84c2978b 0x2f26086810f002d 0x2e0e1e183cb1705 0xe2a5e5cba10dcd) (w 0x121c49b4bcd81f6 0xf0c2a384be979f 0x2f4e23a83fa97a3 0x104a5e4c0fb1791))) (q (q (w 0xe3c1c581e913c2 0x1654146822297ab 0x2ad45244bd78b32 0x12fc28f8a4c9493) (w 0xfec01483f2949b 0xd7c5ca8a3c97b3 0x2f6e48282dc947b 0x27ca5eec0fb094d)) (q (w 0x12c1fa4bdf8dba 0x2f8e4e9837e97c3 0xe325f2c4d10c6d 0x252432d4be7891e) (w 0x2af25f4c5511293 0x2bbc5104abd86e2 0x2fb604f80b097d7 0x2fbe29683631731)))) (q (q (q (w 0x17c25f8c1230ff1 0x17c0b14bf38896 0x48c1ae82d897eb 0x2d7e5af855497ef) (w 0x6ea1dec0470779 0x8ea0ddc12306ba 0x82c16d4bf980b6 0x1b14360867b161e)) (q (w 0x10f421c858697f7 0xf944414b5f96be 0x2da5fec387070a 0x205a5ffc0b90046) (w 0x2c1c54c018842 0x129c28284f9018a 0xf5a601c0550946 0x301602a844f097a))) (q (q (w 0x146628e84090a31 0x83a28ec95f0ec1 0x4641794c078262 0x150c23985689813) (w 0x3036332862a9817 0xac21881a90139 0xae05980b904ce 0x2a4a0d4c44f07b5)) (q (w 0x40c0bc42678792 0x4ec386443180f6 0x147c2584c0f826a 0x304e28384aa9823) (w 0x25d260ac7770cc1 0xecc37e4c178a3e 0x14fc02783d88dfb 0x2b6a60cc4c10986))))))))) (q (q (q (q (q (q (q (q (w 0x1340ba4adb809a 0x144c3e54c1b85e2 0x307e4a384b2983b 0xecc4ac4c218aa2) (w 0xa145dc80b492b3 0x77c1ba8409013a 0xbcc0df854b14b6 0xf4402b8051055a)) (q (w 0x130c2608b8d1546 0x51426041bf890e 0x2a8e28e855483bf 0x23b203ac07502f1) (w 0x27342614c239202 0x13c3864c25828a 0x30a6038838c984f 0x30ae260844f07b1))) (q (q (w 0x5da616c48f0986 0x1a40e78c2f8276 0x177c1d885869863 0x177e2ee86608763) (w 0x12ca619c3630a5a 0x16944254c35825e 0x12c0bc4c379086 0x2b842bd4c3982e6)) (q (w 0x30f630d883a9877 0x30fe2ca80ad0b2d 0x30562ee8a311829 0x23fa620c5290aa9) (w 0x24042594c438766 0x16a42b68576988b 0x2bb61488aec988f 0x31260a3814d0e19)))) (q (q (q (w 0x12aa625c4870985 0x3ec3864c4d873a 0x2b9c53c4c4f821e 0x28e42c44ae7854e) (w 0x314e029822498a3 0xbb406280530e19 0x15b461f4c5585de 0x11042224c578b52)) (q (w 0x110648085e1075e 0x128a222c76d0bfd 0x121c2514c598722 0x31761ce84a298b7) (w 0x12d237ec0650df9 0xa0c1124c5f9202 0x318e283865698c3 0x312a632ca390cb9))) (q (q (w 0x14846104c6782a6 0x2f8449a4c6989c6 0x1284282801108e6 0xb5a5f0c3cb09f2) (w 0x4ac25a4c6b83c6 0x31be2b6861498db 0x31c625180330949 0x27ea639c305107d)) (q (w 0xaac5ba49fb80f2 0x57a63ac2d10596 0xd741bf4c7781c2 0x38c275849898f3) (w 0x12e629384b898f7 0x215a63ec5b50c4d 0x12e45174c7f8c3e 0x320e2ed8c569903))))) (q (q (q (q (w 0x2aaa642c38718d9 0x21bc38f4c878a4e 0x322614981c690df 0x4bc645c5291841) (w 0x323e1cf84aa991b 0x169c5414c918216 0x221a649c385070e 0xe744414c958c32)) (q (w 0x326630d8856992f 0x2b2e6368acb0c49 0x169c4438c5d1105 0x24c264dc6250c32) (w 0x7e41684931870e 0x228264fc303193b 0xe1c25a4ca18c2e 0x5400583829947))) (q (q (w 0x22842838886994b 0x80a653c6170c32 0x2140ba4ca984de 0x2de65bc86249957) (w 0xfe2656c5750951 0x24046364caf8792 0x32ce4458cb18eb2 0x329c48087591935)) (q (w 0x161a64dc38718da 0x222a65ac5dd18ca 0x27fa4b5cc9b12d6 0xea46094c9b8ada) (w 0x32e6184898c996f 0x15a265dc5f90cc1 0x113c2614cbd88ee 0xe1c47f4cbf8982)))) (q (q (q (w 0x16bc3134cc189be 0x33161af837a9987 0x246609583871231 0x331e2528429094d) (w 0x8ea5c0cb810949 0xdea664c1ed052a 0xe1c65a4bcb9796 0x332e5638892996b)) (q (w 0xd7c32e4cb5996a 0x333e39f8775199b 0x244a668c5a90c4d 0x14142554cd386be) (w 0x12fc02a84c099ab 0x33661e884c499af 0x16dc41f4cdb829e 0x337e2438cd699bb))) (q (q (w 0x6e4357c6af0db5 0x33860918bf706ba 0x17741af86630b0d 0x11542f84ce3870e) (w 0x33962cc8595043e 0x1314224848d0021 0x14c1fd89b10986 0x53c2634ce7809a)) (q (w 0x14c67284c499d3 0x15ea675c3d50b32 0x14c2614ced8756 0x17562ea820299df) (w 0x3202678c5db0b35 0x2fcc1fd4c81870e 0x18b42cf8cb497e7 0xd7c30f885718e6)))))) (q (q (q (q (q (w 0x2ea2639c6651142 0x16dc3144cb58dba 0x117428f856099e7 0x304c2b7862699eb) (w 0x167c49c4927924e 0x33e61ce857699ef 0xc2467dc5b70c59 0x324c2d38b7899fb)) (q (w 0x2802649c88316f3 0x18644438cff873a 0x340e243896e9a03 0x2692682c6191139) (w 0x34262438d078202 0x194a685c06f0619 0x1d643124d0d8c16 0x167c1e589549a1f))) (q (q (w 0x1d6c64286251116 0x255639687311202 0x1552688cc5b1115 0x1bc41f4d138bfa) (w 0x345e3058cd69a2b 0x346623c839b07e9 0x4268dc1071899 0x1fc249ac9351392)) (q (w 0x31b449887af03a2 0x122c2524931870e 0x225c0088ca49393 0x33660a18cd8994b) (w 0x50c1e58d191269 0x11cc597493580e2 0x13e4282839d194a 0x1c430c88871a36)))) (q (q (q (w 0x15f413a85d89a33 0x122c1c68201006e 0x41c2838add0c1e 0x325468d8505073a) (w 0x279a68ecd19102a 0x3cc64a8d1f8916 0x346468e807b0706 0x34762b6857a9a33)) (q (w 0x2f862438be10945 0x2cb45f08ab11115 0x2f8644b838701ae 0xe745f08ca70955) (w 0x34643d78619110e 0x150c2b14be190da 0x346629d89ce994f 0x1d742438cb30c49))) (q (q (w 0x169c1c38619110e 0x32845f0888310da 0x46402d81709967 0x1c044988ca307d2) (w 0x18943ac87611202 0xe1c3ae84871116 0x325465085a7070a 0x2f844418cb30f5e)) (q (w 0x25ac3f8493190da 0x121c0af81190246 0x1a944808c6d1116 0x1ebc31287630eb2) (w 0x35c2d38387020e 0x2f844988c951106 0x193a498cc9910da 0x1094251896b8c16))))) (q (q (q (q (w 0xc1c3154be18842 0x328e0958ba89943 0x32ce49886271139 0x32cc49885b71139) (w 0x11bc3024cb3907e 0x9cc2ec4d21853a 0x32cc639886c9a47 0x335a498c931113a)) (q (w 0x3d41c14c73891a 0x34960ed84829967 0x18b2693c5b70c4d 0x1c045fe4d298b62) (w 0x34ae2d185870e82 0x189a696ca110dd5 0x1d3c3014d2f99ba 0x24c4640888e9a63))) (q (q (w 0x240c5fe4c8190da 0x220c23588ed0b46 0x24c431c86689207 0x339c5eb4d2f9a5e) (w 0x225c182856d14ce 0x34ce2d7888b0792 0x15542fc86dd176d 0x4645258a3d05b2)) (q (w 0x121c5ac89690a3e 0x34cc42b8621110e 0x21b41af8931111e 0x2ede640888b1572) (w 0x16624b4c48f12d1 0x16bc1e48bd719ce 0x292c6894ce78ada 0x12fc28f8b9919c6)))) (q (q (q (w 0x24c444785dd06be 0x215c3108887090e 0x20fc2dd862d060a 0x222c4368bb71126) (w 0x13fc62e4bb79902 0x121c5db83c3194a 0x215c31088871a06 0x20fc2dd862d060a)) (q (w 0x34bc4508c811116 0xe1c2ee8d2a976f 0x33344364ce39106 0x2ff437d892b1906) (w 0x220c2358ce31126 0x2ff65db8931111e 0x19ba689c11905b1 0x12fc66b80d7079e))) (q (q (w 0x1de4330851f02be 0xb6436d86dd0d46 0x1982337c48706be 0x130428f8d2b9296) (w 0xc243d7866f0232 0x188444384870c5a 0x315c2ed893910ae 0x224c5fe859f107e)) (q (w 0x2edc441846b19c6 0x225c69788a106be 0x222c498888f10da 0x414659466f9902) (w 0x2ff6080899c976f 0x320633786171139 0xfd2659c59f0c49 0x137c1ce895514e6))))))) (q (q (q (q (q (q (w 0x186c42b8b2d078e 0x228428784ff194a 0x220c30c88871902 0x24c4447886d16f2) (w 0x20fa4aac66f113a 0x220c596895500e6 0x221c30d885716f2 0x223c337889d0c32)) (q (w 0xf1444949559262 0x11742cf85a107ee 0x58c2ab862500b6 0x2404352872d0eb2) (w 0x222c642812b0e3e 0x143c65289551a02 0x320445084df09fe 0x220c30c8887073a))) (q (q (w 0x24c4447886d16f2 0x221a4aac66f113a 0x2de44418619189a 0x19bc44e8931111e) (w 0x24646884a7392aa 0xe744aa8a7301ae 0x2de44418619110e 0x2274498888f10da)) (q (w 0x2b8c64c486d8cde 0x223c5bc8883073a 0x1ebc337889d1262 0xe741f9491990da) (w 0x29ce0a184c292ab 0x223c48c8cc11115 0x11241fa49199262 0x50c2628071165b)))) (q (q (q (w 0x1bc03c838296f3 0x32161ec84be9903 0x19bc44e89191929 0x325630d889c9233) (w 0x346c6494c998cde 0x21b43d78619110e 0x19bc44e8931111e 0x19be48c8c9910ae)) (q (w 0x316a436c1071339 0x12342604919873a 0xbcc15689b29263 0xbf411e823f05e2) (w 0x1694449883f0432 0x15da649c66f112e 0xabc1784c998c1e 0x20fc10c8c811983))) (q (q (w 0x338e33785a51126 0x123c17882191831 0x19bc0a28c81055e 0x15ec65485769833) (w 0x192428d4c818c1e 0xc0464a88569953 0x34063378c9585f2 0x5da688c0f51a3d)) (q (w 0x34ce0a08d2f80e2 0x2b74255864d1931 0x215c15381070596 0x186430d88a1110e) (w 0x34d6680866f0c2e 0x340469a862d1139 0x223c29389029a03 0x50460d4903981a))))) (q (q (q (q (w 0x6fe0df81769837 0xb2a680ccdd1a01 0x215c153810717d6 0x221c30b861b1142) (w 0x19bc44b88150c32 0x2baa5f5cd01113a 0x221c42b8105054e 0xe0c33786190c36)) (q (w 0x19bc5f58141026e 0x19bc64a8d01113a 0x147c22e856697d7 0x324e6718c929a03) (w 0xbba671c057176d 0x141c2514d358c26 0x34e610c82f09a6f 0x5d269dc1070599))) (q (q (w 0x21a69ec0290066 0x5cc1f881db1832 0x34f41c18a9302ea 0x21e3378beb028a) (w 0x6fc026804f1849 0x222c34187f0837f 0x1bec04381d11256 0x134c0cf83e91702)) (q (w 0x5cc25280d500b6 0x2edc157848b02ea 0x19bc1c283870706 0x2fac1ce88830752) (w 0x35668a8174810f 0x21c06a810718fd 0xbe463f40878c72 0x2272043c66f010e)))) (q (q (q (w 0x19bc2cf85a70eca 0x2fac1ce8883010e 0x356260888a810f 0x294a0cfc59f1925) (w 0x186c42b82f9020e 0xe163378897102a 0x331c22784ff1949 0x121c26084c3094a)) (q (w 0x240a269c0871142 0x130c449888b073a 0xabc1c180570442 0xc043098beb1a7a) (w 0x240e04388a10cde 0x259428f852701a9 0x30c43c5829d08e2 0x240c179835514b6))) (q (q (w 0x215c1c187d1066e 0x184c15382af1a0e 0x30344478beb1a7a 0x21c450866f0602) (w 0x1cfc2c58cca81ab 0xc041c38a2f0e36 0x134a2c5c2050cde 0x222c24384c319c6)) (q (w 0x2284606888f0b16 0xe1444e8301010e 0x32ec62044d38cde 0x1bc4396877706fa) (w 0x28bc38f89011462 0x1fc429681bf1116 0xe0c12b833706e2 0xabc06a87d110ae)))))) (q (q (q (q (q (w 0x341c1aa82a7055a 0x134c4e682f305e2 0xc046068d3d111e 0x20541c38385113a) (w 0x22845f5866f112e 0x67c64b4087810e 0x167c5f5862d113a 0x21e3378c95010e)) (q (w 0x205404383a91061 0x1d92043cbeb0cde 0x1d9206ac66f19ba 0x3cc166419f8b6a) (w 0x2140bb41bf83f2 0x221c06a8d048707 0x9b41014087810e 0xbdc0fc8a2c81ab))) (q (q (w 0xe16074891084db 0x4400580150e21 0xf545f344d3917a 0x17c22c5c4c50982) (w 0xaa4164478b850e 0x132c20147d183f2 0xd410147f1883e 0x225e2b6895a9063)) (q (w 0xec222dc47508b5 0xd1c5ce43b18b46 0x169c312490384ae 0x4400a875692cb) (w 0x19fa52dc7bf0016 0x34625cec48b01f6 0x6325dbc4fb091a 0x11e40084be78646)))) (q (q (q (w 0xb1c32a4beb88e6 0xb62163c60f0c16 0x30964828c198256 0x8da63fc31d04ad) (w 0x8da011c02d0046 0x70a649c031004a 0x16b444b4be797ce 0xefe21c83be912f)) (q (w 0x12ca21cc5270965 0x187440e4c959462 0x329630f880a992f 0x26ae14e89ab14dd) (w 0x1a0a65dc7791225 0x33763738ccb9256 0x29b416580c50e0d 0x2b9c17682111442))) (q (q (w 0xa9c41681e114f2 0x324c4514ce385f6 0x12c2db823e9a0b 0x1c1c06288889a0f) (w 0x201c17d8d051a0e 0xbec5778289050a 0x341e2ee88289a0b 0x288416481f9100d)) (q (w 0xa9c41681e11a0a 0x338c4034d0585f6 0x43464b4ce39a0a 0x57a682cce3106e) (w 0x35c08c8b5596aa 0x20dc68287c7067e 0xbec573835519c6 0x1c1c0878c969a0b))))) (q (q (q (q (w 0x338c41b80c51a0a 0x341413688069a0b 0x28562358a149a0b 0x258441b80fb192d) (w 0x2bbc4168a790692 0xa9c6828ce303c2 0x16dc1204c9785f6 0x85c64b8707004a)) (q (w 0xa9c1a4896105e2 0x95c135826519c6 0x2bbc0f08a79063a 0x201c41682fb1a0a) (w 0x8b611688068693 0x68e05c81a30169 0xb24178822d0c59 0x341417d82a70692))) (q (q (w 0x1f9c1aa8a04845b 0x1cfc3ba86830cba 0xd260f185dd0b12 0x5143ba8a7f14f1) (w 0xd242c488210e7e 0x167c2d488290bba 0x1e9415381e30e6a 0x43c44d422d845a)) (q (w 0x226e0a989968693 0x8b44cbc6171065 0x8dc0358780940b 0x2cec1098295053a) (w 0x3ec1968a210e0e 0xd240fc826d0592 0x20cc153882d03c2 0x281441b859f045a)))) (q (q (q (w 0x186440e41e185ee 0x8b441981e10f03 0x8b430c883283c3 0x7860f08806905b) (w 0x8b441980fb0f01 0xd24416881c940b 0xbc410b8a050e0e 0x8f2416c2f7054e)) (q (w 0x1f9a0fbc1f7004a 0x54c0a6882115f6 0x78417581f70e0e 0x786062811905ee) (w 0x14c38383490f01 0x20b406281e105da 0xbdc1168833054e 0x8b6142823883c3))) (q (q (w 0x9b23f3c12515f5 0x147c25941e183c2 0x281610e8ab2905b 0x196a53fcb6102bd) (w 0x7844034ab38a4e 0x2d86283886c83c3 0x343a64bc6130599 0x338e0f189f3120a)) (q (w 0x15b40fc89ff0f01 0x169c2d088191052 0x1e064038ce30b3e 0x78440786651066) (w 0x338e28389189033 0x1e060f08781101d 0x20cc40383050c55 0x206640c87818f02)))))))) (q (q (q (q (q (q (q (w 0x27fa682c1fd1541 0x11742aa4d158c1e 0x34fe1008a429a33 0x19aa6a0c56d16d9) (w 0x17746284d438c46 0x1972628c1e31226 0x31ac36e87791906 0x206441281e1101e)) (q (w 0x19ac1af8c511052 0x1e0440c81e1101e 0x1e0440c866a9053 0x201c67b88288f03) (w 0x198c2c447818f02 0x206618288068cc7 0x27cc1af8a170cb9 0x7860f0880f03c6))) (q (q (w 0x341a414c42b0755 0x20640f0862d0b52 0x20660f1898683c3 0x1e0441b81e1132d) (w 0x1e0622883d683c3 0x78465249878b2e 0x31461ce84a8932f 0xff2635c98712b5)) (q (w 0xbfc3164ca5884a 0x2cfe2738b3e99ef 0x194a683c3011819 0x19943134d458a1a) (w 0x35264cb88371a8f 0x4ac25cc4b90871 0x203c67b88069a97 0x35366a488251a96)))) (q (q (q (w 0x1e9440c8765101d 0x352441285271a9a 0x209634387428f4b 0x1e9640385b70f49) (w 0x1fc503c29f140d 0x3536224856a9a93 0x2b3a6a7c36306f5 0x186c4194acf855a)) (q (w 0x78440587a51067 0x354608c84b28f4b 0x2064383851f19bd 0x144c4ce8c7101f2) (w 0x20dc4fb83370f8e 0x78440581e3132e 0x208467b880f090e 0x201c2db88070f4a))) (q (q (w 0x78c310881c83c7 0x25a20f1c1e11016 0x121c3ae47078272 0x202c0f188328f4b) (w 0x21c3d741e183c2 0x78e17d8ae6810f 0x2f823d7c2f71145 0x16f43f847c78846)) (q (w 0x6fe18181be8fe3 0x1d12403c00d1859 0x14cc22047458b7a 0x202e2db89388883) (w 0x22e04580050119 0x23608a8007022d 0x110208ac2ab037d 0x20c3ce411788c2))))) (q (q (q (q (w 0x1cc44f41bf90a2 0x314547444190a2 0x1384273840288c3 0x78406f8b3689c3) (w 0x2d9c3058cac901f 0x268240cc6530cae 0x2076289810d124a 0x2682410c2ff0c51)) (q (w 0x195a419c6310a06 0x47c25a48378856 0x246c0af48a38766 0xc5618a82d69237) (w 0x832492c3b30b0d 0x47c2594969807e 0x27de1d984b4932f 0x1294547c10f1799))) (q (q (w 0x1d6081807495cf 0x2cde09c80f302e5 0x2f3629685270ff1 0x2f8609785350965) (w 0x1952616cd4d0ac9 0x97c3a24d4d8a1a 0x28d23a2c5ff0c0a 0x9c463f494b9296)) (q (w 0x26140d681af051e 0x3ec44441ad838a 0x12c02784c484e3 0x15040a4858a851f) (w 0x19824c2c013000e 0x14bc32d4a37946e 0x70e0e981c298ff 0x12a26a9c5d30c9d)))) (q (q (q (w 0x105c2a84d558c1e 0x7845544d578aaa 0x19f60f0867c9553 0x19ea33ac1e10ce9) (w 0x784362467b83c2 0x1b1e0f086c68d8b 0x19e2360c1e10d81 0x7844ca467983c2)) (q (w 0x9160f08244932b 0xa5b2c1e116c9 0x784587400383c2 0x7860f08bfa961f) (w 0x33da5fdc0f90e19 0xd8c5d54d598b6e 0x19ec35c820e9757 0x1b0e36187229ab7))) (q (q (w 0x1c8e4538c9b1189 0x33da64dc5ab1a81 0x16b42cb4d418b62 0x1e7a6aec56d0432) (w 0x1de26afc8b308da 0xd8c5d58b8f971e 0x19c554868a9757 0x1b0435b820c8d17)) (q (w 0x35862358a36841b 0x19826b1c46b0c09 0x1bc0bb4d658a4e 0x27ec420889f1acf) (w 0x35a6095891a93f7 0x5400580110ecd 0x19f42014d6b91a6 0x123c0a584c09adb)))))) (q (q (q (q (q (w 0x10a621488369adf 0x31c4012842307e9 0x193a41bc399198e 0x16cc2cb4d718c1a) (w 0x79c53e4d738c22 0x6326bac59b14fb 0x276a0c6c0d309b2 0xf642624d77828a)) (q (w 0x49448d4d798b16 0x91c12783509af7 0x35fe17b8a7a9afb 0x360610d83d50b31) (w 0x360e29285210e11 0x361608182f915d5 0xd7416c897b11d5 0xe7c08284aa92f7))) (q (q (w 0x362617b83489b0f 0x16726c5c10f0951 0x16ac67c4d8d8432 0xf5a6c7c5c50b82) (w 0x15c2ca4d91809e 0xf546744d938b2e 0x5dc062817899d3 0x4dc0a086e49b2b)) (q (w 0x17142e08cf89b2f 0x366630c88bc99f3 0x321666f84871909 0x26525d1cba30b19) (w 0x16d431745cd8b9a 0xbb462982ee9b37 0x3676082817898a7 0x18526cfc3b307c9)))) (q (q (q (w 0xa9c2e285c7090e 0x368e1d6859a9b43 0x238a514c12b1451 0x20c42bb4da58c32) (w 0x3f40b748318af2 0x369e09684b281fb 0x36a607981030dc9 0xdca55fc053157d)) (q (w 0x28f26d5c05500a2 0x31c1c54a3d8a4e 0x186c43340c78066 0x36be31288e29b5b) (w 0x17142e081f90af1 0x17142e18b089b63 0x2f7e5ef87629613 0x36ce30d8db110cd))) (q (q (w 0x31c26dac4871a6d 0x13026dbc507090e 0x170c6c64db9939a 0x5343724dbb8b8a) (w 0x36fe67c88ae9b7b 0x370619783350d8d 0xfea6e1c62110cd 0x46417a4dc58102)) (q (w 0xc043154dc786aa 0x372e3b186249b93 0x1d2c6e6c92b1225 0x22f26e8cd631b9f) (w 0x186c30c88671b42 0x30226eac87d1ba7 0x15c6774c0986aa 0x275e4eb8c1899df))))) (q (q (q (q (w 0x2aca60cc61f10cd 0x2ace293812b1412 0x252a6ebc1070595 0x19826ecc52708d6) (w 0x37646df4ddb910a 0x17142e18c3f11b6 0x36fe313866511a6 0x22bc235894b11b5)) (q (w 0x232467c8c850a3e 0x19944698c3f1b7e 0x103c2e285c30c4e 0x18b4182884e881f) (w 0x103c45e8dc30b87 0x321648089f6881f 0x286267cc73b1249 0x2acc29386730b0a))) (q (q (w 0x264a339c12b06be 0x170c60c4a1988d6 0xada207c40f11ce 0x14b44a545c383da) (w 0x129c080851a9833 0x16dc4274dbf8946 0x17745f4440f881e 0x25de4bb8a349b87)) (q (w 0x25d255bcab70701 0xd7c0958ddd910a 0xecc5058a349bbf 0x378657b89129417) (w 0x2c3a028c05107b1 0x2c3c3604de380c6 0x36c66d8884e9bcb 0x179629585e50cb5)))) (q (q (q (w 0x122c15781471335 0x36962078da49337 0x36626f3c3590cb9 0x158a6f4c6550a0e) (w 0x1b1c5894deb88fe 0x15542718b129bdb 0x4a433e44e38aa2 0x186c4714def823e)) (q (w 0xeb46dd4df1881e 0x36ee51a84b111b6 0x37ce4958901109e 0x1d626facdf110cd) (w 0x103c47186251be6 0x236a6f9c35f10fa 0x37cc2cf85a11612 0x103c471835f10fa))) (q (q (w 0xd7c6ea4b09909e 0x36ca6eac40f11c6 0x36f44794db39966 0x36f62e285c71246) (w 0x36ea6f9c3ad0961 0x309443e892b1202 0x1efc4278db30eb2 0x2c26584840f11c6)) (q (w 0x213c6d98b470eb1 0x23246ea840f11c6 0xa6c1bc4b099612 0x374c4644b47867a) (w 0x36ee56686249b67 0x236c4578d8f1b31 0x36f26c7c5a10b4e 0x219c17b82a71b12))))))) (q (q (q (q (q (q (w 0x200442783551be2 0xcb41bd8b090a6a 0x369445e85070caa 0x234c47385c10b8e) (w 0x238c31287630de2 0x328c43e4dbd881e 0x18943b186dd1b7a 0x1efe3df840f11c6)) (q (w 0x18526dec2990d89 0x129430d8867057e 0x22f428384870caa 0x171c3df88c91b4a) (w 0x103c47185c50b82 0x155a15fc8d311ce 0xfc16d47bf89ce 0x149c58442db8256))) (q (q (w 0x344c4ed42bf857e 0x21f4584851f06be 0x1b7415f88c91b42 0x103c47186250ec6) (w 0x363c6fa8da5117a 0xdea15fc40f11c6 0x185c15f4b0986aa 0x1b1215fc40f11c6)) (q (w 0x2ebc6c7c36106b2 0x34cc6d481729b43 0xafc17c83b3115e 0x343e39d8d0e915f) (w 0x1632699c219109d 0x34cc46d88af0bba 0xa9c17c82f1040a 0x1cec15f81d1027a)))) (q (q (q (w 0x103c47186250eb2 0x18946658758915f 0x22bc400840f11c6 0x2b0455f86e4915f) (w 0x23cc247837503a2 0x23240a2861505e2 0x95412885c7115e 0xa9c15f82f90b8a)) (q (w 0xde41968de884a3 0x103c47185c10b8e 0x1fc181893a84ab 0x213c3cd8d13057e) (w 0x1bc436e8255053a 0x372c471425591ce 0x24a440045c1881e 0xd7c2e086dd04aa))) (q (q (w 0x3662128c25110fa 0xafc12888c916c2 0x185c473840f11c6 0x234c6d6840f11c6) (w 0x1b42128c40f11c6 0x362445e42558216 0x103c47186191b2e 0x16322e0c2a7057e)) (q (w 0x171e17985c5840a 0x36c2372c20505b9 0x36b4128879b8b3e 0x21f2128c40f11c6) (w 0x24ac51a48af972a 0x1894473c75911a7 0x236c20788e3157f 0xafc18182a71a72))))) (q (q (q (q (w 0x944293884f0b82 0x18943ac8527115e 0x36b420788e304a2 0x26522e0c40f11c6) (w 0x1e407e443d887a 0x2236446862481fb 0x36ca457c40f11c6 0x236e20788e30b82)) (q (w 0x236c43e835f115d 0x22be01483aa90fb 0x3fc45e8aab0fc1 0x327c12882bf020e) (w 0x21f4196876112be 0x1f8615f8867109e 0x37c43f0840f1b5d 0x181e1308606881f))) (q (q (w 0x23246d289db1179 0x1f86207851f0b82 0x103c128852d1001 0x170446487e1027e) (w 0x1e6c6fa4251857e 0xeec25a425184a2 0x12c215fcdef0cfa 0x161416e43bf877e)) (q (w 0x3fc17c89ba881f 0x1706110859885f3 0x173a3cdc09f00b1 0xcb42e145cf883e) (w 0x15f401680d48b87 0x7a40f382ec805b 0x246048819281ab 0x15da3f0c1410e49)))) (q (q (q (w 0x4b416c48018c12 0x213e2e98202825b 0x1e3212bc25104ad 0x944515478d84a2) (w 0xd1e128834690cf 0x248243ec2511439 0x9444d948bd84a2 0x236e1288a209193)) (q (w 0x2a471c25114a5 0x9444d1400b84a2 0x4612880109243 0x300a00ac2510029) (w 0x9445c149a384a2 0x24d612889349367 0x2faa50ec25119cd 0x9444814a2184a2))) (q (q (w 0x6b612881ac9207 0x29f2515c2511ae9 0x4d4392425184a2 0x29f6005876e94a7) (w 0x1b12555c14d05e5 0x5439b4b8386b6 0x543924beb8016 0x5400887489807)) (q (w 0xeb425a4ccb8016 0x10fc21d83e499cf 0x540088a7c8877 0x7a40f282cc887f) (w 0x2c00a870c94fb 0x35d620e85fe9a67 0x4ec0548be7038d 0x215407487ac97cf)))))) (q (q (q (q (q (w 0x7e42dc8c3a9b2f 0x34762d68d1c9877 0x300e00580111805 0x366619783350d89) (w 0x21826d2c33f0f95 0x8f26d4c7b901d2 0x3ac3d54dad8426 0x1df2075ca710f42)) (q (w 0x1dfa3bec1c9039e 0x1df63be87c503aa 0x1f2a3bfc07f02f1 0xccc44649a99352) (w 0x36be0fc8d1c94e3 0xfb26d8c0a30161 0x225c44a4a9d953a 0x5044cf4db3875a))) (q (q (w 0x31de0928c76933f 0x6bc04a818104ad 0x35fa6e5c347036a 0xdbc12b4dd383f2) (w 0xd3464e4dd586e2 0x84c0538058993b 0x5400880169bd3 0x9ac32b4df18016)) (q (w 0x6b60bf81ac9beb 0x16526fbc8db0ca5 0x4543c14df98b5a 0x37ee037807f00f2) (w 0x34ca3f0c7e11101 0x445f54d338022 0x37f61538d3897d7 0x2b4e1a38ad304ad)))) (q (q (q (w 0x16cc69c861112b5 0x1d242d9895a9bff 0x380e062876e9c03 0x26f2555c2171555) (w 0x38161a588db1baa 0x381e037813b02dd 0x29ea0d6c1350359 0x5343b34e0991b6)) (q (w 0x39c33e4e0b828e 0x38043874e0d81ba 0x178c32e4e01871e 0x6b600981ac9c1f) (w 0x38466bf81f11ba9 0x8f2709c3711379 0x385e10d8e158b5a 0x24ea708c8db1c21))) (q (q (w 0x2abc6ae4e19810a 0x150c21f4e1b912e 0x19dc12b4e1d8a7a 0xd542e346779baa) (w 0x387e2f186008b8f 0x165c55783711911 0x1bc3874c8992b6 0x105e20b83e49c43)) (q (w 0x81410c858911b1 0x5ca711c2f10b7e 0x20d2712c13d03a2 0x389e0f2880d1502) (w 0x38a60a68147113d 0x165a4c3c9870b31 0x38c3e04e2b955e 0x2a143024e2d8fc6))))) (q (q (q (q (w 0x4f457d88029c5f 0x321c3fd4afb8232 0x38c3dc4e318f8a 0xa445574e338fb6) (w 0x37fc69c8d7305e6 0x25a40ae4d398432 0x140a0811282bb 0x1ddc51a4969818a)) (q (w 0x19946a24d739462 0x289651286829a8b 0xa7c46e86fd0f39 0x55c6498abd052a) (w 0x3144b487c10226 0x9b415384ad15f6 0xecc51249698422 0x37f470288dd1006))) (q (q (w 0x374c46d834d12d2 0x3141794969906a 0x8e411e82850882 0x7e413685b903ee) (w 0x25a445841f78422 0x23a46e988db03ee 0x16c43144969906a 0x1c6c39f8924944b)) (q (w 0x25a238dc9f70bba 0x125430c861d19f6 0x25a62ee86628e7f 0x22c46e981f711b5) (w 0x218a0fbc83511d2 0x2bee51a865b1906 0x1844649c1f51541 0x1fb417882f31baa)))) (q (q (q (w 0x1eac2c48125040a 0x225c65c88631132 0x12cc1d68db30232 0x1dcc4f2873d0962) (w 0x1994430852715f6 0x203443585b71042 0x186430e873f10d2 0xbfc17b88688e7f)) (q (w 0x227a39fc6190e7e 0x205a6d9c1350276 0x36ca6ffc47708fa 0x22c43e081d10862) (w 0x8c23e809c9c0b 0xa7c10a80b90162 0x8e46d834b0146 0x38164588e051c31))) (q (q (w 0x381270cc543102d 0x1bc44f4e0582b2 0x37ec14f82369c6b 0x227a6fdc1f90f3a) (w 0x381e703816f00f2 0x8c102894f11b9 0x20d446d879d1bf6 0x2372011ce0503a2)) (q (w 0xd345644dfb93ee 0x38162e982569593 0x24ea71bc285038d 0x381c081889f00de) (w 0x95a703c11503a2 0x385446e4e399542 0x240416f89f7040a 0xa741be86e7120a)))))))))) (q (q (q (q (q (w 0x1e4168832d0046 0x381c08c8db30206 0x8e1af81f91592 0x8c16fc5931005) (w 0x38e2011c87f1162 0xa0c46d87d115be 0x16e41bec23d0482 0x2372703c1f9010a)) (q (w 0x227c0378e171886 0x5d408c8c209887 0x149c621810300f2 0x381c458811503f2) (w 0x2b243f184eb106a 0x381c01188d503f2 0xd7c5aa4023906a 0x1f04196834d1c5a))) (q (q (w 0x16b45188dfa96ab 0xeac16c857b0db6 0x44c6a685d106be 0x2b7c164860d0556) (w 0x23a424a8b5505a2 0x1f0409581f90c3a 0x1c6c46e4c439162 0x2b7c019857b0b5a)) (q (w 0x4ac0fc8b5505a2 0x21fc62186190f82 0x1864458861d11d2 0x95c2208dac8e37) (w 0x2a8415580330712 0xb4456f82c90af6 0x16e40fc88350fa2 0x1874474871b16aa)))) (q (q (q (w 0x186443f87c10256 0x35c352815e8e37 0x2d5425982d10e3e 0x1f0409581f90a4e) (w 0x251c4fb47d18c32 0x1f4446a494794ca 0x23a443f80230e36 0x8e39f86190c3a)) (q (w 0x1c9238dc1350e6d 0x17623e8c07900de 0x20a42bc4b558856 0x1cd26d6c57b1887) (w 0x1bc43aa4dfb8b6e 0x19742ed85969c2b 0x7e44e2837c9c73 0x15e4019882886fb))) (q (q (w 0x1dd448948298af6 0x8e67d8022938b 0xb4415481f104ad 0xe433d4e3b8596) (w 0xee40f74e3d8ece 0x173271fc52508c6 0x3dc3e745cd8b96 0x38541bf4e418e6e)) (q (w 0x8c30e886a9c87 0x39143328cf29c8b 0x33ce30c802310d2 0x73c722c29d0f0d) (w 0x11641af83731ac2 0x8542ed85f108aa 0x4bc5338c570fda 0x12cc1d688950232))))) (q (q (q (q (w 0x21a442d8855145e 0x2cf244ac5270c32 0x358662b8c470bb6 0x2254518877715f5) (w 0x225630c88690a4e 0x1f340bb81c90fd9 0x12cc6438119025e 0x1dcc3bb89e512be)) (q (w 0x2ae4431835f0bbe 0x1eac44a8527010a 0x1cfc42a861910d2 0x22560118cf310c2) (w 0x225457dcd4b10a9 0x1cfc0118cf310c2 0x22560c188168047 0x19414e8a4902c5))) (q (q (w 0x23742ed8df89493 0x33ce4fb85ff075a 0x1d3c518845d07ca 0x17240e685630dfe) (w 0x200c28f86d90db6 0x24cc48e82d91a9a 0xd34167860d0c22 0x4ac06b8e2d092e)) (q (w 0x137c0fc86190f82 0x1b6c3518910892f 0x1f046fcc12b05b2 0x235447484971c8f) (w 0x33cc63644978c32 0x158c3a78a3108ba 0x1b6436d85c9039a 0xb646a688030a3e)))) (q (q (w 0x18343088933123a 0x38b41a6850d059e 0x18643e0812b01ae 0xf7c63646d983f2) (w 0x1a8c518849902c2 0xb6436a86db12a2 0x1f0409584970db2 0xd7c30c88d511d2)) (w 0x7bf 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,6789162984642584420404),(21,66800826099900788803485832),(22,8707881124070914588813),(40,1035941177416278159),(58,6789217058628868120709),(67,548888),(68,7379454324941129851014),(69,900812294652559497),(70,954862087519273109),(72,47193029724323313617874886896212115460),(77,108313439240333),(86,1121523314164293729),(99,7342691439533838475398),(106,104465954168995),(117,810733705034899477),(126,55616823422432118175875205),(138,99517144965267),(139,227054990254153),(150,1396163717401862163),(153,176478126571600),(173,1400633229484130312),(174,727993369899632172668559736852),(179,1153058409375146137),(194,136901614051380),(198,116010960257179),(202,29319845686868234897358860),(205,837758051981418645),(207,136902688039065),(209,62870636581021727692275848),(212,1035950524204638342),(214,549711874266461908909560070291),(217,7416419867384119214225),(221,10551960978765486694414),(223,1117003217701371920),(225,68010268423848631332905102),(239,999917328870596761),(240,421967749342159459622661945971799740268548),(241,1121500773102297223),(247,3579091736498750930966),(251,614073876825574464719307079752),(257,810742502202318980),(262,32038674285319895036256262),(263,1324114368627269638),(273,819750800968704134),(274,1035923583082487942),(275,1035927981531652230),(278,70124745022643199228035236),(290,307041168527758110209454997532),(296,1040433780048076967),(298,120960574529669),(299,102266259734690),(305,9445872477612233072813),(307,1040449724912951443),(310,100617462030484),(312,959367887847760019),(319,10551960975468025602070),(325,67102172214685994126139542),(327,122060220211335),(345,837769598330101906),(351,1012738319093439244299231444996),(355,76473265944736015861588117),(362,279253416688271382),(365,11437373169105750794247),(367,1116979577060253751),(380,1139511323186667673),(394,1396149423549374502),(397,1891545932383084570),(403,124258908332187),(404,7416419872882147139732),(419,1139514621251829917),(420,7859141737249454235781),(435,210013029621791),(441,67102098387169056237207694),(443,3209981195945246973981),(446,9335097437577800917128),(449,7416419872882147139734),(450,10330568541177865740313),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(459,2793793),(469,954875284611965060),(472,196819494232137),(478,12027664488512367419431),(479,846849518089057877544653094918),(480,12027736550504854511622),(491,963883583378350214),(492,1035941177416278150),(493,1035945575865442438),(495,337590185197079183746904879671942400516151),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(519,93695846661227923003334678),(520,986377388634980484),(521,119860593524899),(523,99135754550044025355288644),(532,1153060606586691772),(536,7416419879479216906373),(540,188022998622230),(541,12101532538946816909380),(542,2251609936497483573855380341899308),(543,981897982156111924),(544,9150490364358582894712),(546,1724939137671037008),(557,71939277553794800009076881),(560,118210788761747),(585,981902380739747986),(604,53332152868886),(617,981901280825409620),(619,554661822473859659052858130574),(624,123314344747336099095494722),(625,123323420671528301392281666),(638,9445746396066401747101),(652,1135030266232471708),(654,3088737),(709,8523395679379461947524),(713,5838921759),(736,8560329705973257527431),(737,1387212600152334356),(738,13208620918393929523270),(739,7261558255355645797758816974585919),(742,309517956961044677848063229998),(743,1639378441399410732),(746,8744680027829260558468),(747,391851654179504150),(748,138554371571884),(751,210013633888318),(754,210013633912911),(758,16040902862),(759,16040902830),(760,16040706222),(771,13577272056596035665965),(794,1017933926738911410),(795,138555311210682),(808,12101532526851584565256),(817,4058752127208505458726),(823,1491011),(824,116560446799925),(825,463924093772029977),(826,1787965337157812228),(827,4503148070659668846165739286274198),(828,1769972931565568044),(829,1823994134176776196),(830,1842008532686258180),(831,7748447747163028619411),(832,226505905651804),(833,25636298783),(834,1044959372659425413),(835,3547445),(836,180871340670984),(837,21763099804354644795244548),(838,3252489),(839,138552693194805),(840,3318029),(842,3252501),(843,193520556793885),(844,270242367599198216),(847,1261037034399662085),(849,3514649),(850,3547417),(851,3350811),(852,138550679355445),(853,3514653),(854,3547421),(855,2547999),(856,3547423),(857,66497856775239681491239059),(859,3252519),(861,3350823),(862,436899746759016496),(863,14499618272979467206722),(864,1783483730447679532),(865,12876304794493026664514),(866,1819512527466643500),(867,1842030525603495980),(869,62870636653085369849487502),(870,3449141),(872,120960574455941),(873,117661971955765),(875,3449143),(878,3547447),(879,14942340130748496445506),(881,887303695062114436),(882,1396207697866973206),(888,3547457),(889,3252551),(890,6715317457704702353462),(891,3318087),(892,3318109),(894,3800421132487144710161),(895,3481929),(896,3514697),(898,6715326459403781218327),(899,1040449724912705683),(900,14610298737421724516418),(901,80273342496875),(902,92368775725188),(903,900800198816596040),(904,954843394345042004),(905,1261048029516038149),(906,1261048031395127301),(907,1585328098240086065),(908,1044952225498603656),(909,55011991546214832195797046),(910,27649343536),(912,188029843808343),(913,70125593703468927250251848),(914,1134987379439861884),(917,963850593599782998),(922,136904768397465),(923,819735405523927094),(925,3383655),(926,3449191),(927,6752269496495165317172),(930,7464233776522854857858349510787138),(932,1035908187637710950),(935,3481969),(936,1040455769877504071),(939,684627416702812184),(941,3449209),(942,1139534415078768788),(946,136904768413849),(947,1008886589873487968),(948,3416445),(949,3416373),(950,3137905),(951,810728206269186100),(958,725163654659670032),(959,6789163015433339699345),(960,1076477972109123718),(961,657604719426961424),(965,16040706225),(966,4422080338314117699579800034803847),(973,59847953106111429574983815),(978,1139534415213011092),(983,824258248953725061),(984,64383085325809946853523590),(991,1585320400853270605),(995,1153060607123661005),(1000,9297920205609078169724),(1001,76472860084835697019748486),(1008,76167972019532010070442038),(1011,5838725145),(1016,15053034108739421585474),(1017,711649014467035166),(1024,138004548878532),(1027,1035946125218201747),(1029,16711590057),(1031,14942159953224739758086),(1033,138548934582325),(1035,1117012568181407864),(1036,77380587498746592842129556),(1038,1153060607123431581),(1040,1153058409375260841),(1042,2941237),(1044,8560307180278673342613),(1046,188031454339094),(1048,8707908162161353261224),(1049,1153060607526084765),(1051,7859258844035449143429),(1056,9150409303414520447096),(1063,9335119953376042066052),(1068,170430141227039),(1075,9298203972522273767557),(1078,990910129817165977),(1079,188570405363734),(1086,1135034664614461636),(1090,210560637919254),(1092,828761848581095571),(1094,66527433310268),(1096,959359089875525766),(1098,74961001793487122862399608),(1099,127006882062505),(1100,126455917699124),(1101,7932928714643804070023),(1103,1116972980930379896),(1105,12618036865012607426579),(1111,954875284611965065),(1118,68009604521225754697244822),(1124,105015844151461),(1129,27716804702),(1133,1139514621721690274),(1137,6789226077373598974100),(1139,25300885598),(1141,175925887426591),(1142,1540287703718486089),(1143,1035927977974374454),(1144,2892057),(1145,855785096552554646),(1146,117659019255903),(1147,210013230915615),(1148,116560313163828),(1149,1265563178176659478),(1150,3468379737509561810952),(1151,53332488675398),(1152,3383639),(1153,76473265944715673285705885),(1154,3383607),(1155,3579051193653321211912),(1156,154485544902678),(1157,279253415144636436),(1158,3136225745947647483926),(1159,1071984270166614182),(1160,1261055728110739476),(1161,25636429886),(1162,7859263343236157448361),(1163,98966516506685),(1164,120960709206217),(1165,423386195406536724),(1166,51682885484566),(1167,1116976829422428280),(1168,77380587498732848208527522),(1169,1126024165952250003),(1170,13208364209916567281737),(1171,77380587629357581253386388),(1172,1396163717401862175),(1173,3383679),(1174,6936791021115222950025),(1175,689133764974657566),(1176,122060489285782),(1177,47832917008415),(1178,1013428127148482695),(1179,959382182841196677),(1180,136904768397481),(1181,8301863582922177691784),(1182,3416349),(1183,756688860037677108),(1184,990909030104211609),(1185,54407307144857198919221300),(1186,63475173286816934754680979),(1187,3800466178931396517910),(1188,23690330206),(1189,56631359160400),(1190,101716973527160),(1191,463918595274227734),(1192,3416405),(1193,756683907134595081),(1194,1044952225498603718),(1195,1062973770363863209),(1196,3800466180031243804745),(1197,8560329705973257527465),(1198,8560329705974398525606),(1199,3514721),(1200,76169374120719644240347284),(1201,176478126587984),(1202,25233924169),(1203,1724931989905834064),(1204,468430992404103206),(1205,1153060608667254995),(1206,23019241566),(1207,1139527817807634633),(1208,101715094208564),(1209,999917328266420359),(1210,25636356151),(1211,21542789214),(1212,9334908288592877338778),(1213,32989040074774),(1214,3691380774),(1215,833251703239147548),(1216,689132662241525788),(1217,959379434061930644),(1218,1040455223410417811),(1219,70126220951341722898841734),(1220,7379386762146062336052),(1221,120960574963917),(1222,136902688047273),(1223,1153060608666992819),(1224,20871364656),(1225,226505905651792),(1226,262470492037476332793191841836),(1227,1540282755445891091),(1228,846777897163399315),(1229,959367336615452819),(1230,120960709206164),(1231,7010591510957722378375),(1232,9445872513898734067869),(1233,557137400726875964603970633879),(1234,1139527817807241364),(1235,210013231177783),(1236,756693258352181276),(1237,53332622688273),(1238,101715093667892),(1239,833251703238606876),(1240,1044947826982305928),(1241,65894390187793823386845316),(1242,833258850064728118),(1243,968389382095683719),(1244,990909029164490899),(1245,9334881264245931221140),(1246,7010591510958125162646),(1247,5838864415),(1248,66498779297106896220397716),(1249,1153058409375244457),(1250,28455002174),(1251,7859263343234412232836),(1252,120960574455955),(1253,8301741982433502462088),(1254,950360688727212182),(1255,9335052421375286984858),(1256,154487894016080),(1257,21542789182),(1258,1040445326731427912),(1259,391847256468676633),(1260,554659404659050867546205044872),(1261,122060220833942),(1262,123159530176565),(1263,8302025743298779676831),(1264,1139534965237235890),(1265,127558517104804),(1266,3449175),(1267,117112082866324),(1268,138555311251631),(1269,3210116313280386670617),(1270,1121498015665127448),(1271,138548666081304),(1272,9482765988852080984242),(1273,20804198438),(1274,27649359932),(1275,1540287703248609302),(1276,1121499673590669476),(1277,5030493198954663252608542078812280),(1278,270242367599198228),(1279,1044959372659728548),(1280,118211795779732),(1281,3579082725447514095624),(1282,1071984270166646959),(1283,62870599741582824055120008),(1284,210562785665046),(1285,56631157776457),(1286,21475229727),(1287,227055460081734),(1288,3449161),(1289,36558131129543863999969552932295352328),(1290,3837359667077876072456),(1291,3137847),(1292,226505905651785),(1293,846777897297813677),(1294,9187518998432269648040),(1295,76171071437359852419358856),(1296,1013429776953188487),(1297,959382182504931349),(1298,1153058409308160169),(1299,235851754487888),(1300,1860034478551121945),(1301,71939646596761015184359593),(1302,828762948898160788),(1303,188022998622278),(1304,3514711),(1305,116558433525784),(1306,25636429918),(1307,4058752122259763609648),(1308,3137895),(1309,1139538264241840324),(1310,53332152868912),(1311,1139531116677685405),(1312,21475287088),(1313,1139538264241840292),(1314,1044959372391325892),(1315,1139534964968611987),(1316,328796859336409105),(1317,23690199102),(1318,7933045816475016364094),(1319,53331683164191),(1320,6510215199),(1321,76168193389470842753155196),(1322,1126024165750956215),(1323,2810167),(1324,193520556802135),(1325,981897982155882520),(1326,23689936956),(1327,153941627314198),(1328,14094141235262794154078),(1329,436900847075967036),(1330,193520556802121),(1331,136904701427878),(1332,3210048754887929675798),(1333,1013428127752904902),(1334,1121499673590669445),(1335,193520556818449),(1336,563016480854622267),(1337,968389381894381703),(1338,123709756727494),(1339,153941761531924),(1340,1121500773102297238),(1341,846777897297813668),(1342,101167217795220),(1343,544992731194376212),(1344,1121496924677243028),(1345,12101532540045925859396),(1346,3023201),(1347,13023869734385554604100),(1348,75566055071195379098968221),(1349,138555177107680),(1350,12080971861),(1351,7859209291242790887558),(1352,828761849185280148),(1353,118210789040275),(1354,27716411430),(1355,9150553435095270719608),(1356,100067638419510),(1357,180871340654600),(1358,812143072746222826373022908424),(1359,16711753912),(1360,1139538264241578148),(1361,207264452165712),(1362,1396146123605008409),(1363,109960827248721),(1364,1751936540138848260),(1365,7010591510957722427527),(1366,136904768413877),(1367,16040648878),(1368,391851654179397652),(1369,495449291163623449),(1370,3449113),(1371,270242367599181832),(1372,136904701452472),(1373,279249566853939220),(1374,8523224525002509770911),(1375,66527433646174),(1376,6789217068524942598277),(1377,1396163716931960863),(1378,9445872500153832251552),(1379,16711999672),(1380,9334881263145278742681),(1381,4464580488032411901977),(1382,207264250781718),(1383,75564874335441879613825181),(1384,1044962122311188591),(1385,5131994375935777747448446611333268),(1386,138552693194873),(1387,16913170553),(1388,126458065182804),(1389,1044962122310688903),(1390,959382182505652377),(1391,1022420481855627428),(1392,1022418282630906004),(1393,968391031027835033),(1394,67102393539577835217404049),(1395,66498779337645340180627590),(1396,1135011021691650204),(1397,828761849185075333),(1398,1076461478293684399),(1399,828762948898250902),(1400,176478999003198),(1401,8560329696077853819015),(1402,1657384043480408112),(1403,210560637960240),(1404,175925887369247),(1405,6715425544095356321817),(1406,959382179284066437),(1407,47832782733343),(1408,9445872513899606802629),(1409,138004548583588),(1410,136902688039081),(1411,6752319063033396625460),(1412,21476401212),(1413,14094443002827449352254),(1414,12101532540045925842952),(1415,14647012062339038109700),(1416,210013231210558),(1417,15053020599039849799746),(1418,64079746868077093224218708),(1419,138003139313814),(1420,3023129),(1421,968373436358566035),(1422,53332622934078),(1423,53332421550142),(1424,1396149973036507155),(1425,990909030104211613),(1426,193520556793941),(1427,1153060607593251003),(1428,1139527817807437981),(1429,1720435537305067551),(1430,8228180212511533465736),(1431,7674777890300112208007),(1432,990909030104211589),(1433,9150589481488032718968),(1434,74961333861926786544353400),(1435,7932928713543084351635),(1436,29058629680),(1437,66527433293872),(1438,1657454962383061072),(1439,193520556744781),(1440,202317321011280),(1441,13577290084190966644815),(1442,1396149973036556313),(1443,175930249560109),(1444,10331167590307451838486),(1445,1585326998728441905),(1446,968389382095757447),(1447,968387732626989206),(1448,9150553421901131186296),(1449,210013029539887),(1450,138554371514540),(1451,74960337607122626161082516),(1452,1040453574143418569),(1453,1139542110049312935),(1454,9298127387684947132540),(1455,13209454081026391023695),(1456,9335065929424987136153),(1457,980480551227314684194674253890),(1458,168797668150216573936684183442075429158916),(1459,77380587498732848476881044),(1460,25636462686),(1461,25636356155),(1462,8781695141208057897161),(1463,990910129817288852),(1464,21475860539),(1465,990910129817165981),(1466,108312969494662),(1467,76170185763930494244798588),(1468,64987400661665223802036359),(1469,8523251546600273789063),(1470,7932955736241568268447),(1471,210013231112254),(1472,76170591758968490734878868),(1473,14905446627756328017964),(1474,981902380337037398),(1475,29059162171),(1476,21542715454),(1477,74961592138865116760277112),(1478,968389382095954055),(1479,25703202876),(1480,999917329072046230),(1481,6308741180),(1482,27716730935),(1483,194071185047614),(1484,60479448268848),(1485,9335169515514481582200),(1486,959366236768223379),(1487,6308741168),(1488,227053312335894),(1489,886432171444096440866301599782),(1490,122060219670551),(1491,140754199961781),(1492,20804198422),(1493,6510051359),(1494,238048428613670),(1495,14942340134597927993410),(1496,14610298741271156064322),(1497,28991930430),(1498,27716862014),(1499,1139534415481462938),(1500,1008921229187940551),(1501,1585335794821480533),(1502,1585335794821480477),(1503,103366442524835),(1504,999917328869679127),(1505,3579091732646768836616),(1506,70126220933327874010955926),(1507,1040449725516660871),(1508,959366236432547868),(1509,34088887443478),(1510,117658348167263),(1511,968391031363379333),(1512,968389382498754719),(1513,8560221605838304977032),(1514,626461136084909589234153734276),(1515,70126220951332925597876358),(1516,1044949476249747589),(1517,1860020734655774742),(1518,959382182505652371),(1519,25300492326),(1520,188022327271455),(1521,6912720944),(1522,138555311235258),(1523,4503234736435614099234905578946695),(1524,60479649857628),(1525,981897982156128310),(1526,53198639737299335484866695),(1527,60479649480735),(1528,7895918079571503816727),(1529,8818588612860923199624),(1530,1261048029516054535),(1531,170427993546777),(1532,8560081976655523119113),(1533,7859069666459330330756),(1534,990910129816969369),(1535,7674638256168252850309),(1536,9150566960191495512184),(1537,1135026966690889852),(1538,122608969900183),(1539,88859811269309688327757847),(1540,828762947890700311),(1541,9445746389468392456351),(1542,139104932864184),(1543,756692158841544836),(1544,188031454339142),(1545,1139534415078654100),(1546,188573157146686),(1547,25637412919),(1548,56631359045663),(1549,6789226075723727536263),(1550,1139532216055169052),(1551,194070111248406),(1552,436900847076171798),(1553,1860043277261791305),(1554,1860034479021023257),(1555,896308694622478468),(1556,63778253305456582278062212),(1557,69521167673658758919274630),(1558,1153045214430617760),(1559,6789122482486937452679),(1560,828749752879423623),(1561,210013633912863),(1562,1540282755446136863),(1563,1035937876733272169),(1564,828750302635262087),(1565,7416473924325422211220),(1566,12080971897),(1567,9187550532977523703905),(1568,1585320400987488287),(1569,70126036420842894237401220),(1570,227055460081686),(1571,136905037242564),(1572,824251101457080452),(1573,118211795796118),(1574,120960574890132),(1575,959366237707739270),(1576,990909030104375444),(1577,69520245219352135872135336),(1578,57430765657770610532720772),(1579,136905171460193),(1580,120960574963781),(1581,120960709206212),(1582,120960574963913),(1583,227054990180374),(1584,1035925232349929606),(1585,9445872506202488479932),(1586,24092983358),(1587,968391031162069127),(1588,563003285842878486),(1589,4706091024657542299553403883536518),(1590,1540278906014588953),(1591,137454457340082),(1592,120960574963845),(1593,122060489285767),(1594,7268863942938726662278),(1595,10330568523584068886553),(1596,175925551824927),(1597,12544222866020157857817),(1598,17181909193),(1599,210014103625815),(1600,8560239617486827618436),(1601,136904700715105),(1602,1860043276791914518),(1603,1585320400987529245),(1604,38552297673997003742328363321702736022),(1605,436899747228540950),(1606,436899747228737567),(1607,990909029499961477),(1608,990909029500035205),(1609,1139538264241578153),(1610,235851553103894),(1611,950360688592978068),(1612,129757943062724),(1613,130857387614409),(1614,9334881263145614286996),(1615,846776247090618516),(1616,140754199945369),(1617,170430141227033),(1618,8744801638765309755528),(1619,8302025739450421870751),(1620,77682228675858689999601820),(1621,7416419872881677353108),(1622,8744747599968431546516),(1623,8560329699926145007752),(1624,1697904892972556313),(1625,25234841721),(1626,29058588694),(1627,1139534415078260869),(1628,136902687924377),(1629,28991873086),(1630,9445746397715132317841),(1631,118211594543254),(1632,828762947891413139),(1633,140754200355017),(1634,21475328055),(1635,117112082899092),(1636,8560050449806849876005),(1637,1035947774888738918),(1638,25636487223),(1639,24092983351),(1640,17181909223),(1641,25636429879),(1642,1013427027905642644),(1643,122060220809351),(1644,999917328669024391),(1645,999917328669073543),(1646,21542658079),(1647,122060220833927),(1648,423368603623178265),(1649,1139534415213011145),(1650,8560329705974935371911),(1651,188029843726358),(1652,8523395679382683246727),(1653,1044962122311327879),(1654,70126036420845093461983364),(1655,118211594215559),(1656,1044962120431878255),(1658,1153045214429700177),(1659,136904768413865),(1660,15237506058024617959497),(1661,16711614633),(1662,16711491737),(1663,118211795820692),(1664,9445746396612466040913),(1665,1139528917520589001),(1666,1139538264241643693),(1667,1139547610023387289),(1668,1139528917520195737),(1669,74960226931168379862589575),(1670,1153060607593439420),(1671,24093073512),(1672,117111478493331),(1673,170434436251703),(1674,1044952225699930276),(1675,138003609215111),(1676,193528073035870),(1677,990909029500231833),(1678,127006747730084),(1679,117111478452371),(1680,1657385142991790097),(1681,138554371571901),(1682,68009789020199388517245081),(1683,17181909161),(1684,136904701313193),(1685,495449291633590334),(1686,2695489),(1687,7416419867933875028103),(1688,1914090322020401200),(1689,119860593524904),(1690,950363987329343638),(1691,1139534415078768836),(1692,8523301086746266378390),(1693,7859141737249454194841),(1694,887310291930628229),(1695,9335097460669155811461),(1696,136904701305001),(1697,17248813177),(1698,9335178538108174434461),(1699,139104932921569),(1700,62870599741582824055185553),(1701,53332152868889),(1702,9335178530961348853917),(1703,21475328031),(1704,188026622558295),(1705,1153060609606779053),(1706,1022438075987951764),(1707,193520556818509),(1708,16711606441),(1709,30830043577577798159613956),(1710,130857387352233),(1711,9298059812248247607377),(1712,111230362923533864471896144),(1713,13577299091390355546160),(1714,1720435537305329726),(1715,6789163015433339715719),(1716,423386197419827220),(1717,1008926177124515936),(1718,262470492037476332790507159556),(1719,122060220588179),(1720,1153060608667254963),(1721,23019184222),(1722,13577299091389214728261),(1723,999917329071923353),(1724,549710364806472495737670254724),(1725,423386195809214484),(1726,103915929854108),(1727,846777347407683748),(1728,8560329705974398263431),(1729,119687567288493311217205314),(1730,824258249557745797),(1731,990909029500002437),(1732,7859137233649826865285),(1733,8117526774614708363397),(1734,8781690634857772146857),(1735,222108462866476),(1736,963883583378350217),(1737,1071984270166999175),(1738,828750302635253896),(1739,6715425574331791884309),(1740,1819512527668027438),(1741,140754200109240),(1742,7859141725702904152197),(1743,99135754595085519656919108),(1744,32040113316021723254480940),(1745,1071984270166507591),(1746,92369446740029),(1747,1540282755446136851),(1748,8264952076524132671509),(1749,67102725612504056029503623),(1750,8560307180278673342596),(1751,127006747828393),(1752,53199193144132843315757192),(1753,9150301217023463555192),(1754,1139534415213011140),(1755,1139534415213011077),(1756,8191322743814277611670),(1757,544992735825420310),(1758,1819512527466668076),(1759,623989487689469876103349305497),(1760,1842030525804879918),(1761,56631359160412),(1762,8560226109437932413073),(1763,824256599484260375),(1764,140754199961753),(1765,5131994375935408803559223275454609),(1766,27716804670),(1767,24764014654),(1768,33249297426093726723719216),(1769,103366375415977),(1770,860288145685758111),(1771,7859159753297432559769),(1772,56631359103049),(1773,495447640218460182),(1774,51681207705622),(1775,51682885427225),(1776,56629010071600),(1777,119988581118654520838250505),(1778,2150098843603716468584700197396484),(1779,25636487227),(1780,59848285192545700758487175),(1781,8302034753246343725201),(1782,262472608100405034161413668908),(1783,15089828501747556081668),(1784,981897982155915292),(1785,188029843783767),(1786,9445872506202152607909),(1787,77380587633858429484122274),(1788,391847256132886548),(1789,136901345747097),(1790,8523224525002711048342),(1791,9150598490336890331256),(1792,490279570148915054280358805576),(1793,6641507992001781465140),(1794,1139541010336301218),(1795,76471974510504775121125529),(1796,76471347316702669704560802),(1797,8264965591174996852832),(1798,15089819494548301324294),(1799,25636093999),(1800,626455392838612595821153370271),(1801,6789226074075533926550),(1802,3023169),(1803,8523224517304988532871),(1804,74961702855362755492569208),(1805,127005875355817),(1806,8302039248048468779060),(1807,1657384043479957551),(1808,60452526669359389095264328),(1809,886420685468344614399977021544),(1810,8301863596116719902868),(1811,824248351939559476),(1812,9150409306713055330424),(1813,8560329705973324562598),(1814,9150287705672744869909),(1815,1589831148581290032),(1816,106393736979086898123939870),(1817,8264843990133075779605),(1818,74959636504734939191738488),(1819,67101913924231918769062030),(1820,14094357434436408361022),(1821,56826302738953897734586516),(1822,1002799137054100239357063610372),(1823,463924093772226582),(1824,55012803184930330922893340),(1825,24763678768),(1826,98965710602289),(1827,74959009166785204736942100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2600980,get4 s2600980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2600980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec0da829f0135 0x227c22081cd0426 0x24cc12b83a11006 0xaa41558aa10af6) (w 0xd3428682cf0c22 0x7e441a80d71c5a 0xa641bf409b8b72 0x4ac04d890a892f)) (q (w 0x22c446a88e90f82 0x12e41af861907be 0x21fc3e0812b0c3a 0x8c4b8873f060a) (w 0xeac43e43df8c32 0x1b666a3886a8dab 0x21a443085b70c3a 0xfaa499c61907be))) (q (q (w 0x352c4994cf38dfe 0x215401189710f56 0x8e30c83df0e7e 0x20a21efcc850d35) (w 0x21bc4fb473f8b5a 0x13ec285843e90df 0x27de31080229267 0x582642c2991c3d)) (q (w 0x4ec5294e1f80be 0xff422383da94a7 0xe842bf4e4987f2 0x205a725c5b903f6) (w 0x4ec38d4e4d88f2 0x319663285888e37 0x89a07ec1c901f9 0x90411e82278506)))) (q (q (q (w 0x19414e8ab68507 0x393e1b882f4956f 0x2082728c2191c36 0x17744924e538b6e) (w 0x289617f8a24924b 0x35ea486c35d1219 0xee46b64e558a52 0x2abc4ad4d6d8776)) (q (w 0x33c61d68cf09caf 0xdfa72cc4710c09 0x29405c4e5b853a 0x397e33d8d8e9cbb) (w 0x21fa730c29b0701 0x25d42ed88dd1aba 0x2e62731cc7f146a 0xd5c5c14297852e))) (q (q (w 0x39961b185de9707 0x1d526bdc5351af5 0x20043274b399672 0x29ba400c5d10736) (w 0x38be238829d1c5e 0x1552733c12502bd 0x2caa734c5ff150a 0x2826293812f1412)) (q (w 0x175a735cc0d1091 0x165c2ca8205075a 0x115422c83728baf 0x135c5334e6d8bd6) (w 0x17c414682910526 0x1e045eb4e6f9cda 0x15dc427857a8f03 0xe84100857a909f))))) (q (q (q (q (w 0x17d62fa865a9ce3 0x3472739c0530b31 0x166273ac3a103f6 0x443874e779c56) (w 0x28ea73cc0150016 0x18844344a3b8736 0x2b3e56782569cf7 0x33c273ec0050405)) (q (w 0x8142cd4cf1840a 0x19841d689f30bb6 0x39fe480892b145e 0x2b3a702c6331c09) (w 0x2b3e32a85d31baa 0x3a062e885150c9d 0x315a741ca170bbd 0x2b1470e4e6f9cde))) (q (q (w 0x24ce60589330aca 0x195a562c1cf1cdd 0x302e1a386531c0a 0x213a702c21d1c9d) (w 0x393e0038e1d8756 0x37d62e98df51541 0x18120b7c1d502dd 0x38541bc4e858cb2)) (q (w 0x3a2614c8d989d0f 0x3342745cc250d35 0x25c21a4e8d8cca 0x17441cd851508f6) (w 0x3a464b183809d1f 0xcac06984d90925 0x1662069c2ad14aa 0xbc371432b87a6)))) (q (q (q (w 0x13661538d888927 0x267a371c2a71b09 0xbdc6fe499f85fa 0x1c6e09e871a9b0b) (w 0x2bd21c1c3090705 0xc0c7034af58b42 0x37f65df8e3a9b13 0x7da5f3c00d17cd)) (q (w 0x16f42e641f785ee 0xe1e1c38d6c8b9b 0x238a486c1231219 0xbf44fd4d6d94fa) (w 0x29863068a6093f7 0x144c16586130949 0x2f9a703c34d021a 0x3c40d64be7881a))) (q (q (w 0x38ee0928c8a835b 0x2b1a567c347159d 0x19946614e9385f6 0x375406282ee9d2b) (w 0x29b416581fd0226 0x3a5e15382fb14f6 0x143453d85710cad 0x199463e4a7b869a)) (q (w 0x37e61af8df89d33 0x29e446d8a1b1ba9 0x149c48d811915de 0x202417d8c0d1092) (w 0x286c6fc883c9437 0x20f250dcd7b0fd6 0xc1c6cd4e9b833e 0x4640d987849b37)))))) (q (q (q (q (q (w 0x212429384b91356 0x164c3f58d9b0cca 0x1ea41838e9b06be 0x6ce54688431436) (w 0x253a50dc1e711b5 0x2bbc1768119040a 0x253e1a588db1baa 0x366e1bf8bb50dcd)) (q (w 0x20f274dc3071819 0x253c74b4e939d26 0x1ea46bd87eb14f6 0x21243328d070c52) (w 0xa9c749884b1bb2 0x202424a883d05f6 0x26ac5628784929f 0x4bc3d487eb14f7))) (q (q (w 0x149c25c8d690232 0xd7c16984ad1092 0x11dc6994ac5929e 0x195c2b385d11a0f) (w 0x159e1a6850d1066 0x1a6c53389050dc9 0x1f2c4f58911075a 0x147c3c281d30ace)) (q (w 0xd7c095891d1492 0x164c3f58ac50cca 0xc1c7354567929e 0x2b142a685670f52) (w 0x159c6ec884a8acf 0xecc558894e8dcb 0x1ea22b3c5671096 0x1b9442485671d36)))) (q (q (q (w 0x2a620d9ca8d0366 0x1884430456785fe 0x20ce31087aa8dcb 0x95a4a4c9490aa9) (w 0x2b3c30486331926 0x216c5828854929f 0x2f6a4f5c1b30c42 0x2444558869b0b06)) (q (w 0x216c74a802310c6 0x4ac25c862110c2 0x1df41c1458386be 0x12cc6438a6f0232) (w 0x1dcc3bb89e512be 0x149c44c86611412 0x216c18489431572 0xd7c2c186210f56))) (q (q (w 0x202c0d9863913d6 0xbfc3d643838366 0xc2441945838612 0x27ae03281649287) (w 0x21ba2b3c5670c59 0x176c5d94a998256 0x15b416c85d70dba 0x18841af8a9910c6)) (q (w 0x159e2db85670256 0x33ea54cc62110c5 0x250a2c1c5670b06 0x250e0d983830ace) (w 0x2ae669485a30f75 0x321c08c877d1cdd 0x27944af84b314de 0x19843f687730eee))))) (q (q (q (q (w 0x218c62b85db1412 0x12b429386210efb 0x168c372835f05a6 0x160c2b389431572) (w 0x6cc4fb81b30706 0x19940b388328b07 0xe0c2db85670b06 0x59e0d9880b0366)) (q (w 0x285c0d9c5351cc9 0x32221c1c35f1252 0x183417a45678432 0x1b9629e8e188b07) (w 0x71c0e280ab1129 0x160c6a685d10dca 0x7344a7821106e2 0xcb419b87e30a1a))) (q (q (w 0x59c73d40ab906a 0x166c22685f0838b 0x86c02c8de907f6 0xf740fb4895879a) (w 0x7de42881c50c72 0x19de6ea8ae50ced 0x7de0b381f710fd 0x21440fc873f04d9)) (q (w 0x125450588dd0ada 0x2af446e473f9162 0xbdc6e985a311b6 0x14d4401885113ee) (w 0x21fc15388350e7e 0x59c0fb88b1038a 0x7dc6fc87c083ef 0x3624428473f82ce)))) (q (q (q (w 0x59c39f8835038a 0xdf452188ae8e7f 0x22be2b681f91b5e 0x391a494c99105b1) (w 0xeac014837d129a 0x23742b68daf1486 0x27dc0fc859f0b46 0xd7c0e2849510a2)) (q (w 0x59c39f88b103ee 0x168c45788dc82cf 0x1f2a0e2c3dd0b3e 0x35c4dd80e381c6) (w 0x149c2758c2083ef 0x35c4dd81f70f42 0x238c4dd81191c66 0x59c06b8e2705f6))) (q (q (w 0x299a0fbca8d056a 0x20f239fc3cd043e 0x7dc42487a91a96 0x22be60f855483ef) (w 0x5ca0cfc19f03ed 0x4643f58785039e 0xd7c25c85931356 0xc1c06b8527107a)) (q (w 0xe842da83f891c7 0x2a3447188489287 0x67e0cf81f702ce 0x38c4620846b0fa9) (w 0x12cc480872d190e 0x46417c84ad179a 0xc0406b8d6d027a 0xbe4371876685f3))))))) (q (q (q (q (q (q (w 0x2a346b681370282 0xc040cf816701ae 0x29ec42542f983ee 0x282c1af87eb0232) (w 0x210c41e85930972 0xbe442484ad0a4e 0x67e42881f7033e 0x4ce23881331cb5)) (q (w 0x351a071c0e30f51 0xd345b386570ae2 0x35c07186650a1a 0x3a6c546819f02ce) (w 0x2e620cfca8d033e 0x38dc1b941f78bc6 0xdce23b881685f3 0x23720cfc19f10a1))) (q (q (w 0xb6c0b145719226 0x2bea471c905156a 0x16dc67b883301d2 0x26460b38da9033e) (w 0x164c3f681cd1265 0x167c4108d9701d6 0x67c0b380e90046 0x218a410c9910cca)) (q (w 0x208442d85a319a2 0x19940cf80e90046 0x208641981671322 0x149c1af8c150965) (w 0x67c65c88209067 0x168c6a088629267 0x168c3be499190b6 0x149c4c8885506be)))) (q (q (q (w 0x1884430802310b6 0x67c41084ad1266 0x67c4108309181a 0xe8403983888efb) (w 0x208661d888906fa 0x16dc0cf89390ef9 0x222673d877d833e 0x24ce14d82990d8d)) (q (w 0x24e63e08d4b10fd 0x1df40cf894d05ee 0x26ee46d8dfc9323 0x22c444489911041) (w 0x167c41a816701ae 0x1df446a819f13ee 0x9b44a689389043 0x23544108889038a))) (q (q (w 0x27dc0b380d7092a 0xf5a410c77d033e 0xd7c04d49398bd6 0x253441082f710fe) (w 0x1df40b3819f1112 0x1e7421383728137 0x26c4588a490ac6 0x7340d781b50306)) (q (w 0x164c48e88030a3e 0xd34286812b06be 0xbdc3e08e2d10fe 0x67c0b380d7129a) (w 0x26e44488210efa 0x67c0b380d71939 0x22c20c1c09b1112 0x60c71681c51b12))))) (q (q (q (q (w 0x12544fb88890136 0x1df441a819f02ce 0x59e2d388428137 0x28bc5ef8cf10cc1) (w 0x1d6449589010a4e 0x67e2398ca68307 0xbba04dc6190135 0xf341c541af8c22)) (q (w 0xbd41aa8660838b 0x16642cd86110bb6 0x28bc25983ad0232 0xdce29389011256) (w 0x109e46d8b2704ad 0x386a3bec6090ca5 0x168443148218522 0xbb248ec61b1113))) (q (q (w 0x19342138211045a 0x15ec2bf81eb0c96 0xd2c17b82a703f2 0x1684455422d9ba6) (w 0x25365898a268697 0x7de6c781f70d89 0x7da4c8c11f1235 0x25124fbc32f066a)) (q (w 0x88438680f90916 0x57a4a2cc4905ea 0x1bdc1df48fb91f6 0x27de74489f6877f) (w 0xefe1df81290965 0x28264288d471091 0x213c32480311899 0xe744ff86270aee)))) (q (q (q (w 0x213c0188c12944f 0x15b42d5839d13fe 0x12b447a8948909f 0x13fc2878d329293) (w 0x176c23589489487 0x28245138c3f1086 0x26c42888450b52 0x122c4d249498ada)) (q (w 0x23c40af4a0981f2 0x29ee01884aa91e3 0x2982546c3a90d0a 0x186c42a4a618a4e) (w 0x2b1630d885c9573 0x2b960f481e705e1 0x196a593c61b0f55 0x3a241bf45f38be6))) (q (q (w 0x2f366c78bb386f6 0x252641d861b1291 0x2f6e049810b0369 0x2f7e2a180a5038d) (w 0x30562b685ab13fd 0x307e2e883a30af9 0x12c261dc4cd1625 0x35741d685db12da)) (q (w 0x205a4b6c527112e 0x2522643c4ff0a1e 0xa1412b496d92da 0x25b46a088d4850b) (w 0x149c457496d9292 0x2f344fb8e60915f 0x1ce403186f10cf6 0x322623585551786)))))) (q (q (q (q (q (w 0x16c431682291829 0x1e240418718993b 0x1c662aa8a6f08ba 0x19ec50480190e6d) (w 0x19bc19b89f70f9e 0x332415b4ca790f6 0x16c44a8ca70702 0x1bc4352868702ca)) (q (w 0x21c464e87190e72 0x49409487ef1912 0x21cc43d866f0232 0x149c4c885b10136) (w 0x215443b85271236 0x1c664a4896d10fe 0x2aba4b6c6651449 0x18342cb895b1c0a))) (q (q (w 0x289610c86530efa 0x15b460f86e50acd 0x46445f82b703da 0x26c4b681251006) (w 0x18c14d8e5e8dcb 0x1ba40b2838106f6 0x3226367876b0d46 0x32760e9856d0acd)) (q (w 0x22744708c890dc9 0x1e740e98129023e 0x25b40928803156e 0x327428f891a8dcb) (w 0x31aa644cab70f3a 0x5342b68c6b8432 0x329e66e8d4e993b 0xabc4ad8c710389)))) (q (q (q (w 0x141c72886110c26 0x3932664c96d106a 0xfe41fe8489078a 0x38a41cf807d18e2) (w 0x25b445f85071992 0x2ac4344cc98136 0x46437280ab92da 0x25b44348cc91162)) (q (w 0x2ae64e80aa8dcb 0x32264b68c891161 0x38a4635860f18e1 0x1b940558c89029a) (w 0x22fc28384ad1992 0x386a055c09b12da 0x33cc35046e59afa 0x32264f5806508de))) (q (q (w 0x200a055c5ad0155 0x2ae4b680ab1af6 0x2ac43f85b11a8d 0x37c2055c9490e32) (w 0x1c6628984ff0a1e 0xdea4b6c3730e59 0x2fe264ec15f1b8e 0x2fe61c08165052a)) (q (w 0x256c08c83ad11f5 0x296426f877d144a 0x1fb410c852712da 0xdcc38e477d9caa) (w 0x149c2aa86250bfa 0xa6c6c7471d92da 0xe041bd83bf1993 0x1d8c3ac86f11202))))) (q (q (q (q (w 0x25b42aa846b0e3a 0xcb438ec5810a4e 0x186c43288610efa 0x7ec342477d8432) (w 0x51c3b78cf18ada 0x350c3be4cf3829a 0x1f5a3bec9490156 0x165a6a6c5070a1a)) (q (w 0xe2c4ad4d699cae 0x9346b44d7b871e 0x35726b4c21903d6 0x68425448219042) (w 0xa4c45e81c10856 0x184c4878d7112b6 0xd1c6ea8e050c22 0x141c10c81cd069e))) (q (q (w 0xab413582568343 0x6846be8c9d17f2 0x203410c8a25065a 0x156c2b341c18a0e) (w 0x1bc40e98a070382 0x25944f587630f0e 0x184c62e885b1b22 0x141c6798e1b1ca2)) (q (w 0x357444b84510ada 0x259462e885a8383 0x12d408c8e510c26 0x1a6c35189010ec2) (w 0x12b444b83ad0382 0x26c30d885d0a0e 0x240467388968383 0x1fb40928e670d36)))) (q (q (q (w 0x2524055861b0382 0x36f41bf41c18efa 0xd54135c3310676 0x46437882f5193a) (w 0x1b123bec6a502be 0xe0245ec3310676 0x2522512c37b1992 0x10e20e0c1c10b5a)) (q (w 0x90c6cc4cc99202 0x19ec121cbcd144a 0x2ac0e08ab8979b 0x53403988948157) (w 0x122c6bd41c18b66 0xf342d98cf118ba 0x14f426e4ab9912e 0x33ce035879a99cf))) (q (q (w 0x1f02593c0ab164d 0x2ac3d68b271a82 0x1d844b240ab9292 0x1dba4a4c9110d46) (w 0x3e43594b2781f2 0x35c60958c448d67 0xcd415b825b0701 0x35ee48880aa84b7)) (q (w 0x1a6c6bec9051945 0x35c26bdc0ab1af6 0x16b411d4d918a4e 0x186c3e04d9783da) (w 0x36f66bd8da98f56 0x30346a385b10615 0x1c845334dc785a6 0x27cc102877313ca)))))))) (q (q (q (q (q (q (q (w 0x1ee44d387790dba 0x2ac6bd8dbd1b8e 0x2ea460389f28157 0x301e3048e388e43) (w 0x1f3a6bdc01107ad 0x38a40d046e58dca 0x200c41a85ad19e2 0x1542b34dbd90fe)) (q (w 0x16b42b6889718d6 0x36f630d8dbc8acf 0x16642cb84511af5 0x18c425482510746) (w 0x16b42b6860b0c66 0x37f60e685669af7 0x313443887d50fea 0x186c46a4e198a0e))) (q (q (w 0x2ae46bd86529c37 0x37d43e787c90dca 0x1b962d685070ada 0x194a3e4cdf3112d) (w 0x37d41ee8d7b1b7a 0x1b942d685070ada 0x12b405580d701c2 0x182c62e8d7a9573)) (q (w 0x30140d04dbd8a0e 0x21c440d87f5112e 0x1b9455c8e190b5a 0x37d46de865301c2) (w 0x313425685ad0ada 0x1f9c05580d70a0e 0x1b9630d87e28343 0xe220d0c1a11c35)))) (q (q (q (w 0xe8c2098011002a 0x186c4284ab98752 0x22fa0d0c1a1180b 0x26c0d08dbd8c36) (w 0x8642d683728343 0x28c43bb8e629beb 0x11ac23186df077e 0x1cb46ab85550486)) (q (w 0x238444e8df50dce 0x149c2c0861b10fe 0x386610c83729beb 0x6866028df50341) (w 0xe441d68d5512b5 0x35526fac3ed07d6 0xed463583e90722 0x119c201867d0072))) (q (q (w 0x1f4a1f4c4ad1bea 0x4a45e641c18382 0x7026fac0db01ca 0x256a0e0c5b31ad2) (w 0x1f4c4d283cd0c1e 0x37f4401495b8b66 0x256c256851f0a6a 0x35c07087e3106a)) (q (w 0x14f455c84aa9ad3 0x159c63583d31c4f 0x7342b685ad112e 0x256c04d8d4d095a) (w 0x35c07087e3106a 0x17c1da88fc9a9b 0x19ec66e82429c63 0x353440181251c62))))) (q (q (q (q (w 0x1f8c4ad88b11ad2 0x21fc470889d106a 0x39407080d70c36 0x68433580ab01b6) (w 0x24e649c85988343 0x2a4110814d00b1 0x2ae41c4808b07a6 0x1acc2548099012a)) (q (w 0x2b4c3058631036a 0xe22045cacf068e 0xabc0a684a90752 0x22c55e828b0c26) (w 0x150c713408b839a 0x684602408b8116 0x311204cc09b1b7a 0x74c2b340a98a6a))) (q (q (w 0x68642d80650f0e 0x14bc0d085ad07d1 0x219406b84ad0a3e 0x216c06f80d910ae) (w 0x240408b87c90e02 0x25942d387590ec2 0x1fb406b81c110b6 0x26c42e85070fce)) (q (w 0x2ac41d87cd022f 0x68604c886910aa 0x37f40e0c51f0f91 0x216c4b287591202) (w 0x217440684ad12b6 0x2ac06b883b0136 0x21a43f387ed10aa 0x2a8a0d0c1a10132)))) (q (q (q (w 0x29621f4c96508d6 0x16cc4b6871d0322 0xfa442d883b0432 0x2ac3e6852710ca) (w 0x684430886910aa 0x182c62841918132 0x16cc38e832d0ca6 0x219405580d70432)) (q (w 0x26c42e851310aa 0x21a429383e910b6 0x21844348c3d0132 0x6460c880990342) (w 0x37f208bc1171075 0x70406b880d12b6 0x216c4b287591202 0x203406b84ad12b6))) (q (q (w 0x26c42e87e70fda 0x27320d0c1170f9a 0x1f4c3ae8221029a 0x1f340d083110116) (w 0x35c3358507022e 0x203404d885d0156 0x21a43f387ed10aa 0x38c2045c1910132)) (q (w 0x122454440998252 0x31b208bc5130c62 0x25c40b85eb1b46 0x2b4c14f80a3016e) (w 0x20d42b685ad1926 0x45c6ff81cd0a26 0x28c434188030a3e 0x2ea436e87790db6)))))) (q (q (q (q (q (w 0x1e7404d88bf0fc6 0xd7c458812b1492 0x7346e5821511aa 0x22c4524879d11aa) (w 0x1de4341880306be 0x144c0958ba90dba 0x20d43f1809b117e 0x1f8c2898c4d0966)) (q (w 0x1b6c518809b117e 0x28c421c812b1752 0x4ac30d8ba90db6 0x64607080d7180a) (w 0x1d620d0c12b0871 0x7061af8965184a 0x2acc51e85f70c49 0x31320c1c35f0306))) (q (q (w 0x16cc0c188610a0e 0x217406b81c110b6 0x644434883b0136 0x216a045c08b0156) (w 0x1f6a0c1c965189a 0x21da0c8c7cf1c32 0xc462d88d471a82 0x21c221cc9010872)) (q (w 0x72c6e58a070106 0x15543c4845d08d6 0x149c377895f14de 0x21ec43b87ef1bea) (w 0x4946a0866f1022 0x38406b81910872 0x12aa21cc5b11a8e 0xe44d28a090f62)))) (q (q (q (w 0x90c235867b10e2 0x204443d87cf0aaa 0xc442938d410cde 0x35c21c86e70e5a) (w 0x2ac06d80e501c2 0x149c34043118116 0x137c28987db0322 0x2ac0708d470622)) (q (w 0x21ca0c8c08b0b62 0x22c04d81911a82 0x22c74688488323 0x11ac4b143118322) (w 0x149c41f88431bea 0x3324293892b16d2 0x25142898c8e8873 0xb8417287cb0fd6))) (q (q (w 0x10e42d7862d06e6 0x38406b8cc9024a 0x1224209838a86e7 0xf341cf83990916) (w 0xfec1fe84a5078a 0x117442184398b5e 0x155402d846b09be 0x1a6c06b81630aa2)) (q (w 0x150e1b985270e5a 0x159e45688831be9 0x166456d81e70719 0xa41f8860f0916) (w 0x16bc21c84a50956 0x10e423585668873 0x15442aa84df08ba 0xdcc373872d0a86))))) (q (q (q (q (w 0x2ac41e852701ae 0xc4618881910116 0x644188809b1089 0x2f6c3598e3c8323) (w 0x72c468832d1b32 0x72c6e5827913ae 0x39406b8a490f2a 0x209c169866f01b6)) (q (w 0x1fec07087db0a26 0x2ea436d8a3117c2 0x35aa188c12b06be 0x183c1cc85d70896) (w 0x22a421c89a50956 0x12cc28f81170622 0x1b6c5188be10ff6 0x4ac06b85b11752))) (q (q (w 0x212407087db0a26 0x3a34055808b0322 0x64409584b90116 0x22c6e388b68623) (w 0x12e4188809b0322 0x20ea0c8c1910256 0x3a344308afb1a82 0x1a2a045c1910116)) (q (w 0x646337883d05b6 0x299216dc12b0e09 0x10fa188c9650a3a 0x183c51d43738a1e) (w 0xdce27f83728873 0x150e36086b70e41 0x21c554869301d9 0x1a5c23186de81db)))) (q (q (q (w 0x159e1218d570aaa 0x2d8a2ebc1cb1b95 0x1a066ab85550d2e 0x1ea2349c08b1b51) (w 0x1ace04586931a82 0xd7c29389051cfd 0x149c2d889930e0b 0x1eb474687b908d6)) (q (w 0x1a4c04586b30f52 0x16bc67b87a88d67 0x282400c838c8e43 0x1e840768895134a) (w 0x1dec3d185670106 0x4bc05f86e70e5a 0x1c144d581190262 0x1eb4185835f0972))) (q (q (w 0x1ecc2d7862d0e42 0x1e9c3d580870d66 0x3a343dc85270f7a 0x35c04d87b50d26) (w 0xbca055c08b0156 0xbf430d88411042 0x1d4425840bf8432 0x41405f8c0481db)) (q (w 0x4c617e8d38817f 0x27ea05fc0bf0155 0x1b9460281d70c36 0x159e28384a50916) (w 0xdec40180a90dcd 0xd54635859f111a 0xbb47128c1b0232 0x12b410c82fd05e2))))))) (q (q (q (q (q (q (w 0x1a4e14e87848153 0x159c19b80a91809 0x141c25286130c1e 0x2fc0558e1b07ba) (w 0x4422c80588153 0x1c40a082210b3a 0x22c43e983cd0732 0x183c244861b106a)) (q (w 0x2a405f875d1826 0x1982054ce1b0156 0xb4c4d640bf81da 0x2a721ccc0ab01db) (w 0x26fa034c05b00d2 0x5dc3f681db1c8a 0x34dc1c880691276 0x1d843808399139a))) (q (q (w 0x88443485a712ca 0x2ac07a81050ede 0x216c098884e80d3 0x1dba034c0ab00d2) (w 0x304c3ae848b0752 0x4c44d68c1a8263 0xb4c034875d0c26 0x1a605488610156)) (q (w 0x1fb40c185351599 0x464583813d020a 0x2184434850700d2 0x33ca034c0ab0152) (w 0x10841f28483075a 0xf745f3856308ba 0x27c05940a98722 0xe662d988948263)))) (q (q (q (w 0xde415b82951b2d 0x36aa2b3c6f10d0e 0x166c11d8483053e 0x16b460f8be70ac6) (w 0x197428f85db0ada 0x141c15b81ed12ea 0x86c1af85670ef2 0x122467346b390fe)) (q (w 0xc6c6ff817b0c62 0x1e7433c809f0172 0xa5414e829b0d6a 0x27cc1bc827b041e) (w 0x1dac36689050dd2 0x141c2c086b30d92 0x21fc1af803911c2 0x1c7c5f088030732))) (q (q (w 0x86c1af83370ace 0x186c44f887f12fe 0x414080816d02d6 0xc3405580d701ea) (w 0x25fc14e837682d7 0x7440eb879d1006 0x1e471a431b83b6 0x186c43f831b02e2)) (q (w 0xc340b5875d0916 0x2f820b5c0ab00d2 0x24ec2b388030e3e 0x21441af821b00de) (w 0x21fc44f87e3066e 0x3d408281010c36 0x247c44f431b81ae 0x5d42458d3d0c36))))) (q (q (q (q (w 0x5ac18d875d1826 0x128a0b5c0ab00d2 0x71c0548323031a 0xeb4608809f0386) (w 0x396c3c340a999e6 0x1bc448087010152 0x169c3b187590ec2 0x86c1cc885b12ca)) (q (w 0x1dbc080816d061a 0x1fb41af80f5020a 0x2a643488550b26 0x2a40bb806f1879) (w 0x3d4082876f0a0e 0x1fb40e888690156 0x5ac42a80ab0b26 0x342c3b740a980d2))) (q (q (w 0x7440b881730052 0x1d644808be10fda 0x1d7460981830916 0x5ac43488550152) (w 0x2a6055850700d2 0x25ea0b5c61b113d 0x21fc3f18803066e 0x4040b5813b0c36)) (q (w 0x5ae08c80f5020a 0x304c30d83a9113d 0x2ac0b5875d0916 0x1084225801082d7) (w 0x1b6c29a8c9482db 0x186c43f8ba91006 0x2ac034816b0276 0x32da0b5c0a90232)))) (q (q (q (w 0x4d409d876f020a 0x5ac42a85930fda 0x1a603480ab0152 0x1a60348e1b10c1) (w 0x2124054c3091a51 0x1a605580691d1a 0x26c0348ac5117d 0x26c03488b71d1a)) (q (w 0x60e24484a282d7 0x38448d418d89fe 0x21620e3c12b0387 0x194458431b920a) (w 0x30467043238f3a 0xe3408884a88183 0x104c00a800b0022 0xfaa1bbc5d11572))) (q (q (w 0x186c43043998d12 0x87c1e9859c8843 0x169c1a545678bd6 0x1a2623985608697) (w 0x34da359c0c50221 0x141c49346c98c16 0x18c4580818c8d9b 0x194c2b786c88dcb)) (q (w 0x34da2b7c50718c6 0x141c55c837712d6 0x1c16209838c8d93 0x9543058e810022) (w 0x2ae43648d371412 0x15bc6a346c98a0e 0xd747458e668e3f 0x210c2d1884a8e43)))))) (q (q (q (q (q (w 0x23f468083988ea3 0x1f2647688428f63 0x155a3e9c2791179 0x210623287ef89de) (w 0x12940b8848b1851 0x4d41c4484f9b0e 0x361c42784ab0276 0x292a09dc1010a26)) (q (w 0x1cb242cc55106aa 0x165461b48958636 0x23fc2bb83ad073a 0x176c3ad86250b3e) (w 0x149c2a88be90e62 0x2046f983f491db 0x17e463f86de91ff 0x64248fc381144a))) (q (q (w 0x24446d38a6f003a 0x1a94480895f02c6 0x1d8c3ac87610dba 0x64609582d30a4e) (w 0x28c43bb85f5115d 0x4ac0c886250966 0x20320c8c52707d2 0xe7447f45f5977e)) (q (w 0xfa42aa884308ba 0x193430788ec915f 0x20ec68d8add09be 0xfa4421839d0c36) (w 0xa6c6f648ed8a4e 0xe045b585550d2e 0x1d84378892b12be 0x1c7247fc7630eb2)))) (q (q (q (w 0x167c2d0884b043a 0x64441e88ff0c4a 0x207446d87cb04f2 0x149c47687a9187a) (w 0xcb441f8809109a 0x1f2c1df88bc8323 0x247c642881d146a 0x118c2f9883b0f52)) (q (w 0x355c2aa861b115e 0x1bc4426883f07d2 0x1d6449589010ec6 0x29bc3c2875f0e9e) (w 0x149c312876112be 0x313c2b38d3284f3 0x194c40c84270c62 0x2fa21dfc56d1012))) (q (q (w 0x137c52183c515a2 0x149c30d883b077e 0x15dc60a826f1476 0x59c425839d0ada) (w 0x64413c859f0b42 0x9e61e383f88323 0x2e0a0c8c1911091 0xefe1c0837b0536)) (q (w 0x13d21e2c4690fdd 0x354442745f38d86 0x11ec23a8d328d87 0x6466a181908e3b) (w 0x13942a847ef8a9a 0x186c42d48198a42 0x4ee0e4813a909f 0x15542a884e51625))))) (q (q (q (q (w 0x23b618189ba915f 0x1f540808d491b95 0xefa47fc81b0f1e 0x1b7c3e9c9bb0fa6) (w 0x1fb423181070606 0x56404387ff0fd2 0x1fc50388ec923f 0x23b640d878f10b6)) (q (w 0x1b0c19483031019 0xd6c24b432991da 0x1b0e1df88bd06b7 0x41c43288ed8dbe) (w 0x21c23184710652 0x1f4a194c45d02b2 0x41c18186df14fa 0x118c23887870f32))) (q (q (w 0x206448f8329039e 0x15540ac80870fde 0xca62a884df1aae 0x1f5417e807f02dd) (w 0x1e220b7c8710f1e 0x5d417e89af03aa 0x4640b7808502e2 0x16e41fe416f8966)) (q (w 0xca20b8c39d010a 0x1d8c378831b0c36 0x1d844af87591202 0x1fd2194c3e90c4a) (w 0x1e3c0ea88ff186a 0x137c0b887d508e2 0x1fbc2aa855108ba 0x257c3ac89010652)))) (q (q (q (w 0xca61f486250ec2 0x1c3c19b8b09133d 0x1f4e08280f51312 0x26c3e9826d109d) (w 0x5c443887630de2 0x257c2aa832908ba 0x1fbc31283e90ec2 0x404238816e8fa7)) (q (w 0x1f4c22e81710faa 0x1d6448087ef0aaa 0xfa4312876112be 0x9b4438416f8652) (w 0x1f4e45e83be8653 0xefa28ec51d0c49 0x23b2427c6df1b32 0x149c0b748ff878a))) (q (q (w 0x17fc20f85f282df 0x2ca448a84aa923f 0x397248ac10d0a26 0x206447f492788ea) (w 0x2516169866f1033 0x1e84086834d1381 0xfa43d98463128a 0x1fbc2aa855109be)) (q (w 0x1d844af87630de2 0x5bc3d586250f7a 0xd3448a495b8c36 0x256c29289450f42) (w 0x1bc43f787bd0f56 0x18943b0895f0ec6 0x2d0248ac61b02de 0x247c2ab494588d6))))))))) (q (q (q (q (q (q (q (q (w 0x1d7c3a7876112be 0x24040d08914923f 0xfda48ac6250eb2 0xdf21fbc5b9073a) (w 0xbdc703495b8b72 0x25b66f983f692d7 0x218a34fc69f0cf5 0x2ac55f897f8c36)) (q (w 0xbca0b7c52702de 0x22341aa89bd1436 0x27fa4d6c2f7065a 0x375455549af8b72) (w 0x27ee2938abe9383 0xfa443881f91829 0x245443c816f0fde 0x194a48ac52713f6))) (q (q (w 0x36ec08c89ad14c2 0x257c2a884df0cd6 0x18943ac87611256 0x245417b854d0c46) (w 0x5be29387ef02de 0xfe248ac0ab0f75 0x214688839d038a 0x16840b741c599e2)) (q (w 0x27ee2d38870935b 0x281e60a81e50389 0x71450dc5a710b5 0x24544bf861b101a) (w 0x5bc2cf87ef135a 0x564045891c838b 0x1eea0e2c16f038a 0x288c2a849ad8b42)))) (q (q (q (w 0x35c434d872d02be 0x36244d685270256 0xe744d781eb0c1e 0x1fbc0fc816f0696) (w 0x454710837c9447 0x167c2d387b30606 0x33c460a8d4b147b 0x167c3f781f91446)) (q (w 0xe744384a2382de 0x288c4778daf0b4e 0x7160b787ef038a 0xf6c008843912dd) (w 0x5c40c683f9088e 0x26b421cc39d010a 0xe32477c59f0696 0x169442d49ad8016))) (q (q (w 0x8b448e4a2390c6 0x167c3f7834b073a 0x2aa116c1c502de 0x247660a8a0703f2) (w 0x36140558821133d 0x114448e83d700aa 0x7141168d5d112e 0x12b43f7816f0b3e)) (q (w 0x7161af888c82df 0x33e2116c16f0841 0x18943ac84218bba 0x20860828c808fdf) (w 0x212c42181670fdd 0x141c68d8c3c912f 0x267e44b816f1092 0x15f432a85c31075))))) (q (q (q (q (w 0x35c307860b058e 0x1a4c0e9819e858f 0x17242e88af51a66 0x35c73387eb058e) (w 0xe7462e8c4d031a 0x1d7c35286870e9e 0x267c3d486250ec6 0x225c0b788490a0e)) (q (w 0x33d4302419f8b42 0x17743af874f11ce 0xff402783f2858f 0xb1e16386248b87) (w 0x1d5a0cfc19f1095 0x103c32e4897821e 0x1b74095835f1962 0x103e3ac892b0ec6))) (q (q (w 0x1d9c4de80fb1375 0xbdc26c8aab1c16 0xdc470848e7904e 0x1c3a473c82711ce) (w 0x109c55589bd028e 0x206c3fa82f709b2 0x206c3fa8dd510e2 0xeec25b499f90e2)) (q (w 0x203c3e943bb8252 0x7646f547d382be 0x29861c38c5e937b 0x22a254ec5b90871) (w 0x23bc3dc8a9d0fde 0x2a8e256816f033e 0x7e44a08303192d 0x2a743f7885b1312)))) (q (q (q (w 0x12b4477861b0136 0x26260cf8aa30a0e 0x2a7662e860f135d 0x7e454e87ef0f65) (w 0x2a8c28389890f56 0x67c25688ef0c36 0x1fec47388768fdf 0x21843f3840f11cf)) (q (w 0x16840b786250c36 0x3134194885a91df 0x161c25788d28653 0x1774210832914be) (w 0x1a9439d861b081e 0x141c31287630eb2 0x103e3f7819f11de 0x103a257ca2107f9))) (q (q (w 0x184c69d440f8b42 0x218c0fc89410606 0x141c0cf87bb0c36 0x1fbe0b7840f119e) (w 0x3ec0f889c10e91 0x384c46d89bb1afe 0x4ac43c84d905ee 0x1f4a0f8c82b0232)) (q (w 0x9b443c835f1c1e 0x57c0b180d700be 0x21e2477c8d91126 0x23bc3ee896b1752) (w 0x7e40f88a9d1156 0x1f9c3fe861b10c6 0x1bc436e86a51256 0x1fbc31287630eb2)))))) (q (q (q (q (q (w 0x103c4678507033e 0x1cc25741f182de 0x63424581fb0e92 0xd2c1ce8c5d153a) (w 0x233c28381f10b3e 0x67e0b7819f081e 0x7c61ac83311119 0x103e3f58c491c09)) (q (w 0x12be40787130cf5 0x12bc15382210ef9 0x57c488811f107a 0x313c42187cb0072) (w 0x43406b86a5109a 0x7ac63588108e27 0x47c257477d801e 0x22f2477c1290fdf))) (q (q (w 0x1b123f7c15f0fde 0x19bc438887b095e 0x47c19d82991b0a 0x22341bf81190252) (w 0x1a94378815f03e2 0x19520f8c6250ec6 0x25ae3068613195a 0x19542bac575059d)) (q (w 0xdf403787669313 0x239a1bec303022a 0x18943ac87e71afa 0x8b42d3837d0f72) (w 0x22a40c885ad19e2 0xb2a116c19f02de 0x15f21becb5712d6 0x5bc03448e78752)))) (q (q (q (w 0x159c46d4069833e 0x2ae44c488090712 0x184c24584890752 0x41c4a08c130c16) (w 0x7120b7c5070ada 0xc3c1be832d02ce 0x5bc283862305a6 0xdf60cf822d00d2)) (q (w 0x4a402f83b50f61 0x3274349880f03a6 0x8741c08a250fd6 0x1f2c41e87e7054e) (w 0x1bc4426883f0f52 0x5bc31287630d4a 0x8b4283816700d2 0xd34196837d033e))) (q (q (w 0x239a1dac06911b6 0xa9c20747b18402 0x103e3d4883d0fce 0x236c1da864b0f62) (w 0x8b4034816f0ada 0xe321dac37d033e 0x2954624892316f6 0x95c3f5863306de)) (q (w 0x20f420787e7054e 0x8040cf856d0f52 0xdf41da8b5703fa 0x8b4034816f0c46) (w 0x5bc3d4436f833e 0x5be116819f00d2 0x18943b1883f0e25 0x1a41b7816f02ce))))) (q (q (q (q (w 0x5be4218809033e 0xe3455c821b0655 0x1d74609848b0912 0x29f42d68cf10ada) (w 0x8ea195c303020e 0x95c56d890f050e 0x28f40e2436f84a2 0xd7c4eb437d865a)) (q (w 0x2fd21bec32d06fa 0x2fe4512880f0252 0x25943b186f10d4a 0xdf43d687cf10f6) (w 0xcb41a2834d04a2 0x7e42b685ad1926 0xdbc1c4437d8cde 0x26221b7c2ab0552))) (q (q (w 0x12b41368d7b06fa 0xdbc116832b0a0e 0x324c03481f91b5e 0x15b40b785ad19e2) (w 0x191c30a437d833e 0x7e46d7836f0af2 0xed62b685ad1926 0x223419d83310a85)) (q (w 0x1d7c36e874f190a 0x1e84312835f0ec6 0x16044a487bd147a 0x1fbc5fc440f81ae) (w 0x1d8c1b086f10d4a 0x21ec2d3896503e2 0x19bc20787ad0f9e 0xe410d83b51ba6)))) (q (q (q (w 0x3ec086849f0712 0x36bc678837d01ae 0x15b40fc85790b92 0x5bc034832b0b5a) (w 0x1d620f8c19f045a 0x1df21bec6251afa 0x12b40f887a70382 0x5bc034832b0b5a)) (q (w 0x27d20e0c19f045a 0x26241af8d7d065a 0xdbc2568d7b0652 0xad419587b319e2) (w 0x8b40fc881b0a0e 0x1a46d785ad1926 0x7040cf856d02de 0x4ac14a89fc83e3))) (q (q (w 0x192c161899f0472 0x21c2194c0d7065a 0x86c1948dd31bf2 0x7c406b80fb0e1e) (w 0xcac0e087b30fce 0x324c03481f90af2 0x141c0b785ad19e2 0x5be0cf856d045a)) (q (w 0x5bc2d5891d0321 0xf341f94191833e 0x63407d838d1442 0x6442838c4d18ba) (w 0x16ac0f280690402 0x67c0b78c15073a 0x5be611869a80d3 0x20f20c8c8951881))))))) (q (q (q (q (q (q (w 0x16cc2cc419f86be 0x187445d41c18792 0x8b630c88ba83e3 0x8b2194c61711c9) (w 0x186c432432b93b6 0xed60878aea86df 0x2382207c61911c1 0x121c25f45438c2e)) (q (w 0x1df619c88648e27 0x36e41aa851f0cc1 0x394c42647ef85e6 0x22ec30c88e1101f) (w 0x2f7a44ac5650a0e 0xd8c3cc87ff02a2 0x1d3c32e8d2106aa 0x25943ac875f1256))) (q (q (w 0x225433288e10b4e 0x199420748958b7e 0x11cc38985691176 0x103e44a88ad0786) (w 0x1c4c1168e9911c1 0x199440748958786 0x1e640e987fe901f 0x1d3c32e8d2106c6)) (q (w 0x25943ac875f1256 0x203c47085a70b7e 0x231c2078895115a 0x2bac385440f90f6) (w 0x337c15382fb151e 0x187c45d88650e26 0xca44708d6f0c3a 0x231c417840f11ca)))) (q (q (q (w 0xea4385432990f6 0x276c3898cdf1346 0x1df2207c82f090e 0x7c23bec32d14da) (w 0x231c4728d6f081e 0x8b20f8c32910f6 0x54c0a5870b1b6e 0x7c443d88c70656)) (q (w 0xca640788e0845b 0x7c643d81f1045a 0x22ec116cab91b69 0x1c2a194c3290c32) (w 0x1f7c15389991136 0xcb419f877d10ca 0x1bc417f8d4f0c3e 0xd8c3308779109a))) (q (q (w 0x150c19488e50b7e 0x14ec3ff832911ca 0x7c428f85410a7e 0x1c2a0f8c87b118e) (w 0x388a194c14b02a6 0x1d2c3ff873b02a2 0x168c23589451832 0x2c1469488ad11b2)) (q (w 0x231c42682fb054e 0xca44d984c28657 0x24645e78d0309fe 0x2512194c487105e) (w 0x169c312875f0e9e 0x239445d8329115a 0xcac47086170c32 0x7c41b788d1118e))))) (q (q (q (q (w 0xd8c33041f190f6 0x23846ac884c8653 0x384c2db894e8657 0x7c4195436f85fe) (w 0x299442d41f190f6 0x187c429432b873a 0x150e0c28309081f 0x1c2e25588210945)) (q (w 0x264a3bec2a705e1 0x151c1ec47999846 0x88a3efc4c10986 0x1ffe2cb859500ae) (w 0x33418f819d030d 0x120a066c653037a 0x13ec62e8409081a 0x2edc0668930830f))) (q (q (w 0x33627d85650c62 0x22fc0c3c489030d 0x208606688ca901f 0x74c2b0880f0136) (w 0x120a44ac4fb0aca 0x2254204840d18fa 0x13ec2b281d30ac2 0x28ac1f78dae912b)) (q (w 0x16842ed88b9108a 0xd1431286030b3e 0x1bb442e875b0e9e 0xcb41c0861b0dd6) (w 0x172422e86531aa6 0x1e44241829d0c9e 0x1024206809b00d2 0x24c21f7c4fb0c62)))) (q (q (q (w 0xfbc45a8bb7037a 0x15842b281d3112a 0x186444a41bd89f6 0x15840e98187037a) (w 0x165a0dec4fb0aca 0x1bc46a743ef85d2 0x168c2ee85ff0eaa 0xcb42e48cd1118a)) (q (w 0x1fe445386530c9e 0x117431880cd1196 0x26c0de84fb0ac2 0x6740ee46038c32) (w 0x31f44658bb70ca6 0x1594318860308fe 0x26c0de84fb0ac2 0x31f4410419d8c32))) (q (q (w 0x76c24186190136 0x1594204840d033a 0x34920cec4fb0ac2 0x15842b28409081a) (w 0xd140cd460389f6 0x12243ae885f09ba 0x1bb627d863100d2 0x1fdc3da87e71169)) (q (w 0x180c31886530dda 0x33427d8565037a 0x66a066c61b033a 0x12243ae84dd063e) (w 0x21120cdc4fb0c62 0x66c45f86270b6e 0x159431880cd0ca6 0x3360ce81bd09f6)))))) (q (q (q (q (q (w 0x2b120cdcd891089 0x2b120eec1dd1342 0x31f440781dd0336 0x207c0de85650c62) (w 0x1584066847f030e 0xfaa066c19d09f6 0x1a9438081631782 0x18520c3c7630ec2)) (q (w 0x217a0cdc1e903d6 0x22920cec85d0136 0x1c420dec79100ca 0x12fa0eec0690136) (w 0x4443ae431f8786 0x1a22301c4871b6e 0x14fc18f46898a7e 0x1bb65ec838c863f))) (q (q (w 0x134a3aac9531085 0x16723fccb850136 0x183c25f480f8c1e 0x18843b748218af6) (w 0x111c00883d8912b 0x239e29f8cbc9137 0x2b1248ec53b0199 0x8424c49458c32)) (q (w 0x1ce435280e702ca 0x367a4a4c72f12a2 0x740af494f8b46 0xd7c5e5401d82c6) (w 0x2c8400e867c92d7 0x1b9c3758905156a 0x6ec3578ac29313 0x2eec001803b007e)))) (q (q (q (w 0x1cb4060801d02c6 0x14a418d87210d36 0x187c474403b8256 0x6ee33586568183) (w 0x7ec2bd80290475 0x15b42d485948d5f 0x2ae428284a28e43 0x267e3098cc69333)) (q (w 0x26861008ae10d09 0x12fa16bc27b05ad 0x1c924d1c38b071a 0x186438849bb8c2e) (w 0x21d404d88729383 0xcfc4c082ca93af 0x2eaa4c0c2b5065a 0x16a42bd49f5866e))) (q (q (w 0x28f66ac88449457 0x55a52acc230e59 0xf7c0af4157818a 0x1a445b43df81c2) (w 0x7ac2cc4a5f8136 0x1a40ce4a7d83ce 0x17743a44a9d90be 0x7ac0f3859c9547)) (q (w 0xa0c03f82a49553 0x79400782490472 0x15e2141c24d03ce 0xdd2152c57b16aa) (w 0xc0406a8ae50e36 0x3c00480130e6e 0xa0a06ac253049a 0xb4c2c083090b6e))))) (q (q (q (q (w 0x3c386883501aa 0x3563d380130012 0xa0e2d48e2b14cd 0x79c41a80d51056) (w 0x66a06ac24d03d6 0x3c4c3419b890e 0x207a180c1eb03ce 0x106c20b43758c32)) (q (w 0x1c6e30b8838882f 0x158a411c82303ba 0xf24554498788fa 0x7a41818d3a957b) (w 0x186c406870d03ca 0x3c00480130e22 0x2b162e8857c9587 0x1e9c06a86191585))) (q (q (w 0x82c1db858c81ab 0xede22383d88417 0x1e9e0f581e513c5 0xec61d88a3916fd) (w 0x17d24e2c35f1389 0x132c427880d060a 0x15541968835083e 0x257c1bd896514ca)) (q (w 0x1dcc3bb86f10eb6 0x1d3c2ff89130ef2 0xd7c4178815138a 0x168c23585dd1012) (w 0x278e7218d62938b 0x278c14c83b11389 0xec62d1835f0bba 0x27162bc87a70bb1)))) (q (q (q (w 0x7ac0f285c90af9 0x20bc40a8da09473 0x358c2ff829b083e 0xc441f4846b0cb2) (w 0x169c312875f0e9e 0x3c0098009113e 0x18ec5a189949587 0x20bc40a8a7109da)) (q (w 0x1d7c3a784cb111a 0x1bc41bf82990536 0x59231dc6250ec6 0x39040af8a719bc6) (w 0x20341678d7f01ae 0x1b7c3848d99117a 0x794007800903d2 0xcb406a882f102a))) (q (q (w 0x17fc1c88a38959b 0x110e23584430876 0xeb42ed8aa91545 0x13bc2738417123e) (w 0x202431d8443159a 0x1c043a7837f0532 0x1d7c26586f10d4a 0xfa418887630ec2)) (q (w 0x4c2d3888d0c4a 0x20bc40a800f0012 0xbfc386444388d6 0xec439b815115ca) (w 0x1fa400780090026 0x149c39587490a5a 0x4c0048443106a 0x16c438643b1801e)))))))) (q (q (q (q (q (q (w 0x2400985970c77 0x247e0f581e7001e 0x3c00480130c75 0x18ec5578a7c8c77) (w 0x20d412683b1123e 0x176c330424d8886 0x177c3a443b1923e 0x1554396892b0762)) (q (w 0x3c0048013049a 0x936221883508d6 0xd8c39b8b7d0fd1 0x240f4801306be) (w 0xec61aa81e7001e 0x16a41804443849a 0x2b0c1ee882b0886 0x1caa180cdd9049a))) (q (q (w 0x4c00483010762 0x2712126c24d001e 0xc060f581e50492 0x2d621b2c3650cb9) (w 0x2462221cabd08aa 0x177428f8be909be 0x93440d84430e92 0x12fc00780090026)) (q (w 0x121c126881b0786 0x4c00481dd0e56 0x13fc48c4443801e 0x206c68184430826) (w 0x227c0ee872b049a 0x110e00780130012 0xef62c483bd0b0d 0x2444f844306e9)))) (q (q (q (w 0x227c38d800f0026 0x110e00780130012 0x16d44ff8621103d 0x93440d81eb03ca) (w 0xc1438645898886 0x240098a9f0c77 0x110c126881b001e 0x12aa126c589101a)) (q (w 0x142c32744438a12 0xf642098b170ba2 0x5642a0853f02aa 0x2474007801301aa) (w 0x10a40d2856a8827 0xc042db870c8853 0xc0600780090026 0x1b241a881a51859))) (q (q (w 0x351c2b786e50d9a 0xd46283866505f6 0x199436682c30e3d 0xc043328d268b13) (w 0xc2a327c24d104e 0x9242c4864f06a2 0x303406a815904a6 0x92612688270602)) (q (w 0x241248895103d 0x303431d800f0026 0x3c00480130602 0xb1a124c24d104e) (w 0xcb416781130a0e 0x209c0f281e91676 0x168406a8159049a 0x4c0048249113e))))) (q (q (q (q (w 0x11dc2b04253801e 0x24741ce8ab90826 0x35fc08985071b6a 0x240f48013059e) (w 0xec444642c783ca 0x2444f81dd0e56 0xc06196800f0026 0x223417b835f0e6d)) (q (w 0xb1a1a8c113059a 0xa743c188090602 0x209c2c085a104a6 0x5640ee872b049a) (w 0x3c06a8249113e 0x712129c0090026 0xbdc38787370b4e 0x1cac0f581e70382))) (q (q (w 0x24124889f03ba 0xb34404800f0026 0x5640f281e90226 0xb1e004801301aa) (w 0x24ac3ad8cb3180d 0xec41bd86e70dd6 0x1cac0f382c70336 0x24124889f03ba)) (q (w 0x1662163c00f0026 0x24742b78ab9079e 0xcb416781131b6a 0x564129882b058e) (w 0x79c0f281e901aa 0x1cac126882703d6 0x24124889f03ba 0xdea0f5c00f0026)))) (q (q (q (w 0xd7c08e867b04d6 0x59439b803d00c6 0x202437886a505ee 0x169c4b28a7f0ec6) (w 0x20bc40a89190e1e 0x92444f81dd0e56 0x141c00780130012 0x35c089824d104e)) (q (w 0x7940f485f5059e 0x5c06a8159056a 0x5e0048013001e 0x240ee819b0e55) (w 0x20241a8800f0026 0x190c16387490b42 0x3540ac8017065a 0x227c0f281e903d6))) (q (q (w 0x24009800f0492 0x44e27c8564802f 0x92444f80170e35 0x5e00780130012) (w 0x227a0cdc29d0701 0x4c004824906ea 0x14245b941e9801e 0x93441381e903d7)) (q (w 0x92444f8823002e 0x5e00780130012 0x1dba0f4c03f02c1 0x92444f80170c36) (w 0x5e0098009001e 0x19da124c47f13bd 0x5c4d1424d82a2 0x9ae30e871084a7)))))) (q (q (q (q (q (w 0x5c1c6838b0985 0x9ae1358724858f 0x27fc0e0822b07f1 0x168473c870d0e92) (w 0xe3c31289650b3e 0x102c1c583890822 0x2f2a115c017080e 0x356438643018672)) (q (w 0xdd628f89a286a3 0xb621d8c35f1251 0x5c1ba44138dae 0x1d242d8859486eb) (w 0xe3c33085df0bb6 0x104a23fc0170716 0x11fc3b984c30232 0x1cdc1af870d06ea))) (q (q (w 0x5c1c6838b06a2 0x227c11589c086a3 0x1c5c6b5422b86a2 0x131c28f85410cc2) (w 0xb6408c81230fe6 0x1b74495895f06fe 0x1d8c3ac87610de2 0xe2c208835f0456)) (q (w 0x5c1c684070816 0x1d242ed8d8c8457 0xe2c1c785df0cc2 0x1684700447f802e) (w 0x1dcc3ad89650c4a 0x5c1c5870d08fe 0x1fcc0a882c688ff 0x227c1ba847f06c6)))) (q (q (q (w 0x8ae115873706a2 0x18643888db51375 0x37c2163c0170712 0xce419f876f01fe) (w 0xc2460681790e4a 0x1e0c386807f03b6 0x1b9c1bd837f053a 0x101c2058411172a)) (q (w 0x1cdc1638817002e 0x130c09f81450a96 0x8ac52d838d0716 0x5c208840b080e) (w 0x130a129c2530a3e 0x296c1298363125e 0x102c1c584110456 0x12b400b838d080e))) (q (q (w 0x374073867a8457 0x165414685f081bb 0x1bcc1de42538b32 0x16bc5eb42c78e12) (w 0xdd62da887c86a3 0x1a2a1dec61f0e49 0x20c242447f823e 0xe242dc83f307f2)) (q (w 0x102c2088e790716 0x15be3868017080e 0x15bc1decd370779 0x15be00b838d0712) (w 0x8ac2b787f904d5 0x5c20584070822 0x227c0ee89ba8adf 0x185c1ba88168b13))))) (w 0x104473c8389071e 0x18e400b84070816 0xbbf 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,163),(14,153933305790469),(17,761165517469425716),(21,66800826099900788803485832),(22,8707881124070914588813),(29,2535541387120651961329219939827737),(40,1035941177416278159),(52,139102516093015),(58,6789217058628868120709),(67,548888),(68,7379454324941129851014),(69,9335092931777203462169),(70,954862087519273109),(72,47193029724323313617874886896212115460),(76,423386198627786759),(77,16979255381),(84,136904701190297),(85,1139537711398584407),(86,1121523314164293729),(95,945889561695021247652740915262),(96,138555109081141),(99,7342691439533838475398),(102,1153060607929073883),(105,619038331847659695132846284983),(106,1335320),(110,14942245541958624911366),(113,756690509506453525),(117,810733705034899477),(118,101717107744820),(126,55616823417928518548504709),(137,9445746397715938058400),(138,99517144965267),(139,9335052420825128099997),(150,1396163717401862163),(152,62870046294216368882516103),(153,53332488470545),(157,76472417308913291784069273),(171,7895918115861831000198),(173,1400633229484130312),(174,727993369899632172668559736852),(179,109962438058089),(181,1139537711398125655),(182,1076480171736342663),(183,1265568126448885833),(184,959381083329470617),(193,120960977641668),(194,136901614051380),(195,7647018130941633363885791708913672),(198,139102919499972),(200,436896997979906079),(202,29319845686868234897358860),(205,21475328017),(206,1139528367697461300),(207,12215189567),(208,1540284404713578521),(209,62870636581021727692275848),(212,1035950524204638342),(214,67103500276667713489936531),(215,1022421581367271574),(217,210013633830943),(221,9335169523762027266236),(222,7822320286348798533641),(223,1117003217701371920),(224,8523413693780588830886),(225,3468379728163981434902),(226,66527433293879),(227,3468379729265103708185),(238,9334710100518767632471),(239,999917328870596761),(240,421967749342159459622661945971799740268548),(241,1121500773102297223),(244,10330352335408188260359),(245,1013428127954018461),(247,3579091736498750930966),(248,7181353014),(251,14905446644798758191148),(257,810742502202318980),(261,108202919607636518232317959),(262,32038674285319895036256262),(263,1324114368627269638),(273,819750800968704134),(274,1035923583082487942),(275,1035927981732978822),(277,118207298977924),(278,9335065931074389057742),(289,222122824515637),(290,307041168527758110209454997532),(292,68010194889099754821902481),(294,4503227301542266204636248473313425),(296,1040433780048076967),(297,1044962122311254214),(298,120960574529669),(299,102266259734690),(301,1441321209106374676),(305,9445872477612233072813),(307,1040449724912951443),(309,1135023664128901252),(310,100617462030484),(312,959367887847760019),(316,8560221605838170685575),(319,10551960975468025602070),(321,1121523315976290470),(322,860289795288826018),(325,67102172214685994126139542),(327,122060220211335),(331,495447640218394641),(338,1135034664614199460),(345,837769598330101906),(351,1012738319093439244299231444996),(355,487302628465918862921213945587381563883586),(362,279253416688271382),(363,1396149973036703791),(365,819741999438700567),(367,1116979577060253751),(380,67102098400679855119319182),(384,562984041973194774),(392,66526963793993),(394,1396149423549374502),(397,227054990057503),(399,1013428127752904905),(401,9150485859658302169097),(403,124258908332187),(404,210014103650335),(405,106393331326370856791932980),(419,1139514621251829917),(420,7859141737249454235781),(421,126457259958377),(424,616563963369035775440288284806),(429,21475287087),(434,210014103363639),(435,210013029621791),(439,5132066190361109084968544783016086),(441,9335047913926496256052),(442,9298280533715335061700),(443,5132036479801457706109681142038680),(446,544992735355396121),(449,56630687752223),(450,10330568541177865740313),(451,262474421489161483201370275844),(452,887298196832829572),(453,896305396087570564),(454,950348591616016516),(455,124804368744580),(459,2793793),(460,31435023117833409453539336),(469,954875284611965060),(472,3691380758),(474,959367887847833733),(475,1035942826683719814),(477,12618036868861837647879),(478,557137400726830899466477797429),(479,1819630178432155703),(480,12027736550504854511622),(482,193520556679197),(491,963883583378350214),(492,1035941177416278150),(493,1035945575865442438),(495,31133049917337438513209366),(500,66526963810377),(503,71939646596776408280129687),(507,7859249834636969582728),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(519,16912810037),(520,986377388634980484),(521,231451358846998),(523,12101532537847171063878),(528,1860043827621584969),(531,77380587498728999716487330),(532,5192923324204900888526354222653589),(536,7416419879479216906373),(540,626467786062406228929219469465),(541,12101532538946816909380),(542,2251609936497483573855380341899308),(543,981897982156111924),(544,9150490364358582894712),(545,1013427027301343380),(546,1724939137671037008),(557,71939277553794800009076881),(560,118210788761747),(575,1764747918831550886079651322576900),(585,108313439338637),(587,21475344431),(599,1002816059322052934992117514246),(604,53332152868886),(617,981901280825409620),(619,554661822473859659052858130574),(620,959367338091946117),(624,123314344747336099095494722),(625,123323420671528301392281666),(638,9445746396066401747101),(652,1135030266232471708),(654,23690420328),(673,138555176722585),(691,1040455772629491847),(695,657599221734113333),(696,1720511412533395518),(698,8744644003431160627348),(705,1130507972356915350),(708,1116972980930379863),(709,8523395679379461947524),(713,5838921759),(736,8560329705973257527431),(737,1044949476249731207),(738,13208620918393929523270),(739,7261558255355645797758816974585919),(742,37782953658532082238308398),(743,1639378441399410732),(746,8744680027829260558468),(747,626464157218677831915835392145),(748,138554371571884),(751,657599221734547528),(754,210013633912911),(758,16040902862),(759,16040902830),(760,16040706222),(761,2515281262251981731506388558430236),(769,626465669888815059372287918226),(771,13577272056596035665965),(794,1017933926738911410),(795,138555311210682),(808,12101532526851584565256),(817,4058752127208505458726),(823,1491011),(824,116560446799925),(825,463924093772029977),(826,1787965337157812228),(827,4503148070054836992469201363058833),(828,1769972931565568044),(829,1823994134176776196),(830,1842008532686258180),(831,7748447747163028619411),(832,980554900497293909559706402845),(833,25636298783),(834,1044959372659425413),(835,3547445),(836,9445746396616157946057),(837,21763099804354644795244548),(838,3252489),(839,138552693194805),(840,3318029),(841,11275468849),(842,3252501),(843,193520556793885),(844,270242367599198216),(847,1002816059063739968965534875654),(849,3514649),(850,3547417),(851,3350811),(852,138550679355445),(853,3514653),(854,3547421),(855,8560307160485383684229),(856,3547423),(857,6641530511650326749316),(859,3252519),(861,3350823),(862,436899746759016496),(863,14499618272979467206722),(864,1783483730447679532),(865,1819630178432114717),(866,1819512527466643500),(867,1842030525603495980),(868,633901772974222061043531022488),(869,62870636653085369849487502),(870,9445872513349314060436),(872,120960574455941),(873,117661971955765),(874,76170886942901916948562052),(876,9187523507528045396020),(878,3547447),(879,14942340130748496445506),(881,100617461899397),(882,9445872504552885543125),(886,574467956740151986292958314630),(888,3547457),(890,6715317457704702353462),(891,3318087),(892,3318109),(894,3800421132487144710161),(895,3481929),(896,3514697),(898,65894242622850078675615876),(899,1040449724912705683),(900,14610298737421724516418),(901,70125815064415409186078873),(902,92368775725188),(904,954843394345042004),(905,122060220833990),(906,1261048031395127301),(908,1139532216055480348),(910,981899631222128785),(911,9445872513349314060476),(912,136905171460294),(913,70125593703468927250251848),(914,1134987379439861884),(917,963850593599782998),(922,136904768397465),(923,819735405523927094),(925,3383655),(926,3449191),(927,1121523314298577031),(930,7464233776522854857858349510787138),(932,1035908187637710950),(935,3481969),(936,126457260343401),(938,900812294114713609),(939,684627416702812184),(941,3449209),(942,1139534415078768788),(946,136904768413849),(947,1008886589873487968),(948,3416445),(949,3416373),(950,3137905),(951,810728206269186100),(958,828762948898177174),(959,6789163015433339699345),(960,4848070369274782622717381442863238),(965,16040706225),(966,4422080338314117699579800034803847),(972,3800466180030908203081),(973,59847953106111429574983815),(978,1139534415213011092),(979,15570935971),(983,824258248953725061),(984,1062973771169046661),(991,1585320400853270605),(995,1153060607123661005),(996,12618473758708697120855),(1000,9297920205609078169724),(1001,53174799168548895017744276937077080070),(1007,69521167673658756234920070),(1008,76167972019532010070442038),(1011,5838725145),(1015,115460348701911729183047790),(1016,15053034108739421585474),(1020,9335034403677772824780),(1023,71939646596776408078729384),(1024,9445872504003129614537),(1027,1035946125218201747),(1029,16711590057),(1031,1071983719068778662),(1033,138548934582325),(1035,1117012568181407864),(1036,7140200494150643912599393639260189),(1038,1153060607123431581),(1040,8560289167529297346724),(1042,2941237),(1044,8560307180278673342613),(1046,188031454339094),(1048,8707908162161353261224),(1049,463924093772029974),(1051,7859258844035449143429),(1056,1585320400316342301),(1063,6490633543660572011995913402097710),(1068,105009870782556),(1075,9298203972522273767557),(1078,990910129817165977),(1079,3800421132488084480022),(1086,1135034664614461636),(1090,210560637919254),(1092,1035926878462746676),(1094,66527433310268),(1096,959359089875525766),(1098,810728206269186133),(1099,64381978300462753186365464),(1100,126455917699124),(1101,8486484173537817460935),(1103,1116972980930379896),(1105,12618036865012607426579),(1111,123323420585954960468361245),(1118,1819512527667970077),(1124,105015844151461),(1129,27716804702),(1133,1139514621721690274),(1137,127254679916888010556358663),(1139,9445746393866841620625),(1141,175925887426591),(1142,792313664997628419433094897693),(1143,1002816059838593314594610159639),(1144,194065480204308),(1145,855785096552554646),(1146,117659019255903),(1147,210013230915615),(1148,116560313163828),(1149,3468379737509561810964),(1150,3468379737509561810952),(1151,7140200494150643926110192521371677),(1152,3383639),(1153,76473265944715673285705885),(1154,3383607),(1155,3579051193653321211912),(1156,154485544902678),(1157,279253415144636436),(1158,382836208453279769),(1159,1071984270166614182),(1160,1261055728110739476),(1161,25636429886),(1162,9334863232799689334808),(1163,98966516506685),(1164,120960709206217),(1165,423386195406536724),(1166,1153060607929049303),(1168,77380587498732848208527522),(1169,1126024165952250003),(1170,1612345848116207689),(1171,62569327548896197049720968),(1173,3383679),(1174,6936791021115222950025),(1175,689133764974657566),(1176,122060489285782),(1177,224857241894961),(1178,1013428127148482695),(1179,959382182841196677),(1180,4848070369274782622717380973084806),(1181,8301863582922177691784),(1182,3416349),(1183,756688860037677108),(1184,990909030104211609),(1185,1121506821422514309),(1186,14228553849),(1187,3800466178931396517910),(1188,1589821251701121029),(1189,56631359160400),(1190,129672347174268019105546306),(1191,12101528030949210136644),(1192,3416405),(1193,756683907134595081),(1194,1044952225498603718),(1195,1062973770363863209),(1196,3800466180031243804745),(1197,9334957825989352431752),(1198,8560329705974398525606),(1199,3514721),(1200,76169374120719644240347284),(1201,176478126587984),(1202,25233924169),(1203,1724931989905834064),(1204,468430992404103206),(1205,4026982422),(1206,846815369845845438140689137751),(1207,1139527817807634633),(1208,101715094208564),(1209,999917328266420359),(1210,25636356151),(1211,21542789214),(1212,9334908288592877338778),(1213,32989040074774),(1214,3691380774),(1215,126455917781094),(1216,55617266225352479594938429),(1217,959379434061930644),(1218,1040455223410417811),(1219,8302034753246612160657),(1220,1012731970867714610003559235590),(1221,120960574963917),(1222,136902688047273),(1223,1153060608666992819),(1224,423386195406520339),(1225,226505905651792),(1226,262470492037476332793191841836),(1227,1540282755445891091),(1228,8302016735000147902669),(1229,959367336615452819),(1230,120960709206164),(1231,117111747141780),(1232,8560248618089079537797),(1233,8191322731717166416004),(1234,1139527817807241364),(1235,210013231177783),(1236,756693258352181276),(1237,53332622688273),(1238,65894242622850079749456006),(1239,1017930627264356516),(1240,1044947826982305928),(1241,65894390187793823386845316),(1242,833258850064728118),(1243,968389382095683719),(1244,990909029164490899),(1246,8302034753246343700625),(1247,5838864415),(1249,1153058409375244457),(1251,7859263343234412232836),(1252,120960574455955),(1253,8301741982433502462088),(1254,950360688727212182),(1255,9335052421375286984858),(1256,154487894016080),(1257,21542789182),(1258,1040445326731427912),(1259,1139528367697477686),(1260,554659404659050867546205044872),(1261,122060220833942),(1262,123159530176565),(1264,1139534965237235890),(1265,4058752123908561289264),(1266,3449175),(1267,117112082866324),(1268,138555311251631),(1269,1261048029516038161),(1270,1121498015665127448),(1271,138548666081304),(1272,9482765988852080984242),(1273,20804198438),(1274,53329870970909),(1275,1819512529882685493),(1276,1121499673590669476),(1277,900819989153259574),(1278,270242367599198228),(1279,1044959372659728548),(1280,118211795779732),(1281,3579082725447514095624),(1282,1071984270166646959),(1283,8560329698826633158809),(1284,139102516387987),(1285,56631157776457),(1286,21475229727),(1287,227055460081734),(1288,3449161),(1289,36558131129543863999969552932295352328),(1290,3837359667077876072456),(1291,3137847),(1292,226505905651785),(1293,900818889641631796),(1294,9187518998432269648040),(1295,76171071437359852419358856),(1296,1013429776953188487),(1297,8486403092796035375156),(1298,222122824515644),(1299,626472924070980610593578713256),(1300,1860034478551121945),(1301,1121523315976470692),(1302,828762948898160788),(1303,188022998622278),(1304,3514711),(1305,116558433525784),(1306,25636429918),(1307,4058752122259763609648),(1309,1139538264241840329),(1310,136903426236500),(1311,1139531116677685405),(1312,21475287088),(1313,1139532216055480488),(1314,1044959372391325892),(1315,1139534964968611987),(1316,328796859336409105),(1317,23690199102),(1318,7933045816475016364094),(1319,53331683164191),(1320,6510215199),(1321,9297875169613139968124),(1322,1589827299619561545),(1323,2810167),(1324,193520556802135),(1326,23689936956),(1327,1139533859148005463),(1328,8376897640729629046573412863066116),(1329,436900847075967036),(1330,193520556802121),(1331,136904701427878),(1332,3210048754887929675798),(1333,1013428127752904902),(1334,1121499673590669445),(1335,193520556818449),(1336,983009018693486864887382728724),(1337,968389381894381703),(1338,123709756727494),(1339,153941761531924),(1340,1121500773102297238),(1341,990909029164556421),(1342,127558852591779),(1343,544992731194376212),(1344,1121496924677243028),(1345,12101532540045925859396),(1346,3023201),(1347,13023869734385554604100),(1348,75566055071195379098968221),(1349,138555177107680),(1350,1044959373129588869),(1351,7859209291242790887558),(1352,828761849185280148),(1353,118210789040275),(1354,27716411430),(1355,9150553435095270719608),(1356,126455917625429),(1357,180871340654600),(1358,1139528365549494324),(1359,16711753912),(1360,1139538264241578148),(1362,1396146123605008409),(1363,109960827248721),(1365,7010591510957722427527),(1366,136904768413877),(1367,16040648878),(1368,391851654179397652),(1369,495449291163623449),(1370,3449113),(1371,328795759824764945),(1372,119861063303365),(1373,279249566853939220),(1375,66527433646174),(1376,6789217068524942598277),(1378,1139534964297597092),(1379,16711999672),(1380,9334881263145278742681),(1381,4464580488032411901977),(1386,138552693194873),(1387,16913170553),(1388,126458065182804),(1389,1044962122310688903),(1390,959382182505652377),(1391,1022420481855627428),(1392,1022418282630906004),(1393,968391031027835033),(1395,66498779337645340180627590),(1396,1135011021691650204),(1398,1076461478293684399),(1399,828762948898250902),(1400,176478999003198),(1401,8560329696077853819015),(1403,210560637960240),(1404,175925887369247),(1406,959382179284066437),(1407,47832782733343),(1409,138004548583588),(1410,136902688039081),(1413,14094443002827449352254),(1414,12101532540045925842952),(1415,14647012062339038109700),(1416,210013231210558),(1417,15053020599039849799746),(1418,64079746868077093224218708),(1419,138003139313814),(1420,3023129),(1421,968373436358566035),(1422,53332622934078),(1423,53332421550142),(1424,1396149973036507155),(1425,990909030104211613),(1426,193520556793941),(1427,64381941429492603098791988),(1428,1139527817807437981),(1429,1720435537305067551),(1430,8228180212511533465736),(1431,7674777890300112208007),(1432,990909030104211589),(1433,9150589481488032718968),(1434,74961333861926786544353400),(1435,7932928713543084351635),(1436,24763662384),(1438,1657454962383061072),(1439,193520556744781),(1442,1396149973036556313),(1443,175930249560109),(1444,10331167590307451838486),(1445,1585326998728441905),(1446,968389382095757447),(1447,968387732626989206),(1448,9150553421901131186296),(1449,210013029539887),(1452,1040453574143418569),(1453,1139542110049312935),(1454,9298127387684947132540),(1455,13209454081026391023695),(1456,9335065929424987136153),(1458,168797668150216573936684183442075429158916),(1459,77380587498732848476881044),(1462,8781695141208057897161),(1463,990910129817288852),(1464,21475860539),(1466,108312969494662),(1467,76170185763930494244798588),(1468,64987400661665223802036359),(1470,7932955736241568268447),(1471,210013231112254),(1472,76170591758968490734878868),(1473,1819512527802261548),(1474,981902380337037398),(1475,29059162171),(1476,21542715454),(1477,74961592138865116760277112),(1478,968389382095954055),(1479,25703202876),(1480,999917329072046230),(1481,6308741180),(1482,27716730935),(1483,194071185047614),(1484,60479448268848),(1485,9335169515514481582200),(1486,959366236768223379),(1487,6308741168),(1488,227053312335894),(1489,886432171444096440866301599782),(1490,122060219670551),(1491,140754199961781),(1492,20804198422),(1493,6510051359),(1494,238048428613670),(1495,14942340134597927993410),(1496,14610298741271156064322),(1497,1819630178432172085),(1498,27716862014),(1500,1008921229187940551),(1502,1585335794821480477),(1505,3579091732646768836616),(1506,70126220933327874010955926),(1507,1040449725516660871),(1508,959366236432547868),(1509,34088887443478),(1510,96717976576180674074034180),(1511,968391031363379333),(1512,968389382498754719),(1513,8560221605838304977032),(1514,626461136084909589234153734276),(1515,70126220951332925597876358),(1516,1044949476249747589),(1518,959382182505652371),(1521,6912720944),(1522,138555311235258),(1524,60479649857628),(1525,981897982156128310),(1526,53198639737299335484866695),(1527,60479649480735),(1528,7895918079571503816727),(1529,8818588612860923199624),(1531,170427993546777),(1533,7859069666459330330756),(1534,990910129816969369),(1535,7674638256168252850309),(1536,9150566960191495512184),(1537,1135026966690889852),(1538,16644374581),(1540,828762947890700311),(1541,9445872497402972487837),(1542,139104932864184),(1543,756692158841544836),(1546,127007888842916),(1547,25637412919),(1548,56631359045663),(1550,1139532216055169052),(1552,436900847076171798),(1555,896308694622478468),(1556,63778253305456582278062212),(1557,69521167673658758919274630),(1558,1153045214430617760),(1559,6789122482486937452679),(1560,828749752879423623),(1561,210013633912863),(1564,828750302635262087),(1565,123314344747336098826960923),(1567,9187550532977523703905),(1569,70126036420842894237401220),(1570,227055460081686),(1571,136905037242564),(1572,824251101457080452),(1573,118211795796118),(1574,120960574890132),(1575,959366237707739270),(1576,990909030104375444),(1577,69520245219352135872135336),(1578,57430765657770610532720772),(1579,136905171460193),(1580,120960574963781),(1581,120960709206212),(1582,120960574963913),(1584,1035925232349929606),(1586,495453140528119846),(1587,968391031162069127),(1588,563003285842878486),(1590,1540278906014588953),(1591,137454457340082),(1592,120960574963845),(1593,122060489285767),(1594,7268863942938726662278),(1595,10330568523584068886553),(1596,175925551824927),(1597,12544222866020157857817),(1598,17181909193),(1599,210014103625815),(1600,8560239617486827618436),(1601,136904700715105),(1602,202317388120111),(1603,9335169515514951745656),(1604,3837251568588969639953),(1605,436899747228540950),(1606,436899747228737567),(1608,990909029500035205),(1609,1139538264241578153),(1611,950360688592978068),(1612,129757943062724),(1613,130857387614409),(1615,846776247090618516),(1616,140754199945369),(1617,170430141227033),(1618,8744801638765309755528),(1619,5838962719),(1620,77682228675858689999601820),(1621,7416419872881677353108),(1623,8560329699926145007752),(1626,29058588694),(1628,136902687924377),(1629,28991873086),(1631,118211594543254),(1632,828762947891413139),(1633,140754200355017),(1634,21475328055),(1635,117112082899092),(1636,227055661408278),(1637,1035947774888738918),(1638,25636487223),(1639,24092983351),(1640,17181909223),(1641,25636429879),(1642,1013427027905642644),(1643,122060220809351),(1644,999917328669024391),(1645,999917328669073543),(1646,21542658079),(1647,122060220833927),(1649,1139534415213011145),(1650,8560329705974935371911),(1652,8523395679382683246727),(1653,1044962122311327879),(1654,70126036420845093461983364),(1655,118211594215559),(1656,1044962121438535813),(1657,59848063818106017361830023),(1659,136904768413865),(1661,16711614633),(1662,16711491737),(1663,118211795820692),(1665,1139528917520589001),(1666,1139538264241643693),(1667,8302016732800721682577),(1668,1139528917520195737),(1670,1153060607593439420),(1671,24093073512),(1672,117111478493331),(1673,170434436251703),(1674,1044952225699930276),(1675,138003609215111),(1676,193528073035870),(1677,990909029500231833),(1678,127006747730084),(1679,117111478452371),(1680,1657385142991790097),(1681,138554371571901),(1683,17181909161),(1684,136904701313193),(1685,495449291633590334),(1686,2695489),(1687,7416419867933875028103),(1688,1914090322020401200),(1689,119860593524904),(1690,950363987329343638),(1691,1139534415078768836),(1693,7859141737249454194841),(1695,9335097460669155811461),(1696,136904701305001),(1698,9335178538108174434461),(1699,139104932921569),(1701,53332152868889),(1703,21475328031),(1706,1022438075987951764),(1707,193520556818509),(1708,16711606441),(1709,30830043577577798159613956),(1711,9298059812248247607377),(1712,111230362923533864471896144),(1713,13577299091390355546160),(1714,1720435537305329726),(1715,6789163015433339715719),(1717,1008926177124515936),(1718,828762948898046100),(1719,122060220588179),(1721,23019184222),(1722,13577299091389214728261),(1723,999917329071923353),(1724,549710364806472495737670254724),(1726,227054990057497),(1728,8560329705974398263431),(1729,119687567288493311217205314),(1731,990909029500002437),(1733,8117526774614708363397),(1735,222108462866476),(1736,1860039978256883737),(1737,1071984270166999175),(1738,828750302635253896),(1740,1819512527668027438),(1741,7382482992),(1742,7859141725702904152197),(1744,32040113316021723254480940),(1746,92369446740029),(1750,8560307180278673342596),(1751,127006747828393),(1752,53199193144132843315757192),(1753,9150301217023463555192),(1754,1139534415213011140),(1755,1139534415213011077),(1759,623989487689469876103349305497),(1760,1842030525804879918),(1761,56631359160412),(1762,8560226109437932413073),(1764,140754199961753),(1766,27716804670),(1767,24764014654),(1768,33249297426093726723719216),(1769,103366375415977),(1770,860288145685758111),(1771,7859159753297432559769),(1772,56631359103049),(1773,495447640218460182),(1774,51681207705622),(1775,51682885427225),(1776,56629010071600),(1778,2150098843603716468584700197396484),(1779,25636487227),(1780,59848285192545700758487175),(1783,15089828501747556081668),(1787,77380587633858429484122274),(1788,47832447000596),(1789,136901345747097),(1791,9150598490336890331256),(1793,6641507992001781465140),(1795,1139527816062607517),(1796,76471347316702669704560802),(1797,8264965591174996852832),(1798,15089819494548301324294),(1802,3023169),(1803,8523224517304988532871),(1806,5132024102214232180264296217116804),(1807,10330505457795518857223),(1810,8301863596116719902868),(1812,9150409306713055330424),(1814,9150287705672744869909),(1815,495453140125728785),(1821,436899747228540953),(1823,463924093772226582),(1828,70126184003803232857030790),(1829,129755862343813),(1831,5132024102214232180264296217116819),(1833,140754199961769),(1836,13577299091390355341329),(1837,21475344401),(1842,210013633888287),(1844,4058770142156972343376),(1846,72241841050081336164081814),(1848,1044959371854258309),(1849,8560329705973257265287),(1850,127007083274373),(1851,1044962122310992038),(1854,810742502202318983),(1856,1153060609606656157),(1857,170980971102270),(1858,13577272064843648065584),(1859,202864056565808),(1862,139104932913377),(1863,1139523419156750481),(1864,436900846270644272),(1868,139104932864201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2600980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d615389f1174d 0x2444352873914b1 0x1d5c6b585f50e6e 0x2b7469b80d709be) (w 0x1fe440b84a70946 0xe3c2ef872503ba 0x8ac5c2838d0712 0x5c203840b0822)) (q (w 0x34a20eec56f0ede 0xe3c43e456f860a 0x16dc00b84070712 0x30346ec8d6a8bbf) (w 0x15bc3a483050bbe 0x102c1158b8503ba 0x1c3400b8411080e 0x17d62d482528bbf))) (q (q (w 0x2aa31dc5df1129 0xe241de46438152 0x177c3b78017071a 0x1d221dec63b0e22) (w 0xe2c1c78dd90bea 0xef46b5822b170a 0x5c20884070816 0x8ac5c2858903ba)) (q (w 0x5c208840b080e 0xef629f8cd683bb 0x52203c53b19ad 0x15b41e7861509b6) (w 0x2e7424583268823 0x17d630e88e88b13 0x193e45f863b8136 0x1b5e37886a50fa5)))) (q (q (q (w 0x1f0a379ca4510f9 0x414253470f8c2e 0x1bc03c872a8e2f 0x4c603681308e37) (w 0x12ac39bc5730c59 0x1bbc39c88188eaf 0x38fc0af86a30d4a 0x1fa627685568f07)) (q (w 0x16d41ce8c8118b9 0x29ea3f9cc4d0062 0xe746404035806a 0x2ec22680b0902b) (w 0x205640a89e6889b 0x7ba40cc5451261 0x13120f7c52508be 0x113c55c481b965a))) (q (q (w 0x121c2c584c3099e 0x165422a84be903f 0x114422a84c49047 0x17c0218162905f) (w 0x22567398bd68087 0x247e28885010015 0x2f72494c3cf14d5 0x7240d649bb8916)) (q (w 0x270629d8930835b 0x2ae24e2c56d1455 0xe7c38b49df8a8a 0x28ae28084a493e3) (w 0x1292221c1010885 0x271a51cc48b01f6 0x30e40bc84a50052 0x271e0eb85090886))))) (q (q (q (q (w 0x27424984330afd 0x10ce30b886a813b 0x2552249c4ad153a 0x5243f649558b6a) (w 0x12162248484948b 0x147c2968a4513b5 0x1dbc42a835f1a56 0x176c42f8d8119ee)) (q (w 0x315c2b68cf10156 0x168c41d886910c6 0x29162cf846b0b4e 0x26ce4d983c30015) (w 0x7043b78a4704a1 0x15b473a8d811926 0x7062cf883b1112 0x112c02980d10dd9))) (q (q (w 0x299c129882f1046 0x9461e48c570ada 0x1bb6434859f101a 0x17f669585fd1731) (w 0x13ac01b808f0329 0x1f3404680eb02f6 0x11744d98a3f139e 0x7ec1fe85d10c92)) (q (w 0x8ac1d0807d1c96 0x12fc2608cd70292 0x23642e819d101a 0xe840fd89b31041) (w 0x1234247838d1476 0x1fb404689730c1e 0xd7c2fe851f0a5a 0x20ec4b88b0510aa)))) (q (q (q (w 0x199443086ed1132 0x704434862d0c4e 0x2362cf880d033a 0x133c2248423087d) (w 0x133c2178ca8811f 0x128c62380f90ab2 0x2ae20bdc4871402 0x32465f8c6f09aa)) (q (w 0x208a0cac487018a 0x133c40f843f097a 0x5ec1d18195094a 0x121c3138d810ede) (w 0x5ee678856d101a 0x37820cac3a319a9 0x11dc21f41c186be 0x25c467d46ed88fa))) (q (q (w 0x20ea4e7c6231076 0x6145634a478b6e 0x50c09c876e830b 0x296e21183fc94b3) (w 0xb1e59f8b5f058d 0x2c7c1638bb50e59 0x218c44c8ccf06be 0x23404d886510ae)) (q (w 0x216c41d8b0510aa 0x16ec128886b092a 0x12540ce880d1076 0x20ea046c86b10b6) (w 0x218433286270b76 0x23642d886b011a 0x276c2a289b30985 0x1b9a0cec4871a06)))))) (q (q (q (q (q (w 0x1b745a24251972a 0xd7c595877914d7 0xdcc638876e94f7 0x6745a68bd10292) (w 0xfe20cec487101a 0x20c1ce818d1366 0x2e543738e5b0f0e 0xd7c0ce87ed0a5a)) (q (w 0x20346818d4710c2 0x21542dd885d10d6 0x216c046883b160a 0x20ec2dd86d8833b) (w 0x19cc3d546d990b6 0x1eaa551c62312e2 0x218444c8ab30872 0x67442f86430db2))) (q (q (w 0x20ec58285bb10aa 0x21ac42d808d10ba 0x37645638862811b 0x2a8c431419d811a) (w 0x20ec17f864310aa 0x1ce20cec86b033a 0x1f3414c805f0dae 0x144c1d8839914ca)) (q (w 0x544638885509be 0x4640a483ad0716 0x335c4ed84bf0fda 0x2034695851f0a5a) (w 0x121c435886510ae 0x234235819d10be 0xec467e87aa8763 0x2342d185811132)))) (q (q (q (w 0x54455587de8c87 0xd8c42a87ed05fe 0x121c321835506be 0x67442f808d07ba) (w 0x184c3ef46438b02 0xbfc0a88aab05de 0xd7c1b188550fda 0x16040ce885f06aa)) (q (w 0xdba36bc08d07ba 0xdbe3f6886b101a 0x1dcc3528a710825 0x82c706865d0ef2) (w 0x13842d18855199e 0x34ac2738bb10a56 0x219442b846b0bba 0x139c0a8836e89cf))) (q (q (w 0x14b43f6819d10be 0x177436b8d2b09be 0x190c42e808d08d6 0x6b46b389a286df) (w 0xc2409f81c901fa 0x203426f836f0f56 0x1fb428f819d10be 0x177436b8d2b0a5a)) (q (w 0x1cb207ec08d08d6 0xdbe23585571b9a 0xdbc27580fd0f99 0x1b5c046864310ba) (w 0x11b44e889ea81fb 0xe441f18d6089cf 0x25443a7816518f6 0x1ce439787330d4a))))) (q (q (q (q (w 0x218c07584eb14ca 0x1f34046846b01fa 0x151c0aa40eb82b2 0x12fc2cd846100a6) (w 0x128c1b983cf197e 0x556243886b1402 0x24ac3998b1111fd 0x1c0c37d86ff0de2)) (q (w 0xe4452683ad07ca 0xec42ed85e102aa 0x29146a0885506be 0x564075885d090e) (w 0x218c2d8886510ae 0x67442f886b01fa 0x1eac3e6808d08d6 0x3ae07e88630152))) (q (q (w 0xc5414d82990489 0x1bc436e837f06f6 0x162c0bd885c82ab 0x740b2811901ce) (w 0xa646ad801900c6 0x5541bf8b210086 0x203437886dd0d4a 0x1eac046886510ae)) (q (w 0x217c075818f0152 0x21541af85b1033a 0x10e07e88631a82 0x162c0a781491345) (w 0x1de46418ccc811b 0x218c6a088550086 0x14088404381fa 0x39e1af88548153)))) (q (q (q (w 0x20ea075c7531679 0xa7437e40438086 0x556523862681fb 0x21ac02188610cca) (w 0x5ee0a889da8087 0x197a0c0c1810355 0x266421f419d95ee 0x130426a86148357)) (q (w 0x18521d8c0c50192 0x129c268881f019e 0x15b424383b1094a 0xf2404783f2819f) (w 0x23c42ab408f96b2 0x246404788888b17 0x23e2cf8a1b073a 0x101c2528c711c05))) (q (q (w 0x24a40d584f91382 0x1c0674643890e 0x17c412782b28cbf 0x13542ce8c670c2a) (w 0x121c6778cd707aa 0xc468e883a89ab 0x13543b783a9094e 0x15b4243880d0cbe)) (q (w 0x197e2d6883a89ab 0x2ae4251842f0aee 0x15b424384d5087e 0xf3c32f882289ab) (w 0x13562b6848709aa 0x131a32fcb531329 0x333442a46d782a2 0x18c02f86748db3))))))) (q (q (q (q (q (q (w 0x147628e85568e07 0x1c5e1d484870e2d 0xdd23b7c13f1261 0xdd64f3839d0c1e) (w 0x10fa194c52d0651 0x25123efc5450a8e 0x10c4348a9d011e 0x326c44c480d8c72)) (q (w 0x26cc1f9481f8bb6 0x1fb2444cd03073a 0x147c29684c502a2 0x2a741b9891891e3) (w 0x266631c804310d2 0x2a724e8c52d0aa9 0x18e40218869103e 0x16ac1468598903f))) (q (q (w 0x17b42f883c90ada 0xf0c4cc89448bdb 0x18e40218869153a 0x2a7447886d89333) (w 0x196c31c804310d2 0x266431287591256 0x21a440f880d10c2 0x251232dc6390086)) (q (w 0x21a454e865b19c6 0x30a232dc6390086 0x2c94163407b80f6 0x1b66417845a858f) (w 0xf941f680410781 0x9360e5824c87db 0x20362b685ad1b01 0x20ea40fc3651329)))) (q (q (q (w 0x23c61ee8a23101a 0x197a4a2c6750d01 0x97449583671622 0x2e7c312888d0eb2) (w 0x215c478852d06c6 0x117c2968d5710ca 0xe744dc465f93a2 0x26662748e3a91e3)) (q (w 0x19ea4dbc487136d 0xcf413f86c5003a 0xdec1bf8b711642 0x1b9c34d86dd0d62) (w 0xdac4ba8b950ef2 0x196c435886510ae 0x1eac5c688550072 0x26dc0a787ed0232))) (q (q (w 0x121c42d8cd70a3e 0x216c24383cb14e6 0x26de3ae843284ff 0x29624dcc10515f9) (w 0x23c31247178e2e 0x196c1f4885a93d7 0x14ec430861710d6 0xdcc2518ab90a3e)) (q (w 0xdce243861710d6 0x218c04788990b0d 0x13141d68d0f09aa 0x32fc047871706e6) (w 0x272a1b9c717090e 0x273c43444d58202 0x190c334437386e6 0x190e021863902aa))))) (q (q (q (q (w 0xd7c38bc8851999 0x16dc67b8855110b 0x22644ed883b0232 0x14fc0d546438c86) (w 0x121c33486430a76 0x5560aa80430c72 0xe2a0d5c10b164d 0x1c4c66f89db018a)) (q (w 0x22662968b1c8c87 0x137c19549cb86be 0x21844f5876112be 0x121c252815510d2) (w 0x121c4db8487094e 0x10ca195c15510d2 0x10ce0aa88690a1e 0x10ce21984871315))) (q (q (w 0xf4421f85011511 0x1f7c0a784c51a2e 0x6ac13f865f0fda 0x257c219832b090e) (w 0x21a404786250ec2 0x3405441ab82aa 0x128c06384dc8153 0x29fc08c89da818f)) (q (w 0x21a406b808f0f56 0x9fe1b9832b02aa 0x196c42d80631289 0x185c3f6886b0236) (w 0xf413f851f0fbe 0x6ac3e68a7f02ca 0x1d8c3b086a512be 0x1eac43288570c4a)))) (q (q (q (w 0x554434808f06e6 0x23e219832b01ae 0x9fc29d853f087d 0x23e219808f10c2) (w 0x18940aaccb50ec5 0x9fe5d886808357 0x2672195c3a916dd 0xdce2438c710c86)) (q (w 0x17c2219c7030e11 0x16b4649443f8522 0x10b41d544dd8ada 0xc243e1442d805e) (w 0xfc44e2465b90a6 0x16d411882350b32 0x12c38843f18ada 0xa1232fc0c5004a))) (q (q (w 0x2302142c31d04ca 0x11ec09847cd8c2e 0xb601684348263 0x2df20b0c75502c1) (w 0x131430983ad0b8a 0x214a21ac1510982 0xffc27945c580d2 0xf342e043ff89ee)) (q (w 0x12a421785d889e7 0x122c07d857703fa 0x39c4392839d182a 0x23a227bc56d09e6) (w 0x9cc4fc87558c32 0x23042b681fd0af2 0x165a27bc5ab09ee 0x34c16582e5087e)))))) (q (q (q (q (q (w 0xba433f47df854e 0x36b233fc2a70596 0x13de2b681fd09ee 0x874502829105e9) (w 0x114418e87de8523 0xa9c2b6859905ea 0x32c247848b0c16 0xb9416547df81a2)) (q (w 0xa92165c2a7063a 0x34c47983450582 0x122c305824b0ada 0x165a069c0d1091e) (w 0x32c06982cb0fbe 0x15b473b40cb8ada 0xb1415240d3849e 0x34c33f80c511e6))) (q (q (w 0xc9c3198321064a 0x15b412580cb0c2a 0x185c42840cb854e 0x27e407d84f701a7) (w 0x34142bc8273059e 0x86410e825703fa 0x4c00382a70ada 0x10fc17a40078196)) (q (w 0x114415380c5054b 0x15b400385970b32 0x15e413982ce8583 0x18c400a42cb83fa) (w 0x187445f42e59476 0x23a2190c617063b 0x2f94573832115aa 0x3441eb861505ca)))) (q (q (q (w 0x2bb414882fb0296 0x114416082cb04ae 0x32c00385990b2e 0xa9c2b6800d0026) (w 0xf4c14885f0800f 0x16642cb801380aa 0x32e2b682a70442 0x32c388809b0e55)) (q (w 0x24e450240cb800e 0x20a416788db043a 0x32c00282011ce2 0x95a065c2a70ada) (w 0xb2c16785d9068a 0x15ec2bc8829074e 0x8841c582011ce2 0x165c2ca8a0503ce))) (q (q (w 0x34600382a70ada 0xcc41484f30711 0x15b40fe82cb0af6 0x16620f3c007054e) (w 0x3442b68221155e 0x9ae065800704d6 0x15ec2bc83a70bb1 0x32c2b6826b0402)) (q (w 0x39c41eb40cb83ce 0xa442cc80550716 0x15b4065821d0bd6 0x5c0688007054e) (w 0x15ec34283888197 0x8841c5820101a3 0x1c2b685970b2a 0x772135c0cb002e))))) (q (q (q (q (w 0x1662068c0d10402 0x15b406882210026 0x32c00b8007054e 0x1c068401384d6) (w 0x1702065c0170ada 0xd142ec426b87aa 0x2dd41d382cf0af2 0xa462b683890066)) (q (w 0xa442bd82010455 0x29f410e81e704ae 0x32c00382a70b32 0xa462b6801304d6) (w 0x123430a86470bb1 0x20a41d382cf0016 0xe2c100857b0af2 0x32c00382a703ce))) (q (q (w 0xf3c1e4856d04d6 0x33b2003c0130522 0x1c00481e50f4e 0x9ac06582910792) (w 0x18da003c56d0026 0x2620483250ba2 0x2b12009c48d13c1 0x32e100800b074e)) (q (w 0x16a40f2c61910a1 0x16b442280070b5a 0x51c1c541e7800e 0x7f46ea82f500aa) (w 0x214a148c2a70402 0xb9603482c18c2e 0x1c2d685a910a2 0x1c2d6884703ce)))) (q (q (q (w 0x1344217800a864b 0x62a193c32b0f62 0x12a42be85110522 0x104426d83a30012) (w 0x52c5ce858905ea 0x2a3c30a83270716 0xc941ea83cf090e 0xa9c2b6859103ce)) (q (w 0x2a4c004c007002e 0x19142178d228317 0xcac10087b1059e 0xbd422a843e83cf) (w 0x54c11084c70b3a 0x79e08781e68523 0xa440f3818b0455 0xa9c2b684870c2a))) (q (q (w 0xb94423418b8012 0x21440c580070b5a 0x62e00385ad0b52 0x79e1b185351731) (w 0x2112148c18b15ad 0x4240ee42e58c32 0xa4442840f781ee 0xa4600385ad0b52)) (q (w 0xc9610e82e91c11 0x15f42e9897904ad 0x3dc01982e70312 0x17ac46d82cf0592) (w 0x80406583250b3a 0x4c0a9815103ba 0x2400b82a70ada 0x26c3db40338522)))))))) (q (q (q (q (q (q (q (w 0x26c42341898f6a 0x16b401982e7908a 0xce148818b000e 0x16b4019814b05cd) (w 0xce148818b000e 0x240c58a9305cd 0xc9614880070b5a 0x77411082a50b39)) (q (w 0xcc17380130196 0x1c2d680090316 0xc942b682a70522 0xb9c29f84c4854b) (w 0x16b4004818b0066 0xc9e1528291000e 0x145c10080f7059d 0x88446d8df703ba))) (q (q (w 0x2c5c417859d043a 0xa9420283270cd6 0xcc1738013002e 0x16a42d680090316) (w 0x15b41538291000e 0x2ae42bb4007864a 0xce30f88cc8013 0x3de45f863b1195)) (q (w 0x232a0c5c61910d1 0x2a210ec8bf0136 0x122425384a30a02 0x242ea89c48443) (w 0xa462d4856d1572 0xa96557824f0c6d 0x41607a81050815 0xc9627c85051a65)))) (q (q (q (w 0x225a193c2ad1191 0x10242a4441181f6 0x7a416e443f880a 0x1a54587867501de) (w 0x13e4282881681df 0x13460958a6883d3 0x33c226dc6190c75 0x15040bd44f78b5a)) (q (w 0x14062a2876e82f7 0x1b32208c1070821 0x199438f45498cca 0x16462dc8a068b13) (w 0x101a2cec10f1341 0x74c1244407891a 0x170627f86e48493 0x24922eac3cf1045))) (q (q (w 0x72c33b463b8b46 0x10e62c884388c8b 0xa0a210c5a30841 0xebc0f742838ada) (w 0xb5e1b482d683df 0x136a1b4c5a111bd 0x169c45943af8c46 0x19de00581dc8b23)) (q (w 0x15b46d781f91885 0x1a561238ae88cff 0x1b36296836b1a55 0x15ea232c4650f7d) (w 0x2572372c5ab0742 0x4c2388c56d0b56 0x2e3c6664131812e 0x3e44e4471f86be))))) (q (q (q (q (w 0x26c03488b88edf 0x22e40f5897e8f4f 0x1f7e38186c08f7f 0x1fb623b853f0ac5) (w 0x194c3fe832d194d 0x159466586310a7a 0x2374332850d185a 0x1622411c8c50f4e)) (q (w 0x208c2a4885b834a 0x1e9c46e86650f8e 0x208e462809b1172 0x1994411885b0ad5) (w 0x22e43d388dd0a1a 0x23742a488c50136 0x231404d87a71172 0x332c3e384289047))) (q (q (w 0x36d41b9899d0a7e 0x199448e850d1056 0x226c25f44299046 0x332c29f86890ac2) (w 0x22e41a68a988d13 0x174434444298852 0x10a46a286570c16 0x208c2868665123a)) (q (w 0x208c30c87be8853 0x2112214c42911ba 0x10a344c85300d2 0x14f408947bf9942) (w 0x23342a088048227 0x20b229ecca317ee 0x14f409586db1462 0x14144c5453d8f86)))) (q (q (q (w 0x24344604823890e 0x14fc4028c031046 0x15a2411c5410a76 0x21ba415c5650846) (w 0x76c3bf482d86be 0x216e67d88528eff 0x46428488131795 0x208c41c89db06e6)) (q (w 0xd7c32d830510d6 0x214c42d82ff1102 0x216c182886b0d1e 0xa74520482390a6) (w 0x300c2448b48912f 0x7642b1847d08ee 0xe1440988c10a12 0x4ac182886b1796))) (q (q (w 0x220441188cd0cb6 0x1e7c429885b05fe 0x1a8c48286e7112e 0xc2429e8ca30db6) (w 0x22041af8823119a 0x214c42d865b05fe 0x14f62178c46870b 0x35b23dfc6210f7d)) (q (w 0x13e462e482385f6 0x7440bc485b8912 0x24361c287549193 0x2f5c20280050da9) (w 0x2f5a492c56d04a6 0x3764459493987ae 0x19a24aec8df128b 0x270c021490d921a)))))) (q (q (q (q (q (w 0x1884011859f09b6 0x1f82011c90d10a6 0x24363d784db826e 0x34a446f898d1289) (w 0x25e6181838511ae 0x1d8c27786f111d9 0x189428e85250a42 0x1f824bfc46b07d2)) (q (w 0xdfa3d7c8810f5e 0xa743d7835d19ba 0x1f440ba88c9100a 0x23043bf82710f3e) (w 0x22023cfc3030046 0x1e7c46b897f04da 0x228447288b30b22 0x2434440479f91d2))) (q (q (w 0xd2430989368f5f 0x23ac1968c9e8693 0xd24529880519ba 0x23043cf8cab0f5e) (w 0x25e43f283030046 0x26e43098ac08693 0x136c440479f94a6 0x19f46c188ae89b7)) (q (w 0x1c92001c0030cea 0x23023d7c1430272 0x214a2e2c0230b8a 0x13e44a047e18606) (w 0x41c0ca490d8912 0x24de1a48852832b 0x23340838839138e 0x1714466483990da)))) (q (q (q (w 0xe14474830310da 0x5ca2e2c8d71072 0x41c0e888c90f3e 0x334a3cfc7e111ae) (w 0x232637388399256 0x220449488df1a9e 0xd24466853f03be 0x14fc66c8c75065a)) (q (w 0xd244668ae3090e 0x1f843cf880510a6 0x65460185c50a12 0x65608388d7121a) (w 0xc0c0bc82710fa1 0x5d20efc853020e 0x41c18182710fa2 0x1b8c26d427190a6))) (q (q (w 0x1eba26dc2711102 0x357a2e2cae30752 0x137c2aa84ab073a 0x75418d8c8d0e5a) (w 0x171446685290692 0x214c0ef8271020e 0x9c626d8805032a 0x41c09f89371199)) (q (w 0xc6e0ef82710392 0x41c4dc8027192d 0x72408389368693 0x2e0226dc1df04e2) (w 0x136c46684871032 0x77c13881c90636 0x6560ca854d020e 0x6544608dfb0ea9))))) (q (q (q (q (w 0x9c60a18d2e83bf 0x23fa0efc1df10a5 0x24ac4af8b1116fe 0x1d8c3ac87610de2) (w 0x356a18dc35f0c4a 0x136e09382d30cde 0x1c941ea880f098d 0x147c2ed84db0032)) (q (w 0xc544ba8de7040a 0x2c843f282451636 0x237c472825d06be 0x21ac09188050232) (w 0x23340d5861b0636 0x714169866f11ca 0x1bc452086dd05ae 0x240449581a10ec6))) (q (q (w 0xc6a26dc6250eb2 0x2f5218dc2d30cde 0x2c2c4ea80150022 0x105c329860b0c62) (w 0x2c4c335851d09be 0x1afc37b84150782 0x6435a86b90d76 0x2dfc1028d5b041e)) (q (w 0x153426d8245062a 0x1d84380832d0c46 0x24ac58889010342 0x49c30d825d0eb2) (w 0xb5c169866f0356 0x1b7459086f11482 0x714312876306be 0xf0630b85810636)))) (q (q (q (w 0xa741e88cf30f2d 0x1d2435f84151996 0x356c10780190d6a 0x28fc18a8b7f040a) (w 0x2c6c30b84db048a 0x1ff443187dd1096 0x2c4448081a1118a 0x46412e87591256)) (q (w 0x6ac093861b0246 0x290416b82d30cde 0xd7c36e8b210de2 0xc6c0e286250ec6) (w 0xf1c1fd41a18782 0x91630e8022838b 0x14842018b130fd1 0x2f2a18ac4e30a4a))) (q (q (w 0x262418a43338666 0x1bbc10383c192be 0x4ac14c837f05aa 0x4ac1e086ee840f) (w 0x7430e80ee8783 0x1ce436e86a5025a 0x1b04363833f062a 0x4ac1998b4706f6)) (q (w 0x215c0218855040e 0x238c1e040ef90ca 0x219407786e70dd6 0x2154095804310ae) (w 0xfc02084d081df 0x4ac484812b02c6 0x228c52b812c807f 0x1adc33a8067041e))))))) (q (q (q (q (q (q (w 0xa7414c86c10d1a 0x215c5d086e706fe 0x242400e81630666 0x21540958865007e) (w 0x1bb2020c043067a 0x142425285630912 0x3744cb885d0a3e 0x1b1451881d90cea)) (q (w 0xa6436d87870d82 0x10416a82dd053a 0xccc42b8917067a 0x24240af80d7003a) (w 0x3bc4308865007e 0x2f2c42a812b0086 0x20ea01fc8550256 0x273c3d5803f1ab2))) (q (q (w 0x16dc67b80e6807f 0x11bc1cc403f807e 0xfe01f883a8083 0xfc42f808f11f1) (w 0xd8c44c403f8086 0x128c3f98d148087 0xcfc27886bc80cf 0x39e3348cd081bb)) (q (w 0x1552077c03f0315 0x153c1f2412d88be 0x2174047885e8317 0xfc434849301de) (w 0x9ec140858c807f 0x12dc00e8386811f 0x81e0938e1e81df 0x142107ca290eb1)))) (q (q (q (w 0x97421e405188a6 0x2c441b38d570aaa 0x257c6a7832916a6 0x1d643b086f11256) (w 0xa061b18b9f0ec6 0x109416ec4471709 0xcce02b83f8862b 0x421b3c0fb16ed)) (q (w 0x131a1e0c407077a 0xf461ea8ce5112a 0x7721f2ca5d14c9 0x3d40ee443d978e) (w 0x114e243875d1b6e 0x30ba249c143178d 0x4d40ee44b780e2 0x230225bc4b709a3))) (q (q (w 0x77226dc8cd0046 0x772271c10b01f2 0x9c62188b3704e2 0x48c1b5852d1bb9) (w 0x8946308db08a9f 0x15c02683f4844b 0x54c0a581dc8b1b 0x1ed41d787b68297)) (q (w 0x171630c87d6875f 0x1a36026804b05e5 0x1f0a35ac6191171 0x186445b46b983be) (w 0x1af63d388c48d77 0xfa35fca5f1185 0x324c35446c58c3e 0xc1401f85a90ada))))) (q (q (q (q (w 0xe8c2ec46a9958e 0x16a42b689c50af2 0x2b1c18286c48dc7 0x10bc1bb46ed9102) (w 0x33c5048beb0012 0x2ac43a8d8103ba 0x299c2cb84510dda 0x20442d4856d0452)) (q (w 0x13dc56383050612 0x774064861486ef 0x21d46c08487133a 0x1b8c31f86490156) (w 0x15b427b83770af2 0xc141848cd10b52 0xfc33886a9158e 0x32641e8ac7060a))) (q (q (w 0xdde2f882471061 0x14f2354c621007d 0x15b454688670752 0x1534073453d8b52) (w 0x12462488c6e81cf 0x1b4a376c5d91061 0xe843728027195e 0x15b407385a90156)) (q (w 0x1b4a372c007007e 0x99c003803f0156 0x13cc07386e503ba 0x20ba133c56d0b52) (w 0x166412984f385d2 0x16a42b68ac7187e 0x24ac19487ea8da7 0x210c23585550e5a)))) (q (q (q (w 0xb8c49888190a3e 0x174470e800b0026 0xf3c55782471062 0x15b461f85db0da6) (w 0x1c6ac80e70b52 0x99c6ac82e7158e 0x16a43b280c901ce 0x356442342678192)) (q (w 0x248c54681dc8653 0x91c418863f0c92 0x9ac24385d50be2 0x16a40038d590c4e) (w 0x2ac19446d38ada 0x1d94369800701ce 0x16a42b68c3f04ce 0x31ba073c0c901ce))) (q (q (w 0x9ac5ba82af091e 0xe12133c5a90ada 0x334433482af8c3e 0x1b4e003803f0653) (w 0x2124372c6651239 0x9bc10185d10016 0xf3c4e28007188e 0x13cc56342038da6)) (q (w 0x80c2cc859504a6 0x1bb2101c5a90ada 0x2c0098aaf048e 0xb8c1748a67079e) (w 0x1c2d4856d158e 0xe9c56383ef0296 0x80c2d4856d0296 0x4c4e0866884df)))))) (q (q (q (q (q (w 0xba61d3800a85c7 0x92c31b86651091 0x123c21586151062 0x2ae417481dd0756) (w 0x334456382e105c6 0x9bc101800704d6 0x16541e7859716da 0x2c5a135c56d0b52)) (q (w 0x20c41338247155e 0x1c2d4856d0af2 0x94c1238aae84cf 0x10ac42486650dda) (w 0x9ac668882f04ce 0x16a42b6820304de 0x80e06480e7000e 0x1c33286c50709))) (q (q (w 0x2ac334426799a2 0x1d9466882671186 0x230a133c0070b52 0x18da135c0ab0cca) (w 0x235a125cc6f0496 0x26c461426f870a 0x39c101826685c3 0x187c13740e78192)) (q (w 0x3246ac80e68407 0x39e33282ae8193 0x772133c6a514ed 0x15aa157cc910ede) (w 0x183c44a42e388fa 0xf3c29f8929098a 0xfbe15a830a874f 0x2f1a122c09b0489)))) (q (q (q (w 0x4044e344f3829e 0x1b4e30e88448c2b 0x10f2376c47d1a65 0x144c4ce443d8296) (w 0x1d2630e88528e4b 0x1e1e1738755908a 0x2c523cfc6211149 0x2fca3d3c7d70212)) (q (w 0x299c1a8828d009a 0x1362b680c905a6 0xa3615580fb059d 0x361c255810f0615) (w 0x36645c184968f57 0x12923d7c67b077e 0x1a623e8c307192e 0x2ae234cc12b065a))) (q (q (w 0x97c1c047e18a76 0x1a8c3b486ef0c7a 0xf9219ec33d0d3a 0x5ca3f4c4f1067e) (w 0xa7474844d189a2 0x282408581dc8fe7 0x305c4ed480f8e4a 0x2f2c37381191256)) (q (w 0x3241af87b706f6 0x176c50b8b2a9023 0x4642cd87a305b2 0x2f1c67783d509e6) (w 0x204419b87a1101e 0x2ac3db848706be 0x2046064803f0f6a 0xc24408861f0cb5))))) (q (q (q (q (w 0x2046182803f0b62 0x1ee431386650405 0xc24182803f1022 0x376a2d8cd290b62) (w 0x12fc261851f0232 0xac4637481186be 0x8145e242b18c66 0x18ce5d489f30232)) (q (w 0x16c62d8880b0d51 0x1ea2170c2e1116d 0x2abc026480b8b62 0x15b406482d30ffe) (w 0x17c43ff48318b52 0x16c4424483b848e 0x5411587f890ab 0x142c283800b0022))) (q (q (w 0x215474682028a17 0xe2242ac80b030a 0x316c63880f50926 0x2d3a42bc487133a) (w 0xec41c4485d827e 0x2a341e885d51572 0xb4c2438c5b133a 0x16a42b685b10192)) (q (w 0xec62448a2a8713 0x616405861f0309 0x13421e8cadb15e5 0x13460e78c3100ea) (w 0x8aa0c8c46b0321 0x2cdc07f80751872 0x217447a40ff860e 0x39b40e786931732)))) (q (q (q (w 0x176c405885506be 0x324169856d112a 0x8ae2d885a908a2 0x11ac11586cd0fd5) (w 0x215406485b11086 0x8ae42a8c570bb6 0x121c324842f1b7d 0x15341c48ab90012)) (q (w 0x16a42b680d510aa 0x17441bb430799a2 0x1cd418384d31182 0x8ac40581850b62) (w 0x215462b85a90ada 0xe2617384da860f 0xa42269c5b1030a 0x1400884d30e6a))) (q (q (w 0x32416983071272 0x15b4115880b0b62 0x1cd41bb422b8b52 0x1aa2148c5a90ada) (w 0x16a440583078e6a 0x289c3fc422b8456 0x28ec33443779806 0x3344026845106ee)) (q (w 0xb4c2b68c57143a 0x21542a685b10192 0x16bc39a85af030a 0x21f2115c80b0456) (w 0xe24204839d144e 0x8ac2b685a90e6a 0x6162d8880b030a 0x122412782b318dd))))))))) (q (q (q (q (q (q (q (q (w 0xb4c3188e1d0be2 0x15b4204840d0192 0x334439a86690b52 0x215462b880b0a9a) (w 0x61449c8005001a 0x8ac206856d0b52 0x61606482d30b62 0x93c42b8e4f0565)) (q (w 0xa4400985f10c92 0x8ac204840d01aa 0x287442a8c570ada 0x1cd42d880c905a6) (w 0x202c0c28cd10b52 0x21542a68cd10cd2 0x75407f803e8027 0x3241698a1c81ab))) (q (q (w 0xaac24840ff8ade 0x17ac3fc81dd0c62 0x39c44188a3b0e7e 0x16bc2b7856d18ae) (w 0x330c33280ff05c2 0x16bc0268720830b 0x136c2b786d2809b 0xfc07f803f030a)) (q (w 0x6160958bf081ff 0x8ae1af869305a9 0xcfc38f4185830a 0x11cc51089ac8523) (w 0x16bc068437788f2 0xe2600b848b0c1e 0x12461e68adb07f1 0xe22269c00b0e09)))) (q (q (q (w 0x16bc307849b0922 0x129c00b8a8e8713 0x16c600b838a8923 0xe241e6839d0921) (w 0x12466d288528713 0x3fc1c4856f0099 0xe7c3d5404d807e 0x12240b685948713)) (q (w 0x5b625284ab0c1e 0x18b40b682c51829 0xd420b6c9550b5e 0xe2451c816d071e) (w 0xb4c2b785af0c5a 0xf342d8416d8192 0x13451c838902da 0xb4c2d7862d01fe))) (q (q (w 0x13601f856f0192 0x28e40ee810f0da1 0x5b6293891a81ff 0x31bc2bc863f0cd1) (w 0x189c25282bb058a 0x15d21a8c56d0c5a 0x27121c4c613093e 0x19521c7c4ab058a)) (q (w 0x95c33483450712 0x184c1c7849f0596 0x299c10f83510c16 0x16a431686270ada) (w 0xe3a007c0ff001e 0xf4c2448ac71572 0xd42007c0ff001e 0x1b8a007c00f0b52))))) (q (q (q (q (w 0x122412384a5058a 0xf4c02b8ab90506 0x5c51c856d01a2 0x16a46a38ac7071e) (w 0xaec12586e281ff 0x87e56384a5058a 0x8aa125c2910fb1 0x8ae3c6824b0256)) (q (w 0x8ac0e681d90309 0x184c24f82cb0546 0x176c1028563043e 0x339420685670896) (w 0x3fc129872114ce 0x33ac56d8d4704de 0x344563838f0746 0x4c064856d0b52))) (q (q (w 0x5c2b7854d1472 0xd464b400f801e 0xfa01acb31021e 0x93c5f2400f801e) (w 0x1e0415587ff18de 0x15b406482d303ba 0xa8c11540ff8b52 0x176c56d80130192)) (q (w 0x87e2d4856d1b26 0x15e413a80b30309 0x814736821f03fa 0xf4c1418459112a) (w 0x3fc2b38d9315b6 0x21f424d8ab91252 0x157c2b685a90a7a 0x4c06482d30aba)))) (q (q (q (w 0x142428284f90ade 0x2ce2a6850704de 0x334207fc0110ced 0xae463740b38166) (w 0x192462385790936 0x19a42d4856d0c82 0x3c56380b319a2 0x3fa007c03f009a)) (q (w 0x7641714015802a 0x13f447380148167 0x1e1a059c1d90166 0x3fe01f856f001e) (w 0x27120c2c8950989 0xf9a10fc20105d2 0x58c35086ff08d6 0x1ffa115c9531092))) (q (q (w 0x123c63789e9054a 0x87c0ee8d790556 0xb4c1d380171382 0x15b4675856f0192) (w 0x18dc12787fe8497 0xaac2048c6f054a 0x24942b681dd0daa 0x1762141c0c905a6)) (q (w 0x87c2bc84091076 0x92c25d82830402 0x19a449283a719d6 0x15bc06482d30ada) (w 0x3c2d480ff0c4e 0x34aa10fc03f009a 0x464115424b8bc2 0x10b40148931016a)))))) (q (q (q (q (q (w 0x32c3c582930722 0xf3c55789c51772 0x6141008d3f075a 0x1b3428f87eb011a) (w 0x11ac62b85db1a56 0x4c00b835f1092 0x15b407f80c905a6 0x189c10f86651086)) (q (w 0x15bc026800f0b52 0x44269400f807e 0x14842728c208023 0x22f409384ae809b) (w 0xb4c33784130197 0xa642fc881e81ff 0x155c5208b7f0536 0x19bc1af8b25167e))) (q (q (w 0x1dc439786e905a6 0x87e5cb8550830b 0x88a115c621001d 0x17ac53382291cfa) (w 0xad406482d308a2 0x18c46374223801e 0x17445c242298912 0x2615982290012)) (q (w 0x52114c48b0561 0x52141c5030a2a 0x2742148c4ff0a1e 0xa4e296836b1496) (w 0x1d9c067c0cf1571 0xa4440684f718b6 0x16a456385d50616 0x199413584870ada)))) (q (q (q (w 0x56406482d319a2 0x5c00782b50026 0x6346578b8484d7 0xe7451d83f10446) (w 0x3c15a808b182a 0x16a42b6801302b2 0x22151c4dd158e 0x17c41eb824f001a)) (q (w 0x1caa004c56d04a6 0x39dc12b821b0452 0x32416980090bd6 0x56400782b50116) (w 0x16a42b680170026 0x2615184f709ba 0xa440ee80cf18b5 0x2424385d5101a))) (q (q (w 0x2b1c62b830b09ee 0xb4c135856d0b52 0xad400981590192 0x1fda004c017001e) (w 0x34ac366851f011a 0x2b435788a508d6 0x5c129878b0bda 0xc2c2b6808b116a)) (q (w 0x2b1c00782b505a6 0x3241af801302b2 0x351c45b8c570bb6 0x58a046c0090b52) (w 0xfec35180b5037a 0x8bc36d81dd005e 0x123c08c89c50462 0x11641118a670c66))))) (q (q (q (q (w 0x175441784550896 0x1374406808d079e 0x351c45b830b18ae 0x22d42b685a9158e) (w 0x22c06482d30012 0x4c0ac800f056a 0x2600783290456 0xfa007c4790029)) (q (w 0x2ab43624013860a 0xd7c7418ca2805f 0x2b60738626811b 0x332064c29d15f1) (w 0x274c6a740cd8cca 0xd7c18040cf86c6 0xff4245837681cf 0x6f61ce885b18ba))) (q (q (w 0x71600a8a210389 0x88e4d985470db1 0x1cd472480051029 0x16d400484a700f6) (w 0x24fa114cd11073a 0x2024114822b8c3e 0xbb2117c4ad108a 0x37540448093044a)) (q (w 0x35b4548814d1892 0xa9c00488091502 0x144c64840898396 0x13fc06384a4829b) (w 0x30ec10f40c78c62 0x6e418b86c71a56 0xa6c37886b11a9e 0x30cc5f787790532)))) (q (q (q (w 0x8962ee83630a5a 0x1fac0a888851079 0x464426883f044a 0x212c2ee86651092) (w 0x34ca118c8530012 0x24742b4882b088e 0x8c43158169097a 0x23dc42441698c72)) (q (w 0xb6436e877902d2 0x4fc41e87eb06ba 0x8c408c87a91b92 0x31c438641698c72) (w 0x94e55c84a2849f 0xa1c5ff426b864a 0x294247838d0bde 0x26cc2a38bd108b6))) (q (q (w 0xa8e38e88091a66 0x35c49f89110f51 0x185c30c8688854b 0xace1e1885c8563) (w 0x2de215cc4350fd5 0x186c01f42bb8786 0xb8e1878e070597 0xdec1bf808f1179)) (q (w 0x2c402783b6811f 0xba602880950d96 0xb2a140c52d0501 0x137c40484a5151e) (w 0x121c1ea800910a2 0xb2e004885105ca 0x12ac1c8818b0961 0x1f2c30d803f021a))))))) (q (q (q (q (q (q (w 0x1864344884509e2 0x240426f82cb108e 0x18943b087010eb2 0x62e1d6800910a2) (w 0x2fea165c91f0655 0x185c34443018216 0x62c1884305908e 0x23a0c5c00910a2)) (q (w 0x23e42086df0cb2 0x121c0478b290f95 0xfc4228689108e 0x186c30c858716be) (w 0x1bc41d6884d107e 0x257c3ac873b0ec6 0x132c42986250ec2 0x62c42583e10aae))) (q (q (w 0x23e312876112be 0xeb4047846b07d5 0x2a0c31287610e02 0xeb431287610e02) (w 0xf6a047c61707d2 0x313c4aa8375080a 0x2144422803f0012 0x18e430b861d0c3e)) (q (w 0x210c22e84ad0072 0x2a34613418b88d6 0x122c30783f307fa 0x2142185c39d0946) (w 0xec4683430f85ca 0xca61ce870a864b 0x331c41b84610e19 0x2884424432b890e)))) (q (q (q (w 0x20f43d483f50a9e 0x2e340a1804b0fd6 0x2cb46994345969a 0xd14386832b004a) (w 0x121c25f8a0108c2 0x128467f432b9896 0x121c25f84cf0656 0x290c160432b9232)) (q (w 0xd141e1832a868b 0xc1624a83051232 0x1c32160c75d0581 0x7ac01f432b8752) (w 0xd16086803e83d7 0xd4631c84910672 0x199c2ee80091095 0xd540f1819e871f))) (q (q (w 0x190c28f897706f6 0x187c01f810f189e 0x1d542438cc706a2 0x2442588531012) (w 0x257c47a8bbc873f 0x14945de43a78dde 0x1a9419e89950e72 0x4ac1ab82a5009a)) (q (w 0xd5413e81e3107a 0x13c41d3837b0702 0x43462787a90f96 0x213441f8351127e) (w 0x13601f8495108e 0x1f2c4c1846b1085 0x10540268bbd0aaa 0x4ac411883c854b))))) (q (q (q (q (w 0x265c077433d8232 0x1ce439686a51202 0xcf4634884d054a 0x212c01f8415009a) (w 0x214c47a88470012 0x134434940ef873e 0xe0441e88eb0fd6 0x14444b0869518a6)) (q (w 0x260439a85730956 0x25c44cf8dd71a76 0x2431180ef0f52 0xe7c026803f092a) (w 0x20f2077c853082a 0x258434a8c53134e 0x1cd42b984ab0a22 0x25c44cf8dd71a76))) (q (q (w 0x211c00486230f52 0x10541cf804d007e 0x3bc373892b10a6 0x3641c384b4854b) (w 0x31a420a884d0f96 0x211c42980091096 0x228c2194357873e 0xd5c4c1884303de)) (q (w 0x31a40af8163003a 0x240455a82a5067a 0x13407786e70dd6 0x214c426883f007e) (w 0x212c1cf8847082a 0x3be429861f0012 0x323408c8d6d1079 0x3bc3aa41ef9916)))) (q (q (q (w 0xa96122884681df 0x8ae42987490455 0xace28082b31a65 0xd5e6a783631711) (w 0x147c69985450fd6 0xe1e24389db197e 0x313c41e80e7007d 0x2eac3f5814f02a2)) (q (w 0x21141a883870232 0x39e07788530e92 0x1321c3ca79007d 0x187c0cc85570832) (w 0xa94422835109e2 0x1ce434e893d01ae 0xfc08687cb0d4a 0x43615288450c3e))) (q (q (w 0x13453c84ed10b1 0x20f447a861f007e 0x4340af81190256 0x35c42382a5108a) (w 0x214c11587a901ce 0x34cc4d98b4e809b 0x2a1a073c8091032 0x151c699410d88d6)) (q (w 0xcaa1cfc4cf0457 0xe7c4ed8cdf0292 0x280407780430fd6 0x1343aa899d09be) (w 0xaae155803e8087 0x2442589591085 0x25c43ab87d08657 0x325a1cfc03f0c46)))))) (q (q (q (q (q (w 0xe9e25284ab0e6e 0x26640f78c8d13d9 0xcaa0f7c03f09d2 0x14a41cf84df045e) (w 0xe9a117c1ef108a 0x13c401d883d05f6 0x8bc3d48e3b09be 0x20fc01f81ef108a)) (q (w 0x22201dc7eb0c3e 0x23f441e895305f6 0x210c1d988f51bbe 0x1ea442380091096) (w 0xfc1cf87a9067a 0x10c423803b0c3e 0x13c43e584df009a 0x313442984e9108a))) (q (q (w 0x13a442284df009a 0x10c152408990a6 0x5cc1a48c0e83df 0x187c01f897102f2) (w 0x188c42281b71352 0x251c42141b7831e 0xcf4004884b06ea 0x6dc3d4840f007e)) (q (w 0x214c01d808901de 0x211c0f78845009a 0x11c406e40ef8086 0x25c426887850d26) (w 0x18f206ec03f0c46 0x1a943b487391696 0x6de4fe815f0d3a 0x155c1e2818b0005)))) (q (q (q (w 0x36406f884d107e 0x18f42e58a608007 0xc397872d0ed2 0x31a40db80df01b2) (w 0x3743d4833d0c3a 0x1f2c248840f007e 0x211c01d808901de 0x214c426804d0086)) (q (w 0xfa001c0091096 0x3a141bf403b94da 0x1d7c3a787630de2 0x239403488ba809b) (w 0x33342c2820e8113 0x189456587591256 0x22e42d0809b1172 0x17dc16a40dd8136))) (q (q (w 0xeb42ed859b040a 0x28c43bc8c6d199a 0xd7c16c86db0dba 0xdf406e812b0b3e) (w 0x3be070825a81bb 0x62e11d82c5047d 0xfa0dbc2c9007d 0x23cc01f41ef859a)) (q (w 0x8be17d803e841f 0xfa083c107007d 0xb4401f42c9859e 0x44615a8110859b) (w 0xfa084c109007d 0x3ec01f40f381e6 0x40e081803e81f7 0xfa161c2c3007d))))) (q (q (q (q (w 0xb1401f410f821e 0xb3e181803e858b 0xfa168c92d007d 0xa9c01f42f785ee) (w 0xaf615e803e854f 0xfa154c2a9007d 0x7e401f42fb8686 0x7f60fe803e83f3)) (q (w 0xc32100c201007d 0xd3401f4303856a 0xcae4a0803e861b 0xfa1a1c9f9007d) (w 0x1cd401f43499502 0xdf656e803e869b 0xfa1dbcae3007d 0x236c01f426384c6))) (q (q (w 0xf366b6803e878b 0xfa1e9caef007d 0x2b8401f43d795be 0xf9e594803e87c3) (w 0xfa1f5cb1b007d 0x2d6c01f43f196ce 0x1026627803e87e7 0xfa207cbc9007d)) (q (w 0x10c401f41e383c6 0x10b668d803e8833 0xfa218cc9f007d 0xad4640443396c2) (w 0x11565e7803e88a3 0xfa136c26d007d 0x21b401f4459945a 0x45608a803e88c3)))) (q (q (q (w 0xfa23ccae7007d 0x207401f407580ea 0x127e547803e8937 0xfa253c4d9007d) (w 0x374c01f44b19b16 0x12ee564803e896b 0xfa25ecd05007d 0xad404544cb9ce2)) (q (w 0x109e213803e8117 0xfa0b5c2b502d5 0xad448a44d192b6 0x136615a86c889a7) (w 0xfa26ec7b1007d 0x2e9c01f44ed8b3a 0x2ae15a80aa89e3 0x180a27bc2b50d65))) (q (q (w 0x177c01f44fd856a 0x14064dd803e89ff 0xfa068c0d1007d 0xad401645218cfe) (w 0x88615a8220805b 0x2a2208c411007d 0xed401f40a9856a 0x1e003803e876b)) (q (w 0xfa29ec77d007d 0x65401f41df83be 0x19e15a8066832b 0xfa2abcc97007d) (w 0x1ae401f455d955a 0x9c6138803e8acf 0xfa146c28d007d 0x1e9c01f436786ce)))))))) (q (q (q (q (q (q (w 0xe261c4803e8adf 0xfa01ac035007d 0xad419445739646 0xca619e803e856b) (w 0xfa19ec3a7007d 0x2445c403f8316 0x2a6c586418b917e 0x82414c897c874f)) (q (w 0xa742378a368aeb 0x303469383ee8b0b 0x187c466815905a6 0x167630d88ca87df) (w 0x167433288c307de 0xfbe30f88cd1186 0x3940318393074d 0x2c841b281e1132a))) (q (q (w 0x14ac2d189051256 0x17742358d2b0a46 0x17fc6e087f083c3 0x1cb43a5837b14ca) (w 0xa6c29581e10dce 0x168c2ba89e31a56 0x786235835f0bba 0xe4e0c5809b1189)) (q (w 0xb22007c473001d 0x67217dc2a905f6 0x21420cec363053a 0x10bc2be43a78b72) (w 0xe8c30982bd0952 0x232c67f88b0857b 0xfd40258c4a88e7 0x3ec22a889f0796)))) (q (q (q (w 0x340c21188e90c3e 0x15d625088cb1162 0x48c02d815b17ed 0x26cc401844907ea) (w 0x12842ba8b33102e 0x232c458883501ae 0x1f4a0adc473099e 0x1a940b1805f06b6)) (q (w 0xd6e53287390de2 0x30206cc0d91321 0xc7c00a44738c36 0x246428284f9090e) (w 0x37606e87cc8943 0x13e608182cf0599 0x8a2bac5a50c49 0x270455c40238136))) (q (q (w 0x26e2438db5197e 0x1d22cec5ed1935 0xcdc5e5407583b6 0x128c32480328b53) (w 0x15fc31389ff0c1e 0x16be2da88b5073a 0xfe4110842305b9 0x32e411a8e4907fa)) (q (w 0xe74423862d0012 0x15da110c5af116a 0x183c1fe83f9062a 0x19c0c184a3046a) (w 0xe7431685af0442 0x4c4234183916a 0x15fa0c1c62d0306 0x232a110c5b903f2))))) (q (q (q (q (w 0xd7c1b7423599fa 0xc5614e89e285bb 0x211a2d7c4eb06dd 0x19342ec4235846a) (w 0x137425882730b63 0x7bc15e85570752 0x5d2139c1f907c2 0x45438d8273125e)) (q (w 0xaf608388470862 0x385c46285a51119 0xd744d7872b114e 0xf8419682730e36) (w 0x7e4218811510ea 0xaf411a810704da 0x186445a4115908e 0x45611a811504e7))) (q (q (w 0xda15ec10113cd 0xde0ff857d04ea 0x30120ffc2b1108d 0xe741fe82758b6a) (w 0x5c688807b02e2 0x13742d882c887c3 0x313401b83e10402 0x10141e381050716)) (q (w 0x1ec1fa860f0c26 0xde1ce8d11002e 0x10b428780d30329 0x122400885b502e2) (w 0x1ec1ce83fd006e 0x235a069cd11002e 0x240430f88cd145e 0xbd41aa837b0dce)))) (q (q (q (w 0x14140ba88130606 0x184c24e85110a1e 0x1542c683ad0b6a 0xff42d5848707b6) (w 0x5c03d839d07ea 0x122401b801101a6 0x11ca082c1711a22 0x34c082802d0ba2)) (q (w 0xff42da80370022 0x1224307839d02e2 0xb6688801700f6 0x30201bc4230a35) (w 0xddc01b82b50b6a 0x5c6888489005a 0x7d421285d881a7 0x183c1ce89af12ae))) (q (q (w 0x8a40604105805a 0x121c00b80d30202 0x111c00540d3820a 0x34e30d80d28017) (w 0xfe421284470021 0x183c1ce85b912ae 0x344400b807b0912 0x28ec0054105805a)) (q (w 0x9d430783f908a2 0xb403d839d01a6 0x4146888489002e 0xb609782d48017) (w 0x211c03486170329 0x2c083822910a2 0x2e00b8487020a 0x14145108b2f0029)))))) (q (q (q (q (q (w 0x1c462e839d10b6 0x2c4f88d1103ba 0x34e23a8b2e80f7 0xfd414884cf006d) (w 0x50c1e582bb098a 0x186c1be403780e2 0x302082c39d0016 0xdf42dc84391972)) (q (w 0x34440ee807b006e 0x2c15e8c5d13e2 0x30201bc105073a 0x150c060417198fa) (w 0x2a7c33681708453 0xdf422382910452 0x3174082839d00f6 0xa4406041718016))) (q (q (w 0xfe42da88508453 0x774082807102e2 0xe7400589f11a22 0xf1c1144037806e) (w 0xdc1fe83f50b6a 0x34440ee8071020a 0x31744f8839d06fa 0x185c46b400b8016)) (q (w 0xf2c14783f8806f 0x4160d28c5080e3 0x4624584890021 0x227a01bc6bf006d) (w 0x5c613684a701f6 0x34a136c0f91a3d 0x144c060406d80da 0x34c12a844081a7)))) (q (q (q (w 0x348c16840d384da 0x184c428839d0442 0x12ac4f389830a26 0x34e1ce80d3068a) (w 0x1bbc19b819b037d 0x16c07081650d46 0x2c3e080d30fc6 0xa3434c887e81a7)) (q (w 0x7e40b8829d0882 0x21440df807300fa 0x34c02d800b0f82 0x31465f822881a7) (w 0x121c48c839d0a02 0x31606988cb19fe 0x2e34147815b10fd 0x121c01280c503ba))) (q (q (w 0x34c4658cff1232 0x31600587c107ba 0x1154069c0fb03b9 0x2ac443f415b99fe) (w 0x12ac25180d7139a 0x232c1ce805500ae 0xeb400587c11232 0x15424f84aa80ab)) (q (w 0xfe202ac39d002e 0xe7402a8171874e 0x10bc50f4055818a 0x21442dc822109a2) (w 0x156062839d00aa 0xfc0878333113d 0x348c13482c9051a 0x227a01fc42f0bb2))))) (q (q (q (w 0xb24146810f04f2 0x184401f864d190e 0x16e40fc8221135e 0xfe42880c5073a) (w 0x227443f812b0f05 0x2142110c7c111c2 0x305446e822105ee 0x35c1a282c50fc6)) (q (w 0x2464465800b00aa 0x7e44d74055807e 0xe7402a8d5510a2 0xe9c0de4055807e) (w 0x5c01f805511aa 0xe9c1fe403f818a 0x31446a885b001e 0x30401f4055873a))) (q (q (w 0x14941dc8a0e837b 0x4408286528443 0xdc41e384d70b06 0x20046058de9014e) (w 0x153406280170cd6 0x16e40de851300aa 0x49443f8803042e 0x2c3e081190256)) (q (w 0x34641fb40a7895a 0x23ec35283ad0e72 0x39406280a7003a 0x15400587c1007e) (w 0x6f428988f1113e 0xec8510032 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,138555176583265),(3,15503646772),(4,2040039),(5,14295834777),(7,123709689569481),(8,117112150016204),(9,136901614182452),(10,14631420108),(11,163),(14,614082642201741344103262248965),(17,8322211925),(21,66800826099900788803485832),(22,3210012722242150252575),(23,136904768413821),(25,138552827101237),(26,990909028358987828),(27,123159664599136),(29,1121499673590276148),(31,1117009819066105908),(32,31434764849880839424712712),(33,1135044009724805217),(38,1697914240499318832),(40,126457260597391),(42,1117009819066105952),(51,616564265379183795058802753589),(52,139102516093015),(54,932355636938809479),(56,8560289167529498673287),(58,8301863579623105798196),(61,123709353959577),(67,548888),(68,558512881428783188),(69,9335092916379678318617),(70,463922444504588313),(71,7342560812601233383497),(72,47193029724323313617874886896212115460),(76,423386198627786759),(77,1139534415213011094),(78,8560063959507563290756),(84,702645114753835061),(85,1139537709519003701),(86,136904768757813),(89,9445746396616157536401),(95,945889561695021247652740915262),(96,138555109081141),(98,1117009819066245240),(99,626464763342024317485643481222),(100,175925887229969),(101,381133864703174556804201245064295560175634),(102,1139547610023706843),(103,6912704543),(104,70126036425325599721046068),(105,959348643239854132),(106,9187446908949172985908),(108,423386195674996755),(110,7821964470642155118617),(113,756690509506453525),(115,7933018796531284959382),(117,1927670940025290832),(118,101717107744820),(119,11807303344999421419545),(121,84122639949876),(123,136353804877944),(125,117107988783156),(126,463918595274121233),(127,573082031024829020501288157147766381027346),(129,84122639835188),(131,117108257234996),(132,86321663090740),(134,13023869743731403440196),(135,117107988668468),(136,5756068780064155664437),(137,9445746396066267529375),(138,963871485595402292),(139,9335052420825128099997),(150,1585320401457242185),(152,61964864567030738534408327),(153,53332488470545),(157,76472417308913291784069273),(165,118209782145156),(166,1139527817203261573),(170,25300492310),(171,7895918115861831000198),(173,968391031362994228),(174,727993369899632172668559736852),(176,84632186827337429963423764),(179,109962438058089),(180,76473745537557335224016920),(181,1139537705760907317),(182,436896994288648212),(183,1265568126448885833),(184,9150490392949844672632),(189,1013428127954034847),(192,56826413324834500674486412),(193,9187523501482140418132),(194,15348168504219336876087),(195,7647018130941633363885791708913672),(196,1139528367697231896),(197,116556286443604),(198,139102919499972),(200,436896997510144031),(202,1135024214354395188),(205,21475328017),(206,51681073291281),(207,12215189567),(208,36573917221516601809362969),(209,62870636581021727692275848),(212,1035950524204638342),(213,66527433252886),(214,8191345248066774179987),(215,1022421581367271574),(217,210013633830943),(219,846777896962129972),(221,9335169523762027266236),(222,1135043459835043960),(223,1117003217701371920),(224,56628875812912),(225,3468379728163981434902),(226,70125999554378543873982599),(227,3468379729265103708185),(238,9798992004),(239,138548733771828),(240,262474421747352844339889217561),(241,1121500773101920308),(242,16644374613),(243,60478978392095),(244,9150598491986426708088),(245,1013428127953821748),(247,828760198978109492),(248,7181353014),(251,14905446644798758191148),(252,11342749748),(254,11611185204),(255,14362673273),(256,11074052148),(257,138555175993397),(259,10330505474288394600455),(261,108202919607636518232317959),(262,32038674285319895036256262),(263,855785096552300596),(270,1139547059529613432),(271,495449291633688638),(272,1860043277463117903),(273,4422097670382395207890436906729617),(274,3911173667718787489814),(275,1035927981732978822),(277,8228229759804418359455),(278,9335065931074389057742),(279,136901614297140),(280,9482747968402700296316),(282,117658012811350),(289,222122824515637),(290,712789),(292,8302025743298309906577),(293,436900846270799934),(294,549710363957796167558068674705),(295,8117526774612829028486),(296,21542715447),(297,990911779084845262),(298,120960574529669),(299,102266259734690),(301,1441321209106374676),(305,9445872477611964604468),(307,238054401056788),(309,8302016735000147902632),(311,138555176222816),(312,7933005276386017091636),(313,117661972242518),(319,980554900497293899664101752861),(320,1697915340145049631),(321,139103053660317),(322,105016045478050),(325,67102172214685994126139542),(326,959370085729984564),(327,122060220211335),(328,139103053717710),(329,53331683106847),(331,495447640218394641),(337,38219726976485806935998548118613401734),(338,14362673237),(339,12282388532),(340,12550823988),(341,12013690932),(343,990909029500035206),(344,11275280471),(345,7933018796531284959385),(348,59487456038678643604689691524966703134),(351,1012738319093439244299231444996),(352,8301994215349924561017),(353,103916265185332),(355,487342837693925947103844228761411939532866),(356,846774597487591476),(357,7933059331675972075653),(358,846777896022474804),(359,101716168220724),(363,170427993694255),(365,819741999438700567),(366,463924094107721783),(367,1116979577060253751),(368,1139533865390080096),(369,626472621138351249009753129081),(370,14228455545),(371,139102583947432),(372,569512871704852527901645709457),(379,101717107875892),(380,67102098400679855119319182),(381,842263300809064500),(384,959359090143961222),(386,117111478616185),(387,136904768168021),(389,8560280159231202107560),(390,139100905775156),(391,16644735144),(392,66526963793993),(394,4058752123908561289233),(397,4464589504579327418397),(398,136353669947512),(399,1013428127752904905),(400,16644735101),(401,9150485859658302169097),(402,557137400689973452212249198737),(403,860288146155643045),(404,75261831043600009631309847),(405,990909030103982132),(414,9187469457735715815476),(417,1121499673590530100),(418,117108525670452),(419,1139514621251829917),(420,1121496923536261172),(421,126457259958377),(422,136904768167988),(424,959359089606893629),(427,6308724767),(429,2150175606162685801750785601773590),(434,210014103363639),(435,9298118361792853803060),(436,1135033558257049705),(439,463924094107721790),(441,999920077985456290),(442,9298280526568509481108),(443,68010121084113462272213138),(446,959382182505422900),(449,56630687752223),(450,138555177050236),(451,1121500773102043188),(452,8744716073670656098356),(454,950348591616016516),(455,141304156979311),(457,9335088446873300566118),(459,2793793),(460,31435023117833409453539336),(463,9187469457733635440692),(469,954875284611965060),(471,963886878691368984),(472,120410818715796),(474,959367887646138420),(475,968391031027605556),(477,12618036868861837647879),(478,1013428127752904839),(479,1819630178432155703),(480,1013428127752880263),(482,1139514621251829812),(486,828762946817654836),(488,8560329705973928763527),(489,828762948495392820),(491,1022420481855488052),(492,1035941177416278150),(495,31133049917337438513209366),(498,436899746289270844),(499,1139527817807241268),(500,66526963810377),(501,968361341596360756),(502,6653437518339196800118881595760708),(503,7895638856394607075353),(504,77380587498732847335899188),(505,1139542110049198132),(507,7859249834636969582728),(511,12839492374438441811996),(513,15053020595190753755202),(515,123709756727431),(516,959359089606967348),(517,932334193106534532),(519,959348643239198748),(520,959348643239198744),(521,231451358846998),(523,12101532537847171063878),(524,7416419867933874888756),(528,227056064061513),(531,77380587498725151291490356),(532,1139537164662710374),(537,9335065929424986906676),(538,7261652348471514111895649307656295),(541,12101532538946816909380),(542,8523364151434700537988),(543,123160269340877),(545,1013427027301343385),(546,1724939137671037008),(550,7637744768020833730696),(552,8560239617486022017077),(553,9335065929424986906758),(556,828762947757178932),(557,71939277553794800009076881),(560,990910129816936500),(562,1585320400853246025),(572,66498779337645338905329716),(575,1764747918831550886079651322576900),(578,1008928926104912016),(584,138549740666941),(585,1040449725516685447),(587,21475344431),(589,1153060607123234868),(592,123709488275657),(599,1002816059322052934992117514246),(602,103366375317556),(603,60755311558117602966560900),(604,53332152868886),(605,9334881253798960111668),(606,1139538264241578036),(613,1044959371853865012),(617,9334737104521325355032),(618,8301994186211859808392),(620,633901772974222061043530793013),(621,138552828133500),(624,123314344747336099095494722),(625,117108525670534),(627,3579082721599223398417),(630,1044952223887433780),(632,140754199961652),(633,1040449725516734599),(635,5756068781163868618805),(636,6936736970222039244852),(638,626465669888815046177879900213),(639,1121476580557750324),(645,1139534415615705294),(652,1135030266232471708),(654,544992736026787920),(656,70126220888283629453606964),(670,828762947891413044),(676,1139547610023633044),(679,53330005188633),(683,950360687451996212),(686,136904768413748),(691,138546787024920),(695,7822090597270244720668),(696,1720511412533395518),(697,990909030104014900),(698,206716307038281),(706,4058752122259293847569),(708,1139547610023633084),(709,3579082725447514112020),(712,1135017065582633065),(713,5838921759),(718,127008023101641),(724,279253417023741974),(727,3800466175082166206493),(736,1153060608465920213),(737,1044949476249731207),(738,116558702518300),(739,7261558255355645797758816974585919),(742,37782953658532082238308398),(743,1639378441399410732),(747,626464157218677831915835392145),(748,138554371571884),(754,210013633912911),(758,131406069612745),(761,2515281262251981731506388558430236),(762,138555109081173),(766,495453689881542718),(771,13577272056596035665965),(778,8301994201055870820505),(794,1017933926738911410),(797,196819494297673),(801,8191322759755786788996),(802,549700692145365843257385468049),(807,136353669906519),(808,12101532526851584565256),(813,1135044007711178776),(815,954846144130785364),(817,4058752127208505458726),(823,1491011),(824,116560446799925),(825,463924093772029977),(826,1787965337157812228),(828,1769972931565568044),(829,1823994134176776196),(830,1842008532686258180),(832,980554900497293909559706402845),(833,25636298783),(834,1044959372659425413),(835,3547445),(837,21763099804354644795244548),(838,855785096552194183),(839,138552693194805),(840,3318029),(841,11275468849),(842,138551150108828),(843,193520556793885),(847,1002816059063739968965534875654),(849,3514649),(850,3547417),(851,3350811),(853,3514653),(854,3547421),(856,3547423),(858,126458065264742),(859,3252519),(861,123159530381408),(862,1139537163924217958),(863,1139533865389334624),(864,1783483730447679532),(865,1819630178432114717),(867,1842030525603495980),(873,14228455549),(875,8191322758108935544991),(878,3547447),(879,14942340130748496445506),(882,1139547610023682263),(886,8302016732800855900305),(888,3547457),(889,1135034664614502596),(890,6715317457704702353462),(891,3318087),(892,3318109),(894,3800421132487144710161),(896,3514697),(897,14647043593583743614985),(899,1040449724912705683),(900,14610298737421724516418),(902,92368775725188),(903,138548666638360),(904,127008023060646),(905,122060220833990),(906,1261048031395127301),(907,60477300727830),(908,1139532216055480348),(911,7382466615),(913,70125593703468927250251848),(914,1139528917520195732),(925,3383655),(926,3449191),(930,7464233776522854857858349510787138),(932,16912810069),(935,3481969),(936,126457260343401),(941,3449209),(942,1139534415078768788),(946,136904768413849),(949,3416373),(950,3137905),(951,120960574529683),(959,8301863588419735814289),(963,14363033768),(972,3800466180030908203081),(973,59847953106111429574983815),(975,116561654906933),(978,1139534415213011092),(983,6490633536406168440485859173646340),(991,1153058404073177173),(995,1153060607123661005),(996,12618473758708697120855),(998,138552693170260),(1007,2150116177182228783602249391816713),(1008,8302039254097997709509),(1011,5838725145),(1012,563003284634714141),(1014,8302025743298712567953),(1015,115460348701911729183047790),(1017,436900846270644241),(1024,9445872504003129614537),(1027,1035946125218201747),(1031,1139528917520195718),(1032,968389381894029367),(1035,1117012568181407864),(1036,120410952949910),(1037,64987400661665223802011784),(1040,8560289167529297346724),(1042,2941237),(1044,8560307180278673342613),(1045,1153045214564819104),(1046,463918595274366998),(1049,463924093772029974),(1052,27716804663),(1056,1585320400316342301),(1063,6490633543660572011995913402097710),(1079,3800421132488084480022),(1092,626467785619688874760287625378),(1094,66527433310268),(1096,959359089875525766),(1099,21475287057),(1101,8486484173537817460935),(1103,1116972980930379896),(1111,123323420585954960468361245),(1118,1819512527667970077),(1124,21542789175),(1129,27716804702),(1139,9445746393866841620625),(1142,792313664997628419433094897693),(1143,1002816059838593314594610159639),(1146,117659019255903),(1152,3383639),(1153,76473265944715673285705885),(1154,3383607),(1155,3579051193653321211912),(1157,279253415144636436),(1159,1071984270166614182),(1161,25636429886),(1164,120960709206217),(1168,77380587498732848208527522),(1171,62569327548896197049720968),(1172,1040455223410835663),(1173,3383679),(1177,224857241894961),(1178,1013428127148482695),(1181,8301863582922177691784),(1185,1121506821422514309),(1186,9298059801251722043479),(1188,1589821251701121029),(1189,56631359160400),(1190,129672347174268019105546306),(1191,12101528030949210136644),(1192,3416405),(1193,756683907134595081),(1198,9298194951023394299991),(1199,3514721),(1201,176478126587984),(1202,25233924169),(1203,1724931989905834064),(1204,468430992404103206),(1205,4026982422),(1206,846815369845845438140689137751),(1207,1139527817807634633),(1208,101715094208564),(1209,999917328266420359),(1210,25636356151),(1213,32989040074774),(1218,1040455223410417811),(1219,8302034753246612160657),(1223,1153060608666992819),(1225,226505905651792),(1226,262470492037476332793191841836),(1227,1540282755445891091),(1229,959367336615452819),(1230,120960709206164),(1233,8191322731717166416004),(1234,1139527817807241364),(1237,53332622688273),(1240,1044947826982305928),(1241,8043748802220925706402),(1242,833258850064728118),(1246,8302034753246343700625),(1247,5838864415),(1253,53332488413215),(1256,193520556703775),(1257,21542789182),(1259,1139528367697477686),(1260,554659404659050867546205044872),(1261,122060220833942),(1262,123159530176565),(1263,8228216247906159075487),(1265,4058752123908561289264),(1266,3449175),(1267,117112082866324),(1271,138548666081304),(1274,53329870970909),(1275,1819512529882685493),(1277,900819989153259574),(1279,1044959372659728548),(1281,3579082725447514095624),(1284,139102516387987),(1285,56631157776457),(1286,21475229727),(1288,3449161),(1289,36558131129543863999969552932295352328),(1290,3837359667077876072456),(1292,226505905651785),(1298,222122824515644),(1304,3514711),(1305,116558433525784),(1306,25636429918),(1307,4058752122259763609648),(1309,1139538264241840329),(1310,136903426236500),(1311,1139531116677685405),(1312,21475287088),(1313,1139532216055480488),(1316,328796859336409105),(1319,53331683164191),(1320,6510215199),(1322,1589827299619561545),(1325,8560284658432313163912),(1326,23689936956),(1329,436900847075967036),(1330,193520556802121),(1333,1950092727203127321),(1335,193520556818449),(1338,123709756727494),(1341,495449289015943193),(1343,544992731194376212),(1345,12101532540045925859396),(1346,3023201),(1349,138555177107680),(1354,27716411430),(1355,9150553435095270719608),(1359,16711753912),(1360,1139538264241578148),(1362,1396146123605008409),(1363,109960827248721),(1371,328795759824764945),(1373,279249566853939220),(1375,66527433646174),(1387,16913170553),(1388,126458065182804),(1400,176478999003198),(1407,47832782733343),(1409,138004548583588),(1415,14647012062339038109700),(1416,210013231210558),(1420,3023129),(1422,53332622934078),(1423,53332421550142),(1424,1396149973036507155),(1433,9150589481488032718968),(1434,74961333861926786544353400),(1436,24763662384),(1439,193520556744781),(1446,968389382095757447),(1448,9150553421901131186296),(1454,9298127387684947132540),(1455,13209454081026391023695),(1458,168797668150216573936684183442075429158916),(1463,990910129817288852),(1471,210013231112254),(1473,1819512527802261548),(1475,29059162171),(1477,74961592138865116760277112),(1478,968389382095954055),(1479,25703202876),(1480,999917329072046230),(1481,6308741180),(1484,60479448268848),(1485,9335169515514481582200),(1489,886432171444096440866301599782),(1490,122060219670551),(1492,20804198422),(1493,6510051359),(1494,238048428613670),(1495,14942340134597927993410),(1497,1819630178432172085),(1500,1008921229187940551),(1505,3579091732646768836616),(1507,1040449725516660871),(1509,34088887443478),(1510,96717976576180674074034180),(1512,968389382498754719),(1513,8560221605838304977032),(1516,1044949476249747589),(1521,6912720944),(1524,60479649857628),(1526,53198639737299335484866695),(1527,60479649480735),(1531,170427993546777),(1534,990910129816969369),(1536,9150566960191495512184),(1540,828762947890700311),(1541,9445872497402972487837),(1542,139104932864184),(1546,127007888842916),(1548,56631359045663),(1550,1139532216055169052),(1552,436900847076171798),(1557,69521167673658758919274630),(1558,1153045214430617760),(1561,210013633912863),(1570,227055460081686),(1572,824251101457080452),(1573,118211795796118),(1576,990909030104375444),(1577,69520245219352135872135336),(1578,57430765657770610532720772),(1580,120960574963781),(1581,120960709206212),(1586,495453140528119846),(1590,1540278906014588953),(1591,137454457340082),(1592,120960574963845),(1593,122060489285767),(1595,10330568523584068886553),(1596,175925551824927),(1597,12544222866020157857817),(1598,17181909193),(1599,210014103625815),(1602,202317388120111),(1603,9335169515514951745656),(1604,3837251568588969639953),(1612,129757943062724),(1613,130857387614409),(1617,170430141227033),(1618,8744801638765309755528),(1619,5838962719),(1629,28991873086),(1631,118211594543254),(1632,828762947891413139),(1634,21475328055),(1635,117112082899092),(1636,227055661408278),(1637,1035947774888738918),(1638,25636487223),(1641,25636429879),(1643,122060220809351),(1645,999917328669073543),(1652,8523395679382683246727),(1655,118211594215559),(1661,16711614633),(1663,118211795820692),(1665,1139528917520589001),(1667,8302016732800721682577),(1668,1139528917520195737),(1670,1153060607593439420),(1673,170434436251703),(1680,1657385142991790097),(1681,138554371571901),(1685,495449291633590334),(1686,2695489),(1688,1914090322020401200),(1689,119860593524904),(1690,950363987329343638),(1691,1139534415078768836),(1699,139104932921569),(1701,53332152868889),(1703,21475328031),(1706,1022438075987951764),(1707,193520556818509),(1708,16711606441),(1713,13577299091390355546160),(1714,1720435537305329726),(1719,122060220588179),(1721,23019184222),(1722,13577299091389214728261),(1723,999917329071923353),(1726,227054990057497),(1735,222108462866476),(1736,1860039978256883737),(1737,1071984270166999175),(1738,828750302635253896),(1740,1819512527668027438),(1741,7382482992),(1742,7859141725702904152197),(1744,32040113316021723254480940),(1752,53199193144132843315757192),(1753,9150301217023463555192),(1754,1139534415213011140),(1755,1139534415213011077),(1760,1842030525804879918),(1761,56631359160412),(1762,8560226109437932413073),(1766,27716804670),(1767,24764014654),(1768,33249297426093726723719216),(1770,860288145685758111),(1772,56631359103049),(1778,2150098843603716468584700197396484),(1779,25636487227),(1783,15089828501747556081668),(1788,47832447000596),(1791,9150598490336890331256),(1797,8264965591174996852832),(1802,3023169),(1810,8301863596116719902868),(1812,9150409306713055330424),(1814,9150287705672744869909),(1815,495453140125728785),(1823,463924093772226582),(1833,140754199961769),(1836,13577299091390355341329),(1837,21475344401),(1842,210013633888287),(1844,4058770142156972343376),(1851,1044962122310992038),(1856,1153060609606656157),(1859,202864056565808),(1863,1139523419156750481),(1868,139104932864201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2600980 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce42aa845d12d9 0x31434d86a51202 0xc641bd40a780aa 0x22bc26686a702fa) (w 0x257c37481930332 0xadc367876b0d56 0x59400f801b066e 0x238444e80a718ee)) (q (w 0x1f8c42880e50002 0xfc02a87c1003a 0x602a85270016 0x144c1e184f71035) (w 0x232c67f8919190e 0x2c1ce80190002 0x60de803f018a 0x246464383c302e1))) (q (q (w 0x6e0de80c5073a 0x6c465816d00a9 0x7608c800b0f82 0x355c3bb8c7f0be5) (w 0x12cc610872d1462 0x38fc29385dd188a 0x46400e80e1014f 0x18e4470889d092a)) (q (w 0xfc04588dd00aa 0x232c00587c1037a 0x11d400a401d8036 0x91c322879c820b) (w 0x19cc6058a6f10fe 0x153400b866b0a4e 0x232c04588dd00aa 0x2c3e0803f0036)))) (q (q (q (w 0x6f4289872d003a 0x200c0928224803b 0x154470889d003a 0x232c0de808b11ba) (w 0x2c3e0803f0036 0x66c094847e803b 0x38419b815f02ca 0x22741ee801d0fc6)) (q (w 0x2c3e08001007e 0x1a6c373801b1196 0x232c6648054803b 0x1bba0b6c01d0036) (w 0x17741218c7f129a 0x37bc33d852702e3 0x24ac0b68129023e 0x4470889d003a))) (q (q (w 0x232c04588dd00aa 0x1f040de803f0036 0x23840b8401d8016 0x265c33d867d1256) (w 0x24041dd889d0002 0x6f401f808b11ba 0x6c465801d0a3e 0x600587c100aa)) (q (w 0x3a3c2f984c90029 0x5b631c8495031e 0x5b4008811118a1 0x6a4227800d000a) (w 0x2142002c4df0016 0x118c21f800507ee 0x29bc2aa879d08ba 0x439685511aae))))) (q (q (q (q (w 0x232c045801d0a3e 0x1542a681bd0036 0x1f0447080c5007e 0x3122000c00b113a) (w 0x652002c20f076a 0x3630d86170866 0xb02008c4a102cd 0x1a9408c815f01ae)) (q (w 0x1ea400886250ec6 0x158a006c487001a 0x344ed401183a6 0x14fc29d826a801b) (w 0x36243800d0037 0x463c2845d0021 0x8aa006c00d03fd 0x147c1f4401d8a8a))) (q (q (w 0x1fac0b3808f0dae 0x121c41f884d0502 0x212415888471086 0x1c425408b801a) (w 0x210c04585750c36 0x342431182e28117 0xac4423861710a6 0xe4421d408b8116)) (q (w 0x57c06b8b650952 0x61c08c806300be 0x147c35287011722 0x1d8426f84ef09ca) (w 0xc441f4808f0ec6 0x21340b3846b12ca 0xac44238487107e 0x22c3e588430c2e)))) (q (q (q (w 0x290a045c00d1092 0x214c2438461197e 0xa043f5813f0c2e 0x34424884d0c4a) (w 0x211c04587a9107e 0xc140b3861b0562 0x5406384be801b 0x25bc5e88b4d003a)) (q (w 0x93a00ec4871012 0x151c0a781491486 0x22e24387130986 0x15142a38a4304a5) (w 0xd6c3e5408f890e 0x141c289883d1092 0x4640b4815109be 0x22c04784c106e6))) (q (q (w 0x2024426801d1086 0x344288487107e 0x10244fa87ca803b 0x259c732408b8602) (w 0x267426f846b011f 0x24425852d0116 0x743f5800d10a2 0x13dc40340c59086)) (q (w 0xc0420488910e1a 0x121c004875d1b6e 0x21220b3c00d10a2 0x279a062c167018a) (w 0x31425088490116 0x22e00e87eb090e 0x24641ce806d1485 0x21242ee8bef0d26)))))) (q (q (q (q (q (w 0x1fac004884b0942 0x34428808b003a 0x59e2358d2a818b 0x177406283631086) (w 0x335c28f80091096 0x3442884870116 0x9aa00ec01d0fd6 0x7442486e5077a)) (q (w 0x22c0068851090e 0x5ec06787ea803b 0x24425896b107a 0x124424384c10232) (w 0x212440483730a12 0x7400688510086 0x10c42484870036 0x6e0068851003a))) (q (q (w 0x177438f802f1079 0x3442880091096 0xbe083839e803b 0x1cf42da863b1085) (w 0x211c41e8ccd0ee6 0x2442585dd0036 0x244a021c00d10a2 0xd462a8355171e)) (q (w 0x8bc004884b067a 0xd6153800d10a2 0x1bc41bd83550009 0x34428822f0ef2) (w 0x1a5401d4005854e 0xd541078c531892 0xd428480050cba 0x177431c822f054e)))) (q (q (q (w 0x3442880091096 0x1600e80430c3e 0xca441e819f10dd 0xddc3d4822f1086) (w 0x15cc017833d0ac6 0xec4284876f039a 0x141a884910672 0x211c004884b1012)) (q (w 0x18e400688510036 0x1e1437e8842800b 0x74c00786930f52 0x3342b2856103a2) (w 0x141c286650a0e 0x6c42380091096 0xe62002c00d10a2 0x1d4423b83b312a6))) (q (q (w 0x1f1c0078d331086 0x1994066856108ba 0x3442880091096 0x1fac00d8847024a) (w 0x254c020400f800a 0x1244067401d8f0a 0xecc00e81d9006b 0x2442588430ea2)) (q (w 0x211c092800d10a2 0x26f401a401d8036 0x26fa020c0091096 0x3c00e80410d26) (w 0x34428801b108e 0x16a2007c0050fd6 0x67200ec35d025e 0x1e143e583370a6a))))) (q (q (q (q (w 0x1ea40ed802f03ae 0x214400d8847001e 0x3e00287eb001a 0xd44248847d0649) (w 0xd8c0f3837b0d26 0x211c34187790de2 0x19941c788530036 0x214400785630aca)) (q (w 0x3e00287eb001a 0x6c4238491194d 0x1fac00785070a12 0xa640fb4005800a) (w 0x289419d8331117a 0x1cb42aa84630dbe 0x13bc27288d30dce 0x212c41f884d1b86))) (q (q (w 0x3e00688510012 0x14424801b11ea 0x210c09d87ea805f 0x212c4048dd90706) (w 0xbc3e5883d0012 0x211c00288490006 0x10e00688510036 0x20f402186730f51)) (q (w 0x6c42380091096 0x3442880051092 0x157422884a28087 0x210c0a685b5073a) (w 0x1f2c28980431bb2 0x144248003005e 0x3442880091096 0x3072002c01b108e)))) (q (q (q (w 0x15744248067001e 0xe74002851f1a8e 0x3e00688510b6a 0x1ea4007808d1079) (w 0x211c004884b0016 0x2144002851f0036 0x282c425400f801a 0x147c00688510012)) (q (w 0x211c0078843000a 0x31f43e4400f8036 0x212c51a877313ca 0x147c00d88470012) (w 0xbe0068851000a 0x15642ad85b50615 0x3c0018849005e 0x3e002800d10a2))) (q (q (w 0x147c0078a0b1085 0x212c00d8847000a 0x1600688510012 0x14172400d8da6) (w 0x6e3108386801f 0x14422800f10a2 0x1adc0ae8662805f 0xc5c01d86c101d2)) (q (w 0x353c14c81b9065a 0x1fac3d48363141a 0x4640a8814b028a 0x3c42885dd109a) (w 0x144228023108e 0x1de435886a50de2 0x83201dc2d3146a 0x21343318587008e))))))) (q (q (q (q (q (q (w 0x28d43b9873d0bba 0x7f41a1404385a6 0x8bc1e983c504ae 0x211440483130c42) (w 0x11e0078851000a 0xd5402384970085 0x1de4378803b005e 0xbe0068853146a)) (q (w 0xd8c3f581510035 0x1804130837906aa 0x21442ee802f0536 0x1de43788847001e) (w 0x8c51a87750e9e 0xbe0068005108a 0xa6c300826106f1 0x16d451d82b28077))) (q (q (w 0x358c50688430fd6 0x1f2c6e080d48087 0x154c2e784eb0e8e 0x396c3c280430bf6) (w 0x195433286091092 0x211c42685c90cae 0x214c00288450046 0x34ca021c32d0076)) (q (w 0x213c1e1839b0992 0x2041a68dc507fa 0x11ac23188430b6a 0x117441f884d08d2) (w 0x19940ed856a808f 0x117434980471092 0x214c02185ff0c02 0x144228023108e)))) (q (q (q (w 0x10e37887a906f6 0x20fc4268167058d 0x1442280230bba 0x1f2c07f837a808f) (w 0x199463e80b31086 0x2c843528773109a 0x10c44b87850dba 0x257c0cf89690412)) (q (w 0x21443ba874f0eee 0x20f42ee8847001e 0x28d43bc86f1005e 0x14422802310a6) (w 0x11c4244043801a 0x257c017819f0086 0x28d43b987770e7a 0x20942c7402f801a))) (q (q (w 0xcb410283ad056e 0x195417a84c303da 0x1824308860f0afe 0x39c51d85d10736) (w 0x15743f580e902a2 0x17f41aa819f06c6 0x1d446a388490bba 0x214c00788510b02)) (q (w 0x21140068023108e 0x10e017859f000a 0x167c02183070f51 0x21140078851005e) (w 0x14187402f800a 0x11e00287868087 0x6d2033c0090085 0x792040c0930212))))) (q (q (q (q (w 0x2114017884b0012 0x11943a2402f800a 0x1b1c27082dc8117 0x14422883f109a) (w 0x9847438d628167 0x17742d180b30536 0x2cc6e785fe8167 0x17742d1883d033e)) (q (w 0x10d2059c46b1096 0x1cec40482591baa 0x2652062c5ff0e96 0x1d4c4af80c508ca) (w 0x168c41f884d0bfe 0x316002884508d6 0x13841b783550035 0x211441f884d0d8e))) (q (q (w 0x2ce46b1401b800a 0x31400d829b04c2 0x54442585dd0b46 0x1fac0f2801b8166) (w 0x211429685230a56 0xf62059c51f000a 0x67a062ca75080e 0x1cec6e68355086a)) (q (w 0x74c4c340cd8bba 0x3343a58d210f0a 0x14dc3f580c51a66 0x168c1ee851f086e) (w 0x1bb2066c84b0bba 0x74c26485630fda 0x12b428f87eb0a72 0x341c2b040cf9092)))) (q (q (q (w 0x214c20a86650dca 0x33c29885cd132a 0x1e1412f86790e52 0x213469086050bfe) (w 0x33e424851f107e 0xd541b182b9033d 0x17743a5873b1b9e 0x199401a87ea81ab)) (q (w 0x158c2b081d303b2 0x3484067878508ba 0x212402180cd01aa 0x168c017851f0166) (w 0xd6033884b0bba 0x764332849106f5 0x34ca059c5630ac2 0x2cc23e8477018a))) (q (q (w 0x18644288d210f0a 0x1de43ba86f10e9e 0xf7400288450cba 0xd6442585dd0b46) (w 0x1d3c4af808a8167 0x18e46f387750eee 0x148c29580430006 0x20fc059884908d6)) (q (w 0x168c28f8005108a 0x3742045c84b0bba 0x17742d183610532 0x1812066c84b0167) (w 0x35414c8d210022 0x17742d1851f0fd6 0xd406688491096 0x4601780670116)))))) (q (q (q (q (q (w 0x19c425829917c5 0x22c01a801106da 0x1302008c02f00ce 0x3442940358462) (w 0x1043498be28117 0x183c30e80348083 0xbc28f8005108a 0x2144008884318fa)) (q (w 0x1043f540cd801e 0x157427f819f0292 0x18e430f86690996 0x147c2608cd7006a) (w 0x16d4033884b005e 0x2144008884318fa 0x2122020c0cd001e 0xe6c3f581c50a5a))) (q (q (w 0x147c0388973051e 0x250c013882080cf 0x3292038c3a10b6a 0x1c42bd89b3004e) (w 0x19c1c683a10aee 0x334020848f091a 0x210c00788510b6a 0xbc28f88090022)) (q (w 0x460028845054a 0x187442986650f7d 0x8a013c005108a 0x2c64690402f8c3e) (w 0x239c08c878502c2 0x210c44d8d33098a 0x2442585dd0ea2 0x312020c82b0ad2)))) (q (q (q (w 0x1d22038c009081a 0x211403880410cca 0x1442282a5000a 0x211401387a901c6) (w 0x142c3a44027800a 0x211426780470a7e 0x592020c011000a 0x38c0328d211632)) (q (w 0x74c0e887850f52 0x20f2023c005108a 0x13c43bc87a914d6 0xd8c310891312e2) (w 0x21142ee80470fd6 0x244258623000a 0x1d442af88430c56 0x4402080270012))) (q (q (w 0x9e002884503ca 0x9c008850d0115 0x17fc5428a64804f 0x1fac059801a8083) (w 0x177428f85231bce 0x244258a351866 0x24ac3ad896510a2 0x211c421872d0e62)) (q (w 0x6e00288450046 0x1cb400d892b0bc9 0x210c00884df14ca 0x10c004884b001a) (w 0x326200dc0271092 0x147c63d80350722 0x17740c2821f12a2 0x16d442586270c92))))) (q (q (q (q (w 0x67c30c88510012 0x6c26f884d107a 0xb9c42286390f96 0x142a680110a32) (w 0x16d4310855c804f 0x1401388450036 0x9e002884503ca 0x19c3f581cb0545)) (q (w 0x4cc10f87850a5a 0x145428185b509be 0xb9c2ee8011004e 0x212c00d8003000a) (w 0xd600788510012 0x67c3f5815101cd 0xb9c28a803506c6 0x9c00788510006))) (q (q (w 0xe00d8011000a 0x211431085b50699 0x1ea40f2801b000a 0xe00288450006) (w 0x344298e9903c9 0xc4248005108a 0x13ec28540038036 0x205c0048cca800b)) (q (w 0x148427c8188801b 0xcb40b58d7d03f2 0x15342d6835f06f6 0x1d8c378875900d2) (w 0x108435e400f8c4a 0x169c3128759001e 0x20b2007c3dd0006 0x17742c240118256)))) (q (q (q (w 0x9e21088dc8037 0xc3ce89b50efd 0x5ac0134035853a 0x48c1b5890a804f) (w 0x1dc035889e8087 0x11e14a80b10006 0x1ed2032c10b0595 0x1a40c440678c32)) (q (w 0xa038c4ad0e1e 0x1bd4439408b896a 0x2ce30c88728163 0x3164658a0b11b9) (w 0x21040318b0f04fd 0x1a8c4af816502be 0x10142068516819b 0x356222865c819f))) (q (q (w 0xe1c0ee814702ad 0x4c67d40e383c6 0x18840c140e78006 0xc07388a70b76) (w 0x7846ac887481d3 0x231431182350f6e 0x3a4463888b0012 0x394a074c00301ce)) (q (w 0x21d400188c30cca 0x1edc07380e907de 0xa074c623046a 0x7e400140ff8482) (w 0x3cc15581ee824b 0x4e40a1889e81e7 0x4ee67d80028273 0x22fa0a2c419096d)))))))) (q (q (q (q (q (q (q (w 0x1bc0014147947a 0x536005887080df 0x7720abc23d0005 0x31c4d9415d8e0e) (w 0x31e1e584871a06 0x23720b0c0091189 0x1f020b4c5a30b4e 0xf3c00a416d8c2e)) (q (w 0x5f66ea820e82e3 0x17120c1cdcd0eb1 0x22a20c2c7d900d2 0x12fc4d180c71b6e) (w 0x2292063c48719ae 0x1a44eb41878c32 0x186443f419390ea 0x6665818654832b))) (q (q (w 0x15ba044c0230111 0x151c66d419d881e 0x6a635e8392833f 0x342098c1cb0261) (w 0x5c44440d1802e 0x6e623887f2836b 0x18bc0dec3090005 0x7361508002838b)) (q (w 0xa0ecc1f30005 0x16ec00141e38b6e 0x79e2d6800283cb 0xa0f6c5b90005) (w 0xbfc00141f38b66 0x7e614f800283ef 0xa03fc07f0005 0x21400140838106)))) (q (q (q (w 0x1e603c8002810b 0xa03bc0770005 0x1cc001406b80d6 0x7fe17e800280e7) (w 0xa104c2f70005 0x844001420d8466 0x8461098002841f 0xa109c2150005)) (q (w 0x86400142158436 0x7d60fa80028433 0xa0fdc1fb0005 0x85c001407d80fa) (w 0x86e1678002842f 0xa009c0130005 0x8dc001421f8472 0x8a611f8002844b))) (q (q (w 0x29a001c23b0005 0x4942bd40a78046 0x8be0de862c8457 0x18b2118c08507f1) (w 0x3c35f42338026 0x188445f400f895a 0x83466081dc846f 0x8360ff807900de)) (q (w 0x121c1d2810b0951 0x8e62028b9b117e 0x8ee45a85410fed 0x22c43ce83230ca1) (w 0x8f4696819a847b 0x85c176419b8f3a 0x2ec02480b6847b 0x5dc0a081dc8093))))) (q (q (q (q (w 0x184405f40b79b2a 0x46417982f106aa 0x24ac4808219188a 0x50603488a4817f) (w 0x77211fc07f02ed 0x17b422583d117b2 0xf2464d85ab0ada 0x93e0f1822e8483)) (q (w 0xa12fc10b0c85 0x30ac6254261852a 0x15b40fd868484d7 0x794119426d83ce) (w 0xdac09187168467 0x147c1028ba284eb 0x1cec4958a350fde 0xea41db42798bba))) (q (q (w 0x2de6ce80b684ff 0x40e08182010599 0x2672140c1f7153d 0x2e405a81a3034e) (w 0x68e243826a816b 0x12e025804f1895 0x86c155812503dd 0x3fc1138156834f)) (q (w 0xbc41938228844f 0x83c12b422985e6 0x1cec2e38dcc84d7 0x49422c428f8bba) (w 0x235425680368537 0x382c0be4037849e 0x5f6413820103fa 0x382c1a183d30789)))) (q (q (q (w 0xd220fec82702fa 0x1fec0be81fd021e 0x244678a0b0a6a 0x12b41708a9f1152) (w 0xa3c373824282fb 0x4a408f867b03fb 0x42c3ed83df0232 0xdc3dc88d1111e)) (q (w 0x2a7c45483b30b46 0x2446784ad05c2 0x355214fc01902fa 0xea4314857f0c92) (w 0xa7c0fd81e30d0a 0x175a14fc4ad05c2 0xa8628981cb0516 0x1f6c1ef88ef03f9))) (q (q (w 0x1d2c69087950542 0x1fec705828f0d36 0x1774505851f0a6a 0x1ee44688827111e) (w 0x168c25682e1006e 0x1ac5f642a18766 0x7740e680950547 0xa960e5899b0c8a)) (q (w 0x7f405e8129095d 0xa943ed811107be 0x382c3ca828f0d36 0x14d406b87fb1912) (w 0xa7c50582a10a3e 0x22a42d183b302fa 0x209c44782e1153e 0xdc3dc84ad11a2)))))) (q (q (q (q (q (w 0x55a0bec009119e 0xa1410f41fd8452 0x7dc0be422985da 0x2540e6827682fb) (w 0x7d42bc428f83ea 0x1e40ee41f58ba6 0x8340bb429f80de 0x1ac112420d83fe)) (q (w 0x19ec5d942a1842e 0x85c0a9853c854b 0xdc46142b18412 0xad649984028567) (w 0xa9212ec25d0c0d 0xa96169866f1642 0x45215cc6130591 0x28400a41158436))) (q (q (w 0x12602480b9012e 0x12423e84770029 0x286102821e8093 0xa3a15dc29d1cb1) (w 0x814130428f8ba6 0x7440a2893a84c3 0xbac1428224828b 0x55c02b8226857b)) (q (w 0x9dc212848080af 0x9de04a80bb089a 0x572159c2b30f71 0xf240f982310742) (w 0xa7a0aec711042a 0x6da09ac179026a 0x73405d41b78552 0x1e6a0f9c1cb012a)))) (q (q (q (w 0xf5410a806b029e 0xb062158d228463 0x20a2162ccd703b9 0xaa431a42c787ae) (w 0x1ac03b81dc8597 0x77404b82a280ef 0x2dba032c065002a 0x2a0c0ee839101f2)) (q (w 0x52c26383ad07aa 0x9b40ee40f9890e 0x7bc1008b5c859f 0x8241538367079a) (w 0xba436b42018562 0x331a168c24d0396 0x5216ac487020e 0x33340f842dd947e))) (q (q (w 0x1bdc1f642e18b7e 0x7dc0ff87c085c7 0x964156826a85cb 0x59a12cc2ef05e6) (w 0x92a135c52b0bc2 0x385415d424b8a56 0x6f431542e79cb6 0xbae0f2822e85d3)) (q (w 0x96a178c8710f5a 0x2eb212dc6f10d0e 0x19845cc877904f6 0x9ee1af852b0bd2) (w 0xbd639c874316bd 0xbde00b866b1815 0x1c9c2aa8dc114b9 0x13d4295845f04f6))))) (q (q (q (q (w 0x284a13dc35f0be6 0x22c43ce832308da 0x1e74168880285fb 0xc5428f852d052a) (w 0x1774458816713c6 0x90a168c01711ba 0xbd437c82ff8de2 0x105a17ac5f309ea)) (q (w 0x1b5c3a683ad1422 0x105420f8b330bfe 0xb441b1880305ea 0x23740f085dd10fe) (w 0x121c44e88e1031e 0xb46458846b117e 0xf3c263826d16a1 0x200c5998a3f002a))) (q (q (w 0xd7c13d8a4f082a 0x2274470818f0c72 0x11ac31088bf090e 0xb8c6cc427b9162) (w 0x1cc42f18bab1422 0x2ccc6ab81671006 0x11ac47084ad0a3e 0x28441f642e3882a)) (q (w 0x27444fb87310dee 0xc06235852d1756 0x28fc0b8c1710dad 0x106c17183011006) (w 0x12b413585f3082a 0x121c44e88e1031e 0x1f0416885811162 0x9ae31c88bf1a12)))) (q (q (q (w 0x774295823105f9 0x137c20a82390be6 0x2274470818f0c72 0x8e645f8d090f82) (w 0x266c11c8b3302e1 0x9ac1b18803147e 0x18e4168827b10fe 0x22fc68487c1090e)) (q (w 0x115c2a541718c42 0x8c403580f900b2 0x138c085815307aa 0xfb410c839116de) (w 0x90c4ba86f710fe 0x2374378892b1422 0x252c39c872d0e62 0x1324291855505fa))) (q (q (w 0x22c423581710802 0x23842a684df095a 0x188445f8d090f82 0xf5427184a480b3) (w 0x15b417b82130b32 0x22c402c859f02d2 0x137c45f84870002 0x252a02cc6210a9a)) (q (w 0x1ae23582f50a46 0x1b5a07cc46b01a9 0x21cc0fb81511a6a 0xeb407c835506be) (w 0x1d343fb8a11082e 0x39a42ff851f0a5a 0x221c45d806b083e 0x63c31c88a508d6))))))) (q (q (q (q (q (q (w 0x1640048ad90316 0x2f4c00a406b8c42 0x240a07cc0171366 0x2ec1fe81f90856) (w 0x3e404b847b03e6 0x20c3fb8a3f0396 0xb9c3da879114f6 0x21cc316835f037a)) (q (w 0x2b64035828103ca 0x137c31080590012 0xa5405a406b802e 0x28dc0288bb90ef6) (w 0x1eb41af88110036 0xe8c0f1862d03ee 0x1eec3d985dd08d6 0x147c24380090a9a))) (q (q (w 0x4342aa401b8096 0x99c625405188d6 0x1442aa83ad0e72 0x113c16e405188d6) (w 0x29ec40880978fea 0x14445588710bba 0xe8c0f1862d03ee 0xe4428f84870012)) (q (w 0x246400dcd090036 0x316c4ce880f01ae 0x137c02c806b06e6 0x3a3c3c8406b802e) (w 0x151c5cc8015053a 0x77205aca3f0a3e 0x183c0fd84c10292 0xe6c2e88a3b0afe)))) (q (q (q (w 0x1f44a140bb92e6 0x26cc25f848f03ba 0x28fc05a89730176 0xd7c56c8a7b0fee) (w 0xa0412788730f6a 0x240c585a3114a 0x1eca03ec0170b3e 0xa9205ac7bb0b46)) (q (w 0x18c1af86f10dba 0x2f0c46c88790e72 0x2ee23585a30aaa 0x29ec40883a3012d) (w 0x2ec45588710bba 0x147c6848487016a 0x35c0fb80391232 0x316c4ce862d101e))) (q (q (w 0x1ac2cf807d06e6 0x137c31080590012 0x3343774059802e 0xe8c599406b998a) (w 0x25e091897a80fb 0x30c04840bb866e 0x90c0af84af0d22 0x1bc435286ad04b6)) (q (w 0x2f0c39c805f00c6 0xcdc0708ab70aaa 0x2324662409188d6 0xcdc6bb887f01f3) (w 0x77424988dd00fa 0x27d4401848701ea 0x147c5c5887e80fb 0x2384458809100d6))))) (q (q (q (q (w 0x1f040008337113a 0x129425180d700fa 0x22fc24387e318e2 0x42e00088b080fb) (w 0x13bc03e410d82d2 0x16426f87e309d6 0x51c07c80b080fb 0x18843eb83370316)) (q (w 0xcdc38f40b180b2 0x2a448c81a2828f 0x94466240a989ee 0x93c0544149866e) (w 0x2c4243899d18e2 0x137c02c807d0012 0x1f60f3857880b3 0x2a2a058c0590181))) (q (q (w 0x93c3e1415383ca 0x22cc46f85a300a2 0xe4406b81530c3e 0xdcc62d899d0a3e) (w 0x5c004854d09be 0x164058861f0d1e 0xd5412c8d8e80a3 0xab41774059802e)) (q (w 0x2c600b8dd504ae 0x5c63ee81010f75 0x520d1c54713bd 0x5c51f8e8f0446) (w 0x267463880a883e7 0x233a054c009090e 0x25c43b41fb8852 0x23443dc81f713ee)))) (q (q (q (w 0x68c6a3862d0ff6 0xdcc62d851f03c6 0x78c6a34097802e 0x25e04b88b70433) (w 0x6f45fe8c0d116d 0x18e41ff86f9012e 0x80c0c7805109be 0xd3c147409780a2)) (q (w 0x8c63b88a348447 0x1dc0ee803104ed 0x175c0d882a302fe 0x7341a782470396) (w 0x25a018c017012a 0x51c43940958c42 0x1f5c60681f715b2 0x2413780a9116e))) (q (q (w 0x83c05840978c3e 0x2a60d782f303ea 0x14426f8621012d 0x14fc3f04095812a) (w 0x93c04a409798b6 0xd7c4fb8bca812b 0x335c43f81190a3e 0x77421e86f9178e)) (q (w 0x18e46db8a0907fe 0x22fc243818f11c2 0x2c6028809511aa 0x26e6db814b0135) (w 0x20e41af86e71765 0x2c446e809b10fe 0x238431c83ff0df2 0x14446a88bf031e)))))) (q (q (q (q (q (w 0x188404a80c1012a 0x15041ab88028137 0x2c63f183370a3e 0x21fc6b784fd046d) (w 0x51a05dc8030176 0x21fc46e81478bba 0x1f8c27e817b130a 0x1f8c3e080bb046e)) (q (w 0x235404d80b18162 0x254060809500a2 0x52e0ed823e8177 0x14ec29f822d046d) (w 0x21fc07c88dc82f7 0x121c2298d770926 0x1f8c0bd8337117e 0x2ec04d817b8c42))) (q (q (w 0x304028809511aa 0x7e46d84051812a 0x26e2ee80d4812b 0x2ee2438ce9059d) (w 0x3561ca8063120d 0x1e74191846d1405 0x18c3d7417f9162 0x96c0b28207023a)) (q (w 0x1a94378846b0b16 0xa920d7ca650e72 0x3941af8ba9024e 0x299439c86f10dba) (w 0x227446a88b1035e 0x8da0d8c05111c2 0x1f040d8822d8002 0xc6406187de8363)))) (q (q (q (w 0xe042c5816504fa 0x3841bd80ef032e 0xd1c49040c3866e 0x9342a3806503f2) (w 0x72c2898a3f0062 0x46c40180c1002e 0x90c335867b017a 0x1ce4378889d11c2)) (q (w 0x14446a88b114ca 0x162c0b2803d00c6 0x1ab406187e302fe 0x1ce437886a50d0e) (w 0x2354458846b14ca 0xc602888e1113a 0x28544cd82cf0219 0x58c09080451006))) (q (q (w 0x36c5e6803900be 0x1f8c43f803101ca 0x1a9434386ad0186 0x11ac53287390de2) (w 0x238444e88d51162 0x6c4116823700a2 0x21046d040318f82 0x1ce4077837b0aa2)) (q (w 0x1a8c352876b0dde 0x95a01ec3370d3a 0x5c1a34045802e 0x19600b83c480c7) (w 0x26ca05ec0170815 0x5c23c40db802e 0x3be00b8dd481cb 0x175a08dc017084d))))) (q (q (q (q (w 0x5c1424121802e 0x65e00b861482ff 0x97a063c017018d 0x5c15e41b1802e) (w 0x5e00b82288473 0x2c606080b10061 0x1e9404b8cd709c5 0xc428688bf090e)) (q (w 0xc606080b10c42 0x32fc40c829104a5 0x3d414f40b1890e 0xe6c52d88008453) (w 0x22fc09f80b0847f 0x187c310880311d2 0x23543f1803113ea 0x8fe0f6823e827f))) (q (q (w 0x4fc30f817b11d1 0x14b4047413f8062 0x5cc078829e811f 0x342406040f182ee) (w 0x188409f8031117e 0x18c0c080448063 0x76413b413f812a 0x25409f8063039a)) (q (w 0x11ac60c40638126 0x4fe45c88a50fee 0x21ca077c0ef0151 0x22ec44381f7035e) (w 0x2430f88de82e7 0x167c0fb81fc82ef 0x162c00d88790232 0x128c0258cef035e)))) (q (q (q (w 0x144c40780d70362 0x30c3ee8487134a 0x11ac35288930de2 0x299439c86870d5a) (w 0x189a00dc00911b2 0x6c0bb404b83c6 0x6e00486211172 0xeb41488c591505)) (q (w 0x4645088c4b197e 0x11ac532858b0e62 0x53c05840c3890e 0x7843e7414f901e) (w 0x78443941778cde 0x5de33781770e4a 0x16f40f8835f0135 0x30e2d180c282f7))) (q (q (w 0x5cc439811904f1 0x29940f0872d0b16 0xc402880c3110e 0x12b423585a302f6) (w 0x23c0a887c48187 0x26743928719197e 0x9e43964173890e 0x5cc09f8a6502a2)) (q (w 0x35c070817703ee 0x168c0bd80090186 0x144018801b08d6 0x12a00dc621095a) (w 0xc400d804b8cd2 0x53c519401b8a9a 0xb943d681470f42 0x11ac04787a30276))))))))) (q (q (q (q (q (q (q (q (w 0x14401880090f76 0x6e00d89ef0036 0x1f52028c19f0179 0x24455814f028e) (w 0x177453d87f50062 0x23e01880091156 0x21c2061c1f70275 0x1e7c01880c3011e)) (q (w 0x1534025801b0f66 0x2c43fd401b8062 0x1b745d48bf70232 0x21dc467835f1976) (w 0x4ec0f181f71a8e 0x12e10c87b90012 0x12c0f18d4713b9 0x6c10180310036))) (q (q (w 0x188445c401b8062 0x23e51e88728097 0x6e00d824f0061 0x2c605e8143197d) (w 0x1c4a05ec3371989 0xa440da80db0892 0x25bc1ce8919031a 0x2402580c3890e)) (q (w 0x12e018801b03ca 0x2ea43eb811903e5 0x1bc436e8791017a 0x244c6cd8779053a) (w 0x794061835f0bba 0x4fe31080310036 0x18843da8a7b0fed 0x794061813f0bba)))) (q (q (q (w 0x12e025801b0062 0x79402580c313b9 0x6c0a980310036 0x794061404b8062) (w 0x6c01882810ce2 0xc400d804b02a6 0x6c01881e5015a 0x6e018801b05d6)) (q (w 0xc63fe89f50fb9 0x238431d82ff0e85 0x14cc36f801b1196 0x2ac46e88b11416) (w 0x238400d88cb11d2 0x35d44a7404b913a 0x1d0439d87010e96 0x1774025858708ce))) (q (q (w 0x22c410e810d0766 0x232c47480ab11ba 0x410e404b8036 0x12e474804b0036) (w 0x12c2978a0b0215 0x23a4055821d11ba 0x12e30f801b1196 0x264a03ec56d00f9)) (q (w 0x1a02055c22108c6 0x5bc0b2870314aa 0xf7c08f80e10a4e 0x363c2f38296815b) (w 0x18433a867b0d82 0x258c05e405d80ba 0x1e6c0d681dc80c3 0x2e44ec84470892))))) (q (q (q (q (w 0x1fc03181f90426 0x40409080a3039e 0x1e7403087e30a26 0x26ac46e88030232) (w 0x376423581910972 0xd7c293804b1162 0x6c46588e9043a 0x23a410e80010a9a)) (q (w 0x149c0a440018036 0x630f800080c7 0x155439681ff017d 0x376446e846b0a4e) (w 0x22c4000887f0096 0x6116801b1196 0x30b43e38dff0905 0x44c06085070ad6))) (q (q (w 0x1f8c00e880303a2 0x446a801b1196 0x10743a2407f8096 0x158c22e894f0bfe) (w 0x14bc29986fb0e96 0x5a42ee84210a3e 0x141c0b588dd018a 0x22fc03f86670c72)) (q (w 0x74444e88b1005e 0x232c3f1801d1006 0x446a804b0036 0x193c0008054803b) (w 0x21fc00d88cb003a 0x15ac6168c00803b 0x36cc26a402f8226 0x199c5048255053e)))) (q (q (q (w 0x110c28481d7005e 0x12c00088d5003a 0x6c43f88cb05be 0x8a405b401d846e) (w 0xbe0ff81d11c4a 0x6c4658001004d 0xcdc06488b10dce 0x22fc01788030fc6)) (q (w 0x446a801d0096 0x2dc0ed879d0182 0x7402588bf03fe 0x2bfa013c00111aa) (w 0x9c14f80f5006a 0x6c46587e3066e 0x22fc017880305a6 0x12c00088d5003a))) (q (q (w 0x2dc09b829e804f 0x22fc01381d701e2 0x740ff800111aa 0x235403d86210096) (w 0x611b804b0002 0x763ee8dd90fa9 0x1e5c3ca8dd90f1d 0x37643d940278f26)) (q (w 0x21c40568878805f 0x149c337814910f6 0xd403187ac806b 0x4443b4035803a) (w 0x22a402ac8cf0097 0x6c07480350566 0x1eea01ac0010012 0x12bc02c402f805e)))))) (q (q (q (q (q (w 0x7dc277803d14c6 0x2444988d90122 0x47c08c8dd9066e 0xf629381c30252) (w 0x594457801f057d 0x1dac34d872d056e 0xcdc1188d7311a6 0x149c0e1811f01c2)) (q (w 0xf444188ad1156 0xd4004802f0012 0x6c0748009003a 0x5f401a401f8002) (w 0x400d80e9003e 0x2430f895c803f 0x80c00d80330002 0x9a00fc001003e))) (q (q (w 0x376401881cf0372 0x2400e83370a4e 0x7c00d8235006e 0x1d94438402f8002) (w 0x2a9c71780610b3e 0x1fd42ee81cf004e 0x149c4fa802f1156 0x40048037003a)) (q (w 0xbe00d801f046a 0xd63b2813d0419 0x11ac018806110f2 0x149c00080091bb2) (w 0x2400e801b046a 0xc600d82350002 0xf600d80630469 0x1fd401e803510e1)))) (q (q (q (w 0x8d400e803113ea 0xdc00080090036 0x6c017801f046a 0x6c0748032803b) (w 0x122c088401f8002 0xe7400c84a30956 0x19bc05587090cea 0x2443c887b02b2)) (q (w 0x139426f802310e6 0x3640948be909de 0x71c43c85dd0386 0x134a017c0010012) (w 0x2400d81a90016 0x400488df0002 0xd7c5788cc48063 0xbc01883370bba))) (q (q (w 0xc600e801f0a4e 0xc4439814d0f59 0x149c01183dd005e 0x200fc01d003e) (w 0x7e00e801f0502 0x7a017c1e50389 0x19cc3e7401f8c3e 0xc614080090fba)) (q (w 0x1f64011800b0fad 0xc430f87a10036 0x6c3ec801d0002 0x5f4137401d803e) (w 0x230c0708df910ee 0x187c000801b0566 0x303200ec01d0fb6 0x864137401f83ee))))) (q (q (q (q (w 0x7430f854d0002 0xc607488cc803b 0xce0c6806d0029 0x90c4cb87150cf5) (w 0x1cb437886a51202 0x149c04c85550e72 0x2446c889308d6 0xa046a58878806b)) (q (w 0xd600480351156 0x7242358a510ff9 0xa7c54f81791156 0x1eec0b881bd1412) (w 0x2446788df006a 0x4640774035831e 0x88c3f380a70fea 0x17740c78e2f0f1e))) (q (q (w 0x220c33988710a4e 0x29a01bcdd9115a 0xd8c3fa80a90232 0x63c01b85fd06aa) (w 0x19cc43885270bba 0x78c6ec88ad1106 0x19cc6ec887103ee 0x22a40be804a806f)) (q (w 0xc400e8035006e 0x9ba01bc01b0002 0x7401a8037128a 0xde00d80010062) (w 0x1a7a01ec18f014d 0xcbc4fb86a500ba 0x29bc0dc8739066a 0x4c41ce80328097)))) (q (q (q (w 0x47c02587890067 0x19cc293887b007a 0xf201cc0390cde 0x19cc01c887b05b6) (w 0x144c15782810cde 0xfec4d881048073 0x31b444b83ad0f2a 0x241408b8a310dce)) (q (w 0x328c3fd851f0db6 0xe443b8383011a 0xc428982af00e6 0x414081e50036) (w 0x128c30786f28073 0xabc039839d07fa 0x11742e1403d83ca 0xdd406b84e30b16))) (q (q (w 0xf426f8511073a 0xe413788810256 0xd401b81e50502 0x400e801b0062) (w 0xaec3b681b2806f 0x17742cf87f5004e 0x5e431681c903aa 0x28240de8101053e)) (q (w 0xc401a80090f66 0xdc1598001003a 0x11ac3cc40278036 0x396c019877a8073) (w 0x1e8c6b287790de2 0x8bc2ee838306be 0x79414082af05e2 0xd42898dd9004e))))))) (q (q (q (q (q (q (w 0xacc000801d0062 0x3c2013c01b006e 0xba019c1c9026a 0x22ca017c7c30cd2) (w 0x2014294802f0072 0x1f0c32d81010066 0xd401b82b3004e 0x6c0008031003a)) (q (w 0x2433981a8804f 0x401880231182 0x37640d4402f8036 0xa0445240338012) (w 0x230401789d70066 0x6c00080310046 0xc40118027116e 0x6a2017c01b0002))) (q (q (w 0x23c46080091066 0x400d80310046 0x1fdc0e480f08067 0x6f40198119025e) (w 0x23040c4808f003a 0x400d80310046 0x8c01388b7005e 0x9e00d80010062)) (q (w 0x17040d28c2d09b1 0x351c332850d0b12 0xe142a48159005f 0xce000801d004e) (w 0x229400f801110e5 0x242a681fb18fa 0x9c1c28665003a 0x401880230066)))) (q (q (q (w 0x404017401f8036 0xba2017c3850a92 0x7c01781890cca 0x400d8027070a) (w 0x630d861f003a 0x77200dc6bd11bd 0x64c440401d99d2 0x2ebc09686de803f)) (q (w 0x772013c8410d2e 0x11ec082402f8782 0xd604481f08067 0x229a01bc089118d) (w 0x123c18f40398282 0x2c201ec59d0482 0x9fc2438107034e 0x1184148804b8002))) (q (q (w 0x45202cc00103be 0x402c81df00d2 0x86c09d88b080bb 0x84c48740618002) (w 0x34ac46e85db03ce 0x11ac2938dd906be 0xcaa031c00100ca 0x21fc03188d50a0e)) (q (w 0x7bc1668061049e 0x49410d84590aae 0x2e000800b020e 0xd7c293832d1725) (w 0x174005823480c3 0x2e00081df00b2 0x90444083690635 0xd1407d8b8d0fca))))) (q (q (q (q (w 0x121c4728cff02b6 0xb2a02cc001119a 0x68202ec0450002 0x2202031c35f1226) (w 0x24ac031806d8402 0x1642c886250eb2 0x2c3e188e5119a 0xda455f40598002)) (q (w 0x352c00f80070036 0x12b400587c30a4e 0x32a02cc00100b2 0x290416b82d91642) (w 0x1d8c37886dd0d4a 0x1ee1af8625111a 0x1f94459859100da 0x1f0c46681eb0942))) (q (q (w 0x235c00588e51142 0x6aa02cc00100b2 0x1d644b2406d8b42 0x6c60a8d7d1166) (w 0x16409584ad00da 0x4092800b0f86 0x29fc10b8c0880db 0xcb406b836706f6)) (q (w 0x1bc4104808b0536 0x1c1b486250ec6 0x164256806d003e 0x166000800b0f86) (w 0x7b41e5807307f1 0x1b6000839d02b6 0x161a039c35f0305 0x1b7439e82d9174a)))) (q (q (q (w 0x23b203fc7790ee6 0x2c4424d87a11082 0x188c3dc866b16fe 0x41af87bd010e) (w 0x104404b8cd6810f 0x121c04387a50a0e 0x1d8c37880690f6e 0x1d844af87591256)) (q (w 0x1b43d9800112ca 0x2c02c80690f6e 0xac4208829a810f 0x1edc04387ad0412) (w 0x402c80690016 0xa343238c6e810f 0x15ec0d180bb0556 0xd2c2b6808980fa))) (q (q (w 0x1fd43ea831b0b3e 0x22a4335854f0936 0x22b424381250c46 0x31a046c00100da) (w 0x1e9428380fb012e 0x164000808d0a9a 0xb84031408d810e 0x1a431287591256)) (q (w 0x19ac24d87da80c7 0x1cc3ee408f8002 0x7ac0ce87c509e6 0x2fdc031808f0f4a) (w 0x1b7449582e100f6 0x125431287630eb2 0x19bc24380690c46 0x1642d3800105a6)))))) (q (q (q (q (q (w 0x34a039c087011a 0x824158829b076a 0x2892046c001054e 0x1f3c14c8027117a) (w 0x19ac2aa849b009a 0x1bc4337854d08d6 0x43b0895f0ec6 0x3ec1d1802e804f)) (q (w 0x21dc3d28db71b6a 0x25942438623004e 0x23443889fb0002 0x1640368073006a) (w 0x230c2d08062804f 0x1c8c4ff860f1a6e 0x125401c839d03da 0x1a40138087024a))) (q (q (w 0xf9a017c00100b2 0x41a2830d0572 0x169c445807b030a 0xbc000812500d2) (w 0x9c01b808700b2 0x4940f68016805f 0x40458209054e 0x22346048a7e806b)) (q (w 0x83c01a80390b4a 0x6c196806501ae 0x1c104808b0536 0x21c013802f003e) (w 0x6e0008059092a 0x121c1d481a30039 0x121c0d18cd6803b 0x407d810f03ba)))) (q (q (q (w 0x7740cf8290803f 0x9e00080fb021e 0x23a4017c00101cd 0xbc3e040358036) (w 0x2d9201bc01b0016 0x25ac06f84ef024e 0xe6196806b07ca 0x263c26f85c90081)) (q (w 0x423582c907e2 0x33407581988083 0x10406b801f004e 0x59c291803908d6) (w 0x238446e81690bba 0xd7c52788030496 0x19ac24d87e308d6 0x1b4458887f0a9a))) (q (q (w 0x2343378037005e 0x400d8035024a 0x15b40f38088803f 0xd7c5278803003e) (w 0x23443f8125090e 0xbc458803508d6 0x7e000801b00da 0x3ec44f83a30781)) (q (w 0x23543d28db71b6a 0x121c00d802f003e 0x22c200fc001006a 0x9e000803f1bb2) (w 0x21fc01ccd911431 0x149c01388dd000e 0x9e000803f1162 0xed40328e290515))))) (q (q (q (q (w 0xa9c104808b03a6 0x147c29a887f1006 0x3f450580110f3a 0x401f88b111ba) (w 0x41c4875c8083 0x134196896a809b 0x1c43f812500fa 0x42b681e70456)) (q (w 0x227c04f8046809b 0xd1407d8abb013a 0x9b4092804d01ae 0x74c2b681e7097a) (w 0x21fc1af8a490f3a 0x401f88b1000e 0x21fc09585931006 0x9c46a8041000e))) (q (q (w 0x7c465800b0f82 0x6e000801b11d2 0x152460682c30b11 0x411940278002) (w 0x19414480168083 0xa9c045829b01c6 0x40f18013024a 0x22a43398870802f)) (q (w 0x21e2023c0091156 0x1542938dd90072 0x13b40208017008e 0x24005801303c6) (w 0x9c00f8031006e 0x2e00080350036 0x540ee84cf18e5 0x12c230827f01e6)))) (q (q (q (w 0x4543db40178436 0x49400b401b8002 0x5b400082d50002 0xb3200bc00b0036) (w 0x494083821b00c2 0x5c005816d0002 0x8940298174803f 0xea413281dd00de)) (q (w 0x3cc1be82a906a6 0xb342ab81ef032e 0x2c31c81070436 0x112013c001024a) (w 0x9c0b6403585f6 0x12b4005801f0566 0x185c0054017802e 0x1f4160857a803f))) (q (q (w 0x494005863903ce 0x3ec0f740278002 0x2e1c15a40378556 0x244c2e585230ef2) (w 0x237404d8be31296 0x11ac12588e102d2 0x79c00e822a8073 0x1f8c1f580390ada)) (q (w 0xa4c1af88030fd2 0x11ac00582d30cde 0x7c46a803f1162 0x7a4072401d8002) (w 0x79c4948d930b2a 0x176c2ee88dd0ada 0x2c19f84870e3e 0x7400081eb0fc6)))))))) (q (q (q (q (q (w 0xda00ec01f1196 0x4400b40378002 0x237401f88b1003a 0x34c201cc001003e) (w 0x1a84237829d0bb6 0x13c0b1879d0b36 0x854001805b00ee 0x1764146826901a2)) (q (w 0x9c11585c90856 0xe42b681e700fa 0x22c4092800b0c72 0x7400b803f0256) (w 0x1a32005c001003e 0x82410f815702fe 0xa6a00bc001042e 0x2c43f810701da))) (q (q (w 0x7c3e08001003e 0x8f40bf82a0803b 0xecc00b859f0336 0xed4465832d113e) (w 0x824046808b006e 0xa9c01f88b1024a 0x2c43f800711ba 0xbc000801d003e)) (q (w 0x2e03387c0800f 0x5e00080070436 0x760ee8079044d 0xfec26280af0909) (w 0x7402b80ff0286 0x7b40428271047e 0x409280f302ba 0x1940db8044803f)))) (q (q (q (w 0x3fc0ab82630422 0x192013c00100de 0x1e408181570426 0x3cc01381dd003a) (w 0xcc415a40278002 0x278c446852309de 0xd7c695824b0a3a 0x21cc3eb8ad908d6)) (q (w 0xde33788bb114a 0x16ba01cc0070c32 0x21fc3f188b106be 0x79c01c88dd117e) (w 0x12ec00f80270b3e 0x5c09280070ace 0x42a6866b0036 0x5c0038320802f))) (q (q (w 0xc72005c0070016 0x8440ab4017800e 0x79c0f680368037 0x8c01384bb0b3e) (w 0x494256800709b6 0x19ac30b80010436 0x2c038800b0a9a 0x2e00580070c9e)) (q (w 0xb1200fcd4b0165 0x174408480150a8e 0xc340dd8d0d07e2 0x5600083eb147e) (w 0x1c4455082130235 0x168445288b90ada 0x1f5c18d859f0b4e 0x22ec2a6866b002a))))) (q (q (q (w 0x153c3fb86171182 0xde0008125000e 0x249c01582870069 0x36c019845b014a) (w 0xa0c28a82230396 0x40418125147e 0x16742d088b88057 0xac3eb80cf0636)) (q (w 0x2c7445287910a3e 0xdc26f83110266 0x23041af88bb0a9a 0x1c2a787f70c2e) (w 0x2cc30c8007116a 0x7e003800b003e 0xfc440180d70085 0x13a4474830d002a))) (q (w 0x232c2a6866b09be 0x400388bf1a96 0x3a3c599802a8067 0x17d40008125002a) (w 0x272c09988030f3a 0x153433581250066 0x22fc1af8d4b1196 0xac001000e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1044931881714614408),(2,139103322218702),(3,213),(4,2040039),(5,136351656452120),(6,981897982155620454),(7,9334597489634342150199),(8,463918595274367001),(9,16711622708),(10,74960817114355758776377369),(11,16644022392),(13,8560118008750942519431),(14,574473698252265853158258000006),(15,136351656648801),(17,8322211925),(19,77380587552773845049180313),(22,3210012722242150252575),(23,249),(24,136903559970902),(25,614067831236970940578767757337),(29,13578244850611107905581),(30,127008694264009),(32,2040009),(34,12483674284),(36,557138910629564697202163515527),(40,968387730009636996),(46,1017933926738804908),(50,139100905914420),(55,10268778631),(58,8301863579623105798196),(59,9799082121),(62,15839584420),(63,948329173408185307327560663095),(64,66497856775238581174181940),(66,13490135177),(69,12617965620),(74,6457081089159628685448),(80,1044936280432214055),(90,1035937875659399192),(106,3579051196402100281349),(110,7821964470642155118617),(115,2039860),(121,828752501658509364),(123,136353804877944),(124,6912704567),(127,1044936280432214152),(146,1351732),(153,53332488470545),(156,9150553418602596302968),(162,68009493773190275196321844),(165,1013411081497002129),(170,25300492310),(171,1044936279761125512),(176,136903559790678),(180,136354877743177),(195,116561655308360),(197,116556286443604),(202,136351656353846),(223,1117003217701371920),(224,56628875812912),(238,9798992004),(241,2040041),(243,1908967),(246,1908937),(250,139103792021677),(259,10330505474288394600455),(260,12416639028),(261,108202919607636518232317959),(263,12282355879),(265,15503581351),(268,16980582625),(269,12416393268),(270,1139547059529613432),(273,139099832033425),(277,127558517030964),(279,16712007833),(284,57733181584621353059934344),(285,8302039252440206442526),(290,712789),(292,8302025743298309906577),(293,53331683303486),(295,2039961),(302,1657381842846195757),(304,1044925282630639655),(313,117661972242518),(314,60476830769177),(329,53331683106847),(333,101167351889972),(339,12282388532),(340,12550823988),(355,574468258676400430279296196660),(356,846774597487591476),(358,846777896022474804),(368,25636462678),(380,67102098400679855119319182),(390,139100905775156),(398,136353669947512),(400,16644735101),(421,126457259958377),(434,210014103363639),(459,2793793),(469,954875284611965060),(471,963886878691368984),(479,1819630178432155703),(489,828762948495392820),(501,968361341596360756),(505,1139542110049198132),(521,231451358846998),(599,1002816059322052934992117514246),(621,138552828133500),(627,3579082721599223398417),(691,138546787024920),(696,1720511412533395518),(709,3579082725447514112020),(815,954846144130785364),(823,1491011),(829,1823994134176776196),(837,21763099804354644795244548),(849,3514649),(850,3547417),(858,126458065264742),(861,123159530381408),(865,1819630178432114717),(878,3547447),(888,3547457),(926,3449191),(935,3481969),(998,138552693170260),(1044,8560307180278673342613),(1099,21475287057),(1142,792313664997628419433094897693),(1171,62569327548896197049720968),(1173,3383679),(1178,1013428127148482695),(1188,1589821251701121029),(1192,3416405),(1202,25233924169),(1257,21542789182),(1260,554659404659050867546205044872),(1281,3579082725447514095624),(1311,1139531116677685405),(1312,21475287088),(1330,193520556802121),(1354,27716411430),(1355,9150553435095270719608),(1362,1396146123605008409),(1387,16913170553),(1388,126458065182804),(1415,14647012062339038109700),(1423,53332421550142),(1424,1396149973036507155),(1434,74961333861926786544353400),(1439,193520556744781),(1473,1819512527802261548),(1586,495453140528119846),(1596,175925551824927),(1597,12544222866020157857817),(1602,202317388120111),(1641,25636429879),(1673,170434436251703),(1680,1657385142991790097),(1766,27716804670),(1778,2150098843603716468584700197396484),(1814,9150287705672744869909),(1851,1044962122310992038),(1856,1153060609606656157),(1868,139104932864201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2600980 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2cfc63d839711d9 0x49c34589490042 0x13ac0af8165023a 0x1ce459f88ec8043) (w 0x8435186a50dde 0x84231824a8043 0x1f8c71684eb0266 0x5641af8b1f002a)) (q (w 0xf744708007117e 0x7c43f800b0cde 0x21fc1498802802b 0x7c00a88b108d6) (w 0x276404980508043 0xa5402280a3012a 0x2e0c1a0837f0626 0x72c37083bf04ba))) (q (q (w 0x474587867b0446 0x12643ce805b07c6 0x139c501815f040e 0x23a4235854d11c2) (w 0x8c46583eb031e 0x1bc400388bf1292 0x1cbc4a887390d4a 0x22c453287330e9e)) (q (w 0x344c59a402b8002 0x232c335835f1d02 0x23a400388bf0046 0x35c164860d0c26) (w 0x299439c86dd0056 0x19bc18680210066 0x2c00a88b110fe 0x7c09288e90a9a)))) (q (q (q (w 0x1bc436140218002 0x17c08e87390cf6 0x354501858b14ca 0x843f18e2d09d6) (w 0x22fc00581590cde 0x11ac43f88e1000e 0x187400f80151162 0x2e003801f117e)) (q (w 0x400382c70599 0x49400981e3002b 0x8c018401f8002 0x4073800a8043) (w 0x8e00082c88017 0xaa2015c001054d 0x418640318002 0xd600080648067))) (q (q (w 0xfaa01bc00107a5 0x41f940398002 0x10e0008566807f 0x1d2023c0010101) (w 0x4115404b8002 0x4e0008012809b 0x86a027c0010249 0x410440518002)) (q (w 0x15600080f280a7 0xa6a02bc0010115 0x40a240598002 0x7b449a801c8003) (w 0x16e027805100aa 0x7401a806f0035 0x13c0288055002a 0x9c32580148037))))) (q (q (q (q (w 0x13c028807d03ce 0x1c00586ba802b 0xd7c0918412803b 0x7402088d4804f) (w 0x3e2020c00b1152 0x2400f88cf065a 0x1041ee801d11aa 0x52c3c8401d8016)) (q (w 0x1d3c16c8d210232 0x334c3bc87750dba 0x16c1a58ad9114a 0xd7c028801d1172) (w 0x106003824f117e 0x10400ac03d0029 0x10c00e80070f6a 0x3a643e040418c32))) (q (q (w 0x4e40a5405580b6 0x1d2c690879d0096 0x6c458859f1b9a 0x23742ee8051049e) (w 0x5410c87c100aa 0x10410c87c106be 0x185c00ac01d0086 0x1c127831c8037)) (q (w 0x54017801b0f82 0x334c11d807e802b 0x17742d082750c32 0x1c35a835f095a) (w 0x1200dc015003a 0xa5412481d3124e 0x225c52081bf0f3a 0x2a940df8260800b)))) (q (q (q (w 0x1bc436e889718f2 0x12020ccd30ef2 0xd7c020880313a6 0x22fc46e861d11d2) (w 0x13c00381ed0036 0x1600a801d005e 0x6c017835f0ae1 0x12404f82f88083)) (q (w 0x11c689807703ba 0x14340198a3f0072 0x1b0a019c1d30a82 0x200c01987e3095e) (w 0x2c84105879d004e 0x1b74352873d112e 0x1043bc87730de2 0x238433788e906be))) (q (q (w 0x5a446e85dd002a 0xbc002801b1162 0xbc00d8017003a 0x1140188022800b) (w 0x6e0038186802f 0x176c2cb82051529 0x5541b28de48047 0xd7c64280230076)) (q (w 0x1d6449587630de2 0x24ac170875f0e9e 0x6c2d389650eb2 0x172400a84ad0cde) (w 0x15e421583ab0032 0x7401e8007009e 0x142b681e7009a 0x84c02e800c802b)))))) (q (q (q (q (w 0x16042ca8597079e 0xfc1098016801b 0x39dc1438002802f 0x23a40fa800d002e) (w 0xa4414802f002a 0x13c2bc842b0756 0x13400e803d000e 0xc84002856d03ce)) (q (w 0xb2001c007005e 0x55c3fb8295040a 0x2141af800101fe 0x22d402783af00a2) (w 0x37400388a503da 0x7430c8007116a 0xbc45f40018006 0x8410e4005800e))) (q (q (w 0xc30e800d89b6 0x60008005000e 0x232a002c2950141 0xc139401582c2) (w 0x3c56b4017800e 0x40058007002e 0x2e001800701ee 0x7041af800518c9)) (q (w 0x2d43dd85dd000b 0x17742d18004801f 0x160098623002a 0x1412280110315) (w 0x7c196822f001e 0x2431181e30026 0xc003804f0016 0x652000c00107ba)))) (q (q (w 0x40038873005e 0xe30c800c8003 0xbb454b80250471 0x23a401a820f006e) (w 0x15c027802b0c32 0x1874000805300b2 0xbb432f8238800b 0xac003820f006e)) (q (w 0x14c02c8057009e 0xd43e640098002 0x15c00388bf0012 0x14000c02f0002) (w 0x1c0014005805e 0x430e8001000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h20 h28 h32 h44 h56 h58 h63 h64 h108 h114 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2600980 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3976,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u114 Z929 114),(R u37 Z1879 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z185,Z4063,Z185,Z185⟩,(R u21 Z1133 21),(R Z2058 u120 120),Z3331⟩,⟨Z498,Z1430,Z2362,Z3658⟩,⟨Z647,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2594,Z3898⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3997,(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,(R u101 Z1932 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z333,Z4099,Z333,Z333⟩,Z1220,Z2161,Z3436⟩,⟨Z517,(R u85 Z1482 85),Z2383,Z3742⟩,⟨Z703,(R u114 Z1754 114),(R u56 Z2652 56),Z3918⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4021 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1041,(R u37 Z1971 37),Z3187⟩,⟨⟨(R u1 Z411 1),Z4122,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1325,(R (R Z2219 u108 108) u123 123),Z3521⟩,⟨Z546,Z1525,Z2415,Z3791⟩,⟨Z771,Z1791,(R u101 (R u85 Z2736 85) 101),Z3937⟩⟩,⟨⟨⟨Z152,Z4041,Z152,Z152⟩,(R u21 Z1085 21),(R u56 Z2017 56),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z471,Z4156,Z471,Z471⟩,Z1369,Z2330,Z3601⟩,⟨(R (R Z589 u28 28) u44 44),(R u63 (R u32 Z1562 32) 63),(R Z2482 u108 108),Z3863⟩,⟨Z830,Z1831,(R u63 (R u56 Z2814 56) 63),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨⟨Z191,Z4082,Z191,Z191⟩,(R u85 Z1166 85),(R u121 Z2096 121),Z3341⟩,⟨Z502,Z1440,Z2368,Z3665⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1692 65) 101),(R (R Z2616 u49 49) u59 59),Z3902⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4003,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,(R u101 Z1936 101),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z344,Z4105,Z344,Z344⟩,(R u121 Z1268 121),(R Z2168 u122 122),Z3452⟩,⟨Z521,(R u85 Z1493 85),Z2389,Z3752⟩,⟨Z715,(R u114 Z1758 114),(R u114 Z2675 114),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4025 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1061 85),(R u101 Z1986 101),Z3198⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1336 u122 122),Z2276,Z3563⟩,⟨Z551,Z1543,(R Z2429 u127 127),Z3823⟩,⟨Z804,Z1799,Z2753,Z3942⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,(R u85 Z1106 85),(R u56 Z2025 56),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z475,Z4165,Z475,Z475⟩,Z1375,Z2341,Z3615⟩,⟨Z597,(R u63 Z1571 63),(R Z2486 u108 108),Z3874⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1842 u44 44),(R u63 Z2826 63),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,Z967,(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),(R u121 Z2109 121),Z3378⟩,⟨Z506,(R Z1446 u96 96),Z2373,Z3680⟩,⟨Z690,Z1712,Z2630,Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,(R u101 Z1940 101),(R u121 Z3137 121)⟩,⟨⟨Z400,Z4111,Z400,Z400⟩,(R u121 Z1280 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3467⟩,⟨Z532,(R u32 Z1503 32),(R u63 Z2398 63),Z3760⟩,⟨Z721,Z1771,Z2682,Z3927⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4031 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z447 65),Z4135,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1340 u122 122),(R u101 Z2310 101),Z3570⟩,⟨Z557,(R Z1547 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3830⟩,⟨Z810,Z1809,(R u114 Z2796 114),Z3947⟩⟩,⟨⟨⟨Z176,Z4053,Z176,Z176⟩,(R u85 Z1110 85),(R u56 Z2031 56),Z3318⟩,⟨Z486,(R Z1391 u123 123),Z2345,Z3619⟩,⟨(R Z613 u108 108),Z1596,(R u114 Z2580 114),Z3882⟩,⟨Z920,Z1848,(R (R Z2856 u120 120) u127 127),Z3967⟩⟩⟩,⟨⟨⟨⟨Z35,Z3993,Z35,Z35⟩,Z971,(R u37 Z1909 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z290,Z4093,Z290,Z290⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2139 u41 41) u44 44),Z3424⟩,⟨Z512,(R u21 Z1461 21),Z2378,Z3719⟩,⟨(R Z697 u16 16),Z1749,(R Z2644 u123 123),Z3912⟩⟩,⟨⟨⟨Z88,Z4014,Z88,Z88⟩,Z1037,(R u37 Z1959 37),Z3158⟩,⟨⟨Z404,Z4117,Z404,Z404⟩,Z1316,Z2207,Z3505⟩,⟨Z542,(R u32 Z1513 32),Z2404,Z3764⟩,⟨(R Z747 u16 16),Z1782,(R u114 Z2689 114),Z3931⟩⟩,⟨⟨⟨Z139,Z4037,Z139,Z139⟩,Z1076,(R u101 Z2000 101),(R u63 Z3231 63)⟩,⟨⟨Z460,Z4148,Z460,Z460⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2320 101),Z3577⟩,⟨Z565,(R u63 (R u32 Z1557 32) 63),Z2464,Z3858⟩,⟨Z818,Z1814,(R Z2803 u120 120),Z3951⟩⟩,⟨⟨⟨Z181,Z4058,Z181,Z181⟩,Z1129,Z2048,Z3323⟩,⟨Z492,Z1423,Z2356,Z3649⟩,⟨(R Z617 u108 108),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u114 Z2589 114) u122 122),Z3886⟩,⟨(R u114 Z924 114),(R Z1868 u108 108),(R u56 Z2869 56),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z930,(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z186,Z4079,Z186,Z186⟩,(R u85 Z1156 85),(R Z2060 u120 120),Z3333⟩,⟨Z499,Z1434,Z2365,Z3660⟩,⟨Z648,Z1659,Z2604,Z3899⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,Z983,(R u101 Z1933 101),Z3052⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2164 u108 108) u122 122),Z3437⟩,⟨Z518,(R u85 Z1487 85),(R u63 Z2385 63),Z3746⟩,⟨Z708,(R u114 Z1755 114),(R u56 Z2653 56),Z3919⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4022 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),(R u37 Z1972 37),Z3188⟩,⟨⟨(R u1 Z417 1),Z4124,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1326,(R (R Z2220 u108 108) u123 123),Z3522⟩,⟨Z547,Z1532,Z2417,Z3792⟩,⟨Z772,Z1796,(R u101 (R u85 Z2742 85) 101),Z3938⟩⟩,⟨⟨⟨Z156,Z4043,Z156,Z156⟩,(R u85 Z1103 85),(R u56 Z2019 56),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z472,Z4157,Z472,Z472⟩,Z1370,Z2332,Z3602⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u63 (R u32 Z1563 32) 63),(R Z2483 u108 108),Z3864⟩,⟨(R u21 (R u1 Z842 1) 21),Z1834,(R u63 (R u56 Z2815 56) 63),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,Z956,(R u101 Z1894 101),(R u121 Z2940 121)⟩,⟨⟨Z192,Z4083,Z192,Z192⟩,(R u85 Z1167 85),(R u121 Z2100 121),Z3351⟩,⟨Z503,(R Z1441 u96 96),Z2369,Z3666⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R Z2618 u49 49) u59 59),Z3904⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1018,(R u101 Z1937 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z346,Z4107,Z346,Z346⟩,(R u121 Z1271 121),(R (R Z2169 u108 108) u122 122),Z3456⟩,⟨Z522,Z1496,(R u63 Z2390 63),Z3756⟩,⟨Z718,Z1760,(R u114 Z2676 114),Z3923⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4027 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1062 85),(R u101 Z1987 101),Z3199⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1337 u122 122),(R u37 Z2278 37),Z3564⟩,⟨Z554,Z1544,(R Z2432 u127 127),Z3826⟩,⟨Z805,Z1800,(R u56 Z2767 56),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z173,Z4048,Z173,Z173⟩,(R u85 Z1107 85),(R u56 Z2028 56),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z478,Z1384,Z2342,Z3616⟩,⟨Z603,(R u63 Z1572 63),(R Z2487 u108 108),Z3875⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1843 u44 44),Z2851,(R Z3963 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,Z968,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121)⟩,⟨⟨Z284,Z4089,Z284,Z284⟩,(R u85 Z1171 85),Z2112,Z3412⟩,⟨Z507,Z1447,Z2374,Z3707⟩,⟨(R Z692 u16 16),Z1725,Z2636,Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4011,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,(R u101 Z1941 101),(R u121 Z3138 121)⟩,⟨⟨Z401,Z4112,Z401,Z401⟩,Z1282,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3488⟩,⟨Z538,(R u32 Z1504 32),(R u63 Z2399 63),Z3761⟩,⟨Z722,Z1773,Z2683,Z3928⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4032 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1069 85),(R u101 Z1997 101),(R Z3207 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R u101 Z2311 101),Z3572⟩,⟨Z558,(R Z1550 u96 96),(R (R Z2459 u16 16) u64 64),Z3831⟩,⟨Z812,Z1810,(R u114 Z2797 114),Z3948⟩⟩,⟨⟨⟨Z177,Z4054,Z177,Z177⟩,(R u85 Z1111 85),Z2042,Z3320⟩,⟨Z488,(R Z1392 u123 123),Z2352,Z3620⟩,⟨(R Z614 u108 108),(R (R Z1601 u96 96) u127 127),(R u114 Z2583 114),Z3883⟩,⟨Z921,(R Z1865 u108 108),(R u56 Z2862 56),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3994,(R u1 Z36 1),(R u1 Z36 1)⟩,Z972,(R u37 Z1910 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R Z296 u69 69),Z4094,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 (R u32 Z1197 32) 56),Z2148,Z3432⟩,⟨Z513,(R (R Z1470 u25 25) u61 61),Z2379,Z3721⟩,⟨Z698,(R u114 Z1750 114),(R Z2645 u123 123),Z3913⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4017 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1038,(R u37 Z1960 37),Z3178⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,Z1317,Z2211,Z3506⟩,⟨Z543,(R u32 Z1514 32),Z2409,Z3784⟩,⟨(R Z749 u16 16),Z1785,Z2693,Z3933⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,(R u21 Z1077 21),Z2009,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z462,Z4149,Z462,Z462⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2322 101),Z3578⟩,⟨(R (R Z586 u16 16) u28 28),(R u32 Z1558 32),Z2469,Z3860⟩,⟨Z821,Z1817,Z2806,Z3952⟩⟩,⟨⟨⟨Z182,Z4059,Z182,Z182⟩,(R u21 Z1130 21),Z2050,Z3325⟩,⟨Z495,Z1424,Z2358,Z3652⟩,⟨Z618,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u114 Z2591 114) u122 122),Z3895⟩,⟨(R u114 Z925 114),(R Z1869 u108 108),(R u56 Z2875 56),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u101 Z1889 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z187,Z4080,Z187,Z187⟩,(R u85 Z1157 85),(R Z2061 u120 120),Z3337⟩,⟨Z500,Z1435,Z2366,Z3661⟩,⟨Z651,(R u37 (R u1 Z1666 1) 37),Z2613,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3999,(R u65 Z63 65),(R u65 Z63 65)⟩,Z985,(R u101 Z1934 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z335,Z4103,Z335,Z335⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2166 u108 108) u122 122),Z3439⟩,⟨Z519,(R u85 Z1488 85),Z2387,Z3747⟩,⟨Z709,Z1756,Z2655,Z3920⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4023 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1983,Z3192⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1328,(R (R Z2221 u108 108) u123 123),Z3524⟩,⟨Z548,Z1533,Z2421,Z3816⟩,⟨Z773,Z1797,(R u101 (R u85 Z2745 85) 101),Z3940⟩⟩,⟨⟨⟨Z159,Z4044,Z159,Z159⟩,(R u85 Z1104 85),Z2022,Z3302⟩,⟨⟨Z473,Z4158,Z473,Z473⟩,Z1372,Z2333,Z3613⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u63 Z1566 63),(R Z2484 u108 108),Z3866⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1839 u44 44),(R u63 Z2823 63),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z957 u20 20),(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨Z193,Z4084,Z193,Z193⟩,(R u85 Z1168 85),(R u121 Z2102 121),Z3353⟩,⟨Z504,(R Z1442 u96 96),Z2371,Z3668⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1703 65) 101),(R Z2619 u59 59),Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1019,(R u101 Z1938 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z352 u69 69),Z4108,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1274 121),Z2170,Z3458⟩,⟨Z528,Z1500,(R u63 Z2392 63),Z3758⟩,⟨Z719,Z1765,(R u114 Z2677 114),Z3924⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4028 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),(R u101 Z1988 101),Z3204⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1338 u122 122),(R u37 Z2285 37),Z3566⟩,⟨Z555,Z1545,Z2435,Z3828⟩,⟨Z807,Z1801,(R u56 Z2768 56),Z3944⟩⟩,⟨⟨⟨Z174,Z4051,Z174,Z174⟩,(R u85 Z1108 85),Z2029,(R (R Z3316 u96 96) u120 120)⟩,⟨Z481,(R Z1389 u123 123),Z2343,Z3617⟩,⟨Z605,(R u63 Z1573 63),(R u121 (R u114 Z2516 114) 121),Z3880⟩,⟨Z883,(R Z1844 u44 44),(R (R Z2853 u120 120) u127 127),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z287,Z4090,Z287,Z287⟩,Z1182,Z2117,Z3415⟩,⟨Z508,(R u21 Z1449 21),Z2375,Z3708⟩,⟨(R Z693 u16 16),Z1727,(R Z2641 u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1029,Z1957,(R u121 Z3150 121)⟩,⟨⟨Z402,Z4114,Z402,Z402⟩,Z1288,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3500⟩,⟨Z539,(R u32 Z1511 32),(R u63 Z2401 63),Z3762⟩,⟨Z723,Z1774,(R u114 Z2687 114),Z3929⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4034,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),(R u101 Z1998 101),(R Z3209 u122 122)⟩,⟨⟨Z455,Z4138,Z455,Z455⟩,(R (R Z1362 u25 25) u28 28),(R u101 Z2316 101),Z3574⟩,⟨Z559,Z1553,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3832⟩,⟨Z814,Z1811,(R u114 Z2798 114),Z3949⟩⟩,⟨⟨⟨Z178,Z4055,Z178,Z178⟩,(R u85 Z1112 85),Z2044,Z3321⟩,⟨Z489,(R Z1393 u123 123),Z2354,Z3632⟩,⟨(R Z615 u108 108),(R (R Z1603 u96 96) u127 127),(R u114 Z2586 114),Z3884⟩,⟨(R u114 Z922 114),(R Z1866 u108 108),(R u56 Z2865 56),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3995,(R u1 Z37 1),(R u1 Z37 1)⟩,Z980,(R u37 Z1911 37),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R Z298 u69 69),Z4097,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 (R u32 Z1202 32) 56),Z2150,Z3433⟩,⟨Z515,(R u85 Z1475 85),Z2381,Z3722⟩,⟨Z700,(R u114 Z1752 114),(R Z2646 u123 123),Z3915⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4018 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1039,(R u37 Z1961 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z406,Z4119,Z406,Z406⟩,Z1319,Z2214,Z3517⟩,⟨Z544,(R u32 Z1515 32),Z2412,Z3787⟩,⟨Z751,Z1787,(R u37 (R u21 Z2710 21) 37),Z3934⟩⟩,⟨⟨⟨Z146,Z4039,Z146,Z146⟩,(R u21 Z1078 21),Z2011,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z463,Z4151,Z463,Z463⟩,(R (R Z1366 u28 28) u59 59),Z2325,Z3579⟩,⟨(R (R Z587 u16 16) u44 44),(R u32 Z1559 32),Z2475,Z3861⟩,⟨(R Z824 u96 96),Z1818,(R u63 (R u56 Z2811 56) 63),Z3954⟩⟩,⟨⟨⟨Z183,Z4060,Z183,Z183⟩,(R u21 Z1131 21),Z2052,Z3327⟩,⟨Z496,Z1428,Z2359,Z3654⟩,⟨(R Z644 u5 5),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u114 Z2592 114) u122 122),Z3896⟩,⟨(R u114 Z927 114),(R Z1870 u108 108),(R u56 Z2878 56),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3981 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,Z953,(R u101 Z1890 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z190,Z4081,Z190,Z190⟩,(R u85 Z1159 85),(R u121 Z2093 121),Z3339⟩,⟨Z501,Z1436,Z2367,Z3663⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u49 49) u59 59),Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4000,(R u65 Z64 65),(R u65 Z64 65)⟩,Z988,(R u101 Z1935 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z343,Z4104,Z343,Z343⟩,(R u121 Z1265 121),(R (R Z2167 u108 108) u122 122),Z3449⟩,⟨Z520,(R u85 Z1490 85),(R u63 Z2388 63),Z3749⟩,⟨Z712,(R u114 Z1757 114),(R u56 Z2664 56),Z3921⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4024 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u101 Z1985 101),Z3193⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1331,(R Z2222 u123 123),Z3525⟩,⟨Z550,Z1536,Z2426,Z3817⟩,⟨Z775,Z1798,(R u101 (R u85 Z2746 85) 101),Z3941⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4045,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u85 Z1105 85),(R u56 Z2023 56),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z474,Z4159,Z474,Z474⟩,Z1373,Z2340,Z3614⟩,⟨Z594,(R u63 Z1569 63),Z2485,Z3868⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1840 u44 44),(R u63 Z2824 63),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z959 u20 20),(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨⟨Z247,Z4085,Z247,Z247⟩,(R u85 Z1169 85),(R u121 Z2106 121),Z3372⟩,⟨Z505,(R Z1445 u96 96),Z2372,Z3670⟩,⟨Z671,(R u101 (R u65 Z1704 65) 101),(R (R Z2620 u49 49) u59 59),Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1020,(R u101 Z1939 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z399,Z4109,Z399,Z399⟩,(R u121 Z1277 121),Z2188,Z3465⟩,⟨Z531,(R u32 Z1501 32),(R u63 Z2394 63),Z3759⟩,⟨Z720,Z1770,Z2681,Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4029 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1339 u122 122),(R u101 Z2304 101),Z3569⟩,⟨Z556,Z1546,Z2437,Z3829⟩,⟨Z808,Z1808,(R Z2778 u50 50),Z3945⟩⟩,⟨⟨⟨Z175,Z4052,Z175,Z175⟩,(R u85 Z1109 85),(R u56 Z2030 56),Z3317⟩,⟨Z484,(R Z1390 u123 123),Z2344,Z3618⟩,⟨Z612,Z1591,(R u114 Z2579 114),Z3881⟩,⟨(R (R Z906 u20 20) u50 50),Z1845,(R (R Z2854 u120 120) u127 127),Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z970,(R u37 Z1907 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z288,Z4092,Z288,Z288⟩,(R u32 Z1190 32),Z2135,Z3417⟩,⟨Z511,(R u21 Z1455 21),Z2377,Z3716⟩,⟨(R Z694 u16 16),(R Z1735 u50 50),(R Z2642 u123 123),Z3911⟩⟩,⟨⟨⟨Z87,Z4013,Z87,Z87⟩,Z1036,Z1958,(R Z3155 u127 127)⟩,⟨⟨Z403,Z4115,Z403,Z403⟩,(R (R Z1309 u25 25) u28 28),(R (R Z2195 u44 44) u59 59),Z3501⟩,⟨Z541,(R u32 Z1512 32),(R u63 Z2402 63),Z3763⟩,⟨Z724,Z1775,(R u114 Z2688 114),Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),(R Z3210 u122 122)⟩,⟨⟨Z459,Z4139,Z459,Z459⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2317 101),Z3575⟩,⟨Z560,(R u32 Z1554 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3854⟩,⟨Z816,Z1813,Z2799,Z3950⟩⟩,⟨⟨⟨Z179,Z4056,Z179,Z179⟩,Z1128,Z2046,Z3322⟩,⟨Z491,Z1422,Z2355,Z3645⟩,⟨(R Z616 u108 108),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R u114 Z2588 114) u122 122),Z3885⟩,⟨Z923,Z1867,(R u56 Z2866 56),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3996,(R u1 Z38 1),(R u1 Z38 1)⟩,Z981,(R u37 Z1913 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z331,Z4098,Z331,Z331⟩,Z1214,Z2152,Z3434⟩,⟨Z516,(R u85 Z1481 85),Z2382,Z3724⟩,⟨Z701,Z1753,Z2647,Z3916⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4020 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1040,(R u37 Z1969 37),Z3186⟩,⟨⟨(R u1 Z408 1),Z4121,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1320,(R (R Z2217 u108 108) u123 123),Z3519⟩,⟨Z545,(R u32 Z1516 32),Z2413,Z3789⟩,⟨Z760,Z1788,(R u37 (R u21 Z2716 21) 37),Z3935⟩⟩,⟨⟨⟨Z150,Z4040,Z150,Z150⟩,(R u21 Z1080 21),Z2016,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z470,Z4152,Z470,Z470⟩,(R (R Z1367 u25 25) u59 59),Z2329,Z3593⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u63 (R u32 Z1560 32) 63),Z2477,Z3862⟩,⟨(R Z827 u96 96),Z1822,(R u56 Z2812 56),Z3955⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,(R u21 Z1132 21),Z2055,Z3328⟩,⟨Z497,Z1429,Z2361,Z3656⟩,⟨Z645,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u114 Z2593 114) u122 122),Z3897⟩,⟨(R u114 Z928 114),(R u37 Z1875 37),(R (R u56 Z2880 56) u64 64),Z3975⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
