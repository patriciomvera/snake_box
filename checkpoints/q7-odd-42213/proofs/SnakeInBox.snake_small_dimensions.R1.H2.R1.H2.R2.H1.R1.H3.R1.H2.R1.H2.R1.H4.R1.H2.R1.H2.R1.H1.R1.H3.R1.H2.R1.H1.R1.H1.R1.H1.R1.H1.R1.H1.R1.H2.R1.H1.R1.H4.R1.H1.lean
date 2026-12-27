import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s801343 : Store4 := (node (node (node (node (node (lf 2113540) (lf 1581121) (lf 25233924200) (lf 2113540)) (node (lf 8117414157133615939732) (lf 7315497029) (lf 3195163) (lf 8117414157133615939732)) (node (lf 1532079) (lf 139652943790286) (lf 3391829) (lf 1532079)) (node (lf 1387141674136125476) (lf 1639370194458083372) (lf 3473791) (lf 1387141674136125476))) (node (node (lf 13356032135) (lf 5167980613) (lf 2056379) (lf 13356032135)) (node (lf 106113677893777) (lf 14966972615) (lf 3244331) (lf 106113677893777)) (node (lf 1433647) (lf 13134568226422340206628) (lf 3514795) (lf 1433647)) (node (lf 136901614280873) (lf 69826438291503) (lf 92369446043676) (lf 136901614280873))) (node (node (lf 918828891648401540) (lf 127007486189767) (lf 9445881521099733975230) (lf 918828891648401540)) (node (lf 125906229502117) (lf 132505178595529) (lf 3178813) (lf 125906229502117)) (node (lf 26941189333009) (lf 131407143297191) (lf 3178861) (lf 26941189333009)) (node (lf 11658630518499585654812) (lf 1144045712428351662) (lf 131953475846196) (lf 11658630518499585654812))) (node (node (lf 3556941829) (lf 7969930299079227113608) (lf 3195139) (lf 3556941829)) (node (lf 22542605918217) (lf 8255152219) (lf 3293511) (lf 22542605918217)) (node (lf 132503030833321) (lf 66528037642341) (lf 3252619) (lf 132503030833321)) (node (lf 1564735) (lf 1007667) (lf 1564735) (lf 1564735)))) (node (node (node (lf 2483101701) (lf 1441187619047702576) (lf 140754200477912) (lf 2483101701)) (node (lf 104464343318670) (lf 14832738501) (lf 3178789) (lf 104464343318670)) (node (lf 7315267629) (lf 23623073824) (lf 3359063) (lf 7315267629)) (node (lf 1387141674136010772) (lf 132507057627309) (lf 125353990062096) (lf 1387141674136010772))) (node (node (lf 1188972292932182020) (lf 5167947781) (lf 140754267504860) (lf 1188972292932182020)) (node (lf 29139809902597) (lf 16040714383) (lf 3391797) (lf 29139809902597)) (node (lf 7449468967) (lf 129757741859012) (lf 3375461) (lf 7449468967)) (node (lf 4094124083) (lf 140203907735783) (lf 131951865233436) (lf 4094124083))) (node (node (lf 13892722831) (lf 126457663250566) (lf 17249067257) (lf 13892722831)) (node (lf 1368103) (lf 132505178546321) (lf 3350935) (lf 1368103)) (node (lf 62125695672361) (lf 1108012517094375590) (lf 3342703) (lf 62125695672361)) (node (lf 103916399665309) (lf 62129856716849) (lf 139650862661696) (lf 103916399665309))) (node (node (lf 155037179543579) (lf 647245) (lf 3326211) (lf 155037179543579)) (node (lf 10920940888539839889416) (lf 9224371956933029675162) (lf 3424585) (lf 10920940888539839889416)) (node (lf 132504104607913) (lf 66527500738601) (lf 3449251) (lf 132504104607913)) (node (lf 8523358271) (lf 2023651) (lf 8523358271) (lf 8523358271)))) (node (node (node (lf 4630814725) (lf 141300197695649) (lf 140754200232120) (lf 4630814725)) (node (lf 1318945) (lf 15906480269) (lf 3326247) (lf 1318945)) (node (lf 7315365933) (lf 6913040483) (lf 3490135) (lf 7315365933)) (node (lf 828761849185206420) (lf 1080994217999302828) (lf 1474612) (lf 828761849185206420))) (node (node (lf 110512261111943) (lf 125907571875973) (lf 140753327849660) (lf 110512261111943)) (node (lf 55528894275589) (lf 62127843434569) (lf 3359031) (lf 55528894275589)) (node (lf 16040468655) (lf 1892455) (lf 3539301) (lf 16040468655)) (node (lf 12819341499) (lf 140203907735727) (lf 109962437656616) (lf 12819341499))) (node (node (lf 7674566190327676371080) (lf 44535120437257) (lf 141304358969537) (lf 7674566190327676371080)) (node (lf 6912598055) (lf 6241689621) (lf 3506497) (lf 6912598055)) (node (lf 62125695639569) (lf 57731273498697) (lf 3457393) (lf 62125695639569)) (node (lf 12953559221) (lf 13577312605488242360368) (lf 126459138850916) (lf 12953559221))) (node (node (lf 1286173) (lf 1695949) (lf 3547567) (lf 1286173)) (node (lf 828759099802173604) (lf 761933) (lf 3162443) (lf 828759099802173604)) (node (lf 3959857203) (lf 62129453998121) (lf 3187075) (lf 3959857203)) (node (lf 12953575611) (lf 2056371) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 11074183301) (lf 9445602264933595480224) (lf 8255135803) (lf 11074183301)) (node (lf 1297071879269613584) (lf 5302181903) (lf 3506473) (lf 1297071879269613584)) (node (lf 11611185293) (lf 1876069) (lf 3408225) (lf 11611185293)) (node (lf 516135) (lf 62129856897071) (lf 1884262) (lf 516135))) (node (node (lf 9887797121271134789636) (lf 5302198343) (lf 210015244632126) (lf 9887797121271134789636)) (node (lf 125905692598437) (lf 7583965261) (lf 3506487) (lf 125905692598437)) (node (lf 16040452239) (lf 13208364209916567371846) (lf 3457383) (lf 16040452239)) (node (lf 1548349) (lf 131407143362735) (lf 139649252048936) (lf 1548349))) (node (node (lf 945853788618653843) (lf 12101532530700077006856) (lf 17248952513) (lf 945853788618653843)) (node (lf 127004935774343) (lf 2801734) (lf 3227973) (lf 127004935774343)) (node (lf 132503030849705) (lf 62129454243881) (lf 3359091) (lf 132503030849705)) (node (lf 103915996946589) (lf 1153054011731837104) (lf 131956831289446) (lf 103915996946589))) (node (node (lf 103914654638229) (lf 5436448837) (lf 3244303) (lf 103914654638229)) (node (lf 385069) (lf 14832738461) (lf 3342667) (lf 385069)) (node (lf 102266662445202) (lf 1941613) (lf 3359103) (lf 102266662445202)) (node (lf 17114341567) (lf 16712130791) (lf 17114341567) (lf 17114341567))))) (node (node (node (node (lf 1106053) (lf 35738356260897) (lf 3080313) (lf 1106053)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 3244315) (lf 8117414157133615890572)) (node (lf 12483674284) (lf 6241787937) (lf 3473749) (lf 12483674284)) (node (lf 1387141674136125460) (lf 16175177957) (lf 3506559) (lf 1387141674136125460))) (node (node (lf 891803995215036551) (lf 6778593349) (lf 17114816731) (lf 891803995215036551)) (node (lf 1351717) (lf 16040714439) (lf 3309867) (lf 1351717)) (node (lf 3288719399) (lf 13134550210374361710628) (lf 3539297) (lf 3288719399)) (node (lf 136902151184553) (lf 13503521126143398363182) (lf 98966515908636) (lf 136902151184553))) (node (node (lf 148439304617999) (lf 113812943986823) (lf 9445881521099197104318) (lf 148439304617999)) (node (lf 125906229436549) (lf 114912858284177) (lf 3195197) (lf 125906229436549)) (node (lf 62126769446959) (lf 1108016365720846534) (lf 3309933) (lf 62126769446959)) (node (lf 11658630518499183001628) (lf 1974385) (lf 136351522422836) (lf 11658630518499183001628))) (node (node (lf 1243022086335799300) (lf 936859236700815496) (lf 3227907) (lf 1243022086335799300)) (node (lf 26940786663433) (lf 14967087323) (lf 3342663) (lf 26940786663433)) (node (lf 106114751766673) (lf 62129454227529) (lf 3375481) (lf 106114751766673)) (node (lf 4362592315) (lf 811059) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 4630585349) (lf 1441187619047702560) (lf 140754200477880) (lf 4630585349)) (node (lf 122056529363086) (lf 15906480325) (lf 3309861) (lf 122056529363086)) (node (lf 4094009381) (lf 23622975520) (lf 3408215) (lf 4094009381)) (node (lf 103916265447589) (lf 15906676941) (lf 126453501706256) (lf 103916265447589))) (node (node (lf 1188989885118226436) (lf 6778560517) (lf 140754267504828) (lf 1188989885118226436)) (node (lf 55528894308389) (lf 8781650092566125265038) (lf 3473717) (lf 55528894308389)) (node (lf 7449600047) (lf 129757741858980) (lf 3391845) (lf 7449600047)) (node (lf 8254890043) (lf 132507192058063) (lf 136349911810076) (lf 8254890043))) (node (node (lf 11745222791) (lf 1646665) (lf 17249067249) (lf 11745222791)) (node (lf 3154452519) (lf 1080978823360118928) (lf 3375425) (lf 3154452519)) (node (lf 35737416605713) (lf 1108016365720617126) (lf 3375473) (lf 35737416605713)) (node (lf 12685107381) (lf 62129722499121) (lf 125357748158536) (lf 12685107381))) (node (node (lf 10537361555) (lf 745549) (lf 3350935) (lf 10537361555)) (node (lf 10920940892388331929608) (lf 1810525) (lf 3457353) (lf 10920940892388331929608)) (node (lf 132503030800529) (lf 57731139051561) (lf 3473785) (lf 132503030800529)) (node (lf 69823350956079) (lf 2023635) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 10000343173) (lf 7121298999747529801888) (lf 2056315) (lf 10000343173)) (node (lf 2214830097) (lf 1695823) (lf 3375401) (lf 2214830097)) (node (lf 11879686309) (lf 194620404039779) (lf 3539287) (lf 11879686309)) (node (lf 846776247694688404) (lf 1957999) (lf 1572928) (lf 846776247694688404))) (node (node (lf 110510650499205) (lf 112163609419908) (lf 2089087) (lf 110510650499205)) (node (lf 10773348923201055662084) (lf 7583965263) (lf 3408183) (lf 10773348923201055662084)) (node (lf 12819226791) (lf 61029942616135) (lf 3359079) (lf 12819226791)) (node (lf 12819325083) (lf 132507191861423) (lf 125355600674856) (lf 12819325083))) (node (node (lf 7674638256168252850312) (lf 12101532530700077023300) (lf 141304358904001) (lf 7674638256168252850312)) (node (lf 1324114368627277863) (lf 22817767492) (lf 3522881) (lf 1324114368627277863)) (node (lf 62126769446929) (lf 57731273498665) (lf 3482023) (lf 62126769446929)) (node (lf 106115557073053) (lf 13577312604388730732592) (lf 131956697071716) (lf 106115557073053))) (node (node (lf 51129505521685) (lf 1794255) (lf 3383707) (lf 51129505521685)) (node (lf 828755251310133384) (lf 761885) (lf 3195211) (lf 828755251310133384)) (node (lf 483379) (lf 66527500509225) (lf 3219847) (lf 483379)) (node (lf 140200686117051) (lf 1859763) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 13221666949) (lf 9445602264933327044768) (lf 1702429936633724986) (lf 13221666949)) (node (lf 10805813393) (lf 12322920481182758518798) (lf 3522857) (lf 10805813393)) (node (lf 15906218149) (lf 55531981545509) (lf 3440993) (lf 15906218149)) (node (lf 170428463464486) (lf 69826572574799) (lf 1966192) (lf 170428463464486))) (node (node (lf 86321394720901) (lf 6912811079) (lf 1720444884832075838) (lf 86321394720901)) (node (lf 99517145063557) (lf 7583965257) (lf 3522871) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 13208364209916567371814) (lf 3506535) (lf 8781505959783715618958)) (node (lf 35738222026805) (lf 140203773255855) (lf 109963242962996) (lf 35738222026805))) (node (node (lf 1220629) (lf 119311039013063) (lf 1157564758855909568) (lf 1220629)) (node (lf 95668787273862) (lf 1777864) (lf 3342661) (lf 95668787273862)) (node (lf 106114751783057) (lf 66527500755017) (lf 3391859) (lf 106114751783057)) (node (lf 12685058221) (lf 1153054011731607728) (lf 136354877866086) (lf 12685058221))) (node (node (lf 121506840682645) (lf 6241787981) (lf 3522833) (lf 121506840682645)) (node (lf 483373) (lf 121510666272924) (lf 3359055) (lf 483373)) (node (lf 1482805) (lf 62129722662989) (lf 3383707) (lf 1482805)) (node (lf 17114325179) (lf 17114783975) (lf 17114325179) (lf 17114325179))))) (node (node (node (node (lf 9798992004) (lf 35738356162593) (lf 25233924200) (lf 9798992004)) (node (lf 14966841505) (lf 14027432133) (lf 3211553) (lf 14966841505)) (node (lf 3288703013) (lf 23623073872) (lf 3490133) (lf 3288703013)) (node (lf 1387137825643986964) (lf 16175177933) (lf 3539327) (lf 1387137825643986964))) (node (node (lf 1122313) (lf 4899512325) (lf 17114816699) (lf 1122313)) (node (lf 29140078370853) (lf 13893165199) (lf 3326251) (lf 29140078370853)) (node (lf 4228259887) (lf 13134568224772871192612) (lf 3309923) (lf 4228259887)) (node (lf 105565532881064) (lf 13503584177088541343790) (lf 125354795368476) (lf 105565532881064))) (node (node (lf 9731956871) (lf 127007083520135) (lf 9445881518900173848766) (lf 9731956871)) (node (lf 810742502202318980) (lf 132505178579145) (lf 3244349) (lf 810742502202318980)) (node (lf 35737416605737) (lf 1108016365720846502) (lf 3342701) (lf 35737416605737)) (node (lf 106115557187765) (lf 62129856946225) (lf 139650057355316) (lf 106115557187765))) (node (node (lf 99516339626131) (lf 972888033719779464) (lf 3252619) (lf 99516339626131)) (node (lf 57727649128487) (lf 14967070875) (lf 3375433) (lf 57727649128487)) (node (lf 132504104607917) (lf 62129454227497) (lf 3408249) (lf 132504104607917)) (node (lf 69823350956091) (lf 203417839222834) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 2483200005) (lf 1441187619047604256) (lf 1153058410315055288) (lf 2483200005)) (node (lf 122058542678170) (lf 15906611405) (lf 3211559) (lf 122058542678170)) (node (lf 3020201997) (lf 193520221159456) (lf 3424599) (lf 3020201997)) (node (lf 846777897163571364) (lf 15906676909) (lf 1277980) (lf 846777897163571364))) (node (node (lf 1188989886728839172) (lf 11953940561512800755716) (lf 140754267373756) (lf 1188989886728839172)) (node (lf 55528088969221) (lf 1712209) (lf 3506485) (lf 55528088969221)) (node (lf 11879702695) (lf 125909249589412) (lf 3457381) (lf 11879702695)) (node (lf 8254906427) (lf 132507192058031) (lf 139648446742556) (lf 8254906427))) (node (node (lf 82209907429028706310520840) (lf 44535120453701) (lf 17249067201) (lf 82209907429028706310520840)) (node (lf 56628003282983) (lf 14698569875) (lf 3408193) (lf 56628003282983)) (node (lf 62126769446957) (lf 62129454243941) (lf 3408241) (lf 62126769446957)) (node (lf 12685107357) (lf 13577312605488510992464) (lf 126457259802696) (lf 12685107357))) (node (node (lf 12550643867) (lf 745551) (lf 3416479) (lf 12550643867)) (node (lf 10920940892388331913224) (lf 761947) (lf 3490121) (lf 10920940892388331913224)) (node (lf 1466419) (lf 66528037642313) (lf 3506553) (lf 1466419)) (node (lf 8523341883) (lf 2023603) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 11074084997) (lf 9445602264933595545776) (lf 8523833435) (lf 11074084997)) (node (lf 4362346525) (lf 5436465223) (lf 3408169) (lf 4362346525)) (node (lf 15906250925) (lf 15504023779) (lf 3318163) (lf 15906250925)) (node (lf 846777897163456660) (lf 69826572574823) (lf 1638472) (lf 846777897163456660))) (node (node (lf 110512261111941) (lf 125358017388676) (lf 210015244730478) (lf 110512261111941)) (node (lf 10773348927599370608644) (lf 5436448841) (lf 3424567) (lf 10773348927599370608644)) (node (lf 16040452263) (lf 57731273252903) (lf 3408231) (lf 16040452263)) (node (lf 12550824091) (lf 140203773452495) (lf 126455112319016) (lf 12550824091))) (node (node (lf 7674638256168252833928) (lf 12101532526851584983048) (lf 17249018097) (lf 7674638256168252833928)) (node (lf 96218610196615) (lf 22817767444) (lf 3547567) (lf 96218610196615)) (node (lf 106114751783081) (lf 66528037642343) (lf 3506545) (lf 106114751783081)) (node (lf 12953559213) (lf 141303419347153) (lf 136354743648356) (lf 12953559213))) (node (node (lf 121506840682651) (lf 14631420108) (lf 3178761) (lf 121506840682651)) (node (lf 828759099802173576) (lf 6241755165) (lf 3244363) (lf 828759099802173576)) (node (lf 12550840499) (lf 108807751456828358694338600) (lf 3342715) (lf 12550840499)) (node (lf 12953575599) (lf 1126035161941164210) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 13221798021) (lf 9445602263833815416992) (lf 2089211) (lf 13221798021)) (node (lf 12953329821) (lf 14027448519) (lf 3162411) (lf 12953329821)) (node (lf 15906349229) (lf 57731139018789) (lf 3473761) (lf 15906349229)) (node (lf 106115288703145) (lf 69826572574767) (lf 2031736) (lf 106115288703145))) (node (node (lf 95118293082253) (lf 6912860231) (lf 9445881521099734106334) (lf 95118293082253)) (node (lf 125906229469349) (lf 7583965201) (lf 3359035) (lf 125906229469349)) (node (lf 1450033) (lf 13208337187768711561254) (lf 3539303) (lf 1450033)) (node (lf 35738221977645) (lf 1080995317645164718) (lf 125356405981236) (lf 35738221977645))) (node (node (lf 1946329093) (lf 119311039013061) (lf 3162371) (lf 1946329093)) (node (lf 1384489) (lf 2031833) (lf 3211591) (lf 1384489)) (node (lf 132504104607919) (lf 66527500754985) (lf 3424627) (lf 132504104607919)) (node (lf 12685058205) (lf 1153054011597390000) (lf 139653412798566) (lf 12685058205))) (node (node (lf 6936696433977169445004) (lf 7315529805) (lf 3178773) (lf 6936696433977169445004)) (node (lf 163831125229612) (lf 17114587355) (lf 3342673) (lf 163831125229612)) (node (lf 29140480991253) (lf 62129722662957) (lf 3408255) (lf 29140480991253)) (node (lf 17114325167) (lf 2039929) (lf 17114325167) (lf 17114325167))))) (node (node (node (node (lf 1409359877) (lf 35738221944865) (lf 136905775325369) (lf 1409359877)) (node (lf 14966841499) (lf 15906513101) (lf 3244321) (lf 14966841499)) (node (lf 4094042157) (lf 193520221159456) (lf 3539285) (lf 4094042157)) (node (lf 11363464594523139899412) (lf 16175177901) (lf 1179664) (lf 11363464594523139899412))) (node (node (lf 40134925950981) (lf 6778626117) (lf 17248919741) (lf 40134925950981)) (node (lf 55528357437477) (lf 16040845519) (lf 3375413) (lf 55528357437477)) (node (lf 7449485359) (lf 13134568226422339960868) (lf 3342691) (lf 7449485359)) (node (lf 4228358203) (lf 13503584176538181550126) (lf 126454307012636) (lf 4228358203))) (node (node (lf 11745239183) (lf 113263121064070) (lf 9408965512754617893054) (lf 11745239183)) (node (lf 1026915284316102788) (lf 114912724066449) (lf 3326269) (lf 1026915284316102788)) (node (lf 26941055115281) (lf 1071983720075411622) (lf 3309935) (lf 26941055115281)) (node (lf 12953559227) (lf 62129856913489) (lf 131954281152576) (lf 12953559227))) (node (node (lf 99516339626117) (lf 972891882211819656) (lf 3293443) (lf 99516339626117)) (node (lf 10920940892388331929636) (lf 16846119067) (lf 3408201) (lf 10920940892388331929636)) (node (lf 106114751733905) (lf 66527500738633) (lf 3424633) (lf 106114751733905)) (node (lf 4362592303) (lf 2056439) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 4630683653) (lf 1441187618913386528) (lf 136905708208312) (lf 4630683653)) (node (lf 122058542678158) (lf 14832738445) (lf 3309863) (lf 122058542678158)) (node (lf 4094009357) (lf 1859683) (lf 3473751) (lf 4094009357)) (node (lf 846777897163571348) (lf 15906480301) (lf 1376296) (lf 846777897163571348))) (node (node (lf 92918464454791) (lf 125907840344261) (lf 137454792966332) (lf 92918464454791)) (node (lf 55528894341157) (lf 5436465225) (lf 3522869) (lf 55528894341157)) (node (lf 12819243183) (lf 129757741613220) (lf 3506533) (lf 12819243183)) (node (lf 94905178124558541550665754) (lf 140203907735759) (lf 98967321215016) (lf 94905178124558541550665754))) (node (node (lf 6493974569610265067656) (lf 40136939708425) (lf 141304358969585) (lf 6493974569610265067656)) (node (lf 6912548903) (lf 14631461010) (lf 3440961) (lf 6912548903)) (node (lf 62126769446953) (lf 66527500755045) (lf 3441009) (lf 62126769446953)) (node (lf 106115557138605) (lf 13577312605488510992432) (lf 139651399532616) (lf 106115557138605))) (node (node (lf 14698127515) (lf 181425459019852) (lf 3514795) (lf 14698127515)) (node (lf 101716705222793) (lf 6241869853) (lf 3539273) (lf 101716705222793)) (node (lf 434227) (lf 66528037642281) (lf 3539321) (lf 434227)) (node (lf 8523341871) (lf 2056419) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 11074117765) (lf 9445602264933595545760) (lf 8523833403) (lf 11074117765)) (node (lf 4362346513) (lf 7449731143) (lf 3457321) (lf 4362346513)) (node (lf 12684992677) (lf 15436906723) (lf 3375457) (lf 12684992677)) (node (lf 417831) (lf 62129856897103) (lf 1867876) (lf 417831))) (node (node (lf 110512261177481) (lf 1630279) (lf 210015244730430) (lf 110512261177481)) (node (lf 99517413531813) (lf 62127843418185) (lf 3473719) (lf 99517413531813)) (node (lf 16040583343) (lf 61029808136231) (lf 3424615) (lf 16040583343)) (node (lf 9224227824150620029082) (lf 140203773452463) (lf 131952670539816) (lf 9224227824150620029082))) (node (node (lf 12013756563) (lf 12101532530700077023240) (lf 17249018049) (lf 12013756563)) (node (lf 127005338443943) (lf 22817570836) (lf 3178821) (lf 127005338443943)) (node (lf 97318524493969) (lf 62129454243913) (lf 3539313) (lf 97318524493969)) (node (lf 12953559197) (lf 1153054011731837136) (lf 139653278580836) (lf 12953559197))) (node (node (lf 103914386186389) (lf 1679437) (lf 3244301) (lf 103914386186389)) (node (lf 828759099802157192) (lf 14832853149) (lf 3293515) (lf 828759099802157192)) (node (lf 12148170899) (lf 108807751488355205487591464) (lf 3416479) (lf 12148170899)) (node (lf 140200686117039) (lf 17114800375) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 11208302727) (lf 1613893) (lf 2056411) (lf 11208302727)) (node (lf 12953329809) (lf 16040730831) (lf 3195179) (lf 12953329809)) (node (lf 15906218125) (lf 13134568226422340206660) (lf 3490145) (lf 15906218125)) (node (lf 136902151184565) (lf 69826438291535) (lf 2080894) (lf 136902151184565))) (node (node (lf 112710479126669) (lf 1468229558850879559) (lf 9445881521099734106302) (lf 112710479126669)) (node (lf 125905424130181) (lf 101553901283135817486237712) (lf 3391803) (lf 125905424130181)) (node (lf 35737416622121) (lf 13208364209916567142438) (lf 3342697) (lf 35737416622121)) (node (lf 35738221977629) (lf 1144046262788145326) (lf 126455917625396) (lf 35738221977629))) (node (node (lf 3557007381) (lf 972891882211819716) (lf 3187075) (lf 3557007381)) (node (lf 26940786663461) (lf 1794139) (lf 3227975) (lf 26940786663461)) (node (lf 106114751766697) (lf 57731273269289) (lf 3539315) (lf 106114751766697)) (node (lf 12684992669) (lf 1007715) (lf 139654083887216) (lf 12684992669))) (node (node (lf 8117288054694580748428) (lf 6241755205) (lf 3162395) (lf 8117288054694580748428)) (node (lf 1433773) (lf 17114587343) (lf 3375445) (lf 1433773)) (node (lf 33538661720085) (lf 1639371844329504812) (lf 3441023) (lf 33538661720085)) (node (lf 1144019871287689390) (lf 25233924200) (lf 1144019871287689390) (lf 1144019871287689390))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb622f0c23b05b1 0x2ec0ca45e3847a 0x7dc08145e580ce 0x15dc29541f383e6) (w 0x14ae2bd850883ef 0x15ec25845e789ca 0x7bc065819a8bd3 0x122425080b301fa)) (q (w 0x1174231845f08ca 0x107421444898002 0x17b62bd85788bd7 0x170c2e284490bd5) (w 0x17041c185bc8bd7 0x7c40fa81028bdf 0x1074226842c83e3 0x17c62bd84fe83eb))) (q (q (w 0x13322f9c2d90a12 0x107421645f58aee 0x17e60e881f48bef 0x15e42fdc57b0a2d) (w 0xf922ffc30b0bfb 0x10222acc4730ab2 0x154c28746018892 0x15dc28046038a72)) (q (w 0x1422303c5190c0b 0x182e16c86098bf6 0x134428fc5210a3d 0x17d425444d18616) (w 0x164c0d1859c8beb 0x181c183460d8b1e 0x163c0ce85928c1f 0x184e20e842a8c23)))) (q (q (q (w 0x132a30ac1e9086d 0x15cc24046178af6 0x18662f484ca8903 0x40a30dc3ed031d) (w 0x5a410e461d82be 0x1886148842e8c3f 0x612311c4b10335 0x15ec2a5462582de)) (q (w 0x18a61c184308c4f 0x9bc251851509ed 0x5dc0c7462b81fa 0x18be14c82d88c5b) (w 0x10b2318c1690429 0x6e4216463383a2 0x3f423584a48c6b 0x12a42bb8564894b))) (q (q (w 0x18e631286378806 0x10b231dc3e30645 0x1084081463d83ba 0x99414282668c7f) (w 0x19062bb84a8850b 0x190e17c83850861 0x191628285210959 0x192616b8647830a)) (q (w 0x154c281464b82de 0xc8c16b864d8a5a 0x166c1b085968c9f 0x185e30b85788ca3) (w 0x10222fac5f5041d 0x1484282465387ee 0xfdc224840a8cab 0x19660d0840a8caf))))) (q (q (q (q (w 0x159a32dc3790861 0x1004267c4cf0ad2 0x159e30285648803 0x14ca32ec40305ae) (w 0x105421b45338af6 0x1986175842c8cbf 0x3f2331c2f704e9 0xfdc20644a38946)) (q (w 0x189e31385788ccb 0xf02333c0d901e9 0x186410543c18546 0x53c2fa81888c33) (w 0x7a40cd45f58156 0x7a430c819a8cd3 0x12a42bb84948c33 0xd940c084a981ce))) (q (q (w 0xc02335c0ab029e 0x23c04482a105ca 0x11bc28882d88543 0x7a40cd82e58972) (w 0x14362b4850c8603 0x1854336c2d90afe 0x13a2180c30107c2 0x19be28d84e98ad2)) (q (w 0x12d2338c41d0879 0x66c25ac57f0ad2 0x15842314673886e 0x40a33ac0010942) (w 0x142416c467783b6 0x72c33b467988e6 0x17ee2fd84b08cef 0x13d233dc16f0301)))) (q (q (q (w 0x15dc273467d8ac2 0xc042cf467f8a02 0x8dc22b84490b26 0xe2c19446818192) (w 0x1a161c5832a8d07 0x40a343c16f0335 0x198a0efc1cd03be 0x2ac191466385f2)) (q (w 0x22c0d981fe8d13 0x11ac234408b811e 0x11b428082d2811f 0x7fe28f83048367) (w 0x11a6169821f0651 0x18b2235c5210a21 0x104c21b468b80ca 0x2ac073468d83c2))) (q (q (w 0x1a1a348c3650d1f 0x17c16a469383d2 0xe3c081469585e6 0x10b420f842104ea) (w 0xe3e33181df0862 0x6940eb809d0431 0xe3c099812d01ae 0x102c16d824102f6)) (q (w 0x163434083f90812 0x142423984ff0d2a 0x164a1c7c23705b2 0x1644205819f0602) (w 0x3241fc8237071e 0x1a1a1c7c59f0d02 0xb64288846f0972 0x6842c8446f83c2)))))) (q (q (q (q (q (w 0x10fc09980db08de 0x32411b841d0816 0xfe4340838f0042 0x182c18440218682) (w 0xe3e30383088683 0xf6414e838904e9 0x1094081429d87b6 0x109629084ec8713)) (q (w 0x74c0f8446f8932 0x74e04e821d0436 0xb4a24cc2bd0615 0xab418644ed8446) (w 0x119423180008a13 0x1196239862288c7 0xb52239c5f305a9 0x4b410c45018a02))) (q (q (w 0x88c2de45118266 0x12942a446238b76 0x126e238849a8d03 0x40a25dc4710975) (w 0x11c4257469781ae 0x19d633a80fc895f 0x174a250c4a101f9 0x13d4137469986d6)) (q (w 0x1a6e0e2810289eb 0x7260ec81c90205 0x14740ecc5530aa1 0x1a7618683d30aa3) (w 0x108c17e806f05d1 0x108e0a7869085d3 0x13aa348c1f70929 0x15c0bc44eb8aa6)))) (q (q (q (w 0x5e633f82d680af 0x10da33fc38d0655 0xbc4169469f87c2 0x117c22e80008d43) (w 0x117e236850088bb 0x125a236c2f308e5 0xbcc18444978aa6 0xe3e1c782d48a03)) (q (w 0x134c16a84710a0d 0x1a8e20e843e88e3 0x11b223fc57108fd 0x14bc193446d80be) (w 0x15ec24945218a42 0x11541ed44b18962 0x1a9e03780808d4b 0x1aa6179860f0d29))) (q (q (w 0x1a6a304c6090609 0x189c1e7469b839e 0xfe420446ab886a 0x1abe24d80e68d5b) (w 0x1ac60c283e30641 0x10ea359c24105b5 0x1a6a35ac33907be 0x1ade10d821702b6)) (q (w 0xf4235cc3950869 0x15a42bf46278c4e 0xfe418a83488d77 0xe7c1d0862a8d7b) (w 0x1b062a583d08d7f 0x14da326c64d063d 0x17c42bc45378d76 0x14e62a985388af3))))) (q (q (q (q (w 0x17c6125862305ad 0x14b2282c5210a09 0xfe420745218aa6 0x7c4096821a8a5b) (w 0x7c22a9c1cf0d36 0x58e10b821d02c6 0x7c40ad80470275 0x58c0e7869b0aa6)) (q (w 0x56e1f8818e8277 0xb5c175805b085a 0x1b40db41cf85a6 0x4c00a8194836f) (w 0x561c983428027 0x154e1ff856705a9 0x159e1b9835d0b99 0x632311c3830855))) (q (q (w 0xfec1a446bb87e6 0x1b161f981908d87 0x10e2047c08f0001 0xc4419d46c78c2e) (w 0x134e26a84d28d93 0x1b2e11d83110679 0x1b362c381510b35 0x10fa024c0490555)) (q (w 0x14dc21c42ab8712 0x7540e381028a6f 0x5611b80148d9f 0xb4a368c57f0869) (w 0x133c10645058a0a 0xec41c446d38806 0x136236ac4450882 0x1366116826f0cfa)))) (q (q (q (w 0xe2408181fb0881 0x110c1f384448cfb 0x5c08c80c68887 0x15e0da8056802f) (w 0x1b2a08cc0310ccd 0x27c0b141b586a2 0x4ee04f813a82c7 0x2222c4670001)) (q (w 0x127407e400188c2 0x3f624f80fc88c3 0x6ba233c4bd035d 0x13c413741af897e) (w 0x127e279826e893b 0x9ba25ec4f704dd 0x13ec14d426f89f2 0x12fe29383128537))) (q (q (w 0xf92189c5250625 0x15741f244f18ab6 0xf962af83e489e7 0x119a20dc5750835) (w 0x15ec14d44678af6 0x6be2bb81ae8537 0x13ca278c57709e1 0x135423d44f38ad2)) (q (w 0x11862b8846088f7 0x130a24ec5710939 0x15cc00044c38ae6 0x3f62b980fc8003) (w 0x137a24fc573093d 0x145427044d58ac2 0x111628a844489bf 0x124225ec5150979))))))) (q (q (q (q (q (q (w 0x132426344918992 0x132605586b0898f 0xc9a200c401041d 0x18ec0c044e18156) (w 0x5c433a44f78156 0x13e60c481830152 0x13de32081f709ed 0x13ee1c8811d0859)) (q (w 0x145605e81770321 0x14962dd823b0b7d 0x173a293c3a907b1 0x10a22adc5d70446) (w 0x133c20144fb89f6 0x6600c818c899f 0xe422aec2bb04b1 0x10b40c6828d0236))) (q (q (w 0x46e1f383ed0856 0x18fa2afc60505ad 0x1586218842d022a 0x11022b4c0cd0ce9) (w 0xe4c1e74441883a 0xe54067833a8ae3 0xae413745738622 0xfc421745758566)) (q (w 0xf401f81930722 0x1b2200bc083002e 0x5d40db4577819e 0x16ee176826e8af7) (w 0xe0625e85430701 0xbb432f85fd0611 0x17f617682d28a87 0x10b231dc2eb0cb5)))) (q (q (q (w 0xbc4315463f851a 0x10dc182839b082e 0x15232dc65f0872 0xce2019c03b0066) (w 0x10e201dc311072a 0x184a333c125024e 0x15041bf46b1889a 0x1b2e084849d893a)) (q (w 0x66a36bc00f064d 0x4241bf46d983da 0x1b660b986d88db7 0x1b2236ec1350ced) (w 0x15aa36fc1270246 0xc4420283210a42 0x9f613e86da8dc3 0xafa36bc0ad0dad))) (q (q (w 0x1512135c26d04d6 0x10da371c6db094a 0x1b9e0f286e5882e 0x171e225844d0b8d) (w 0x171c2e484590bbd 0xa0e141831e8b8f 0x31a2e4c3790851 0xe1c30940c7870e)) (q (w 0x112c2fb41db83b6 0x4fc0a284a28bef 0x1ba622581da827f 0x18aa337c66f04b1) (w 0x1b1c10646eb8dce 0x14de29b85768d8f 0x1b5622981f30da9 0x5940ae81f30555))))) (q (q (q (q (w 0x1a4407442ab88a6 0x1a4618880cf0646 0xd4c2bb82970679 0x40a19ec0cf0622) (w 0x10841a48343026a 0x10c4216838707de 0x1bbe210842a8ddb 0x10aa378c3ad0695)) (q (w 0x1bce0818677070e 0x124a37ac4bb0a79 0x161421c446588ca 0x1be61c984388def) (w 0x1bee22a81dd0c85 0x1a6237ec4490c25 0xbac0d9469986e2 0x1a6a0d9c41d085a))) (q (q (w 0x58c09d86b7026e 0x574081409f813e 0x76c0f9413b82ca 0x58e337830482bb) (w 0xd241a1813501b5 0x99c14282ca83b7 0x6600c818e84cf 0x1a82165c63f0df9)) (q (w 0x7f421f463f8c0a 0x113c204466f8762 0x31c0c6469b87ee 0xf9c1f6842b0032) (w 0x31e14f83be8033 0x1a860f380d10335 0x1ade30285650805 0x1bfe1a180210689)))) (q (q (q (w 0x1402380c51f0ad9 0xb3c1fa4703812a 0xfd61c18428859f 0xaaa382c5830871) (w 0x1992155c3fb0752 0x1134351445188a2 0xbcc04a838e8ccb 0x1c2615e869c8e0f)) (q (w 0xe5421c470b82a6 0x1c3e02d845e8e1b 0x16c62d8835b0b69 0xcb200cc0190235) (w 0x135c11647118d8a 0xfe420544d788ba 0x141611185048e27 0x1c12354c0950d51))) (q (q (w 0x17841ca870588d6 0x1c5e18a832a8e2b 0xca2227c44f0815 0x11542054719862a) (w 0xfe418a86fe8e37 0x8e4317829a8e3b 0xce214dc52b0736 0xfdc22046038c06)) (q (w 0x95e27282568e3f 0x187a390c64d05ad 0xe4c38e461f833a 0x1c9632281828e47) (w 0x9041a147278d2a 0x1cae1fd83b50e53 0x10f61fd83a90879 0x113420e81d70859)))))) (q (q (q (q (q (w 0x1cbe36781f48e5b 0xe3420e81d50855 0x1cce35785308e63 0x83418583c90871) (w 0x11ac26985170b06 0xf2616c85130a56 0x60a39ac41d0cdd 0x1c7a39bc559094e)) (q (w 0x1254076471f8892 0x1cee1c1832a8e73 0x19a239ec18b0655 0x33c180473f8976) (w 0x14ec23585e08603 0xc5406c86c28e83 0x5bc27846c3848a 0x1d160b781828e87))) (q (q (w 0x83a3a3c3690809 0xe0c37744cf899e 0x1d2618a832c8ddf 0x822392c72505ad) (w 0x53c1e8474b83d2 0x1bde25d86f68e9b 0x1d3e1f68407031d 0x188a3a8c19f0815)) (q (w 0xf6a3a9c41d03ba 0xa7c1ec47558582 0x112c39a429f87ba 0x1d5e1d983d88e6b) (w 0x1ade17586b705a5 0xcb23acc1e10411 0x10a23adc315017e 0x1d7620e83830896)))) (q (q (q (w 0x1722206c4490819 0x91a18fc31f05d6 0x7ec2bd42478546 0x1a840f186748547) (w 0xefa3afc19b0af7 0x5d40c647618262 0x55430e4763817a 0xd0e1fd834282ab)) (q (w 0x6d411d80e104a9 0xea41fd834a836b 0x187600e80c484ab 0x1d961958329022e) (w 0xe0c314842907de 0xb0c024476788aa 0x1da6030808e8093 0x10a408e81b10205))) (q (q (w 0x75c21541b1885a 0xaa41de476b87de 0xa5411f476d8272 0x1dc61bc83208edf) (w 0x1a8a060c0c10cfd 0x10ba3b9c3a907f6 0x100417583790372 0xaf404b830d07a6)) (q (w 0xa2c119440182a6 0x35e06b86f08eeb 0x7160ce81c50ec5 0x1d52378c24d0609) (w 0x47c1c843af875e 0x26418547558522 0x1de6156825e8eef 0xb623bdc41509e1))))) (q (q (q (q (w 0x191416a477d852a 0x190e0eb86428eff 0x1cc213ec3cb04f9 0x112c3b94731889a) (w 0x10361fb840c8ee7 0x1bfa321c4590c85 0x112c3a946ff87f2 0x15ce1ac85728ea7)) (q (w 0x1b8201dc34d0075 0x107416546e1869e 0x576229815c8597 0x1a42229c3530a6d) (w 0x11240d9453786a6 0xd1c1f4834a8367 0xd2e1fb844e868f 0xb2a227c3530aed))) (q (q (w 0xac414d42cb8892 0xd741b485d08537 0x16241a7858a8aef 0x1a4605586388b17) (w 0xabc3b485bb05a5 0x9ba15ac253056a 0x1a222ddc2ed05e2 0x159c2d846898622)) (q (w 0x10c43aa80828acf 0x4940d386748b63 0x12bc34380e70302 0x33c0b784bb0936) (w 0x39c0838180824b 0x5bc24d84af024a 0x11940734125819e 0x33c1a986df0256)))) (q (q (q (w 0x3c222412b889e 0x19040fb81850646 0x2ac188816f092a 0x1c0c2446586a6) (w 0x4960b784af024a 0xc8414083c50db5 0x39c09285310646 0x11842a0846501d2)) (q (w 0xc4406783530946 0x113c055816f0256 0xf9620c83e48257 0x4ac1f282810939) (w 0xc8c19083c50212 0x113c19e81250a62 0x33c1a980e901ce 0x2c40c241258622))) (q (q (w 0x58e11181628503 0x6e416a86450311 0xcf6214842b05d6 0xf9620f82f70c79) (w 0xc8a230c25d07ad 0x14cc2758521036a 0xc4427684ff0a06 0xa2e1458430836b)) (q (w 0xb5c232c7690b75 0x6a40cd449d89da 0x8ec19c41a9834e 0x19161b485b88673) (w 0xc361ff87010619 0x18e22e847d00c5 0x2d223ec23905b1 0xedc22340b5820a)))))))) (q (q (q (q (q (q (q (w 0x1c062248670888f 0x1d56091812907a1 0x10e22ffc5ff0d71 0x105421a46278c4e) (w 0x1e0e271823e8f03 0x9ee185827b0611 0x1e16222848f01a5 0x11d23c3c76904dd)) (q (w 0x1114245478988ba 0xaec31340b38166 0x1e3615d83d08f17 0x17723c7c2ed071d) (w 0xf5a3c8c3f707f2 0x9ba3c9c385058a 0x89c14a8795811e 0xb4c16c8305001e))) (q (q (w 0x1814286851f05aa 0x1e5e2be857f0b06 0x4fa3ccc6630c79 0x1e6e105820f03c6) (w 0xabe157823904a5 0x63400981770009 0x163c30886308027 0xa9c13a418d8402)) (q (w 0x1b54332863185c6 0x74435885f9051a 0x64a36ac6e902ba 0x101405185650e1e) (w 0xfb41fb859d0dc2 0x6342cc83530daa 0xbac226815d0ee6 0x74435883790bf2)))) (q (q (q (w 0xb8c13a415d8b2e 0x199422083b5031b 0x17e4146844d07f6 0x11020c9c1d10d62) (w 0xa3422686650c62 0x18c60e886b10bf2 0x178c15c82bb09b1 0x1814295830d05a6)) (q (w 0x158c02e83190122 0x154c1c882190aca 0xd5407f813107fe 0xb7c2cc859b077a) (w 0x188c0ae40ff84ea 0x5760e8841d089a 0x7443cc80ff0b19 0x86207fc28d05d6))) (q (q (w 0x184409e86cd0142 0x16c0ec818f079e 0xbec1ff85530ad6 0x7442cd82eb0402) (w 0xd541f68379051a 0xe4c07f82730b36 0x744358841d089a 0xfdc2ce815d0bf2)) (q (w 0x2860c985990c62 0xb8c07fc2ff04e9 0xa3422680a10886 0x7e40e886b10bf2) (w 0x576175842e8143 0xbea0c9c2890515 0x9ce2158431083e 0x18340b780ab0309))))) (q (q (q (q (w 0xa2e01a80048513 0x20a07ac11901ea 0x2ca08ec11f023a 0x2ce0c08183001a) (w 0x12fa146c17f064d 0xe8a186c23b0ed2 0x8843ca4127824e 0x13d426a823e864f)) (q (w 0x1d1c357856e8887 0x154e067868689ab 0x3aa2fcc1ff0aa9 0x4440954631819e) (w 0x5bc2a9818103da 0x124c29985e90c82 0x2ac24a81f70642 0xc82095c3530622))) (q (q (w 0x4ac07344938e66 0x1e0a357c0ab019e 0x187419446b1811e 0xfec33246d58656) (w 0x17b434f819a8ccb 0x1c3e2b785630976 0x1aba399c2eb05a5 0x88c34446af86a6)) (q (w 0xae3c4802a8d13 0xb620dac35f0369 0xce2304c23b0c12 0x17fc28b83df0a66) (w 0xe5415d83570616 0x17fe15d83048673 0xdee1be837b0c55 0x19b611d866d0d71)))) (q (q (q (w 0x3aa3a3c39f0869 0x8ac1914783866e 0xe6c1e84789815a 0x7ac0f284a28f33) (w 0x1ae41ef833a8f3b 0x3c031479f872a 0x37c0c047a185a6 0x94418247a38d0e)) (q (w 0x3b2128c2b505a2 0xb4a3d2c007015a 0x1562141c2270506 0x29c35f47a785c2) (w 0x922364c6c901ce 0x98c02982a5008a 0x14e3b782d8808b 0xc2414a82ed09e9))) (q (q (w 0x92618582d904f6 0x9ee21784130869 0x33c31880b501d1 0xa9622286b10916) (w 0x2d607480b501d5 0x1ea6005824f09ad 0x10e23d5c5690845 0x80c34f47ad866e)) (q (w 0x15640cb80b48407 0x65e25f848b05c2 0x33c26b801101d1 0x1e523d7c7a90476) (w 0x65a3d8c2250472 0x8943d8808f088a 0x65e13f87af0f52 0x18f422d83d504bd)))))) (q (q (q (q (q (w 0x16340ee82eb02ba 0xcdc36443d585e6 0xa5c25e8443027e 0x1b9c1ea8413086a) (w 0xbb411b83fd0866 0xf4a22dc5930b2a 0x166c1bc814f0ef2 0x167c20e85f702ba)) (q (w 0x164c2ca81dd08b6 0xff42c882dd0b1a 0x17b4299856f0936 0x8dc175856b03b2) (w 0x10142b1852b05b2 0x334315445b85e6 0x6ac2ac40cd847a 0x87c111845a8bef))) (q (q (w 0x104c30a445b84fe 0x8dc10f859507aa 0xff416e84330b26 0x110c012878287ab) (w 0xf3c156829504c2 0x166c1bc814f07a6 0x167c20e875302ba 0x164c0ee859507aa)) (q (w 0x16442cb82dd0b1a 0x15ac0ec85ed07fa 0xbb411b827f043e 0x14ac16c819705e6) (w 0x10142b1856f0936 0x3a40cc843882bb 0x135c2218011052e 0x5721eac7af0f52)))) (q (q (q (w 0x51c26a415d88b6 0x7bc0cc84a1014e 0xc2c21c809903da 0x16ec2438295052e) (w 0x147c2f6808f08c6 0x158c29582d90ada 0x116e10082f3080a 0x2862c880a10b3d)) (q (w 0x116e0ae822b08b6 0x14ac16c85ed07a9 0x57422d81970142 0x14ac16c856f0936) (w 0xbb413f84050ac6 0x159430282d505ae 0x23c2dd415d880a 0x10b43468216832f))) (q (q (w 0xbbc17a879487ab 0x3407642ef80ba 0x112c31e42f5800e 0x167c20e858d0b36) (w 0xa5414b83cc88b7 0x5060a084a08d1b 0x2d43d881990cbd 0x15bc24d82230442)) (q (w 0xb64222848b0bda 0x2d620285630a56 0x122e05281bd0311 0x10dc14b841504dd) (w 0x7b432f46c98872 0x29426b84890f62 0x12ec0b786250156 0xb642f6856f095e))))) (q (q (q (q (w 0xb5c13f85630a56 0x10142b2860505aa 0xc3420a85588dcf 0xc3611182210f62) (w 0x2d213ec27d01d9 0x158c29582d9049e 0x4441bf40b5880a 0x93e05584c90312)) (q (w 0x1b9e31280a90dcd 0x1222372c1ed0dc9 0x1d4e055816f014a 0x10142b784af0dcd) (w 0x1dbc2b982be8dcf 0x2d414a827909ae 0x13f416983050126 0x23c179850109c6))) (q (q (w 0x14cc2b2860500c6 0x14ac16c856d0a3e 0x49a05ac3ff0ac6 0x129425e81490a8e) (w 0x10dc3648297082e 0x66406782f10872 0x3a416985fd0cce 0x1c007800d05ea)) (q (w 0x15bc24d815d016a 0x14ac16c85650c0a 0x2d61ff85630bda 0x49e20b81a7086d) (w 0x6640e0810701cd 0x17fc35841c183d2 0x32c14b83a305e2 0x154c34384390d92)))) (q (q (q (w 0x1b943a981810382 0x1da42318549098a 0x1a540b786e700c2 0x12bc24d84bb016a) (w 0x147c2b286050ade 0x14ac16c85ed0ada 0x50205ac3ff0ac6 0xe0c1974141828e)) (q (w 0x48c01580e8828f 0xafe23184a10282 0x1562262c56901ce 0x1e9a20cc4a10832) (w 0x2ac13f87b10626 0x5bc31282d505ae 0x32c25045018476 0x9fc26b454781ce))) (q (q (w 0x106a2b4c2d505ae 0x1892170c2e10356 0x15a2312c0610152 0x189422286910a02) (w 0x6ec09f85468a03 0x151e0b78181037a 0x189608381a9057d 0x152435883a5089d)) (q (w 0x6b42ac43a5811e 0x5cc06f831b0336 0x1ac436f83a481bf 0x128406f86e08637) (w 0x113c36f8149078a 0x118c29986b10636 0x52637882d281bf 0x16ec3b487b105ad))))))) (q (q (q (q (q (q (w 0xc6e11c82ed05e2 0x18142b6851f0292 0x158c29582d90aca 0x12bc2804149880a) (w 0xb642b286050ade 0xb4420285630a56 0xf160cc8208874b 0xac2a380eb02fe)) (q (w 0x126c2698249012e 0x15b428f856f095e 0x14ac030844508c6 0x1e8a075c4050ac6) (w 0x9240b881bb040a 0x1842228463027e 0x15bc25784bb01d6 0x15b428f85630a56))) (q (q (w 0x18141d282d70292 0x1dda075c4050aca 0x1a1c01c80e1009a 0xb840d680fb0302) (w 0xc4c0b785590836 0x12ec2f182950532 0x11dc222847b095e 0x14ac16c8463090e)) (q (w 0xb840d687a28073 0xc4c0b785590836 0x3ac2dd85e30072 0xb5c0308769088a) (w 0x12ec17682f1074a 0x15b428f856f095e 0x14ac2b286050d2a 0xc1201cc4050ac6)))) (q (q (q (w 0x184070c4d704f2 0x147c01c82d505a6 0x10142b286050ada 0x170201cc0b50292) (w 0x3ae2e285bd0eba 0x126c076814f08b6 0x18c2b78007001a 0xbcc17580b50806)) (q (w 0x164a07dc03902ba 0x3ec01c80a18142 0x24c01540fb816a 0x9a413c82a5060e) (w 0x3c03186f109ae 0x14ac28f82d305b2 0x158c2b6849b0c0a 0x574202856f0aca))) (q (q (w 0x1e8201cc0fb0072 0x3ee1ff85650c0a 0x1a3c3b78755049d 0x128c15f84e30a8a) (w 0x5c40478445098a 0xbc411582230222 0xb5c26481850312 0x151a09fc0ab05aa)) (q (w 0x118c2b784af0936 0x2620a4c405088a 0xdfc18583d102a2 0x13dc14a82970222) (w 0xbc416885bb09c2 0x151434a856d0a3e 0x52423184870ed2 0x14ac16c813f00c2))))) (q (q (q (q (w 0x18142b581d90ac6 0x7dc2b7849b095e 0x5fe05584050aca 0x6b62d486630b61) (w 0x6a626a81a90281 0x1a9a102c2550b31 0x16b4321827505ee 0x6a406481ad040a)) (q (w 0xc1c04880990b26 0x1ac43b781b90526 0x171c0b781250302 0x14cc25d8319016a) (w 0x8dc34a856d0a3e 0x121c3b484e300b6 0x4fc030814908c6 0x7642b1852b05b2))) (q (q (w 0x15bc24d84af0ad6 0x5fc27680ab03ee 0xe420285650c0a 0xac13e86e08293) (w 0x52418282bd0ede 0x147c055817f09da 0x151427180610ada 0x15ac0ec813f0ed2)) (q (w 0x12bc2b2860503ee 0xb6401c856f0936 0x4fe20285630a56 0x119c0e182070615) (w 0x11fc263819900d2 0x1b8c14a85410a8a 0x42409186cb0db6 0x1a40e184668293)))) (q (q (q (w 0x121424084c301fa 0xf2c18581990132 0xf7c0a4814f02a2 0x3a4091810907c6) (w 0x343d287890dae 0xbc41798063000e 0x4fc0ae803905da 0x15940fb856f0936)) (q (w 0x14ac16c856d0a3e 0x18c207ec4050ac6 0xa543b7802b01be 0x138c18483050126) (w 0xb4c1158063011e 0xe405a80fd09da 0x126c25d813f02ba 0x147c2b286050ade))) (q (q (w 0x158c29582d90ada 0x8843d84039880a 0x37e0dc8758816b 0x3f605586250d1d) (w 0xca2084c0cf067d 0x2d4358413f87de 0x1c12c4149801e 0x3161c680c482a3)) (q (w 0xac07186d90281 0x5cc2fb40e388c6 0x5760a783d28283 0x163a0bfc1e70945) (w 0xdc13041a98072 0x7c40aa8212835b 0x816337867c8387 0x1c42103c3110641)))))) (q (q (q (q (q (w 0x7ec0db4221817a 0x2cc0828208836f 0x6f425142498302 0xe2c13a424f8376) (w 0x9f61c6842a84c3 0xa662c6805f0b21 0x10bc01e803f0721 0x904131403d8106)) (q (w 0x7f422342a58586 0x1a542d242bf87f6 0xc1e05e87488587 0x5660ac81610205) (w 0x61416b801108c5 0x15bc257816f0ed2 0x1320b0c5650c0a 0xf2189c10d020a))) (q (q (w 0x63c0ca83f1017a 0x97c2ca403d83ba 0x1da432e821f049a 0xc2c15682950b76) (w 0xb6411b83fd05ba 0x165401b826484bf 0x197410f831b067f 0x166c15e83048637)) (q (w 0x8640b381690b0e 0x2740d4844d03ae 0xe962c986950b1a 0x16341d282eb0e59) (w 0x181428f81f90d2a 0x28420285650ada 0x25407d43a58b26 0x12207dc2d50612)))) (q (q (q (w 0x9d42ca82ff0776 0x1b4037855d0206 0x20408e80070522 0x16c16880630106) (w 0x77420e82eb085e 0xbcc2c6809b0b22 0x87c05a833e823b 0x10042c3811d0cba)) (q (w 0xbb4179841d08b6 0x6a42c880fb05d6 0x159430283fd05ba 0x7642b6851f084a) (w 0x14ac16c82370ad6 0x3ee1d284050ac6 0x9342c381ad0b29 0xc1410f8097055a))) (q (q (w 0xff416e82d30612 0x77c040411d846e 0x9d417e806f057e 0x16642ca8037050a) (w 0x16ec14985e30472 0xff416e805b0ed2 0xbac11b85630a56 0x25c2c3831b083a)) (q (w 0x163408e825f0122 0xb6411b80fb0d2a 0x15b4302852b0a3e 0xe9420285650ac6) (w 0x3ee1fe81a905ba 0x10ac1ee81310ced 0x4761c282c50f26 0x126207fc2fd01fd))))) (q (q (q (q (w 0x55c0ef41ad812e 0xb1c01f80550106 0x1940338004807f 0xc413140558b1a) (w 0x6f4057818080cb 0x2cc0dd84a280cf 0x3ee07d859e8167 0x166a0abc293077d)) (q (w 0x11642c380910932 0x354011802f0426 0x140f882150096 0x2dc05d81550206) (w 0x63c0ca817502ee 0x16442c9861103a2 0x147c0d4803900b6 0x14ac16c82370ada))) (q (q (w 0x992011c3ff0ac6 0xfc4310402f8062 0x63c01e80b70082 0xf62f281950106) (w 0x12e38681990f3d 0x116401e802f00a9 0x74404e859507aa 0x164c2c680b50c22)) (q (w 0xbac17682f30b22 0x8c16b82d5043e 0x14ac2f682d9046e 0xffc2b285630c0a) (w 0x3ec01c83fd05ba 0x1b40e140238352 0xf60f8808c805f 0x102036c02f0101)))) (q (q (q (w 0x1f4109828f02ce 0xbe01781f100da 0x1060e8815b0c65 0xf62036c15f03e1) (w 0x34a03ec5c10bde 0x894193408d8252 0xb5c15b815081ab 0x1524114823f0746)) (q (w 0x124424f800109be 0x4a4069848d091e 0x1c3c20a8297066e 0xe40f486150872) (w 0x10942f685650c0a 0x158c29582d90ada 0x1dea0a8c0fb07fe 0xc44141415b897e))) (q (q (w 0x8a0ccc1f70c0a 0x23421c402382a2 0x23c0ad408d8d0e 0x56e112822301aa) (w 0x118c25081ef0d91 0x49c008810b011e 0xbb40b084f48217 0x14ac23e85bb05e2)) (q (w 0x58601184050ac6 0x6140c1827f0215 0x132085c16f05ae 0x602083c10f020e) (w 0x128404c81070626 0x18bc0f781ed0616 0xbc42dd86c9052a 0xb424382d902de))))))))) (q (q (q (q (q (q (q (q (w 0x1da4231845d08ea 0x584085805f00c2 0x12bc01c82d902a2 0x14ac2b2860508f6) (w 0x15b428f85630bda 0x8c07d84050ade 0x26614882748073 0x8b413783110ef5)) (q (w 0xc1414a82790ede 0x136c27182d9061a 0xb4c16a80610ed2 0x1594302816f0072) (w 0x15b428f85630a56 0x8e01180fb080a 0x103a01cc55107a1 0x35416b40fb85b6))) (q (q (w 0x2e605c867e820f 0xa8a087c3ad0689 0x183a0a8c1030712 0x9d20b0c4ed0576) (w 0xa0c36441a985fa 0xf7c047860503ee 0xd0421b805d0a32 0x1c1c38185430f2e)) (q (w 0x70e04a82f303d2 0x95a0f7c0230b39 0x40a109c29b0472 0x19fc0814229871a) (w 0x4b433b87630d76 0x1e52079c0f301ee 0x3403140f78bc6 0x18140fb82d70646)))) (q (q (q (w 0xc4411d825309ce 0xbcc04a8160845b 0xb2c1c886fc82c3 0x93630385fe847f) (w 0x182c2ff425789da 0x3ce05e80f284bf 0x13fc299803b0b35 0xee111823b05ae)) (q (w 0x8b2132c4550821 0xce412f82bb00e6 0x88c2cf859b0076 0x99429685990476) (w 0x16540f782db081a 0x6c3ba403b8b2e 0xfb40c8832d0656 0x6e05e80fb07d2))) (q (q (w 0x3c201dc1ef0076 0x1bfc33b86dd0262 0x3d2039c6c5032a 0x1bfc08186970262) (w 0x63c1f9817502ee 0x2dc0e1858d03ba 0x115c2c9805b00e6 0x8d413140b78e26)) (q (w 0x1d84063827101eb 0x46412283470262 0x18b2063c03101b2 0x1794063800500aa) (w 0x1c1c06cc58d03ba 0x1c6c22b8593016e 0x10cc2cb83f90e26 0x10541688796816f))))) (q (q (q (q (w 0x15f40fb84f10646 0x28c0b6859b0e1a 0x186c0ca818f0e36 0x16c0e1858d03ba) (w 0x19207dc1e90622 0x9d402a82430582 0x1bec1f2861b046a 0x7742f284550e36)) (q (w 0x8ac07b40658b1a 0x143416a82d705da 0x15f42bf86050332 0x1c1c032859b0e1a) (w 0x16642cb81e901f6 0x2441c740b7816e 0x10b402d861f05d6 0x1d441f3861b0236))) (q (q (w 0x2dc2c981d108ae 0xfdc2248658816f 0x2dc0b6c59f0237 0x3da05bc1ef0076) (w 0x1c6c06341758a56 0x34419d40c787f2 0x1c1c2c9418f8732 0x14540e8805b00aa)) (q (w 0xd405e80050026 0x2dc009c0f30062 0x193416940358076 0xa6c27282ae8077) (w 0xd601a8590832b 0xb5a116c31f05a5 0x6842ce400b8016 0xd62c88023006a)))) (q (q (q (w 0x11ac29c85830d69 0x8f41cf82d90a1e 0x10ac1c381f08487 0xf9c0e88245842a) (w 0x68438d859302d2 0x5641d8807c84e3 0x1f61e181cd03be 0x10ac10b838d03e1)) (q (w 0xb5c0be832284ff 0x5f630281f709e2 0xd1a141c0b10c95 0x12bc12442858726) (w 0x25c385424989a6 0xa5602f8706851f 0x94a151c6c905b1 0x9242c242538bce))) (q (q (w 0x3542dd82d2856f 0x6ec350865f094a 0x12ec3028583037a 0x144c285846b0492) (w 0x3740f482d90486 0x35611d803502de 0x1ac215fc2bb0c11 0xf7c30142c58736)) (q (w 0xe54336823b0bc2 0x14e0298304858f 0xc4e16d86530b3d 0x1e5218dc0a3030d) (w 0x8dc142431f847a 0xc8e157849c850b 0x2320bcc1790ab9 0x42f485ed091a)))))) (q (q (q (q (q (w 0x192c0c28225094e 0x3da193c1e902de 0x13c42868281082a 0x15f42bf84af0332) (w 0xc440b7870d0b0a 0x15a400882d681ef 0xce63208605030a 0xcee04b81530419)) (q (w 0x1c84113822b063d 0xce219fc31106f6 0x7643aa437b82de 0x1a4c04687850b02) (w 0xe16000848d03d2 0x146415781970609 0x1dec2be438989d6 0xc44121870d04de))) (q (q (w 0xa0e11582828733 0x19e21cfc14d0941 0x10e404684ff066e 0x8221d1c79705a6) (w 0x134c0fb837f051a 0x16142be80f90246 0x16ec121808d0f0a 0x37434983a305e2)) (q (w 0x12343b4854503d2 0x3e601a80610002 0xb4c16c82f10d91 0x12ec302846b0b0a) (w 0x17f2146c4b30972 0xa3407c865f0af2 0x3e601a876903d2 0x90c36482e50119)))) (q (q (q (w 0xd406e826f0f2e 0x25c268833a85cb 0xc4406884188677 0x14640cd806700a6) (w 0x181425d84af0a56 0x3460b7850709fe 0x2320cdc2bd0675 0x17b416c8439066e)) (q (w 0x4349848d0a56 0x141c27f80b10976 0xcde0f482d70c96 0x19d219dc0d105a9) (w 0x9ac0ff40b18162 0x150c32f80970b06 0x88c11382d105ca 0x1da427e81e901f2))) (q (q (w 0xd40308445091e 0xe640cc857c81f3 0xa341c2426b8e1a 0x37417682d10aea) (w 0xd43b481e900c2 0xfe17c803e86ff 0xe6c21c84b50709 0x37417685bb0aea)) (q (w 0xe6604781e9006a 0x34616a80d105c9 0xc7c1cb86030bc5 0xb9617882ed0b76) (w 0x1a8a0bfc1e302fd 0xe8e1fd83b703fa 0x18521d2c38d0c25 0x18a420981b9056e))))) (q (q (q (q (w 0xade0f4816f07ea 0x7340ef81590ead 0x1bbc0ac829e839b 0x10a20e6c383039a) (w 0xa7e1c5822f027e 0xb6c163852d0b31 0xe40d643bb8b2a 0xa3201cc2bd02a6)) (q (w 0x84c1c284b302b6 0x1da40b782bb058e 0x66c22e84750052 0xd403080dd03d2) (w 0x2425d84888053 0x5e428381bd0376 0x5bc16b83370e4a 0x15f20a9c2c7064e))) (q (q (w 0x5bc38680f70672 0x17b404640f783d2 0x7a4169828d09fe 0xe142fd830482b7) (w 0xa9413a82df0aea 0x16641bf815b043e 0x1114247876901ba 0x26c01b803f00c2)) (q (w 0x161c014859502b7 0x7bc22a859b0336 0xa542c6805b03d2 0x1a842514029806a) (w 0x92425d81bd0376 0x84e386826b0b0a 0x1843b484450052 0x7a401a816f01ba)))) (q (q (q (w 0xa60f784550b36 0x7bc22a81530b35 0x54e06e80350052 0x87c11187490b2d) (w 0x166419380a302a6 0x166c01a80dd058e 0x54e01481ef08aa 0xe6424784dd01a1)) (q (w 0x1114000808f08c6 0x3dc0f48283044e 0x11542cd802902a6 0x1be2068c03503de) (w 0x165c19c871d0afa 0x9ac068833684d7 0xa40a980f70b32 0x115406e81e90b36))) (q (q (w 0x164c01a816f03de 0xe22014c1ef08ae 0x5e428186050012 0x2615d82d70c96) (w 0x7bc22480290b3d 0x181414d81068053 0xaec18585190a2e 0x77c37640d18f1e)) (q (w 0x198c15b40d781ae 0x3e42cb8107839a 0xa406e859b0b1a 0x166207cc03500be) (w 0x73616d81538d5a 0x161a152c24b058e 0x16540f4819b02b6 0x3e401481ef054a))))))) (q (q (q (q (q (q (w 0xd402f858d00b6 0x7a43b484450426 0x37403080f902de 0x23c25f40f9806a) (w 0x1cdc112822302b7 0x88c19b42138e4a 0xade16d8408854b 0x3540e6432787f2)) (q (w 0xd406e824b054a 0x3560f780f90052 0x35c13682eb0f2d 0x23c11b86b10d92) (w 0x12ec2c1808c81af 0x35c16c851308d6 0xcdc2228227091e 0xfe42c6826b0506))) (q (q (w 0x5bc14a80dd0b32 0xcec137408d83d2 0x118c11384dd0b76 0xa0c19b8001011e) (w 0x1eb416c400183d2 0x12cc285857d0d26 0x374121800106f6 0xd40f480d501f2)) (q (w 0x35c046859a81af 0xa40f7803501aa 0x1e5c364408d81f2 0x89c136847301af) (w 0xcdc0008399011e 0x3dc2cc826b0506 0x2340b781e901aa 0x7bc01a80dd01f2)))) (q (q (q (w 0x5f4209822c811b 0x16b206ac60503ee 0x92c15b40f780be 0xbfc1da870082fb) (w 0xe8c0ef842d0cc6 0x167c20e85990b1a 0xa404682950f22 0x167a0e6c03503de)) (q (w 0x92c189422d811a 0x23601481ef011a 0xe1c121c2ff0cf9 0x77c216842b0cc6) (w 0x13a189c41d0cde 0x161c3b680370136 0x47c17f828f0e02 0xbac3318379022a))) (q (q (w 0x1074216842b047e 0x13e1fb83130b36 0x15e02b806b059d 0xaf41e685510615) (w 0x1fc048809b0b0e 0x10a41bc829100ae 0xbfc1c982750cc6 0x7f438f86a305fa)) (q (w 0x107418b804f03be 0x1ae1fb83130b36 0x10ac331838d0485 0x45620e81df085a) (w 0xbfc13a8663053d 0x4540fe871f05fa 0x4e4351411587ee 0x1e403b81fd0112))))) (q (q (q (q (w 0x454027806b03be 0xfdc04685950b1a 0xa540e68331045a 0xd401481ef02f6) (w 0xc4411180d4809f 0x1e6163859a80ef 0xb6c22882650b3e 0x1c4c12585930b32)) (q (w 0xa41fe80dd0c1a 0x2740f882168113 0x6e418d408d83ae 0xfa41f386230e76) (w 0x354025859a81ab 0x13fc25785330bda 0x163414c86950a0e 0x5bc0bd80b9011a))) (q (q (w 0x4dc367404b87d2 0xab410e821b07b6 0x5a41c783050122 0x166c0c7833e81ab) (w 0x146420a841701aa 0x181411e85330ab2 0xbcc34a846d09fe 0x5ec014858d0532)) (q (w 0x356188803502de 0x16413180310515 0x4dc03a807b0782 0xb0410a821d07b6) (w 0x57c0e9405982d2 0xec10f80590722 0xbac33182f906f2 0x3540eb842d0856)))) (q (q (q (w 0xfb402585970622 0x102c2cf83e707d6 0x16642c985950cae 0x183438980350112) (w 0xa601483fd01ba 0x2740e9806d042d 0x12e29981248077 0x2ac0958185094e)) (q (w 0xbc416a406d82de 0x1c9425687af0caa 0x1d4a03ac16f0306 0x4f4073807b8152) (w 0x7b403a81b9042a 0x142c2a982d903c2 0x5bc19c84b3092a 0x38a03ac06d019e))) (q (q (w 0x4ac07481250dea 0x33c0b780ab0d5e 0xf9c13e808c8113 0x2360eb85970816) (w 0x1d403080890532 0x1d6014817b0b1e 0x1c6c0eb83e70c45 0x3562db85a10b66)) (q (w 0x1ec0c2825101d1 0x354067855303da 0x181403b84eb0a2e 0x14ac25d849b095e) (w 0xb64289850b0a1e 0x8ec0b782c708da 0x192203ac02900ea 0xb6206ac0ab0446)))))) (q (q (q (q (q (w 0x129c20a852b016a 0x2d60c187250426 0x13fc25d814100f5 0x191c16a411f8a0e) (w 0x2a40ad811e8257 0x141c2578183030a 0x1c4c2cc411f82de 0x166a03ac0750283)) (q (w 0x110c37683790d1a 0xbb417881d70862 0xb5411b858d05d6 0x76432a82d90d2a) (w 0x129c25584ad0a56 0x2a42b4415b8b32 0x56c1448185023e 0x16641fc860d02de))) (q (q (w 0x16c20adc3fd00ea 0x1ac414986630dda 0x9d20afc599046e 0x190c37682e70d66) (w 0x75c2d88081085a 0xc3c3b8876a831f 0x63c33182410692 0x7dc0c080fd0192)) (q (w 0x142c25d849b095e 0x2ac0af82d90a26 0x16542cc816f0632 0xf207ec09d03ae) (w 0xbdc1c682a700ae 0x75c216842b0cc6 0x198c2b0403d813a 0x1af41498219026a)))) (q (q (q (w 0x10ec11b86b103c2 0x13c4285857d05b2 0xc541c9803d0826 0x3f42cb84bf0e3a) (w 0x10240b78769013a 0x18402d859907f2 0x56c0bd829903ae 0x15e03a83fd0c1a)) (q (w 0x16640adc24b064d 0x7040c0405780ae 0x12bc2a981ed00f6 0x7060b784bb0936) (w 0x73617580e105a5 0x7343b3879f0b35 0x141c291853d0b0a 0x5ec02f80cf0382))) (q (q (w 0x117426080890b2e 0x1954005408980c2 0x39c07484ad01c6 0x154c0f6807b030a) (w 0x5bc19c84b3092a 0x2e044806d019e 0x13040e0851305b1 0x8ec02f806108ba)) (q (w 0xbac3b380788113 0x1a242cb808905aa 0x8ec33c84ff0a52 0x1d430680570016) (w 0x2e0bd802907fa 0xee415382a90115 0x4e415086bc80af 0x1d61df8135026e))))) (q (q (q (q (w 0xb52005c00b0b25 0x105c0664079849a 0x102407e85968113 0xfdc2cc83b50e3a) (w 0x7d4331806100b6 0x22e0bd829903ae 0x14c4294849b0095 0x5bc18880ab0642)) (q (w 0x165408a85968097 0xde4025808a819b 0xa6406681d70c26 0xfdc2c7817d02f6) (w 0xbac396858c8117 0x7d2071c2d50d2a 0xed418a8685031a 0x11042cb80a30372))) (q (q (w 0xa240c28183087e 0x38c28384af03f2 0x5bc1fb841d07fa 0x188c09083bc81cf) (w 0x2a40dc82a70cea 0x11040d38597014a 0xa240c28183087e 0x12ec25781f90aa6)) (q (w 0x3a62cc816f083a 0x39c074850701c5 0x38e32b83f707fa 0xa42c7859f0116) (w 0xde4025400b8016 0x193c1f180d48117 0x10fc153844081ab 0x2c2c940e7883a)))) (q (q (q (w 0x74430d87508017 0xc7a074c591033e 0x1c2207ec2d90f02 0x9fc2c386cd0122) (w 0xbac1bc859b013e 0x64319842b0c46 0x67c0e8875107ce 0x2c014858f0b22)) (q (w 0x16fc16385c08017 0x1e241ca80fc8033 0x7dc0cc846b0b02 0xa629a853b0a72) (w 0x10fc1c987410211 0x164a04fc23b083a 0x191c34a400b8016 0x15c03a40fd80be))) (q (q (w 0x76a03ac71d00af 0x9c0cb4109848e 0xc440148572826f 0x2c22b85928053) (w 0x4e61f1864e8017 0x356055822301a9 0xca419581d50c39 0x13220bec3830c46)) (q (w 0x141c28184af0a42 0x6662578188831b 0x7f433b83a50cf9 0xeac1a341a78882) (w 0x198c2cd86b30383 0x7362cb818f06ca 0xb04001801f01e9 0x84288859b01b6)))))))) (q (q (q (q (q (q (q (w 0x7341b2866305f2 0x163c2048597031e 0x75c22b840b0346 0x104c27986d08043) (w 0x1c7401e84bf0726 0x16640108319062a 0x115c20482db0ea2 0x9741ee4021813a)) (q (w 0x1bbc3b583290276 0xd642cb859b0706 0x75c3b4802106a6 0xb6c3a8805b0532) (w 0x5bc0d1858f0812 0x1bb2010c4570816 0xb540eb823705d6 0x14ac32a858d05b2))) (q (q (w 0x129c25680fd0b36 0xff414480ab06ca 0x102c0b781a30b1e 0x3d6005802108ae) (w 0x163421a84130079 0x47c19c86950afa 0x16642cb831502de 0x3d42cb871d0726)) (q (w 0xb6c12587510b32 0x102c0d1858f0812 0xf6005802108ae 0x7b4257807b0309) (w 0x12cc16a85530a0e 0x166c3b3833905d6 0xf41a983590b2e 0x1d442c7816f0042)))) (q (q (q (w 0x102416d824b0346 0x164400584570816 0xeba010c4570ea2 0x198c2cc859b0556) (w 0x3340fa835306ca 0x167c071829903ae 0x115c005858f0142 0xe1c0f9403d8496)) (q (w 0xb6c010803c80f7 0x1d4420584090346 0x1662010c59308ae 0x87c02c403d87f2) (w 0x10b4175866305a6 0x16634a858d03ae 0x61c09080af0161 0xa6412281b90d9e))) (q (q (w 0x12bc2ac841703a6 0x5a402c850709fe 0x5bc2cf82db0b36 0xfb41f583e702f6) (w 0xd3418883f907ee 0xff430684110b1e 0x115c005803d06a6 0x9c42c840598042)) (q (w 0xd342c780590b36 0x84005803d06a6 0x5f42cd405988ae 0x68c306859706b2) (w 0xfa41f383fd033e 0x74430e40af88ae 0x188c194832b03aa 0xf9c2cb859b0706))))) (q (q (q (q (w 0x3741ac845707d2 0x86c0b385868163 0x3a2049c0910126 0x18141c7869500b6) (w 0x7c404983090a32 0x2e4046858d05e6 0x163c22b83e90b2e 0x2c01e80af0162)) (q (w 0x2e2c980590042 0xa02010c3ab07b5 0x1ac201ec0610efe 0x7540c940598456) (w 0xcac00e861d0466 0x7618a83830652 0xf2046c68d0885 0x24e030822b0272))) (q (q (w 0x1ac4134826d01ad 0x7ba057c0610ed2 0x1e0422140b18016 0xc1415c877d078e) (w 0xca4062832c819b 0x17b428c80cc818b 0x11b427f86050a56 0xf62066c2f30d2a)) (q (w 0xaac1d4877300f6 0x35e0c9823280f7 0x2c2ce40c38186 0x107c1d5827481c7) (w 0x7540b2862307b2 0xcac194822f0c3a 0x165c2cd83150706 0x3a62c7836906de)))) (q (q (q (w 0x10e41c3839307b1 0x27410c81e103e2 0x17b434a858d03ae 0x100c2b285630c0a) (w 0xa4c13340f582d2 0x18407781670d62 0x75c04e83390432 0xb6416e858d046e)) (q (w 0x14ac0b78565019a 0x2e40f884030ac6 0x16642ca80e9062a 0x166c1b0859702f6) (w 0x5ec07480f50016 0x2c407185990b2a 0xee0eb803a81df 0x3bc01d80cd0b19))) (q (q (w 0x165407480f50b36 0x2c4071817b0b32 0xb8c13086128077 0x39c1db872f0d9e) (w 0x1cc40f984410cca 0x1ec2cd83610b2e 0x166401d859f07f6 0x138a01dc0e30162)) (q (w 0x1ee16a80530ed2 0x8bc13a82c107b9 0xfbc194841f0276 0x3a61c186230dde) (w 0xd12077c6450bad 0xda42cb40f5876e 0x3f62ca858f01d2 0x4e62de83690b5d)))))) (q (q (q (q (q (w 0x73c0a4c2970291 0x18142f684390a86 0xd041c785190a2e 0x3f405841658612) (w 0xdbc2cd40fd81c6 0xdbc2d741678b1e 0x3f40b3417d8b82 0xf6207ec0e30162)) (q (w 0x1b3c1c1813b075a 0x71c0e8813902fa 0xec07180b101fa 0xbcc02a804081fb) (w 0x165408c816505d6 0x8540f0861f0122 0xec2c8861102d2 0x3c2020c0fd01ba))) (q (q (w 0x2f405c81550d2e 0x194402ac315038a 0x10406e85910c22 0x2c407e803b01c6) (w 0x1040e885908083 0xec05085990076 0xca40e880c28077 0xc541c1801d0656)) (q (w 0x762b385b70b66 0xe0c05f80d70651 0x166c2cb83150e76 0x1560ce80548083) (w 0xd9c00e80410b31 0x106125837306da 0xeb41ec83830b2d 0x16642cd81690d9e)))) (q (q (q (w 0xdb41b3801d0082 0x2c401d824b06e6 0x59c058401d81c6 0xee00e845901c6) (w 0x20c13d806f0131 0x16c14982970102 0xbc4176810b0886 0x147c16c807b05d6)) (q (w 0x12bc302852b0bda 0x15bc2b285630ada 0x163407182110806 0x167c22c859b019a) (w 0x106058801d089a 0x1594017805b0671 0xbe2c8816f0806 0xba037c2310eb5))) (q (q (w 0x334020858d013a 0xd84226859f0b22 0x1bc18a80b90b36 0x38c00e84590ca2) (w 0x15401d85950162 0x7422c80e30ca2 0x1642017c0b10076 0x166c2cf858d019a)) (q (w 0x166401781d703a2 0x7422684590162 0xbc1b6859a805f 0x2c4071801d08b2) (w 0x125c29c8124803b 0xbe0b780ab096e 0xee29985ed0f3d 0x16542cd80e90b2d))))) (q (q (q (q (w 0x10422c859a8083 0x38c0118355069e 0x5bc3934041803a 0x75c2d581b900be) (w 0x2c02081d10b86 0x17c31b81828017 0x75c0dc816f0b1a 0x7442c8800b0082)) (q (w 0xfbc234400b8082 0xe0c314862305d6 0x1561af82c68083 0x8a040c357058d) (w 0x7400580e306b6 0xb5431d84c88017 0x76320860503ee 0x193c115808f05c9))) (q (q (w 0x20e1ac83110156 0x8c31c831d0cb9 0x2761b580d48133 0x3d2050c2410381) (w 0x2c61fd81030d2e 0x8205fc22f0d05 0x2c2c940218582 0x8040d287128017)) (q (w 0xbdc21640c38016 0x30e061859c819b 0xe8c1c381fb0205 0x128a06ac6fd0ee6) (w 0x60403380cb024e 0x12ec25785830d26 0x2bc16c851308d6 0x2ac01e84450256)))) (q (q (q (w 0xf6a01ec16f03d2 0x17b415140af84b6 0x61404784a70a56 0x35e0f4816f0506) (w 0x30e06184550b39 0xf62071c3ab0e51 0x69432b40e9825a 0x3c600582010b3e)) (q (w 0x7a407ac02f0aa5 0x81a085c59901fb 0xde4290811986a6 0x2ac0c4833d0956) (w 0x3a609a80e8824f 0x3c42cb810b0015 0x185c34f410b8186 0x4d60f486190416))) (q (q (w 0x5d2085c10b0b21 0x4ac11384a705da 0x5bc141864b030a 0x51425480668273) (w 0xbc09c80610ebe 0x2ac1a9816f019e 0x42c2e185d50bb6 0x188a061c00b0186)) (q (w 0xe0c1f383e90eca 0x15ec2a9410b88aa 0x141c05280a90976 0x2a60b782d50256) (w 0x1c6c00582010349 0xcaa061c0c30216 0x10ba085c6d50226 0xa12089c41f05ee))))))) (q (q (q (q (q (w 0x30c2ce41398192 0x195415a40c38b1e 0x1dc11d852f09ce 0x175c2ee855b0d12) (w 0x79435f40778496 0x141209dc437086a 0x2a42e841458156 0x5161b581448153)) (q (w 0xad20aac23b0601 0x1814275820901ca 0x144c285850f09a6 0xa3411c866905b2) (w 0x1da40f482d10b76 0x2d60b78155016a 0x19a41c980c9068d 0xb6434f8439046e))) (q (q (w 0x13fc25d852b0bda 0x512072c1e90a0e 0x1bf4216837905d6 0x5bc0924145883a) (w 0x1baa092c0ab0bba 0x11cc24582f105da 0x60c1f0874682cb 0x122c27c416582ca)) (q (w 0xd940c64169895e 0x1620bac5df0bae 0xf8c13a83250526 0x140c29080ab0256) (w 0x1bf41bc859705aa 0xb542f983310b3e 0x17b4101838e80b3 0x62409582d509fe)))) (q (q (q (w 0x141c25780ab02fb 0x165c005818585aa 0xac076405980b2 0xd0428980970936) (w 0xd940a780ab05b2 0x165c2cd81878d62 0x2c03082750526 0x2ac2cb418f8662)) (q (w 0x141c0dc84af0312 0x1660c782d500b2 0x63e2ef87ab0bb9 0xc8408c83650bb1) (w 0xf8c0c786fd06f2 0x2ac0c4812b0376 0x122c28185210936 0x4ae16a8507095e))) (q (q (w 0x24c1b283530bb1 0x2a4049c0ab0256 0x12bc0be40a98016 0x222095c2d50a0e) (w 0xae435c803b0f02 0x174c2e88359072a 0x11cc182812b0156 0x146427f85ed0152)) (q (w 0x141c257848b0c0a 0x13e201dc00b05aa 0xec0dc81df0242 0xb5428384af0916) (w 0x22c37e403b8016 0x1d7a044c3530bbe 0xbc067804b06fa 0xbe1a9806102de))))) (w 0x22600585990112 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,314467298233448229620584611860),(4,4169432575156343447572),(5,64),(9,1031434827935948969),(10,1108012517093662791),(11,39881464807687552245538127700252852369),(12,72544035489869415771086900),(13,9187509982985536839849),(14,1032519370952906687137983045652),(16,9445818460256972906672),(17,991336),(20,4685981958661636661289),(21,39583492415492),(23,34155954888291758402510869),(25,62871559003799854209179781),(26,11342250036),(28,508967238012248081),(29,5050914272049769968349328840138772),(30,314467601313543436510161182761),(31,507616170865161707000473723016),(32,1531364626969436348),(34,569515289630368807096648081544),(36,8781650092015966797969),(37,3984965150914136940585),(39,11342250049),(41,12988048238191326232648),(42,572019281995833385),(43,628948804444757833015369400480),(44,41377089719107597910295664001603248169),(49,28589181542404),(50,616566985757371780611414761500),(51,11363649248705133297709),(53,2854842514803066006925064087485174959452258369),(54,4685936921012739579924),(55,1040457421494231173),(57,75264155495534568519532692),(58,76775977105068579481976992),(59,42540448166677966949250389919138127893),(60,62128581582868),(61,106398091230313739281039413),(62,5192928280799617484252817065279540),(64,69826572509257),(65,34155954888307151565299732),(68,5050914272048294089216791429849109),(70,7464206541237527723733680095035463),(71,3350532),(73,338961118958547969465253698235691151204372),(76,66527231909908),(78,454903698095939604),(79,633902378211768958734056366121),(80,1085494517682479270),(87,77380144857955817001377968),(88,9408879933363091505321),(89,8194856081165018451337610118135848),(90,38386826195960697226436649),(91,8412544059460136271924),(92,125909249401001),(95,125909249663177),(96,125909249466541),(97,132503232118904),(98,8449626707038980866180),(99,5152348603290967110426639499059332),(102,1153058958258700445),(104,572019279982231572),(106,9445881520549642690748),(107,38387121357376674991472660),(108,5152326320370259973581692120408092),(111,1441256896803119152),(112,12986958238436628668420),(113,9076883578784056991945),(114,187482235723841),(115,1153061708849864894),(116,1153054011597119655),(117,8117378109641878962228),(119,9371972902526926135401),(120,136901278630014),(121,1031425481885687944),(122,463926291117547561),(123,1144000075715223573),(124,761178162993831957),(125,5050775607952302234491713703387157),(126,4685936921013544984617),(127,17114587340),(131,42540184492859408886926532480380346408),(132,74357756490422699569774726),(133,8707894651362471190696),(135,9076883578784056729766),(137,129757070459037),(138,9445881520548837138589),(140,13134568225872583925796),(141,140204444131497),(142,9445858998151043162293),(143,103065612054564000500097044),(146,886454538010965646021459615785),(147,633900861778324790807208730644),(149,4685887361625629163540),(154,571992890830798880),(155,418877651198222345),(156,127001042673703),(157,945824577910272768729101639724),(159,138004548853956),(160,140754199969894),(162,633902378322440414325778063401),(163,132506520682660),(164,4095636601008300793877),(168,9408686253839297642653),(169,140754200232038),(170,572013782424363049),(171,1144046262787883087),(172,132503634845865),(173,140754200354889),(174,111225344855152482161532969),(175,348490022112766276199765278533706196770820),(176,508962288129548317),(177,3837377681476855341064),(178,520002634509152747903598319136203340062740),(179,131952670613609),(180,130868618320258308191363092),(182,136901345747070),(186,6916930620929138047433953715232788),(188,4169432575156343177224),(191,222105711403052),(194,38387121429434269029441556),(195,18777414496333205282663839756278112260),(198,103064911087296948547690516),(202,4685981958660025819204),(203,6241763332),(204,1950091627557322772),(205,62126769553425),(211,9445881518899569868981),(212,140202699505868),(214,193521630322705),(215,126035017979635242799349786),(216,1153058958325833902),(217,1878141249057685572),(218,3800484193328966434857),(219,9408965480865357775005),(225,572014334059225117),(228,103915996954781),(236,3481969),(239,12685000861),(251,3416421),(255,28790456400),(258,77380661420849022000414892),(272,8449491592453157101716),(276,130307497345198),(292,1072086299564985669540053925928),(295,1819489987679658030),(297,12654934852911363571780),(298,1148550411634393254),(299,62129185718345),(303,62128581582918),(306,136905372663992),(309,5050891957994500227122348761169940),(311,224306412503116),(313,1153051260670673052),(330,4362510365),(332,12080873493),(333,1860056472676327497),(334,77380144857956366622785709),(337,15054263727229661446206),(338,38387121343865876109393940),(343,1477237857684365380),(347,140754200477896),(351,62129319936073),(353,1531349228101337141),(354,38387564236880773219147780),(355,572019282063188041),(357,140204444328124),(368,1837537925454864445),(372,1148538865957093533),(375,51132525420565),(378,10920940892388331790341),(384,572013782223036457),(387,1040457421158785193),(390,1022576858538041299814819708949),(393,1153061708850143389),(401,102770796199785724799123509),(411,38387121321347877972541460),(412,15385034957022478876692),(416,6174588960),(417,1148548762367180998),(419,130857387475110),(421,140204444623032),(445,1878056025027158036),(448,4021840617514677665836),(455,6174277652),(463,14610330248873878364206),(465,140754603008175),(477,9187379369796424310888),(482,1441187618913386535),(484,4685981939967388532768),(498,140752186679453),(506,1153058959735431388),(518,140204444418232),(529,89464680070542517336350758),(542,9445881521099398504670),(544,1153061708849987774),(545,3763541157889266221127),(546,3317764),(551,1612349146651205673),(553,4685968447312864198697),(558,3186692),(559,27985149972),(560,77380144857966263435600069),(561,3252228),(562,51132525617173),(565,3514711),(567,2695465),(568,21542699028),(569,6174588948),(573,3547409),(581,11363487112520941248532),(585,267426484283635801780595769380),(587,3481897),(589,3547433),(592,217707194990636),(593,222105241501740),(594,224854020571180),(599,3547445),(600,2548009),(602,3137847),(605,3547447),(606,222657145061452),(607,224307217989731),(615,544971293066657824),(617,3547457),(619,450401749011308548),(620,30226466255621554296102916),(628,3449161),(630,186923755470921),(635,126034354072493372836585513),(636,93089501958331363569770516),(637,9445858997602831007948),(644,193528072994848),(646,3449175),(650,8449437547607555735699),(655,3514721),(658,1035937877538168884),(659,9445881516151260635312),(661,3383639),(662,136904701575352),(665,3383655),(667,3800484180132679155720),(673,69825095778336),(681,1396172513494868009),(686,12101573076290862874632),(687,27984953364),(691,1035937876733272169),(696,13577880060690827116592),(698,224307956105297),(699,1035953266741813289),(709,8486529173794392449040),(728,633897844075997771393242734740),(733,27381178446),(740,140754267373677),(752,22952075337),(753,22952075343),(757,8707854093673433071668),(758,3383679),(760,12544812889798481444884),(762,279804976653788186213557207060),(764,24763924560),(767,193521630543945),(768,140204444664024),(770,3416405),(777,140754603049148),(778,210015244730433),(785,1153058959735431356),(787,38387564232378273640202288),(789,3320765255823988736044),(794,140754267373629),(796,66524010545172),(798,1153058958325751965),(799,27985027140),(800,3416373),(808,131956697145449),(810,3514709),(811,17114800312),(813,945892580172138562855050264620),(814,8120729620),(815,210015244476478),(816,140754267111517),(817,14832746653),(821,279804976653788186214161260582),(824,1153061708850118878),(825,572024227046506534),(827,12685058222),(829,169328817643556),(832,201764276387884),(835,170428463489062),(837,846777897163399315),(841,1396185707835727910),(842,22817447965),(844,1080989261941514281),(845,140204444623064),(846,34156139369258139599110176),(848,1396172513696170031),(849,1153061708850118846),(850,1121528814340014256),(852,43984827621405),(853,38387896287285699708518448),(854,140754200355032),(856,459410047777693700),(857,127008157327559),(859,14832050244),(860,1720444884832100455),(864,15200626083974682902576),(865,9408879935013365555335),(867,4685968426419525910560),(868,15054263609028738867262),(873,544971293200875552),(874,8707894651362471149736),(884,140203907260589),(887,1153054011127464123),(889,9445858998149767930030),(891,170982581846078),(893,1121528812125200541),(894,140204444582076),(895,136905171460322),(896,1148554810687865054),(897,23622852637),(898,188574767890494),(899,4362313748),(902,1720444884228038718),(903,207266465169446),(906,572019281995833406),(907,129757876101284),(908,129757876101316),(909,136905708413112),(910,136905171460325),(911,140204444467390),(913,136904701681775),(917,1148544913740783817),(921,22818824260),(922,140204243296431),(924,15348159470078624301064),(925,132506520928420),(926,8707894651363075236021),(927,1950128462002274342),(929,229256362475573),(930,169328817643540),(932,127008962543780),(933,1441221704109490224),(934,111225344864159681416273961),(935,9187591057124946780308),(942,140203907653852),(948,27447959573),(953,140203907670206),(962,459392453443903492),(963,405366852517535765),(964,13134550210374361489413),(965,38387564232378273170440240),(966,13577312605488242303024),(968,136905774579814),(971,210563255468122),(972,111225861386504544165945392),(973,14906410399176231034912),(974,1819524072808636460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s801343,get4 s801343 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s801343 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x22401ec0fd0079 0x14a044c5970016 0x1da4295851f09c6 0x5bc0c084a7095a) (w 0x177a029c0ab0372 0x78407a402f805e 0xbc1fb827501ce 0xec044800b00a6)) (q (w 0xbac17b82f900b2 0x7f4073408b8186 0x9d42eb81df07ee 0x16401d80890116) (w 0x30c17582f705f2 0xec01e85968077 0x5d201dc00b05d6 0x22621882cb06f2))) (q (q (w 0x162045c1b90e89 0x22c2168089083e 0x16616a8507095e 0x2c02c81850b2d) (w 0x2262a6857080b3 0x53c1b2801d0dfe 0xde41f7841d0bbe 0x572054c431085a)) (q (w 0x3d61b285f50606 0x107421483790b36 0x2c05481b90b3e 0x2a404584ab03b2) (w 0xb62054c5970016 0x74285854d011a 0xbc4176859b06ca 0x5d621883790662)))) (q (q (q (w 0x17d422183030f31 0xb642cd814f06ca 0xb5c113833105da 0x12b429581d90caa) (w 0x6e40c484a70956 0x5d600580ab02ea 0x30c02c80a90b2e 0x6e40cc40598076)) (q (w 0x2ac16a80930a0e 0x177c04185dc8127 0x492041c42d083a 0x12ac24b84a70a66) (w 0x1762054c0ab0312 0x10a4093837901ea 0x76404980a9083a 0x6e405581890956))) (q (q (w 0x20e00580930106 0xe4c1e781690aad 0xde409081fd0d46 0x10b421481b903be) (w 0x53c1ac841d07ee 0x20c2e985d10bae 0x1b42ec40938016 0xb6435c808c80db)) (q (w 0x74285854d0afa 0xbc4176806d06ca 0x10b41bc8413030a 0x35a00ec00b0862) (w 0x12b432a82d7044e 0x740dc80ab0312 0x104c355401d8016 0x1b6218842d06f2))))) (q (q (q (q (w 0x141c05284af09f1 0x1362046c2d50256 0x14ac07680110bc6 0x152c012849b0abe) (w 0xf3c02885570a9a 0x13ec1bc8291050e 0xe42c4814f0852 0x174c0058359072a)) (q (w 0x10d40b485848023 0xbc417680110826 0x77c0908047011a 0x162404d806d0372) (w 0x53c1ac83950072 0x24c00e85d30ba2 0xec00580c300b2 0x21c042807e8023))) (q (q (w 0x77a012c6a30e02 0xe61488025076e 0x1074216842909f6 0x11e1fc805b0b3e) (w 0x1b41cd8465030d 0x2c1b2814f00c2 0xe6c2fc83d080a3 0xd940a781870566)) (q (w 0x13dc266874a80b3 0x1440dc805905a2 0x166c0a78365008e 0x18400583310b2e) (w 0x17741b2804a808f 0x10b41bc841d0bbe 0x172402540598862 0x177c2ec841d06a6)))) (q (q (q (w 0x940fb80888097 0x13ec1bc82910232 0xbc20e83f70852 0x53c055805b00a6) (w 0x96005804b06ca 0x83c07680970055 0xb4427b84cd092a 0x53c0dc80ab004a)) (q (w 0x18402583650016 0xec008804700b2 0x1762012c5970186 0xe54036402f81fa) (w 0xd94005814f00a2 0x3b40d6802a8097 0x6e427b84950a32 0x53c05580610096))) (q (q (w 0xb4401783650016 0x942cb800b007a 0x30c01d8011008e 0x1bf41bc818c8023) (w 0x6fc2d485ad06ca 0x12bc05581890372 0x25410740258a0e 0x174c2d2814f037e)) (q (w 0x9628384d3004a 0x2c01286950b19 0x4ac17581748057 0xac2cb800b0156) (w 0x20a015c0110186 0x9416a82c305d6 0xbac00e40258016 0x2c01280ab0256)))))) (q (q (q (q (q (w 0x7414a85a4803b 0x44061800b0056 0x462c780110532 0x35a00ec4490b3d) (w 0x2c055812b05e2 0x111412740258b2e 0x44012801c8057 0x108c25886868023)) (q (w 0xf12012c1e70196 0x6043358641099a 0x2ac0a78445049e 0x96030802502de) (w 0x942cd402f8016 0x30c00885970016 0x108411440118b1e 0x25408a858c804b))) (q (q (w 0xe2c17c84288077 0xe5438e8598807b 0x12d434940478726 0x93c1ce80cb0872) (w 0x12d4386404b888a 0x1c8c2ec40518aa6 0x12cc2be85530872 0x2c0b781e90672)) (q (w 0xc0c22f40538632 0x1c3431386c70afa 0x1660a78359072a 0xe6c25285bb05a9) (w 0x6f40dd80cb023e 0x15f410486930872 0x14419c84cd0966 0x14c0a7816f03d2)))) (q (q (q (w 0x1462c783190016 0x14e2cc809100e9 0x12e00580610095 0x1b621c870d0589) (w 0x132c29585ed05b2 0x53c030804b0412 0x163c00581e90016 0x4407880510b36)) (q (w 0x1e240cb40118186 0x18140fb85e305aa 0x82426584cd0a56 0x442c8404b8622) (w 0x22c33082d48023 0x155c2a684af0c0a 0xbac0ff84ac80a3 0xde437e84290116))) (q (q (w 0x175c20e805107a6 0xaec0a78371013a 0xc08440518016 0x181416b821f018a) (w 0x1c741c9874d0a9a 0x92c1fc8051062a 0x14600582bb06e2 0x177420e808b0859)) (q (w 0x14ac16a85e105d6 0x15342a584af0c0a 0x12bc245407f8aae 0xbc417685130702) (w 0x27415f85e1072e 0x7f40ef40838016 0x17742d386fd0d46 0xde41c980830f22))))) (q (q (q (q (w 0x14403f83d307a2 0xdc415d814f0d52 0x154a028c00b0b36 0x12ec1af809f03c2) (w 0x175a03fc5e10a26 0x1194182402f805e 0x13dc2738519055e 0xdc411181450372)) (q (w 0xe8c0ef40838576 0xbac043c5b1010b 0x22618583050122 0xe4c37e80df0d45) (w 0xf4c1e8808b86f2 0x148c28e84d303b2 0xbc04185a50112 0xaec1b8805f00b6))) (q (q (w 0xbe1fc800b029e 0xc1416882af08c9 0x153c2aa84e90a3e 0xbc38e83930e9a) (w 0xbe00582bb06e2 0xfdc041807f0ba1 0x1de017837100ee 0x8ec2f082d104a5)) (q (w 0xf4a03fc2bb057e 0x10b41bc82eb0bf2 0x6a2041c41d0dfa 0x77c0fe871f01ce) (w 0x169c20e803d0106 0x1dc03f87910bba 0xdc415d814f005e 0x2c028805f0b36)))) (q (q (q (w 0x146042842c805f 0x1de20e830505d6 0x18141b182230645 0x21628d84e90a32) (w 0xedc13a81df0199 0x16cc38e803d076a 0x168420e8077010a 0x1de00582bb0d52)) (q (w 0x5341cb81710c55 0xf4c1e681830242 0x7641bc81b903be 0x143c214842d095e) (w 0xbac17882ed0a26 0xafc2f0835700fe 0x168420e80770b6a 0x16e400582bb0d52))) (q (q (w 0x10c2017c02f0b6e 0x960ef842d004a 0x174a03bc37902b9 0x1fe34c85d1058e) (w 0x4ec0b284130c69 0x160c012848b0242 0xbac17882ed095e 0x1784239851308d6)) (q (w 0x18aa042c5d90476 0x226257829b0916 0x2412782250889 0xbac0128121016a) (w 0x1fc042807906e2 0x169a004c00b013a 0x56c00485a900aa 0x26017800b052a))))))) (q (q (q (q (q (q (w 0x5bc067873f0a25 0xc32012c5d90bc2 0x145c30282d302de 0x1562ff825f0a32) (w 0xbc417681950f0d 0x1561b8805505a2 0xbc005815b004a 0x2042da40098012)) (q (w 0xbc00485b702b6 0x7940f580888013 0x1e3431385570a96 0x9615d814f06e2) (w 0xe6c25e824f0169 0xbc41768025073a 0x9600e800b00f2 0xac414d839b0d81))) (q (q (w 0x166c02a8024805f 0x262c78009003a 0x7643a6808b02b9 0x53c283850309a6) (w 0x17c2012c3f70892 0x2542d140558632 0x1124041830b03be 0xedc3a685550a3e)) (q (w 0x1e60a7871d0726 0xbac0ec80770bd5 0xdc416c82bf0a1e 0x16fc12585250576) (w 0x9403c85f080ef 0x1dc00582bb06e2 0x16bc2e085c50016 0x1fe06180110012)))) (q (q (q (w 0x10b427d80390b45 0x13b417582f30bd6 0xdc401280790b7a 0x17141fb8449083a) (w 0x2c2e080770576 0x242d7807f00b6 0x196a012c0110186 0x5741ce837d0f3a)) (q (w 0x17b40ec85190f1a 0x13fc2818605097a 0x95c02a82f105da 0xaec0a78371005e) (w 0xe4c0f4878a8073 0xe402ac5bd0e3a 0xdc400c800b029e 0x11bc2ae40398b82))) (q (q (w 0xbcc031800705ea 0x53c1b8822304ae 0x2c0a7803900aa 0x662e083710032) (w 0x13bc031849b05e9 0x88c0b1825905de 0x16bc00c80248073 0x2606180110012)) (q (w 0x5436340198b3a 0x7240a840158792 0x15622480d4804b 0x1f201fc037007d) (w 0x112c18940778896 0x1ce0d0807280f3 0x6d203ec1dd0d15 0x77403b407f8446))))) (q (q (q (q (w 0x206224811480ef 0x952041c3f90e35 0x19dc099812f015e 0xea43b982db00aa) (w 0x1562cd84490d36 0x2161da82ff0ce1 0xb2c22483f904ea 0x22622481dd07ca)) (q (w 0x163404a84710419 0xb8c22081e1029e 0xb2c21682eb05f6 0x22e224841d0016) (w 0x22404583a30ced 0x167c02a844907f2 0xb2a02ac0090b1e 0xbf40fe82750cee))) (q (q (w 0x19c4351808985fe 0x13fc299844f0726 0x1632045c44907ee 0x23617582f30c7a) (w 0x1124046808b05a9 0x2341c7408b883a 0x62c1974093883a 0x2761c5822f0596)) (q (w 0x22c2cb803b0125 0x16642ca84490016 0x2402a859f0b1e 0x165c04481a68077) (w 0x27c22483f70116 0x16641af844907ee 0x15401d858f0b3e 0x1cf4311403b8012)))) (q (q (q (w 0x8bc13a40558706 0x1540718719083e 0xfe422a871b0706 0x4c40814089862a) (w 0x9d2045c3dd07ae 0x24e22a86fb07ca 0xd942ba839b0c4d 0xa4c049859b029e)) (q (w 0xbb4115808f0b76 0x1c1c16a82d70b1a 0x53c00a40938016 0x22402b859b0122) (w 0x24c2cb83150e3a 0x10cc10083f901ca 0x19ca00ac00b03d2 0x111425181730356))) (q (q (w 0x12c24980ad014e 0x1a941eb813d06f2 0x7a422983930742 0xc4406784550016) (w 0x165c13a82c106a6 0x115437d83e50b32 0x15e383858c8097 0xec00a800b0096)) (q (w 0x304045404b8012 0x1bbc13a83ef0582 0x77437d83e50856 0x15c045c38308aa) (w 0x12e004800b0096 0x165c2cd83530051 0x1642cd40298b32 0x7a400a804b0b32)))))) (q (q (q (q (q (w 0x1654004803b0016 0x5540a940158b1e 0x12e22a824b05b6 0x4dc0bc40578016) (w 0x11c2cb822304ae 0xdc40a7802f0c4e 0x1660f4859b0576 0x162049c7230f15)) (q (w 0xa8a02bc00b00ae 0x132c29585ed011e 0x163a02cc1e90412 0x5601d801500ae) (w 0x77c21680850cc5 0x1074224858d0746 0xfe42c8859f052a 0xd342cb403b8016))) (q (q (w 0x163403c80810b36 0x166414a83f7009e 0xec2c8859f0b2a 0xf6a01dc0150016) (w 0x35a02bc2c10766 0x419b831d04d2 0x37422a81068003 0xcd42cc40858b2e)) (q (w 0x142c135868705b2 0x13c000837b0966 0x2c0b781e901ba 0x62c880150076) (w 0x166c0d0870700c9 0xee00581a10026 0xd3438380d90b31 0xf0c0bd8597006a)))) (q (q (q (w 0xec00981a10236 0x42ca800b0342 0x112415b4001802a 0xd8c027401387ee) (w 0x4c2cf40358bbe 0x1642009c0010496 0xee00580dd054a 0x166c1ab805301a1)) (q (w 0x165c14a858d010a 0x10cc00582010b22 0x5400080130076 0x16641ab859a8027) (w 0x92c16d852d04ca 0x2c009804e8077 0x1e4438d4013802a 0x2c027803506a2))) (q (q (w 0x6e0d0801a806b 0xea01ac0350bad 0x4c005804f0342 0x62ce80150002) (w 0xbac10f813f085d 0xbfc1da80488027 0x8e434083a6802b 0x57408881e303ce)) (q (w 0x8342f082d90f1a 0x134c29581d9041e 0xc2c29185170a3a 0xee15d814f06e2) (w 0x284010812d01b5 0xe00182750043 0x284010801f04c5 0xb0400182350d66))))) (q (q (q (q (w 0xc29b85988007 0x9d411580ad000e 0x1c437d83e500c6 0x165c2c7845502f6) (w 0x1ac413486c88007 0xd4c28b83410bda 0x1c0c04a82f3011e 0xc2c6805d0386)) (q (w 0x7a42c7824b0b2e 0x9dc13940038016 0x23c2a181b904de 0x17404a8135047a) (w 0x16642c680cf0602 0xc04483830116 0x2c2c7859f03d2 0x8ac399400388aa))) (q (q (w 0x18c0ee809b002e 0xd9407281c30b1a 0x5ec02d85970052 0x163c0f4819b0b0e) (w 0xbd200bc59b0016 0x18c24d859906b2 0x24404a858500ea 0x80402386c70872)) (q (w 0x7a42cd814f02f6 0x167c00bc0170b3e 0x4400580030b1e 0x14da001c24b0002) (w 0x18c11580ad000e 0x1542cb83530386 0x10242cc83e707d2 0x5ec22a84110d5a)))) (q (q (q (w 0x163c2cf80170016 0x92c00180110016 0x9c03140038002 0x24c2cb81610072) (w 0xaec0a78371005e 0x7a42cc804b0b36 0x16542c7859f02aa 0xc004817b0016)) (q (w 0x812001c59d0002 0xfdc20e811d01fe 0x1662004c6e90892 0x2342cb859500fe) (w 0x107400482db0d5a 0x6cc39c40098892 0x34003814f06ca 0x18c2cb859b001e))) (q (q (w 0x5ec03881dd0016 0xb7c2ba40078012 0x10b41bc82fb0d3a 0x112420e86130596) (w 0x14cc1c9844e801b 0xe8c265843f0b32 0x6e433b879b03fa 0xd94222808f001a)) (q (w 0x166c02e8095029e 0x107404685970b1a 0x1c22483f70016 0xec423040078012) (w 0x1024379832f05b6 0x188c1a581cb0316 0x11241fb841d0706 0x9d417f81a68013)))))))) (q (q (q (q (q (q (q (w 0xfdc20e83e5007a 0x27407f400d8892 0xec2ca8657034e 0x342c6859b012a) (w 0x2c00080070012 0x11241fb84330032 0xe2ce858f0006 0x169a003c0f70b89)) (q (w 0xa62004c5bf00be 0x361fb800100f2 0x21c33186b30029 0xa6402d819b0b0e) (w 0x161a008c00b0b36 0xa64008809b0336 0x342cc800b0b36 0x461fb84090002))) (q (q (w 0x16c198834d00d5 0x165c00582990006 0x198c02840158002 0x440f080e70b32) (w 0xfdc006859b002a 0x414c859f083a 0x89c31f400d803a 0x7a41048059099a)) (q (w 0xe8437b86a08023 0x105c0d7401583d2 0x82c2508069099a 0x120c04b814b0a86) (w 0xcc11a8044802f 0xb2404d8037007e 0x4f400b85870033 0xcc400a824f0022)))) (q (q (q (w 0x37402d859b06ee 0x7a42cb829900e2 0x14fc0b7800301f2 0x18422284630ed2) (w 0x5e000800b0b22 0x57c1ce870505b1 0x19ca00ec1b9049e 0x50c25080d3082e)) (q (w 0x101c00e8011029a 0x161c0a981410136 0x123c00b819b069a 0x1840b78463088a) (w 0x37402d859101f2 0xc0f485970532 0xd1a00bc00b0002 0x32411b86b102ae))) (q (q (w 0x12ec286868705b2 0xe7421c85850afe 0xe7a00ec4330242 0x93c3398011082e) (w 0x1114247801d01a6 0x5bc1a6859908c6 0x7a42c880f900c2 0x3400b84550b36)) (q (w 0x2c000859701ba 0x1ab2006c5950006 0xd442cd859908aa 0x92c16d804f06c6) (w 0x2c0018597001a 0x16141278248801b 0x166c1ba870d002a 0x1da422280850a7e))))) (q (q (q (q (w 0xc06e816f03d2 0x164400080610532 0x92c040804f0b3e 0xc6400580010532) (w 0xfdc30040118006 0x161c04d8074802b 0x166c38a819b0b32 0x16542cf81e9010a)) (q (w 0x4416d80150b22 0xa64001800d0632 0x36000800b0402 0xb7c19987970871) (w 0x3ec13a80950682 0x7a4032808d0b32 0x5642cf859700ae 0x6440e58677017a))) (q (q (w 0xf9c1f6874f023a 0x1154132871b0106 0x46c000805b0342 0x46001800d0016) (w 0x56001816d0019 0x145c1a085ed00d9 0x174381809505e6 0x2c0f4807d0b1a)) (q (w 0x2f40638004802f 0x166403980bb002e 0x46c000805b0342 0x542cd8003001a) (w 0xc400240158022 0x88428a80f30462 0x165c1a680b6802f 0x442cd8015002e)))) (q (q (q (w 0x402d81a102f6 0x62ca8003001a 0x165c2cd83630775 0x1034132801b006a) (w 0x684000824b05b6 0x62ce8003001a 0x16d2001c1e90871 0x362bb85b3069e)) (q (w 0x181432e801305a9 0x4600084030aca 0x4e2dc835d0bb9 0x1ec17882ed0885) (w 0xd9c1b985b2802b 0x1c3c09c8438802f 0x158c2f6852b05b2 0x3400ec1e90037))) (q (q (w 0x400584030046 0x1c32e401f81de 0x38c05f82750226 0x87c2dc83730b9e) (w 0x8c36a81170652 0xe0c38b83150002 0x107c0718274800f 0x1adc217402187ce)) (q (w 0x52400840278706 0x197c21c8413004e 0x169c0f4861503ba 0x15b428f87030706) (w 0x158c29582d90bda 0xa6000800b0806 0xa601483330005 0x6e0f4801b0805)))))) (q (q (q (q (q (w 0xc24007809500c5 0xbac16982d500f6 0x8dc12a81330362 0x1814295851f05b2) (w 0x100c2b285630ada 0x1dcc00b83310016 0x8c006841d0896 0x4011801f0002)) (q (w 0x42c2938006801b 0x112c00683150706 0xf9c0134007800e 0x1c5c36a8007022e) (w 0xe0c18a8329043e 0x43a003c001001a 0xbac07483f507ce 0x87c02082d30cee))) (q (q (w 0x5e1c183150652 0x173c01380bf0041 0x16e42d6837303ba 0xb4c00b82f30896) (w 0x1c20185650c0a 0x8c18a8329043e 0x1e00683830002 0xb54169800f01c1)) (q (w 0x15b417586050a3e 0x92c201875d0aca 0x8c00385670026 0x1e00683190002) (w 0x1c000801b0015 0xccc00a85be801f 0x18140018023052e 0x92c2b6851f0aca)))) (q (q (q (w 0x3c2f682d90ace 0x100c2b1852b0046 0xa4000800b000e 0x14ac2f6800f05b2) (w 0x8c00384030ac6 0xe00680010016 0x400181670045 0x56414e80b08007)) (q (w 0x10f40fd834305fa 0x107422587730752 0x36001859f000f 0x56408183870a4d) (w 0x112c3b9873503f6 0x341f480030b3e 0x16f41a785be801b 0x162c0b58018801f))) (q (q (w 0x48c36980970027 0x11140bf86870f0a 0x16c004806100ce 0xd3c2e6809902de) (w 0x12ec00180dd06ce 0x3c201856f095e 0x26000800b0046 0x43413c804d0025)) (q (w 0x60401684d7020a 0x93c23a82d30086 0x11742dd84790166 0x1843b48463088a) (w 0x172c1bd86a100b6 0xb0c1ad85e302de 0xc06e80090ba2 0x15bc23d84af0976))))) (q (q (q (q (w 0x158c29585650c0a 0x8c006800f0806 0x6c009c0010016 0x2400ac0010016) (w 0xb6419a86928013 0x15bc25d80230ba2 0x2420185630a56 0x4c0118015001e)) (q (w 0x1d0a004c0010016 0xb4c0c084bf05c2 0x12bc302816f0ed2 0x100c32e856f0aca) (w 0xc64005801b0662 0xca410f87170146 0x3e00083150706 0x1c007801b0b89))) (q (q (w 0x2400183150016 0x178c23240078002 0xb4c175875d0bba 0x181400380090cba) (w 0x100c2b1852b0aca 0x184015400f8002 0x5bc31c86a10302 0x15bc25784bb0bba)) (q (w 0x184c0dc867a8027 0x51c05180130896 0x15bc257800f043e 0x1c00483830806) (w 0xf72007c0010016 0x15b409e851f0a12 0x168c04a8403099e 0x184c03b82eb0372)))) (q (q (q (w 0x3c2e280eb0896 0xe0c18c80010016 0x3e00183c30012 0x87c0c480a3028d) (w 0xe0c00882d70372 0x1594302856f095e 0x1e12008c0010806 0x1a4c21c83350252)) (q (w 0x37401182d903d2 0x14ac2b784bb0006 0x2c20185630bda 0x2400880610002) (w 0xcd416c4009801e 0x7a42b1870f0a56 0x3c00485bf0806 0x1c000800b0046))) (q (q (w 0x165c1a78598800f 0x4011800d0013 0x24000800b0036 0x1632004c0010046) (w 0x100c2b6851f0e06 0xfbc10f802703ba 0x2405e873b028e 0x1c00180010016)) (q (w 0x1c3288022800f 0x18e42c840098002 0x197410f87490146 0x1416682e8801b) (w 0x1b0c05f866304ea 0x167c2ca872b00de 0x166c14c801b06da 0x1c0018023001a))))))) (q (q (q (w 0x2418a80010016 0x166c1aa8598801b 0x1c006800f8046 0x404012400d8002) (w 0xbcc2ef85a90162 0x742cf4011803a 0x4e000800b0806 0x109c0bb81b70b19)) (q (w 0x23400282f30162 0x2f4195806f0d86 0x18141698013083a 0x100c183821f0aca) (w 0x3400483150172 0xdb42ca80010006 0x159430282d30022 0x2e42018307043e))) (w 0x1c0068009062a 0x4011800b0006 0x38001001e 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h11 h27 h28 h42 h43 h47 h48 h58 h59 h62 h64 h76 h112 h116 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u43 (R u27 (R u11 Z522 11) 27) 43)
  have u9 := (R u43 (R u27 (R u11 Z528 11) 27) 43)
  have u15 := (R u43 (R u27 (R u11 Z531 11) 27) 43)
  have u3 := (R u43 (R u27 (R u11 Z532 11) 27) 43)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3919 u12 12) u15 15) u76 76)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u126 := (R (R (R Z3938 u12 12) u62 62) u76 76)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s801343 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z1606,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z720,(R u37 Z1911 37),Z3443,Z720⟩,⟨(R u85 Z1066 85),(R (R Z2429 u107 107) u112 112),Z3708,(R u85 Z1066 85)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2778 u53 53) u62 62),Z3884,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),(R u42 Z1723 42),(R u126 (R u121 Z3138 121) 126),(R u65 Z130 65)⟩,⟨Z817,(R u101 Z1995 101),Z3521,Z817⟩,⟨Z1129,(R Z2563 u58 58),Z3763,Z1129⟩,⟨Z1435,Z2824,Z3943,Z1435⟩⟩,⟨⟨(R Z296 u69 69),Z1797,Z3260,(R Z296 u69 69)⟩,⟨Z927,Z2043,Z3598,Z927⟩,⟨Z1188,Z2639,Z3810,Z1188⟩,⟨(R Z1524 u62 62),(R Z2858 u117 117),Z4046,(R Z1524 u62 62)⟩⟩,⟨⟨(R u42 Z479 42),Z1866,Z3319,(R u42 Z479 42)⟩,⟨Z992,(R u37 Z2284 37),Z3649,Z992⟩,⟨Z1221,Z2658,Z3854,Z1221⟩,⟨Z1553,(R u57 Z2925 57),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1628 u28 28) u64 64),(R (R Z3099 u116 116) u122 122),(R u1 Z38 1)⟩,⟨(R u79 (R Z771 u75 75) 79),(R u101 Z1936 101),Z3488,(R u79 (R Z771 u75 75) 79)⟩,⟨(R u21 Z1080 21),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3716,(R u21 Z1080 21)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2795,Z3910,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z162 u3 3) u12 12),(R u42 Z1730 42),(R u126 (R Z3205 u122 122) 126),(R (R Z162 u3 3) u12 12)⟩,⟨Z897,(R u101 Z2000 101),Z3564,Z897⟩,⟨(R u21 Z1142 21),(R (R Z2588 u116 116) u122 122),Z3775,(R u21 Z1142 21)⟩,⟨(R u21 Z1452 21),Z2837,Z3957,(R u21 Z1452 21)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1817 u97 97) u107 107),(R u126 Z3291 126),(R u79 Z335 79)⟩,⟨Z936,Z2056,Z3613,Z936⟩,⟨Z1195,(R Z2644 u116 116),Z3825,Z1195⟩,⟨Z1532,Z2869,Z4078,Z1532⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u15 15),(R u37 Z1873 37),Z3327,(R (R (R Z640 u5 5) u9 9) u15 15)⟩,⟨(R Z1013 u28 28),Z2325,Z3654,(R Z1013 u28 28)⟩,⟨Z1226,Z2662,Z3861,Z1226⟩,⟨(R u27 Z1560 27),(R u121 Z2936 121),(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1651,(R (R Z3104 u116 116) u122 122),(R u1 Z45 1)⟩,⟨Z777,(R u101 Z1941 101),Z3506,Z777⟩,⟨(R u21 Z1085 21),(R u57 Z2490 57),Z3722,(R u21 Z1085 21)⟩,⟨(R Z1338 u122 122),(R Z2802 u117 117),(R (R Z3923 u12 12) u76 76),(R Z1338 u122 122)⟩⟩,⟨⟨Z177,Z1754,(R u126 (R Z3210 u122 122) 126),Z177⟩,⟨Z903,Z2017,Z3572,Z903⟩,⟨(R u85 Z1159 85),Z2594,Z3783,(R u85 Z1159 85)⟩,⟨(R u85 Z1475 85),Z2841,Z4022,(R u85 Z1475 85)⟩⟩,⟨⟨Z401,Z1831,Z3297,Z401⟩,⟨(R u27 Z954 27),(R u42 Z2135 42),Z3618,(R u27 Z954 27)⟩,⟨Z1201,Z2650,Z3829,Z1201⟩,⟨(R u126 Z1539 126),(R Z2884 u64 64),Z4141,(R u126 Z1539 126)⟩⟩,⟨⟨Z671,(R u101 Z1889 101),Z3339,Z671⟩,⟨(R Z1037 u116 116),(R u48 (R u42 Z2340 42) 48),Z3661,(R Z1037 u116 116)⟩,⟨(R u57 Z1242 57),Z2666,Z3866,(R u57 Z1242 57)⟩,⟨(R u79 Z1582 79),(R u121 Z2941 121),(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1656,(R u57 Z3124 57),(R u65 Z69 65)⟩,⟨(R (R Z798 u12 12) u15 15),(R u37 Z1971 37),Z3514,(R (R Z798 u12 12) u15 15)⟩,⟨(R u85 Z1108 85),Z2541,Z3759,(R u85 Z1108 85)⟩,⟨(R u27 (R u11 Z1358 11) 27),Z2813,(R (R Z3933 u12 12) u76 76),(R u27 (R u11 Z1358 11) 27)⟩⟩,⟨⟨(R Z272 u5 5),(R u43 Z1770 43),(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z272 u5 5)⟩,⟨Z922,(R u48 Z2025 48),Z3578,Z922⟩,⟨(R u85 Z1171 85),(R Z2615 u59 59),Z3789,(R u85 Z1171 85)⟩,⟨Z1500,Z2851,Z4033,Z1500⟩⟩,⟨⟨(R Z455 u75 75),(R Z1844 u44 44),(R u126 Z3305 126),(R Z455 u75 75)⟩,⟨Z972,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3635,Z972⟩,⟨Z1215,Z2654,Z3833,Z1215⟩,⟨Z1543,(R Z2907 u116 116),Z4150,Z1543⟩⟩,⟨⟨Z709,(R u37 Z1906 37),Z3385,Z709⟩,⟨(R u21 Z1044 21),(R u126 Z2375 126),Z3670,(R u21 Z1044 21)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2753,Z3880,(R (R Z1282 u81 81) u91 91)⟩,⟨(R u79 Z1589 79),(R u121 Z3027 121),(R u79 Z1589 79),(R u79 Z1589 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1609,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u65 Z19 65)⟩,⟨Z723,(R u37 Z1913 37),Z3445,Z723⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u48 Z2450 48),Z3712,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u126 Z2790 126),Z3885,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R Z139 u75 75),(R u42 Z1726 42),(R u121 Z3143 121),(R Z139 u75 75)⟩,⟨Z883,(R u101 Z1996 101),Z3524,Z883⟩,⟨(R u21 Z1130 21),(R Z2565 u58 58),Z3764,(R u21 Z1130 21)⟩,⟨Z1438,(R Z2829 u53 53),Z3944,Z1438⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u15 15),Z1798,Z3261,(R (R (R Z326 u3 3) u5 5) u15 15)⟩,⟨Z929,Z2044,Z3599,Z929⟩,⟨Z1191,(R Z2641 u116 116),Z3816,Z1191⟩,⟨(R Z1526 u62 62),Z2859,Z4047,(R Z1526 u62 62)⟩⟩,⟨⟨(R (R Z480 u9 9) u12 12),(R Z1867 u116 116),Z3321,(R (R Z480 u9 9) u12 12)⟩,⟨Z995,(R u101 Z2304 101),Z3651,Z995⟩,⟨Z1222,Z2659,Z3858,Z1222⟩,⟨(R u27 Z1554 27),(R u57 Z2927 57),(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1629 u28 28) u64 64),(R (R Z3100 u116 116) u122 122),(R u1 Z39 1)⟩,⟨(R u79 (R Z772 u75 75) 79),(R u101 Z1937 101),Z3495,(R u79 (R Z772 u75 75) 79)⟩,⟨(R u21 Z1081 21),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3718,(R u21 Z1081 21)⟩,⟨Z1325,(R u126 Z2796 126),Z3911,Z1325⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u42 Z1732 42),(R u126 (R Z3206 u122 122) 126),(R (R Z163 u3 3) u12 12)⟩,⟨Z898,Z2009,Z3568,Z898⟩,⟨(R u21 Z1144 21),(R (R Z2589 u116 116) u122 122),Z3776,(R u21 Z1144 21)⟩,⟨(R u21 Z1456 21),Z2838,Z3958,(R u21 Z1456 21)⟩⟩,⟨⟨(R u79 Z343 79),Z1818,(R u126 Z3292 126),(R u79 Z343 79)⟩,⟨(R u27 Z941 27),(R Z2061 u112 112),Z3614,(R u27 Z941 27)⟩,⟨Z1196,(R Z2645 u116 116),Z3826,Z1196⟩,⟨(R u126 Z1533 126),Z2875,Z4106,(R u126 Z1533 126)⟩⟩,⟨⟨(R u79 Z645 79),(R u37 Z1875 37),Z3328,(R u79 Z645 79)⟩,⟨(R Z1014 u28 28),Z2329,Z3656,(R Z1014 u28 28)⟩,⟨Z1227,Z2663,Z3862,Z1227⟩,⟨Z1562,(R u121 Z2937 121),Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1653,Z3105,(R u65 Z63 65)⟩,⟨(R u48 Z792 48),Z1958,Z3508,(R u48 Z792 48)⟩,⟨(R u85 Z1103 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3724,(R u85 Z1103 85)⟩,⟨(R Z1339 u122 122),Z2806,(R (R Z3925 u12 12) u76 76),(R Z1339 u122 122)⟩⟩,⟨⟨Z180,(R (R Z1760 u97 97) u106 106),Z3211,Z180⟩,⟨(R Z906 u17 17),(R u48 Z2019 48),Z3574,(R Z906 u17 17)⟩,⟨(R u85 Z1166 85),Z2600,Z3784,(R u85 Z1166 85)⟩,⟨(R u85 Z1487 85),Z2842,Z4026,(R u85 Z1487 85)⟩⟩,⟨⟨Z404,(R Z1839 u44 44),Z3299,Z404⟩,⟨(R (R Z959 u3 3) u17 17),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3619,(R (R Z959 u3 3) u17 17)⟩,⟨Z1202,Z2651,Z3830,Z1202⟩,⟨Z1540,(R Z2885 u64 64),Z4144,Z1540⟩⟩,⟨⟨Z684,(R u101 Z1895 101),Z3341,Z684⟩,⟨(R Z1039 u116 116),(R u48 (R u42 Z2342 42) 48),Z3663,(R Z1039 u116 116)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2667,Z3868,(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1583,(R u121 Z2943 121),Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1657,(R (R Z3129 u53 53) u62 62),(R u65 Z70 65)⟩,⟨(R u79 Z805 79),(R Z1983 u47 47),Z3515,(R u79 Z805 79)⟩,⟨(R u85 Z1109 85),Z2551,Z3760,(R u85 Z1109 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2814,(R (R Z3936 u12 12) u76 76),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z284,(R u43 Z1773 43),(R (R Z3237 u47 47) u59 59),Z284⟩,⟨Z923,(R u48 Z2028 48),Z3579,Z923⟩,⟨Z1180,(R Z2616 u59 59),Z3791,Z1180⟩,⟨Z1501,Z2852,Z4038,Z1501⟩⟩,⟨⟨Z459,Z1849,(R Z3315 u112 112),Z459⟩,⟨(R (R Z983 u81 81) u91 91),(R (R (R (R Z2271 u76 76) u106 106) u107 107) u112 112),Z3641,(R (R Z983 u81 81) u91 91)⟩,⟨Z1216,Z2655,Z3835,Z1216⟩,⟨(R u126 Z1544 126),(R Z2910 u116 116),Z4151,(R u126 Z1544 126)⟩⟩,⟨⟨Z710,(R u37 Z1907 37),Z3399,Z710⟩,⟨(R u21 Z1046 21),(R (R Z2377 u106 106) u112 112),Z3680,(R u21 Z1046 21)⟩,⟨Z1288,Z2765,Z3881,Z1288⟩,⟨(R u79 Z1595 79),(R u121 Z3036 121),(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1614,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z760 79),(R u101 Z1932 101),Z3470,(R u79 Z760 79)⟩,⟨(R u21 Z1077 21),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3713,(R u21 Z1077 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u126 Z2793 126),Z3886,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z141,(R u42 Z1727 42),(R u121 Z3144 121),Z141⟩,⟨Z894,(R u101 Z1997 101),Z3525,Z894⟩,⟨(R u21 Z1131 21),(R Z2566 u58 58),Z3773,(R u21 Z1131 21)⟩,⟨(R (R Z1441 u76 76) u91 91),(R Z2830 u53 53),Z3953,(R (R Z1441 u76 76) u91 91)⟩⟩,⟨⟨(R u79 Z331 79),Z1801,Z3262,(R u79 Z331 79)⟩,⟨(R Z930 u81 81),Z2049,Z3601,(R Z930 u81 81)⟩,⟨Z1193,(R Z2642 u116 116),Z3817,Z1193⟩,⟨Z1527,Z2863,Z4049,Z1527⟩⟩,⟨⟨Z491,(R Z1868 u116 116),Z3322,Z491⟩,⟨Z996,(R u101 Z2317 101),Z3652,Z996⟩,⟨Z1223,Z2660,Z3859,Z1223⟩,⟨Z1557,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1631 u28 28) u64 64),(R Z3101 u122 122),(R u1 Z43 1)⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 Z1939 101),Z3500,(R u79 (R Z773 u75 75) 79)⟩,⟨(R u21 Z1082 21),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3719,(R u21 Z1082 21)⟩,⟨(R Z1336 u122 122),(R u126 Z2797 126),(R (R Z3918 u12 12) u76 76),(R Z1336 u122 122)⟩⟩,⟨⟨(R (R Z165 u3 3) u12 12),(R Z1735 u33 33),(R u126 (R Z3207 u122 122) 126),(R (R Z165 u3 3) u12 12)⟩,⟨Z899,Z2011,Z3569,Z899⟩,⟨(R u85 Z1156 85),(R (R Z2591 u116 116) u122 122),Z3780,(R u85 Z1156 85)⟩,⟨(R u21 Z1462 21),Z2839,Z3960,(R u21 Z1462 21)⟩⟩,⟨⟨Z376,Z1819,(R u126 Z3294 126),Z376⟩,⟨Z943,(R u121 Z2109 121),Z3615,Z943⟩,⟨Z1197,Z2648,Z3827,Z1197⟩,⟨(R u126 Z1536 126),(R Z2880 u64 64),Z4107,(R u126 Z1536 126)⟩⟩,⟨⟨(R u79 Z647 79),(R u37 Z1879 37),Z3331,(R u79 Z647 79)⟩,⟨(R Z1015 u28 28),(R u48 (R u42 Z2330 42) 48),Z3658,(R Z1015 u28 28)⟩,⟨Z1235,Z2664,Z3863,Z1235⟩,⟨(R u27 Z1566 27),(R u121 Z2938 121),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1654,(R u57 Z3117 57),(R u65 Z64 65)⟩,⟨(R u48 Z793 48),(R u37 Z1959 37),Z3509,(R u48 Z793 48)⟩,⟨(R u85 Z1106 85),(R u121 Z2516 121),Z3756,(R u85 Z1106 85)⟩,⟨(R Z1340 u122 122),Z2811,(R (R Z3928 u12 12) u76 76),(R Z1340 u122 122)⟩⟩,⟨⟨Z183,(R (R Z1763 u97 97) u106 106),(R (R (R Z3232 u47 47) u59 59) u64 64),Z183⟩,⟨(R Z908 u17 17),(R u48 Z2022 48),Z3575,(R Z908 u17 17)⟩,⟨(R u85 Z1168 85),Z2604,Z3786,(R u85 Z1168 85)⟩,⟨(R u85 Z1490 85),Z2849,Z4027,(R u85 Z1490 85)⟩⟩,⟨⟨Z405,(R Z1842 u44 44),(R u126 Z3301 126),Z405⟩,⟨Z968,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3620,Z968⟩,⟨Z1213,Z2652,Z3831,Z1213⟩,⟨(R u126 Z1541 126),Z2899,Z4145,(R u126 Z1541 126)⟩⟩,⟨⟨Z701,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3351,Z701⟩,⟨(R Z1040 u116 116),(R u42 Z2347 42),Z3665,(R Z1040 u116 116)⟩,⟨(R u121 Z1268 121),Z2671,Z3872,(R u121 Z1268 121)⟩,⟨(R u79 Z1587 79),(R (R u121 Z2945 121) u122 122),(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1658,(R u126 (R u121 Z3132 121) 126),(R u65 Z71 65)⟩,⟨(R u79 Z806 79),(R u101 Z1985 101),Z3517,(R u79 Z806 79)⟩,⟨(R u85 Z1111 85),Z2557,Z3761,(R u85 Z1111 85)⟩,⟨Z1431,Z2815,(R (R Z3937 u12 12) u76 76),Z1431⟩⟩,⟨⟨Z287,(R u43 Z1782 43),Z3258,Z287⟩,⟨Z924,(R u48 Z2031 48),Z3589,Z924⟩,⟨Z1182,(R Z2618 u59 59),Z3792,Z1182⟩,⟨Z1511,(R Z2855 u117 117),Z4042,Z1511⟩⟩,⟨⟨(R u42 Z477 42),Z1855,Z3317,(R u42 Z477 42)⟩,⟨Z989,(R (R (R (R Z2272 u76 76) u106 106) u107 107) u112 112),Z3644,Z989⟩,⟨Z1217,Z2656,Z3837,Z1217⟩,⟨(R u126 Z1545 126),(R Z2911 u116 116),Z4153,(R u126 Z1545 126)⟩⟩,⟨⟨Z718,(R u37 Z1908 37),Z3412,Z718⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u79 Z2424 79),Z3696,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1296,Z2766,Z3882,Z1296⟩,⟨(R u79 Z1599 79),Z3052,(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1620,Z3088,(R u1 Z37 1)⟩,⟨(R u79 Z766 79),(R u101 Z1934 101),Z3471,(R u79 Z766 79)⟩,⟨(R u21 Z1078 21),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3715,(R u21 Z1078 21)⟩,⟨(R Z1313 u58 58),(R u126 Z2794 126),(R (R Z3895 u12 12) u76 76),(R Z1313 u58 58)⟩⟩,⟨⟨Z157,(R u42 Z1729 42),(R u126 Z3199 126),Z157⟩,⟨Z896,(R u101 Z1998 101),Z3563,Z896⟩,⟨(R u21 Z1133 21),(R Z2567 u58 58),Z3774,(R u21 Z1133 21)⟩,⟨(R u21 Z1449 21),(R Z2832 u53 53),Z3954,(R u21 Z1449 21)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1813 u97 97) u107 107),Z3263,(R u79 Z334 79)⟩,⟨(R Z932 u81 81),Z2050,Z3604,(R Z932 u81 81)⟩,⟨Z1194,(R Z2643 u116 116),Z3824,Z1194⟩,⟨(R u126 Z1530 126),Z2865,Z4075,(R u126 Z1530 126)⟩⟩,⟨⟨Z502,(R Z1869 u116 116),Z3325,Z502⟩,⟨(R Z1011 u28 28),(R u101 Z2322 101),Z3653,(R Z1011 u28 28)⟩,⟨Z1225,Z2661,Z3860,Z1225⟩,⟨(R u27 Z1558 27),(R u121 Z2935 121),(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1632 u28 28) u64 64),(R (R Z3102 u116 116) u122 122),(R u1 Z44 1)⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 Z1940 101),Z3505,(R u79 (R Z775 u75 75) 79)⟩,⟨(R u21 Z1084 21),Z2488,Z3721,(R u21 Z1084 21)⟩,⟨(R Z1337 u122 122),(R u126 Z2799 126),(R (R Z3922 u12 12) u76 76),(R Z1337 u122 122)⟩⟩,⟨⟨Z173,Z1750,(R u126 (R Z3209 u122 122) 126),Z173⟩,⟨Z901,(R u48 Z2016 48),Z3570,Z901⟩,⟨(R u85 Z1157 85),(R (R Z2593 u116 116) u122 122),Z3782,(R u85 Z1157 85)⟩,⟨Z1470,Z2840,Z4017,Z1470⟩⟩,⟨⟨Z400,Z1822,Z3295,Z400⟩,⟨(R u27 Z945 27),(R (R (R Z2112 u97 97) u106 106) u107 107),Z3616,(R u27 Z945 27)⟩,⟨Z1200,Z2649,Z3828,Z1200⟩,⟨Z1537,(R Z2881 u64 64),Z4113,Z1537⟩⟩,⟨⟨(R u79 Z648 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3337,(R u79 Z648 79)⟩,⟨Z1032,(R u42 Z2336 42),Z3660,Z1032⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2665,Z3864,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u27 Z1571 27),(R u121 Z2939 121),(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1655,(R u57 Z3118 57),(R u65 Z67 65)⟩,⟨(R u48 Z797 48),(R u37 Z1970 37),Z3512,(R u48 Z797 48)⟩,⟨(R u85 Z1107 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3758,(R u85 Z1107 85)⟩,⟨(R u27 (R u11 Z1355 11) 27),Z2812,(R (R Z3932 u12 12) u76 76),(R u27 (R u11 Z1355 11) 27)⟩⟩,⟨⟨Z186,Z1765,(R (R (R Z3234 u47 47) u59 59) u64 64),Z186⟩,⟨Z920,Z2023,Z3577,Z920⟩,⟨(R u85 Z1170 85),Z2613,Z3787,(R u85 Z1170 85)⟩,⟨Z1496,Z2850,Z4030,Z1496⟩⟩,⟨⟨(R u65 Z449 65),(R Z1843 u44 44),(R u126 Z3303 126),(R u65 Z449 65)⟩,⟨Z969,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3632,Z969⟩,⟨Z1214,Z2653,Z3832,Z1214⟩,⟨(R u126 Z1542 126),(R Z2906 u116 116),Z4147,(R u126 Z1542 126)⟩⟩,⟨⟨Z703,Z1905,Z3375,Z703⟩,⟨(R Z1041 u116 116),(R u126 Z2365 126),Z3668,(R Z1041 u116 116)⟩,⟨(R u121 Z1271 121),Z2672,Z3875,(R u121 Z1271 121)⟩,⟨Z1588,(R u121 Z3026 121),Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1712,(R u126 (R u121 Z3137 121) 126),(R u65 Z117 65)⟩,⟨(R u79 Z811 79),(R u101 Z1987 101),Z3519,(R u79 Z811 79)⟩,⟨(R u85 Z1112 85),(R Z2562 u58 58),Z3762,(R u85 Z1112 85)⟩,⟨Z1433,Z2823,(R (R Z3939 u12 12) u76 76),Z1433⟩⟩,⟨⟨Z288,(R (R Z1788 u3 3) u33 33),Z3259,Z288⟩,⟨Z925,Z2034,Z3591,Z925⟩,⟨Z1187,(R Z2619 u59 59),Z3800,Z1187⟩,⟨Z1512,(R Z2856 u117 117),Z4043,Z1512⟩⟩,⟨⟨(R u42 Z478 42),(R Z1865 u116 116),Z3318,(R u42 Z478 42)⟩,⟨Z990,Z2276,Z3645,Z990⟩,⟨Z1219,Z2657,Z3841,Z1219⟩,⟨(R u126 Z1546 126),(R u57 Z2923 57),Z4164,(R u126 Z1546 126)⟩⟩,⟨⟨Z719,(R u37 Z1910 37),Z3441,Z719⟩,⟨(R u85 Z1060 85),(R u79 Z2428 79),Z3707,(R u85 Z1060 85)⟩,⟨Z1305,(R (R Z2777 u53 53) u62 62),Z3883,Z1305⟩,⟨(R Z1601 u91 91),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z1601 u91 91),(R Z1601 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
