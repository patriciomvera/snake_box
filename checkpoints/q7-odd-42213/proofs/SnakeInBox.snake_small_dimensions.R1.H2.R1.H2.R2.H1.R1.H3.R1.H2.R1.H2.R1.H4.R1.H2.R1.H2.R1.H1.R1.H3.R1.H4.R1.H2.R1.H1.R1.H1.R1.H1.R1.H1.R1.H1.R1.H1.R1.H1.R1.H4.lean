import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2696165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565330604086) (lf 57349) (lf 57349)) (lf 16040583343) (lf 5839167571) (lf 3162371)) (node (lf 96217938911367) (lf 34638307680279) (lf 6510207007) (lf 3473717)) (node (lf 1261025489527685128) (lf 105015911309471) (lf 15638241449) (lf 3408225)) (node (lf 127005338443943) (lf 40136939708425) (lf 811059) (lf 105562780467216))) (node (node (node (lf 10000343173) (lf 138551351017536) (lf 10000343173) (lf 10000343173)) (lf 91880723694654925561987088) (lf 1531270608053633044) (lf 3178761)) (node (lf 29138736029715) (lf 4228358203) (lf 1859683) (lf 3440961)) (node (lf 35736342749209) (lf 141300197744801) (lf 13429788191944442740780) (lf 3408231)) (node (lf 1333091880732508168) (lf 14631420108) (lf 16577781975) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 126458199326806) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 1761433) (lf 3522841)) (node (lf 47830433718291) (lf 68723839311917) (lf 1062977070778040484) (lf 3424585)) (node (lf 55528088969221) (lf 55531042086981) (lf 7449927759) (lf 3457393)) (node (lf 12483674284) (lf 5436465223) (lf 68727732019293) (lf 1884262))) (node (node (lf 40134926082057) (lf 1482805) (lf 68725718605909) (lf 3457321)) (node (lf 100615985488019) (lf 35738356244511) (lf 9076870068535266394278) (lf 3473749)) (node (lf 1026919682631073957) (lf 56629748359175) (lf 13577312605488510795824) (lf 3441021)) (node (lf 1433647) (lf 62127843418185) (lf 1139548160517701820) (lf 100066832859176)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 35737416622121) (lf 5839151123) (lf 3252619)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 712783) (lf 3408183)) (node (lf 1270064574955216914) (lf 1581121) (lf 15638012073) (lf 3514795)) (node (lf 127005875364007) (lf 1477220814650114056) (lf 2023651) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 125357748158536) (lf 13221601413) (lf 13221601413)) (lf 132503030849705) (lf 14295802005) (lf 3358995)) (node (lf 46730922074117) (lf 16845873339) (lf 15436906723) (lf 3547567)) (node (lf 35736342700049) (lf 869299194305052832) (lf 139104396091565) (lf 3539303)) (node (lf 792726454291169416) (lf 5436448781) (lf 2056315) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 3691421747) (lf 1843401) (lf 3326235)) (node (lf 30238247673863) (lf 11658900734477227950124) (lf 61029808136231) (lf 3162443)) (node (lf 10773348923201055662084) (lf 11953940565911115702276) (lf 132507192058063) (lf 3359091)) (node (lf 7315267629) (lf 7449731143) (lf 1711436586065559612) (lf 98966650126366))) (node (node (lf 110512261111943) (lf 1387141674136125476) (lf 68725718556749) (lf 3195179)) (node (lf 118209782210711) (lf 4362592311) (lf 9076870067985174806694) (lf 3408215)) (node (lf 30239724216359) (lf 12027736546106405347334) (lf 141303419363505) (lf 3359103)) (node (lf 4228243495) (lf 62128917192777) (lf 210014909087806) (lf 117659019165736)))) (node (node (node (node (lf 1409359877) (lf 138550679928886) (lf 1409359877) (lf 1409359877)) (lf 35737416605737) (lf 14698602707) (lf 3350935)) (node (lf 1543675923) (lf 100617327796375) (lf 1843297) (lf 3522871)) (node (lf 4228112411) (lf 11806208975238779502624) (lf 62129722662989) (lf 3342691)) (node (lf 1035923583082487942) (lf 13490512009) (lf 2056371) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 106114751766697) (lf 1540278906820018198) (lf 3277077)) (node (lf 10182981059645083369476) (lf 16845856923) (lf 59930162274341) (lf 3293509)) (node (lf 123708011454623) (lf 1153027620231053472) (lf 1135039063399170220) (lf 3342701)) (node (lf 1044931881915941000) (lf 14027432133) (lf 1007707) (lf 1474612))) (node (node (node (lf 40133852209159) (lf 138553766936676) (lf 40133852209159) (lf 40133852209159)) (lf 3691405331) (lf 761947) (lf 3326245)) (node (lf 47832446984199) (lf 106115557138605) (lf 1612349146650951718) (lf 3293515)) (node (lf 125905692598437) (lf 125908377182341) (lf 131407076245678) (lf 3539315)) (node (lf 11879686309) (lf 16040714439) (lf 141304224768189) (lf 116558836432926))) (node (node (lf 110512261111941) (lf 1387141674136010772) (lf 139103322218701) (lf 3326251)) (node (lf 7896026202252887867526) (lf 4228341815) (lf 128108608659625) (lf 3539287)) (node (lf 56628540153895) (lf 127007083520135) (lf 9445818464107210014896) (lf 3473791)) (node (lf 7449600047) (lf 101553310987325458780586000) (lf 141304224686305) (lf 131952670539816)))) (node (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (lf 35737416572945) (lf 46734814781461) (lf 3482023)) (node (lf 14161191059) (lf 1107989974220161174) (lf 1585320401323032608) (lf 3244349)) (node (lf 855771900802154638) (lf 1441187618913386528) (lf 68726792429645) (lf 3457381)) (node (lf 26940786663433) (lf 181425459019852) (lf 1126035161941164210) (lf 100065759117336))) (node (node (node (lf 2617434119) (lf 131955623329876) (lf 2617434119) (lf 2617434119)) (lf 132504104607917) (lf 1108003719927611542) (lf 3408153)) (node (lf 954846693886673028) (lf 68723839311931) (lf 1603340847750348836) (lf 3293511)) (node (lf 29140078370853) (lf 55530505183301) (lf 62129856897103) (lf 3342703)) (node (lf 163831125229612) (lf 13758931085) (lf 16980598971) (lf 1736788))) (node (node (lf 40134925950981) (lf 12550856883) (lf 1126020867820241050) (lf 3326247)) (node (lf 100615582834835) (lf 864795044787683500) (lf 131407143526567) (lf 3342673)) (node (lf 125906229502117) (lf 47834058006599) (lf 62129856716849) (lf 3219847)) (node (lf 11611185293) (lf 53331750412361) (lf 141304224653501) (lf 126454441230366))) (node (node (lf 7379454317793297612932) (lf 846776247694688404) (lf 6510305311) (lf 3309873)) (node (lf 18143619751945) (lf 106115691405471) (lf 128108608430249) (lf 3342685)) (node (lf 10846928735012546469894) (lf 1035941177416278150) (lf 1007715) (lf 1179664)) (node (lf 16040468655) (lf 132506252353741) (lf 17248952513) (lf 123157382692916))))) (node (node (node (node (node (lf 155655) (lf 109963377180726) (lf 155655) (lf 155655)) (lf 16040452239) (lf 6107603027) (lf 3187075)) (node (lf 113811198828687) (lf 34638307581975) (lf 794655) (lf 3506485)) (node (lf 1261025489527668744) (lf 105015642808479) (lf 16175145161) (lf 3440993)) (node (lf 100616656707719) (lf 44535120437257) (lf 679987) (lf 109960827043856))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (lf 91882494582086001678942224) (lf 12544200348022960848916) (lf 3211529)) (node (lf 46730922074131) (lf 4094124083) (lf 6913040483) (lf 3473729)) (node (lf 53328528793625) (lf 106115557105825) (lf 139104396091621) (lf 3424615)) (node (lf 1333091880732491784) (lf 5436448837) (lf 16577781943) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 131955757547606) (lf 13355786375) (lf 13355786375)) (lf 8855301943827497320616) (lf 1843413) (lf 3195163)) (node (lf 17044108140551) (lf 68723570810925) (lf 1044961022799544484) (lf 3457353)) (node (lf 55528894341157) (lf 55531042021381) (lf 7449927727) (lf 3482023)) (node (lf 1417261) (lf 663631) (lf 68726792364093) (lf 1966192))) (node (node (lf 79790579942186610048679940) (lf 33538661834789) (lf 53332555767885) (lf 3506473)) (node (lf 118208171532435) (lf 4362592315) (lf 8781695141208057757862) (lf 3490133)) (node (lf 1026915284316102788) (lf 56630687948871) (lf 1657386792661942320) (lf 3473789)) (node (lf 3288719399) (lf 44535388905489) (lf 1153060608667254972) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 125356540198966) (lf 1204359) (lf 1204359)) (lf 26941189333009) (lf 6107586579) (lf 3260675)) (node (lf 7674638256168252850316) (lf 1396149973036613654) (lf 712735) (lf 3424567)) (node (lf 1270064576834289691) (lf 35738356260913) (lf 8855486620552901755048) (lf 3539297)) (node (lf 127005338427527) (lf 1477224663142154248) (lf 2023635) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 126457259802696) (lf 11074183301) (lf 11074183301)) (lf 106114751783057) (lf 1761367) (lf 3391763)) (node (lf 46732801155093) (lf 12819325107) (lf 1876069) (lf 3178821)) (node (lf 53328528744465) (lf 1153027620231151792) (lf 139104127590605) (lf 3178861)) (node (lf 1044931881915957412) (lf 6241755205) (lf 1024123) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 138553498501216) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 1843353) (lf 3178789)) (node (lf 47830433718279) (lf 106115557187765) (lf 1612349146651181126) (lf 3195211)) (node (lf 10773348927599370608644) (lf 125907571875973) (lf 132507192058031) (lf 3391859)) (node (lf 4094009381) (lf 909391) (lf 14020088513050138345532) (lf 100066161770526))) (node (node (lf 84122371432581) (lf 1387141674136125460) (lf 12839366271999406669900) (lf 3244331)) (node (lf 118209782145159) (lf 35738356146207) (lf 132506789404901) (lf 3424599)) (node (lf 25841275035655) (lf 12027736550504854511622) (lf 141303419347121) (lf 3383707)) (node (lf 3154436111) (lf 53331750363153) (lf 17249050865) (lf 123156577386536)))) (node (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (lf 62125695672361) (lf 14430134419) (lf 3416479)) (node (lf 5570224147) (lf 105015642742935) (lf 6510321745) (lf 3359035)) (node (lf 105014166282391) (lf 1441187619047702576) (lf 62129722662957) (lf 3375461)) (node (lf 1384489) (lf 14027399365) (lf 1859795) (lf 1245208))) (node (node (node (lf 1543577607) (lf 123159530176596) (lf 1543577607) (lf 1543577607)) (lf 97318390276241) (lf 14430134471) (lf 3227927)) (node (lf 99516071190675) (lf 9224227824150620029082) (lf 1603340847750594628) (lf 3342661)) (node (lf 123708011454609) (lf 1153027620096835744) (lf 1135037413527748780) (lf 3211631)) (node (lf 385069) (lf 15906513101) (lf 1007675) (lf 1490998))) (node (node (node (lf 40134925950983) (lf 131956831289446) (lf 40134925950983) (lf 40134925950983)) (lf 12282405043) (lf 745555) (lf 3211559)) (node (lf 84022336846697872777953286) (lf 139101174472885) (lf 13208364209366475784230) (lf 3342667)) (node (lf 99517145063557) (lf 954875284611965060) (lf 1974385) (lf 3252619)) (node (lf 12685025453) (lf 13893165199) (lf 139105067180253) (lf 117658348077086))) (node (node (lf 110512261177481) (lf 103366241173668) (lf 1008927827197329612) (lf 3457327)) (node (lf 1253401) (lf 4228309039) (lf 16175145191) (lf 3178845)) (node (lf 56627600613383) (lf 127008023109831) (lf 8892402629997261095088) (lf 3506559)) (node (lf 91277957943850287122137102) (lf 101553901283135817486237712) (lf 141304224686273) (lf 100067638165556)))) (node (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 62126769446953) (lf 51132995510293) (lf 3514795)) (node (lf 14161207443) (lf 1107986125593821334) (lf 15101304993) (lf 3350935)) (node (lf 855771350710796430) (lf 106115691421873) (lf 68726792429613) (lf 3506533)) (node (lf 26940786647049) (lf 1695949) (lf 2023655) (lf 105563317338136))) (node (node (node (lf 4764917767) (lf 138552693194836) (lf 4764917767) (lf 4764917767)) (lf 132503030833297) (lf 1761493) (lf 3424537)) (node (lf 1237015) (lf 68723570860085) (lf 130307766132901) (lf 3342663)) (node (lf 55528357437477) (lf 55531042054213) (lf 62129856897071) (lf 3375473)) (node (lf 1433773) (lf 15906611405) (lf 16846119099) (lf 1753174))) (node (node (lf 22541666230281) (lf 12282388627) (lf 1810525) (lf 3375401)) (node (lf 100615985504407) (lf 1135012671898730668) (lf 127008828350631) (lf 3375445)) (node (lf 125905692565637) (lf 56630151028807) (lf 62129722499121) (lf 3375485)) (node (lf 15906218149) (lf 62127843434569) (lf 1153060609606910172) (lf 131951999451166))) (node (node (lf 95117487743109) (lf 103366241058964) (lf 6510272591) (lf 3375413)) (node (lf 10330320810210796666888) (lf 106115691372719) (lf 16175145189) (lf 3211615)) (node (lf 10847144907794660253702) (lf 1035945575865442438) (lf 1007699) (lf 92368640737296)) (node (lf 12819226791) (lf 132506252353681) (lf 17248821441) (lf 125356405981236))))) (node (node (node (node (node (lf 141838207991812) (lf 116560447045686) (lf 141838207991812) (lf 141838207991812)) (lf 8781505959783715618958) (lf 5704933395) (lf 3195139)) (node (lf 97317584773263) (lf 1396149973036711974) (lf 745559) (lf 3522869)) (node (lf 10805780631) (lf 864796144299262110) (lf 16175145129) (lf 3473761)) (node (lf 127005875314855) (lf 1477224663142154308) (lf 1666398938913718322) (lf 116557896908816))) (node (node (node (lf 13221568645) (lf 117661166649416) (lf 13221568645) (lf 13221568645)) (lf 91882494649641645491191824) (lf 1531274456545656852) (lf 3227913)) (node (lf 46732801122323) (lf 94905178124558541550665754) (lf 194620404039779) (lf 3506497)) (node (lf 53328528793617) (lf 141300197728417) (lf 132507057823949) (lf 3457383)) (node (lf 97318121824421) (lf 6241787981) (lf 16577650871) (lf 125354526933016))) (node (node (node (lf 11208351879) (lf 125359358771296) (lf 11208351879) (lf 11208351879)) (lf 8855301943827497320592) (lf 1745097) (lf 3277083)) (node (lf 30238650343447) (lf 11658630518499585720364) (lf 1062977070777794724) (lf 3490121)) (node (lf 55528894275589) (lf 11953868503918762827780) (lf 7449731119) (lf 3506545)) (node (lf 3288703013) (lf 7449747535) (lf 1711436586065690716) (lf 2064508))) (node (node (lf 79791760605864921497911300) (lf 29140480991253) (lf 68725987057749) (lf 3522857)) (node (lf 118209782145171) (lf 35738356211759) (lf 9076843046387410583718) (lf 3539285)) (node (lf 1026919682631049348) (lf 56630687883271) (lf 1657386792527724592) (lf 3506557)) (node (lf 4228259887) (lf 62128917192781) (lf 1007679) (lf 109962437656616)))) (node (node (node (node (lf 9798992004) (lf 126456051843126) (lf 9798992004) (lf 9798992004)) (lf 62125695688745) (lf 14698586323) (lf 3293443)) (node (lf 7674638256168252850312) (lf 11437260579116744491030) (lf 647199) (lf 3473719)) (node (lf 102815008776339) (lf 35738356260897) (lf 1941613) (lf 3228003)) (node (lf 127005875298439) (lf 1477224663142137864) (lf 2023603) (lf 126453501706256))) (node (node (node (lf 13221666949) (lf 131954818023496) (lf 13221666949) (lf 13221666949)) (lf 132504104607919) (lf 5839151175) (lf 3522835)) (node (lf 46732801122309) (lf 16845889723) (lf 59930162520101) (lf 3227973)) (node (lf 53330676293657) (lf 1153027620231151776) (lf 139104127590573) (lf 3244397)) (node (lf 1044928033423917192) (lf 7315497029) (lf 8389615707) (lf 1294366))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (lf 3557187603) (lf 1646745) (lf 3227941)) (node (lf 47832447000599) (lf 139101174472891) (lf 1612349146651181094) (lf 3244363)) (node (lf 99517413531813) (lf 125908377247941) (lf 131407143362735) (lf 3424627)) (node (lf 7315234853) (lf 14027448519) (lf 1711436585126035516) (lf 105563719991326))) (node (node (lf 92918464454789) (lf 1387137825643986964) (lf 12839492374438441861196) (lf 3260715)) (node (lf 6715326495144419672198) (lf 4362592303) (lf 15638257893) (lf 3473751)) (node (lf 56628003282983) (lf 127007486189767) (lf 141303419117745) (lf 3408255)) (node (lf 7449468967) (lf 62127843385361) (lf 17249050849) (lf 125355600674856)))) (node (node (node (node (lf 4630585349) (lf 116561118134336) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 981902380739747986) (lf 3449251)) (node (lf 82814444134824463330082835) (lf 855784546461073558) (lf 6510321697) (lf 3391803)) (node (lf 855771900802187414) (lf 1441187619047702560) (lf 68727060930637) (lf 3391845)) (node (lf 26940786663461) (lf 13490495625) (lf 1859763) (lf 86871619387416))) (node (node (node (lf 2617319431) (lf 125358553464916) (lf 2617319431) (lf 2617319431)) (lf 132503030833321) (lf 14430134423) (lf 3277079)) (node (lf 117110136283283) (lf 1548349) (lf 1603340847750594596) (lf 3211591)) (node (lf 1008911880453079192) (lf 1613893) (lf 1957999) (lf 3285391)) (node (lf 483373) (lf 14832738501) (lf 8255135803) (lf 1572928))) (node (node (node (lf 22541666164741) (lf 138553901154406) (lf 22541666164741) (lf 22541666164741)) (lf 12550840499) (lf 745499) (lf 3227943)) (node (lf 84023517438318590189256710) (lf 139101174472877) (lf 128108608413863) (lf 3211601)) (node (lf 125906229469349) (lf 1026937276964839556) (lf 62129856946257) (lf 3449251)) (node (lf 15906250925) (lf 16040714383) (lf 139105067180221) (lf 123155906297886))) (node (node (lf 110512261243017) (lf 103366241173652) (lf 6510305367) (lf 3178801)) (node (lf 18143619768341) (lf 4228309023) (lf 15638257865) (lf 3244381)) (node (lf 56628540203047) (lf 127008023044231) (lf 9445818464106941382832) (lf 3539327)) (node (lf 11879702695) (lf 101553901350691461298487312) (lf 141304224555201) (lf 105565196386356)))) (node (node (node (node (lf 78582687194285503361908741) (lf 126456722931776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62125695639569) (lf 1531274456545771588) (lf 3547567)) (node (lf 12013756563) (lf 1107989974220062870) (lf 17248821409) (lf 3375425)) (node (lf 1318945) (lf 141300197744829) (lf 13429734148748914294828) (lf 3539301)) (node (lf 1333091880732508196) (lf 1794253) (lf 2023639) (lf 109961363914776))) (node (node (node (lf 4765048839) (lf 123159664394326) (lf 4765048839) (lf 4765048839)) (lf 106114751733905) (lf 1843415) (lf 3473689)) (node (lf 17044108140563) (lf 35738221977645) (lf 130307497435301) (lf 3375433)) (node (lf 29139809902597) (lf 46734143692805) (lf 7584211023) (lf 3408241)) (node (lf 1532077) (lf 15906480269) (lf 138555311210682) (lf 1835104))) (node (node (lf 40133852274697) (lf 12550824083) (lf 53332555817045) (lf 3408169)) (node (lf 100615582834823) (lf 1564735) (lf 131407143297191) (lf 3391829)) (node (lf 125906229436549) (lf 56630687899719) (lf 1657386792662171728) (lf 3391869)) (node (lf 15906349229) (lf 62128917192783) (lf 1153060609606910140) (lf 138549069316126))) (node (node (lf 112161729912964) (lf 1499191) (lf 794711) (lf 3391797)) (node (lf 1261025489527685140) (lf 106115691372703) (lf 132506789388457) (lf 3318163)) (node (lf 10847144912193109417990) (lf 1646665) (lf 1007667) (lf 98965710602256)) (node (lf 11745419407) (lf 8855446076609906966728) (lf 141303419248833) (lf 126455917625396))))) (node (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 6107619411) (lf 3227907)) (node (lf 7674566190327676371080) (lf 1396149973036711958) (lf 745503) (lf 3359031)) (node (lf 10268893321) (lf 860289795624386718) (lf 132506789159081) (lf 3490145)) (node (lf 127004935774343) (lf 12101424440460528091144) (lf 2056439) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 106114751783081) (lf 14832804037) (lf 3326217)) (node (lf 29138736029701) (lf 12819341499) (lf 15504023779) (lf 3522881)) (node (lf 53330676293663) (lf 141300197630113) (lf 132507057823917) (lf 3506535)) (node (lf 128104984289447) (lf 7315529805) (lf 17181884648) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 1745049) (lf 3293467)) (node (lf 47830836387863) (lf 11658900736126696767532) (lf 1892455) (lf 3539273)) (node (lf 10773132750418941878276) (lf 11953940561512800755716) (lf 13503521126143398363182) (lf 3539313)) (node (lf 4094042157) (lf 647239) (lf 1711436586065690684) (lf 92369580261406))) (node (node (lf 92919001325703) (lf 33538661720085) (lf 68725987057741) (lf 3162411)) (node (lf 100615985488007) (lf 35738356211743) (lf 9076870068535266164902) (lf 3359063)) (node (lf 1368103) (lf 12027664488512367419398) (lf 141303419363565) (lf 3539325)) (node (lf 7449485359) (lf 53331750395921) (lf 909375) (lf 116559507521576)))) (node (node (node (node (lf 1089541) (lf 131953610063926) (lf 1089541) (lf 1089541)) (lf 62126769446959) (lf 14295916691) (lf 3326211)) (node (lf 7674638256168252833928) (lf 105015642841255) (lf 12913153246644708950046) (lf 3506487)) (node (lf 119859250946194) (lf 35738221944865) (lf 68727060930661) (lf 3309923)) (node (lf 819750800968704134) (lf 13490512069) (lf 2056419) (lf 131951059927056))) (node (node (node (lf 13221798021) (lf 138551887888456) (lf 13221798021) (lf 13221798021)) (lf 132503030849681) (lf 5839052823) (lf 3178773)) (node (lf 10182836929063844724740) (lf 12550824091) (lf 55531981545509) (lf 3260741)) (node (lf 106113677910161) (lf 9445602264933595480224) (lf 1080994217999302828) (lf 3309933)) (node (lf 1044931881915957384) (lf 7315628109) (lf 8389615675) (lf 1376296))) (node (node (node (lf 22541666164743) (lf 131956697071716) (lf 22541666164743) (lf 22541666164743)) (lf 3959873587) (lf 1008923978503880856) (lf 3309861)) (node (lf 47832446984211) (lf 139100906021045) (lf 1612345298024710182) (lf 3260747)) (node (lf 95119098552453) (lf 125907840311429) (lf 131957436039342) (lf 3506547)) (node (lf 7315365933) (lf 16040730831) (lf 141304224768237) (lf 109961766567966))) (node (node (lf 92919001325701) (lf 11363464594523139899412) (lf 12839492372788973043788) (lf 3309867)) (node (lf 7895918115861830975622) (lf 4362592287) (lf 128108608659657) (lf 3490135)) (node (lf 30239321546759) (lf 127008023060679) (lf 9445818464107210014928) (lf 3441023)) (node (lf 4228243471) (lf 62128917192721) (lf 17249050817) (lf 126455112319016)))) (node (node (node (node (lf 2483200005) (lf 117660629778496) (lf 2483200005) (lf 2483200005)) (lf 62126769446957) (lf 1744981) (lf 3457285)) (node (lf 10134659219) (lf 1107989974220161190) (lf 6510223393) (lf 3178813)) (node (lf 855771900802187406) (lf 1441187619047604256) (lf 68727060930605) (lf 3424613)) (node (lf 22542605918217) (lf 8560226109437932765320) (lf 1728691) (lf 92369177608216))) (node (node (node (lf 4764803079) (lf 126458065109076) (lf 4764803079) (lf 4764803079)) (lf 106114751766673) (lf 14430036119) (lf 3375385)) (node (lf 99516071190661) (lf 35738222026805) (lf 1603336999258325028) (lf 3227975)) (node (lf 1351717) (lf 46734412161093) (lf 7584211047) (lf 3309935)) (node (lf 483375) (lf 15906480325) (lf 16980599003) (lf 1638472))) (node (node (node (lf 40133852209157) (lf 138554572243056) (lf 40133852209157) (lf 40133852209157)) (lf 12148170899) (lf 16846119067) (lf 3309863)) (node (lf 84023517546408279781031942) (lf 139100905971885) (lf 131407143526599) (lf 3293521)) (node (lf 125905424130181) (lf 1630279) (lf 62129856946225) (lf 3187075)) (node (lf 12684992677) (lf 1712209) (lf 141304224653533) (lf 125354929586206))) (node (node (lf 7379382255801213173892) (lf 99517749035156) (lf 794715) (lf 3211569)) (node (lf 18143619768329) (lf 106115691405495) (lf 15638257833) (lf 3277149)) (node (lf 56628540137479) (lf 963883583378350214) (lf 9445818463007429755056) (lf 83572547584016)) (node (lf 12819243183) (lf 114912858284177) (lf 17248952545) (lf 109963242962996)))) (node (node (node (node (lf 9463472261) (lf 131954281152576) (lf 9463472261) (lf 9463472261)) (lf 62126769446929) (lf 1531274456545771540) (lf 3383707)) (node (lf 1220629) (lf 9076653868811560468630) (lf 1153045214430625952) (lf 3408193)) (node (lf 18144022437905) (lf 141300197744817) (lf 13429788193594314162220) (lf 3359079)) (node (lf 1333088032240467976) (lf 1794255) (lf 2023607) (lf 116558433779736))) (node (node (node (lf 10134560903) (lf 125358687682646) (lf 10134560903) (lf 10134560903)) (lf 132504104607913) (lf 1761481) (lf 3490073)) (node (lf 30238247673875) (lf 68723839311925) (lf 1062977070778040516) (lf 3408201)) (node (lf 55528894308389) (lf 55530236715013) (lf 7584210991) (lf 3441009)) (node (lf 1532079) (lf 1695823) (lf 2072701) (lf 1867876))) (node (node (lf 40134926016521) (lf 837769598330101906) (lf 68725987057755) (lf 3424553)) (node (lf 118209782161559) (lf 35738356244535) (lf 9076870068535266394310) (lf 3424597)) (node (lf 810742502202318980) (lf 47833655336967) (lf 1657386792662171696) (lf 3416479)) (node (lf 15906218125) (lf 53331750395977) (lf 1153060609606779068) (lf 98967321215016))) (node (node (lf 96217938927759) (lf 34638307680295) (lf 794703) (lf 3424565)) (node (lf 1261021641035644936) (lf 106115691307167) (lf 15638241481) (lf 3375457)) (node (lf 100617059377319) (lf 44535120453701) (lf 811091) (lf 100065222246416)) (node (lf 16040452263) (lf 1728595) (lf 1157563658807279808) (lf 131953475846196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa5614a858d0539 0x18ec14ec7550e05 0x216e129829890b3 0x21762e2857b0839) (w 0x185430c87610dc2 0xcec25c87170e32 0x13e41cb485f8a1e 0x218e3af871490c3)) (q (w 0x2ac13548658e7a 0x1b9a434c24910cf 0x21b635e886b8ed6 0x18dc437c76b0d0d) (w 0x92407e828710e3 0x1d7243ac0ab10e7 0x21e638088778ebe 0x21ee02780550009))) (q (q (w 0x6e417981690509 0x1824325866b0292 0x1430086070c06 0x16342ca84e090fb) (w 0x220606680fc90ff 0x18da441c5370bd1 0x924143488590d6 0x2226200841e910f)) (q (w 0x222e05980b70019 0x1d6c446c76b0ed1 0x224643b873c911f 0x2062449c55d0b8a) (w 0x208244ac5ef0bda 0x212e44a884b0bf6 0x70244ac5870bb5 0x132a44bc2f905fe)))) (q (q (q (w 0x112c41348998946 0x11243d1489b889a 0x1b6a44dc89b0f3a 0x1a7a44ec6e70ed6) (w 0x1d64365489f8ebe 0x228e44e84209143 0x1d2630f87490b09 0x19a2452c7550cfd)) (q (w 0x1d0c37648a78eb2 0x21bc33d48a98e4a 0x22b62bf84b69157 0x206a457c75f0db9) (w 0x1c1a458c7e30a02 0x227c33e48b38e12 0x184c33e826c916b 0x22e6008826c916f))) (q (q (w 0x9b245dc7550dbd 0x22f6371861b0d06 0x1b7430987010931 0x23062d585e8917f) (w 0x190a461c76b0d39 0x1a7418b46438eb2 0x17a4462c7690c3e 0x23263b5875a918f)) (q (w 0xa14465c86f0d39 0x5340e048cd862e 0x234611881c0919f 0x7ae0f781eb0509) (w 0xa120f7c2e9062d 0x92413648d38d0e 0x235e3b5873a91ab 0x148c2f148d98e3e))))) (q (q (q (q (w 0x23763af873c91b7 0xe6433786fd0da1 0xb4c2ef48df8372 0x116c15a85de91c3) (w 0x6e4308867091c7 0x23962dc81c08ce3 0x9d2319c7530c65 0x7440e048e784a6)) (q (w 0x23ae3af867c91d3 0x23b637187090d05 0x92445ec8bd0841 0x1c643a186e091df) (w 0x23ce25b842111e3 0x23d60c285a309cd 0x1092461c8c30ed1 0x1c2437148bf917e))) (q (q (w 0x23e628685e291ef 0x1c4c47dc76b0e3d 0x162c2cb829a91fb 0x23fe2db84588b17) (w 0x6e2480c5830841 0x235c3b4466f8cde 0x6ba481c5e911af 0x6c2482c4f9030e)) (q (w 0x23144414907846a 0x24262c385de918b 0xa6a485c6130d11 0x364006490d8b4a) (w 0x232c18a490f81ba 0x229645287609223 0xc52489c7550ec1 0x184c34f891585d2)))) (q (q (q (w 0x245e124826b0cfa 0xa1248cc5ab0b91 0x187c343891b85d2 0x20e248fc67b123b) (w 0x205441a85f90a1e 0x24862e485c708ca 0x248e0fd81f50651 0x244617489110509)) (q (w 0xc54492c89f0eb9 0x19f43af865c924f 0x197c3aa86a09253 0x24b61db85309257) (w 0x7bc48ec91d0d39 0x16ee2dd8598925f 0x9aa498c61d0ecd 0x6fc2de49338b06))) (q (q (w 0x49e0938794926b 0x151c1cc88a10e65 0x1bae3aa86ea926f 0x1d5436049398ede) (w 0xe2c49ec7031277 0x1a4449885c6927f 0x1dbc3aa868a9263 0x1dde02f87769283)) (q (w 0x14c24a1c7530c0d 0x251625f84c303b6 0x14c40ea81db0361 0x1764214827a928f) (w 0x25260aa84c10986 0x197a4a5c2d70381 0x253e39f894d8eaa 0x1b324a8c2cf1295)))))) (q (q (q (q (q (w 0x250e1cc80051286 0x166414c82ad0b79 0x21e42e4495384b6 0x233c13b49558932) (w 0x25661a8894492af 0x1b324adc24904d1 0x94c13b495d8ea6 0x1b743af86be92bf)) (q (w 0x234e30f88d292c3 0x14ac26049638d7a 0x259e2dc859892cb 0x340e0896984ba) (w 0x12fc260834f02a2 0xad413a496b8a56 0x25be2c0828492db 0x12da4b8c2490509))) (q (q (w 0x21bc35e4973827e 0x183e308860e92eb 0x24b2308c2b504f5 0x6c426181d50ad6) (w 0xa12496c1550982 0x12ca4bbc41d0b06 0x1c5420e89798afe 0x7024bdc6130dba)) (q (w 0x9dc13a830103ae 0x16624bec25310b6 0x151c2f4497f84b2 0x11fc34586150ede) (w 0x10dc08c468b850a 0x260e38486ee9303 0x4fc0ce49858d1e 0x262612c81c0930f)))) (q (q (q (w 0x25c24c5c5ab0b89 0x16dc2cc498d85d2 0x206c19d8812931f 0x202c287880e9323) (w 0x265645a83149327 0xfa424c499784d6 0x266e10d83169333 0xa224cec9250b8d)) (q (w 0x145c2e3499f930a 0x268e38486c49343 0x6841c589a58cc6 0x171a4d3c21b07d2) (w 0x187432049a98aae 0xe2a4d5c1030c83 0x2ec08049ad80c2 0x26c62cd85a6935f))) (q (q (w 0xdbc40149b389aa 0x1094200833b100e 0xcec20e4807883e 0x26de45d8760936b) (w 0x143419a85c5084a 0x107a4dcc4c10986 0x1b8c4ddc5c90af6 0x1a0c30a861b0ec2)) (q (w 0x201c40549bd8cfe 0x26fe33581b8900f 0x270600286070c12 0x270e30486070009) (w 0x2fc06481451381 0x1b7c20f49c585e6 0x9ac3b085830c2a 0xe1a4e3c9bd0b92))))) (q (q (q (q (w 0x67a4e4c42512c2 0x1843db49cb82ce 0x273e1eb856e939b 0x213c4d3c061134d) (w 0x20b24e8c7ed1036 0x266a4e9c8290a1e 0x200c416812d05d2 0x1f4a4cdc7e51026)) (q (w 0x25da4eac47d0906 0x187c30a86870dbe 0xd4a4bbc75b0ec2 0x13042b9802f0762) (w 0x16ee20885ba93af 0x149c29281c10742 0x276e017815e93b3 0x1fdc4eec0610711))) (q (q (w 0x172415f89df8fbe 0x184c30a86bf0ec2 0x278620e86dd0dbe 0x278e3fb833b0ff5) (w 0x279605582bf138d 0xae439cc6710e71 0xba4488868b0582 0x15ca345c5ab0fc2)) (q (w 0x12642e283d70a1a 0x1854380876113cf 0x119436e86df0c26 0x1bfc3ad89e693d3) (w 0x1d6430249eb88ca 0x11fc2a380050e66 0x1cce14585e90192 0x27b6405833b1005)))) (q (q (q (w 0x1d744f7c3ad0b89 0x1a7c36686130732 0x181c23b83170c12 0x142f481e70a8a) (w 0x187c05487690e66 0x16ac4f489eb083e 0x3242a9812d08ca 0xa142c1828b017e)) (q (w 0x172404f896c8a8b 0x1b743ae89e3083e 0x1a7c0d28613098a 0x7d42b58317031e) (w 0x91c2c18545040e 0x17fc0968167050a 0xcd424885bf0612 0x9f42d5846513ca))) (q (q (w 0x27ac10383168a8b 0x6143f247338d3a 0xcec25889ed033a 0x180c395851d0956) (w 0x11dc23f83990d92 0x17242e282c1075a 0x184c30a875d0cbe 0x59c18b869f0d42)) (q (w 0x279a4b6c4650b56 0x184c30d875d0e0e 0x1c1e232869f0d4a 0x40c4f3c9cd0f5d) (w 0x27c61298275013e 0x27ce4f189ed030a 0x1c0c30a863b097e 0xcd42b983d70932))))))) (q (q (q (q (q (q (w 0x5544f887b293eb 0xe0c0cf87de93e3 0x27c43f987f7030a 0x12644f984c3026e) (w 0x184c31c865d0e02 0x27d428685c50eba 0x81c3838315056a 0x187c343854512da)) (q (w 0x4b40b384c70e66 0x16fc18485ff0aa6 0x11944f283350922 0x262414c45458b56) (w 0x1f824b6c1890e0f 0x200c0aa8383033e 0x1c0424c896d0fe6 0x17143ae86130cba))) (q (q (w 0x130c2868437026e 0x59c2cd84bf0a4e 0x11941b784db09aa 0x10dc42d49f1866a) (w 0xba44f889e313da 0x166c4f2854505ba 0x136c26e84d50096 0x4b4232836f0b56)) (q (w 0x12442df83090bfe 0x1f9419d87ec8a8b 0x27624f8c9ed030a 0x149c0c4896d051e) (w 0x27ce05587f293b3 0x63a4ebc9d7097d 0x13044eb81f5034a 0xba44bb85c50a1a)))) (q (q (q (w 0x135402581670f66 0xdbc2d584db09ba 0xc242ff8465082e 0x254a4ebc4910b7e) (w 0xbc0068353073a 0x27644a9c4bf0982 0x166c21b843313ae 0xdbc26d84d50096)) (q (w 0xc242ff841706e6 0x275e2a284910b7e 0xad447383850fed 0x18543ae86c10b92) (w 0x126438087030c26 0x15cc21283d70156 0x7024ecc46513d2 0x94c2cc885b055a))) (q (q (w 0x27c212416182c2 0x11944f489d913eb 0x5860e8816093b3 0x1df24fbc25304e5) (w 0x172415f87f707d6 0x109436f86150ec2 0x197a4fcc465117e 0x68424c829d853a)) (q (w 0x1f7c3be806107d6 0x27dc4fc80ab0fee 0x4b4232823b03a6 0xab42cc423b840e) (w 0x6240e0896d04b2 0x27640b0823b13f3 0x166c1ab84370866 0x136c26e84d502ce))))) (q (q (q (q (w 0x6240c2812d06de 0x8ee30e866482c3 0x258a332c61d0d21 0x1fcc1c4869185d2) (w 0x1f7c2c1816100c2 0x17fc0b3835713c2 0x151424885bf0612 0x27944eb836f0fee)) (q (w 0xc5a4b1c5ab08ca 0x27a430982070d3e 0xa142c1841d0dba 0xba4399861f0d0e) (w 0x59c4b181850fe6 0x17fc09684dd09aa 0x151424885bf0612 0x258e2d5846513ca))) (q (q (w 0x27a24ecc2570019 0x160c139841d034a 0x1a1c15a8285048e 0x1ccc4bb861f0b92) (w 0x16ac0b387b305d2 0xe1a0d2c12d08ca 0x1b0448d880300c2 0x126434587030c2a)) (q (w 0x187c1eb85830d0e 0x27a44f58573083a 0x6940c781e103ea 0x131c1ab896302c2) (w 0x137426a804b02ce 0x4b4232836f0b56 0x16fc18485ff0aa6 0x5864eb85450922)))) (q (q (q (w 0xc120d2c4b31015 0x216c4be8599055a 0x10dc0d2818904a6 0x1fea0d2c4db0b36) (w 0x246c0d2868b8966 0x160c04f86870e2e 0x187c30a83ff0afe 0x27ac3b0841d084a)) (q (w 0x14342b585c513d2 0x15144eb89e502c2 0x1244184812d0bfe 0x1e4c26e84d502ce) (w 0x11942d589b30b7e 0x1094055868a82c3 0x1d8430a86df0e2e 0x17e43ff41a58b8a))) (q (q (w 0x15163fd87f50a1e 0x1f8a345c9730fe1 0x143c34585f912e6 0x1cce4ee88288d17) (w 0x1afc38c868b0fda 0x1b7437086130c32 0x6942a280ab084a 0x2ac35f89de834b)) (q (w 0x76c3ae89b90c26 0x254c28689f90b8a 0xffc2bf81a5086e 0x1354025859b06ae) (w 0xdbc2d585bf09b6 0x254a345c185082e 0x1fc24a9c4370866 0x1f8c3f685f90a1e)))))) (q (q (q (q (q (w 0x9b4256873292c7 0x15142c080ab12c6 0x17142868953034a 0x186c35f87610d06) (w 0x1b7c37186130c2a 0xd5c345841d0dba 0x136c26a804b0b36 0x105c1b785ab0b7e)) (q (w 0xb742f441a5830a 0x47410385570652 0x1c0c33184990342 0x187c30a861b0ed2) (w 0xe2c35e86c10d8a 0x143c414806107d2 0x20b2345c4650b56 0x17fc345884f0676))) (q (q (w 0xe2a345c5bf0922 0x1da6030873387d2 0x9b409f8829109e 0x19fc36f841f0b06) (w 0x1d8430986150d7e 0x17e434585c50eba 0x2ac4e382b51322 0x16ac0b389e313e2)) (q (w 0x10cc4fc468b88ca 0x12fc26181db086e 0x9f40d283350d16 0x136c26a859b06ae) (w 0x23520d2c46506de 0x1ecc3d8868b8156 0x17143b086150cfe 0x12fc261850d026e)))) (q (q (q (w 0x1a1233fc4650b56 0x1b94345861d8c3a 0x2ac4dc8425026e 0xcd423285ab0f62) (w 0x8f404748d58cfe 0xec41dc877f0fc2 0x474095804d00c2 0xbc45f89c906a6)) (q (w 0x2ac40789b907d2 0x20043f988030bf2 0xd5c33f833511aa 0x19fe23284170b56) (w 0x264c30a87610b89 0x200440385f90dbe 0x6c1f489c8900f 0x4c0a2884f1052))) (q (q (w 0x19ac3048607000a 0xbcc06480bf0372 0x1a0c14282890d16 0x1b8c30f861b0d0e) (w 0xaec16182490db6 0x119405585ab138e 0xd0c19e88288cd7 0x1edc19d87be91ab)) (q (w 0xd5c2fc866b084a 0x19ae23280ab02ce 0xa1414489c50d15 0x187c30d86870d06) (w 0x264421286db0dc6 0xb0c15d866b1036 0x2ac4038249138e 0x186e23285ab02ce))))) (q (q (q (q (w 0xfa430986bf0709 0x17e42e287ff0eba 0x1fdc3fa854513c6 0xd5c0d2867f0c36) (w 0xdbc2d584db09aa 0x5844d9879308ca 0xee4044878e834b 0x1e41eb83e907d6)) (q (w 0x474017849906a6 0x143449184bf0982 0x1d842e485c5056a 0x1e60fa81fd0e06) (w 0x9ec13a815d13b1 0x4741928103013e 0x151624187ac864b 0x7f402583251302))) (q (q (w 0x1712192c06103f6 0xc943d7461b8a1a 0x16ac03c86150c76 0x63c2fc8465082e) (w 0x5644fb40798096 0x19ae1db8352864b 0x1304261867f804a 0x63a403c155125a)) (q (w 0x16642de81bf12a6 0xd4c2098257073a 0x12fc260802f001a 0x7d404449238096) (w 0x1e40c7878103fa 0x27c012802912be 0x10941a983d707d6 0xcd425e83b7070e)))) (q (q (q (w 0x64c20b804b06ae 0x1d7430986bf00c2 0x17143b086150dbe 0x1e62d584650a1a) (w 0x120c3e680e30235 0xe7422b89450bf2 0x6fc0fe81fb0b7a 0x27e2071c5bf031e)) (q (w 0x95c2cc80e301ca 0x5640ae800d0826 0x1f8a071c59b0986 0x14c42fc881300f2) (w 0x27c4af818f0376 0xcd425e83b7084a 0x1d8430a86df01c6 0x12c28688070b8a))) (q (q (w 0x105c3c984db09aa 0x26cc23285bf06de 0x1e60d281610b56 0x1e426081551245) (w 0x136c26a859b034a 0x1e62df836f082e 0x130a071c93d0931 0x26f413541a5866a)) (q (w 0xafc05584578afa 0x26dc20f44bd93ca 0x15ec2e246df8b8a 0x201e36d875b083e) (w 0x248e2be85830dbd 0x254e3f281851005 0x1ed24b1c5790965 0x1b341cc49818bf2)))))))) (q (q (q (q (q (q (q (w 0xb2e16581c08d9b 0xe142e288770d7d 0x1edc1f4850f0676 0x271623287bf0f86) (w 0x27124e4c4830f9d 0x5844c085ab06ae 0x1e603c89b306de 0x9ec13a815313b1)) (q (w 0x1644154895682c3 0x10742bd85c892af 0x271630986dd0eba 0x1c143a0c7430e81) (w 0x126449e838493af 0x276619d8384927b 0x340e0841312d1 0x18e24b4c15702a2))) (q (q (w 0xd4a4efc67d0ebe 0x218c35f49e1805e 0x261e10d898693cb 0x1f9441687f71052) (w 0x1b1c11d819e93d3 0x1cca4fdc9dd13d7 0x1f8c40f806113d6 0x240413649eb9026)) (q (w 0x19f633e86dd13fb 0x218c32e49ff8c26 0x200c48e899a9403 0x16644fc8247123b) (w 0x204c0b385cf03b6 0x247648e88129407 0x2ac136892913d1 0x94c00687f702b6)))) (q (q (q (w 0x91c48e89f904b6 0x27a6409813702ce 0x1a8430a865f0339 0x166c14c82dd062e) (w 0x1f9410d813702ce 0xcd425f465f9026 0x27c015842102c6 0x184c3fb86dd04ea)) (q (w 0x6ec34f85830492 0x63c401899b123a 0x27a42cc85d10cbe 0x166c409812d1406) (w 0x197e2f585ef02ce 0x1afa48ec02b04e9 0x27a64ec80ab13fe 0x27ac4d3c9a70f5d))) (q (q (w 0x17bc09b816706ae 0x10dc219865f0bd6 0x136c3c9836f1366 0x9d232fc04b09aa) (w 0xcec4fd49eb83ae 0x1f0a4fdc06113a2 0x197e4d985eb0cbe 0x53412b89670381)) (q (w 0x25c4485867c92cf 0x259c3ff867d8156 0x25a4174884f0676 0x59c416881f101e) (w 0x242e0c08185026e 0x1604210891b13e5 0x1b7438a84b70afe 0x1afc30f86130d0e))))) (q (q (q (q (w 0x19f238ac9d90d7a 0x1c5440587fb05d2 0x92448f868a8cfb 0x19f44f189f10e2b) (w 0x27a440d467d82ce 0xfa433e87f51322 0x200c38a87f68cfb 0x19f60b3867d1026)) (q (w 0x34485896912ce 0x136c025859b06ae 0x6140c9813706de 0x1c543ff490b8302) (w 0x55c33e881f101e 0x64c0c2890b02a6 0x17bc2f584330cbe 0x59c1ab81371366))) (q (q (w 0x9b232fc79306de 0xbd443a467d8156 0x17ac2d34715818a 0x247e2f785a69217) (w 0xc5412382b504e5 0x185434386a11236 0xba431b863b0c3e 0x169c2f587c292cf)) (q (w 0x16624b4c59b09aa 0x1eca2e8c2730ba2 0x1e024d9c167125e 0x204c02e81c10466) (w 0x1340d882071366 0xe1c0d2881a93d3 0x69640983e913b2 0x58410380210361)))) (q (q (q (w 0x1b0c0d2894b1366 0x27a4081863d0c32 0x5824d9c04b06ae 0x12c4a589b3013e) (w 0x252e09687b482c3 0x95c12a800d02c2 0x58602585d1048e 0x18f44d9c7430d85)) (q (w 0x69608181a513d3 0xaac08d80850229 0x7042dc8599055e 0x1740d887810466) (w 0x2ac3e681a5009a 0x204c40087f50e2a 0xcd426187be810b 0x1b0c1f489d9070e))) (q (q (w 0x1fda08ac63d0c32 0x1a1c08a8803131a 0x1ec208ac6370c3e 0x45408141a58156) (w 0x27412f4115834a 0x27641248690813b 0x1e2c3be877f07d2 0x13408a43878f06)) (q (w 0x233208ac2330362 0x8ce0d882e9040e 0x974006806d0f66 0x7042dc8599048e) (w 0x13540b38357022a 0x12c0c0818509b6 0x166415781c080db 0x175c2e7852d08b2)))))) (q (q (q (q (q (w 0x4564b584c10742 0x59c08a806d070d 0x584025894b010a 0x135426d81850302) (w 0x1b044ec406d86ae 0x1a843fb87fb0c2a 0xba449783170492 0x11664f48102870f)) (q (w 0x202c02e80ab13b2 0x4541c388030fe6 0x214036821f07de 0x10dc21981611296) (w 0x136c025816706ae 0x6040c2837306de 0x1b62cd84d5123e 0x1c52042c9610841))) (q (q (w 0xfbc3c141158246 0x197c036416187d2 0x166c2d3879312d2 0x269c3da406d89aa) (w 0x175e3508316870f 0x1e4c1ab8167070d 0x1743bd438780da 0x1164399461580c2)) (q (w 0x247c1c3445980c2 0x13021c3c4d50b36 0xdbc3db46198a5a 0x3141454387870e) (w 0x166c485882c8d23 0x1742361c36f09aa 0x27ec09f87ff04a6 0x1fc44fc861913a2)))) (q (q (q (w 0xd5c2d385ef0bd6 0x136c26a81670b36 0x40a38ac433086e 0x1cce055897110e2) (w 0x91c04f86111221 0x1ffc4b385d10206 0x4b417480610e66 0x17ac40f880f0fe2)) (q (w 0x59c2cd85a70bde 0x1b41c386c30e2a 0x135426d87930cbe 0xa2c438810080db) (w 0x1b6219806c870f 0x1226ac8af0c71 0x1a4226dc6030c02 0x1b43e245d185ea))) (q (q (w 0x21ac33d406d80f2 0x18063a1866080f3 0x221421846038c7a 0x100406688810c23) (w 0x19864cf84308cbf 0x3f2361c61d0cf9 0x1eea38ac41f09aa 0x1b6036873388fa)) (q (w 0x1a7c309875d1231 0x3240804613922a 0x181c43d80050eff 0x1d5431d46078c12) (w 0x3f431dc6a10c13 0x1b723e6c3170f03 0x31c3e547f5913e 0x227e4ef826c90f7))))) (q (q (q (q (w 0x130a466c43b0f75 0x160c218435186a2 0x259e21d8732922b 0x4024b4c02f0019) (w 0x259c3dc496b80c2 0x40a036c06d12cf 0x4fc0cf499f814e 0x187c3438288934f)) (q (w 0x27464f481008c3f 0x27663e780610f8d 0x16624f4c47d0fd1 0x1c2a207c40f04b6) (w 0x1c6c25c49ab9356 0x110403649f18e12 0x1ae035808680db 0x196a4f9c9db097d))) (q (q (w 0x1a1e34389f98ed6 0x9a2036c06d0e65 0x19a40dc4995932a 0x1ce42a346698eb2) (w 0x27ee23287b88e73 0x1eea4ffc50f0b89 0xabc2cc4a038882 0xb0c2e342b18562)) (q (w 0x228437d4a058a2e 0x261421846fb8732 0x27fa4c2c28d1143 0xb441654a078eca) (w 0x28260eb82da8597 0x282e0dd81bf05b5 0x9aa506c9e10981 0xedc2604a0f9156)))) (q (q (q (w 0x26964d283889423 0xcec2e689b70839 0x28564a781a09427 0x1c4a50bc7810631) (w 0x160425a4a198ed6 0x1c5c50ec26d1437 0x1d8435487550d0a 0x26dc2e446858ece)) (q (w 0x6843018102943f 0xdb42274a2180c2 0x1840d04a2386e6 0x240e481855e944b) (w 0x289e218857f0995 0xcc4196822b0595 0x177425d82729453 0x28ae04b80b88977))) (q (q (w 0x17742c881d104e5 0x287c20f4a2d83aa 0x28be3aa876e943f 0x229e0dc88a70ca5) (w 0x17dc2d34a3182fa 0x28d62cd84f31467 0x28de0dd81bd0609 0x166c27684a709c9)) (q (w 0x2400380ee9473 0x28f64b0838c9477 0x171c489c9130e2d 0x27da520c4b9147f) (w 0x108248ec253123a 0x290e19d88ad915a 0x1712522c0e50019 0x29262598a478af2))))))) (q (q (q (q (q (q (w 0x1e0a4fcc9f90dcd 0x1c9a525c06100b6 0x26442104a4d8e12 0x171c464871e949f) (w 0x2326251850f099a 0x294626888a90861 0x9ca362ca4d0d89 0x29360de825502c6)) (q (w 0xa6a529c75f0e41 0x9ea52ac0490096 0xf442a74a57826e 0x296e4f2838894b3) (w 0x29762a0854311bd 0xe2252fc57f099d 0x129c2704a6190da 0x29963aa873e94c7))) (q (q (w 0x237a533c7230abe 0x145c17882f3090a 0x157c2f483c3074e 0x1d5439d876f0ac6) (w 0x134438f87230ed6 0x1c7e29b85ab02e2 0x2322533ca670999 0x10c2464c5ab0a6e)) (q (w 0x10041ae8889113a 0x29ae432855e94d3 0x16043848727099d 0x14dc26546ef8dde) (w 0x29be29b855e94db 0x2612538c5790995 0x172a377c4310dde 0xd0428c8423136e)))) (q (q (q (w 0x1c5e3aa87168847 0x1c8a4c2c8f10965 0x8e444b4a2f945e 0x1c92539c32d0666) (w 0x294c36e47258e86 0x10044f184208dbb 0x143c2e34a5386fa 0xcec2878a4094eb)) (q (w 0x29de1c184b89483 0x1b8e28789f10dc5 0x172e25c89130b95 0x282238cc7430e31) (w 0x27c613b8275054e 0x1594360ca650d81 0x282602f83ed071a 0x225c532c1f50661))) (q (q (w 0x225a53cc2d10596 0x29ee1968333046e 0x225c115807f0409 0x29ec16882cb14f2) (w 0x8162c8827480ff 0x10c253cc189052d 0xbdc0e04a5f94be 0x295e04f8a5694fb)) (q (w 0x20da53fc5230bb9 0x20b2540c8390a6e 0x1b9a541c84306ba 0xcec21884b71432) (w 0x9ea373c4a306ba 0x7dc4744a19813e 0x9d413d825511d3 0x16541394a858666))))) (q (q (q (q (w 0x2a261f6838c950f 0x12545c59504ed 0xb74196460f8c1e 0x8b41654a8d856a) (w 0x2a4653c82ca951f 0x1bba549c18d0535 0xd742684a9586ba 0x2a661538304952f)) (q (w 0xa5a54dc15d04ed 0x7ec14d4a9d83fe 0x70454fc25310b6 0x1332550c5870b72) (w 0x168c53c4aa38946 0x2a9e2d1885a954b 0x2a6642d8a9f1531 0xe224f5c9eb04ed))) (q (q (w 0x23742af4aa9810a 0x1aa4353475d8eba 0xa540fe81188d4f 0x7d414a48dd8606) (w 0xd7425184ce9557 0x2abe0e88242955b 0x9d454f897d1531 0xd745284ab184a6)) (q (w 0x8743c14ab38a6e 0x225c1984ab5905a 0x1c05c4ab78262 0x11c14b400b8016) (w 0x1b8e37184209573 0x702391c7550e45 0xcc255dc2d5059a 0xa52555c2fb1556)))) (q (q (q (w 0x16ac5204abd85fa 0x1ab2560c7bf157f 0x25761a3839912ba 0x2b0e16882390665) (w 0x2a161698a850659 0x2b16417833b10a1 0x272563c59f10b5 0x167c2d3409d855e)) (q (w 0x24160348904855f 0x25b2516c2d71459 0x4bc53d496d8b46 0x108e234842294f7) (w 0x1fa504c21d1411 0x2a7c4be407f825e 0x1836306800492fb 0x12302c6050009))) (q (q (w 0x185c00e40058c16 0x182e3148094803b 0x25230bc62b0129 0x199c0dc40958c5a) (w 0x6e633681b88c53 0xa920f9c67303e5 0x1a54152462b8d26 0x18b63648398854b)) (q (w 0xe62333c6cb0731 0x1b441cc466d8d9e 0xe6636983988ce7 0x1292349c70d0949) (w 0x1c3c25246958e22 0x1b263a58584894b 0x1612365c74d0b09 0x1d3c2c246cf8ea2)))))) (q (q (q (q (q (w 0x182e3b5860a8b0b 0x185a315c76b0c55 0x1d7c15246178ebe 0x1b263af86c8854b) (w 0x7ca00ec7430039 0x1d5436541f38e86 0x18fe384863e8d97 0x18a204ac6a90129)) (q (w 0x1d5c31646298eae 0x18163ac86048c5b 0x1892333c7590ccd 0x1d4c32646258ea6) (w 0x19563a986548c9b 0x1ada354c7530d59 0x1d4c34946ad8ea6 0x1abe39a86ae8d27))) (q (q (w 0x6e2002c7350009 0x1cd433641b98e6a 0x191e37e86468cdb 0x1ae2358c6fd0d61) (w 0x1bf436b46b78dfa 0x183637e860c8d73 0x1942339c6fd0ce5 0x1a6c32446518d36)) (q (w 0x196634d86588c93 0xa52313c69b0c4d 0x1404496469b92da 0x1b4e09f8a1c8da3) (w 0x1b5e126824b1381 0x187438b8a1b04d1 0x143c2e387670ec2 0x168c27246fd827e)))) (q (q (q (w 0xa1a386c1850e13 0x7dc122470f8cca 0x7241d688de8e23 0x159239ac4b5096e) (w 0x16c1f781a3129e 0x1c6425a4743843a 0x9a42bc86810e97 0x1d36287813f0dfa)) (q (w 0xcb4115823714f9 0xbec198474f8666 0x1d463a78abb0456 0x1bf637e857d0e99) (w 0x9ca3a6c12d1331 0x293412a87538056 0x28b40fb81c10eab 0x1d5e5428333065a))) (q (q (w 0x12d23acc6ab0689 0x1d7e4318877148e 0x1dae20284031285 0xe32496ca1b050d) (w 0x20bc030894f87d2 0x253a4b6c83b158a 0x1ee43db89e70676 0x286e26a842493cf)) (q (w 0x38c1c64a1d8206 0x9ec09b84b681c7 0x109420e809f0afe 0x29360ed852e948f) (w 0x291e4578863148d 0x177c13983bb1499 0xeee2c3858d0bba 0x23ac457890104d5))))) (q (q (q (q (w 0x177c0ea88e49203 0x115c4e348e58bc6 0x1d5e169875688af 0x9d401581db02c5) (w 0x178c2ef859104e6 0x9543aa8274938f 0x8dc11581c0949b 0x29f605f89c2846f)) (q (w 0x128c29b81710999 0xf741f283989593 0x3fc0cc828a87bb 0x2b360b88aa29597) (w 0x2b3e08082830341 0x2702568c0bf1285 0xa140a08ad3849e 0x179c2b14ad5833e))) (q (q (w 0x18a434b82c895af 0x2b6e10d831895b3 0x2b3a56ec6410e8d 0x2b5a567c23b0c82) (w 0x1431a4ad78e8e 0xe4570c0d715bf 0x4040d080a90146 0x2b8e11d86410206)) (q (w 0x1486339872f0a41 0x12c40b7876b0839 0x2b960d181a10282 0x2a405180c90c1d) (w 0x3f2573c1030202 0x183a574c0bf0146 0x2b9c575c055009e 0x11fc1cc4ae995d2)))) (q (q (q (w 0x2bb61ee849908c6 0x14f41cc4aef95d2 0x1d042b285630a22 0x2ba457783dd0e0a) (w 0x93c05f828695e3 0x5bc0b486710c1e 0x68c0d081410276 0x2bd6128828695e7)) (q (w 0x2bac5794af7817e 0xbf414c4aeb95ee 0x94c57cc0e915e7 0x30c3074afb8b4a) (w 0xcb257ec0a90146 0x2f407e4aff823a 0x160c14340bd8146 0x1a843048af09603))) (q (q (w 0x11dc5764af188ee 0x2c0e11b832895db 0x324582c0050c61 0x68c57b80170162) (w 0x199456781030202 0x133a567c23b0c82 0x8ec5754b0782e2 0x128c5364b098cca)) (q (w 0x68c258856494db 0x2c2e03083e9071a 0xe32586c57d0509 0xa22587c0610676) (w 0x5bc5694b1182de 0x2b2c14582870152 0x2bec3d94acb95ee 0x2bec4014ad39296))))))))) (q (q (q (q (q (q (q (q (w 0x48c56987ac9627 0x206c57d880a95a7 0x2c5e1f28498962b 0x2c6602780c30201) (w 0xa2453ec0c914f9 0x2c7644686369637 0xcca58fc50f0965 0x119424c4b21823a)) (q (w 0x2c962d58a749647 0xb12593c83b106a 0x270a162c6290d2e 0x5bc594c0a90146) (w 0x16bc144841f137e 0xb12595c57d0af6 0x2b2c59585c90542 0x2cae2d785c89597))) (q (q (w 0x29124c5c50f1315 0x79c2f44a4581d6 0x2ba41cc4b2d83ca 0x40401c819e965f) (w 0x2cc611d8641009e 0x2cce316872b0a3d 0x4dc0cf4b358392 0x78c5868b2c966f)) (q (w 0x18a433a4b0d83ca 0x12e259cc2250ceb 0x72428f4b3b8032 0x4040cc82888a3f) (w 0x40a0ccc6410cca 0x78c1454b3d8032 0x892565cacb03ca 0x18140cf867703c6)))) (q (q (q (w 0x32421283430962 0x2b2c07b80f5017e 0x5040cf4acb8392 0x2d060e385cc967f) (w 0x2d0e28c834112f5 0x29225a2c2b91655 0x2c2524c5190746 0xec2674b05960a)) (q (w 0x79c0f18aa28077 0x1540548102968f 0x2d2e1e584ca9693 0x1acc08180610689) (w 0x2cf2359c60f160a 0x2443074b3d80aa 0x66c0a081030202 0x2d3616987c48337))) (q (q (w 0xea5a7c2d311cd 0x1604143403b8072 0x2d4e1d3851e96a3 0x2cea5aac4a30965) (w 0xb4c4fb4b3b8282 0xeac1d784b896af 0x1bdc051846e96b3 0x11be366866d1386)) (q (w 0x2d6e06480bf0c09 0x160459e8ad10331 0x2d6459a84b50972 0x177a0ccc6411662) (w 0x12ca568c2790b22 0x2d6c1444b318b02 0x2ce4112824f0cee 0x2cd61d784b2844b))))) (q (q (q (q (w 0xc5259ec36f09bd 0x14342ed4b59856a 0x2d76171831496b7 0x2c124b1c9630b8d) (w 0xb8418a4b5f8122 0x14a40b14b618572 0x1dfe027877e96c7 0x107a5b2c017033d)) (q (w 0x2d02049c0a30126 0x1540d14b418392 0x18fc07e4b678282 0x18f430081a096d3) (w 0x2db630181a296d7 0x4dc25c4b6f8206 0x2dce25885c496e3 0xc5a589cb130f9d))) (q (q (w 0x16cc2f44b7585d6 0xe8c1d3885c96ef 0x19cc397851c96f3 0x2d725bdc3a70e5f) (w 0x8443374b5d8572 0x6242704b7d8412 0x24945b04b7f8a96 0x24945ae4b61968a)) (q (w 0x24ac0d04b81968a 0xad448c4b83862e 0x26fc59f89c2970b 0x40416f80bf0506) (w 0x190411d83150efe 0x2cfe2e487670d4e 0x2e1e0b482e51705 0x40406280bf0211)))) (q (q (q (w 0x1a74350862b0c12 0x16bc16f824f062a 0x2df4584462b8572 0xe3432486c70c56) (w 0x11fc24986730732 0x18422f846705d2 0x15459d801c8c57 0x270c1d183a90282)) (q (w 0x22cc57b877f0932 0x1d9433286410e2e 0x17143b387610ec6 0x8444df88df0a32) (w 0x14641cc401d8412 0x21dc4a685c515d6 0x1a7434f86a110de 0x11fc23b801d062e))) (q (q (w 0x765c082e90b56 0x10721d4c93f0931 0x1a8418a46498806 0x2bdc303493f8c12) (w 0xce433286410d9a 0x1264071870b067e 0xc040e0460780c2 0x18ee31d81028603)) (q (w 0xe32575c6410201 0xe225c4c63d1366 0x28040cf4b8b867e 0x2e362518171096e) (w 0xdaa5c7c38906d6 0x23ec56686ad0efe 0x1bfc2f386cd0c82 0x126430383390e16)))))) (q (q (q (q (q (w 0x11fc03083a901c6 0x5c40cf45e788ee 0x171448984b28c0f 0x19ba489c5190746) (w 0xf242674b9185e2 0x2e4e0b884a3159a 0x31408088710ba1 0x2b543068b90972b)) (q (w 0x6840cf820b0282 0x2b92105c6650476 0x22bc5a1897b1596 0x249c48c4acb90ee) (w 0x2b964388af6924f 0x1b341cc89c315d2 0xad459b89f69723 0x182430086a1062a))) (q (q (w 0x27c0b381030c7a 0x2b1c4be829b05ba 0x27c50e4b3781d2 0x2c3c09b849312be) (w 0x18f430089b3033e 0xa5c05d81670202 0x2e5e19d825310b6 0x182448e86a116b1)) (q (w 0x3ac0728101001a 0x1d541824b598176 0x2b1c54f8ab11532 0x27dc48e8162860b) (w 0x2a6624187d68eab 0x40c5ccc603033d 0x94c59b85449737 0x2d244e14b378b3a)))) (q (q (q (w 0xe2258ccb19017a 0x146c2e54b9d866a 0x237a2e5c13b0582 0xf645cfc3df08ee) (w 0x11942d580e30b96 0x1dac0b581a09743 0x1b94350841d129a 0xf7c1048ae3062e)) (q (w 0x38c0548ba107b2 0x5ae2328a1d1702 0x1ed44e68b370f65 0x2e041768ba0966f) (w 0x1ca20b5c46502d6 0x2e861428b818cca 0x18fc57b877f0d65 0x1ace32d866310de))) (q (q (w 0x19ca4cec99d0629 0x2df45d1c47f08ee 0x67c258899d0572 0xcfc19c86b30342) (w 0x72359c2e90b56 0x1ace359862b8c56 0x183c2f4894115ed 0x11dc39b83990a8e)) (q (w 0xcfc19c8ba308fe 0x5bc31585ab05d2 0x1aca315c6b302d2 0x67a315c62b02e2) (w 0x8ec584877f0336 0x8245c3419b8c82 0x11fc23b86cc8d67 0xce45d2ca7d170f))))) (q (q (q (q (w 0x2e9e1748387067e 0x66c2a387750bd1 0x11fc5d183990e6e 0x84456a4ba988ee) (w 0x1b1c56786650476 0x2fc35983df071a 0x2e9c17483870192 0x5043638b8e95ab)) (q (w 0xe643568a7d0336 0x11fc23b8ad5170e 0x2e9c17483870192 0x270c57281008337) (w 0x2b965c38ad594fa 0x2e3e174833f0672 0x2c244468b7716f9 0xdac4ee86c70d7a))) (q (q (w 0xe6439b86ad0a8e 0x11fc1748ba3170e 0x6540cc454788ee 0x1b1c35f8acf10c6) (w 0x151c1ef85e7071a 0x5c4359847f08ee 0x18ac0cd816f171e 0x98421d8823106a)) (q (w 0x10ec40a41998aa6 0x2cdc4e681990337 0x76232801c8333 0x18ae2d98ad91221) (w 0x19bc1cc85ad0b95 0x28c054860d0c1e 0x38c50e83d907be 0x10822e5c33b08ca)))) (q (q (q (w 0x16bc59f4737915e 0x1acc23285cb0572 0x12cc5a98b0e9223 0x1a2434688631366) (w 0x1cb44df824f050a 0x128c5c6814115aa 0x2b3e1c380c90676 0x93c469c8d30cb5)) (q (w 0x4ec56789bf0342 0xcec5c6814115aa 0xc42567c3870192 0x82416481a11256) (w 0x2b5434c8acf036e 0xcec5c681410276 0x179a164c3870192 0xc465d4846307be))) (q (q (w 0x844188857d0c55 0x743598b830592 0x76174855304c2 0x19a45be813b0345) (w 0xf641b586b50d6e 0x18044d98b0f0712 0xb7c14181010c7a 0x5bc0b481710676)) (q (w 0x172c0da89108623 0x151e2318546836b 0xf641ef80a91721 0x151c23b80e3143a) (w 0x5c42a985478676 0x74188816f02d2 0xc4644685e8803b 0x40200ec01d0f6d))))))) (q (q (q (q (q (q (w 0x193453e814b1732 0x235419b8ae48b97 0x7600e87be8c57 0x68234cc9c3170d) (w 0x21bc300851b044a 0x18e431b863d12f6 0x28c05486990efe 0x38c50e83eb07be)) (q (w 0x1ed2112c2f308ca 0x2cdc4e68199003a 0x666300819e803b 0xc5c350893b13cd) (w 0x64c0748ac705ba 0x120c4ec46b78436 0x20b4401843b0d6e 0x64c03088291026))) (q (q (w 0x244621d88228d6f 0x684495c6030201 0x216c0b380bb13b3 0xa6a56ac253052e) (w 0x2d6456ccb8302ce 0x86c1298ad505ba 0x10ec2ce8839100a 0x18244d7829a95cb)) (q (w 0xc5c5c186a102ce 0x86c1298ad505ba 0x1b1a4d7c82d1006 0x662584cb0f15c6) (w 0x40c4fb863d026e 0xa6c04f895102ce 0x25f40b587c5153e 0x1f6c19d825301d2)))) (q (q (q (w 0x5ae2ce884f101e 0x94c0748ad715b1 0x2c2440587d715c6 0x16740b5821b07d2) (w 0x167457289af0906 0x5ae3da801d0d6e 0x9f40c98af11335 0x66641688130436)) (q (w 0x40c0cc8b6716bd 0x5bc304894d0202 0xba44cd8b830d42 0x20a4409882d0436) (w 0x273413e819304c2 0x151c0b882c88333 0xe1a0dac2e9036a 0xba40da80c902de))) (q (q (w 0x10ec41c82610d66 0x1d0458541b5909e 0x1a84351894d1276 0xb2610d883503de) (w 0x40c1c6841b0e99 0x1a94304893b1166 0xb240f783e90d42 0x6d621d81b50436)) (q (w 0xe344d9870515d9 0x1b1c3208ae707d2 0x20544c883e9071a 0x273421d81b5103e) (w 0x7600e816b0332 0x1fc51482010595 0x1ee203fc12f14f6 0x1845cb416b8876))))) (q (q (q (q (w 0x22bc43188ac8333 0x4dc04f81030c72 0x7020dac9f711ce 0xbec17b81b505a2) (w 0x666030833b0332 0x8b611c822d0381 0x2a62164c1990f65 0x5ac1648547962a)) (q (w 0x2872164c59d0612 0x2e3423281371432 0x2b3a359c7d90fba 0x1f642df81e102e2) (w 0xcec13e86b3060e 0x82a183c2dd00c2 0xe1c36380bf0192 0x70c1f58171161e))) (q (q (w 0x1fc44b87790f82 0x1f02105c2dd00c2 0x82c1838b9502e2 0x1842a9822d0656) (w 0x64c52687b90f7e 0x172411289768417 0x1f0423285ab02e2 0x184184833b169a)) (q (w 0x82c3dc87bf056a 0x10ec2a987b70592 0x742fc85a709e6 0xd5c21c420b8b3a) (w 0x4041c485970176 0x27c31c86bf04ea 0x89619d8a1d148e 0x2c4a116c91d0019)))) (q (q (q (w 0x22cc23b8aef0906 0x17143b387650c82 0x20bc2d589d308ca 0x1392164c82d1046) (w 0x2042183c4390b26 0xcec11281b508ca 0x2cba0dac3090a8e 0x25b4363847f0c82)) (q (w 0x1174232846310ae 0x1d221f5c061044a 0x106434a862b0502 0x4040818ae90efe) (w 0x126438586ff0c82 0xfa42d5846501c6 0x6d41f5884f10a2 0x2a42140c2c900c2))) (q (q (w 0x179a20cc7b304a6 0x2d343e1846507d2 0x126443c89208a8f 0x21441f485ab08ca) (w 0x10642a38593909e 0x1ee414082b5063a 0xb24184859d098e 0x82c00e85ef0876)) (q (w 0xec59d8b5e8833 0x218c47d81010206 0x1d1c39e873b0c82 0x14dc28784a30aba) (w 0x20d441d883707d2 0x2e1a2f3c0611072 0x235419b85170b96 0x16ac23280e31126)))))) (q (q (q (q (q (w 0x213c42883e90a6e 0x6d414083eb02e2 0x38e164806104c2 0x2b0456a81951191) (w 0x1ecc3e08b4d0f86 0x164c15a80610a8e 0x179c07182b5063a 0x17bc21d82c90832)) (q (w 0x74184859d04c2 0x165c13a41b58416 0x40c05d809f0872 0xd5c38586410202) (w 0x213c1f483a90932 0x38c4e3845b044a 0x1eca071c0610326 0x25520ccc1990a8e))) (q (q (w 0x66442885ab08ca 0xad416987c307d2 0x10ec3db816b01c6 0x82c00e859d036a) (w 0x190411d8aca803b 0xe3436386bf0cca 0x4ac096849708fe 0x25ea071c46500c2)) (q (w 0x1afc0ccc4650a1e 0x1efc3e289e70676 0x10ec3db87b90f86 0x64c4a585f90bde) (w 0xcec07141b5803a 0x1f3c03f878281c7 0x1f4403f87848417 0x2b4c07187be844b)))) (q (q (q (w 0x154c3d68a73169a 0x38e091811d04c2 0x1e3a140c1230f59 0x125452342c980fe) (w 0xfa419d8b0f0d7e 0xea603f878a863b 0x1afc0cc8b4d0639 0xfa41d4833b161e)) (q (w 0x89407182810592 0x6d421d894b0416 0x7600e81230256 0x38e34e886f050d) (w 0x139426f81ff031d 0x6d630485d68333 0x2312112c75304e9 0x6542af42818b56))) (q (q (w 0x6563a084b51546 0x1f62164c4830fa1 0x10fc00e431d8906 0xea61818a78803b) (w 0x3200ec01d0f75 0xfae04b8297008e 0x9ca20cc503089d 0x16342ee822516c6)) (q (w 0xf3c2a744958b0e 0x164e35d836a8a8f 0xf642e5c3c70709 0xce428c84b28baf) (w 0xe14028836a8bcf 0xf41b3462b871a 0x1c6c47b841c8d67 0xf141e084ca8d6f))))) (q (q (q (q (w 0x85610a83188ea7 0x51a3c1c17f052d 0x2a4212478b839a 0xafc2e3478f8686) (w 0x22b604d841490f3 0x2316314872b0a39 0x16002863501a5 0x22c046801f00f9)) (q (w 0x1f605d8294803f 0x23629b85ab1125 0x240a069c6c90ed9 0x176a31ac50f0b56) (w 0x2aec19648d58a46 0x168c54949039556 0x25b628684c49243 0x25de376872514d9))) (q (q (w 0x6424bdc50d0965 0x266e02581ff09ba 0x26be2b189d70931 0x137a1ddc4950775) (w 0x1aac1a3449586ae 0x27ac0b149cd89b6 0x56426049d784ee 0x13cc2d349e78a4e)) (q (w 0x1b42704a198b36 0x129c260406d89be 0x29e627d85a69453 0x2a4627684a7097d) (w 0x80454e4a938a1a 0x384073800c953b 0x2b2e0c68a389583 0x94c2cf8ab9158d)))) (q (q (q (w 0x2b3e2f58a789573 0xa62569c0470321 0x129c03643eb87d6 0x169a56ac59b09da) (w 0x2b8e2cd8ad989da 0x2b9606080cb0c1d 0x22562918895159d 0x133a574c4a3163d)) (q (w 0x235c2ae4aed9152 0x128c19d88f295df 0x2c0e0978b0295e3 0x2a22087c10f0235) (w 0x23ec513411b80ba 0xbdc4744a2790d6 0x28bc2f44b0993ee 0x2c4e4c284209617))) (q (q (w 0x2aca3a8c1330ea1 0xcec2124b158802 0x2cbe25184b4963f 0x2cde1608b410631) (w 0x2cfe2288453083d 0x16625a0c0cd0861 0x9241354b53894e 0x2d7e174828696b3)) (q (w 0x133a5b1cb690d05 0x3f25b4c68d0e4a 0x4b407e4a1b9436 0xc4c4d485e8971b) (w 0x2e3e2f788e09353 0x127a5c8c8ed04d5 0x2cf25cac5f107f6 0x1b6c2104b3d8b42)))))))) (q (q (q (q (q (q (q (w 0x2e9e30e871c972f 0x2ea63a4867b04d5 0xc525d5c9010dd1 0x9243644bad81c6) (w 0x2ec630e826c975f 0x15725d9c5230981 0x2d02432c4b310ca 0xc52436c38910da)) (q (w 0x77c2984bb58242 0x2ee625384c2976f 0x26825c8cb910841 0x9245af49a18582) (w 0x14c25ddc0cd16bf 0x86c2b14bbd83ba 0x1764016827a977f 0x130c260896506a6))) (q (q (w 0x3fa2ecc1550876 0x61c0d6496589aa 0x2f0e0c281ac9783 0x2d6e259845b16b5) (w 0xa6a5e2c2650d91 0x13cc4854bc7830a 0x2f2e32a817c9793 0xaca5e6c1d902bd)) (q (w 0x5544af410d821a 0x10a621484c28567 0x1c627c80710359 0x153a5e7c2bf0629) (w 0x89c4684bd183f2 0x2f4e2d1829691a3 0x2ab41ae81970711 0x25fe2d1897e97ab)))) (q (q (q (w 0x2f5e17882f311bd 0x130425f81d713b5 0x236c2ed858f03af 0x5e246dc5eb0a46) (w 0x5e626584cf03da 0x49a5ecc4a70e19 0x2b43074127825a 0x11944e24bdb814a)) (q (w 0x2f7633286e4938b 0xae01580210351 0x2a1236bc6d704d5 0x13c45ec4bdf8bde) (w 0x344588814897b3 0x19bc4df860d0c9a 0x9a40e685cc97c3 0x2f8e43b88eb0586))) (q (q (w 0x3f2373c4010dcd 0x74c015493f927e 0x2f9617d87828057 0x6b25f3c33b096d) (w 0x298a5f4c1530042 0x16c0814a638312 0x2fb61ea854e97d7 0x17a25f7c1f914b1)) (q (w 0x2fc617489419282 0x2fce36486e91681 0xdda1c7c38f0985 0xa5a5fac4e107a2) (w 0x1d6c53a4bf784b2 0x23e25fcc5ab0e92 0x118c58b48f9856a 0x2fee30e8728962f))))) (q (q (q (q (w 0x1592531c5a314c5 0x115a5fec3af074a 0xef45db4bff88ca 0x1b62cd806c976f) (w 0x2d4a1d4c5a30751 0x17ac44a4b538b36 0x2d0e2348b42912b 0x1d42489c3a51225)) (q (w 0x14042ec47518bea 0x138c2c484e68bb3 0x139e27d88da89c7 0x2de246dc3a51491) (w 0x167c1824a4988d2 0x11742318398860b 0x25ce251897296f3 0x1dde52587770f39))) (q (q (w 0x2702600cbc50841 0x79415080910076 0xa240ce826d04d2 0x199411d861d12e2) (w 0x9a2601c1710492 0x1874601819d038e 0x300e0b882490476 0x2d1c0f888d30339)) (q (w 0x18320f8cacd02e2 0xa2400c803b0122 0x218c437826d096e 0x92432e865b11d6) (w 0x660b8813f0946 0x92430e88b91805 0x16b420286ce9173 0x155c28f860d068a)))) (q (q (q (w 0x1cd400a8381075a 0x22e438e84b7096a 0x640cf819d006e 0x19bc31486b10e56) (w 0x128c0b884cf1726 0x2b3409f824903e2 0x16d420586ce8033 0xd143b586ce83e3)) (q (w 0x1b3459986a90b5e 0x100c3ac4345875a 0x16d40f886cf09b6 0x155c0e48019068a) (w 0x12dc25a8381075a 0x2b345c988b90e3a 0x133c0cf8037033a 0x1d220f8c4a302e2))) (q (q (w 0x51413643458d2a 0xcec51e841c8817 0x13c0cf451f8802 0x23b413845b582e6) (w 0x116c15a841f0d63 0x242a395c5db0bba 0xedc2f147358a0a 0x3fc4428b408eb3)) (q (w 0x22e6066806106ba 0x1304469c3b513c1 0x23b62918895097e 0xd7420480c10861) (w 0x2b3628282ae947b 0x2d1e1368ba7096d 0x6aa5c9c0b7121d 0x3345344ba78a02)))))) (q (q (q (q (q (w 0xa8415182849807 0x25be4b784cc980b 0x132a0f2c1e703ca 0x30262518c0786ba) (w 0x6b2605c0cd01fd 0x250a033c0670306 0xd742184c0d86c6 0xce428884b2981f)) (q (w 0x118420e4c118afe 0x273630789cd0732 0x22bc23489ef0839 0x18bc0574c1390ee) (w 0x7140a540af89b6 0x1eb409287788c5f 0x33c06880ae824b 0x7b42b14c15819a))) (q (q (w 0x218c3694c1783c6 0x158c0e485209833 0xb042e44c1b8aba 0x8560948214983b) (w 0xba412480e30625 0xa1401c80d481c7 0x1aec1b440d5850e 0x122446f4c1f8c1e)) (q (w 0x1a9c1894c21890a 0x92c4334c238ece 0x2ed61778bb490cf 0x309646f83390965) (w 0x5ea613c5eb1599 0x242a614c60d0cae 0x21fc14d490b8b3e 0x30b605589969857)))) (q (q (q (w 0x129c0c284f109c1 0x15462a88572985f 0x15ce0a4860d0c9d 0x2df2618c3e90ac5) (w 0x30ce18a831905be 0x30d61ec83590709 0x150c179894112e1 0xed43ac494182ea)) (q (w 0x1d6609f826c876b 0x6aa61bc51911bd 0x176a61cc1af0046 0x2ac3dc4c3b8b22) (w 0x296e52d84b2987b 0x30fe31686f308d5 0x9a413580170ae5 0x61c1ba84e48ae7))) (q (q (w 0x11d436641878b42 0x5fc4c44c4188f6 0x310e2cf82950532 0x250a05bc0b71535) (w 0x168c5e34c45866e 0x9240668286978f 0x31262d18c2e988f 0xda2021c04306ed)) (q (w 0x25c2625c6cd0d5a 0x5c43484c4d82e2 0x313e2d588828d23 0x14dc31a4c51911a) (w 0x17a42438a5c98a7 0x47e08f8100890f 0x3fa62ac0ab01fd 0x145c46f4c578c82))))) (q (q (q (q (w 0x316e2c08c0698b3 0x9a417881cf0031 0x21bc4758249189a 0x218c25a865b11f6) (w 0x66251813f0cba 0x2b4e14b8ad30531 0xe1262ec0190339 0x24a41344c5f86ba)) (q (w 0x318e02d81a098c3 0x1302632c50f0abd 0x160c5a04c67826e 0x27cc2604c698512) (w 0x10f4224837693e7 0xbbc090831698d7 0x31be06d829498db 0x51a2b6c56d072d))) (q (q (w 0x12d2638c4b50686 0x19c2639c1cb039e 0xc4a63ac2b7057a 0x4fc62e48b5916a) (w 0x119425e4c5d82e2 0x25ce19d897298ef 0x297e1b280d114bd 0x26fa63cc12d062d)) (q (w 0x11842e24c7b8c9a 0x162c21c4c7d8b5a 0x1634139458b81d2 0x320603081a298ff) (w 0xc6203ec2dd00f9 0x10045894c8384ce 0x15ca642c0ab0676 0x313413582870122)))) (q (q (q (w 0x268453a81770492 0x19942d582bf131a 0x1db443b87750c3a 0x9c2643c2e9189e) (w 0x1c5c0ca4c89826e 0x1d6c3b0876311f6 0xd7453641958946 0x2cbc62887129917)) (q (w 0x5c40668b14991b 0x157c1858882991f 0x21dc39d877114ea 0x143c39088fb0e4a) (w 0x2402185c5ab0a6e 0x27941c24c918156 0xb7463749e58966 0x324e09b81a298df))) (q (q (w 0x3256289851111bd 0x171464bc9b71369 0x326e1858a6c9933 0x29d24d5c9ab1331) (w 0x230c1894c239846 0xcec2104c9d989e 0x328653e89be993f 0x12ca651c0bf01f9)) (q (w 0x9a23c5c4b70f16 0x93c1424ca58496 0x2ac19d8900994f 0xcec23086489953) (w 0x4ec10881a28c93 0x5041a184b68277 0xe341d584989957 0x59c14b4cad87be))))))) (q (q (q (q (q (q (w 0x24e0498ae0995f 0x2b861e1853d0ac5 0x270a658c0610719 0x324a659c9bf02de) (w 0x11442e24c9380c2 0xaec2e34cb58b5a 0x32e646f8cb78b5e 0xc4a65dc51717ad)) (q (w 0x157265ec2c1042e 0x2f3a65fc5630392 0x1bdc2364bcf825a 0x330e2448cc18cda) (w 0x1262662c3ab1981 0xd46344cc788c6 0x229a634c0cd006e 0x172a664c17b049e))) (q (q (w 0x229c0bd45cb8786 0xbb4171866e9997 0x29c65388882999b 0x2cca667c4011825) (w 0x15e42664b3388ee 0x18a434b82c699a3 0x1a5e06889c2858f 0x35252fc17714bd)) (q (w 0x941a940d595be 0x334e19d8a4695bf 0x335602780cb01fd 0xda401b803d0341) (w 0x183c1b2843099af 0x2cd420e4cd995ca 0xd8c5a54b358682 0x21ac2008cd90732)))) (q (q (q (w 0x4a4032436391f6 0xe6431380649697 0x336e24283988c4f 0x1aec1cc864906d1) (w 0x146c2e343698c1e 0x68c0f1817c99bb 0x13c07f4cdf833e 0x338e01e819e99c3)) (q (w 0x339616985f5138d 0x682673c5af0b8d 0x5740064ce98436 0x33b617485e899d7) (w 0x18be0cf862f0341 0xf1c00a838112b9 0xeac59f843101fe 0xe06200841f0842))) (q (q (w 0x12242d58ccf0731 0x50c1384cef890a 0xdc5a54cf1857a 0x33761608cdc9697) (w 0x250a673c2b919cd 0xcca679c33d06b2 0x139267ac2d30bea 0xbec0e04cf7831a)) (q (w 0x33ee14c8cf985ee 0x178c568850d16e1 0x2d960088b6495a3 0x15725b8c65319bd) (w 0x9c21e0c3c10792 0xc021e4c139057a 0xc0e34d83018606 0x4fc124813910f9))))) (q (q (q (q (w 0x183c1b4869499bf 0x1abc1ac834699fb 0x11b437986f70c5a 0x19cc25243478756) (w 0x26fa357c35906ba 0x1b3237bc213041a 0x329267fc46908c2 0xbac4df4ca58576)) (q (w 0xd7c67942e185c2 0xdc6714cf3866e 0xe4019819e99c7 0x1082671cce30862) (w 0x3302680c41f198a 0x9c5e64bfd97fa 0x2b842288bfc979b 0x98e131874897fb))) (q (q (w 0xa1c0b885e50689 0x114423643458512 0xd7c029838888db 0x2cfe59f8cc28bcb) (w 0x2cfa661cbfd0839 0x22bc20f84210756 0x340e27584be967f 0x57a57ac0cf15e9)) (q (w 0x129c6814d058a5a 0x341e12787489a07 0x120a5c1cd0295 0x73c28e40058122) (w 0x341e2d78d069a13 0x19ba685c21b0ac9 0x4bc3bc4d0d85ca 0x22746074d0f8f6a)))) (q (q (q (w 0x1ef409887ac9a23 0x54429384c09a27 0x4c41964d1589fa 0xeb61d6855c9a2f) (w 0x34663f980ab0f31 0x173268dc03b02f1 0x15f413445cd857e 0x347e33886949a3b)) (q (w 0xc4a690c4f11771 0x348e1348573038a 0x349615b82bd0cdd 0x1de2693c0e10019) (w 0xd7c2184d298252 0x34b625184b69a57 0x34be3d480ab0ffd 0x2182698c1a50f25))) (q (q (w 0x34aa1b6c3f706da 0x143c25c43f781a2 0x34ce0aa8d2090c3 0x8a611482350381) (w 0x27da69ac1310f95 0x128c0bc4d3782aa 0x1605680049a73 0x250a69dc25b178d)) (q (w 0x14ec2b14d3d8686 0x35061298bc69a7f 0x13e45e385950e19 0x35160f4817a9a87) (w 0x20226a3c18517a5 0xb7408c4d359a6a 0xb4c10288e09a93 0x8a611481ae840b)))))) (q (q (q (q (q (w 0x2ada6a5c231112d 0x353616a82cd11a2 0x183a622c33d1889 0xe026a7c0a30152) (w 0x10826a8c4210676 0x14fc2f44d539a9e 0x1be037800c9aab 0xe326abc0330711)) (q (w 0x128c59a4d59874a 0x2ee26adc863115e 0x29646174bb982aa 0x34c2617c5a317b2) (w 0x9641144d5d84c2 0x6146a18bc70722 0x73413442298a0e 0x17a42ab83128a0f))) (q (q (w 0xafc2e38a05199a 0x2f643ec4d438b56 0x357e2188c0f06ae 0x157a6b0cb2d0625) (w 0x270c67f4d638a7e 0x108420e80a5015a 0x359e1e08c1e9acb 0x35a661c81650355)) (q (w 0x5226b5c6550d99 0x22a45564d6d8396 0x2fd42724d6f981e 0x29642704bf589ee) (w 0x35ce35f83889ae3 0x12da454c8a9181d 0x1eb26bac851158a 0x26c0064d7781c2)))) (q (q (q (w 0x25f26bcc4a90b32 0x257c0a987ad1582 0x35ee04f848b0b3e 0x94c4f58cfb1561) (w 0x257c0a9890e9afb 0x35ee6bd87b09aff 0x10825f2cbe50595 0x31c6457886318e2)) (q (w 0x1e526c0c47d0fa9 0x11246c04d838916 0x1f5c3ec8af10f9e 0xacc6c0c48b0802) (w 0xdda6c2c95f026e 0x138c2f68a230722 0x361427b82af035e 0x36026c2c42b082e))) (q (q (w 0x361401f81af09ee 0xa9c4a888e9153a 0xc24149830113e2 0x27ac13a82b30b3e) (w 0x35fc4af813704a6 0x255c6bc48e99af6 0x2ae414b817f030a 0x257c13a815311d2)) (q (w 0xace2cf82530566 0xae149802b0601 0x2b341bd856d0361 0x1edc3e1839f0a12) (w 0x16646b788c9115a 0x167c21584a90f7e 0x299a1bdc7c10176 0x15ac25087c30a6e))))) (q (q (q (q (w 0x6c4261850d040e 0x15b628084c5055e 0x1f0c16d8509120d 0x35bc46482a90f6e) (w 0x1f042b687bf06f6 0xc241298401082e 0x25443e282b50176 0xa5c0b3817f030a)) (q (w 0x54c010802d0056 0x2e4003891d1476 0x105c15980971726 0xae2cf82530856) (w 0x1342159c5f71599 0xb6e29b8c4f145e 0x1edc1ae82b30f86 0x1f0423e87bd0892))) (q (q (w 0xdee62284208567 0x1662159c2b30f89 0x53425480991542 0x24744fb8d370172) (w 0x35f444582b312a2 0xa6c16e81670306 0xac6a08ac7153e 0xae2cf8253082e)) (q (w 0x25c00380dd0171 0x9d44a889f08567 0xb2c67c87828953 0x167c129827513d6) (w 0x1e0e1298be48adb 0x15b404b82b3045a 0x8b62cf84170f6a 0x1e0c67d814d13ed)))) (q (q (q (w 0xac2cf822d0f6a 0x10c0d7402b84a6 0xf440e082350452 0x21fc386820114b2) (w 0x9642ca829509ee 0x29b2114c59f0536 0xac3d8422d8dba 0xace27b89b08057)) (q (w 0x29d22b6c1510c31 0xfdc6a746dd9122 0x22bc67789830842 0x1e0e20086890d1e) (w 0x1082445c54b09c1 0x1354440489192ca 0x2d02456c4010842 0xd0466048e995da))) (q (q (w 0x100468889b4920f 0x18fc4c1838092af 0x28be344868f115e 0x1722533c4f91781) (w 0x11f43de4aa1992e 0xe6452f860e95db 0x112c5764b9388f6 0x2f96628875a9783)) (q (w 0x1302628c47d1089 0x34462618c978cd6 0x1f62620c9c31881 0x8b42104d418916) (w 0x27b4407835d045b 0x35e62008803101a 0x1d1a2aac5550709 0x440574d7b8d4e)))))))))) (q (q (w 0x34438d89a30712 0x2bc437384b7019e 0xcec20084a306ba 0x1ade35b84b6815f) (w 0x203a6bfc3650c1d 0x204440688011936 0x3606401880d06ba 0xba4066870f0ecd)) (q (w 0x1e9c6c2c5ab14ea 0x361e42a8853103a 0x215c3d485ab17e5 0x16ac5a087aa97e7) (w 0x1c8439386c91306 0x2fce2518bf314da 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,210466129132569437224426446854),(5,116558434312327),(12,10957829906074121445417),(14,8412530502476195242009),(15,62871669684270893737582734),(21,824251646380515380),(29,1612345298024325127),(33,963883583378350217),(51,8560113501852780404871),(53,62870046267194771252543621),(54,1071984270166999137),(55,761192459464155270),(56,8523301078498788278405),(60,2810165),(62,100616454529047),(63,1153027619626934417),(66,1481731012152557588),(70,4612194984565821636688),(73,56494056015493838975226503056536420356),(74,130869245464505973024653331),(78,100067639189659),(87,2089338279361330552385824536952856),(91,1031423832416788613),(94,10330559504839942021139),(105,1724945734069534770),(106,51509329277412593564895366843241381892),(113,2398346975800010866710),(134,75564874335441879278280851),(135,65893467769502251583946894),(138,3579051186508106293273),(141,12101573059248096747537),(143,10330316306611169271816),(146,86871083065377),(147,711652310518341665),(157,10920927390935567114248),(165,10773389486384832880644),(176,900799097895395409),(181,1761364),(188,886453927976544622506294968326),(195,8560329705974398263431),(202,115154353777909426801123369),(204,609136625549358428175966994566),(205,118210385576000),(210,98961750958101),(218,1265547233580154912),(220,220455974060076),(235,71335183677961894706446504),(242,108210298300736012535848998),(245,1396146124410445839),(247,1441187618577842208),(248,59488956659663841706005026728650768388),(249,128452426897000134244352014),(258,9445872497404247711892),(261,77378632022259989718745104),(266,11806208974138261053457),(274,103366241173637),(276,8523359632990726832278),(278,279805582444976172770781593620),(281,4705937501351442408240739067936800),(283,106115355779217),(285,3547433),(305,124826092322162294972129317),(320,37783101291024319976439840),(330,104465886920854),(334,2892073),(338,126035017979635242799349786),(343,17181769911),(344,1108009767241474203),(345,17181761705),(354,2361457992901419450412),(355,4575080794195117850668),(356,116558836539476),(357,106115557138606),(365,4612194981814827728934),(368,1783461190794838047),(384,105015642783903),(385,1040432130780553366),(386,68915856092016416312770710),(387,74357498235999620187865238),(389,13245325257006199382081),(392,227057339318334),(398,126454441230433),(402,1031427681043259565),(418,8377645419075637493668444786466838),(419,2515266407878315379145049138307076),(424,8560320698775009263749),(433,68623484613248909801704885667422683140),(436,462804790268966318773661319349645105741828),(438,69823103940122639177228424),(445,6896242120141338596751410060214278),(448,6937425968304082457275573987360788),(451,18740379517029239962648584),(455,8560320698774204244132),(460,224306412503116),(468,1040432131183337631),(470,13577312605486631723077),(474,1153060606586691772),(477,77380587620352029118341288),(480,1657386792527716423),(484,11363487112520941248532),(494,1837530776884428881),(501,9076653868811560329348),(507,12617964804669790674951),(517,11363649242107861958661),(519,9224480046622218576019),(524,8892380105400846549144),(529,309521885785468468857410125844),(532,8560320698775009263765),(555,4612100396326377136148),(556,279803768023161506162335227924),(566,1567320846489067596),(567,2515249074903823188992562502352900),(579,945823066051900363057360371743),(586,9076870068535266394183),(594,222108194734179),(596,7084410011351044702356),(605,633901773896626827518304231602),(606,4612100396326712680473),(618,2793753),(621,213856219611140),(625,1071984270166769830),(627,9335137994716076212392),(643,11363685274753373192237),(655,30528771538038851413549064),(656,37480722248671019093557292),(674,1294433),(675,131957436063918),(680,596758434119235748101247860910),(682,99136086672519737605931076),(694,9335097462319832473769),(697,6247229764068414440926157362839558),(706,1927607717301207090),(709,9076766467048917483679),(713,15053002578593220976646),(730,10920936384940078211079),(733,9076816018191838306482),(741,180325209153604),(742,14020088505352482988085),(744,1396146123605008409),(747,1477234009393668164),(748,636377653200402804079133630633),(754,12101455965657785245703),(755,13134644785966536564809),(768,3481897),(769,2433305),(770,216055242866692),(771,10920936392636995239944),(772,3449113),(773,124824616366432827151122451),(774,222652312633348),(775,224851335888900),(776,1265559329550417942),(777,4612100385331260874784),(778,756683907134595081),(779,126033542186047456325828627),(780,9335097462319832473764),(781,1711498158918287452),(782,3547445),(783,1860016886029533206),(786,3252489),(787,1825610005947025941455487165841412),(788,213858904293420),(789,6653437517734143567478510691319833),(790,213861052039244),(791,732948758531360015135107252228),(793,3252503),(794,4612194985665198800944),(797,1445673074249859080),(799,3514649),(800,3547417),(801,3219739),(803,3318043),(804,12544348975607361216585),(806,3252517),(808,3350821),(810,3252519),(812,3350823),(815,26297272838392927807021076),(816,26297162157928486757777430),(818,3547447),(819,216060075294796),(820,216057927548972),(821,1067469673342738564),(822,220458121805900),(823,222105241501740),(824,224854020571180),(825,222657145061452),(826,167679415926828),(830,11363577184513824161817),(831,1067469673342738569),(834,14056905428455328612372),(835,2548009),(837,11363577185613537116185),(840,93695551328666361425813529),(841,218259904036963),(842,224307217989731),(843,14647106637931078631428),(844,436890946504802308),(845,1040435979809554582),(851,3547457),(852,3252549),(854,3252551),(855,30226798351064124178899015),(856,1535760461839237140),(857,12027664488512367419431),(859,30528992921485734199197732),(860,3318097),(864,3023177),(865,15975263202941212065817),(866,2941257),(868,1878068121400131634),(869,1896082519909613618),(870,217709342736460),(871,1945622115810689074),(872,77682782100701645718757512),(873,107605761626495690282967060),(875,762589200042650530362150666244),(878,13614260143428863828028),(879,37783433354950489835978772),(881,309519165702374335941162860564),(883,31133566489239492302766102),(885,3449175),(887,255041945254946268964603609110),(891,1783487578738401321),(893,192970331111500),(894,4612194980714644938793),(899,9076653868811292082326),(900,8560329705973257527462),(902,8560329705973257527465),(903,1950092727203282966),(904,8855301951524280041616),(906,27808430166941764950343700),(907,3449189),(908,3481957),(911,309519165776170312837313724457),(913,3449191),(914,3481959),(917,5192923331761277002917761473871892),(919,33853944789827131569438764),(921,1753185),(922,139104731668649),(923,1878047779361161236),(924,33854018585804027250196524),(928,3481969),(929,34156139337704901708029969),(932,1860053722890649650),(933,1914089222039158820),(934,106389641527147772022104089),(935,9445602263833748177041),(936,1139534413736370321),(937,1612345298024800335),(938,8412562074958963245224),(939,77380587534764394274947232),(940,11363649242107862130708),(942,1715933587817988144),(943,15385147566807594008612),(948,99136086609449551411879961),(949,3136320334185749331972),(955,900803498021822473),(959,10330424401798990340103),(960,1445673074249875476),(961,770036486577485803079491575833),(965,881501563282706316697627066372),(967,12544240884268098854917),(998,19647332181193240051105812),(1018,2793793),(1027,15200680126069894455316),(1061,141295566454848),(1068,2892057),(1069,1107989974220185750),(1070,114860497212369227316109380),(1071,37783101282031965672382500),(1072,13134644792563807584292),(1073,3416421),(1074,34156213174253781957345348),(1075,11363577188362718978073),(1076,11363577188362450542617),(1077,3383639),(1078,215426352508498191853126098952),(1079,3383607),(1080,2547993),(1081,18740379584583234373206036),(1082,25691961310803128658108438),(1083,3416445),(1084,14020088513050138124341),(1085,6715326459403781218327),(1086,51509613221243524374061317447175159812),(1087,1071984270166614182),(1088,10330568524683647590420),(1089,1720442135448969278),(1090,2810137),(1091,1396149973036736534),(1092,1531274456680013844),(1093,74357830281905344559308966),(1094,3383679),(1095,3137917),(1096,25692699239097478362071048),(1097,37783433377478385121067088),(1098,139104396026076),(1099,106115691282591),(1100,1612349146651205702),(1101,6443040792),(1102,2810197),(1103,1265540635704983572),(1104,1400667318371532822),(1105,1544781406935744532),(1106,3121461),(1107,162181857787948),(1108,13245226163519336554518),(1109,2548021),(1110,26297272829385728552280084),(1111,3416405),(1112,1049444273005002792),(1113,3514721),(1114,1391648023146627120),(1115,1878030185027371028),(1116,255041945254959775914255392788),(1117,3449173),(1118,25692699239112873404039188),(1119,29319845709414273399390228),(1120,210015110414398),(1121,3137857),(1122,33853944789819433645621292),(1123,4501500985682430394400),(1124,4612194981816908087334),(1125,2629943),(1126,1744982),(1127,837769048171552933),(1128,106115355779241),(1129,995412079304810661),(1130,9445872513900143747292),(1131,3137905),(1132,3023207),(1133,14021128846212858519629),(1134,824254949814952086),(1135,3320765255823988736044),(1136,9445872513898734166197),(1137,1153060609605738557),(1138,9445872497403912134830),(1139,103366375415956),(1140,255045269985471697525504524313),(1141,3416373),(1142,76473450466229846103720136),(1143,25692699239113973116993556),(1144,2924885),(1145,30528992889958886600376340),(1146,8781695141206178586793),(1147,3514709),(1148,1153060607592603709),(1149,3383655),(1150,2941285),(1151,1139531666702352538),(1152,15384967400829514850324),(1153,77380587377136758183690390),(1154,1040442026653720711),(1155,307039658661913323962951647301),(1156,1153060609405452476),(1157,139104396050615),(1158,968374537145335958),(1159,100615582834820),(1160,118210922446920),(1161,4612235513113841639501),(1162,1540278906014556182),(1163,2398346975800010735636),(1164,208915598639164),(1165,1396151622304153638),(1166,103366375415941),(1167,139104731594945),(1168,1040432131183132807),(1169,4612172457770383466516),(1170,3121473),(1171,4612100385331395133472),(1172,2531625),(1173,1337586683192983560),(1174,881507003707162507061395488790),(1175,2398324455052759318560),(1176,1400688211777126460),(1177,1387154318989631508),(1178,138555311210671),(1179,33854018585810625662386222),(1180,3137879),(1181,3449161),(1182,29319845686892427106353184),(1183,19647332235236435579551764),(1184,549495783079452719),(1185,3320765255821304053764),(1186,76171182117838041390874820),(1187,76171182140357687318487176),(1188,636377653311096785368459419817),(1189,105559626096665),(1190,3449129),(1191,12101573072442572177416),(1192,139100905971886),(1193,8523296573793340145704),(1194,37783433305410893599178784),(1195,31133566511758590756855830),(1196,623994323909329235074650570885),(1197,1387141674270367780),(1198,30226466255621554296102916),(1199,100617461989524),(1200,2793801),(1201,114861087508179586625601596),(1202,1535741218305245192),(1203,794708),(1204,108312969494662),(1205,10330505466592283009046),(1206,1044961020786016365),(1207,108210298332287599078989862),(1208,1396149973036736550),(1209,107598198429891477224464425),(1210,2695479),(1211,1544796801508089926),(1212,1603340847750471748),(1213,1603411766250586180),(1214,9076622342513382047892),(1215,9224412492627606724791),(1216,17248952384),(1217,3514711),(1218,1535786853340037188),(1219,89464680070542517336350758),(1220,100617327853740),(1221,1711436585461653596),(1222,1396151622304178214),(1223,9335160511064878760114),(1224,8412616123095850721344),(1225,8855464076159572877366),(1226,19647332235247982129479712),(1227,19647332235247982129446932),(1228,12987016787981905764384),(1229,131404995559591),(1230,37783433354935644885319712),(1231,10330415389651463372805),(1232,14020088513050473668653),(1233,3514697),(1234,1337609226201628680),(1235,10920927384338228887560),(1236,7748821399743472795646815998820412),(1237,279803768724151286813908172808),(1238,12101424440460527869977),(1239,34156213124709237045723168),(1240,17181769959),(1241,3481929),(1242,12544240884268099321929),(1243,3121493),(1244,4706086072895540145821421006397460),(1245,114860497212360430753120276),(1246,11400650838089163833364),(1247,217707194990636),(1248,2140029502323630850052),(1249,218254266122244),(1250,15385147560759206117436),(1251,77380587534779238151790760),(1252,109961766772808),(1253,1333157301674344456),(1254,462804790228361884578406481622531705978884),(1255,9445818464107210014801),(1256,1481701871268839432),(1257,8855464086055177527368),(1258,14362591329),(1259,8412530547011919970436),(1260,14508622639543973983731720),(1261,887308094182588581),(1262,12101392913613734617113),(1263,2531609),(1264,954875284611965093),(1265,8412616116498780954676),(1266,32644723813294625893433412),(1267,8892375604550803300525),(1268,117659019255848),(1269,99517749108884),(1270,8412616117598292582454),(1271,14020088513049064480837),(1272,9298023809293577765012),(1273,71335183677961894102401192),(1274,1531305793096949828),(1275,103366375415972),(1276,2810153),(1277,116556621946973),(1278,102770058244436240212721684),(1279,14020088513050473963612),(1280,2924841),(1281,1253462),(1282,14020088513050473570349),(1283,15790975944126590918748),(1284,4169450589554852831249),(1285,138551351550127),(1286,584377824689863854081204355269),(1287,1400652473018236948),(1288,8560320698774472663204),(1289,309517654545131344502293340220),(1290,1661854653530554376),(1291,19647258394216945212899348),(1292,17181843687),(1293,27808430103891370167156756),(1294,27808430103891370167140360),(1295,37783433282889047305846804),(1296,22064667280066536146149396),(1297,8523404684932469547160),(1298,10920801280799883444249),(1299,15237506057473788264470),(1300,1062977070912282788),(1301,954846694020915332),(1302,1153060604975915181),(1303,93997672215712058747043860),(1304,30829748465705265861550086),(1305,135256105353441),(1306,16175128801),(1307,105565935476894),(1308,127008962560166),(1309,963857191877664901),(1310,12618036865012607426579),(1311,1607853794636169276),(1312,309521886228262385869476298788),(1313,107606942186582415551791124),(1314,118209782145156),(1315,126037453485803870320500804),(1316,14021056788617746849869),(1317,900799093062967305),(1318,1026924081684324520),(1319,841868142865338988141386137620),(1320,33249260460539738727956502),(1321,841868142126996347231526092820),(1322,1107994922022486151),(1323,103366240018453),(1324,131957435981998),(1325,32644723813290777401393160),(1326,4095641104608263618604),(1327,13209409044479287418887),(1328,1544774809060671496),(1329,8781695141208258961583),(1330,9445602264932722991264),(1331,8523301078498653831303),(1332,31133234447846165530722324),(1333,1607847196761096240),(1334,1612350795918647366),(1335,1657386792527913008),(1336,115465624150921100168577086),(1337,9445818439364976574623),(1338,14020088513050473963580),(1339,107598382897330015296585737),(1340,140753999110373),(1341,1153027620096696465),(1342,1787959290313760772),(1343,9445872513900143747260),(1344,1080990368634101844),(1345,8855401035659521876039),(1346,9445872482560035258516),(1347,124807187701924),(1348,12101573059248096681992),(1349,124806717800596),(1350,1153027618216861757),(1351,1085473625753428145),(1352,129757876101316),(1353,127008962543725),(1354,255041945254959779763485720598),(1355,13208364209365737611302),(1356,125354929586273),(1357,1031423832416747653),(1358,1108016912255041711),(1359,1107986125795221654),(1360,309521885785499995704404811836),(1361,1612349146651205670),(1362,1040435979809603759),(1363,1040435979809628310),(1364,25692699261640218597556232),(1365,9445602261084432236694),(1366,13208332683068834390054),(1367,8855301943827497287845),(1368,9076662876011016405140),(1369,34155954825250710810312726),(1370,8855337954475728314409),(1371,9445746381770133438623),(1372,104465887043719),(1373,139101174472878),(1374,869295344537821334),(1375,37783101282028116576272420),(1376,100615985488004),(1377,9445818439364506919072),(1378,9298185943824139460677),(1379,104465887043734),(1380,13208377720165559099433),(1381,1040457421293019271),(1382,140753663090857),(1383,139104731668709),(1384,7221171720672784290419942993207364),(1385,74357424264358147099312296),(1386,130857387728993),(1387,1945617166800248880),(1388,140753999028453),(1389,11806425149670160670752),(1390,3023129),(1391,954875284611965065),(1392,202317723459632),(1393,17181761765),(1394,1842020078028251140),(1395,123622995615113317506555912),(1396,13134644792563942072388),(1397,1950076232515371016),(1398,1835095),(1399,1724940787072729168),(1400,31133566480230643780583444),(1401,9076667379610442522774),(1402,1396163717401862163),(1403,1396149973036507155),(1404,9076766464300138512543),(1405,968380035039142047),(1406,15089819475306847854613),(1407,1153027620231151649),(1408,1396161518378606614),(1409,7121298999747663880337),(1410,3099287203109908037636),(1411,13208332681418425950249),(1412,7121303503347090104497),(1413,197370525368382),(1414,1720545485649223727),(1415,99135643833552435346219033),(1416,11437229051169969717255),(1417,32644723813297375276466196),(1418,34155954825252360077754390),(1419,12987016787981436035104),(1420,119996218156261733401092121),(1421,119997324825803115358003204),(1422,3137817),(1423,12544240884268099248148),(1424,1153027620096835617),(1425,12987070831176964505632),(1426,1711436585461653564),(1427,114857251049340192068108348),(1428,1787975782988161030),(1429,1711436584052031547),(1430,210014908588079),(1431,1603340847884836900),(1432,1603340847750348851),(1433,37480832969671706287898668),(1434,107606942186589563183054925),(1435,114859759342597481028755488),(1436,33852284393686771224117264),(1437,13134568224769045602309),(1438,8781695141208057897161),(1439,126035091919748770120220692),(1440,12617964804669589348377),(1441,1878069770868924493),(1442,1711436584052072507),(1443,30528992813381748808515604),(1444,10330559509787811454981),(1445,5354734420190529641733038620614660),(1446,106115557138556),(1447,1139516820879220884),(1448,1396170314471628822),(1449,1126026915805282482),(1450,1603340847884836932),(1451,1139516820879220900),(1452,1387141674270367764),(1453,881490688558824548731148017732),(1454,1441220604597854240),(1455,1396151622304178198),(1456,4612100385331193577503),(1457,1391629878721429524),(1458,1333088032240345093),(1459,10920927381589449711621),(1460,1400676115538296870),(1461,1265537886321950728),(1462,1265537886321934344),(1463,14508622630536774728974344),(1464,970634455073768626038872539142),(1465,114852565098902885035974693),(1466,11806208967541325561887),(1467,210014103388219),(1468,1837521980522930254),(1469,33853944789827131770781740),(1470,1819489987478298665),(1471,74357830281905344559374511),(1472,2941239),(1473,19647332181198188725927944),(1474,208919893876828),(1475,26575904844),(1476,1265555480655724552),(1477,12101519016052702380037),(1478,10330613566177009647636),(1479,1139548159443738805),(1480,25692699239116721896177684),(1481,59489889650504402048450135514624966660),(1482,9335137992517052792977),(1483,1855529781224308756),(1484,1265534037829910536),(1485,12392891765746731415928840),(1486,1477288984572379144),(1487,29319439849515605435990060),(1488,1616826354777866278),(1489,27179884620),(1490,3579010654109580845060),(1491,1031421083033845924),(1492,36875853429412795251048468),(1493,12654849277920501211156),(1494,19647332235249081641074710),(1495,15385134050509878386741),(1496,1950087779065298964),(1497,9335137996365948010660),(1498,1441187618913247257),(1499,138554573168781),(1500,8560329707622390735017),(1501,11437373174605322559513),(1502,1135039063399170237),(1503,13577312605486631624745),(1504,1253463),(1505,8560329682331811217544),(1506,126035018141776923609833493),(1507,1040432131183288470),(1508,139104731668711),(1509,14647174191377277050886),(1510,98967322140813),(1511,96718677692073663508422681),(1512,131957436039345),(1513,1040435979809603750),(1514,7261914757906635710466344683380773),(1515,3320765255824324354092),(1516,1040457421293019305),(1517,1842018980395655174),(1518,2793783),(1519,1139516820744831124),(1520,421966752096624259329823143097241952206852),(1521,15385147558008279416877),(1522,1715940185089040446),(1523,13134536697925339783204),(1524,8560104494653659848837),(1525,10330361346455935025169),(1526,131957435777167),(1527,131957435982001),(1528,1400686561704026167),(1529,41875550021894631906616511151307415602),(1530,609136323133382041684688552070),(1531,1107989974488637606),(1532,37783101282035264005832754),(1533,2941237),(1534,13577362146732874113072),(1535,4612122914324513988628),(1536,8458606640825314068308624958464037),(1537,255043456596755788029891911700),(1538,1396149423549374502),(1539,13208364209366475923529),(1540,13208364209366677250121),(1541,10330568524683177787400),(1542,255042852133805447216663412740),(1543,12618036865013211799574),(1544,13134590742770001485897),(1545,15385147574503101579341),(1546,3209981195393813356548),(1547,1657386790648406055),(1548,126041880375618785197236244),(1549,7464233777429770628539699872514124),(1550,14020088513049064382509),(1551,30830486416546749686530052),(1552,391854952915779628),(1553,309521886228262374873621823536),(1554,59152836562759460663617828604738912300),(1555,139104395649193),(1556,30829305680793252013326340),(1557,74357719601440899416244374),(1558,210469454010749894714980565017),(1559,8855477612800871088297),(1560,13577312605487772540976),(1561,122113313990051685577596960),(1562,12101501009351378804804),(1563,309517956776577237110430744620),(1564,1044931881915957381),(1565,1153060608667254963),(1566,116551789518869),(1567,3542193746401240399948),(1568,3579060205249884110852),(1569,855784546058444950),(1570,27203967239142594794635270),(1571,11437373172956055117849),(1572,1071983720276615337),(1573,30830929165428868883472390),(1574,11437445230550093045801),(1575,1720443784716410942),(1576,125359358771287),(1577,4612194981816908103728),(1578,10330559516384411435016),(1579,1950072384023330824),(1580,309519165997544756920166334510),(1581,13208364209365737611315),(1582,3800484172986658979881),(1583,12101528030949210136644),(1584,1337602078235050020),(1585,10920688686960707051537),(1586,13577366650333441073200),(1587,1062977070778040357),(1588,103374594950219900188172295),(1589,123708884181126),(1590,1441187618107940889),(1591,824250001945468991),(1592,567639507036721837190404783130427475165204),(1593,1603336999258267693),(1594,1842007985816510510),(1595,4612122914324849532953),(1596,11806353092076257017881),(1597,161082346160172),(1598,1711436585126027349),(1599,135802303979684),(1600,10920801280799883427865),(1601,96716463884617087231197205),(1602,267425577478541107113669074969),(1603,4612194981814492127285),(1604,1387199398966370324),(1605,13208377720165559361609),(1606,37783101313563211451580452),(1607,279805581928467333758104969241),(1608,15384967400829514850329),(1609,10921215625709966663705),(1610,34156176249234388490338350),(1611,574473397570472579475550011524),(1612,309521886043794948981476966473),(1613,4612194981816908169281),(1614,37783101291024319976538160),(1615,12544240880419607224340),(1616,17531453733450004876681220),(1617,10330424396850718212115),(1618,1387177408666705956),(1619,1396149973305188390),(1620,126034243319974085320417305),(1621,13134536697925339521029),(1622,106397573627091220791820296),(1623,1107989974220161063),(1624,12101424440460393652249),(1625,143617668984422448746939432964),(1626,208915598770267),(1627,1711436585125765173),(1628,7707625167041774001019491640000556),(1629,309519165997544756920166375479),(1630,11806479219254303899693),(1631,1657386792661942317),(1632,4575224926977527496780),(1633,7464768570851398579205981627514928),(1634,4575224926977527496773),(1635,12986944723789992796192),(1636,252556392626012362523747344390),(1637,30829748429675369062522886),(1638,222105711403052),(1639,15385147574503235821645),(1640,1612356293946564646),(1641,126037453485803870320500809),(1642,10330568516986596392967),(1643,807226369888206533188024401961),(1644,1012738319093439253095324467204),(1645,224306211176524),(1646,14020088513049668362285),(1647,6287690594801260494776427457069060),(1648,10330361342607443001351),(1649,103374078441400680801665031),(1650,76472970819353782246613160),(1651,1711436585125814331),(1652,10920981434130827100168),(1653,1031423831544316038),(1654,1720442135247331383),(1655,1878225353374883925),(1656,11363649248705133256724),(1657,27204041057644087159070738),(1658,9335065917328211706016),(1659,74357498236005667501957255),(1660,106115691372716),(1661,9076667379610442629270),(1662,462804790268961367013504177828545509244932),(1663,1783494178157273166),(1664,841836706956646873289265365012),(1665,1085497268072390852),(1666,76473302878739515617616004),(1667,15237573608719084118071),(1668,13429734148748914294845),(1669,13577312604387119996969),(1670,14905261980171605827628),(1671,88521356869648),(1672,70126147164364328548991108),(1673,106113677393950),(1674,1085493419445690537),(1675,9445746381771073093791),(1676,6715425574331791884309),(1677,886453927976544622506294968343),(1678,1387176309222187044),(1679,3763586205429203845164),(1680,1040457421158686884),(1681,435612606965040863805064487948814198652934),(1682,1819489987679658030),(1683,824246153117745284),(1684,79169199546393),(1685,12617964804669790404615),(1686,1603338098971279396),(1687,8855247886883912065045),(1688,98966247743509),(1689,1040457421158785193),(1690,7121262956101197283358),(1691,1031427681043259561),(1692,886453927976558133305177079814),(1693,1040432130579153043),(1694,250091091902885959773685170182),(1695,13577312601638340788271),(1696,126454441230423),(1697,1000371018179327175831755169845),(1698,10847144917140509089798),(1699,1040435979809603753),(1700,720663361621180479),(1701,869299743322611871),(1702,77380587521253595929714847),(1703,1842018978516606982),(1704,56831393532343114407287293854401871892),(1705,123625209224417008475643910),(1706,1720442135448633391),(1707,12101392913613734469639),(1708,12101482989454908489736),(1709,15385048483766427336781),(1710,83568588398613),(1711,56829141944741527123055719987915505686),(1712,115464222238879153125818415),(1713,1657386792527462447),(1714,841837008782237374678699515910),(1715,7464206541237453801638947182395396),(1716,70126110063690805182537894),(1717,162184005533772),(1718,10773348932546904498180),(1719,31133566489237843035340822),(1720,609139043437913678974176051366),(1721,1873537581858717704),(1722,881489478710442563079510859812),(1723,100615448584222),(1724,39881505392317426991495610716043788308),(1725,3023169),(1726,1107986125795016852),(1727,15089900570889553068036),(1728,5111761500859692119628511061925942),(1729,86871619854360),(1730,2535581005433924270440710555451417),(1731,343044507361609142405183238094800361545778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd745418bf9105d 0x91c6c384a317e6 0x10ac13d8277056a 0x1c6459882869507) (w 0x33421086e10f06 0x1e9c19d850f05d2 0x20ac42a8853103a 0x29b43d44b318802)) (q (w 0x1b6c43588fb1682 0x100419d835d0842 0x33bc3288c7094db 0x17a431a876d042e) (w 0x274c2d5853705d2 0x29b4417882d1026 0x27c598cb310946 0x17dc2fd8d811506))) (q (q (w 0x122c3e74bf98802 0x35045f9835d18e3 0x2a0c16888d1156e 0x9dc12382550f66) (w 0x2cc2541c40104f6 0x26cc5444b318802 0x1e345f9c6e100ba 0x350419d807f0842)) (q (w 0x100441588530f4e 0x360453687b69b03 0x2a0c04f8d791662 0x64c5fc85a70a0a) (w 0x2a0e3df8bc10056 0xba40668783050d 0x1e0e42b881f0f52 0x6cc174817b0519)))) (q (q (q (w 0x353c0a38c150f36 0x10843288659002e 0x122445d83f70732 0x11a4230866510d6) (w 0x2a843b3875b0ec2 0x10042d58abf14ea 0x356423740178676 0x2a41ac848501f2)) (q (w 0x10841fb8b41062a 0x26cc4c1869d136a 0x1a34347886f115e 0x33417482870d12) (w 0x1e0c00b87ab1096 0x204a00bc4010676 0x1e74417882d1b0a 0x9dc15a8247002e))) (q (q (w 0x59c0d6401784f6 0x33407f828b009a 0x207c3d4828d85d2 0xe22598c6410cca) (w 0x17a40098535092a 0x72c2508bd7028e 0x12cc23484610c9a 0x21844ff8cff14ea)) (q (w 0x125619d85ab0a1e 0x12543d5828d1095 0x1c643b28b310912 0x1994320888d1366) (w 0x1b9436d86e111ee 0x64c200833b0842 0x1edc27b89b11782 0x64c3d98017013e))))) (q (q (q (q (w 0x131c2488bc10056 0x13dc4d885fb146a 0x28ca00bc7bf1506 0x11f4404428d8a0a) (w 0x28ce23e8826892b 0x10ac20b8017089d 0x14d44e740179782 0x273e1ae8c09070a)) (q (w 0x166c4b1850d0f82 0x2d02541c33b056a 0x1eac42a8b3186ba 0x1c643b28a831022) (w 0x23dc43588fb1366 0xcec21086db0dc2 0x17dc3db859b0802 0x9dc04f8c7f0a0a))) (q (q (w 0x29b44294a838b1a 0x1c644b189930a1e 0x108447b87650dc2 0x21525fcc4010676) (w 0x1edc5fc881114da 0x166c5e0802b1506 0x9dc04f8c7f056a 0x211a541c0170b1a)) (q (w 0x125423e87a31662 0xcec21086db10d6 0x2a0c519859b0802 0x163413b809f0f7e) (w 0x5e5e0802b002e 0x10846a780cb1a55 0x21ac24488f70732 0x11a423087130e36)))) (q (q (q (w 0x264c407885f0972 0xcec20088110f32 0x2be05787a6892b 0x23dc1fb8d530731) (w 0x11a4230886b0912 0x218442f87130e36 0x2bc06686e710a6 0x358a541c33b0802)) (q (w 0x223439e8b31965a 0x1c4c43184691842 0x218442f82b90582 0x1ea43cd850f157e) (w 0x270a5fcc5ab0676 0x1c4c67f886b07ee 0x160425b86b70912 0x28c19d84010f06))) (q (q (w 0xe62695cbf90152 0x21ac24483f71a9e 0x217c389846908c2 0xcec2008d2b10c2) (w 0x21843c14bf997f2 0x23cc37085810e32 0x26c42fd8bf90842 0x2f042008a8309ee)) (q (w 0x305c0bd47838676 0x218c332873d0516 0x14441f084b90e3a 0xd6424286570732) (w 0xfdc5a08d4f0c1a 0x334373833b0802 0x35d2541c0a90146 0x199443182870b02)))))) (q (q (q (q (q (w 0x1c3a5fcc6f10dd2 0x23cc372870f8b02 0xba45fc8a830842 0x215427b89b11096) (w 0x1eac42b80cd0dce 0x100419d84950f06 0x4dc5e0802b0326 0x17a224ac491002e)) (q (w 0x22343a484cd04fe 0x14dc597871311f6 0xf460f47838946 0x21ac1458b411097) (w 0x33438e87130cca 0x2fe634482869507 0x12d420d85810ebe 0x28c0548a8310c2))) (q (q (w 0x2d0220dc0cd0802 0x260c07e80ff1696 0x24b23afc0cd0c7e 0xd0c3af868f0e36) (w 0x1b7c67f86250dc6 0x204c17484890836 0x20ac27b89b10bf6 0x64c20085ab0f06)) (q (w 0x20bc41689d3019a 0xac24a88030f3a 0x106e00b81371782 0x125660789391105) (w 0x252312cc570de1 0x106c3df40958216 0x11841b1441b851a 0x244054871308d2)))) (q (q (q (w 0x1b9c57884b70d6e 0x10043cc880d0946 0x1b9c3e040918676 0x4dc04880af019a) (w 0x33437340918b36 0x24440887ab10aa 0xac3db859b026e 0x1efc20d80171782)) (q (w 0x2f0420b842b089e 0x24615987c0802f 0x2f043c940af8bda 0x143461d827686c7) (w 0x218c21084b3013e 0x1ba409b845b115e 0x3345a086e712ae 0x2bc251835d06c6))) (q (q (w 0x113c19d84010bda 0xac21584170f66 0x1efc3db80171782 0x1b4433f84c0802f) (w 0x14042538bb90566 0xa3429840af82aa 0x13042c681dd076e 0x2a2c13b827b0986)) (q (w 0x19aa20dc1550a02 0x19ae26184c1005a 0xba43928771189d 0x1ea429b879b180e) (w 0x19fe3cc87ab0f4e 0x59c0d6804d01fd 0x1bb43208725099e 0x1ecc0668b410de2))))) (q (q (q (q (w 0x100433f87c106ba 0x2e9a33fc09f02aa 0xa2c64e8167040e 0x20bc17480cd145e) (w 0x20b440988030f3a 0xad42fd867f1056 0x1284543828d0b4e 0x106c04f866b0b12)) (q (w 0x2bc0aa85010956 0x19ac13b40af882e 0x2ba146c5890b1a 0xa342d3844f0bda) (w 0x105c00b850102aa 0x11245e0802b0856 0x93c0698b76802f 0x1a4533402b8b66))) (q (q (w 0x9ec12a88ce80d3 0x5c57640af84ea 0x34e2328714802f 0x31621cac3950da1) (w 0x1124576441b8a2a 0x1ade23287c48cff 0x107200bc0170f61 0x15e450346d1930a)) (q (w 0x143c20e86d111ee 0x1d7e6bd83168dc7 0x25923c1cb5b0839 0x17a2467c4210026) (w 0x22741fb41ed83da 0x171244ec401136a 0x1b4447b85790eca 0x107628c8341083a)))) (q (q (q (w 0x24b61fb835f14c1 0x353c1cc835910d9 0x40249cc401125a 0xd4c4a249859712) (w 0x29864d9838a940f 0x299e566844b1091 0x299c541c44b1011 0x2ec54f89509517)) (q (w 0x2d6e284844e9697 0x19943928c5b050d 0x2e2660786f10dda 0x1774196852d112d) (w 0x1ba44578c00974f 0xcec2008c0f0dce 0x99425b46e78946 0x22bc43186c90842))) (q (q (w 0x4dc5ed8af084cb 0x1d4c0b381ad0732 0xe14556803b009a 0x99435f87210712) (w 0x100425186e706ba 0x3201dc33b002e 0xfdc6b244b79872 0x1a3c24488af1306)) (q (w 0x92417482870d12 0x2ee60a288ee8ea7 0x33fc1cc89c317b6 0x344244846108d2) (w 0xdc6254c01819e 0x1ba407f84310912 0x1d4a62bc4010c72 0x100460047538802))))))) (q (q (q (q (q (q (w 0xbb46b04c018676 0x9c467881450dae 0x1a7c3b686e50c3a 0x33f236bc4211202) (w 0x12cc1e0835f014a 0x1c5c3a084310842 0x1d843b1886b1176 0x29d437381450eb6)) (q (w 0x284c234833b1482 0xda262cc4010a1e 0x303c21883c106be 0x218c43588f70e7a) (w 0x29405687130e36 0x31642bc8b130966 0x100419d8a1308d2 0x2b46b343698a1e))) (q (q (w 0x10c4251803d014a 0x1d243a0828904d6 0x1d8c332861d10d6 0x100453a87670eb6) (w 0x358a3a4c2490a1e 0x92c6108c59841e 0x108c6788c5b84d6 0x33c602880fe8847)) (q (w 0x32a436b86390196 0x20b267ec4010676 0x16ac67e8d2b8892 0x1ea42fb8017057e) (w 0x5c2fb82611a5e 0x141af8d569aa7 0xcec1b48aa11802 0x2ac3b0893b0802)))) (q (q (q (w 0x355e15f8a750916 0x246c64380d11851 0x2ac6ab889a9ab3 0x18743a08423002e) (w 0x100453a87670ec6 0x358600b850f057e 0x112c6a98d638b56 0x22ac6234d538922)) (q (w 0x22ae40782e910d2 0x35643a44d678f52 0x2b468c8d570492 0x19941308193014a) (w 0x1d8c3a08c590ece 0x5c15f85ab14ea 0x18743a084230a1e 0x16ac53a87670ec6))) (q (q (w 0x143c00b82bf0802 0x354e6a987c48847 0x1b6a114c1850451 0x98e21088f304c6) (w 0x21e26abcae50731 0xb8c24488770836 0x303c24a86e905da 0x187443344958b56)) (q (w 0x70c107877511be 0xc0464e8c4f0912 0x118423482bf05ba 0x28bc6234d59897a) (w 0x354c3df4d75819a 0x21e419a896c9aa7 0x25b615f88771922 0x1bc4374861d1912))))) (q (q (q (q (w 0x1a4a644c0ab057e 0x1b244c186cd181e 0x1a3c19b8489090a 0x100414387530d12) (w 0x1d4e17485ab0492 0x348e353861d1a45 0x359448c84611889 0x122469186e50ece)) (q (w 0xba43a980d1019e 0x1d4e12482bf0802 0x9ac2528a5f17b5 0x333c39289830ce6) (w 0x12144758cef0d92 0x1a24346868f0912 0x10042d582e9050e 0xe0252fc249057e))) (q (q (w 0x1a0c435863f11ee 0x33be43483818cf6 0x129c6b2c18517e9 0x121424a4d798b3e) (w 0x39c6bc8d7b8f4e 0x10ac3d4889b0f2a 0x2ea26c0c0bb0916 0x34007860f049a)) (q (w 0x1abc07080e70732 0x10c46af835906be 0x16ac15f84ab1912 0x2ac20080bb0916) (w 0x1abe25e846108d2 0x59c1cc8d7f14a1 0x91c12682970912 0x14dc6ac838104d6)))) (q (q (q (w 0x346bc800f1056 0x20b43e780e101ce 0x1404255842b0d5e 0x100405d848b057e) (w 0x118423480ab0b3e 0x112c6c08017097a 0x1abe24880170802 0x5c3578a5f0f65)) (q (w 0x21e2357c0bb0956 0xcd42868421136e 0x3fa4dbc4c30982 0x4c4808ba98c72) (w 0x25745d54d5f8036 0x12241cc8d5f19b2 0x4dc4db84a7101a 0x11841358271049a))) (q (q (w 0x346425e838108d2 0x1124357495d8f32 0x1ea41148d7a8d5f 0x357c4a14bab8856) (w 0x9c41ac835f049a 0x11a4230843104d6 0x2ac25e8c890702 0x140425584011756)) (q (w 0x2eae2d58017057e 0x20ac1238d590531 0x23741c08c2f04d6 0x20b444d87cf0156) (w 0xafc255848b1756 0x350a46ec59f002e 0x21dc66787710ce6 0x1ca439087250d4e)))))) (q (q (q (q (q (w 0x122c002803909a2 0x14dc1ae8489090a 0x2ac69782290f4e 0x9f400b82610856) (w 0x31141c64bab8b56 0xc54244855901ee 0xa6416e85e90626 0x1a7c35f876d0b2a)) (q (w 0x16ac200896d136e 0x30415f845708c2 0xc04621496d8196 0x14043e1896d02a2) (w 0xc42644c0170b3e 0x9c4621867b05ba 0x1f6409b81510a6e 0x32243ed822912da))) (q (q (w 0x10ac5d587930916 0x167c00b82bf0a02 0x112c46e87b70b56 0x17dc2488449093a) (w 0x4dc25389b68623 0xe0424a8271101a 0x16ac15f84ab0802 0x35ca24ac4bd08c2)) (q (w 0x31144e18c9100ae 0xafc1ae848919fe 0xdea46ec4bd08c2 0x9c4341848911ee) (w 0x203425389b7026e 0x125406080cb11ba 0x1e6468c84bd08c2 0x9840c984010ea6)))) (q (q (q (w 0x16ac00b82bf0956 0x100452f895c86f7 0x16ac15f84ab04c2 0x2f6c34a86ce892b) (w 0xba464380d11a46 0x10040528d190492 0x1b3e2d582bf04c2 0x1d9c3ba869f1351)) (q (w 0x33c1358d2311d6 0xafc12482e901a2 0x1b3c3d988dd8b56 0x112c6b3837b092a) (w 0xafc28084ab0326 0x334677437b802e 0x1abc188837a892b 0xc463e285f71aa6))) (q (q (w 0x2f6c35f8c350731 0x2a8444e89c50b5a 0x1004232841d0676 0x9a425885cc8d5f) (w 0xafc4758877138a 0x2e4a2e6c24908ca 0x227605680a508ea 0x10c414483c71095)) (q (w 0x122c3ea484b8802 0x13dc284882a92bb 0x26a6124884a92db 0x1b2413484ad0b8d) (w 0x2a82256c8eb10ee 0x1d441389b79802 0xa1c1038167035e 0x1a7c34483131236))))) (q (q (q (q (w 0x9242d582e9095a 0xafc2008809108a 0xc461888aec80eb 0x2cba585cb0b1545) (w 0x29540064b93826e 0x24b401a86609757 0x10bc2674c0186be 0x30d60b38288899f)) (q (w 0xc443de85fb0f69 0x21a43a483808623 0x199462347498156 0x12245eb8c469887) (w 0x1b9423484610cca 0xda452786df0586 0x2ac20084ab0a1e 0x237a1b4c37d0b56))) (q (q (w 0x1224527c46908c2 0x16ac200850f0dbe 0x1082644c5ab1282 0x22bc364868b095e) (w 0x11a42308c5711d6 0x10042878c890dbe 0xb0c15d82490156 0x12be2d580cd0e92)) (q (w 0x192c0a4801b119d 0x1b8a314c2f30c52 0x31141c446c98676 0xc4623e83108dc7) (w 0x1d262ae83351525 0x233e09583ef0931 0xc7e468831f17ed 0x297c14384ad0d11)))) (q (q (q (w 0x9242d582bf0802 0x26dc3a944ad85d2 0x26de2d582bf0802 0x1b9c4ab85c10965) (w 0x1ba443184a30676 0x310252fc401181e 0x1c8444e89a901a2 0x173420e86890dd2)) (q (w 0x115c05680a50802 0x316a20ec2bf08ca 0x1a1430e87410286 0x143c53a87670ec6) (w 0x11a42d580ab057e 0x18a414345cd897a 0x28bc15d82c30d16 0x167c6b246298702))) (q (q (w 0x18ee31d83148d0b 0x12b23b1c3111599 0xcec1c0489d819a 0x2ac20088691722) (w 0x1e4a4d4c0cd0492 0x22743d94a938896 0x1ed400b8a930ec6 0x273c2868b128ec7)) (q (w 0xd5c1cb4bf78946 0xfec19a8ac5009a 0x1e4421080ff1682 0x22bc31f89830956) (w 0x1a243478a2f0252 0x3341748c4710ea 0xc442008acd1022 0x112c3d580ab0a0a)))))))) (q (q (q (q (q (q (q (w 0xe5e3b18821002e 0x1ea23b1c501055d 0x1efc248844b1ac6 0xc443b183970f6a) (w 0x12b421186ce8f57 0x5c0c987a90f32 0x12b421188dc8d9f 0x112c3d487990d9e)) (q (w 0x1e6a256c0170326 0xe5c3d584ad0896 0x16ac67e44ad8f8a 0x1b3e15f80ab109e) (w 0xcec6b085791625 0x1b3c3df84010a1e 0x1eae00b80ab0922 0xcec58985811721))) (q (q (w 0xe5c3d548dd8a1e 0x1eae25683110ec6 0x1eac41685cd1051 0xc442248763072e) (w 0x20722e6c017095a 0x143c58984a30566 0x173440f881b1322 0xc4420087630892)) (q (w 0x5c25680ab072e 0x3cc21188aa8b9b 0x1252211c017057e 0xdec40544958156) (w 0x5c15f8423092a 0x3341b484ae86f7 0x12b41bd8801103e 0xda600b85cd072e)))) (q (q (q (w 0x3341b486290929 0x17341bd88010492 0x2ac1cb81930802 0x2c4a1b4c017095a) (w 0x128c1ae8c090aaa 0x23ec4d982b310aa 0x20bc21086db0dc2 0x1d8c2248851158a)) (q (w 0xc34621437b8802 0x26a421088ad0dca 0x108e05584010676 0x22b437c83ab08d9) (w 0xb9418686710e2a 0xaf415b8a2f188e 0x112441789a90846 0x215c1bd8811019a))) (q (q (w 0x12b405583691042 0x5c2008491072e 0x118401d430d8622 0x11f4550884708d2) (w 0x5c15f84010b56 0xee18885050566 0xec1b4c47d1135 0xee188876318a2)) (q (w 0x211c424830b1915 0xc441598a3308fa 0xdf41b4403b8076 0xc443b18c510076) (w 0x346c2f38d6a8077 0x23ec38c847b08ea 0x1b8452f84a306ba 0xacc4da881d0db6))))) (q (q (q (q (w 0x206c22684651026 0x100401d879b1032 0x9f418680170326 0x1b3a01dc3110ec6) (w 0x100446e85a70a0a 0x2ac18887630b3e 0xaba1b4c017057e 0xc441b488270a12)) (q (w 0x31dc422801718ee 0xda61888763002e 0xda41bdc47d1031 0x297a01dc30d0076) (w 0x209c4048847136e 0x115a1b4c0170326 0xe5e23282bf0d5e 0x2034211c505139d))) (q (q (w 0x1afc3908397101e 0x1b2450989c50a1a 0xafc18884010676 0x200a1cbc465002e) (w 0x5c1b48397083a 0x1e8c20e879886d3 0x5c1b4837d089a 0x5c03a87a286d3)) (q (w 0xda423e84f70956 0x11343a9882680eb 0xda60c987a31012 0xda21cbc5010b4d) (w 0x1d603a801708fa 0x1d463b889d1011 0xdec01d830d002e 0x1ef201dc7c5061a)))) (q (q (q (w 0x13dc42940759526 0x2fdc048430d8a0a 0x26cc36d88fb0a0a 0x100419d84210dc2) (w 0x2af43ed43698156 0x31c0b3850f1326 0x2ab45898b410176 0x12ac251835d14be)) (q (w 0x108436d88fb10d6 0x107605584010676 0x2fd2236cc3902c9 0x107404844ad8b36) (w 0xd8c01d831106d2 0xe440d74369802e 0x1ef220ec1850e1a 0x15563db84af8892))) (q (q (w 0xcb21b4c47d06d2 0x173616e82f51a26 0x28bc4d48287056a 0x311a314c249019a) (w 0x173651782b50b9a 0x1efc3b186290f65 0x2ac1b4803b0622 0x20a2314c01706c6)) (q (w 0x200a357c8450892 0x1252367c8090892 0x1d8c36780cd0b9a 0xec18886290d5e) (w 0x5c1b180ab06d2 0xc4616e8afe8077 0xee3e2847d0075 0x220a1b4c3651819)))))) (q (q (q (q (q (w 0x13442bc816718de 0xd7447d888d180e 0x4c1c445cd8a6e 0xadc33289b310fa) (w 0x2e4437286e1057a 0x18a612488ef0842 0x52237cc4851889 0x1d4e135826d057a)) (q (w 0x22bc2108907083d 0x215e1a08d3c8f57 0x107c218801b068d 0x22bc4c1826d0842) (w 0xa1c344868f11d6 0x2ee21a3c2490802 0x31ec0a4487d8686 0x190c04a8604913b))) (q (q (w 0x187420580650c46 0x10845c886e5056e 0xd041a1862680cb 0x3f407f812900ca) (w 0x19605587ab0c72 0x16042be82630dad 0x316204ac24d10ae 0x270c1cc89bf0a22)) (q (w 0xadc30e840b0c1e 0x10845c886e5057a 0x19439e80c110ae 0x64c20080950f56) (w 0x5c055803b0b7e 0xf8402b8d5680cb 0x1b844d983850712 0x3042008c450842)))) (q (q (q (w 0x98e4578d00812b 0x121417487ab17f1 0x188e12484010912 0x3432274c37709d1) (w 0xba41a3462785be 0x72c1634347890a 0x1cda36bc2a1058f 0x188c1a34737998a)) (q (w 0xec2f687bc868f 0x215e06683468c47 0x1e62311c47d0c45 0x1ea2455c8090896) (w 0x211a456cc2714ce 0x1e4c15988dd8896 0x5c055836291df 0x264e1f08cc0920f))) (q (q (w 0xe241c283e300c5 0x183c35f86210732 0x18a443e87ab09b6 0x344067842f188a) (w 0x10042448485068e 0xec2df80170326 0x2a2c44d8063920e 0x22aa310c62301e6)) (q (w 0x188c01d88ad00c6 0xc3415787b28c53 0x1cdc374430d8c46 0x1cde2008c0f14d2) (w 0x5e42c084a30ea5 0x15c306864f0cae 0x187447d89b30712 0x108437286db0dc2))))) (q (q (q (q (w 0x1cdc06080cb188a 0x1004186817986ba 0x241c2df80170326 0x18a424284890076) (w 0x16fc00b862910ae 0x1e4a186c03b120e 0x34ac42446218c42 0x188442b87b3184e)) (q (w 0x241c2df8017061a 0x2e5a186c47d0076 0x21143ea833b0b9a 0x2a0c20087630896) (w 0x1e9419d822c8b9b 0xd742e687990ec6 0x242116c40111de 0x121411681790c46))) (q (q (w 0x64c200848b0912 0x188c01d85bf002e 0x5e623e830d120e 0x8b64b682af0d9d) (w 0x32c1b289770861 0x10043b186af00ca 0x1224245830d0c46 0x8b444d87b3090a)) (q (w 0x1eda032c62302f2 0x1920bcc2af0a12 0x215c031806588fa 0x241c01d85bf002e) (w 0x226a031c47d00ca 0xec2df8347019a 0x18c0328017120e 0x218c3c1403b88fa)))) (q (q (q (w 0x1b9c37485a9115e 0x128c19d8401181e 0x9942d4878280c7 0x346a032c8af10c6) (w 0x32c30687210cae 0x18c0a280650182 0x1004578833b0946 0x108a116c35d0156)) (q (w 0x99635f87210a1a 0x196251833b00c9 0x19453682651625 0x99620084a30676) (w 0x1eca186cd4b0659 0x2d6c157417982f2 0xc361868332868f 0x1f3c211c1311a9a))) (q (q (w 0x142624587bd0892 0x197c15a8311188d 0x9941ae89a9145e 0x2ac07986230a12) (w 0xe5a188c017019a 0x206c22d82b51212 0x204c1328c031352 0x3cc18888190892)) (q (w 0x188c1b1847d0156 0x4c41864265802e 0x26a415a8d41061b 0x207442384491056) (w 0x5c1b1847d04ca 0x5e2132c6230566 0xd1c40441798c46 0x1f2c3b187d68623))))))) (q (q (q (q (q (q (w 0x122c2118193045a 0x11f4132831102f2 0x188c1b180f3002e 0x22c20bcc4170856) (w 0x200440982af045a 0xc44224819302f2 0x3cc00b847d04ca 0x188c20b842b06c6)) (q (w 0x7c2048c6230122 0x19ec1a1817991f6 0x128c00c826d168e 0x337a116c249027e) (w 0x7dc4724265827a 0x22f2188c333065a 0x21121a1c13f0676 0x108e423834795c6))) (q (q (w 0x1f04284cae30f7d 0x59c1ab86608b9b 0x2032310c4e109be 0x18a62d389b10b3e) (w 0x2132357c05f1511 0x1eca373c4f309f6 0x8ec0bc47538b3e 0x4fc25a871d0e26)) (q (w 0x1ec20bcc2490946 0x126c4e3478385a6 0x12ea3d5c2d30eae 0x28b40e085b904aa) (w 0x215e3a08c308977 0xe4c4ed82390aed 0x148c25384bf0982 0xcba11cc4f50bde)))) (q (q (q (w 0x4ac5f5432f846e 0x106620c85a690fb 0x64444dc0970535 0x22ae00581bb0172) (w 0x94c5a78755123a 0x160447948ad85a6 0x200c09f88b18686 0x2782477c80b13da)) (q (w 0x139c54884c108e2 0x1082238c4a70a46 0x23ac47b8c570682 0x4fc1a0c68b0d06) (w 0x8e44048845019a 0x984200837d0892 0x1a2a11cc4c70156 0x1a2451788eb027e))) (q (q (w 0x241e05580cd188e 0x100409f83430681 0xd0612480cd0156 0x4e431b86710689) (w 0xe04030868b01fe 0xbcc1a08829145e 0x334124890705e2 0x23bc24280ab0802)) (q (w 0x11c41a1c0ab0802 0x105c2428239089e 0x131c13080f30856 0x50c453423989e6) (w 0x1a2c17882f302f6 0x199430e8c470512 0xcec2108c010dca 0x92406680ab0802))))) (q (q (q (q (w 0x148c633868a88e3 0x11c43f68381094e 0x1f8422480cd0fca 0x2ac27982390fd6) (w 0x59c51c4239898e 0xd0442248a786ae 0x12141a184491012 0x4dc1c78a3891df)) (q (w 0xe04144868b02ce 0x20240668249145e 0x129c25580ab0892 0x3fc1a28636871f) (w 0x1a2c09c81970ce2 0xe0417882f30512 0x3341248907145e 0x151a1a2c0ab0802))) (q (q (w 0x127c51c84df03fe 0x2224218845b06ae 0x18e431b88af10d6 0x129c055840101fe) (w 0x32c2178094893f 0x203c69a8061093e 0xe3c22783451006 0x122424288ef0956)) (q (w 0x3cc21584170916 0x8e426380ab0bde 0x13d42768342812b 0x227204ac4c7012a) (w 0x15c17882f30396 0x13b424f8c470d16 0x11c43f68a2f0702 0x4c422487e51352)))) (q (q (q (w 0x1f84066848b0f8e 0x2ac2f780950fd6 0x292a04ac239098e 0xb5434d42398ea2) (w 0xd0e17e8131065a 0xe0609f833b1161 0x31c1a187cf0fae 0xd0e05584010176)) (q (w 0xd0c07f8b3f0c71 0x2ac2df84010472 0x1dec5f984208687 0x1f943f687510676) (w 0x13cc22783430fe2 0x2542d384f509da 0x3cc200842b082e 0xd1204ac0ab0bde))) (q (q (w 0x2ac4048847045a 0x2ac11683408687 0x25422483428683 0x200c116882a8687) (w 0x1894607438f8702 0x127e24486f888e3 0x11c406580c11552 0x2034401835d00c2)) (q (w 0x10041a1838f068a 0xcba1a1c0950156 0x311c3bd85b905ba 0x28bc02e85df023a) (w 0x11c422d865f056a 0x300c1ae89a900c6 0x1f8406684490fca 0x10041a187ef0fd6)))))) (q (q (q (q (q (w 0xcbe04a80ab0bde 0x59c33e8bfb1545 0xbf414c8295048e 0xd0e05d80c70faa) (w 0x1d3c19882cd046d 0x3fa11bc2fd025e 0x1e2402d821d16da 0xd0c24587d5046e)) (q (w 0x21244228537027e 0x112428184ff108e 0xd0e2f785a70156 0xe3e17e81311205) (w 0x98c31c45038f9e 0x8e42df840101fe 0x98e24284890156 0x10bc2818c451551))) (q (q (w 0x98c05d80cb0182 0x8e42458489090a 0x10ac20b8343089e 0x25405580f30802) (w 0x1f1a131c5ef065e 0x11c424580bb071e 0x11243bd87e500ba 0x98c3f787eb0ea2)) (q (w 0x10040558095065e 0x13d42d340958bde 0x19942e88d1284c7 0x21143ab8ac90e52) (w 0x10640b884ff1092 0x1fe440488470b4e 0x98c079842b082e 0xcbe04a84490bde)))) (q (q (q (w 0xd0e04f8a850349 0xd0c24d8ce50349 0xd0e2f78ad90bde 0x334030896514a5) (w 0x1eac25587f30fee 0xa2a1c7c5ef0956 0x59c02380451a92 0x10c41ab8a390332)) (q (w 0x18dc098886f10d6 0x129c24580ff0f92 0x1fec066806109da 0x11620087f30fee) (w 0x1142d384ed0f55 0x1162f78343071e 0x6945ef849b0409 0x1fda023c5ef013e))) (q (q (w 0x8163fe87f31172 0x4cc67a822b0975 0x2dac07f422b85a6 0x20ac0668171156a) (w 0xe3e07987771006 0x33d419682ff0975 0x1f6a20cc2d30262 0x10643ec87cb191e)) (q (w 0x2b3c115848b071e 0x11c10285a70f56 0x105c197844f008a 0x17bc07984010856) (w 0xbd45c44045812a 0x1fbc3f887c70a6e 0x1f942768acf0832 0x169c06684490f56))))) (q (q (q (q (w 0x1143ef87eb0fc2 0x11604a85ef0802 0x113c13184ff1159 0x11e2f785a70ff2) (w 0x1df437089b30d5d 0x278c3ff87510842 0x28d427687ab0fee 0x17bc22485a70686)) (q (w 0x27c5a787b08457 0x4c405d890284c7 0x1fdc3e4847105fa 0x28ac67d42f58ffa) (w 0x2d5c456891d02b2 0xbd41698253169e 0x105c11c822b0916 0x17bc22480f30802))) (q (q (w 0x56467c422b84c6 0x2d5c3d5891d07d6 0x1f7c1698253169e 0x114023822b0bde) (w 0x10ac20b847d012a 0x1161b180f30122 0x11e1a284850681 0x23dc13888e3083d)) (q (w 0x12d438e871b0c3a 0x4fc251872b0a1a 0x1004023880d1016 0x30462240478156) (w 0xd143a940958196 0x161c2f780470956 0xd8c022859f0b36 0x18c22487e4808f)))) (q (q (q (w 0xad45d3422b819a 0x4c411587ed092a 0x1f843f7848b0f8e 0xd8c04880470fd6) (w 0x167c2cd85870bde 0xeea023c47d008a 0x8ae3d885ef05a6 0x47402d8b991101)) (q (w 0x1f5403f8ba70f12 0x9cc04f81370916 0x1fe40b882d304ea 0x350203fc5ef108e) (w 0xb4c470849b174e 0x81211cc5ef0ffa 0x1f3a102c401034a 0x2e9c24587db191e))) (q (q (w 0xb4c4708a7f0936 0x1fc2248239040a 0x16342c385ef0456 0x2443a9859f0b36) (w 0x11c23e804506c6 0x1163da80910f5e 0x11e13888f90da5 0x130a03fc9df01fd)) (q (w 0x130a048c4bf1a0a 0x2f4a102c34b02ba 0x23440d7422b84b2 0xd2c0ab8d208473) (w 0x1c9465581f084c7 0x1a2434688630c02 0xbd6124813f0946 0x13920fcc1f914c5))))))))) (q (q (q (q (q (q (q (q (w 0x35b4434432f9ae2 0x277c13843418d16 0x26d422d8ad08687 0xd1619d88af10c6) (w 0x30aa1b1c67f0f6d 0x7d42b8438f8b46 0x1eda1ddc54b1116 0xbd462643eb8892)) (q (w 0xbd63cc87a705d2 0x13041c981d10aed 0x75c53f439393e6 0x17ac29185870b12) (w 0xe4c25f41d789f6 0x744260439389f6 0x23743d3441993e6 0x17942458004892b))) (q (q (w 0x125403180650d7e 0xcec055890b09e6 0x9f42f584010702 0x26c417a40058f7e) (w 0xe0405585eb0896 0x18e3de8401008a 0x18c279844b05e9 0xe0405580050f7a)) (q (w 0xd8c23e8401008a 0x2782002c7b10f7e 0x163c25f84c1076a 0x13ec29185eb14fe) (w 0x13ec0eb85a680c7 0x163d785eb000a 0x2cba032c4eb1451 0x4a45b741d794d6)))) (q (q (q (w 0x17b457642f580b6 0x157c1d38520892b 0x13c080449b977e 0x116609684588977) (w 0x13fe20083810a11 0x18743a083c90935 0x340410d86e50dc2 0x211c29b8489090a)) (q (w 0x16fc23e8849068e 0xd1e20080450702 0x1c1c0c3530121 0x1cdc04a8aa88937) (w 0xd742df840100c2 0x1f0424484850f26 0xd1c24884ff0896 0x256576844b1a62))) (q (q (w 0x1eba1a3c4550215 0x349204ac495012a 0x10bc4ee4455841e 0xcec20080611122) (w 0x25604a87b0892b 0x147c4d1874517f9 0x13fe030821b161e 0x16002809506c5)) (q (w 0xb9c1758bcb05c1 0x9a609c8268812b 0x9aa175c23b1449 0x140e12482e9116a) (w 0x20c040820309d1 0x20e12980b68103 0x2dfa039c07306d9 0xc6c58440b78b46))))) (q (q (q (q (w 0xc1e2d083068637 0x10721b6c5a50b15 0x13ec476441d89f2 0x2060fe808089d3) (w 0x1eaa0f2c17503c9 0xbc401541fd8bea 0x7c609f81f08057 0x2f2227cc76b1399)) (q (w 0x295456545718b36 0x162e0308c0a8b0f 0x2e418080970531 0x27dc48e827502b2) (w 0x2a7a2c6c2530b3e 0x162427445a18176 0x22ac3aa44e9959e 0x94c2cf891d04ea))) (q (q (w 0x19fe3fa83128beb 0xcec4a885a11121 0x17ac157859f0dce 0x16845a584708b43) (w 0x167c2b884e90bea 0x3cc1be8401082e 0x327a2d0c0610f66 0x26cc24a45f5915e)) (q (w 0x1efc2008c9f0dc2 0x2bb42f682af09da 0x11c45a5858c892b 0x167c07988530fb6) (w 0x1abe25585cc8b1b 0x59c175c2eb0d8d 0x32c622829b0712 0x11c424280bb0182)))) (q (q (q (w 0x86c24486af06ba 0xabc24a850b0b1a 0x100420b859f04a6 0x114245806106fa) (w 0x1ecc2d08aed0bda 0x2d04679842088e3 0x22bc437886b15ea 0x162c31c8637090a)) (q (w 0x114200847105d2 0x11c6576844b0f26 0x21ac57a8ce31889 0x1d1c39d86650476) (w 0xfdc62244958802 0x196c437886b15ea 0x125468583830346 0x12fc261850d026e))) (q (q (w 0x125610d8401066a 0x1eba2c6cbfd0849 0xd8e002836308e2 0xd8e1b1803b0089) (w 0x11c6094805d0205 0x168647d860103e1 0xed42b7854b12a1 0x12fc0ae835307f2)) (q (w 0x17c427584a700ca 0x4f413643b58a46 0x13ae096879287f3 0x1a246ad848506d1) (w 0xda60b886ef0516 0x33447485810cc1 0x22bc3a28cc28adf 0xf8465886bf1346)))))) (q (q (q (q (q (w 0x293224ac4951272 0x35bc3df45f1859e 0xa5c0b387c107d6 0x70451d83010752) (w 0x17c44f581630176 0x167c129895f1afa 0xd8c04f84010856 0x58e3d9800515da)) (q (w 0x14343448b510da1 0x177c2ee834508b6 0x8bc3bc45dd8676 0x8be1eb83e30aea) (w 0x4740948b950ef1 0x8bc28f898508b6 0x1b342ee89510a96 0x17b42008489090a))) (q (q (w 0x334279804505d2 0x93c4df422f8676 0xa2c143813b02d2 0xeea1ebc6890cba) (w 0xf5c1a289510baa 0x24b44e1822f0b1e 0x33403087bf0676 0x27c20080a90146)) (q (w 0x166c02282e90bda 0x14c496422f89e6 0xe641f084fe80a7 0x12240298d4f090a) (w 0x16fc3df87c30676 0x124411780450802 0x1ebc22487b70f26 0xda43e040538896)))) (q (q (q (w 0x2a405180cd0f7e 0x1ebc02987930802 0xd8c225816305d2 0x14e002804515da) (w 0x86c513865b0345 0x17343e1835d0a6e 0x4dc05d879300c2 0x257c1f58d7d159e)) (q (w 0x27c3d787b30b3e 0x58e25580450bda 0x1252117c1711529 0x1f0c10d8489090a) (w 0x1f041da84a709da 0x11243db8061045e 0x100420b85bf019a 0x1e4c02282e90922))) (q (q (w 0x2bb41b181630f5e 0x2bb42258053000a 0x14e6688882800b 0x21ac3048c690201) (w 0x58e34e86a110de 0x16022803b0009 0x11610b820f0ce1 0x30ba117c951015d)) (q (w 0x110c3de43458402 0x23ac431804686c7 0x143dc4047827e 0x3045b1826c86d3) (w 0x23ac60c43b5849a 0xf5e66683148777 0x19a4329803502f9 0x5f615b82bd03d2))))) (q (q (q (q (w 0x129c2f585230725 0xf8e1ab8b9c8727 0x11f400283630f71 0x13fe42c80fc892b) (w 0x115618a8455062d 0x124386451f999a 0x7022a5c4f70d0a 0x298431e457583ee)) (q (w 0xfb6238805d07da 0x3332238c5ef0565 0x53c5e145cd842e 0x39c070800d0602) (w 0xd161a28c488bbb 0x173618a85cd0631 0x147c2e681b31a49 0x147e22187b88367))) (q (q (w 0xa522e6c34d0741 0x18145b845f18092 0x1abe35583488d0b 0x2f8225dc0cb0975) (w 0x68a363c13f0272 0xb8c5be46d19906 0x1b1a369c319062a 0x33443d46c78492)) (q (w 0x1a9c11d86d08dcf 0xbcc0b489708da3 0x86c10f877a8ddf 0x36606c8d3a8df3) (w 0x2c42388ca370e21 0x277c5ac40d181a2 0x2d943ac472b81fa 0x2cbc38e823b0c3a)))) (q (q (q (w 0x5c4124813f02f2 0xd0e1a1810282f3 0x235239bc9d10715 0x152421385cd0b6e) (w 0x109e2918ad51522 0x1984144857f16d1 0x1d4661a84e48e9f 0x15be2b785830e9d)) (q (w 0x15ba3a9c1711559 0x15be0b8835d019a 0x162a3aaca0f188d 0xe6c1a94757913e) (w 0xf641cc40918122 0x82418b477b87be 0x85c313477d85da 0x2c0a3d5c319062a))) (q (q (w 0x47419847c784b2 0x1f2e1ef83988f93 0x1d42067c0cf0d2d 0x132a217c357085e) (w 0x12fa216c57f085a 0x1a5e1fe83b30762 0x8ae11c82f70455 0x2e2a17bc35d13b9)) (q (w 0xa0c268475180ae 0x1faa141c8fb144e 0x19d411147db93d2 0x1f7e2218aec8ceb) (w 0x160c2168b81050d 0x342c25881a28fc3 0x18041f4821b129e 0x23ca258c7411366))))))) (q (q (q (q (q (q (w 0x4fc19d8b470b06 0x1fce46185e88fdf 0x306a3fac933083d 0x17ac21347f78e82) (w 0x1fe605580fc884f 0xdda3fdc1691965 0xa6c2a4843714aa 0x2c6a3fec4e109ca)) (q (w 0x92405080a70ff6 0xbcc0ba8b0a8fff 0x137c025818e90f7 0x2a3c55b404b89c2) (w 0x3542441cac314e6 0x100431f88f71306 0x7ee0fd8a649113 0x1eea448c2050019))) (q (q (w 0xcc081489d800a 0x14a416a85e28067 0x1e1402e882285ab 0x30e403b81ae8a53) (w 0x22ae19d8b54913f 0x10f4456c89d0a3d 0x40c00a84249163 0x22bc38586410152)) (q (w 0x4407e48b58e02 0xae461048b98202 0x22e430748c38582 0x1a84437860915ee) (w 0x13b426f48b98d3a 0x43246ec59b094e 0x9a2086c5b9059a 0x72c46f42698586)))) (q (q (q (w 0xb362b2819d074a 0xb34109821b0589 0xba42d58c22859b 0x238e27684c2874b) (w 0x62434d8201071d 0xafc18948e98376 0x23be10d8c9c91db 0x2f0a47cc09701dd)) (q (w 0x8d4180490389ee 0x268c3a849079872 0x944a347518e4e 0xe6c1d885509213) (w 0x1d5612487548aa3 0x6140d6806700dd 0x15fc64f406781b2 0x148c032406f8fde))) (q (q (w 0x242e1d78c3e80cb 0x352247c6fb091d 0x29612480a5015a 0x289a06ac405083d) (w 0x223429b8c4f00fa 0x1bee3af8c3080fb 0x32543afc2f116ed 0x1be055806e925b)) (q (w 0x24ce19b851510b9 0x132e26686b30995 0x2dba359c5790e95 0x1a023a5c12d0436) (w 0x1686124867b0b42 0x157a03cc0791681 0x143c29b85ab0dba 0x24e616086268dbb))))) (q (q (q (q (w 0x251e12482bf1759 0x24ca4b2c37f0965 0x2a4306493388d2 0x7fc2a7496d8146) (w 0x31524bbc4e509be 0x1acc370498380c2 0x3472359c41f0dbe 0x1b7e50282c30286)) (q (w 0x10042c584d5193d 0x12e4133896289ab 0x22bc4318877193e 0x15ec21844b98676) (w 0x26c62038d069353 0x2c124dbc0a10c09 0x21a24e3caf5188e 0x287a03cc40100f2))) (q (q (w 0x26f4137857d0b06 0x28409f83b484df 0x8be11785fe876b 0x12624dec92b0345) (w 0x9243ab49cd88ce 0x273e2fc8a788eaf 0x149425f49d18b3e 0x265615f89948a4b)) (q (w 0x1d3e0b8835d0e9d 0x33ea4edc1bb0a9d 0x18430349899312 0x14401c81008c0f) (w 0x18449589a693c3 0x278e15d87fa9257 0x335a4f4c3c71895 0xfca4f6c43115c2)))) (q (q (q (w 0xd221e1c4990786 0xf6c4c943a38746 0x238e25388e287e7 0x7160e381c504e1) (w 0x19cc46f8b7d16e9 0x126423c83df07b2 0x1a943858b45166e 0x18e431f864110ee)) (q (w 0x307428e499388ca 0x1b3432485ad0b8a 0x11941ef83e907b2 0x147643b88af0e5a) (w 0x1a9c59b82e1062d 0x2df428e84990e16 0xb862328877168a 0x1c0424c84790ef5))) (q (q (w 0x30c306860f05c2 0x2c6405e8b4912d6 0x30e232812d1326 0xb863be8ba30cdd) (w 0x314a28ec2e91939 0x171a324c6dd151a 0xcc415a82dd17ca 0x143c32482070666)) (q (w 0x114416646498b56 0x21dc300874113fe 0x16ac14586890d1a 0x14fc1d282b90a1e) (w 0xba410d86350a7a 0x12cc2bf8c98859b 0x1b764ff87610e2e 0x14f415c82c1149d)))))) (q (q (q (q (q (w 0xba410d8635074a 0x1cb63568b86874b 0x10dc4748a59071d 0x1994391896e8ef7) (w 0x5040548b6e8e47 0x174634385d092df 0x23ec38b89651131 0x2266251875b0ec2)) (q (w 0x130426183b71211 0x15c1c6490982ae 0x1da436284d092cb 0x1b1612787fa89a3) (w 0x1dba3b4c21d18c5 0x1c8e2f487750e46 0x35a24c9c59f15f1 0x1cb42654a0f8376))) (q (q (w 0x1262396c8fb0997 0x1444e144ff89fe 0x143c6854a1380ae 0x23ec4468a70943f) (w 0xa4421c4a278a6e 0x13c40c34a298b2e 0x1d7c46f4a2b894e 0x96c072829a945b)) (q (w 0x23642ae4a338b4a 0x218c43b896291b3 0x2936100854e9497 0x13c625384f10ad9) (w 0xee601483b906a5 0xcec2878979193d 0x19ca2b6c863115e 0x12241d7cccd075e)))) (q (q (q (w 0x12142f485c70b92 0x19ec30e888d0ece 0x29c4db49798b56 0x8401f800c936f) (w 0x74c2ba4a4f812e 0x2fa44af4575854e 0x54e0a9818509ee 0x2d1a529c0e9178d)) (q (w 0xdc467b4a5f8afe 0x7744fb4a618b46 0x13bc25381590982 0x13be25381591a22) (w 0x6245318201053d 0xa9c4734a658b46 0x299c04d8aa694cf 0x25c55340998132))) (q (q (w 0x166415482ad11ce 0x94c25385a30132 0x9e405a84ee8133 0x7040ac84c103ba) (w 0x2412984a70312 0x94c44d40b58132 0x9e2154c5a3016a 0x7760ac84c103ba)) (q (w 0xaa40ee8a9d0381 0x168c04c80b509c2 0x2a6a04cc253094e 0x2d60ae82050cd6) (w 0xb43358a610019 0x129c0ac81dd0986 0x1c220eec09904a6 0x129c2d1818d14aa))))) (q (q (q (q (w 0x2d404c800d04a6 0xe8205ac253094e 0x166420685cd0a4a 0xddc024829f055a) (w 0x279c0e0825309ba 0x168c05a84a7016e 0x63467542058a92 0xaa61a8800c853f)) (q (w 0x139414fc18d053e 0x2d42538099040a 0x57415442058b46 0xa7c27042a9801a) (w 0x168c05a8099094e 0x1245328a58853f 0x129c154818d0e12 0xa7c05a809904a6))) (q (q (w 0x8145308890816b 0x264253829f016a 0x129c04c82a8816b 0x168c1ba8cf6840b) (w 0xb3c2a48530853f 0xd3c13c84c10742 0x129c006802d12d2 0xaa467584c28553)) (q (w 0x6240ee81c10b76 0x94c2d184e509be 0x2d414f82050132 0x175429842a9894e) (w 0x7042cc81891116 0x9e41d085bb0822 0x130c260866b069e 0x168c0ee800d02ba)))) (q (q (q (w 0xa7c102809904a6 0xaa41b9836f094e 0x10444c74099816a 0x16f41cf854e816b) (w 0x816638882483bb 0xaa63f48ce91085 0xab667c82cb0649 0x2482167c1210f59)) (q (w 0x262075c00d01d6 0x22743dc409989da 0x1fac5df8848864b 0xdbe49a8a5886a3) (w 0x103662c8cb511bd 0x29d429f88db1185 0x1f42261c5ab143e 0x234c03244ef8916))) (q (q (w 0xa22032c5231a06 0x327a292c2871a8a 0x193c26d896d080a 0x152602880570c96) (w 0x171a2ddcb2919fd 0x72616083130392 0xa2a2e6c6b10841 0x175620080cd1142)) (q (w 0x432325c59f15e5 0xbec156410d85f2 0x7c612481f0855b 0x154217cc5fd1105) (w 0x86417a4551876e 0x168e2d187fc85eb 0x2f5a2fec05512dd 0x98c00643c7878e)))))))) (q (q (q (q (q (q (w 0x33e46a3426384b6 0x85616082148d63 0x129c6998155192d 0x1ff62fc85a68e13) (w 0x220e2d684510b91 0x2e1c1cc8a1315cd 0xf7c663488b88fe 0x29f42378b8c9123)) (q (w 0xe64573805700a2 0x1174232812d0d9a 0x353c651446f88c6 0x2b9c02b80510c1e) (w 0x228667c82969137 0xa8615182a1050d 0x168400a8011168d 0x5c400c895b033e))) (q (q (w 0x4609f84a30492 0x21ac5a083c7188d 0x27a45a042a390de 0x1540548ba8878f) (w 0x16866258c1f199e 0x21dc66781c911bd 0x2d0437886e90d4e 0x5a40b8816f0b42)) (q (w 0xba41458489090a 0xc5a2d0c0cd0802 0x25b45be8c331272 0x190435384bb1102) (w 0x15405480fe9103 0x9fc0e487fa91a7 0x2486128824f0afa 0xa2a1d2c3a51315)))) (q (q (q (w 0x248617482871242 0x165412c8d150381 0xe2c1d18388926b 0xa1c546826a8717) (w 0x228c60743a38492 0x17746a348a38802 0x3c60048a3b01e2 0x2e2249cc401193d)) (q (w 0x327a3f0c2e90fc2 0x14dc391496f8156 0x29c0f8498f82e2 0x180434488eb0eb2) (w 0x260a4f3c68d0e4a 0x22162008c0f110a 0x216200808505ed 0x1fbc37285810d85))) (q (q (w 0x1be055813f00de 0x1b0e45788631485 0x168a3f7c37712ed 0x10a2d1c185083a) (w 0x8e41e8841d0ef6 0x96443f870d11a2 0x462021c1850b2a 0x20410083770092)) (q (w 0x281a040ca5907a2 0x25dc0cc839b000e 0x33c37b4239894e 0x28bc217865e819f) (w 0x100c2028c4487a3 0x243232fc425083e 0x1d9463e48d184a6 0x327c35a88f70cce))))) (q (q (q (q (w 0xe4264876b06d6 0x2d9c4ee83e107b6 0x1594512855f01fe 0x18e432e86bf0e7a) (w 0xcec2b6850f0436 0x100c1f9436b80c2 0x164e6a785928ccf 0x2732115c1850455)) (q (w 0x11ec23a839907ba 0x77c1de853287bb 0xef60968b2283bf 0x11d629d816d0999) (w 0x14ce28c84691931 0x14ee15c824f1759 0x2c20b1c0cd02c5 0x3f401a80370baa))) (q (q (w 0x400180cd0202 0xa1c01e8914806f 0x18dc437886b0516 0x83c0dc8631006e) (w 0x14ec0b18cbd062e 0x24541434037819a 0x238a058c86f10d6 0x59c09b8a3907c6)) (q (w 0x24ec4a681a11902 0x22a4583416380c2 0x6e63a785810b06 0x14d45df81630e7d) (w 0xf8e10d83e915aa 0xe62318c7011121 0x2d0c31846b59136 0xf641ad893c8c63)))) (q (q (q (w 0x1c60a780708e9f 0x284c0818afd0201 0x120405e83990d9a 0x2f609184791122) (w 0x2d142348461126d 0x324678414f836e 0x11e62a48146836f 0xb4e16985ef0659)) (q (w 0x27ba2a4c2cb0f61 0xcfc25943ab8756 0xb2c0ac827a9153 0x72486c2ff112e) (w 0x10a413d49158856 0xd145e94429950e 0x9443624345830a 0x27544ae883c8d8b))) (q (q (w 0x1bbc02d8b38926f 0x279c60281cf033e 0x5e4008801918ba 0x16e232841e8023) (w 0x1cca0bcc3690f89 0x2ac5ff41cf887e 0x227644e87c486d3 0x5c4124813f0021)) (q (w 0x9244f38c4c8023 0x25760e787b6927b 0x12ba4e6c47d0f41 0x1c52257c7b712ba) (w 0x11c3ac845b0b06 0x2ac3fc863911d6 0x18e42c188b6808f 0x34e05587f901a6)))))) (q (q (q (q (q (w 0x7ca38aca5d0e71 0x7ac2a1817503ca 0x199458041e585e6 0x6960d287b883d7) (w 0x106020803f0529 0x17fa0f9c4950f75 0x17e42a747398886 0x13041a68530916f)) (q (w 0x57c27684a711c6 0x23b4492887892bb 0x196032889491db 0xd4c260815d13e5) (w 0xddc1cd89450a62 0x138426f81bb0316 0x1c220c5c4a70096 0x13b42538d33072a))) (q (q (w 0x1c264b08424872b 0xec445b85770a9d 0xbc0dd83530736 0xec625f841913e6) (w 0x14d41f48749129d 0x106627684a700da 0xe4e213839300c9 0x219a213c12d05c1)) (q (w 0xf244488427056e 0x190447586a50e16 0x2ac08186390c7e 0x1b4a1e4c061025a) (w 0x168a213c77d1a4a 0x2dc3b18569126a 0x2b2a05bc4a709da 0xb742d1c18d0be2)))) (q (q (q (w 0x91c12d899512d2 0x17c609b80990f62 0x2f3a2c3c59b0b0d 0x35dc14c82dd0fe6) (w 0x120c2f88587001a 0x12fc260802f0b56 0x1b429a859b0ace 0x1ec409684ed094e)) (q (w 0x1f143c98ae30132 0x1fa22c3c47d1406 0x17fc57145f187c6 0x161c18484910da7) (w 0x152e2a582288b0f 0x129c2cd81dd081d 0x2644ae81bd0376 0x1d2629889f2881f))) (q (q (w 0x13b42538bed00d9 0xff61e783fc8ec7 0x1b41fe87630111 0xff624884ed094e) (w 0x27f23b1c43f0f75 0x1d1c39e861d115e 0x161c24a87628fe7 0x2f643bd854a912b)) (q (w 0x249627684a7030a 0x158249ac99b0ef5 0xc5c351874102c2 0xc0c34d812705ba) (w 0x2d4c1fe84350df2 0x14342e78243024f 0x9401484c10c32 0xc24036853512d2))))) (q (q (q (w 0x1244227829f15c6 0x249404c83810012 0xa625384ed0b0e 0x2f340118aaf024d) (w 0x238c286852d0b9e 0xe0451480291522 0x13944bb81890736 0x166c571844f126a)) (q (w 0x129c03685350922 0x24942c3830909da 0x1fc2014c8950132 0x1ec4492882d0792) (w 0x1ea441c843f0132 0x161c24a80291086 0x56c04840298f66 0xc0c47486190a9e))) (q (w 0x1424187d301b6 0x113422087b9124a 0x129c03680990052 0xa63d9858709da) (w 0x210c49285f11049 0x10ec2c384950f42 0x1ecc0148447088a 0x53)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(5,116558434312327),(8,277329702366310821784260517913),(11,92914571714612),(12,10957829906074121445417),(14,8412530502476195242009),(15,62871669684270893737582734),(20,8855477612795098832950),(21,495449840583925815),(25,10330320810210863775751),(27,20771479561845737320748788621752082439),(29,92914571714625),(32,104465886683271),(33,72544109506565580791373993),(34,1842034374364053553),(35,5192923286723219161424834957877270),(37,609138438975003871658447847592),(41,115465624150921100168511526),(45,12544348973407935283220),(49,9335137994715539505340),(50,9335137995816192082120),(51,8560329682331811217561),(52,1040442026183917703),(53,62870046267194771252543621),(54,1071984270166999137),(55,3726625148993387438105),(56,8523301080698012876933),(57,8523328117690751852689),(58,786456),(60,26297272838395678129823769),(62,1022593786930853520905731760198),(63,1391626030229389320),(64,40878629240496202076080532282043269279),(65,1031424932129742981),(66,255041945365640247503338283028),(70,4612194984565821636688),(73,56494056015493838975226503056536420356),(74,30830006760653594594369542),(76,127008962437301),(78,100067639189659),(82,51509329334359951176778211917119528966),(87,846776247426293908),(88,15237402456538739040278),(90,9335160511064878801074),(91,8892407130847907864745),(94,106395802739664542721368089),(97,309514329408746014522569121817),(103,279800745155142597782351831044),(104,11437373169107428777991),(105,309514329408655926586499080214),(106,1531274456545263635),(108,1040432130579177619),(113,2398346975800010866710),(117,8523364136590958018692),(120,38552297644273144098878072297721217157),(134,9334921798841399500947),(135,65893467769502251583946894),(138,3579051186508106293273),(141,12101573059248096747537),(143,10330316306611169271816),(146,86871083065377),(157,10920927390935567114248),(165,10773389486384832880644),(167,7707625168251474691976557152968763),(169,1040432131384615045),(177,127247965941566224514490393),(181,1761364),(188,14228095063),(190,252559415383350816358554460169),(195,8560329705974398263431),(197,2810228772745576380788695891714382692810670248),(202,115154353777909426801123369),(204,609136625549358428175966994566),(205,118210385576000),(210,116560312344597),(217,14906410425564845744160),(218,1265547233580154912),(219,10330505474288394600455),(220,31133049917346786107006998),(226,1387137825576951828),(228,114859759342613973703311405),(231,1646689),(235,34156213174254881670037540),(238,9298289548613519884462),(239,138554371768461),(242,128461577598983638876569647),(245,1950104272545177622),(246,1720442132025958439),(247,1441187618577842208),(248,886454532439467932373360123908),(249,2072790),(252,8560329707621518287023),(253,1153027619224346784),(254,9335079445720085209256),(258,117661167239240),(261,77378632022259989718745104),(266,11806479192864682352657),(274,103366241173637),(276,1040449173949063318),(277,8560329687830308921480),(278,31133566480215799031472148),(279,636373724006868474716447121556),(281,4705937501351442408240739067936800),(283,9445872482560169468049),(284,343045504485529136212718360956898748317864),(285,3547433),(305,69823915596854736243204230),(306,767540355810700743991263117318),(308,11363757328498919055401),(311,37782326446705681499455508),(320,37783101291024319976439840),(321,124825649622825273462874167),(326,74659729681894429093699748),(330,104465886920854),(334,2892073),(335,8560329705974398378119),(336,1396149423549374486),(337,8376858021812373438489781346861081),(338,126035017979635242799349786),(340,732933046702085116059212627976),(342,1031430430359216309),(343,17181769911),(344,1108009767241474203),(345,17181761705),(354,2361457992901419450412),(355,4575080794195117850661),(356,116558836539476),(357,106115557138606),(358,2535581005433112568661072075341846),(359,86865780940825),(361,1139516821348982944),(362,9445872508950931841197),(365,4612194981814827728934),(368,792310944397966895761347387424),(373,12138286389664713850905),(378,2398261396959851085841),(379,99135717629532080812924953),(380,8892344059559182336159),(384,105015642783903),(386,68915856092016416312770710),(387,8560329699925943435414),(389,13245325257006199382081),(390,9445746381770938720415),(392,9445872497404247769248),(397,869299743725363377),(398,126454441230433),(399,77682560577619534850367654),(402,16980295892),(407,74357793388417197140197542),(416,6247705145133938837241673724141572),(417,18135842811238431282331656),(418,8855477612800871121065),(419,155035032076315),(424,911196412728114770315097800769),(433,1744992),(436,4612122914324513988633),(437,20771479596514406129923712453456371732),(438,968382783818088607),(439,9298289548613520146631),(445,123158187925568),(448,42041541452770861791971978035911262340),(451,18740379517029239962648584),(453,812186592452325402544458235908),(455,8781695141205171814550),(457,76473450461726243388981345),(458,636377351042748385865017663620),(459,140753999012009),(460,224306412503116),(465,6288309625574591244827885333299220),(466,7707625168553337135426549930377257),(468,1040432131183337631),(469,1711436586065436741),(470,13577312605486631723077),(471,32946660084263206766764076),(472,325349159708378898986548158074556425502885),(474,30528586917451534510006291),(476,116561655931021),(477,15385071001762416369684),(478,106390084249001693230407705),(480,1657386792527716423),(481,7140240110045289796707033200984080),(483,56826565848440230270574403359164538886),(484,29319587400945798593454105),(488,22473174874864121673950524183605880872662225567764),(491,14906410399176231059488),(494,123323420671532149682921504),(497,571997513322419674482397749273),(501,1843272),(502,34154847944035745501708305),(505,37480869804610860333277257),(507,12617964804669790674951),(508,11363433067675876753413),(510,326709458347656153595715701150906114441313),(517,11363649242107861958661),(518,63145794036036813738244072428758581292),(519,41875550237334889091434339071954149508),(524,911223009354675430415479152648),(525,37783101318059662709833774),(526,8523413686082799534249),(529,1153044656755081312),(531,14906410399175761272864),(532,8560320691626506100900),(534,1612349146651091027),(535,6288156113757567189790793520308274),(554,122113314206227216940310560),(555,4612100396326377136148),(556,279803768023161519357078741012),(566,574473093641755076055350427813),(567,5679314877500750686332127197716505),(568,139103724642473),(570,13208377720165357707305),(572,462800802240108666146871676859985887830020),(579,945823066051900363057360371743),(583,3542180233402932363294),(586,2072663),(589,42041541452770861791971978035911262343),(591,3210116314930593546246),(594,222108194734179),(596,7084410011351044702356),(598,69823804974946434319433862),(599,72),(600,1052283189273656539128162230280),(603,8560081976655522971782),(604,1032479775680821736645954445365),(605,10330568516987066195975),(606,4612100396326712680473),(609,63145794607968738850164676589848633385),(613,7261375016049396649245190178570312),(615,13208332681419566661655),(616,2292184663154700393794776561139737),(618,250090185208498719256916205588),(621,213856219611140),(625,1071984270166769830),(627,9335137994716076212392),(628,1139543212245549256),(629,83569393803297),(631,116558836457556),(632,1139537714687090857),(636,56494725369673081465992047972109565956),(639,29319845686869884097708052),(641,2398346975800010866708),(643,11363685274753373192237),(644,17181761636),(654,37783101291024319842279472),(655,1843284),(656,37480722248671019093557292),(658,767611684168060962188527058950),(660,7822320286348798533641),(665,37783433323421443952320585),(669,37781330218942360132517910),(674,1294433),(675,131957436063918),(676,106115557081140),(677,8523413693230766022825),(680,72846340956972236466946222),(682,786504),(694,126035128889805807785943060),(695,3800421132487614603289),(696,16980517095),(697,6247229764068414440926157362839558),(698,12819341489),(706,1927607717301207090),(707,9298199470569899696193),(709,84628017435285879810891796),(710,7464768570851398579205980687826964),(713,252565763055637102942576877574),(720,3456785667228198771996822518279831655616290834),(721,1040457420756148359),(730,10920936384940078211079),(733,37782363340203722644037638),(741,180325209153604),(742,25692699239116721896062996),(744,1337599328449191961),(746,26297272838396777641328665),(747,1477234009393668164),(748,636377653200402804079133630633),(750,574474000741979680196294533256),(754,12101455965657785245703),(755,13134644785966536564809),(762,15385039467770878173204),(766,30528513107957241534947333),(768,3481897),(769,2433305),(770,216055242866692),(771,89464311009554755215458329),(772,3449113),(773,124824616366432827151122451),(774,222652312633348),(775,224851335888900),(776,1265559329550417942),(777,4612100385331260874784),(778,756683907134595081),(779,126033542186047456325828627),(781,1711498158918287452),(782,3547445),(783,1860016886029533206),(784,40878588658345834222172338505426288662),(785,141298586280021),(786,1544748417559986184),(787,1819489987813892140),(788,140753058447414),(789,6653437517734143567478510691319833),(790,213861052039244),(791,732948758531360015135107252228),(792,37782658542155949306093600),(793,3252503),(794,4612194985665198800944),(797,19647332235236435579535368),(799,3514649),(800,3547417),(801,3219739),(803,3318043),(804,77378373619193386508279909),(805,869295345343127702),(806,3252517),(808,3350821),(810,3252519),(812,3350823),(815,102762089251001896586608646),(816,26297162157928486757777430),(818,3547447),(819,307043285439372165101562503241),(820,216057927548972),(821,70126147164364328548991125),(822,220458121805900),(823,222105241501740),(824,224854020571180),(825,222657145061452),(826,33852062992223840661471248),(830,11363577184513824161817),(831,1535763211222482992),(834,6003845798770920023015486570676228),(835,2548009),(837,11363577185613537116185),(840,93695551328666361425813529),(841,218259904036963),(842,224307217989731),(843,594281345004146902877802709192),(844,436890946504802308),(851,3547457),(852,3252549),(854,3252551),(855,14315123807345938309124),(856,8523265057399156080809),(857,309517654545131344502293037076),(858,5679297543922090788354788400824345),(859,138544975421525),(860,3318097),(864,3023177),(865,15385039467770273890324),(866,2029371555881054167044),(867,51509349549918677013035279974718914564),(868,37783101282031965672456265),(869,1896082519909613618),(870,217709342736460),(871,100062001168438),(872,1072075721021279122924192833544),(873,9298240004069145706688),(875,4575080795294830805029),(878,2535603291982183791527822849810500),(879,114859316620751259287593005),(881,6652853204897370955191805829775366),(883,819741999438700567),(885,3449175),(887,1396146124611772457),(891,1783487578738401321),(893,279807697917532493240246599712),(894,4612194980714644938793),(899,9076653868811292082326),(900,1481734860644581396),(902,8560329705973257527465),(903,1950113068638199830),(904,8855301951524279926928),(906,277332119812184743360990658604),(907,3449189),(908,3481957),(911,309519165776170312837313724457),(913,4501501006573151379494),(914,3481959),(917,18135916674775919785852948),(918,8376907544250238522562288999301192),(919,33853944789827131569438764),(921,1753185),(922,139104731668649),(923,24181209932196912868540424),(924,1157563658807189696),(928,3481969),(929,34156139337704901708029969),(932,5111761501465225093726588064071848),(933,279803767727882993844539785224),(934,106389641527147772022104089),(935,31133418937801602228584480),(936,13245217148622694719493),(937,108202661339699891323461673),(938,26296424243129542303227924),(939,215423631761244696245591810068),(940,11363649242107862130708),(942,1715933587817988144),(943,210014103363639),(945,1646678),(948,10920981420936486133777),(949,3136320334185749331972),(955,900803498021822473),(957,72544109506577676493054118),(958,1441187618040913952),(959,10330424401798990340103),(960,1445673074249875476),(961,139101174472756),(965,881501563282706316697627066372),(967,12544240884268098854917),(981,122113314206227216806109216),(995,58337681405931214582571153),(996,1153027620231053345),(997,15052980062794308763721),(998,19647332181193240051105812),(1005,123159664984104),(1007,1744983),(1008,33249260460534790590226454),(1015,4990067043843388858164698697760902),(1017,13614079969752927993876),(1018,102770058275970783923052564),(1019,8620331124837915842704693195817036),(1020,10330559516384881221654),(1021,17531453724441157293981700),(1022,135256105353409),(1023,8052884153005523859052699559600149),(1027,15200680126069894455316),(1061,465557787601701690339607770583649765965828),(1067,15680241429890661425200),(1068,2892057),(1069,1107989974220185750),(1070,114860497212369227316109380),(1071,37783101282031965672382500),(1072,13134644792563807584292),(1073,3416421),(1074,34156213174253781957345348),(1075,11363577188362718978073),(1076,11363577188362450542617),(1077,3383639),(1078,215426352508498191853126098952),(1079,3383607),(1080,2547993),(1081,18740379584583234373206036),(1082,25691961310803128658108438),(1083,3416445),(1084,14020088513050138124341),(1085,4501501006575768625199),(1086,10330613552982870097937),(1087,1071984270166614182),(1088,71947000788486286987382497846445211673),(1089,208915598630972),(1090,255041945365640239257001074710),(1091,1396149973036736534),(1092,129660504269983906628026388),(1093,46524947469058509312933522560359014418),(1094,3383679),(1095,3137917),(1096,12986944723789791436832),(1097,37783433377478385121067088),(1099,106115691282591),(1100,115154243088435036375621705),(1101,123622995615123214654767129),(1102,14362312789),(1103,574464631013412292564383563910),(1104,9076667379610442629286),(1105,31133049971391631775154196),(1106,3121461),(1107,127008961519655),(1108,13134568224772871233541),(1109,13134568225872584286281),(1110,16980386006),(1111,3416405),(1112,2072801),(1113,3514721),(1114,13023815693936053395461),(1115,1157556509699743918),(1116,1012731970720109119572107509766),(1117,3449173),(1118,25692699239112873404039188),(1119,29319845709414273399390228),(1120,210015110414398),(1121,4612077873380773568558),(1122,33853944789819433645621292),(1123,4501500985682430394400),(1124,4612194981816908087334),(1125,2629943),(1126,1744982),(1127,12987016787981905371153),(1128,968374537346662550),(1129,10330559509787341668357),(1130,9445872513900143747292),(1131,3137905),(1132,1616854396015837264),(1133,14021128846212858519629),(1134,130857387729094),(1135,3320765255823988736044),(1136,9445872513898734166197),(1137,127008962543780),(1138,9445872497403912134830),(1139,103366375415956),(1140,1044962119425319062),(1141,3416373),(1142,37783433354935644885262384),(1143,37783101291024319976538153),(1144,2924885),(1145,30528992889958886600376340),(1146,8781695141206178586793),(1147,3514709),(1148,7895918115861831000198),(1149,3383655),(1150,2941285),(1151,1139531666702352538),(1152,15384967400829514850324),(1153,1040432130579267720),(1154,1040442026653720711),(1155,596757223680571428802242273413),(1156,76171182117838041390588037),(1157,4021822604766240997454),(1158,8449478085502565605524),(1159,100615582834820),(1160,118210922446920),(1161,4612235513113841639501),(1162,8412683671043752402969),(1163,2398346975800010735636),(1164,208915598639164),(1165,1396151622304153638),(1166,103366375415941),(1167,139104731594945),(1168,7708108024709140403392294456311812),(1169,4612172457770383466516),(1170,8855477612802012012713),(1171,4612100385331395133472),(1172,2531625),(1173,250085952787394322802864758806),(1174,7748160276293298482413393802616878),(1175,2398324455052759318560),(1176,1400688211777126460),(1177,114860497212371975625351241),(1178,594283460735034205970779005096),(1179,15034138782),(1180,12544240881519320178708),(1181,3449161),(1182,31133566376633007601950745),(1183,19647332235236435579551764),(1184,549495783079452719),(1185,3320765255821304053764),(1186,76171182117838041390874820),(1187,37781330218940160975044630),(1188,636377653311096785368459419817),(1189,105559626096665),(1190,3449129),(1191,12101573072442572177416),(1192,139100905971886),(1193,8523296573793340145704),(1194,37783433305410893599178784),(1195,31133566511758590756855830),(1196,623994323909329235074650570885),(1197,1387141674270367780),(1199,100617461989524),(1201,114861087508179586625601596),(1202,12101424440460393521157),(1203,794708),(1204,108312969494662),(1205,10330505466592283009046),(1206,1824004580007124998),(1207,102762421292397422382063641),(1208,1396149973036736550),(1209,107598198429891477224464425),(1210,2695479),(1211,74357793388417197140459718),(1212,93394131746692323263086636),(1213,1603411766250586180),(1214,9076622342513382047892),(1215,9224412492627606724791),(1216,17248952384),(1217,84627943648308485461057558),(1218,24181209923189713613799432),(1219,89464680070542517336350758),(1220,9076667379610174193814),(1221,1711436585461653596),(1222,1396151622304178214),(1223,4501514517372033490985),(1224,8412616123095850721344),(1225,968380035039117471),(1227,19647332235247982129446932),(1228,12987016787981905764384),(1230,37783433354935644885319712),(1231,10330415389651463372805),(1232,14020088513050473668653),(1233,3514697),(1234,1337609226201628680),(1235,10920927384338228887560),(1236,1540298698364862486),(1237,279803768724151286813908172808),(1238,12101424440460527869977),(1239,34156213124709237045723168),(1240,124826203002631686776643639),(1241,3481929),(1242,12544240884268099321929),(1243,1769943792292634630),(1244,4706086072895540145821421006397460),(1245,114860497212360430753120276),(1246,14508622630536774728990728),(1247,217707194990636),(1248,2140029502323630850052),(1249,218254266122244),(1250,15385147560759206117436),(1251,6287762404088583343475557809569796),(1252,109961766772808),(1253,1333157301674344456),(1254,117657945514008),(1255,135256105328833),(1256,132506520658103),(1257,8855464086055177527368),(1258,14362591329),(1259,8412530547011919970436),(1260,14508622639543973983731720),(1261,131957436039341),(1262,12101392913613734617113),(1263,2531609),(1264,10330505465492771381255),(1265,2535452245765937192140834678652932),(1266,32644723813294625893433412),(1269,99517749108884),(1270,4103802676979627203143872470904810020521975830),(1272,9298023809293577765012),(1273,71335183677961894102401192),(1274,1531305793096949828),(1275,103366375415972),(1276,2810153),(1277,116556621946973),(1279,14020088513050473963612),(1280,2924841),(1281,1253462),(1282,14020088513050473570349),(1283,5111761501465225093730987721425028),(1284,4169450589554852831249),(1285,138551351550127),(1286,584377824689863854081204355269),(1287,70126110063690805383864486),(1288,8560320698774472663204),(1289,1787969185918369801),(1290,1661854653530554376),(1291,19647258394216945212899348),(1292,17181843687),(1293,27808430103891370167156756),(1294,27808430103891370167140360),(1296,22064667280066536146149396),(1297,8523404684932469547160),(1298,10920801280799883444249),(1299,1860048775423770686),(1300,9076766467048917590183),(1301,1040457422433755271),(1302,945819438794835188149022736428),(1303,93997672215712058747043860),(1304,30829748465705265861550086),(1305,118209782268051),(1306,16175128801),(1307,105565935476894),(1308,127008962560166),(1309,963857191877664901),(1310,12618036865012607426579),(1311,1607853794636169276),(1312,309521886228262385869476298788),(1314,118209782145156),(1315,126037453485803870320500804),(1316,14021056788617746849869),(1317,15385147566807593812028),(1318,131957436039359),(1319,10134659209),(1320,33249260460539738727956502),(1321,8523364136590958207135),(1323,103366240018453),(1324,131957435981998),(1325,32644723813290777401393160),(1327,30528439411059537521967124),(1328,8560329705973458854023),(1329,8781695141208258961583),(1335,1657386792527913008),(1338,14020088513050473963580),(1339,107598382897330015296585737),(1340,140753999110373),(1341,1153027620096696465),(1342,1787959290313760772),(1344,1080990368634101844),(1347,124807187701924),(1352,129757876101316),(1353,1843224),(1355,13208364209365737611302),(1356,125354929586273),(1357,1031423832416747653),(1358,1108016912255041711),(1359,1107986125795221654),(1361,1612349146651205670),(1362,1040435979809603759),(1365,9445602261084432236694),(1366,13208332683068834390054),(1367,8855301943827497287845),(1368,9076662876011016405140),(1369,34155954825250710810312726),(1371,9445746381770133438623),(1372,104465887043719),(1373,139101174472878),(1375,37783101282028116576272420),(1376,100615985488004),(1379,104465887043734),(1381,1040457421293019271),(1383,139104731668709),(1385,74357424264358147099312296),(1386,130857387728993),(1387,1945617166800248880),(1389,11806425149670160670752),(1390,3023129),(1391,954875284611965065),(1393,17181761765),(1394,1842020078028251140),(1395,123622995615113317506555912),(1396,13134644792563942072388),(1397,1950076232515371016),(1398,1835095),(1399,1724940787072729168),(1402,1396163717401862163),(1403,1396149973036507155),(1405,968380035039142047),(1410,3099287203109908037636),(1414,1720545485649223727),(1415,99135643833552435346219033),(1418,34155954825252360077754390),(1419,12987016787981436035104),(1420,119996218156261733401092121),(1422,3137817),(1423,12544240884268099248148),(1424,1153027620096835617),(1426,1711436585461653564),(1427,114857251049340192068108348),(1429,1711436584052031547),(1430,210014908588079),(1432,14094969864054763257903),(1433,37480832969671706287898668),(1434,107606942186589563183054925),(1437,13134568224769045602309),(1438,8781695141208057897161),(1440,12617964804669589348377),(1441,1878069770868924493),(1442,1711436584052072507),(1444,10330559509787811454981),(1446,106115557138556),(1449,1126026915805282482),(1450,1603340847884836932),(1452,1387141674270367764),(1454,1441220604597854240),(1455,1396151622304178198),(1456,4612100385331193577503),(1459,10920927381589449711621),(1465,114852565098902885035974693),(1468,1837521980522930254),(1469,33853944789827131770781740),(1470,1819489987478298665),(1473,19647332181198188725927944),(1474,208919893876828),(1475,26575904844),(1479,1139548159443738805),(1481,1603372184301789285),(1485,12392891765746731415928840),(1487,29319439849515605435990060),(1488,1616826354777866278),(1489,27179884620),(1490,3579010654109580845060),(1492,1873511190358032392),(1493,9076694401208206639236),(1494,19647332235249081641074710),(1495,15385134050509878386741),(1496,1950087779065298964),(1497,9335137996365948010660),(1498,1441187618913247257),(1499,138554573168781),(1501,11437373174605322559513),(1502,1135039063399170237),(1504,1253463),(1506,126035018141776923609833493),(1507,1040432131183288470),(1510,98967322140813),(1512,131957436039345),(1514,7261914757906635710466344683380773),(1515,3320765255824324354092),(1517,1842018980395655174),(1518,2793783),(1521,15385147558008279416877),(1523,13134536697925339783204),(1527,131957435982001),(1528,1400686561704026167),(1534,13577362146732874113072),(1537,255043456596755788029891911700),(1538,1396149423549374502),(1543,12618036865013211799574),(1544,13134590742770001485897),(1545,15385147574503101579341),(1546,3209981195393813356548),(1547,1657386790648406055),(1549,7464233777429770628539699872514124),(1552,391854952915779628),(1554,59152836562759460663617828604738912300),(1555,139104395649193),(1556,30829305680793252013326340),(1558,210469454010749894714980565017),(1560,13577312605487772540976),(1563,309517956776577237110430744620),(1564,1044931881915957381),(1565,1153060608667254963),(1566,116551789518869),(1567,3542193746401240399948),(1571,11437373172956055117849),(1572,1071983720276615337),(1573,30830929165428868883472390),(1574,11437445230550093045801),(1575,1720443784716410942),(1577,4612194981816908103728),(1580,1657386792527601711),(1583,12101528030949210136644),(1584,1337602078235050020),(1586,13577366650333441073200),(1589,123708884181126),(1590,1441187618107940889),(1593,1603336999258267693),(1594,1842007985816510510),(1595,4612122914324849532953),(1596,11806353092076257017881),(1598,1711436585126027349),(1599,135802303979684),(1600,10920801280799883427865),(1602,267425577478541107113669074969),(1603,4612194981814492127285),(1605,13208377720165559361609),(1606,37783101313563211451580452),(1608,15384967400829514850329),(1609,10921215625709966663705),(1613,4612194981816908169281),(1614,37783101291024319976538160),(1615,12544240880419607224340),(1616,17531453733450004876681220),(1618,1387177408666705956),(1619,1396149973305188390),(1620,126034243319974085320417305),(1622,106397573627091220791820296),(1623,1107989974220161063),(1624,12101424440460393652249),(1626,208915598770267),(1627,1711436585125765173),(1628,7707625167041774001019491640000556),(1629,309519165997544756920166375479),(1630,11806479219254303899693),(1631,1657386792661942317),(1636,252556392626012362523747344390),(1637,30829748429675369062522886),(1638,222105711403052),(1639,15385147574503235821645),(1640,1612356293946564646),(1641,126037453485803870320500809),(1642,10330568516986596392967),(1644,1012738319093439253095324467204),(1645,224306211176524),(1646,14020088513049668362285),(1648,10330361342607443001351),(1651,1711436585125814331),(1654,1720442135247331383),(1656,10330505457795518857223),(1663,1783494178157273166),(1667,15237573608719084118071),(1668,13429734148748914294845),(1669,13577312604387119996969),(1671,88521356869648),(1673,106113677393950),(1675,9445746381771073093791),(1679,3763586205429203845164),(1683,824246153117745284),(1684,79169199546393),(1686,1603338098971279396),(1687,8855247886883912065045),(1688,98966247743509),(1690,7121262956101197283358),(1691,1031427681043259561),(1692,886453927976558133305177079814),(1695,13577312601638340788271),(1699,1040435979809603753),(1703,1842018978516606982),(1706,1720442135448633391),(1710,83568588398613),(1718,10773348932546904498180),(1722,247614305129878419112022188052),(1726,1107986125795016852),(1729,86871619854360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161c0148c270725 0x2d4a014c7b30132 0xa7c4b4825b0826 0x1ed2048c4ed094e) (w 0x1ecc4e880298052 0x24ec3a08418824f 0x320adc76f0ee2 0xe6c5658959081e)) (q (w 0x13b425388b714b2 0xdda0b0cae30bde 0x15341008a390b46 0x10ec22281610312) (w 0x1e1c09580d282c3 0x4dc044847d1062 0xddc47187c50722 0xedc1d98bb70ef6))) (q (q (w 0x1d2451c85a30176 0x80410188e913e6 0x6ec0fc81890a9a 0x2643d88ae30bde) (w 0x13b4253806d02c2 0x26c32589d481a7 0xd2c006825b0b32 0x3cc248859b089e)) (q (w 0x2824411409b894e 0x90e3f388390f0a 0x40c30a877712a5 0x90c21086e50c82) (w 0x7541fe8125034a 0x130401283ff0a1a 0x281c1dc89930b32 0x26c21f8a290122)))) (q (q (q (w 0x25140de833503ba 0xe6c2728acb0e92 0x58406988b714b2 0x129c03680990b36) (w 0x2b8c2f7812709da 0x24607980290f66 0x10e27680430689 0x264c04dc4830f29)) (q (w 0x11344e640d38882 0x10540048a07024b 0x6f40ee859901a6 0x22dc1cd839f0e92) (w 0x58404c859b153a 0x17bc253806d0086 0x1fba069c4ed15c6 0x76c0af839b000e))) (q (q (w 0x166c54888e3128a 0x27520eec4ed094e 0x1394148828f021e 0x22dc52c839f07aa) (w 0x166c1a787490376 0x13b4253806d0132 0x96c0218ae30bde 0x23a42a7410f84b2)) (q (w 0x43c503890f0736 0x264092844f03ba 0x1b402181610922 0x13b457185ef094e) (w 0x28a4272410f81a6 0x244069810f126a 0x1b409380290086 0x1ecc27684a70b36))))) (q (q (q (q (w 0x10e2fd87bc8053 0x58c3b0409195c6 0x3182069c21b10f2 0x86c0698c810afa) (w 0x34e3d887b5057e 0x16ac13888a50b8d 0x20e469782bf021f 0x43a092c7b1103e)) (q (w 0x208c087c2bf0156 0x1ec43e280d31026 0x10fc3e281250f26 0x143447181370876) (w 0x34e04c84411522 0x1e5c3f1810f0fcd 0x24422087c501a6 0x10ec09b850d0f62))) (q (q (w 0x34e47180991522 0x2ac04483ed0f11 0x1e8c41988270d2e 0x80c21e88491032) (w 0x25fc0e081f914c6 0x14ac1d085b70822 0x1ec40488441094e 0x8c21f843b179a)) (q (w 0x26454881db02be 0xdcc1ab84ed11c6 0x2ac17a40d381a6 0x20643d188330f12) (w 0xf54044843d0fd6 0x62455789770a8e 0x8c06984e509be 0x2f340ed815f0876)))) (q (q (q (w 0x166c54888e3026e 0x24404c87b1094e 0x2892011c4ed0882 0x209c10d8061134a) (w 0x1fac42488190f46 0x137c0b38357087a 0x129c2cd8b3d09c2 0xcd404884ed0882)) (q (w 0xfcc1a840d38046 0x108421282bf0806 0x2ac35f88af1202 0xafc333410f9092) (w 0x22bc4808421084a 0x13940b38a250cba 0x43c658838906ae 0x2ac03081630e7e))) (q (q (w 0x1e8c41988270436 0x10ec3f588491032 0x129c2cd843d087e 0xcd4069853509da) (w 0x2643d884410046 0x8e3d980290122 0x34e41e84950bfd 0x9ac286857d10f1)) (q (w 0x4dc30e87650982 0x10842e686e511ee 0x13bc15f80ab0802 0x127408c87b51b06) (w 0x1664148828f15c6 0x240de84150b7a 0xf4c19a83530e92 0x31ac0ee839b073e)))))) (q (q (q (q (q (w 0x2643d884430892 0x13b4270818d09be 0x2443de84a70b36 0x1ebc50487c2821f) (w 0x75404487b70ef2 0xbc01284c10a1a 0xf3c1ea8749140e 0x129c2cd89770736)) (q (w 0x7741dc833509da 0x22622484430132 0x6ec4f983b70e91 0x11240ee808914b2) (w 0x22604c84ed094e 0x43c04485ff0845 0x2443e284ab098e 0x2263d980290046))) (q (q (w 0x1afc15488a70711 0x1fa40308c910cba 0x43c19a81dc821f 0x110c2248831104a) (w 0x205c3d0883d057e 0x24404c87b10112 0xa43e287b30046 0x22422586d28113)) (q (w 0x20f2044c0290122 0x222048c7b9000a 0x1ef2011c02303e6 0x8e0148023146a) (w 0x24941a28a6104c5 0x1ecc0118c49016e 0x1072011c4a709da 0x166c38684e117de)))) (q (q (q (w 0x349a014c18509ee 0x1c40e88a3700d2 0x1a62ca8d47030a 0x91451d835500e5) (w 0x61418f80690602 0x2a746a3854f0736 0x8bc0b240698b2a 0x38449b40718d62)) (q (w 0x1a461c8905001a 0x11342cd8445030a 0x10fc11482af0892 0x1c2034c4f70052) (w 0x6bc04b81d103ee 0xe44078800d1206 0x351c03488f506e2 0x10fc11480290b2a))) (q (q (w 0x13dc157844d0892 0x10dc2a54029830a 0xa5c14a85950e1a 0x1a627b81850b36) (w 0x1782038c78118f1 0x28dc2ff852f08e6 0x291461c831f0aea 0x166c21d843d06da)) (q (w 0xe7c1cd82af030a 0x16545e3858f149a 0x1a41008a590e1a 0x1ce27b80230052) (w 0x1e84412812d0df5 0x34c24a88171086 0x1f5a044c2070bfe 0x34e41f80b78916))))) (q (q (q (q (w 0x18e4431820517ce 0xcec20088f281e3 0x11a43b588f2821f 0xcec087884310be) (w 0x3ec069820500ae 0x188c40b40f181e2 0x1f4c08787ce81f7 0x34e06980f10242)) (q (w 0x3ec06986230f41 0x74400683010062 0x9cc04f8097026e 0xefc0a987b9015e) (w 0x110c5e380bb0942 0x15d404485ed0f8a 0x1cc2cd8185063e 0x293452c870d0b2a))) (q (q (w 0x1a416e85350402 0x13dc0118029055e 0x1edc33f893881a7 0x1a410382dd1a62) (w 0x17b43e287b1057e 0x1ee427b8029055e 0x16ac47640f18886 0xb7407888430a1e)) (q (w 0x17b43e2820700d2 0x1ec427b8029055e 0x3ec40a40f18f7e 0x22422180d301e2) (w 0xabc0c2859b063e 0xa4034853505ba 0x1ce03984f70046 0x28dc0ec83210115)))) (q (q (q (w 0x59415380ae8113 0x38404b80890382 0x6bc01f8077001a 0x6140398c390356) (w 0x29341ea8547055e 0x29643868595178e 0x8c01480690402 0x9c035403f89ee)) (q (w 0x8ac0d7800d0e22 0x36c082810701ba 0x2f1c01f806701b2 0x151c1ea870d0b2a) (w 0x6141008a4d14b2 0x8c014806909ee 0x9c0438710807f 0x41c5d5822b035e))) (q (q (w 0x19c06c80db020a 0x7cc2ff4027830a 0x13dc157831f01e2 0x1ce2033c59b030a) (w 0x3ec40b8815092a 0x25c473806780ce 0x13dc157831f01de 0x1a42ba859b030a)) (q (w 0x27ac033406b8052 0x17741808bab0042 0x61418f806b01c2 0xf341e98027055e) (w 0x1a4024843706ee 0x19e2cd84f70052 0x1ac400f849d0269 0x227c00680e10112))))))) (q (q (q (q (q (q (w 0x9c0338c390356 0x1a415781850b36 0xddc1e983cd0736 0x12401484f7086e) (w 0xfc47a838f10fe 0x1ecc27b8023030a 0x9e5d181b2803f 0x23dc38c876512c5)) (q (w 0x7c3d740298dc2 0x1261608670807f 0x218404f813712bd 0x19e19d88630ada) (w 0x143c19d8029193d 0x204c55f88148053 0x19c5d4406b9036 0x206c409881500c2))) (q (q (w 0x4dc3bb8b9a80cf 0xccc4fb811d0266 0xc142fd831b0596 0x2b1c54f829b02ce) (w 0x2c04f825311f2 0x192c3da407381e6 0x2474165806680ef 0x1dc05d80970172)) (q (w 0x7c2cd80730752 0x8c1298a9301e6 0x19e04f87b30892 0x1ac07783a90595) (w 0xad400480071afa 0x257c13a89d7026e 0x7c2cd843d00ce 0x8c1298a9301e6)))) (q (q (q (w 0x1e22187b30892 0x1edc3dc833b10c1 0x67432e88630f7e 0x27c409b829702ce) (w 0xc2412985bf12be 0x100401440678436 0x1efc3dd87b70f72 0x110c033809f087a)) (q (w 0x166c0118449000e 0xa63d9891d056a 0x1efc3dc893906d5 0x59c512865d115e) (w 0xa405c80970536 0x110c033809f0f6e 0x8c2cd80070436 0x11241298a9301e6))) (q (q (w 0x1e00f87af0f66 0x1ebc3dc806f07d5 0x1c3d884430f7e 0x1e00f80231526) (w 0x1c3e2843d0649 0x20540378812800f 0x110c003401f9036 0xbec55240078f86)) (q (w 0x19e24a87c48053 0xc5c4c3817d0345 0x4fc34f865d15b6 0x13c34c406b8436) (w 0x86c41185fd0e96 0x31e2039c12d027e 0x1b442588ad70d46 0x86c09683e900c2))))) (q (q (q (q (w 0x21e03787be80ef 0x11043c940898f6e 0x23ac0d287588117 0x4fc030819f0cba) (w 0x59c04488351046 0xbf43d88247052a 0x10ec21f8afb1326 0x1ecc01f808b0a8a)) (q (w 0x1dc08140978046 0x4b425887b10c7a 0x1de0308815003a 0x1ca069c01d0f61) (w 0x23ac288867d049a 0x4fc055806b0776 0x204c00e812d0f62 0x1ac03780d280d7))) (q (q (w 0x22c21587c3098e 0x25c01f8023087e 0xf243d840738876 0x1cc40d8829003a) (w 0x22c01f842b0046 0x208a039c097087e 0x10ec039883500ee 0x1f0c011843f012e)) (q (w 0x1ce045803f0856 0x184096821b1379 0x2ec09f819b00ef 0x36621d8834812f) (w 0x24543d887b7012e 0x10fc039808b0f86 0x25204bc03f0046 0x1f344ec8139007a)))) (q (q (q (w 0x4b410d807708b2 0x184037881b0fae 0x1ac41440778156 0x1dc069406b882e) (w 0x1f0c263809700d6 0x3a405d808b0856 0x8c21f87b300e6 0xa4165406b807e)) (q (w 0x1f3a014c253123a 0x11e03780470246 0x20bc037843b1075 0x11c164407790a2) (w 0x2ec21d85ef1532 0xf4518404781d2 0x1cdc49589bd03c6 0x1edc09f83e900c2))) (q (q (w 0xaec16180bb098e 0x10fc02380770dfa 0x8c3e1803f0116 0x291403580290f62) (w 0x1f42023c7b300e6 0x48c3e7806f0876 0x1ac01487b1008e 0x1cc074843f148a)) (q (w 0x2a6401f808b0f66 0x1ecc011807301d2 0xfe3ef87ba8053 0x1ef2014c0290e65) (w 0x336a003c029000e 0x2243c940298a66 0x7e00f879a808f 0x1f8a035c0470f71)))))) (q (q (q (q (q (w 0x28d40034073803e 0x236c1fa40778f7a 0x17941ac8d4f0db2 0x1c643b289dd161e) (w 0x4a437088f71366 0x109c6568ba28113 0x1f1204ac061025a 0x1c2c04a4097864a)) (q (w 0x18fc32089b30d4a 0x278434240db8c7a 0x25206ec061134e 0x18044d188b30d46) (w 0x29c06d80dd0cc6 0x1a04ac3430142 0x1c4c080db9432 0xa7c2b484b681bb))) (q (q (w 0x1dc00384f300da 0x3be3d98a3301b6 0x8c3c98c7701a5 0x3c606e87af00ee) (w 0x28cc129815301d5 0x3ba075c7b3030a 0x1e54077ca530b2a 0x3ac3d8848318ee)) (q (w 0x3743d98077030a 0x3ae50187bb01e2 0x3c607589111049 0x184096813f0129) (w 0x1ec406c8095857e 0x3ac01184c7003a 0x1e4c3d7807701ba 0x25406940d981e2)))) (q (q (q (w 0x36441f87a10fd2 0x37403b8023098e 0x241c006402381e2 0x1f4c07080e700d2) (w 0x61400384f30452 0x3bc3e840698f66 0x61424180690876 0x1a607587b300ee)) (q (w 0x1a401184470f71 0x17ac3e2402381d6 0x1e011800701b6 0x1e003847d00ed) (w 0x1e00381cf00ed 0x1ff2011c21b18c9 0x126a034c59b09e6 0x29642a781990736))) (q (q (w 0x89c0d54077894e 0x159c26040958302 0xd345de842881b3 0x36e25384c111c6) (w 0xe5206ec2df0a75 0x38627b84a71212 0x1d2075ca051971 0xe405240ef8e66)) (q (w 0x1994435884a8073 0x3ba052c7670eb6 0xe414240ef8116 0x2d4a01cc249050e) (w 0x283a078c5b904ba 0x25dc52c8bd109ba 0x41e21e87bc820b 0x1a4c5ed8cff0cbd))))) (q (q (q (q (w 0x43e4578baf0d2a 0xba431a853f0749 0xa2a08cc8770436 0x292a091c2870d8a) (w 0x3092092c50f0676 0x143c36e412798e6 0x278a09ac5ab0676 0x153403b41538586)) (q (w 0x13b4003827d0b36 0x58650888e280ef 0x27120b1c2750f61 0x5962328a47056a) (w 0x5f64f984e713b5 0x6163f2833b0fcd 0x18dc33288d31241 0x2c4378869d0eb6))) (q (q (w 0x100417480cd1682 0x1d0435d89ec8313 0x1a8c45c886b129a 0xc5c01b869d0d42) (w 0xb9c10d80cd0242 0x48624587ac806f 0x1b220c6cad50f79 0x1a3c490419999fe)) (q (w 0x1c07780cd0d4a 0x1b940448aea8337 0xd7c4e18cff136a 0x2a4051886d06b2) (w 0x17940b782ea8113 0x199417489c6833b 0x8a0d1c00701de 0x1c743a387670986)))) (q (q (q (w 0x3bc10d819d0346 0x28045b3419d800e 0x86c077819d1676 0xba4091419d8a1e) (w 0x21bc30082c116ce 0x18e431b863d1496 0x1c066819d0b16 0x48e287821b01de)) (q (w 0x18e431f88770335 0x2d041bf85648337 0x68c20486f10e8e 0x1c077821b160a) (w 0xb320cec33f0a1e 0x66c2c5819d02de 0x1c0668123067e 0x20e40bc883501de))) (q (q (w 0x234c3018b668247 0x46608c865c8337 0x1b143fd80a519cd 0x21ac63e83c6814b) (w 0x18e431b88771686 0x5bc05280a301fe 0x66c200813b0342 0xf041c240a5819a)) (q (w 0x4ee39e86bf07b6 0xdbc2de81bf0095 0x281c12b839d16a6 0x9f411c84a7001a) (w 0x250a025c59b000e 0x6765a4877f162e 0xb820d1c4771115 0x1a943af8c790422)))))))) (q (q (q (q (q (q (q (w 0xba431b863f111a 0x2fc0d141af825a 0x68e09681af12d6 0x1bac14588a71681) (w 0x33b43ba876f0cca 0x1c07780cd05d2 0x6bc0f58774835f 0x3bc06682e919da)) (q (w 0x1eec3da81af800e 0x28d422741bd8a6a 0x5820e8c0ef01e6 0x62a0b0c4ed094e) (w 0x1f1407085ab037a 0x113c0e88ae30bda 0x3cc003827d0b36 0x62e27687b101de))) (q (q (w 0x17520d7c5ab035d 0x2374270835702ce 0x1f1417481af0a6a 0x20cc40c883d0122) (w 0x1c2cd818b0892 0x41c27684a701de 0x1dfc5a489c08317 0x19045ae877d15ee)) (q (w 0x6be17486a70cca 0x2204378874713d9 0x353c07c86bb01ba 0x13c10d8401019a) (w 0x944085861681bb 0xf1c4e186450dd2 0x11a42308cff0cda 0x187a07cc401019a)))) (q (q (q (w 0x1acc4038923032e 0xf1467380f88217 0x21dc3a080231a16 0x11841e386e90dda) (w 0x13c06e810b08d2 0xdc08c819b014a 0x1004066850f0436 0x199457b85a08047)) (q (w 0x1004676802b0eea 0x63a01bc2e90b56 0x312c610803103c2 0x333c34e814f0392) (w 0xa2c344886f10ee 0x131c29a84e302ce 0x122417485ab04fa 0x1dd2027c357090a))) (q (q (w 0x13c67680370e1e 0x8c2d582e90312 0x13d41be84c70fd6 0x1c06687c5108a) (w 0x24400b80ef107a 0x3cc40c844f107a 0x8e083818b01de 0x334030808909a9)) (q (w 0x26d201bc33b0802 0xd6420089390b76 0x15f4014404f86be 0x33fc36480370a4a) (w 0x353c4b689c30cae 0x33426380a90146 0x19941af83590802 0x1c077804f0dca))))) (q (q (q (q (w 0x135401d87ae8053 0x1c07783eb0052 0x21b40e584788053 0x27744318861024a) (w 0x2a419d86ed1366 0x10c437488af1272 0x1f0a01bc401019a 0xfac0148037146a)) (q (w 0x169a014c00701de 0xde2cd84f701f6 0x353c24288db0731 0x23dc38c8765161e) (w 0xfdc1ac804f0dc2 0x100435f86e91682 0x22bc027403b89aa 0x1f8c030803b10da))) (q (q (w 0xa44098991006e 0x112407780070802 0x218415a8a568053 0xcec43181250ada) (w 0x227401487ba806f 0xfdc6aa8cc88053 0x1db465e828b050e 0x16ac34f86890dd2)) (q (w 0xa43df403b85d2 0x8e083818b0046 0x20c40918a351065 0xa641984491046) (w 0x21dc32889a1028d 0x179c25a803b0732 0x143c2d585810b06 0x218c2c0850f1152)))) (q (q (q (w 0x188201dc5830076 0x49c29a8c110942 0x339c62c8ced081a 0x1d043ba8b271342) (w 0x1a34332886310ee 0x121401d82870d12 0x16ac174850f0912 0x28d42f688390f8a)) (q (w 0xa43f384f70b4e 0x20d422480cd1046 0x8c40a88331062 0x166c263818b020e) (w 0x205a011c0ef000e 0x8a014c819087a 0x129c4a4402386c6 0x139404084e08077))) (q (q (w 0x13045de827a809f 0x12c0ae866b02c2 0x12e11c843306ea 0x1f0a040c5fb0a11) (w 0xd641af89c30332 0x135443680a90146 0x1004077800700c2 0x7f43e280810676)) (q (w 0x17ec57180690566 0x1ebc3d880230f7a 0x8c3de85fb0566 0x1ee43de84490f6e) (w 0x10f43dd87bd0886 0x12c22740238f7a 0x3cc003827d0b36 0x1a4011849101de)))))) (q (q (q (q (q (w 0x2b8c2f784ed094e 0x272c027404b8f62 0x1e1c3a3812f0476 0x11dc20d87430aba) (w 0x1d7c17987d308fe 0x56c1f485e90906 0x36c42185ab026e 0x14d4025843b0f8a)) (q (w 0x13b45718ad50bde 0x64c00e8061094e 0x8c07780070b36 0x1ebc3d8806906fa) (w 0x1f0c23281348097 0x11c43e280690046 0xacc07087b90f7e 0x23343d8806908e2))) (q (q (w 0x11f4011404b8096 0x18aa025c04b009f 0xe6438183371276 0x11bc44d89990d76) (w 0x11fc1f4812d08ee 0x3014064817a80d3 0xe6446f86590542 0xc54448820f042e)) (q (w 0x1904352870b03de 0x21bc23f80690c7e 0x1a609682e908ee 0x2b52040c3e301dd) (w 0x8c253815501b2 0x13dc2cd87b10b4e 0x24602787ba8113 0x12643dc83df0345)))) (q (q (q (w 0x27ec67687731166 0x1c3e2894b0b56 0x2b5429a80ef0096 0x1943e140a58046) (w 0x20421d837d014a 0x3bc048842b003a 0x12c3da80230f62 0x284c5c3401d8f5e)) (q (w 0x287445f80bf07be 0x19ba040c33b1436 0xb045d180af03c2 0x184c31882b50572) (w 0x20404f87b50f8a 0x259c3df86b71296 0x12c00380890e6a 0x166c3d8802301de))) (q (q (w 0x11bc3a64089803a 0x18dc35e86ff0bae 0x1f0c3df80690676 0x10ac0c984c70f72) (w 0x7404487330876 0x1ed400380ef0046 0x176422740698096 0x17fc03484a70076)) (q (w 0x8c24880ef01e6 0x1ec42d3804b06fa 0x22400e84f70b36 0x13c3b187b6803b) (w 0x2a427c401d803a 0x1d7c00340238146 0x1564516403b8a6a 0x7bc23f8217041e))))) (q (q (q (q (w 0x4b423b8b170932 0x12e3b687010d3e 0x97a027c43f0f6d 0x13c0f940098012) (w 0x129c5068a9080d3 0x165c47f408989da 0x9f400e8261013a 0x13c416c4091800e)) (q (w 0x176c0be85e10bde 0x164404883a10a56 0x13b4253801d04c2 0x33b440a409195aa) (w 0x18dc475888d0cfa 0x332a04ec2490c72 0x246c0e382b713c2 0x1a9c33281ef062a))) (q (q (w 0x9241748ced0eea 0x16a404e894b0f6a 0x11c40f0843316a6 0x4dc2a789770326) (w 0xe84295816102fa 0x166c2638091016a 0x7413080ef000e 0x129c56a85350876)) (q (w 0x2460f984ed00d2 0x1f0c02588af0cbd 0xba409688750192 0x11c43da847f0f72) (w 0x69422d8069000e 0x7413080ef0122 0x2d4a025c1f30876 0x14ac2e983810012)))) (q (q (q (w 0x25dc0dd843313e6 0x1c13e859b0a9e 0x1a41be801d04c2 0x13b425381f30876) (w 0x2656a80910096 0x10ec034837d00c9 0x243de404b83e6 0x260f9843d0096)) (q (w 0x6fc21e854f0319 0x260f9804b0012 0x2ac4c68bdd0841 0x8ca032c8331032) (w 0x1940128249025a 0x340ab88e3066a 0x59c1ff8a2b0826 0x1dc23880071472))) (q (q (w 0x3cc21e8a2309be 0x13b4253859b01de 0x7cc21d806906fa 0x12c004801d04c2) (w 0x137c03b84710f6a 0x3bc079843d1446 0xdf427684a70b36 0x9840f9843b00d2)) (q (w 0x960258009003a 0x47431f81a501f9 0x3b414481170d1e 0x2d4c21c82ab0176) (w 0x16e401282b101e2 0x1dc1ea81c11456 0x137c296816703fe 0xe6c51180891472))))))) (q (q (q (q (q (q (w 0x129c276804b0012 0x984079827d0b36 0x3bc003801d0492 0x10ec21e806906fa) (w 0x5ac0f9400983e6 0x267c4ef840a804b 0x3244e18a130097 0x92443a8b87017e)) (q (w 0x196055808108c6 0x1572025c0570095 0x14f428981430fe6 0x149203bc6cd137e) (w 0x261431f80510d1e 0x1dc32a8a7d0ff2 0x19417882f30096 0x924040846308ba))) (q (q (w 0x1a22032c3e90156 0x270c29284050bea 0x22f203bc65514fa 0x18e4678408994be) (w 0x26fc6548a7d00ee 0x92417882f3058e 0xe32048c1430156 0x324028888712ea)) (q (w 0x11fc608876a813b 0x1a244578863193e 0xe343608c16814b 0xa1c4b880f71852) (w 0x24404e80a515ee 0x2ac044806507d2 0x19604481450492 0x92440d8991103e)))) (q (q (q (w 0x2e92048c0ab06fa 0x21d4040804b08c6 0x92409680ab05d2 0x18fc3528026813b) (w 0x2e1c53e8a13133e 0x22fa052c0bf025a 0xfa40528463066e 0xba443a809d109e)) (q (w 0x24204ec0ab025a 0xdf4079809d003e 0x1fb40c28064803f 0xc2405582490fe2) (w 0x1a2032c37d003e 0x740128009010e 0x7c238806501de 0x10ec00480250ae2))) (q (q (w 0x742df806903e6 0x7e263800701de 0x1a8c45787410b19 0x26fc0d9820f0d3e) (w 0x2fc0648a7d0c1a 0x9244cb8875056e 0x3552032c2e90156 0x10942bd8bfd11ae)) (q (w 0x1b32043c33b193e 0x305c53e85b107c2 0x246c5af8d550b96 0x199444689b30e82) (w 0x21c37286db0dc2 0x2ac19d8089028a 0x3fa043c2e90492 0x144048c68f0c7e))))) (q (q (q (q (w 0x92453e807716be 0x26fa03bc06f0156 0x19415b830f010e 0x2ac04481450286) (w 0x30a2032c33b0492 0x246c5af8af70192 0x32a42818689041e 0x2064174807700ca)) (q (w 0x1fac0448471028a 0x2114424806f0676 0x940558571003e 0x1c00e8249098e) (w 0x10f403485bf01de 0x12a004c00903e6 0x3d4144401f814e 0x196c475886f0eb2))) (q (q (w 0x18412489a70cba 0x12e03f8758804b 0x260a032c2b7132d 0x1fec53e828910e2) (w 0x1f12034c249137e 0x2fc45af40778012 0x21bc217407f8b56 0x92403c88690cf6)) (q (w 0x2261be84ae810f 0x15605380550095 0x114c04ec33717ad 0x17a402d842508fe) (w 0x19ec341888d11ee 0x16ac4dc813704da 0x2b5429a83690586 0x1c12484a709da)))) (q (q (q (w 0x22440984650156 0x16e00e80ef18ee 0x171423b82f3186d 0x14d42d5847f0bd2) (w 0x221a052c00700da 0x100c3668bd714fa 0x11fc2e285850a32 0x23dc3b286650b56)) (q (w 0x1a2c0a182490816 0x2ac58f86e50c3a 0x29425080af88ca 0x23dc3b286db111a) (w 0x21a415d868b0286 0x204c58f86e50c3a 0x1194055808918ee 0x13dc00e800701de))) (q (q (w 0x31dc02d881b00e6 0x7407780f3082e 0x16e0b580770112 0x1ee2025c0610095) (w 0x2744e9407380de 0x11944038be3084a 0x1ee445782490156 0x19943ba85e908ee)) (q (w 0x2762d5868910de 0x1ee41b482c3137d 0x104c006800f14fa 0x2ec17982f10872) (w 0x59c04e828912e2 0x4141df8a2309ca 0x92413080f3030e 0x1092007c5350922)))))) (q (q (q (q (q (w 0x21dc1a0868b16e6 0x3fc31c88eb115e 0x332c3268001006a 0xda416180ab137e) (w 0xbc43dc85ab08ca 0x2ec143828905e6 0x131c1df8307013a 0x629a81930492)) (q (w 0x6ec01ac46d0129 0x136400088b717a2 0x1c2cd800f09ae 0x22400e826101de) (w 0x627b843b00ee 0x6ec0c082270069 0x1efc05787b6801f 0x2d6201ac7b90942))) (q (q (w 0x25613082b5034a 0x13dc000803500d9 0x3bc03b8007003a 0x615980890876) (w 0x115c04082b51641 0x6943dc87bf13f6 0x17e411f84af04c2 0x7403b843b0002)) (q (w 0x1eba000c00701de 0x233a01ac7b9008e 0xd2023c87d10b2 0x10ec00e80f30002) (w 0x1eb2000c0ef0112 0x40c062805d1a1e 0xd6184811d01fa 0x7413083b10981)))) (q (q (q (w 0x1b627684a70112 0x171409b8bb10ecd 0x1b42d5850d1372 0x13b425380070492) (w 0x7407780ab15aa 0x64c0b5806d88ca 0x206000843b00ee 0x2f4431f80350651)) (q (w 0x9b41cd8683149a 0x242409b82b5140e 0x1b42d589b906d2 0x1c12480ab08ca) (w 0x10ec00e80770012 0x13b425380ef0112 0x10ec3dc800115aa 0xe5c03687e6813b))) (q (q (w 0x166c040809d0bf2 0x1edc000843b00ee 0x1eec083808900b6 0x18dc01e861e8003) (w 0x32402881010e6e 0x15940f3866e807b 0x1d0436f8cb70aba 0x1a2434688eb10ee)) (q (w 0xed40a9405b8a1e 0x7c06686fd1256 0xe0c525406d8492 0x194c292868900b6) (w 0x3f402889b70c1a 0x92400f850f0202 0x15ec2d682a28103 0x292c36f8a750672))))) (q (q (q (q (w 0x18e431b88eb10ee 0x284040409d8a1e 0x1b4066809d01fa 0xa240f48cca8103) (w 0x21cc07e863710de 0xe12480030142 0x26a460883db01d5 0x30a41af83f7007a)) (q (w 0x311c14481e9196a 0x218c43b886f10d6 0x143c06686390c6e 0xf60368249003e) (w 0x1a2402d886314ed 0x26dc30686530a4a 0x40407e805104ce 0xb0c15d8003007a))) (q (q (w 0x131c00f806d0102 0x3bc00080cd0492 0x12bc287801d000e 0x7e23e80008007) (w 0x1f9c01ec0ab07a1 0x1fac25384ed0886 0x74124859b0fda 0x1c0778001019a)) (q (w 0x334124803c80b7 0xec1618668807b 0x18dc475888d16b2 0x194c4db80fd0c72) (w 0x12b427080310a4a 0x311c144816703d2 0x74124859b098e 0x4066842b0112)))) (q (q (q (w 0x129c27b800701de 0x20542fd83968063 0x166c15f87bd0886 0x14c4260403b803a) (w 0x256c0e1813702c2 0x144050803b0ae6 0x23ac31f810101fa 0xf401886890d1e)) (q (w 0x33400482490b36 0x42578553000e 0x7c02d84f701de 0xc6253801d0006) (w 0x1cac05584431069 0x3bc00080cd003a 0xc3405b403b800e 0xad415f881b0bf6))) (q (q (w 0x16c01888450076 0x4001801d003e 0x182c08883468063 0x1d5c09e86c70812) (w 0x26fc33787ff0c8e 0x21bc1448169188e 0x11aa01dc249019a 0x1bd425283dd1362)) (q (w 0x2844e1860d0c1e 0x1cac09e85c90a2a 0x32942d78867196e 0x9a4068803b0576) (w 0x23ac43b886f0e16 0x40431c86370c82 0xc257803100c2 0x40668249098e))))))))) (q (q (q (q (q (q (q (q (w 0xe00e800701de 0x101c4a78359187d 0x1aac68383490716 0x28430684db094a) (w 0x2d6409e85c90a2a 0x32942d78867196e 0x9a4068803b0576 0x23ac43b886f1366)) (q (w 0x92431c86370c7a 0xbc4623403180c2 0x18b4357403d90de 0x16e23d845f129e) (w 0x1724379888308d5 0x26b42ad81a080db 0x1b426d835f02de 0x32dc2e4851500b6))) (q (q (w 0xf43ad865b0d7a 0x260c03082bb0b5e 0x162c05380a1019a 0xd7c1c5403d8062) (w 0x68437b86a91386 0xec3fd865b0d7a 0x24a4640403b80c2 0x16e109813904d2)) (q (w 0x29c4c180a10075 0x16c018803d0b16 0x1c2638249019a 0xc600e800101de) (w 0x2eec03f85571261 0x16ac06682bf01c6 0xaec1798d1e8077 0x21c6ba85850586)))) (q (q (q (w 0x131c05584011112 0xf62d580cd0492 0x10e2cd8043072d 0x10c3f384430fd5) (w 0x1c00e859b007a 0x13b425380ef0002 0xf401d87b4807b 0x1c018801f0f7e)) (q (w 0xc60778001003a 0x222434486830745 0x33405584010972 0xa240b3832e807b) (w 0x3c2a980cd0492 0x13ba007c2610956 0x1a244758095061a 0x166c2fd803d001e))) (q (q (w 0xc08e8007003a 0xc428780ef0002 0xb0c151400f8f7a 0x21c36d846908c2) (w 0x2ac2008c9f0d92 0xee01d8814807b 0x1c2cd800f007a 0xc400e800101de)) (q (w 0x3e00f87bd0886 0x166c01e84430fcd 0x400e80ef000e 0x3c3ed800f0062) (w 0x1c6a007c0010856 0x1f9c25980ab1112 0x7c3f58443030a 0x3bc00080cd0112))))) (q (q (q (q (w 0xc4287801d000e 0x1a01ec00f0942 0x400e80ef0076 0xec2fd82b28077) (w 0x1284642803d0886 0x4018850f001e 0x7c3de80ef003a 0x3c27b87ae801f)) (q (w 0xaec05087fa801f 0x9402d80550096 0x924018800f0dfa 0x1c0778001019a) (w 0x1f142578003003a 0x3e3e180038012 0x9616185070b8d 0x15dc0478ae303bd))) (q (q (w 0x1f9c294824107f6 0x110c044800901de 0x332a004c04d0bee 0x21a417882f30586) (w 0x1a3c3418c470512 0x14408e80091112 0x131c2c580ff01fa 0x7400380cd0492)) (q (w 0x69403b80ef0002 0x110c077801d04c2 0xfdc244810e8013 0x1ee40558401193e) (w 0x18e431b88af10d6 0x7426384430012 0x1dc2d580ef000e 0x3c00f87bd0002)))) (q (q (q (w 0x427987c28003 0x2c92000c4af0006 0x43e04003911e 0x261748946800f) (w 0x224c3ad83e50e59 0x128c29b850f13fe 0x2364265400f8b56 0x11fc00784670926)) (q (w 0x3e29b850f0946 0x760ac82d104e5 0x1ec200fc2250f61 0x95c3d84031958e) (w 0xf615f86128077 0xb52021c91d0f61 0x1d9c4dd404b8be6 0x5343d840558dca))) (q (q (w 0x1b613987b080b7 0x1ec203bc2770f61 0xb443d8408190b6 0x25613c87b0810f) (w 0x1ec204ec27b0f61 0x94c3d840a58166 0x2ce12a87b0815f 0x57a05ac1550f61)) (q (w 0xb5c3d840b784c2 0x3464fb87b0818b 0x1ec206cc97d0f61 0x25443d840db92be) (w 0x38655887b081bb 0x1ec2075ca9f0f61 0x2a1c3d840ed9536 0x3de5a687b081e3)))))) (q (q (q (q (q (w 0x1ec207ccab90f61 0x23843d840fb8416 0x3fe5c787b081fb 0x1ec2082cc7f0f61) (w 0x35f43d840838106 0x43e25487b08217 0x1ec2088cd370f61 0xbe43d84117851a)) (q (w 0x48e15687b08233 0x1ec204cc0990f61 0x24343d8412591a2 0x51616987b0825f) (w 0x1ec20a3ccd30f61 0xdc3d8414d82ca 0x7600e87b0806f 0x4c21085830cf9))) (q (q (w 0x441b4013802a 0x53e0648ce0802b 0x16ac2f483cb091d 0xa243778ca082ab) (w 0x15fc26641578492 0x2441444159883e 0x56e05383f88123 0x4e44b882f102ad)) (q (w 0x18043038139827a 0x4f633d868110de 0x1220abc6a7004d 0x16ac24340498572) (w 0x1600287c482bb 0x57e47588af0fe9 0x3342001c003189d 0x58634687230e4a)))) (q (q (q (w 0x5960b882e90e45 0x31320b4c7191a59 0x25ba0b0c17102c2 0x4c408c416f8ed6) (w 0x4c61068d3e8233 0x23e20bdc0cd0e55 0x2b7443e417d9582 0x60610e83ef0aca)) (q (w 0x18744bc87671409 0xf6c2ae41858b56 0xe60558038830f 0x62659681e319a1) (w 0x178204ac9f50129 0x62e2d4857912f6 0x1a2a0c6c56f1045 0x35743cf41398272))) (q (q (w 0x1e0c0b1418f987a 0x33429b87e0832f 0xcec0b486e08333 0x7b44b84169963e) (w 0x66e179886f111a 0x14dc47d888d00a5 0x44608887ae80a7 0x21720d0c9fb0f89)) (q (w 0x11ca0d1c8af10ee 0x18f20d2c39b073e 0x288408184c910ae 0x4b410d806108b2) (w 0x6f657785e88367 0x5f607c817d0061 0x1eba0d8c1b10f5d 0xec03b40b5816a))))) (q (q (q (q (w 0x3c415403b814a 0x1de23e8a02801f 0x7c2052cbc11405 0x6438980ad11f6) (w 0x1eba00cc973045a 0x84433840ad835a 0x31d418a831905c6 0x119c04641ad8efa)) (q (w 0x442041bf8a2a 0x7c5058ad283a3 0xb3c3c941d5815e 0x76e27587bc83b3) (w 0x2a085c59f0215 0x39c0ed810b0886 0x1f0a073c0a503b2 0x1ec010808f07f6))) (q (q (w 0xc04087857511de 0x75415a8a0b05ba 0x1f0418480af003e 0x3ac0c8407b8f5e) (w 0x1f12047c0af0536 0x349c2cf800100f6 0x1ee2cf8001011e 0x22b403d80170a3d)) (q (w 0x3bc694843d0f76 0x4740ec81db01ce 0x1afc17b407b814a 0x39e39a87ae811f) (w 0x12085c25d0219 0x2bc450410d999e 0x7562a1887a821f 0x1c20c4c1e70311)))) (q (q (q (w 0x2a40094071825a 0x22ac2e08bc48027 0x1ebc00b84a312ae 0x1bb439289b317aa) (w 0x1ba44318d2d1146 0xcec0028401181e 0x76628287ae802f 0x1eba0eec2310f5d)) (q (w 0x16c3d741df846a 0x7a611387ae80b7 0x1eba0f5c23d0f5d 0x14043d741ed847e) (w 0x7ce27e87ae83e3 0x1eba0d3c1a70f5d 0x5443d7417f82fe 0x60e0c187ae82a3))) (q (q (w 0x1eba0d5c1ab0f5d 0x64c0c841a98352 0x2de0c980b68323 0x2020c9c1930a15) (w 0x23f45f340818246 0xf5a0fbc4a3155a 0x5a0fcc129042a 0x2cb433a41fd819a)) (q (w 0x25b406a860c83ff 0xb940da8ae681ab 0x405287a6836b 0x61e29c81868403) (w 0x4600882e91279 0x80e050824d04d9 0x3272102c17f0381 0x82e48c8879075e))))))) (q (q (q (q (q (q (w 0x36a0c2c5370309 0x189c653420f816a 0x6aa109c21116fa 0x230210ac2970aea) (w 0x335210bc2ed0a86 0x89606583650c22 0x28fc28d81430969 0x43a113c2c30a36)) (q (w 0x21e043854902fe 0x2da087c1770cbd 0x2d4262402f805e 0x17408f40b783e6) (w 0x20ac3d387d90f1a 0x31402d80d0823f 0x1160228398818b 0x1e62114cc750731))) (q (q (w 0x2a5a115c12d00f6 0x93c152422d82ce 0x190c33481090b5e 0x6aa084c2230cee) (w 0x165404a422f82ce 0x25626284c1066a 0x8c614985750351 0x260c51280bf02a5)) (q (w 0x54c53e86f682a7 0x3c433541539306 0x8ce052879881e3 0x171211ac2bb1655) (w 0x1340d44239918a 0x35b4101404d840e 0x2e1c0b7864d1426 0x5be028801308fe)))) (q (q (q (w 0x2aea0d4c0e90f29 0x6b45bc420382fe 0x125c0d683988477 0x9b20d6c47707be) (w 0x19211ec26b0dae 0x120402240658496 0x2f211fc46308ba 0x1a8435286091166)) (q (w 0x2f411f8316817b 0x2f6055812d00ca 0xa540e182590409 0x37c0d441c38532) (w 0x6a623f804481bf 0xfa40d4815715ad 0x22bc00941a985c6 0x6d434f8a7d11d6))) (q (q (w 0x11446f845500e2 0x11745bc86730d9a 0xaf4055806508c6 0x11fc124812d185a) (w 0x232c01c401385d2 0x1961748483062a 0xca038c5910bc1 0x93435080d70c12)) (q (w 0xce4cb8315127e 0x40a032c065122d 0x23ac457860902de 0x9c019869f0d42) (w 0x118c5c380bd0c66 0x167407340278156 0x1edc0d480268067 0x76c3c98013087e))))) (q (q (q (q (w 0x117423187c30882 0x1ee401984910856 0x7c42d340138876 0x4c21d81a0804f) (w 0xb740e18ccc8027 0x35e1808706817b 0x18fc352847f0475 0xbc25f416f825a)) (q (w 0x148c46a858f1766 0x40a017c5eb09f6 0x1e4c030812d02de 0x10fc3db84411aba) (w 0x4e083801302d6 0x10fc21d802f00d5 0x1ed4073845b0096 0x1ef2017c59d0026))) (q (q (w 0x10ec017804b8342 0x1ae0b8813c805f 0x1ac0b082f30479 0x5fc14a413d8492) (w 0x14340c040d781ae 0x264c11b8c3b0ef2 0x4f43d9416f8bde 0x1edc3e0853702de)) (q (w 0x10fc2df845b0f86 0x1ee405585450002 0x4c017843b0f6a 0x1ed42f7859d004e) (w 0x64c2d3413d8026 0x17bc2ce8001087e 0xa5410185de82df 0x264c17e80e90b22)))) (q (q (q (w 0x14dc0de41818bde 0x116c0c085448353 0x18e401a83308303 0x2aec65482ff03d2) (w 0x1eb428685e3056a 0xcec29b811510ca 0x1f043d983e90946 0x6043e187b70f7e)) (q (w 0x5bc21f87b90156 0x17bc000845b027a 0x4c017843b0f6a 0x1d72009c7bd0f26) (w 0xbe28b8a05038a 0x4e009843b0095 0x4a01ac33d12c9 0xcaa009c0a5087a))) (q (q (w 0x3a417e82950406 0x22d445780928097 0xf7c11440938e02 0x7bc24c847f03c6) (w 0x1c2c4c68477062a 0x18fc320886f0d4a 0x456174812d0c6e 0x2e1c45983df0931)) (q (w 0x2eb418a8a7d0d4a 0x6b209ec2e9025a 0x1a94385849907b2 0x5be081863f0c82) (w 0xd619e87090069 0x19bc212833d01a9 0x19ec341819b11ee 0x101403440d58156)))))) (q (q (q (q (q (w 0x22bc0cd815b083e 0x2ac31c863711d6 0x1a1c0a940698492 0x354345815b04ca) (w 0x1a44c181b7017e 0x115c16182bb0492 0x30c2034c5ab0156 0x2fe29b8171142a)) (q (w 0x1c641ef8b3316a9 0x50c37088bf0e9e 0x3560b48b1f0676 0x17e02f821d017d) (w 0x263423f8039021d 0x24cc46f403985d2 0x2fe4578877046a 0x24b2087c2bb0835))) (q (q (w 0x1c6429b88ab03ca 0x1f0433288fb111a 0x1b6c370847f08ee 0x1ee43db8b1f0dca) (w 0x1efc3e18249031e 0x1320a1c0010f7a 0x253c2b1813702ce 0x1d0429b81691546)) (q (w 0x1b843e088fb1366 0xfa419d8b1f0db6 0x12c0d38294809b 0x202a025c0e905fa) (w 0x200c4028809009a 0x40a1804b101e 0x9c21d818f087a 0x12e2ce85ef0b4e)))) (q (q (q (w 0x2a643e1804d1391 0x43de818f0592 0x17bc013843d0876 0x1fda025c04b0b3a) (w 0xcdc382847f08ee 0x12c3da41438676 0xcdc0ab870a8097 0x54e1f488bf0932)) (q (w 0x63c3dc87b70f86 0x54a0abc1db0f7a 0x24a0a9c0ab025a 0x22bc01c810300a2) (w 0x1c2c38086650c82 0x120c09684ff0932 0x4c0ab804a8073 0x306a025c43d0876))) (q (q (w 0x1d040c48cbf017e 0xcec19b88fb111a 0x1bfc382847f08ee 0x266445f89af0e02) (w 0x1eca028c53707d2 0xca420d82fd1282 0x52413782b50576 0x11dc5d185170c9e)) (q (w 0x6fc04681eb08fe 0x1eb43bc804d0b56 0x4744a5812b0f8a 0x1f04241803500a2) (w 0x4c3c9800107d2 0x1ee40c787c30f6e 0x10f43de804b0876 0x8340b68a14806b))))) (q (q (q (q (w 0x8f40b0404b8262 0x1eca026c24900d6 0x14dc025804d046e 0x1f043d687790bde) (w 0x1841f480011296 0x1482028c5bf0906 0x32fc2ae833708ee 0x1afc39e8cb108fe)) (q (w 0x54c028406b87d2 0x2ac03089ab008e 0x264a028c43b0f72 0x24e15a82fd0f8e) (w 0x1e340348457101a 0x440e88550fb2 0x24c40840698156 0x1e44035804d02be))) (q (q (w 0x14dc03788210fba 0x120c02380690096 0x13603083e90156 0x115c23f8477021d) (w 0x1a4025804d011a 0x54c241804700a2 0x10ec3dc80ab00c2 0x50c45f404787d2)) (q (w 0x1e4a025c3e90932 0x41c3e187b7008e 0x19940b88138808f 0x11c01a404d8c3a) (w 0x23c457440358026 0x197a023c33b084a 0x226404640518192 0x20da034c50f1316)))) (q (q (q (w 0x1efa049c84d026a 0x1a6049853700d2 0x5c4372872902b1 0x110401a40bf809a) (w 0x2fc41a4035887e 0x13142a88ade817f 0x77c29381510362 0x39c42a41038376)) (q (w 0x7642ce87fc821f 0x20da095c0350f6a 0x4100884d00de 0x1b942a0805080df) (w 0x2ac02680bf0122 0x9243d2883500c2 0x643cf404d82e2 0x46037804d0022))) (q (q (w 0x12bc00cc0730f7d 0x1e7c6ae8168809b 0x1bc3df813f009a 0x1462ce89ce809b) (w 0x42037c6e50cbd 0x10ec2a984af00a2 0x1344e887b28023 0x4ac009843b0022)) (q (w 0x463da8035095e 0x19442a82b500c5 0xf60008837007a 0xba409e80570c75) (w 0x4f2026c249025a 0x136124804d014e 0x11dc23f889b0f95 0x20ec05581150072)))))))) (q (q (q (q (q (w 0xad403182bf025a 0xe6096803d009a 0x441b8c77021d 0xc0407480d6807b) (w 0x204424181030fba 0x13627d859d0002 0x3a41ef8ba30179 0x20142d587d112aa)) (q (w 0x31dc15f8483124e 0x10ac01c8033009a 0xe6096843b0b3a 0x208c63b80e7105d) (w 0xe621d859d0072 0x20cc07384bd0f89 0x10f42ce843b0072 0x4b40b740398f26))) (q (q (w 0x10ec01c8c3d00c2 0xe63c981070f6e 0x89c17182ed173d 0x16ac493847f12aa) (w 0x20d441d84a3057e 0x2ac06a8850809b 0x154c01e804d18ee 0x31dc417403d825a)) (q (w 0x10ec019803d1046 0x20ca01ec0390b3a 0xcc3e284bd087a 0xce3c9803d0876) (w 0x6201ec41702d5 0xf43db80330072 0x1e4c0088013006a 0x1f2008c4410112)))) (q (q (q (w 0xd7429b88fb045a 0x32dc59881268027 0x1c4c39d877114ea 0x114424487250eb6) (w 0x16ac64584a30026 0xb740d440198a1e 0x1cec1d68c5e8067 0xf8439388fb1346)) (q (w 0x2840128108806b 0x1d540f388eb10ee 0xba4071807f0d12 0xafc12480cd1776) (w 0x242c2e340258b56 0x239201cc5ab1232 0xf619381e90646 0x1cca026c1dd0381))) (q (q (w 0x15e3de80518022 0x1922031c0a50f3d 0x2622032c48b1a6a 0x1ce196833103a6) (w 0x14dc4468283189d 0x1fe05287a880fb 0x5d43a2818711bd 0x11842e182bb0586)) (q (w 0x1e4330888908d2 0x100412480cd1806 0x64023407986ba 0x1ecc2cf80270f7e) (w 0x1f0422487b700f2 0x2943c985fb0002 0xbf455580728033 0x31c2cf87ad1a26))))) (q (q (q (q (w 0x15bc44287b30176 0x2943c980010f82 0x1ee40c7801907d6 0x17ec45887c50886) (w 0x443dd8491014a 0x15c45887c48033 0x1f0464387c2808f 0x82a039c7b50002)) (q (w 0x219c017875b008a 0x14dc0c280130912 0x30f423484610b56 0x43e082bf097a) (w 0x1ecc1f58a930f72 0x443dd844300e6 0x15c00c87b5008e 0x27c50b40198f86))) (q (q (w 0x2943ce402f856a 0x1ce00887ba808f 0x2424281290049 0x1f22004c0cd0916) (w 0x963aa817b05ba 0xad4199847d1a25 0x24628f805680f3 0x2ac24580790049)) (q (w 0x1cc00c81ed0f66 0xcec02e8a5a804b 0x1efc3bc835d0946 0xabc012405d8f82) (w 0x2443da801903b2 0x17dc2fc837a804b 0x960398019004a 0x22b2004c0090f89)))) (q (q (w 0x642a980090022 0x1ecc0398057004a 0x2600c81d9055e 0x6400485f700ad) (w 0x4622488228013 0x21411280c1093d 0x10040558007110a 0x2600480730122)) (q (w 0x2600480510aa9 0x1d200cc8ad0f89 0x19e2004c00900a2 0x20ea012c2211746) (w 0x7a402640519162 0x9b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,4612194981816908103740),(2,8322211925),(3,102),(4,53),(5,116558434312327),(7,569512868974450638629460688968),(8,123709285892168),(9,124828342946553522725511241),(10,14227914836),(11,3800484190580992712726),(12,15101247612),(14,1031430429486719028),(15,103366039478324),(17,56494725369673081465992047972579450886),(18,240183339573340394393033834512),(19,140753999011880),(20,105559559422016),(21,495449840583925815),(23,57127242399285560157085718),(24,104465886789684),(25,7047205737441243488336),(26,108505261770026216487231561),(27,126035128889805807785943092),(28,114852564981803246873591868),(29,90170222338100),(30,9335043399329806295080),(31,1753301),(32,104465886683271),(33,103366375022644),(34,34155475169369098644045873),(35,13422362648),(36,1842040971433844782),(37,2515298598550724750642088180449300),(38,106115355779112),(39,1761352),(40,123709286219860),(41,1860048775423705126),(42,15938549880221713530900),(45,95118829191208),(46,569521332156141690139122933785),(47,34155954870281758073757713),(49,14227767320),(50,42539210820818770106483111925218205750),(51,1015895),(52,69521647297970637164478537),(53,69122371079414176226451591663152603161),(54,103366039732276),(55,130567383102138367604850694),(56,1139540462862303411),(59,1253473),(61,100609676443681),(62,124826203070192278257057847),(63,16107044888),(64,9076829514694921470004),(65,1031424930250530868),(66,255041945365640247503338283028),(67,9076667382909312073768),(68,201),(69,1761304),(70,4612194984565821636688),(71,125732085661053922656460825),(73,569521334664975459652079419465),(74,6896603643066257636832965005320244),(75,14363033724),(76,127008962437172),(77,86871619936280),(78,103365100077108),(82,153),(86,1044926384022028328),(87,12282388532),(88,15237402456538739040278),(89,12550823988),(90,125905154768936),(91,8892393618947298459688),(97,309514329408746014522569121817),(98,1139511322648936488),(103,279800745155142597782351831044),(104,103366375276596),(105,8412152194057900466201),(108,9076622330418150146100),(109,100616321007668),(110,139100905914420),(111,968374535332282392),(112,9076662876008936013876),(115,139104731668520),(117,1107986125392363572),(118,1031422181135917108),(119,24),(120,574473397053909695616869638196),(123,106115556671540),(124,104465886666804),(125,77378632022200064992854032),(126,9445872513898734166068),(127,1139548159443738676),(129,596757225119624655776228155432),(130,135802303840308),(133,1139516821147476115),(134,1878068120661958733),(136,1031427681042202664),(139,74659729681894429093560372),(140,1085491218207727668),(141,12101573059248096747537),(143,693315942613850076918548578326),(144,1294423),(145,1031430430359216180),(146,968374536339898420),(151,8449478085501089120308),(157,15348200035463169908804),(162,1139516821348810804),(163,126037453125510951858675764),(165,10773389486384832880644),(166,126035128835760413234200628),(167,10330424401798520537095),(170,945823972488073720587438506014),(174,945823972746265074029241401375),(177,103366039601204),(178,4501501006573352706089),(188,14228095063),(190,64684541936372975169208372),(191,100617059360808),(193,100616522227752),(196,1720571877149515823),(197,107603732989098573951705156),(198,524947026748403106550892535833),(200,1035923583015108649),(201,8855486620552901754921),(202,115154353777909426801123369),(203,1139516820543406132),(204,34155954825245762471256089),(206,3925312289969654181037755935318889187420348434),(208,138552692973661),(209,15385147566806989971524),(210,123160135106767),(212,4501514520123564228670),(213,1044931881714614312),(215,8782592869083066629900508305031193),(216,1044931881580167208),(217,279805582297348167637781389332),(220,31133049917346786107006998),(223,4612194981816639815757),(228,114859759342613973703311405),(231,1646689),(232,14362132566),(234,549495786166476847),(235,34156213174254881670037540),(236,16175145000),(246,132504104607784),(247,1441187618577842208),(248,15638241320),(249,132506789388328),(251,31133566489239492302782500),(252,122113314260270412334309393),(253,1153027619224346784),(254,31133566489239492302921753),(255,945823066383860684443074494480),(256,835608),(263,1031424929914322984),(265,122112945055167462204842022),(266,609136623999638260204197675048),(267,1720443784045010991),(274,31133049957863237821300743),(277,5608247083309310836769),(279,1044931881579380775),(280,57733181580107307199561768),(281,12214255640),(284,63140865403075183620079013154968158252),(320,37783101291024319976439840),(334,2892073),(343,17181769911),(354,2361457992901419450412),(356,116558836539476),(365,4612194981814827728934),(379,99135717629532080812924953),(384,105015642783903),(389,13245325257006199382081),(392,9445872497404247769248),(398,126454441230433),(445,123158187925568),(451,18740379517029239962648584),(460,224306412503116),(469,1711436586065436741),(478,106390084249001693230407705),(481,7140240110045289796707033200984080),(525,37783101318059662709833774),(534,1612349146651091027),(570,13208377720165357707305),(599,72),(605,10330568516987066195975),(615,13208332681419566661655),(616,2292184663154700393794776561139737),(628,1139543212245549256),(654,37783101291024319842279472),(665,37783433323421443952320585),(676,106115557081140),(695,3800421132487614603289),(698,12819341489),(713,252565763055637102942576877574),(730,10920936384940078211079),(744,1337599328449191961),(746,26297272838396777641328665),(755,13134644785966536564809),(768,3481897),(770,216055242866692),(771,89464311009554755215458329),(772,3449113),(775,224851335888900),(777,4612100385331260874784),(781,1711498158918287452),(786,1544748417559986184),(788,140753058447414),(791,732948758531360015135107252228),(792,37782658542155949306093600),(799,3514649),(800,3547417),(804,77378373619193386508279909),(806,3252517),(808,3350821),(810,3252519),(815,102762089251001896586608646),(818,3547447),(821,70126147164364328548991125),(825,222657145061452),(840,93695551328666361425813529),(851,3547457),(854,3252551),(858,5679297543922090788354788400824345),(860,3318097),(865,15385039467770273890324),(869,1896082519909613618),(870,217709342736460),(871,100062001168438),(881,6652853204897370955191805829775366),(883,819741999438700567),(893,279807697917532493240246599712),(906,277332119812184743360990658604),(907,3449189),(911,309519165776170312837313724457),(913,4501501006573151379494),(919,33853944789827131569438764),(921,1753185),(928,3481969),(936,13245217148622694719493),(937,108202661339699891323461673),(943,210014103363639),(948,10920981420936486133777),(955,900803498021822473),(961,139101174472756),(965,881501563282706316697627066372),(967,12544240884268098854917),(981,122113314206227216806109216),(1022,135256105353409),(1073,3416421),(1074,34156213174253781957345348),(1079,3383607),(1083,3416445),(1094,3383679),(1096,12986944723789791436832),(1097,37783433377478385121067088),(1099,106115691282591),(1101,123622995615123214654767129),(1102,14362312789),(1111,3416405),(1113,3514721),(1117,3449173),(1120,210015110414398),(1121,4612077873380773568558),(1123,4501500985682430394400),(1124,4612194981816908087334),(1125,2629943),(1126,1744982),(1127,12987016787981905371153),(1135,3320765255823988736044),(1147,3514709),(1148,7895918115861831000198),(1149,3383655),(1159,100615582834820),(1161,4612235513113841639501),(1164,208915598639164),(1165,1396151622304153638),(1167,139104731594945),(1171,4612100385331395133472),(1175,2398324455052759318560),(1180,12544240881519320178708),(1181,3449161),(1190,3449129),(1206,1824004580007124998),(1223,4501514517372033490985),(1225,968380035039117471),(1228,12987016787981905764384),(1230,37783433354935644885319712),(1247,217707194990636),(1256,132506520658103),(1266,32644723813294625893433412),(1276,2810153),(1294,27808430103891370167140360),(1298,10920801280799883444249),(1299,1860048775423770686),(1303,93997672215712058747043860),(1310,12618036865012607426579),(1312,309521886228262385869476298788),(1314,118209782145156),(1316,14021056788617746849869),(1319,10134659209),(1320,33249260460539738727956502),(1335,1657386792527913008),(1340,140753999110373),(1341,1153027620096696465),(1344,1080990368634101844),(1356,125354929586273),(1361,1612349146651205670),(1369,34155954825250710810312726),(1371,9445746381770133438623),(1376,100615985488004),(1383,139104731668709),(1394,1842020078028251140),(1396,13134644792563942072388),(1398,1835095),(1402,1396163717401862163),(1403,1396149973036507155),(1414,1720545485649223727),(1418,34155954825252360077754390),(1420,119996218156261733401092121),(1422,3137817),(1426,1711436585461653564),(1430,210014908588079),(1434,107606942186589563183054925),(1442,1711436584052072507),(1454,1441220604597854240),(1456,4612100385331193577503),(1469,33853944789827131770781740),(1470,1819489987478298665),(1473,19647332181198188725927944),(1474,208919893876828),(1475,26575904844),(1481,1603372184301789285),(1488,1616826354777866278),(1497,9335137996365948010660),(1498,1441187618913247257),(1545,15385147574503101579341),(1546,3209981195393813356548),(1560,13577312605487772540976),(1575,1720443784716410942),(1577,4612194981816908103728),(1580,1657386792527601711),(1590,1441187618107940889),(1600,10920801280799883427865),(1605,13208377720165559361609),(1606,37783101313563211451580452),(1609,10921215625709966663705),(1613,4612194981816908169281),(1615,12544240880419607224340),(1623,1107989974220161063),(1629,309519165997544756920166375479),(1640,1612356293946564646),(1644,1012738319093439253095324467204),(1645,224306211176524),(1646,14020088513049668362285),(1654,1720442135247331383),(1663,1783494178157273166),(1668,13429734148748914294845),(1671,88521356869648),(1675,9445746381771073093791),(1692,886453927976558133305177079814),(1703,1842018978516606982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15742af83db0089 0x1184246872e808b 0x10ec01f405788d2 0x1e0c082891e807f) (w 0x14dc0b240738012 0x1e62b787c080eb 0x6ac05685750081 0xd740dc40418306)) (q (w 0x67c00d83888123 0x16635e865b00b2 0x1ee2050c16700a5 0x11dc5bd40a7807e) (w 0x1ad2055c47f0932 0x186c04a40ad88ee 0x25600488af10ee 0x2c340ff83e70e29))) (q (q (w 0x1db40f783bd19da 0x25434f86890e02 0xae4160847708fe 0x2d40968613056a) (w 0x171205ec0090b56 0x6bc38587670156 0x4b42d586130582 0x171468485c88157)) (q (w 0x3062b581b0817f 0x27203bc0770f25 0x13a43e240c781e2 0x2f206ac1cf007e) (w 0x2f605384fb08ca 0x29c05e84650155 0x113a055c7b50956 0x197a05ec7fd0b3a)))) (q (q (q (w 0x1d8432088bb029e 0x35202ac5c900aa 0x13ec04480bd0156 0xfc248807701e6) (w 0x224405640778f66 0x1a8435286091166 0x1dc3e140ab825a 0x2401f80c680ef)) (q (w 0x22e04587ba815b 0x2405a81f10159 0x1d42be892e815b 0x1da203ac1710436) (w 0x67205ec8cf053a 0x18244598af708fe 0x1a7435086a510de 0x4b417481ef08ee))) (q (q (w 0x2840d540c78436 0x1bec18a82070d3a 0x208c2a982e91502 0x3bc09680770002) (w 0xad40f880b5007e 0x28600481cf015a 0xc5423f80ab0f6d 0x35615a812d05d2)) (q (w 0x3bc0e780ad0142 0x3bc03b812d00ea 0x20dc06a80ac80eb 0x20dc0638001007e) (w 0x401f81cf00ea 0x1d63d9807701de 0x1eda050c00901ed 0x17243b288b31332))))) (q (q (q (q (w 0x125c04640c78b56 0x11fc23b841b018e 0x17243ad888d0ebe 0x6840f080a10b56) (w 0x14dc3da80730a92 0x7c405a80ad056a 0x73c3e08009007e 0x1ce03b80750002)) (q (w 0x2441785ef01f5 0x224c23b8cba811b 0x14dc1f4847f037e 0x29ec3bc40a18b56) (w 0x3dc3d6805f0bde 0x2423287b70342 0x1f14687814480bf 0x197c04f87ad025e))) (q (q (w 0x1ac1ad8361115e 0x2f4255808d09a2 0x1ed429b848300be 0x5c405381cf007e) (w 0x2843db406b8012 0x17c03585ab0e46 0xfc0b885370906 0x1f0405381cf0f6a)) (q (w 0x3bc03b80730002 0x1b202fc7b300ea 0x240b1406b8012 0x1ce004809c80db) (w 0x2ca03ac009015d 0x243c140778012 0x27600480d0811b 0x362018c0090061)))) (q (q (q (w 0x2406d40a18012 0x10e0048042815f 0x372059c0090a91 0x2407540bd8012) (w 0x34600480ec818f 0x3e2069c00901a5 0x2400f40d58012 0x35e00480fc803f)) (q (w 0x305206cc00901fd 0x2404140db8012 0x376004862e8107 0xb12071c0090295) (w 0x2408b40eb8012 0x3c6004812281db 0x1e2a070c00901c1 0x2404c40f78012))) (q (q (w 0x3e600481248133 0x53207dc009028d 0x2400e40fd8012 0xde0048036803b) (w 0x2d207fc0090231 0x2404040b58012 0x416004817c8103 0x1ea083c009032d)) (q (w 0x2402d407b8012 0xee004803a80b7 0x83a084c0090221 0x24062410f8012) (w 0x2de00480b6818b 0x8aa043c009010d 0x17c3de40098012 0x1a2443b8b448223)))))) (q (q (q (q (q (w 0x44208ac21316fa 0x1a4208bc7930896 0x4661748bb51196 0x1a9c33282130625) (w 0x12408c81550eea 0x150c2a086730732 0x11a423082e902e2 0xad409b80948233)) (q (w 0x21dc30085c90c0e 0x8e2091c6890d1a 0x21dc60986a30392 0x252092c65d0c02) (w 0x2562d58877170a 0x3240d7896d00dd 0x2e0c1c38211022a 0x2892037c06105d2))) (q (q (w 0x93c02a8125061e 0xa2c48d80f50b06 0x44202ac5ab05d2 0xfc04b40c9887a) (w 0x22bc0868022812f 0xa2c1b28689145e 0x9a011c0cd0baa 0x2d401f85f701da)) (q (w 0x44407ac44903e6 0x12240b88022822b 0x49622481108047 0x1ba093c18d1061) (w 0x150408c812300aa 0x12ac41281650a86 0x49c0b885ab00be 0x8a02ac03f022e)))) (q (q (q (w 0x12ac09380550ade 0x16ac1748117007e 0x49400084fb0f82 0x8e0648097022a) (w 0x3fc30385d10fa5 0x12bc076856f026e 0x5c404484fb0ffa 0x32401f87b501ea)) (q (w 0x8e08b81110046 0x1a02ac0011039 0x372003c7c30046 0x8e328860f02e6) (w 0x1cc41cc8461017d 0x2a4051802280df 0x1e00387b28047 0x183c57286251479))) (q (q (w 0x21419e833719b6 0x1842008489044a 0x4341d5808e810b 0x8c4fc8cd8811f) (w 0x8e05180a90802 0x3342037c08f00dd 0x23e391857d1742 0x8ba008c03f0021)) (q (w 0x4943db4097840e 0xba404b808e817f 0x1e6c04bc5370a3a 0x25c01440dd8f4e) (w 0x6643e0402983a2 0x1f1406e80290f6a 0x9c22585ed0bf6 0x7c405680ed056a))))) (q (q (q (q (w 0x17c01f80b50002 0xdf40648111000e 0x140284027817e 0xfc08880c90f76) (w 0x16417880ce8053 0x2444c7871f00fa 0x1eec100817106ba 0x16ac06480bf004e)) (q (w 0x1eec03c80070052 0x2fc06480270002 0x5fc10a40078f66 0x7cc5d980bd0b12) (w 0x1d401f88391076 0x9e0038109016a 0x8540bf80bd0f89 0x2d403a85a503e2))) (q (q (w 0x9c44e80070212 0x20c01d800c804f 0x1043c98007016a 0x1c08480b503e2) (w 0x8406080b6801b 0xc407280b9005a 0x10fc08181c1054e 0x7cc10a817f055e)) (q (w 0x2d404c8075007e 0x34079810f0212 0xaba006c0070b4a 0x34010c1f10bfe) (w 0x1c01385bf0612 0x363de8733087a 0x3600680f50f85 0x7b4059817f0355)))) (q (q (q (w 0xa604387b4804f 0x3400381090b4a 0x9c1bd8816805b 0x1c08480b503e6) (w 0x3d43e1802d001a 0x207c2cf8086804f 0x1c084800d004e 0x5fc05e85fe801b)) (q (w 0x1d40f882af042a 0x342a98109016a 0x9e00385a50612 0x31c14b8a4f0461) (w 0x42405a807502fe 0x9a016c007021e 0x167c0164027887a 0xb60038109017a))) (q (q (w 0xc2400685530041 0x112010c02d000e 0xbb417180350836 0x134c39d8489090a) (w 0x59c250853705b6 0x854335835d0026 0x167c0f884490022 0x20c4016883b0042)) (q (w 0x26403a803f106e 0x1c0878109016a 0x2272008c027001a 0xc2009c011004e) (w 0xb6c05d802d85ba 0x10043db835d1566 0x8422487c10f76 0x167c0f8821502ce))))))) (q (q (q (q (q (q (w 0x1d401380110026 0x1c08480b50132 0x167c014400d801a 0x360038109001a) (w 0x1d40688a4501c1 0xd9a008c0070b4a 0x1b340e686ad1902 0x29bc2b183a711be)) (q (w 0x25343a0847502e6 0x123447d8053144e 0x1a8c2bc85b10b66 0x31b4463869d0d42) (w 0x4e29b821b05de 0x26fc0ae8b1d1631 0x25b407185b48043 0x28740d186010152))) (q (q (w 0x2c6419b86390c7a 0x3403084ab0042 0xf0a013c9bf0c9a 0x21dc38583bd1492) (w 0x2c6431c8641115e 0x11945be89bf0d72 0x30c10c82110412 0x1e8a014c46516c2)) (q (w 0x2a01ac4410906 0x31c0c88441007e 0xd406f80e101f2 0x1694184800d0132) (w 0x2b3c3e2403b800e 0x2122020c0070b4a 0x9a020c0410906 0x211c413802108d2)))) (q (q (q (w 0x10fc03d80990052 0x824020803b014e 0x340038b7d0422 0x249c02b899c8043) (w 0x16ac17780210572 0x3403d84ab0422 0x8600380a70082 0x211c2a085ab118d)) (q (w 0x209a013c46519fe 0x29c24180951926 0x2c64013800d087e 0x1a7c350894d0c12) (w 0x13ec01082ef18da 0x29c003807b0132 0x86020800d0076 0x8442480c31059))) (q (q (w 0x10fc053800d0082 0x2c0c840218076 0x28407c8027818e 0x3404c803f01d2) (w 0x1eb4014c0070b4a 0x10f401d80f30042 0x120c00988468043 0x1c215807b0132)) (q (w 0x4e01a800d0042 0x1f543ec81b30f9d 0x4c01d80f30052 0x27c21f800d0132) (w 0xc2400380210022 0x122c3dd4011887a 0x443dd40138022 0xa6c01380a08023))))) (q (q (q (q (w 0x3404c8075007e 0x1b8a010c0070b3e 0x190449d84bb090a 0x8c03787670ec2) (w 0x1841ae80850146 0x16ac244800d0956 0x17dc5764023800a 0x44003859f14f2)) (q (w 0x8c22587a8804f 0x11f44248449105a 0x1ec04c802710a6 0x8e00880a7000e) (w 0x2b04021802f01a1 0xa02013c0210176 0x1f64041890f005a 0x86c00980990f2a))) (q (q (w 0x4401180a7000a 0xa6006800700f6 0x2ec16e8caf14a1 0x8429b828106ba) (w 0x1edc014844b0f4e 0x26403a87bd0892 0x10042cf800d0436 0x8c053800508fa)) (q (w 0x16003807b0022 0x3cc01380130f59 0x86c03d8075000a 0x1ed40118007001a) (w 0x1eb424187bc800b 0x4421e87ba8023 0x444c987ba8023 0x460038075000a)))) (q (q (q (w 0x2c54023401395da 0x40408f87b900fe 0x1ddc0cf86630c7e 0x17ec0fd811d0266) (w 0x2bc09b80130892 0x2744052803f11f2 0x6440b380810176 0x26403a859f052e)) (q (w 0x1407880d5001a 0x46008842b000e 0x4400985fb156d 0xa5c0c881f5003a) (w 0x3404c80750b3e 0x1c00280f101aa 0x2cb2003c7bf000b 0xe6446f889b163a))) (q (q (w 0x71c2d5863116ba 0xba40558315062e 0x34c3c9400d825a 0x4e2c98c9e8023) (w 0x42c083801f0171 0x7604680a500ee 0x23dc09d85370025 0x1c6c431886513ca)) (q (w 0x16a42f0818b0a1a 0x4e19d857b0af2 0x1eda00fc3010061 0x1e4c3dc87bf001a) (w 0x1ed4002847708fe 0x10fc21d84410f8a 0x1c5c3c780f6801b 0x12448c87611176)))))) (q (q (q (q (q (w 0x11dc5c383990c9a 0x1db410b402188fe 0xcec25180fd0042 0x1ee43db86310f82) (w 0x40048793000e 0x1f143da843f0342 0x1eec21d8441001a 0x1b0c3b640098f7a)) (q (w 0x1c42f4806b026e 0x353c025845b0026 0x16fc23f84770732 0x7a006c53707d2) (w 0x32009c0c501d2 0x19cc0bb87ab056a 0x11fc23b808f0156 0x1444286812d05d2))) (q (q (w 0x14dc1f4833b10ca 0x4c3d9400d8946 0x120c3dc87ad001a 0x39c00387c3009e) (w 0x22c3e087bb0b3a 0x1ed400488cd0002 0x7643fe40098f7a 0x4e2ce87c3001b)) (q (w 0x14414800f105d 0x3c03487c4801f 0x10fc000843b0342 0x1ef400280090026) (w 0x1434019832a801f 0xc442f185a9007a 0x4e2f7808d01b2 0x9200fc0051531)))) (q (q (q (w 0x144c08d8c310312 0x1c8439e876d0a22 0xcec07d88650d7e 0x116c00f84a30592) (w 0xc2429b809b0026 0xc741f4808d014a 0x6941bc40138002 0x165c00580d70872)) (q (w 0x16c03580730b22 0xcac19988970226 0x294000801d009a 0x17bc046843f0b3a) (w 0x4c3db400b8876 0x10ec3e1800b0f7a 0x167421f800d001e 0x42004c7bb0012))) (q (q (w 0x1ef400480050882 0x2e16e8c8c8013 0x1ef423e80090f75 0xa6c0b384ce8013) (w 0x23ec2cf80750176 0x1eec21e8008801b 0xe42f388c2801f 0xa2c26488c08023)) (q (w 0x4e437888d0162 0xc4c33c81f90445 0x337459a88c30ce6 0x1a743ad86db0e26) (w 0x1c25181d50026 0x10042d582e9019a 0x7600784850912 0x200a00cc42b0031))))) (q (q (q (q (w 0xabc3148805002e 0x8600b87c0803f 0x122c3e880170fb1 0x400386e7095e) (w 0x17dc0ec82af0886 0x8e004800f01de 0x1d6c38981d50021 0x33417484a30026)) (q (w 0x124440280151046 0x122400385ab0012 0x20aa008c00f090a 0x2424886cf003a) (w 0x33401040138002 0x560078001000e 0x195457287511a71 0xd7436683990196))) (q (q (w 0x14cc00a8629003e 0x121400884010026 0xabc22184490912 0x16ac07785f703b2) (w 0x1c004800f0032 0x20540fe88008023 0x3fc00884af00aa 0xabc22180ef0046)) (q (w 0x17dc007800703b2 0x36c49c40118012 0x7dc3908141115e 0x11243db8753002e) (w 0x8cc0b8803f00c6 0x3c00380090402 0x403c40138022 0x4400784af0f66)))) (q (q (q (w 0x27c49c40138026 0xbdc00686bc802b 0xcec00784a3002e 0x12bc3c987c1000e) (w 0x4c22584430f72 0x1f0c00480010022 0x1b5400d8604801b 0xfc457a8ae9096a)) (q (w 0x87c489866510c6 0x314c0d487750eda 0x2424882e919da 0x14dc244850f0b56) (w 0xd941858c8b0946 0x1f04007800d1936 0x440bc800e8023 0xfc00387b30002))) (q (q (w 0x4e033800e8023 0x9fc47d842d0d95 0xc464875b0ec2 0x14dc2d5800f164a) (w 0x75a00bc4a3001a 0xac07581c70396 0x5c200853703aa 0x205402a850f0946)) (q (w 0x342d5800f1036 0x1743db4017800a 0x192409980050f72 0x3400480070a1e) (w 0x11242fd87c1001e 0x4c00480ef002e 0x17ec03240078002 0x1c400880b101a)))))))) (q (q (q (q (w 0x12440098001007e 0x44007800d0012 0x4840074007800a 0x218c5c9809c8023) (w 0x313c001876d056a 0x2a8c0b3829705ba 0x167c03a85370616 0x4c006850f000e)) (q (w 0x2ba001c0050f7e 0x1d8409b88bb002a 0x31640248b251482 0x118409d873d0732) (w 0x143c19d80370a66 0xc426882b0126 0x3400985ab0002 0x1c04487b90802))) (q (q (w 0xe002800f007e 0x17ec04382fd1a2d 0x44003859f0012 0x1c8464580548023) (w 0x4440d8813006e 0xfc04487b90006 0x140068013001e 0x169c22481928023)) (q (w 0x342a980090bf6 0x44003859f0002 0x2c0824009800a 0x274021806d026e) (w 0x3cc0ca8b25056a 0x3c215853701de 0x143c008800700ea 0x3400180091036)))) (w 0x2440e80050026 0x10006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u124 := (R (R (R Z3958 u14 14) u60 60) u78 78)
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4050,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),(R u57 Z2067 57),Z3317⟩,⟨Z343,Z1353,(R u47 Z2391 47),Z3568⟩,⟨(R (R Z590 u28 28) u44 44),Z1591,(R u124 Z2688 124),Z3759⟩,⟨Z969,Z1822,(R u57 Z2927 57),Z3903⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4077,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1203,(R (R Z2141 u44 44) u58 58),Z3351⟩,⟨Z462,(R u21 Z1449 21),Z2488,Z3616⟩,⟨Z783,Z1642,(R Z2778 u53 53),Z3786⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3039 121),Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,(R u124 (R u108 Z2259 108) 124),Z3439⟩,⟨Z516,Z1515,(R Z2589 u122 122),Z3654⟩,⟨Z899,Z1729,(R u63 Z2823 63),Z3829⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1959 37),Z3166,(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨Z161,Z1288,Z2335,Z3512⟩,⟨Z550,Z1556,Z2642,Z3712⟩,⟨(R Z931 u81 81),Z1775,(R Z2883 u64 64),Z3876⟩,⟨Z1129,Z2023,(R Z3209 u122 122),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1187,(R u57 Z2080 57),Z3322⟩,⟨Z402,(R (R Z1365 u28 28) u59 59),(R u63 (R u47 Z2399 47) 63),Z3574⟩,⟨(R (R Z640 u5 5) u14 14),Z1606,(R u124 Z2693 124),Z3763⟩,⟨Z980,(R (R Z1842 u44 44) u52 52),(R u121 Z2936 121),Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1215,(R u108 Z2158 108),Z3401⟩,⟨Z474,(R u85 Z1482 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3620⟩,⟨Z794,(R Z1653 u92 92),Z2794,Z3792⟩,⟨(R Z1036 u92 92),(R u37 Z1909 37),Z3105,Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1239 57),(R u124 (R u108 Z2266 108) 124),Z3449⟩,⟨Z520,(R Z1525 u14 14),Z2613,Z3661⟩,⟨(R Z906 u17 17),(R Z1737 u33 33),Z2838,Z3833⟩,⟨(R u21 Z1080 21),(R u37 Z1970 37),(R (R Z3181 u58 58) u64 64),Z3964⟩⟩,⟨⟨Z177,(R (R Z1310 u28 28) u58 58),Z2346,Z3519⟩,⟨Z557,(R u63 Z1560 63),Z2646,Z3718⟩,⟨Z941,(R Z1788 u33 33),Z2894,Z3880⟩,⟨(R u21 Z1140 21),Z2028,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4063,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1193,(R u121 Z2102 121),Z3328⟩,⟨(R u1 Z408 1),Z1381,Z2435,Z3579⟩,⟨(R u47 Z740 47),(R Z1627 u28 28),Z2765,Z3774⟩,⟨(R Z985 u81 81),(R u108 Z1853 108),(R u121 Z2941 121),Z3916⟩⟩,⟨⟨⟨Z88,Z4114,Z88,Z88⟩,Z1219,(R (R Z2194 u44 44) u59 59),Z3417⟩,⟨(R Z484 u14 14),(R u85 Z1493 85),Z2560,Z3639⟩,⟨Z813,(R Z1657 u92 92),(R Z2803 u117 117),Z3817⟩,⟨(R Z1041 u92 92),(R u101 Z1932 101),(R u63 (R u57 Z3117 57) 63),(R (R Z3944 u14 14) u78 78)⟩⟩,⟨⟨⟨Z150,Z4146,Z150,Z150⟩,(R u57 Z1251 57),(R u47 (R u37 Z2278 37) 47),Z3496⟩,⟨Z532,Z1537,(R (R Z2619 u52 52) u59 59),Z3668⟩,⟨Z922,Z1758,(R (R Z2858 u117 117) u127 127),Z3841⟩,⟨(R u85 Z1103 85),(R u101 Z1996 101),Z3188,Z3970⟩⟩,⟨⟨Z183,(R (R Z1314 u28 28) u58 58),Z2369,Z3525⟩,⟨Z562,(R u63 Z1566 63),Z2677,Z3724⟩,⟨Z945,Z1801,Z2907,Z3884⟩,⟨(R u21 Z1144 21),Z2033,Z3304,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1199,Z2126,Z3335⟩,⟨(R u65 Z441 65),(R Z1390 u92 92),(R (R Z2461 u44 44) u64 64),Z3601⟩,⟨(R Z775 u111 111),(R (R Z1632 u28 28) u64 64),Z2770,Z3780⟩,⟨Z995,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u121 Z2945 121) u122 122),Z3924⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1223,(R Z2222 u111 111),Z3433⟩,⟨(R Z507 u78 78),Z1504,(R (R Z2567 u52 52) u58 58),Z3649⟩,⟨Z894,Z1724,Z2812,Z3825⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1938 101),(R u121 Z3138 121),(R (R Z3950 u14 14) u78 78)⟩⟩,⟨⟨Z157,(R u121 Z1274 121),(R Z2325 u111 111),Z3506⟩,⟨Z541,(R Z1547 u78 78),Z2633,Z3696⟩,⟨Z927,Z1770,Z2869,Z3868⟩,⟨(R u85 Z1108 85),Z2016,Z3199,Z3974⟩⟩,⟨⟨Z191,(R Z1339 u122 122),(R u47 Z2386 47),Z3550⟩,⟨Z576,Z1582,Z2683,Z3749⟩,⟨(R Z957 u17 17),(R Z1814 u97 97),(R u57 Z2923 57),(R (R Z3896 u14 14) u78 78)⟩,⟨(R u85 Z1159 85),Z2051,(R u124 Z3308 124),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4053,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1171 85),(R u57 Z2070 57),Z3318⟩,⟨Z346,Z1358,(R u63 (R u47 Z2392 47) 63),Z3569⟩,⟨(R (R Z591 u28 28) u44 44),Z1596,(R u124 Z2690 124),Z3760⟩,⟨Z970,Z1831,(R u57 Z2928 57),Z3906⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1205,(R Z2142 u58 58),Z3352⟩,⟨Z463,(R u21 Z1452 21),(R u57 Z2490 57),Z3617⟩,⟨Z784,Z1646,Z2790,Z3787⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1906 37),(R u121 Z3040 121),Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1230,(R u124 (R u108 Z2261 108) 124),Z3443⟩,⟨Z517,Z1518,(R Z2591 u122 122),Z3656⟩,⟨Z901,Z1732,(R u63 Z2824 63),Z3830⟩,⟨Z1076,(R u47 (R u37 Z1960 37) 47),Z3178,(R (R Z3957 u14 14) u78 78)⟩⟩,⟨⟨Z162,Z1293,Z2340,Z3514⟩,⟨Z551,(R u63 Z1557 63),Z2643,Z3713⟩,⟨(R Z932 u81 81),Z1782,(R (R Z2884 u52 52) u64 64),Z3877⟩,⟨(R u21 Z1130 21),Z2024,(R Z3210 u122 122),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1188,(R u57 Z2083 57),Z3323⟩,⟨Z403,(R (R Z1366 u28 28) u59 59),(R u63 (R u47 Z2401 47) 63),Z3575⟩,⟨(R (R Z642 u5 5) u14 14),Z1608,Z2696,Z3764⟩,⟨Z981,(R (R Z1843 u44 44) u52 52),(R u121 Z2937 121),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4107,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1216,Z2170,Z3403⟩,⟨Z475,(R u85 Z1484 85),Z2541,Z3632⟩,⟨Z795,(R Z1654 u92 92),Z2796,Z3810⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),(R u63 (R u57 Z3106 57) 63),Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),(R u124 (R u108 Z2268 108) 124),Z3488⟩,⟨Z521,Z1527,(R (R Z2615 u52 52) u59 59),Z3663⟩,⟨(R Z908 u17 17),Z1754,Z2839,Z3835⟩,⟨(R u21 Z1081 21),(R u47 (R u37 Z1972 37) 47),(R Z3183 u58 58),Z3965⟩⟩,⟨⟨Z178,(R (R Z1311 u28 28) u58 58),(R Z2351 u14 14),Z3521⟩,⟨Z558,Z1561,Z2674,Z3719⟩,⟨Z942,(R Z1791 u33 33),Z2900,Z3881⟩,⟨(R u21 Z1141 21),Z2029,(R u124 Z3301 124),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4067,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1195,(R u121 Z2106 121),Z3331⟩,⟨(R u1 Z421 1),Z1384,(R u47 Z2437 47),Z3589⟩,⟨Z756,(R (R Z1628 u28 28) u64 64),Z2766,Z3775⟩,⟨Z989,(R u108 Z1855 108),(R u121 Z2942 121),(R (R Z3918 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4115,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1220,(R u108 Z2198 108),Z3425⟩,⟨Z488,Z1496,(R (R Z2562 u52 52) u58 58),Z3641⟩,⟨Z823,(R Z1658 u92 92),(R Z2804 u117 117),Z3820⟩,⟨(R u21 Z1044 21),(R u101 Z1934 101),(R u63 (R u57 Z3118 57) 63),(R (R Z3945 u14 14) u78 78)⟩⟩,⟨⟨⟨Z151,Z4150,Z151,Z151⟩,(R u121 Z1265 121),(R u47 (R u37 Z2287 37) 47),Z3500⟩,⟨Z533,Z1539,(R Z2620 u59 59),Z3670⟩,⟨Z923,(R Z1760 u97 97),Z2859,Z3854⟩,⟨(R u85 Z1104 85),(R u101 Z1997 101),Z3192,Z3971⟩⟩,⟨⟨Z186,(R (R Z1336 u92 92) u122 122),(R Z2377 u78 78),Z3540⟩,⟨Z565,(R u63 Z1571 63),(R u124 Z2678 124),Z3742⟩,⟨Z946,Z1808,Z2908,Z3885⟩,⟨Z1154,Z2034,Z3305,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1200,Z2135,Z3337⟩,⟨(R u65 Z447 65),(R Z1391 u92 92),(R u108 Z2474 108),Z3613⟩,⟨(R Z776 u111 111),Z1634,Z2771,Z3782⟩,⟨Z1001,(R u101 Z1889 101),(R u124 (R u121 Z3027 121) 124),Z3925⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1224,(R u124 (R u108 Z2252 108) 124),Z3434⟩,⟨Z512,Z1507,Z2580,Z3651⟩,⟨Z896,Z1726,Z2813,Z3826⟩,⟨(R u85 Z1060 85),(R u101 Z1939 101),(R u121 Z3150 121),(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨Z158,(R u121 Z1277 121),Z2329,Z3508⟩,⟨Z544,(R Z1550 u78 78),Z2636,Z3707⟩,⟨Z928,Z1771,Z2875,Z3873⟩,⟨(R u85 Z1109 85),Z2017,(R Z3205 u122 122),Z3977⟩⟩,⟨⟨Z285,(R (R Z1340 u92 92) u122 122),(R u47 Z2387 47),Z3563⟩,⟨(R Z587 u44 44),Z1584,(R u124 Z2684 124),Z3752⟩,⟨(R Z959 u17 17),(R Z1817 u97 97),(R u57 Z2924 57),Z3900⟩,⟨(R u85 Z1166 85),Z2057,(R u124 Z3309 124),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4054,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1180,(R u57 Z2074 57),Z3319⟩,⟨Z387,(R (R Z1363 u28 28) u59 59),(R u63 (R u47 Z2394 47) 63),Z3570⟩,⟨(R u108 Z598 108),(R Z1603 u127 127),(R u124 Z2691 124),Z3761⟩,⟨Z971,(R (R Z1839 u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3907⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1206,(R (R Z2143 u44 44) u58 58),Z3353⟩,⟨Z469,Z1470,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3618⟩,⟨Z786,Z1648,Z2791,Z3789⟩,⟨Z1016,(R u37 Z1907 37),(R u121 Z3041 121),Z3932⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4133,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1232,(R u124 (R u108 Z2263 108) 124),Z3446⟩,⟨Z518,(R Z1521 u14 14),(R Z2593 u122 122),Z3658⟩,⟨Z903,(R Z1734 u33 33),(R u63 Z2826 63),Z3831⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),(R (R Z3179 u58 58) u64 64),(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨Z164,Z1296,Z2341,Z3515⟩,⟨Z554,Z1558,Z2644,Z3715⟩,⟨(R Z934 u81 81),Z1785,(R (R Z2885 u52 52) u64 64),Z3878⟩,⟨(R u21 Z1131 21),Z2025,(R u63 (R u47 Z3227 47) 63),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4058,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1189,(R u121 Z2096 121),Z3325⟩,⟨Z404,(R Z1367 u59 59),(R u63 (R u47 Z2402 47) 63),Z3577⟩,⟨Z656,Z1609,Z2753,Z3769⟩,⟨Z982,(R (R Z1844 u44 44) u52 52),(R u121 Z2938 121),Z3911⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4110,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1217,(R u47 Z2181 47),Z3410⟩,⟨Z479,(R u85 Z1488 85),Z2548,Z3635⟩,⟨Z796,(R Z1655 u92 92),Z2797,Z3813⟩,⟨(R Z1039 u92 92),(R u37 Z1911 37),(R u57 Z3111 57),(R (R Z3940 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4141,Z141,Z141⟩,(R u57 Z1245 57),(R u124 (R u108 Z2269 108) 124),Z3491⟩,⟨Z522,Z1530,(R (R Z2616 u52 52) u59 59),Z3665⟩,⟨Z920,Z1755,Z2851,Z3837⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),(R (R Z3184 u58 58) u64 64),Z3966⟩⟩,⟨⟨Z179,(R (R Z1312 u28 28) u58 58),(R Z2353 u14 14),Z3522⟩,⟨Z559,(R u63 Z1562 63),(R u124 Z2675 124),Z3721⟩,⟨Z943,Z1797,Z2905,Z3882⟩,⟨(R u21 Z1142 21),Z2030,(R u124 Z3302 124),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,(R Z2112 u97 97),Z3333⟩,⟨Z429,(R Z1388 u92 92),(R u47 Z2439 47),Z3591⟩,⟨(R Z773 u111 111),(R (R Z1629 u28 28) u64 64),Z2767,Z3776⟩,⟨Z990,(R u108 Z1859 108),(R u121 Z2943 121),Z3919⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1221,(R u108 Z2200 108),Z3427⟩,⟨Z495,Z1500,(R (R Z2563 u52 52) u58 58),Z3644⟩,⟨(R Z826 u78 78),Z1712,Z2806,Z3823⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),(R u57 Z3124 57),(R (R Z3946 u14 14) u78 78)⟩⟩,⟨⟨⟨Z155,Z4152,Z155,Z155⟩,(R u121 Z1268 121),(R u47 (R u37 Z2291 37) 47),Z3501⟩,⟨Z534,Z1541,Z2630,Z3690⟩,⟨Z924,(R Z1763 u97 97),Z2862,Z3861⟩,⟨(R u85 Z1106 85),(R u101 Z2000 101),Z3193,Z3972⟩⟩,⟨⟨Z187,(R (R Z1337 u92 92) u122 122),(R u47 Z2383 47),Z3545⟩,⟨Z566,(R u63 Z1572 63),(R u124 Z2681 124),Z3745⟩,⟨Z954,Z1811,Z2910,Z3886⟩,⟨(R u85 Z1156 85),Z2035,Z3306,Z4035⟩⟩⟩,⟨⟨⟨⟨Z61,Z4072,Z61,Z61⟩,Z1201,(R (R Z2138 u44 44) u58 58),Z3339⟩,⟨(R u65 Z449 65),(R Z1392 u92 92),(R u108 Z2480 108),Z3614⟩,⟨Z777,Z1636,(R Z2776 u53 53),Z3783⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1891 101),(R u124 (R u121 Z3028 121) 124),Z3928⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4124,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1225,(R u124 (R u108 Z2255 108) 124),Z3436⟩,⟨Z513,Z1511,Z2586,Z3652⟩,⟨Z897,Z1727,(R u63 Z2814 63),Z3827⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),(R (R Z3155 u117 117) u127 127),(R (R Z3952 u14 14) u78 78)⟩⟩,⟨⟨Z159,(R u121 Z1280 121),Z2330,Z3509⟩,⟨Z546,Z1553,Z2639,Z3708⟩,⟨Z929,Z1773,(R (R Z2880 u52 52) u64 64),Z3874⟩,⟨(R u85 Z1111 85),Z2019,(R Z3206 u122 122),Z3979⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1341,(R u63 (R u47 Z2388 47) 63),Z3564⟩,⟨(R (R Z588 u28 28) u44 44),Z1585,Z2686,Z3756⟩,⟨(R Z962 u17 17),Z1818,(R u57 Z2925 57),Z3901⟩,⟨(R u85 Z1167 85),Z2058,Z3310,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,(R u57 Z2076 57),Z3321⟩,⟨Z401,(R (R Z1364 u28 28) u59 59),(R u63 (R u47 Z2398 47) 63),Z3572⟩,⟨(R u108 Z600 108),(R Z1605 u127 127),Z2692,Z3762⟩,⟨Z972,(R Z1840 u44 44),(R u121 Z2935 121),Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4105,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1213,(R u108 Z2154 108),Z3359⟩,⟨Z473,(R u85 Z1475 85),(R u121 Z2516 121),Z3619⟩,⟨Z787,Z1652,Z2792,Z3791⟩,⟨Z1022,(R u37 Z1908 37),(R u124 (R (R Z3100 u92 92) u122 122) 124),Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,(R u124 (R u108 Z2265 108) 124),Z3447⟩,⟨Z519,(R Z1524 u14 14),Z2594,Z3660⟩,⟨(R Z904 u17 17),(R Z1735 u33 33),(R Z2829 u53 53),Z3832⟩,⟨(R u21 Z1078 21),(R u47 (R u37 Z1969 37) 47),(R (R Z3180 u58 58) u64 64),Z3963⟩⟩,⟨⟨Z175,Z1305,Z2343,Z3517⟩,⟨Z555,Z1559,Z2645,Z3716⟩,⟨Z936,(R Z1787 u33 33),Z2887,Z3879⟩,⟨(R u21 Z1133 21),Z2026,(R u63 (R u47 Z3231 47) 63),Z4023⟩⟩⟩,⟨⟨⟨⟨Z35,Z4061,Z35,Z35⟩,Z1191,(R u121 Z2100 121),Z3327⟩,⟨Z405,Z1378,(R u47 Z2404 47),Z3578⟩,⟨(R (R Z669 u69 69) u78 78),Z1620,Z2764,Z3773⟩,⟨(R Z983 u81 81),(R u108 Z1846 108),(R u121 Z2939 121),Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4112,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1218,(R u47 Z2188 47),Z3412⟩,⟨(R Z480 u14 14),(R u85 Z1490 85),Z2551,Z3637⟩,⟨Z811,Z1656,(R Z2802 u117 117),Z3816⟩,⟨(R Z1040 u92 92),(R u37 Z1913 37),(R u57 Z3112 57),(R (R Z3943 u14 14) u78 78)⟩⟩,⟨⟨⟨Z149,Z4144,Z149,Z149⟩,(R u57 Z1248 57),(R u108 Z2271 108),Z3495⟩,⟨Z528,Z1533,(R (R Z2618 u52 52) u59 59),Z3666⟩,⟨Z921,Z1757,(R (R Z2856 u117 117) u127 127),Z3840⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),Z3186,Z3969⟩⟩,⟨⟨Z181,(R Z1313 u58 58),(R Z2354 u14 14),Z3524⟩,⟨Z560,(R u63 Z1563 63),Z2676,Z3722⟩,⟨Z944,Z1799,Z2906,Z3883⟩,⟨(R u21 Z1143 21),Z2031,(R u124 Z3303 124),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1197,Z2117,Z3334⟩,⟨(R u65 Z434 65),(R Z1389 u92 92),(R u47 Z2444 47),Z3598⟩,⟨(R Z774 u111 111),(R (R Z1631 u28 28) u64 64),Z2768,Z3778⟩,⟨Z992,Z1867,(R u121 Z2944 121),Z3922⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4117,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1222,(R u108 Z2205 108),Z3432⟩,⟨Z499,Z1501,(R (R Z2565 u52 52) u58 58),Z3645⟩,⟨Z883,Z1723,(R u63 Z2811 63),Z3824⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),(R u121 Z3137 121),(R (R Z3949 u14 14) u78 78)⟩⟩,⟨⟨⟨Z156,Z4163,Z156,Z156⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3505⟩,⟨Z538,Z1544,Z2632,Z3694⟩,⟨Z925,Z1765,Z2863,Z3866⟩,⟨(R u85 Z1107 85),Z2011,Z3198,Z3973⟩⟩,⟨⟨Z189,(R (R Z1338 u92 92) u122 122),(R u63 (R u47 Z2385 47) 63),Z3546⟩,⟨Z570,Z1580,(R u124 Z2682 124),Z3746⟩,⟨Z956,(R Z1813 u97 97),Z2911,Z3895⟩,⟨(R u85 Z1157 85),Z2044,(R u124 Z3307 124),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4075,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1202,(R (R Z2140 u44 44) u58 58),Z3341⟩,⟨Z459,Z1393,(R Z2485 u111 111),Z3615⟩,⟨Z782,Z1641,(R Z2777 u53 53),Z3784⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1895 101),(R u124 (R u121 Z3029 121) 124),Z3929⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4125,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1226,(R u124 (R u108 Z2257 108) 124),Z3437⟩,⟨Z515,Z1513,(R Z2588 u122 122),Z3653⟩,⟨Z898,Z1728,(R u63 Z2815 63),Z3828⟩,⟨(R u85 Z1066 85),Z1958,Z3158,(R (R Z3953 u14 14) u78 78)⟩⟩,⟨⟨Z160,(R Z1282 u81 81),Z2332,Z3510⟩,⟨Z548,Z1554,Z2641,Z3710⟩,⟨(R Z930 u81 81),Z1774,(R (R Z2881 u52 52) u64 64),Z3875⟩,⟨(R u85 Z1112 85),Z2022,(R Z3207 u122 122),Z4017⟩⟩,⟨⟨Z334,Z1352,(R u63 (R u47 Z2390 47) 63),Z3566⟩,⟨(R (R Z589 u28 28) u44 44),Z1587,(R u124 Z2687 124),Z3758⟩,⟨Z967,Z1819,(R u57 Z2926 57),Z3902⟩,⟨(R u85 Z1168 85),Z2064,(R Z3314 u127 127),Z4046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
