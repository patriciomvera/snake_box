import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2608010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (lf 7315234853) (lf 6376005711) (lf 1957999)) (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (lf 1387141674136125476) (lf 1531270608053633044) (lf 1728691)) (node (node (lf 117108257235077) (lf 123157382692916) (lf 117108257235077) (lf 117108257235077)) (lf 68723570810925) (lf 9224371956933029675162) (lf 17248952545)) (node (lf 1351717) (lf 127007486189767) (lf 1585320401457348688) (lf 3260715))) (node (node (node (lf 78582687194285503361908741) (lf 3490145) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468967) (lf 53331750412361) (lf 140203907735727)) (node (node (lf 97317584773261) (lf 92369177608216) (lf 97317584773261) (lf 97317584773261)) (lf 1396149973036711958) (lf 1540282755446358086) (lf 1144052860663316666)) (node (node (lf 10256777027746147745798) (lf 126457259802696) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4228341815) (lf 68725718491165) (lf 3482023)) (node (lf 30239321546759) (lf 44535120437257) (lf 9445746397716005126304) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (lf 7583703087) (lf 114912858284177) (lf 62129722499121)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (lf 1384601) (lf 119311441764553) (lf 1153060609606910140)) (node (node (lf 10805780629) (lf 131956428636256) (lf 10805780629) (lf 10805780629)) (lf 175926021685296) (lf 139103053717709) (lf 3277077)) (node (lf 1035923583082487942) (lf 7969930299079227113608) (lf 13208364209916567371814) (lf 3260741))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (lf 1466419) (lf 5839167571) (lf 1085498367919390896)) (node (node (lf 46730922074117) (lf 2064508) (lf 46730922074117) (lf 46730922074117)) (lf 16845856923) (lf 14564270233) (lf 140204578824383)) (node (lf 10478164998020038606868) (lf 13758931077) (lf 12913153249393756520526) (lf 3178789)) (node (lf 11342766217) (lf 7315529805) (lf 68727060930637) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (lf 11879686285) (lf 7449862223) (lf 69826572574799)) (node (node (lf 7379454317793297612932) (lf 98965710602256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1387141674136010772) (lf 119311307530437) (lf 2056315)) (node (node (lf 117110136283269) (lf 139650057355316) (lf 117110136283269) (lf 117110136283269)) (lf 139100906021045) (lf 53332555816989) (lf 3195139)) (node (lf 1315075283132653572) (lf 127007083520135) (lf 193520556802128) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3309923) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 53331750395977) (lf 131407143362735)) (node (node (lf 7674638256168252850316) (lf 116558433779736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819292339) (lf 122610110882003) (lf 1711436586065559612)) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (lf 8523341871) (lf 123709890978005) (lf 3408135)) (node (lf 56628540203047) (lf 99135754491495030974873608) (lf 23757373539) (lf 3277119))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 123709085556937) (lf 111225344864161882050265136)) (node (node (lf 14161240211) (lf 131951865233436) (lf 14161240211) (lf 14161240211)) (lf 4094124083) (lf 15101272279) (lf 2089087)) (node (node (lf 1270046982634954770) (lf 138553901154406) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 46734412161093) (lf 9298167940976811344076) (lf 3375385)) (node (lf 26940786663433) (lf 972891882211803272) (lf 127008828350631) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (lf 3959873587) (lf 5839151123) (lf 1007715)) (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 4094124061) (lf 6376087635) (lf 1153061709118423230)) (node (lf 88521223348365) (lf 47834058006599) (lf 140202833862875) (lf 3227943)) (node (lf 385069) (lf 7315628109) (lf 1639378441399271468) (lf 3178833)))) (node (node (node (node (lf 872488965) (lf 3342685) (lf 872488965) (lf 872488965)) (lf 15906218149) (lf 14966989007) (lf 69826438094895)) (node (node (lf 95118293082253) (lf 117657408552976) (lf 95118293082253) (lf 95118293082253)) (lf 12685058213) (lf 119311307415701) (lf 8523833435)) (node (node (lf 30238247673875) (lf 123157516910646) (lf 30238247673875) (lf 30238247673875)) (lf 139100905971869) (lf 53332555767885) (lf 3260675)) (node (lf 11342749829) (lf 127008023044231) (lf 123709890961617) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 62128917192777) (lf 1144045712428351662)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 12819292311) (lf 122609976631495) (lf 141304224768221)) (node (node (lf 13745439023113) (lf 138552693194836) (lf 13745439023113) (lf 13745439023113)) (lf 140200551866551) (lf 121510733455517) (lf 3326217)) (node (lf 10847144912193109417990) (lf 114912455614661) (lf 15839543460) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3457393) (lf 13355901063) (lf 13355901063)) (lf 7583703057) (lf 123709085556881) (lf 141303419363565)) (node (node (lf 29138736029715) (lf 1474612) (lf 29138736029715) (lf 29138736029715)) (lf 94905178124558541550665754) (lf 14564384921) (lf 1720444884831944766)) (node (node (lf 120407060603027) (lf 139654889193596) (lf 120407060603027) (lf 120407060603027)) (lf 1459212463857246212) (lf 1826911) (lf 3490073)) (node (lf 57727112224777) (lf 181425459019852) (lf 127008761233574) (lf 3408201))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12550856883) (lf 14698602707) (lf 811059)) (node (node (lf 83418980840616371454885892) (lf 126455112319016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68723570860061) (lf 14967087323) (lf 141304359002353)) (node (lf 8117414157133615939732) (lf 56629748359175) (lf 140202699612375) (lf 3408169)) (node (lf 1532079) (lf 14832738501) (lf 139104396091597) (lf 3424597)))) (node (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (lf 3288719399) (lf 13893165199) (lf 140203907735783)) (node (node (lf 1216014783430656015) (lf 138548129792016) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 34638307680295) (lf 990909030104334484) (lf 16980598971)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 1135011022429913244) (lf 53332555702301) (lf 3350935)) (node (lf 810742502202318980) (lf 1646665) (lf 123709622460577) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 101553310987325458780586000) (lf 62129856913457)) (node (node (lf 82814444134824463330082835) (lf 92369446043676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499305) (lf 972895731106496662) (lf 141304224653501)) (node (node (lf 153933305790472) (lf 131955757547606) (lf 153933305790472) (lf 153933305790472)) (lf 139650796011694) (lf 123709890928797) (lf 3358995)) (node (lf 127005875364007) (lf 114912455614601) (lf 1892455) (lf 3547567))) (node (node (node (lf 22541666164743) (lf 3359091) (lf 22541666164743) (lf 22541666164743)) (lf 132503030833321) (lf 132506252353681) (lf 141303419347153)) (node (node (lf 15944596496389) (lf 1753174) (lf 15944596496389) (lf 15944596496389)) (lf 12819325107) (lf 119311307448473) (lf 141304358985951)) (node (lf 33537051025429) (lf 117111478853765) (lf 69825498701911) (lf 3293467)) (node (lf 10920940892388331929608) (lf 14631420108) (lf 62129454243881) (lf 3539273))) (node (node (node (lf 110512261111943) (lf 3408255) (lf 110512261111943) (lf 110512261111943)) (lf 1482805) (lf 1744981) (lf 2056403)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 4094009373) (lf 16846151899) (lf 141304358904033)) (node (lf 123705863938201) (lf 12027664488512367419398) (lf 1144037465621479630) (lf 3522857)) (node (lf 4094042157) (lf 15906480269) (lf 16980484269) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3539287) (lf 155653) (lf 155653)) (lf 7315365933) (lf 7449747535) (lf 69826572574823)) (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (lf 1387141674136125460) (lf 12544200348022960848916) (lf 137454121795762)) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (lf 68723570810909) (lf 1810525) (lf 1157564759124345056)) (node (lf 29140078370853) (lf 113812943986823) (lf 193520556818524) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 4228243471) (lf 62127843434569) (lf 132507191861423)) (node (node (lf 6493974569610265067656) (lf 98966247473176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396146124410372118) (lf 1540282755446358038) (lf 2072701)) (node (node (lf 10256777044238822162438) (lf 131954818023496) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 8523341883) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 56628540153895) (lf 57729259970569) (lf 9445746397715736690848) (lf 3359035))) (node (node (node (lf 79187223900077411688054791) (lf 3244399) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288703017) (lf 132506252353743) (lf 62129454063665)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (lf 100067639099544) (lf 14564384981) (lf 1153060609606779068)) (node (node (lf 14563942553) (lf 138553498501216) (lf 14563942553) (lf 14563942553)) (lf 21475344432) (lf 121510330736797) (lf 3211543)) (node (lf 1384489) (lf 936859236700815496) (lf 13208337187768711561254) (lf 3293509))) (node (node (node (lf 40134925950981) (lf 3187075) (lf 40134925950981) (lf 40134925950981)) (lf 3691421747) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 46732801155093) (lf 2080894) (lf 46732801155093) (lf 46732801155093)) (lf 9224227824150620029082) (lf 8265118743802991411352) (lf 140203773386943)) (node (lf 10478164998020038557708) (lf 14295801989) (lf 12913288357932669026382) (lf 3227941)) (node (lf 11879653541) (lf 6241755205) (lf 68727060930605) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 7449731087) (lf 69826572574767)) (node (node (lf 9887797121270329483268) (lf 100065222246416) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685058227) (lf 121510330785989) (lf 8523849851)) (node (node (lf 6641530511650192507012) (lf 109963377180726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139100906021021) (lf 68725718605909) (lf 3219847)) (node (lf 1315079681447600132) (lf 127008023109831) (lf 123710025212121) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (lf 11879702671) (lf 62127843418185) (lf 1144046262788341966)) (node (node (lf 7674638256168252850312) (lf 117657945423896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388647) (lf 119311441748167) (lf 14020088513050138345532)) (node (node (lf 118209782145159) (lf 123159530176596) (lf 118209782145159) (lf 118209782145159)) (lf 69823216705591) (lf 139103322218715) (lf 3178761)) (node (lf 56628540137479) (lf 12101532526851584983048) (lf 1892579) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (lf 3288670225) (lf 132505178579145) (lf 13577312605488510795824)) (node (node (lf 7748434236364146507923) (lf 138548935098396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8254890043) (lf 123709622509721) (lf 69826438225983)) (node (node (lf 1270064576834273307) (lf 139653412798566) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 42336097181701) (lf 8265136760400524181660) (lf 3408153)) (node (lf 57727112241161) (lf 647245) (lf 131407143297191) (lf 3293511))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 3691405331) (lf 14430150867) (lf 1007699)) (node (node (lf 46732801122309) (lf 116559507521576) (lf 46732801122309) (lf 46732801122309)) (lf 8389107771) (lf 6376087579) (lf 1153061708313116862)) (node (lf 121506840682637) (lf 56630151028807) (lf 123710025162959) (lf 3309863)) (node (lf 163831125229612) (lf 14027432133) (lf 16980517101) (lf 3244369)))) (node (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 16040730831) (lf 13503521126143398363182)) (node (node (lf 112710479126669) (lf 123154966773776) (lf 112710479126669) (lf 112710479126669)) (lf 12148056213) (lf 990910679573217476) (lf 8523833403)) (node (node (lf 47830433718291) (lf 126456051843126) (lf 47830433718291) (lf 47830433718291)) (lf 139100905906333) (lf 68725987057749) (lf 3293443)) (node (lf 12148121765) (lf 963883583378350214) (lf 123709890961569) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 53331750363153) (lf 1974385)) (node (node (lf 1812111379) (lf 138548666662936) (lf 1812111379) (lf 1812111379)) (lf 12282290327) (lf 118211661586583) (lf 139105067180253)) (node (node (lf 1261021641035644936) (lf 139652204838996) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 140200551833775) (lf 139103053766813) (lf 3293453)) (node (lf 127005338443943) (lf 119310502125765) (lf 15168209060) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (lf 91882494582086001678942224) (lf 132506252353737) (lf 132507192107217)) (node (node (lf 46730922074131) (lf 1490998) (lf 46730922074131) (lf 46730922074131)) (lf 12819341499) (lf 123709622493385) (lf 1720444884026638398)) (node (lf 102265051635858) (lf 117111747322053) (lf 53332690034775) (lf 3522841)) (node (lf 10920688686960707141640) (lf 1695949) (lf 130857387475110) (lf 3424585))) (node (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (lf 12282388627) (lf 14430134419) (lf 679987)) (node (node (lf 86321931657363) (lf 131952670539816) (lf 86321931657363) (lf 86321931657363)) (lf 4094074925) (lf 14832853203) (lf 141304359002337)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 140202699579599) (lf 3424553)) (node (lf 12483674284) (lf 15906480325) (lf 139104396091565) (lf 3473749)))) (node (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 16040845519) (lf 132507192058063)) (node (node (lf 113809185431687) (lf 139647641436176) (lf 113809185431687) (lf 113809185431687)) (lf 34638307680279) (lf 990910679573102740) (lf 17114816731)) (node (node (lf 47832446984211) (lf 116561655005256) (lf 47832446984211) (lf 47832446984211)) (lf 1135011022429847708) (lf 68725987057693) (lf 3416479)) (node (lf 1368103) (lf 44535120453701) (lf 9445746397716005191888) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (lf 3288719401) (lf 101553901283135817486237712) (lf 62129856716849)) (node (node (lf 10134659219) (lf 98966515908636) (lf 10134659219) (lf 10134659219)) (lf 1499289) (lf 999917878962077846) (lf 141304224522429)) (node (node (lf 153933305774088) (lf 138552827412566) (lf 153933305774088) (lf 153933305774088)) (lf 175926021685296) (lf 139103322218701) (lf 3391763)) (node (lf 127005338427527) (lf 119310502125705) (lf 61029942616103) (lf 3178821))) (node (node (node (lf 40133852209159) (lf 3391859) (lf 40133852209159) (lf 40133852209159)) (lf 132503030833297) (lf 8855446076609906966728) (lf 141303419347121)) (node (node (lf 29139004497941) (lf 1835104) (lf 29139004497941) (lf 29139004497941)) (lf 12819325083) (lf 14564368537) (lf 141304358887647)) (node (lf 51129237069845) (lf 13490495621) (lf 69825498701903) (lf 3391773)) (node (lf 10920940892388331913224) (lf 1679437) (lf 57731273269289) (lf 3162443))) (node (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (lf 33538661834773) (lf 51132995510293) (lf 2056371)) (node (node (lf 117110136283283) (lf 109963242962996) (lf 117110136283283) (lf 117110136283283)) (lf 8389107757) (lf 14967070875) (lf 17249050865)) (node (lf 123705863938193) (lf 12027736546106405347334) (lf 1144037465621446862) (lf 3162411)) (node (lf 7315267629) (lf 8707854109071898083468) (lf 15906480301) (lf 3408215))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (lf 11879686309) (lf 6375989319) (lf 62129856897103)) (node (node (lf 110512261177481) (lf 1179664) (lf 110512261177481) (lf 110512261177481)) (lf 1387137825643986964) (lf 1531274456545656852) (lf 2105561)) (node (node (lf 117108525670533) (lf 131953475846196) (lf 117108525670533) (lf 117108525670533)) (lf 95509714816837451367415836) (lf 53332555817045) (lf 3162371)) (node (lf 29139809902597) (lf 127008023060679) (lf 1585320401457348688) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 62128917192783) (lf 140203773452495)) (node (node (lf 7674566190327676371080) (lf 100065759117336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396149973036613654) (lf 1540278906820018198) (lf 1711436586065690716)) (node (node (lf 118207768879251) (lf 138551887888456) (lf 118207768879251) (lf 118207768879251)) (lf 4228309039) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 56627600613383) (lf 12101532530700077023300) (lf 9445746396616225063072) (lf 3277117))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (lf 62125695672361) (lf 123709085573265) (lf 13577312605488510992464)) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 119311441764505) (lf 1139548160517701820)) (node (node (lf 14563877001) (lf 139653010145376) (lf 14563877001) (lf 14563877001)) (lf 21475328048) (lf 139103053717661) (lf 3277079)) (node (lf 26940786663461) (lf 972888033719779464) (lf 13208364209916567142438) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (lf 3959857203) (lf 5704933395) (lf 1153054011731607728)) (node (node (lf 29139004465157) (lf 98967321215016) (lf 29139004465157) (lf 29139004465157)) (lf 1548349) (lf 1794139) (lf 1153061709118554334)) (node (lf 88521223397525) (lf 954875284611965060) (lf 12913288357382577635406) (lf 3309861)) (node (lf 11342749833) (lf 7315497029) (lf 68726792233005) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 100949364644900102929432590) (lf 69826438291535)) (node (node (lf 9887797121271134814221) (lf 109960827043856) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12148170917) (lf 117112149942421) (lf 8389615707)) (node (node (lf 7822230218758660702340) (lf 116560447045686) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915996946589) (lf 51133398294557) (lf 3227907)) (node (lf 11611218085) (lf 118211393151111) (lf 123710025179345) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 62128917192781) (lf 1080995317645164718)) (node (node (lf 7674638256168252833928) (lf 123155503644696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388631) (lf 122610110881991) (lf 1711436585126035516)) (node (node (lf 819738705199775878) (lf 126458065109076) (lf 819738705199775878) (lf 819738705199775878)) (lf 69823216672815) (lf 123709890977949) (lf 3211529)) (node (lf 10846928735012546469894) (lf 12101532530700077023240) (lf 15906414757) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (lf 7583703081) (lf 114912724066449) (lf 13577312605488242360368)) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (lf 4228341787) (lf 14564384969) (lf 1720444884832075870)) (node (node (lf 1270064576834265106) (lf 138554572243056) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 46734143692805) (lf 9298167940976811278492) (lf 3424537)) (node (lf 26940786647049) (lf 745549) (lf 130857387704518) (lf 3342663))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12550840499) (lf 14698586323) (lf 1007667)) (node (node (lf 83417800140907063963435012) (lf 117659019165736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33539064504349) (lf 8255135771) (lf 1148555359906676926)) (node (lf 6936696433977169445004) (lf 56630687899719) (lf 140202833862871) (lf 3326247)) (node (lf 1433773) (lf 14832771277) (lf 16175177933) (lf 3375445)))) (node (node (node (node (lf 2483101701) (lf 3244383) (lf 2483101701) (lf 2483101701)) (lf 15906218125) (lf 14966972615) (lf 13503584177088541343790)) (node (node (lf 112710479093893) (lf 126453501706256) (lf 112710479093893) (lf 112710479093893)) (lf 846776247694688404) (lf 990910679573217428) (lf 17114833147)) (node (node (lf 30238247673863) (lf 131953610063926) (lf 30238247673863) (lf 30238247673863)) (lf 851282596235411612) (lf 53332555767837) (lf 3318163)) (node (lf 11611185285) (lf 1035941177416278150) (lf 141302345474257) (lf 3522869))) (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 62127843385361) (lf 62129856946257)) (node (node (lf 1812127763) (lf 139648178307096) (lf 1812127763) (lf 1812127763)) (lf 855784546461073558) (lf 999917878962176198) (lf 139105067049149)) (node (node (lf 153933305790484) (lf 123159664394326) (lf 153933305790484) (lf 153933305790484)) (lf 105015844192430) (lf 123709890928845) (lf 3326221)) (node (lf 127005875314855) (lf 110514274869385) (lf 129757540286628) (lf 3506497))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 123709085524113) (lf 132507192107185)) (node (node (lf 29139004465171) (lf 1638472) (lf 29139004465171) (lf 29139004465171)) (lf 12685107355) (lf 15101272277) (lf 14093884496544365527102)) (node (lf 119859250946194) (lf 13758963909) (lf 69825498701915) (lf 3162395)) (node (lf 10920940892388331929636) (lf 1794253) (lf 1071983720075411622) (lf 3457353))) (node (node (node (lf 110510650499207) (lf 3359103) (lf 110510650499207) (lf 110510650499207)) (lf 12550824083) (lf 14698569875) (lf 1666398938913718322)) (node (node (lf 117108257235091) (lf 138549740404776) (lf 117108257235091) (lf 117108257235091)) (lf 4094074909) (lf 16846135515) (lf 17249067249)) (node (lf 8117414157133615890572) (lf 56630151012359) (lf 1008928926708973774) (lf 3457321)) (node (lf 1417261) (lf 13758931085) (lf 132507057627309) (lf 3490133)))) (node (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 16040714383) (lf 132507192058031)) (node (node (lf 113261375774854) (lf 85772107743256) (lf 113261375774854) (lf 113261375774854)) (lf 34638307581975) (lf 1761367) (lf 17114816699)) (node (node (lf 47832446984199) (lf 117661166649416) (lf 47832446984199) (lf 47832446984199)) (lf 1135011022027194524) (lf 68725718556749) (lf 3449251)) (node (lf 30239724216359) (lf 57729259987013) (lf 8302034753247350751392) (lf 3473719))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 123709085573321) (lf 62129722695761)) (node (node (lf 10403094675) (lf 100066027552796) (lf 10403094675) (lf 10403094675)) (lf 1482921) (lf 999917328870719638) (lf 139104127525053)) (node (node (lf 10268893333) (lf 139652339056726) (lf 10268893333) (lf 10268893333)) (lf 175926021685296) (lf 123709890863261) (lf 3178773)) (node (lf 127005875298439) (lf 119311039013061) (lf 61029808136231) (lf 3195205))) (node (node (node (lf 40134925950983) (lf 3506547) (lf 40134925950983) (lf 40134925950983)) (lf 797232803100295312) (lf 8855446076609906966672) (lf 1153054011731837136)) (node (node (lf 46731190542357) (lf 1884262) (lf 46731190542357) (lf 46731190542357)) (lf 16845889723) (lf 15101272265) (lf 141304358887615)) (node (lf 51131384569877) (lf 14295867589) (lf 69825364451415) (lf 3490077)) (node (lf 11342766245) (lf 5436448837) (lf 62129453998121) (lf 3195211))) (node (node (node (lf 110510650499205) (lf 3473791) (lf 110510650499205) (lf 110510650499205)) (lf 29140480991253) (lf 1531274456545771588) (lf 1859795)) (node (node (lf 86321931657349) (lf 116560312827956) (lf 86321931657349) (lf 86321931657349)) (lf 8389107741) (lf 14698569883) (lf 17249050849)) (node (lf 123705863905425) (lf 12027736550504854511622) (lf 1843297) (lf 3195179)) (node (lf 4094009381) (lf 1695823) (lf 139104127393965) (lf 3424599))))) (node (node (node (node (node (lf 141838207991812) (lf 3440987) (lf 141838207991812) (lf 141838207991812)) (lf 12685025453) (lf 5302181903) (lf 62129856897071)) (node (node (lf 6198790635083801870468) (lf 92368640737296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11363464594523139899412) (lf 121510599237843) (lf 2097368)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 103916399665309) (lf 68725987057755) (lf 3187075)) (node (lf 29140078338053) (lf 118210990497927) (lf 193520556818512) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 53331750412305) (lf 140203773452463)) (node (node (lf 7674638247921714299016) (lf 109961363914776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11437260579116744491030) (lf 1540282755446259734) (lf 1711436586065690684)) (node (node (lf 118207768879239) (lf 139651399532616) (lf 118207768879239) (lf 118207768879239)) (lf 8523341879) (lf 105181121517887267174711324) (lf 3383707)) (node (lf 30239724199943) (lf 12101424440460528091144) (lf 1859683) (lf 3211583))) (node (node (node (lf 11208302727) (lf 3309935) (lf 11208302727) (lf 11208302727)) (lf 3288702993) (lf 132505178595473) (lf 13577312605488510992432)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (lf 4228358203) (lf 123709622509769) (lf 1153060608667254972)) (node (node (lf 7969714099905612644488) (lf 131956831289446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1613893) (lf 139103053652125) (lf 3293463)) (node (lf 22542605918217) (lf 972891882211819656) (lf 13208364209366475784230) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (lf 3557187603) (lf 6107619411) (lf 1153054011597390000)) (node (node (lf 46731190509573) (lf 100066832859176) (lf 46731190509573) (lf 46731190509573)) (lf 4094124085) (lf 6376104027) (lf 1153061709118554302)) (node (lf 103914654638235) (lf 1630279) (lf 123710025195735) (lf 3211559)) (node (lf 792726454291169416) (lf 5167947789) (lf 1639371844329504812) (lf 3359055)))) (node (node (node (node (lf 9798992004) (lf 3277149) (lf 9798992004) (lf 9798992004)) (lf 11611185293) (lf 14027448519) (lf 69826438291503)) (node (node (lf 86321394720901) (lf 116557896908816) (lf 86321394720901) (lf 86321394720901)) (lf 12148170901) (lf 121510599237829) (lf 8389615675)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 139100905971885) (lf 68725718605853) (lf 3252619)) (node (lf 12148088997) (lf 127007486173319) (lf 123710025179297) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 53331750395921) (lf 1144046262788145326)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 12819292327) (lf 119311441649815) (lf 141304224768237)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 11732696719070832541742) (lf 139103053766869) (lf 3293449)) (node (lf 10847144907794660253702) (lf 12101532530700077006856) (lf 15839543492) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3441009) (lf 11208417415) (lf 11208417415)) (lf 62125695639569) (lf 132506252353741) (lf 13577312604388730732592)) (node (node (lf 15944596496403) (lf 1376296) (lf 15944596496403) (lf 15944596496403)) (lf 8254873627) (lf 119311441666201) (lf 1720444884832075838)) (node (node (lf 102814874558611) (lf 139654083887216) (lf 102814874558611) (lf 102814874558611)) (lf 1459208065542299652) (lf 9298154428528259072156) (lf 3473689)) (node (lf 57727649128485) (lf 745551) (lf 130857387704486) (lf 3375433))) (node (node (node (lf 79791760533807327459983364) (lf 3473789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12148170899) (lf 14295916691) (lf 811091)) (node (node (lf 83418980732527781374738436) (lf 123156577386536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 68723570860085) (lf 104576584825608357357961242) (lf 17249067261)) (node (lf 8117288054694580748428) (lf 47833655336967) (lf 140202833862863) (lf 3375401)) (node (lf 1532077) (lf 15906513101) (lf 16175177901) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 16040714439) (lf 13503584176538181550126)) (node (node (lf 918828892453707908) (lf 131951059927056) (lf 918828892453707908) (lf 918828892453707908)) (lf 1499191) (lf 972894631594852500) (lf 16980599003)) (node (node (lf 47830433718279) (lf 138550679928886) (lf 47830433718279) (lf 47830433718279)) (lf 1135011022429913260) (lf 68725987057741) (lf 3326211)) (node (lf 12148056197) (lf 1035945575865442438) (lf 141302345474209) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3539303) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 5570224147) (lf 1277980) (lf 5570224147) (lf 5570224147)) (lf 1499317) (lf 999917878962176150) (lf 141304224653533)) (node (node (lf 1261021641035644936) (lf 126458199326806) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139650796044470) (lf 139103322218709) (lf 3211535)) (node (lf 127004935774343) (lf 119311039013063) (lf 15839297700) (lf 3522881))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849681) (lf 132505178546321) (lf 141303419363537)) (node (node (lf 46732801122323) (lf 1736788) (lf 46732801122323) (lf 46732801122323)) (lf 16845873339) (lf 14564368585) (lf 141304358985967)) (node (lf 1286173) (lf 14295834821) (lf 53332690001999) (lf 3277083)) (node (lf 10920940888539839889416) (lf 1794255) (lf 62129454243913) (lf 3490121))) (node (node (node (lf 110511187370119) (lf 3383707) (lf 110511187370119) (lf 110511187370119)) (lf 837769598330101906) (lf 981902380739747986) (lf 2056419)) (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (lf 8389107765) (lf 14967070931) (lf 17249067233)) (node (lf 88521223381137) (lf 56630687883271) (lf 1144037465621479638) (lf 3506473)) (node (lf 3288703013) (lf 15906611405) (lf 16980484301) (lf 3539285)))) (node (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 1712209) (lf 140203907735759)) (node (node (lf 44533509398537) (lf 1245208) (lf 44533509398537) (lf 44533509398537)) (lf 1396149973036711974) (lf 52232641372183) (lf 16846119099)) (node (node (lf 10256632912558071889926) (lf 123158724870216) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1564735) (lf 68725718556701) (lf 3457285)) (node (lf 56628003282983) (lf 40136939708425) (lf 9445746397716005191840) (lf 3506487))) (node (node (node (lf 4764917767) (lf 3342701) (lf 4764917767) (lf 4764917767)) (lf 3288719377) (lf 132505178595529) (lf 62129722695729)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (lf 1482905) (lf 123709622509781) (lf 1153060609606910172)) (node (node (lf 10805780631) (lf 126458870415456) (lf 10805780631) (lf 10805780631)) (lf 21475344444) (lf 139103322218653) (lf 3227925)) (node (lf 819750800968704134) (lf 972891882211819716) (lf 13208364209916567371846) (lf 3227973))) (node (node (node (lf 22541666164741) (lf 3252619) (lf 22541666164741) (lf 22541666164741)) (lf 1080961229026328744) (lf 1728595) (lf 1153054011731837104)) (node (node (lf 29138736029701) (lf 1966192) (lf 29138736029701) (lf 29138736029701)) (lf 12550824091) (lf 15101272217) (lf 140204578824415)) (node (lf 10478020865789331144716) (lf 117111747289221) (lf 69825364418639) (lf 3522845)) (node (lf 11879653543) (lf 6241787981) (lf 1941613) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 3506559) (lf 110511187370117) (lf 110511187370117)) (lf 33538661720085) (lf 1531274456545771540) (lf 1859763)) (node (node (lf 117108525703317) (lf 117659824472116) (lf 117108525703317) (lf 117108525703317)) (lf 33538661785629) (lf 16846119067) (lf 141304224686305)) (node (lf 123156108116120) (lf 118211393167559) (lf 53332690051153) (lf 3244331)) (node (lf 3020201997) (lf 5436465223) (lf 1135039063399170220) (lf 3473751))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12824a9c36d0941 0xf424aac3730aae 0x16242c1842d0aa6 0x2566430881c92af) (w 0x25762c1895b8e9a 0x128a4afc68b0da1 0x19ac23e496188c2 0x19ac36849638d4a)) (q (w 0x1dc03f800e92cb 0x1c9c3fc84a692cf 0x25ae09c89698e92 0x98c4b6c0e30505) (w 0x25c62b984b492df 0x1f3c4b9c8770ff1 0x1e5a4bbc4a712eb 0x25ee3a4897990ee))) (q (q (w 0x25f613181350542 0x21ac434497f81c6 0x1a944c1c81b1303 0xfd41f88172930b) (w 0x16402f8006930f 0xcb40ce829e9313 0x1d843bf818903d6 0x1c1438687070e1e)) (q (w 0x13c41ec498b800e 0x263e33f85ce931b 0x1b3a4c8c1190269 0x26c05349938c06) (w 0x1b9204dc3d9012e 0x17ac35f49958cf2 0x54a4ccc697132f 0x55205ec165017a)))) (q (q (q (w 0x5960b7817505aa 0x128c4cdc9730e91 0x1b4433682a0933b 0x1c8c43d879f133f) (w 0x26863fe88010e3a 0x3a4d1c6730945 0x125401789a581f2 0x1a5435f49a78926)) (q (w 0x26ae230847e9353 0x12ea4d6c87710e9 0x125a4d7c56b06fe 0xa0a4d8c10906b2) (w 0x19cc17a89b381b6 0x26de37789a8936b 0x26e649785eb1261 0x26ee47d84d711f9))) (q (q (w 0x26f626d84e11235 0x26f445384d71151 0x138426f891e937b 0x229c26e88ac937f) (w 0x21ac3ad49bf937e 0x1fe443b87ec8eb7 0x270e43587ae9383 0x1b0a4e2c8650fb9)) (q (w 0x21dc40c49c78d2a 0x161c4e5c8751393 0x1c9c42c8674939b 0x273e377868690b3) (w 0x1ffa4e8c8610f1d 0x1e2a4e9c83310a6 0x21ac3f749d592f2 0x1fe24ecc81b13af))))) (q (q (q (q (w 0xe142e849c99392 0x2776411882093b7 0x27862c389df8f6a 0x5324f1c9c30f19) (w 0x1fc2167c4ed059e 0x19ac36644ed90c2 0x124a4f3c4a113cb 0xb0447249e986a6)) (q (w 0x1a5436049eb857e 0x27be19386d093db 0x271a4f8c8770f59 0x1d0c08f49f38de6) (w 0x1d0e4bc87ac823f 0x27de1a189f5853e 0xa124fcc3530935 0x21dc42549fb84c6))) (q (q (w 0x1b1a4ffc82d13fb 0x1c543a34a018bd6 0x1d76391875c8e8f 0x1f8a501c8190b0d) (w 0x7ac1e88783102e 0x281e07d800e940b 0x101e203840b13cd 0x1b0a205c387001d)) (q (w 0x282628189e785ca 0x1e160f587190f09 0x1282505c46b0929 0xc443614a0d92ca) (w 0x284634c81f2941f 0x1252509c31f0685 0x150c1ec4a158a8a 0xfac1e34a178a62)))) (q (q (q (w 0x21ac3c64a19878a 0x28762f886c69437 0x208c3c94a1f8a8e 0xa14511c7f51443) (w 0x98c513c481144b 0x1384268891c9453 0x28b64ec85889457 0xd4c2a180f90935)) (q (w 0x28c619881f2945f 0xd12519c9f110e9 0x28b42424a3593c6 0x28e641187f4946f) (w 0x20b251dc17911b5 0x1a44368482d90ee 0x28fe2f5865c947b 0x197a520c6970a01))) (q (q (w 0x14cc1ec4a438bd6 0x291e3398480948b 0x1c54524c78303d5 0x27f443a4a4b83ea) (w 0x293629f8a0e93fb 0x293e27883f107b1 0x54623a81510a01 0x3a528c9650945)) (q (w 0x58a529c127024a 0xe0448e4a558a36 0xc9c1524a578716 0x296e3a1833e94b3) (w 0x21b252ec363001d 0x1aa414189d193a2 0x297e06d851b0606 0x1aa2530ca17134d)))))) (q (q (q (q (q (w 0x4245034a6393a2 0x29961ae83d8940f 0xf62533c51b0d51 0x125c24d846d07ee) (w 0x7741088199005a 0x29a61ab85af0b66 0xc6c1e480250529 0xd4c24d854107da)) (q (w 0x11b423783d9001e 0x13d43414a6b8d02 0xd4c00783d904de 0x29ac24b849506b2) (w 0x7b40f88a6b940e 0x29a415e82b7037e 0x41424d4a6d82ae 0xf64007854306a6))) (q (q (w 0x29be530846d08de 0x27e2536ca6d1186 0x29c623683d90a86 0xd4c1e483ed0935) (w 0x11b423783d912ce 0x29d61ab849694e7 0x3d40074a7394e6 0x29ce5398a778202)) (q (w 0x16c253cc083028d 0x29f60c08a7b8bbe 0x107c53fc0550791 0xd7c27a854c9503) (w 0xd7e24b849514c2 0x49452982770d06 0x293c24a4a83827a 0x29de53b8a4f892e)))) (q (q (q (w 0x7c427c86d90d41 0x2a164bc88668db3 0x2a1e2358a77096d 0xc9c3548a85053d) (w 0xfbc2d74a858d16 0x2a2e22d83eb1513 0x2a3645482bf11f9 0x11ac09e835f14a5)) (q (w 0x228c15b88a486bf 0xaec15f88f8951f 0xaec4864a8f951e 0x1ac43414a919152) (w 0x4f4092849504ee 0x27ba09ec46b150e 0x43c33684b70aa2 0x1e5c43a82a5053e))) (q (q (w 0xc9c1a187ad0e4e 0x2a561ae84929527 0xa7a54bc6b107b2 0x3cc0074a99864e) (w 0x296c14f40f381fa 0x270c4344a9b864e 0x2a1254fc33f153b 0x21ac3b84aa185ee)) (q (w 0x21843d84aa38f1a 0x2a9e1a28aa58ee6 0x29ce029838114e5 0xf62554c3570b65) (w 0x1a7c3414aab88da 0x2abe3928872955b 0x29ac530810714e1 0x29ae0df81ed03e2))))) (q (q (q (q (w 0x29aa538c105001d 0x29ae26b82bd056e 0x3a558c6730505 0x12dc0178ab38176) (w 0x13d427c8493092a 0xaac1614ab588d6 0x2ae60f886a0956f 0x184c1e889c51081)) (q (w 0xe4c2358a609577 0x20045064abd80a6 0x1e7c38e872310f6 0xc9c2ac829f0f36) (w 0x2b060c085b0957f 0x21ec3fec8610ff9 0x19cc4f78ac38942 0x2afe2ac8abf0cda))) (q (q (w 0x1f4a562c2f50689 0x2b2640e8ac790c2 0x2b362c38acb875a 0x2abe3d08aaf0d4d) (w 0x1e6a567c6950dc9 0x2b4643d879b90c2 0x220a569c6d1053e 0x217c3864ad580d2)) (q (w 0x2b66003877f15af 0x1f6c38387bb06a1 0x8442ff4adb87a2 0x5ca56ec5af0b66) (w 0xc3c0f9414f829e 0x2b7e4308772861f 0x1f7a187c309061d 0x2b5e1e8800715ae)))) (q (q (q (w 0x1c384870b023d 0x145c4c28580823f 0x1aa2385c66b0bc2 0x1aa24c2c71b10d2) (w 0x2b8e2c48ae19306 0x2b9639387970545 0xa02573c36315b9 0x21a43534ae984c6)) (q (w 0x2bb642f87de95d7 0x16ba577c5590941 0x21ac3e84af18bbe 0xc9c4fb4af38fde) (w 0x2bd613681f293ef 0x16c257bc5f70b5d 0x1a643414af98bee 0x3c0f98afb84ea))) (q (q (w 0x16bc2d88361031a 0x98c14f4afd8bee 0xc2c18981f295ff 0x29162a38a449603) (w 0x1b42581c2310139 0x1c6438b4b059396 0x9dc34d86828e2f 0x2c2ff81ef0e06)) (q (w 0xf6456e847106ca 0x29ec3524719857a 0x40c07b800e960f 0xa5c17b8a8e81ef) (w 0x2c2613886828207 0x219a585c81b0b05 0x208c4004b0d92e6 0xd3a588c79f161f))))))) (q (q (q (q (q (q (w 0x1f6c589c7070f76 0xa3455b4b1587a2 0x2c5e40c8582956f 0x128458cc7f90e4e) (w 0x144c58ec4611637 0x2c861938afe963f 0x2c8e14081810b65 0x1a0a592c32715a5)) (q (w 0x3a423f4b278d2e 0x17f40f94b298a2a 0x1b0c34b869907b2 0x2cae5228b010d8e) (w 0x16ca596caf10d49 0x2cc623e8b2f868e 0x1aa2599c5f707b1 0x10c42c34b358d16))) (q (q (w 0x2ce64c18588966f 0x2cee27183b30b65 0x160c59ec9df067d 0xaf458e88fe967f) (w 0x144c1b38687095a 0x19cc23e4b1d8aa2 0x8bc58e81be9683 0x27642c14b1d80a6)) (q (w 0x1e5c18f8afe9687 0x2d1646987ed0e4e 0x1e2c5a3c2f712dd 0x243c14f87970e4e) (w 0x2d1423f867308c2 0x2d16071831f0a26 0x2d145a4c4ad0d0d 0x1a9258ec19b163a)))) (q (q (q (w 0x2d163f8871d10da 0x2cb25a5c4610941 0x160c40d871b10d2 0x12b427183b3169b) (w 0x2c7437386890d0e 0x17242e5857d0aa2 0x2c762898479113e 0xbdc54fca9f0d51)) (q (w 0x2d462898905169f 0xa0c5a9c9e3067d 0x1c9c3cb8afe96ab 0x10c42c44b5790ce) (w 0x23fc1c288fb16b3 0x21a438d881b16ae 0x23e2583c513160e 0x2d3e2898b07169e))) (q (q (w 0x197c20785f507b1 0x127459d4b578cca 0x77c5ab8b51169e 0x6fc0f982bd03ba) (w 0x1a7418f822f0d0e 0x1b9437586890d36 0x14c0cd857d163a 0x2c7623c85c90b96)) (q (w 0x160a59dc5131699 0xecc59d4ae195c2 0x1a2434384ad09c6 0xabc37586e70aa2) (w 0x197259dc4790afa 0x2c725a6c6650416 0x2c762e485cb1676 0x1a7411782af0669))))) (q (q (q (q (w 0xe4c20a86e50dd6 0x14c494868709ae 0x2d3e25686e49677 0x1a1a5a4cb490dd5) (w 0x29ec3534b518986 0x235a5adc86914f7 0x1c6c5ad4b5d96a2 0x2d6e17b833f0f5e)) (q (w 0x29a59dcb5d1675 0xbf444488bb0122 0x1eb409c833f00ce 0xa943cb87270e92) (w 0x2d6c47c88fb0232 0x21a457886a696b7 0xd0a578c7af0e36 0x1a6c2ba4b5f849a))) (q (q (w 0x2d8637586e7082a 0x1a0c20a84f70ae9 0xcd416e82d90dca 0x12745b0822f055e) (w 0x17242e5857d1676 0xedc332892e85bb 0x77c0df44f789ae 0x2c7416e4b3b844e)) (q (w 0x2c7634e81f285bb 0xd145b0ca9d0d4d 0x23fc5b2c2f716c7 0x77c2ef81bf056e) (w 0x2d9e332865d0472 0x2da613182f71535 0x243c0df82bd11fe 0x2a9c0ec4b6b8336)))) (q (q (q (w 0x1ac2ee824d05ee 0x6d415b88ed11fe 0x66c5b3893916d6 0x2b040eb4aa78d16) (w 0xeb43eb87230eee 0x17fc03585dd0862 0x6cc33288ed1272 0x103c55381ed044e)) (q (w 0x135c1c9891d07a6 0x66c1b3893d1252 0x1a8c2e485cb00a6 0x4644694aa78d0e) (w 0x1c9c3fc84a716cf 0x1ac2ee83ad0f9e 0xa8a5b5c3670862 0x98c2538b6d9622))) (q (q (w 0x135c4854b6f8232 0x2dc64738b6b121a 0x2dba5b5c55916d5 0x2afc48a4b738ab2) (w 0x13dc1c9840f0cca 0x2afc5b84b7586ce 0xd9c0df822716ea 0x2dc62ac80530336)) (q (w 0x1b3435386350b0d 0x1c8c43a88691042 0x1ebc3da87270e36 0x23a25bbc68b0f5a) (w 0xd1412688eb09ae 0x2de64dd82f716ee 0xbdc5bdc5e30d4d 0x1e0c46881eb16fb)))))) (q (q (q (q (q (w 0xca41e887e30e2a 0x257c233870b0646 0x1fe443a88690942 0x206440d87270e36) (w 0x10c41c9858707fa 0x1a2c1b38b790732 0x177c5b1470b8ab2 0x248c332865d0472)) (q (w 0x1c562e5840f0702 0x1ebc2ef871b15d5 0x8e449783450cba 0xe4c1db84f709ae) (w 0x14c4dd82f70e2a 0x197446f47158b96 0x237a3c1cb650bbe 0x1e0c11c8aeb8cca))) (q (q (w 0xe641c9840f11a2 0x2dc415b870b0e2a 0x1a1c55380530d16 0x26043a5470b8b96) (w 0x208c3eb47158d5a 0xeb43ebc7770f07 0x17742188b6383b2 0x1c2c4714b79849a)) (q (w 0x2dd65ba894e8e17 0x13dc1c9840f0cca 0x1b3431b86a696ff 0x1c9c38d887510d2) (w 0x161c1a288191036 0x242c17b843116ee 0x15643458abf11f2 0x2ddc26b890c96ef)))) (q (q (q (w 0x77c5bf88e3157e 0x2a9c38581b5057a 0x172c029819b06ce 0x2b04140470b8d0e) (w 0x1d4e3928752954f 0x2d743854b778276 0x4e2385c2dd113e 0x37445d4b7f821e)) (q (w 0x206c20f85889703 0x21a4482871b0cca 0xc9c2ef86a5160e 0x7740ef85b1157e) (w 0xd9c47c89090d16 0x144c2e485cb0336 0x13b44364b07836a 0xd1c35284851707))) (q (q (w 0x2e162d885b30bbe 0x19ac23f4b878d16 0x21b43fa8b898d52 0x1e3c3c9871d0e46) (w 0x144c17b896f1717 0x2e3615e8b0701c6 0x7745c68b871231 0x38c0da85130b92)) (q (w 0x1a583c2bd160e 0x2e3e3878b8d8e1a 0xa2433681811709 0x144c17b8b8b0506) (w 0x1c743f8847e9723 0x1aa4141886d0ce6 0x2bcc1d34b939716 0x1d2c09d4b95890a))))) (q (q (q (q (w 0x2e425ccc71b172f 0x1c2c44f80e30b92 0x177c0c085b69737 0x11fc4e08aee973b) (w 0xbdc5c94b9f88c2 0x2e8e27186869743 0x17bc1ec869f03e5 0x2e96332865f07de)) (q (w 0x1fbc142867308fd 0x257409d4ba78f1a 0x2ea627f80ca92bb 0x3c0f88bab8d42) (w 0xa4c0cb81bf0d06 0x2eb647282b7051a 0x65c3418bab001d 0x2eae0f8828d0526))) (q (q (w 0x2ebe35181bf11a2 0x1c8411c877503a5 0x4ec482874f174a 0xaac15b868316f2) (w 0x2eb40358baf0372 0x138c25584af0716 0x15f41b38b850d0e 0x17242e580530336)) (q (w 0x2c1c28984790d46 0x2e6c44f82dd0e16 0x2e525c2c68b0732 0x16cc3328347083e) (w 0x89c5bc8bab129e 0x12ac25782b7037e 0x2424035868709c6 0x15f41b38b8511ee)))) (q (q (q (w 0x17242e580530336 0x2c1c28984790d46 0x2e6c44f82dd0e16 0x1ac09d4b858732) (w 0x1c6c3a58b8711ee 0x16cc1a384850fde 0x17245c281810a26 0x227c16e870b160e)) (q (w 0x2e1e0f786a0970b 0xd94341819907aa 0x2ebc01882ab056e 0x1a942ef85b10b5e) (w 0x258a5cac6a30d16 0x16c42d985df068e 0x242415b81bf1756 0x1a8c3f78869172a))) (q (q (w 0x19925d2c51308f2 0xfcc1d385ff083e 0x89c2d885b3068e 0xd9c0df8baf03da) (w 0x23425d6c6a300a6 0x1ac5d68baf856e 0x12bc5d2871b0fa2 0x11e434384e30956)) (q (w 0x2c1c5cd83990afa 0x172416e870b113e 0xa925d8c0530b96 0x239c5d683270262) (w 0x2ec447288f7056e 0x2e9438d87990fa2 0x1a1c27184ab095e 0x11e42e4819b0afa)))))))) (q (q (q (q (q (q (q (w 0x2c1c5cd8b850732 0x172c44f82dd0e16 0xc9c5af4b8580a6 0x2eb6474890b1246) (w 0x2afc1938b5f11d9 0x2ec6032813896bf 0x1c9c05387491136 0x12942ff87f907f2)) (q (w 0x89c23081190cca 0x24f42d781ed0462 0xeec1db81bf1232 0x249c15b83850766) (w 0x14c1b388f71212 0x2ece34385c90b96 0x160c5dac55911b1 0x1a94434871b1036))) (q (q (w 0x138c1d985af0bbe 0x1a2c28984790afa 0x1fc45a0829e976f 0x1c743cc83471683) (w 0xc9c436871b0b66 0x242c5ca8ba51756 0x2edc1c284af0956 0x2ecc46882b7037e)) (q (w 0x2c1c5cd8b850d0e 0xb7438584790a26 0x227c2e480530336 0x1e5c5a042dd8d46) (w 0x219c43687270e3a 0x2d061f58364960f 0x177c2d88661032e 0xd1c5838b858d4a)))) (q (q (q (w 0x43c1524b0788f2 0x11c43938bab0f2e 0x17b435283d910ce 0x2c1c2d785b30bbe) (w 0x1a2c36486a3064e 0x2eac3a58b7e960f 0xf6443484710e36 0x16cc2ef85ed0d4a)) (q (w 0x1a2c36486a30b5e 0x154422f84b696ff 0x4e42c1847d021e 0x1c743a5881b0fe2) (w 0x2e14434886d0e36 0x242c0358b7f068e 0x6fc1618b0711ce 0x144c23c868b0336))) (q (q (w 0x2d060188b40960f 0x2ab25bfc5b10cc2 0x7cc1ec8b8588e2 0x16ba5cac5ef0bda) (w 0x6e41558b9516fe 0x662583c479160e 0xadc1028b7f8062 0x196c0df85b10b5e)) (q (w 0x1a8c3818b07044e 0x196e342857d0d92 0x1982583c0e31741 0x1a9420f8b958bbe) (w 0x206c4368b9b8b12 0x1fbc3f8871b0e3a 0x43c09a4ba18a26 0x20644338b9a974b))))) (q (q (q (q (w 0x14c32d4b9b8a26 0xe2c1c285c90b96 0x2cc232dc2dd113e 0x1c9c3cb829f0ce6) (w 0x23e45d08b9b064e 0x6d415e81dd03be 0x172c0cd8b070cb6 0x227c289868b0b92)) (q (w 0x1b2416e86a30e06 0xf94352465b8afa 0x2e6e41c85e69663 0x2e861e887db0e0e) (w 0x2eae45c806b117d 0x16243b9c9590ee5 0x1de6392877892b3 0xe9a5d9c7250f41))) (q (q (w 0x7ca5dbc5891592 0x17741d64bb98366 0x2ef60358bbb8862 0xa8a4fdc0e313f5) (w 0x2efe1d386730262 0x7aa5e0c7250f29 0xadc0df4ad995b2 0x1a0c35081f11787)) (q (w 0xd94239826f07aa 0x16bc2d88031001e 0x25640e94bc580a6 0x225c125843312b3) (w 0x25625e3c06b16f2 0x22341268065086e 0x2eda4accbc71246 0x23cc443843100ce)))) (q (q (q (w 0x89c053895911d2 0x1a7437a81f30462 0xfac1fa8683178a 0xd94044847304de) (w 0x6040c78193001e 0x16bc2d883470062 0x2f16029819b06ce 0x1624474843111e5)) (q (w 0x8c411380a712b2 0x17fc0f983f907de 0x2f1e0cd86f50d3a 0x4e4066810f0195) (w 0x17b41ec84ff0276 0x23dc0358bbb129e 0x1f4440d8bc7124e 0x1a94434871b0e96))) (q (q (w 0x11cc13786830d12 0x64c0cb800f0112 0x1a8c02983670302 0x10cc5db4bc78bbe) (w 0x23dc053806b1136 0x17fc37a8659124e 0x6fc0f68231044e 0xd94013802b056e)) (q (w 0x2f1c2d9834707e6 0x14c1b38bc5057a 0x38c5c84bb78d46 0x38c5d34b919212) (w 0x1ac5bc8904974f 0x12140c08b2e978b 0x2e9e07187ef174e 0x1ac5e280e31732)))))) (q (q (q (q (q (w 0x2e2c1414bc58a26 0x38c5e4c66d178f 0x2394583cb0705ee 0x2f1458388fa9797) (w 0x144c5c886f51796 0x2f162898b069723 0x11fc1a3866b1659 0x1c6c43487ef146e)) (q (w 0x2cb628985891036 0x7cc00782e5029d 0x6441fb83f90d5a 0x16cc56e85df0422) (w 0x11f25e5c6a30b5e 0x22ec5e58347177e 0x1f4c59680cd01ba 0x1c743cb87ef10d2))) (q (q (w 0x206c40e87270e36 0x241421885891032 0x23ec48488f90dea 0x2e442898053178a) (w 0x6d40d983670336 0xd9c32d8bb71722 0x11e444f85c90336 0xb74289838b070a)) (q (w 0x2cb621883a48cb7 0xa7a5c8c77f03d5 0x6d44854bb78ce2 0x1ac1d54bbf91d2) (w 0x2f363ef83d09797 0xc1e186830703e5 0x1aa2186ca9d0d59 0x1fbc434847d0cd6)))) (q (q (q (w 0x1ac4794bcf8e36 0x9344744bd18862 0x21425e9cbd11246 0x2f5640f885190a6) (w 0xe925ebc5890c9e 0x1bd44a64ac99592 0x1bec4a74bd98dde 0x1a1a5edcbd912a2)) (q (w 0x24945a7c695169e 0x1a645844bdd924e 0x89c0ef81f3037e 0x2de25efc665169a) (w 0xaf44844be180d6 0x17ec2d84be381c6 0x1a740ee83d903e6 0xabc37281bf0d36))) (q (q (w 0x1a1c5a484ad045e 0xfcc38c4be580a6 0x6d40ee85b10b66 0x2f6c37a8be111ea) (w 0xd9c492895117ca 0x17242e5819b0afa 0x2bea38cc38b070a 0x63400781f308e6)) (q (w 0x145451b4afb8322 0xb7c0b988cd17cf 0x11c4017802b0d06 0x2f8c0f983d906ca) (w 0x1abc2fc85f7068e 0x16c42d986b90d6e 0x2f8447b81b315f6 0x2f6c37789270862))))) (q (q (q (q (w 0x1724029819b06ce 0x11e438c838b070a 0x253c2188a3695f7 0x38c2f583470a2a) (w 0x24242d885b3119a 0x6cc15e81dd1656 0x17ac5f0894e97c7 0x2fa60cd83670b62)) (q (w 0x2fae3c6886b0e95 0x16ba5f6c03106c9 0x253c5ef85eb1682 0x2f8c47b8be917c2) (w 0x2f743438b4f0956 0x66c1b3871915f6 0x11e42e485cb00a6 0x66238cc38b070a))) (q (q (w 0x1b1c1488afb841a 0x16bc018836507e2 0x2ade0ee8ab69683 0x2d060ee84791681) (w 0xf6434b8ab70d05 0x1a1c2558b410bee 0x2d061c583850b92 0x15f41598579096d)) (q (w 0x227c32d87190d92 0x9345494bdd8716 0x2f8e47489231216 0xfac1fa8089014d) (w 0x225c5f4c5af0062 0x2f8448a8a930496 0x221a5f1c36717c6 0x239c549825117d2)))) (q (q (q (w 0x8c41138be311e6 0x1a5c1ec8bdd037e 0xe2c2e480530d06 0x2adc342865b0e32) (w 0xe145a086fb03ba 0x16ba549c89f0336 0x2a4c239800f0062 0x215a549c5c900a6)) (q (w 0x2f763db864f0e4a 0x1abc34184711665 0xe2c2e48ab71526 0x1e6c54c4a939682) (w 0x1e6e4858bad0f62 0x233a55bc0250111 0x275454c4b4197c2 0x27ec4ea8afe975b))) (q (q (w 0x2f8e48a8905064e 0x290a5f4c0e30509 0x2f8c5f7c6fb03be 0x1a1425b4be38336) (w 0x161c28185510d86 0x2fc6340867b0b12 0x1c1c5f9c7610311 0x545fac0070e0a)) (q (w 0x1c9c3a4813b17ef 0xbcc3cb81150222 0x98c54d8a9912fe 0x2fe607181c3064e) (w 0x66c5fc8bef1229 0x196c38c81b517c6 0x24125f1c5cb113e 0xaf42e58be317de))))))) (q (q (q (q (q (q (w 0x10c459783a697c7 0x2fe642987d497df 0x1f545f74bfb8e9e 0x23ea390c74f0e42) (w 0x1e5c390890b1642 0x2e02390c7490e4e 0x1c8409d47d581c6 0x31c13b47218faa)) (q (w 0x1a0c16f81f2818f 0x1adc35785f90a02 0x2bf657e85b107b2 0x2fa25c0cbfb0275) (w 0x924393878b17ea 0x27dc08881150f2e 0xc9c131897f15fe 0x2ff657c83d897df))) (q (q (w 0x2ff25ffcaf30901 0x14c57e8c0188e2 0x2bf60d9838b0b92 0x21d454c866d13dd) (w 0x30163938c038f2e 0x234c603c5871032 0x10c421b888c9813 0x2740538c091817)) (q (w 0x2be41b2802b08b6 0x78457e85510b66 0x14c0cd857d03be 0xe2c1c284790b92) (w 0x18cc0d981b51526 0x227c32d871917c6 0x22fc17a8a9a83bf 0x242c47d8b2b04c6)))) (q (q (q (w 0x2f9c45d4afd8336 0x1845f74be7965e 0x10c43ea8be70e42 0x14545978a368e43) (w 0x10c43ea8721117a 0x77c15e8afd1656 0x70c0da81b317c6 0xe142e4819b06ce)) (q (w 0x227c32d87190716 0xd9c5a041df9526 0x2bf65f088e68e43 0xd0a5a0c19b0e41) (w 0x2d0444f4be38f62 0x19c4434b4183be 0x2e045dd4be780d6 0x256c2c44bef80d6))) (q (q (w 0x1a5c5fe4c098276 0x30362fc85b097fb 0x1ebc5d3c86b174d 0x303e28a82f5068a) (w 0x2d061c28b4111a9 0x1e845f887251049 0x98454d8a9905ca 0x2d5c10386c68e4b)) (q (w 0xe1446a47a187da 0x14c3d08bde96af 0x2ff434147a18bfa 0x30041c585c90556) (w 0x4ea5f8c38b0b92 0x2ff60718aff12f6 0x172c3428a4311bd 0x2fc402981bf044e))))) (q (q (q (q (w 0x290e54981df1682 0x2b5a608c66d0da1 0x34c07081150a0a 0x206409d81390b06) (w 0x108460187270e92 0x4e2609cc070852 0x43c60ac2a512f6 0x1ac6098551096e)) (q (w 0x1bec48a88f3064e 0x2fc40cd8a430d0e 0x2d0432d871916ae 0x300444f8a9303be) (w 0x77e1c585c91526 0x120438cc9d70e95 0x1c1c38280069487 0x2382549c1150e0f))) (q (q (w 0x1e2a0efc65b03be 0x214c3ba465b92e6 0x1c125abc74f1683 0x2c4e00387059626) (w 0x26445f8c99b0949 0x160a600c4610232 0x2db42524c138a2a 0x306608c8263182f)) (q (w 0x129a58fc559163d 0x80c5024c1b821e 0x9a419286a50d52 0x155c2a983dd0cda) (w 0x160c2c482a3054a 0x2064433879f08fa 0x200439387230fda 0x144c08c84a50ff2)))) (q (q (q (w 0x18f42c44c1d88c2 0x1c6c3b8881b03aa 0x11f447387ef049a 0x16c41a38181031e) (w 0x245428985df0b5e 0x15434283c88c7b 0x1c3400381170272 0x3844ab87df0e1e)) (q (w 0x242c23f842501a6 0x11f420f8431068e 0x1d2c40d87f10b12 0x21a4436871b0e3a) (w 0x154458d47df88c2 0xaf40df822f0dda 0x18f43ef86a50d12 0x172c02988f9122a))) (q (q (w 0x307423085130b92 0x2ebc37a83670336 0x242415b89188c7b 0x66c1b38c1d0c7a) (w 0x11fc38c81348c7b 0xd9c58f863c8fbf 0x238416e88d9178a 0x2c2a31ec89f03be)) (q (w 0x11f24abc71b0aa2 0x177c33585af068e 0x2c2e3f786ad0d52 0x45409c4c1d90d2) (w 0xd9c5cf88d8983f 0x308637788e301c6 0x2c4a611c6ef11c5 0x144409a8113022e)))))) (q (q (q (q (q (w 0x12043a4813b002e 0xe8423080e30fda 0x206409d84810b0e 0x1fe439387490fda) (w 0x1184611855915de 0x308661080e306ce 0x27ec38780151719 0x1c9c0f5878b0efe)) (q (w 0x45417382f30482 0x2a6c4fb87970222 0x98c54c8bfd12fe 0x21843a64b8d864e) (w 0x4d4612c7b117fb 0x308661088d8984f 0xd9c614cabf11a5 0x66c15b8c2b91c6))) (q (q (w 0x18f43778c2111a2 0x2bba610c89f03be 0x129258cc5591632 0x308446c4c2d88c2) (w 0x1a543734c2183be 0x30c608c88d8985f 0x2ca2619c89f03be 0x22f447c85151686)) (q (w 0x15440df8b2b057a 0x1a5437386e5045e 0x243c2308aef1232 0x172c02983671866) (w 0x308434384e30702 0x15f423c81df0c7a 0x11845774b438ff2 0x30d649c894f1867)))) (q (q (q (w 0x2cac1268c0f1185 0x270c3f74c0f91da 0x233417a8b29068a 0x30cc47b8b2b049a) (w 0x30d44688c0f08c2 0x30bc51f85c906ce 0x6d40dc82b7055e 0xe041db85cb1686)) (q (w 0x18f4610868709c6 0x227c2be847903be 0x2e9c3a549c38ff2 0x1f5446181350a2a) (w 0x6e415b8b2b11fe 0x2d0c52c890e9687 0x17240cd83671866 0x243c18f82a494b3))) (q (q (w 0x66c49e8b43185e 0x1fe44e18a59185a 0x17242e583670f2e 0x308434384e30702) (w 0x15f423c81df0c7a 0x2ca446649c3913e 0x24f448484611656 0x6e415b82af185e)) (q (w 0x2d0e28a88bc94b3 0x8bc2a88b2b0b06 0x296448c8c2f159e 0x66c615890e94b3) (w 0x14443824ba78d92 0x44c02f89890902 0x230c45c84611632 0x26d459447058faa))))) (q (q (q (q (w 0x14542c1855911fe 0x1f5409a813b0e0a 0x6d40dc82b71656 0x172c1b38a59174e) (w 0x1a1c27183810732 0x11e40ef863d1842 0x1e2c3a4889f0afa 0x270c39388190fda)) (q (w 0x2d7c15e88fe8e0b 0x296655f8939171a 0x2cac2c185151185 0x30bc567822f0aa2) (w 0x30bc6154b5f927a 0x1c8c3cf82a5063e 0x118408c84a51002 0x296440c838116be))) (q (q (w 0x14c14b8b3b0cca 0x11e434384e3076e 0x1eb438285cb0afa 0x18f461089c30e4e) (w 0xd9c0cd889f03be 0x18f626b839283bf 0x2f8449c47059252 0xe2c52b866511da)) (q (w 0x2c9a391c367081e 0x17c420f83d90e4a 0x2f8449786650cbe 0x246c49988eb121a) (w 0xe145a884af0956 0x66c1b387230e0a 0x77c2e485cb00a6 0x24ca257c89f0d0e)))) (q (q (q (w 0x1c9624e84d716e2 0x23dc4e1cbe1124d 0x12740cd836716e2 0x103c3328b7514b3) (w 0x12bc24e87250726 0x89c0d981b9185e 0x172c029819b045e 0x12be34381df113e)) (q (w 0x13dc1c9840f15d5 0x14c24e868703be 0xe0446a47258b96 0x93456288c095d7) (w 0xe4c26b88eb1656 0x161c21889bb15d6 0xadc34387ad1032 0x16ba562c053037e))) (q (q (w 0xe4c1ec83b30bfa 0x2d7e34c81f30d2e 0x4ec5b8cbeb0509 0x1c4c480df030a) (w 0x7ac3bf870f0e1a 0x4ea4c4cbe11376 0x2e3606f8b7580c2 0x1c3438e80070e9a)) (q (w 0x1dfc2c3870f103a 0x239447481eb0862 0x7d45af83811312 0xc8c194869903e6) (w 0x11a44b281170d06 0x1284253845f0ce6 0x2b1439387f910ea 0x17240cd83670ab2))))))))) (q (q (q (q (q (q (q (q (w 0xadc24e868703be 0x227c02981bf0556 0x23dc26b89c28e1b 0xd9c392870d1266) (w 0x1a1c0ef889f0336 0x12bc0df82af185e 0x3032386c5cb00a6 0x18cc387c25f040a)) (q (w 0x1c9638684af0b92 0xe4c2078a3f0e1d 0x1fe2387c053093a 0xbd4577834513e2) (w 0x2cac5ef88c108be 0xedc4dd8933125e 0x1c3c1cc838109ae 0x1a1c0ef85c906ce))) (q (q (w 0x6fc1578c2f056e 0x8e42e58053095e 0xe4a386c7250e1a 0x18cc33284f7081e) (w 0x2b3c61488e289ef 0x12741b38393082a 0x154456789328e1f 0x26ec4868b6f157e)) (q (w 0xaf4387839909ae 0x66c1b3870d036a 0x77c44f85cb00a6 0x135c494470d8d0e) (w 0xbd4460470f870a 0x98c59589331536 0x138c47e838b169e 0x172c0cd857d121a)))) (q (q (q (w 0x1a1c386870f095e 0x1c9615e81b503be 0x1c3439284c311b1 0x1e840f947258d0e) (w 0x24bc34b869907b2 0xe2c2558be10d06 0xd9c47584e31236 0x17242e5819b0afa)) (q (w 0x1dfe02981bf0556 0x103c5f08a3f1271 0x130c4768705123a 0x1c3438787250efe) (w 0x14c0cd8367095e 0x1a1c0ef889f0b96 0x1c1613182a2895f 0xf62386c1df11ad))) (q (q (w 0x12541f8870f8a5e 0x15043874725892e 0x3c01784930eff 0x11ac25b87250176) (w 0x2ed4029838b0986 0x29b448e47a18aa2 0x24e44768be114ae 0x1724029819b06ce)) (q (w 0x270e23584b69313 0x27c60da82b31312 0x24e44768be11239 0x66c3908aea947f) (w 0x237c0298393036a 0x1c3437d84c309ae 0x2baa390c89f095e 0x269a536c36717c2))))) (q (q (q (q (w 0x117c45c8ac58a8a 0x1fe43c68aef136a 0x206440d87270e36 0x239447484310b0e) (w 0x12741c9836714da 0x1a5c54b4a6d91be 0x28fc20a84b10d06 0x66c1b38a6d13e2)) (q (w 0x1e8437d85c900a6 0x6d444f84af0e1a 0xf62258c7210556 0x1a0c34b86b113d2) (w 0x29b620f83c893e3 0x33409d8a810b0d 0x20643a485410936 0x2a0455589f09503))) (q (q (w 0x117c4f84a8186ae 0x2a0439387f915de 0x12c41c283811312 0xd9c0da87210556) (w 0x1c343d086fb0b92 0x161a258c89f095e 0x206c1a287218c76 0x1b343c6871b0f5e)) (q (w 0x21d4577866b136a 0x2aa243ac2f50ff2 0x10c460349898b92 0x22f445f88c913e3) (w 0x241421888fa9503 0x1c9c3d6833f05ea 0x234c1938c03180e 0x66c37d87a11502)))) (q (q (q (w 0x243c4f889389503 0x15144d3846b123a 0x1bec029819b1502 0x27c60ee89890f42) (w 0x2bbc45e845f1589 0x206439387f910ea 0x242c48a84310b0e 0x26244f88abf11f2)) (q (w 0x66c1b382c303ba 0x1c343d086fb00a6 0x21d644f84af0962 0x247447cc4311271) (w 0xd9c4698abf180e 0x12c443a84c309ae 0x12bc37d819b0f42 0x12c62578c230e1a))) (q (q (w 0x249c3d0c38114d5 0x2f6c15e88f717c2 0x1a8c2e4819b06ce 0x1e8243ac0530dde) (w 0x1c923d0c5c900a6 0x1c961c984c308d6 0x2dac3cb8a991229 0x19cc40c879b0e4e)) (q (w 0x15642818b190b06 0x1e6e1b381c3147e 0x126c4c4c46f14b9 0x281c15b879b092a) (w 0xe2c342819b00a6 0x281c37d87a10e4a 0x1c34258887500a6 0x2bf23cdc89f095e)))))) (q (q (q (q (q (w 0x28fc2ac8c07056e 0x23a439284310716 0x66c1b388f30f42 0x1e6c15e8053140e) (w 0x1bec38684b110ea 0x3a257c89f095e 0xaf446744b1832e 0x129433982a28e4b)) (q (w 0x237c5f088d48f37 0xd9c35086eb0dea 0x12bc44f85cb0336 0x14c1c9841507ae) (w 0x27c61b185b290eb 0x3a52cca591299 0x1a0c2378a6b93e2 0x1724145829110ea))) (q (q (w 0x1e8411781f10e4a 0x9bc535428b80a6 0x2a0633984a490eb 0x1e6e3cb87f90f35) (w 0x130c2358a610635 0x12bc029828b0716 0x4b2145c1f103da 0x13d4341831b84de)) (q (w 0x125c25b83f107b2 0x130c2358a4f092a 0x14c50385c90716 0x13dc52c4a4f8372) (w 0x1a1438586eb0e46 0x12bc0ef85cb0336 0x227c0298393082a 0x1c2e018800e89ef)))) (q (q (q (w 0x126c340846f052a 0x14c27b8a07092a 0x6e4113822f057a 0x1c8e527828b0f42) (w 0x29a43ac28d10e9 0x19844ac80ab02d6 0x3c23784970b5a 0xa540c08ab7032e)) (q (w 0x140c2a684f710ea 0x172c0cd83670e46 0xaf4503889f0b92 0x8c4392857d095e) (w 0xa2c0dc8227045e 0xe4c20783d707a6 0xa2e02987a1149e 0xd1427bcc250271))) (q (q (w 0x1c9655281d28e47 0x14c15e828b1785 0x1e8608c879a8517 0x235a43ac327153d) (w 0x21d20efc1df0516 0x37c09d428b8d16 0x256652d8afe90eb 0x160c0878551096d)) (q (w 0x1d2c40d8135149f 0x146c35488690e36 0xbdc53088bd01b6 0x232a52cc46b122e) (w 0x298654d82f514c2 0x66c52c826316d2 0x296623584c300a6 0x19b43458a61122d))))) (q (q (q (q (w 0xe2c261846b14b2 0x12bc44f80530336 0x29f43534a598e1a 0x2dcc46c4a618502) (w 0xd9c0cd889f14b2 0xe4c26b8a6e94b3 0x29644694a6f80a6 0xa0c33686a894b3)) (q (w 0x1c6c3c6886914fb 0x2ade3d7833e952f 0x1e34376871b063e 0xbdc52f82830d12) (w 0x255c3c64ac581b6 0x36c17b8283158a 0x218c3aa49578a36 0xe142618abc8eab))) (q (q (w 0xbdc4ac4a6f94de 0xe2c47c8a5692b3 0x1c6c40d85890f42 0x1aa443388690e4e) (w 0x219c53047a186ce 0x4643cd87270f16 0x2c7247cc2f704c6 0xf440d987e31496)) (q (w 0x145c28388f9147e 0xc8437686890f42 0x1bd44ac831f064a 0x17242e5819b06ce) (w 0xe2c1fe82f7113e 0x2e523d0c4150702 0x219c1a286a70472 0x19ac3cd87270f5a)))) (q (q (q (w 0x24f43818c190232 0x29bc207838b0f42 0x172c0cd857d06ce 0x234c52c870d095e) (w 0x1e8645b82f7113e 0x130c2358a4f0545 0x1c6c49e87971036 0x1e2c3c68c190e4e)) (q (w 0x255c52f82830cd6 0xbdc3d080db0a36 0x1c342e5819b06ce 0x227c469826314b2) (w 0x1d4451082828f43 0x12bc3d088e091f3 0x255e4e485868f43 0x10c446a4a21894e))) (q (q (w 0x292e5fd8138947f 0x146c52f86731631 0x27245774a4f8d16 0x29861b1849a94b3) (w 0xf22537c4af11c1 0x140c54a4abd86ae 0x1a2455a83d915c2 0xaac25b86830aa2)) (q (w 0xe2c261846b0566 0x1e8438685c900a6 0x2e6254aca6f05ee 0x1aa41e4886900aa) (w 0x125c28183ed019a 0x1a2433c83530926 0x2b161ab8492956b 0x135c55a83d909ea))))))) (q (q (q (q (q (q (w 0x19e417b80530726 0x14c4d388b6956b 0xa240e688ce934f 0x1ebc3c7813b068a) (w 0x21b438d871d0e96 0xbdc28186a910d2 0x1a2433c8685134e 0x1c343d081b514de)) (q (w 0x5cc45b478f913e 0x83c10680c3134f 0x2c741b185b1001e 0x8e43308aeb8e06) (w 0x1d3438e87b1068a 0x19e428184990afa 0x177c2be8aea8e3b 0x5c23a6c6790932))) (q (q (w 0x9745d581730142 0x1a840f782e105ae 0x4e43a686f50cc2 0x1a9c28185df0e3a) (w 0x28608786890d52 0x235438ec06b119d 0x21a438d874b0272 0x28617b810f0142)) (q (w 0xd8c17080cb001d 0x19ec33c86f50d42 0x1d3651f88de8197 0x206c2c480cb0702) (w 0x140c35488690e36 0x2843428495092e 0x103c1c0878f019a 0x19e43448ab507ae)))) (q (q (q (w 0x12bc2e485cb00a6 0x1e840dc81b50e1a 0x2a5453782f7113e 0x1c0c15786ec8143) (w 0xaac341471b8afa 0x2364577845f0f1f 0x17241b387f911c6 0x1a9c34588e2956b)) (q (w 0xd1411c86610bbe 0x2ad439387ad10ce 0x1c9e20782f70b96 0x177c353866d1645) (w 0x219c1a282390cc2 0x2ad617b878b0f5a 0x293c09d806b1239 0x33424c4a4f81b6))) (q (q (w 0x19cc22f85030506 0x206c2ac8aef0b06 0x1ee43ca886910d6 0x2843934aeb90e6) (w 0xe041c58367149e 0x21ac3a587a1113e 0x19842ef86a710d2 0x15f425787030472)) (q (w 0x1a2c17b85cb081e 0x1a9c57588ed14de 0xd1411c86610bbe 0x2ad443b87f905ee) (w 0x12bc38188e30d16 0x1c34207838b0afa 0x29bc1b385c90b96 0x1724471868b15e2))))) (q (q (q (q (w 0x124a393ca6f05ee 0x2840ab854d0d0a 0x1c9c37a871b0cf2 0x1c34257857d0b96) (w 0x1e8420a83d707a6 0x36c5e9813a8e37 0x172c37a86ed0142 0x1c9e44f8381082a)) (q (w 0x293e476855911ed 0xe0452b8559124d 0x9844c4868294af 0x3340e780cb0502) (w 0x4e409d83ab021e 0x1e545278a5700d6 0x177c35688730f72 0x8e439387030cc2))) (q (q (w 0xd142c48583063e 0x1d2c3e8881b067e 0x172402983670f5e 0x1c34257857d0b96) (w 0x227c1c5840f07ae 0x1c6c1a38a6f05ee 0x19b42ef8aa68197 0x1e3443486a90d5a)) (q (w 0xbdc2e480cb10d6 0x9cc34140cb94de 0x28452e81cf88de 0x29bc38d80cb0a36) (w 0x1c342e480530f42 0x2342050c1df11a2 0x77c05081b50f42 0x28416e88e08143)))) (q (q (q (w 0x2d4431e40a1895e 0x2ddc41240cb8d0e 0xe4c54a88d085bb 0x1c3405080cb03be) (w 0x1e4c53e40cb80a6 0x172453444af90e2 0x32c26b80a103be 0xe2c09e40a18e1a)) (q (w 0x7c44848abf11fe 0xb0448381bf0dde 0x1a1c15d8a8f057e 0x14c1b3819b09b6) (w 0x32e050812f0b92 0x28c055809308b5 0x277c2c441df82ee 0x22ec28a83430c7b))) (q (q (w 0x154034888903be 0xe2c47d843116f2 0x2afc19388ff070a 0x8c44828909049a) (w 0x241c0df86fb0dde 0xb044f58a8d1676 0x66c15d8a8f057e 0x4bc2be805306ce)) (q (w 0x2422065c0cb0142 0x23fc20a8acf157e 0x2a3c15f8393120e 0x32c34384d109c2) (w 0x172c02983670336 0x2882065c0a1025e 0x1ec05241df8862 0x1c6e23b86828e1b)))))) (q (q (q (q (q (w 0x2244393c06916f1 0x1e364768a2b1272 0x2c923cac2bb0141 0x2dfc2d747a184c6) (w 0x26262fb8af910d3 0x2c0cc83650b65 0xf6434b868304ee 0x11c41ec49eb9312)) (q (w 0x26264c489eb14af 0x1e5c4f5c8770edd 0x7c409e89888f2f 0x1a1c16081bf03da) (w 0x172402984d10716 0x1e5406582790142 0xd9c0cd8c288197 0x4f6065879511b2))) (q (q (w 0x226a4c4c6fb0cc9 0x2624055894f0e4e 0x249c0a1814511ee 0x2b3c34382c11676) (w 0x103c20c813d1846 0x66c0658393082a 0x2842e5805306ce 0xe1446c40cb8f2a)) (q (w 0x1bbc47183671852 0x1e5406584e10d0e 0x32e470819b0142 0x118428a8a2d1651) (w 0xc0c0748bc6827b 0x29765a98280945b 0x2a82534c4d111b1 0x1e54537c8d304c6)))) (q (q (q (w 0x29f606585130336 0x66c3d0c7a111a5 0x2a562708392951b 0x32c34587951519) (w 0x2a1e1c58a86951b 0x28402984db11b2 0x29f4546855911ae 0x66c2ac87a094fb)) (q (w 0x2a0a3d0c8d90d16 0x7c43d0838b08d6 0x136c15d82c1037e 0x2842be85c900a6) (w 0x29f413c80cb0d46 0x66c15d8a6e8f43 0xb8416f868294df 0x235c2898a6e85c3))) (q (q (w 0x238c06580a10f42 0x29be4e485808f43 0x1fd63fa8823095d 0xd1253ecb2901d2) (w 0x204a541c6ad0c82 0x15944e2c3d1138a 0x1fc423e84630acb 0x21b41e48861068e)) (q (w 0x24744488a830106 0x10b421884371456 0x160c2c4841f0802 0x23c38647f18a26) (w 0x1ebc40d87f08e1b 0x24e417b8c1d10d6 0xb5418b47f18a26 0x5d40b782071457))))) (q (q (q (q (w 0xcc43764a838152 0xcc60f8869d037e 0x2a0c04885ff0b5d 0x1a8c079870d06ca) (w 0x24623c86f504f2 0x13ec45b80f302e1 0xf6434d86ed09e2 0x8bc18b80ab089a)) (q (w 0x7b40f882270462 0xaec0df40f38106 0xe0407981718582 0x1a8c05085cb00a6) (w 0x144c53e80cb04f2 0x22da079c4610196 0x284079817714fa 0x3ce23080cb0a26))) (q (q (w 0x235445b84310279 0x29f227dc17711be 0x1a7617b84610a26 0x103c1e980530121) (w 0x13ec34e88b70832 0xe4c1e983d70a92 0x1a8c2be805301e6 0x1b2437a87f108f2)) (q (w 0xbdc2e480a10f42 0x9441a040918196 0x208c3da834481e7 0xd1227dc5891042) (w 0x10dc442469d8496 0x29f628988210b12 0xc7c1a082511109 0x1a2458d85510dda)))) (q (q (q (w 0x208c3da88710d52 0xbdc04888df14fa 0x118428985cb06ce 0x1e8436486f50fe2) (w 0x2462e480a10196 0xa9c3f8cb110949 0x29f62a68494854f 0x29c0bb8ae7012d)) (q (w 0x2de444280550156 0xe4c1e9840f0e4e 0x2a0e46f83670732 0x233c5418a7311a9) (w 0x2cec34281bf03da 0x1724029819b0582 0xa5c06586a30142 0x24446b87a10dea))) (q (q (w 0x2a0c11881be9507 0xa5c05080530582 0x5dc0a08a7c9507 0x2de444580550156) (w 0x242c1e9840f0e4e 0x29cc33c869b0726 0x239c118822f0dda 0x1a145488915037e)) (q (w 0x2a0c15d82c11676 0x172c02983670336 0x1a8c050812f0afa 0x2443d086f50196) (w 0x24453988d68283 0x50420a839309c2 0x234a048c0a100a6 0x2540b641418576)))))))) (q (q (q (q (q (q (w 0x4945298155116e 0x1a6c25b83d9027e 0x8bc18b86ed0cf2 0xb0419881bf03da) (w 0x28b406684d10d46 0xaec0a08263178e 0x25628982f704f2 0x2c2a18bc74d0b01)) (q (w 0x206c411886b10e2 0x2542a883171042 0xbdc37a80530a26 0x29dc1af86ec812b) (w 0xb040df822f150e 0x172c029846b0576 0x134406586a30afa 0x6fa18bc38b0142))) (q (q (w 0x25446b43318582 0x2441c2838b062e 0x2842e585c90f42 0xafc46840918196) (w 0x24604880a1012b 0xc7218bc55911c5 0xcc218cc31903de 0x191a18ec0a100a6)) (q (w 0x1a1a198c6cd13fa 0x2fb42d8435f89b6 0xd9c0cd8abe8e4f 0x1a1a3a6c35f121a) (w 0xd7c3a6892909a2 0x105454a86868e9b 0x24ca3d0cb490dd6 0x1e323a6c35f0e9a)))) (q (q (q (w 0x50c0a280ab163e 0xe4c207866509a2 0x1a1c1b384d109c2 0x1e843a682310336) (w 0x89c0d98053045e 0x2840488795063a 0x1e8447180cb0b96 0x2443ca831d045e)) (q (w 0x2462e580530142 0x2514050c4df0d0d 0x1e8411781708197 0x224a065c0530196) (w 0x60405381d300ca 0x9342d785b307f2 0x25043cd88770ede 0x244449a86650232))) (q (q (w 0xecc1dd88ad11de 0xf641c984dd076e 0x1bac34d84150d0e 0x8c41178b490dce) (w 0x2cec1b3819b037e 0x219c53d414380a6 0x46417b879b10ee 0x22b448889351202)) (q (w 0x5c62308c18828b 0x228c17b8aaf15fd 0x256447f422f96b6 0x2d6c487422f845e) (w 0x16c42ef822f114a 0x103c20c86eb063e 0x51426e8393082a 0x24c20a2c68706ce))))) (q (q (q (q (w 0x24ec26a8c1908c2 0x22cc4a18907122e 0x1a5458e8687028a 0x14c1b3819b0d12) (w 0x8be4ea8282828b 0xc761a187430549 0xe4c1dbc4dd0d0d 0x7740a286e5082a)) (q (w 0x50c15e81b303c2 0x172c2e480911676 0x2dbc48043bb80a6 0xeec4568911126a) (w 0x66c0a286e50aa2 0xaf40298b3b06ce 0x50c0ee81e10366 0x50e2e485cb0122))) (q (q (w 0x17240a1838b17c9 0x17ec2d741438b96 0x1a1c1ec83930766 0x1bac34d8b1d082a) (w 0x6e41578b490dce 0x172c2e480530286 0x24f40b889328287 0xd9c34384c909aa)) (q (w 0x9342ee81d8828b 0x199443b894f0ede 0xe4c08c840f0f36 0x89c03584c9127a) (w 0xaf40df88f70d0e 0x249c1b381451212 0x22d44a28919076e 0x32c0a1819b00a6)))) (q (q (q (w 0x1fba0a2c5cb0122 0x5c61a384811732 0x6041448aa303a5 0x254417b81710b66) (w 0x199432e82390bd6 0x249c035893301c6 0x1d3c09d417191ee 0x17740ec877510a6)) (q (w 0x5c44a7824d044f 0x118420780e300d6 0x24f41c98933124e 0x1a1c26484d509ba) (w 0x6d447b82b71212 0x50c45a8945028a 0x1724029819b0196 0x662065c0910b96))) (q (q (w 0xfcc2d841438bf6 0x2b745bf85b0828b 0x1f5c1d541718bfe 0xeee29c88cc836b) (w 0x238c37b809111b5 0x1bdc46d40cb8196 0x1d3661383448b93 0xd123bac46b092d)) (q (w 0x147c516478d85fa 0x1e6e5c186a88f2b 0xc0c074851f1356 0x89e03582268f43) (w 0x1fbe1c5838109c5 0x1774410c06b03b1 0x16fc33486d4945b 0x29ce33785be8dab)))))) (q (q (q (q (q (w 0x37445e4a77894a 0x37428f89aa94f7 0x1e6e3cd847e94fb 0x1b32541c68b0a3e) (w 0x147c23f4a878c06 0x27f64fe864c951b 0x218443d4a958d9a 0x2a9e2d585d09543)) (q (w 0x12d255acaf3075d 0x159c25a4aeb8ad6 0x11cc25c4af188e2 0x4a40074afd8252) (w 0x1fe64f587f89617 0x223603580651119 0x20042e288231069 0x1ef643287bc9003))) (q (q (w 0x27ae2e289d30949 0x18ba58cc54f0b35 0x83c0ba4b1f882e 0x18343078a049647) (w 0x2cae33785c2964b 0x2d2632389ff0b7d 0x173a5a7c9750755 0x21844274b538b56)) (q (w 0x2d7e425864c96b7 0xdb44d589c10949 0x20042504b6b88c2 0x19a42df48018c06) (w 0x2dde5c186aa96e7 0x2a52550caa11061 0x214c4194a958d16 0x1f4e5ad87d29067)))) (q (q (q (w 0x1a421a83af0c9e 0x66c1b385d096b7 0x2cae59584a4972b 0xf1a4e1c4bf1385) (w 0x177c2da4b99810e 0x2eae2f586c0974f 0x2ed649786031259 0x2f0e4968461126d)) (q (w 0x2f1e49c836d1245 0x11f25e9c0490ba1 0x19dc3734b45968a 0x2f861a383ae97bf) (w 0x1a5f2c435075d 0x15b425d47178e2e 0x253c127889a97f7 0xcce1998a309807))) (q (q (w 0xd04518ca330da5 0x1f4c1d643418c06 0x10d4301864d180f 0x30661c483c6981f) (w 0x191a60ecbff0755 0x92c44b4c218c06 0x1ee43db4c29849a 0x30ae102825e8f6f)) (q (w 0x30b6441824f1161 0x27ae301836d13d5 0x30d6023804b0145 0x2a0e06e84611505) (w 0x220a418c8611061 0x14dc24a4861886a 0x17b41aa85ae986f 0x30ee2a8859e9873))))) (q (q (q (q (w 0x173261ec0e91519 0x1a2c3674c3f8b56 0x245c17e88bc9883 0x1ba43108b1c9887) (w 0xbf44634c458dd6 0xbf445f4c479292 0xc7c3744c49924a 0x312e33686890542)) (q (w 0x2bb61e88aed0f7d 0x2c0a626c5e11629 0x131c4d7404b8096 0x31e16f80c6935f) (w 0x101a16fc1770e19 0x93c5ad44078abe 0x27ae2eb89ea8e1b 0x1a581c5d7181d))) (q (q (w 0x1c2400347138e26 0x1e38880068e13 0x10a010c71f0041 0x1ce405c40438e52) (w 0x2e639d80b88e23 0x7aa38fc77b03d5 0x1e040f547298efa 0xb463d182d083d7)) (q (w 0xf4239cc7db07a1 0x1f841e8473b8fba 0x1df63f183d08ef7 0x10321e8c7e507a1) (w 0x2014277440d8fce 0x1e8e40484ee8f03 0x16a2277c80709dd 0x20ac2d447db904e)))) (q (q (q (w 0x16a641485a88fbb 0x19d23f0c85b0ce9 0x21dc388467590ba 0xb4643b82d08e23) (w 0x2e2206c8770819 0x21ac3c040b990d6 0x1f8643587e08f03 0x1d42010c8530041)) (q (w 0x208c3d147519046 0x1d7e3dc875e8f47 0x1ce238fc8630e3d 0x2194384473990c6) (w 0x1ca643287288e13 0x1cfa39dc8650e75 0x217c3b1473f90be 0x1da642f87688ec7))) (q (q (w 0x1f223dcc85f0f7d 0x217c3ed47bf90be 0x1f0642287c08f93 0x7aa003c845000d) (w 0x21143bd41eb908a 0x1cbe40b872e8ef7 0x1d62399c8170e65 0x205c3e14759902e)) (q (w 0x1f2e40b87ca8f87 0x1df2389c8170e25 0x1eac3b6477d902e 0x1cc63d587308edb) (w 0x1c3239ac7ab0e69 0x2404d470d8bba 0x19f45d386ac8137 0x1eae24d84970a06)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,128450877253388956818538501),(33,125730867955240634914242567),(37,13825794191),(72,127006949040225),(74,1253428),(77,4422080338314117699579800034803847),(80,17181712537),(92,126033542186047456325828627),(94,102265387180181),(99,100067639189659),(101,127006949040254),(121,1441214007326769169),(123,99516339626118),(129,100613703049240),(143,1992356458997280194564),(158,3579060210201847570461),(160,1253430),(161,8744680027829260558468),(162,124258572869796),(167,66497856896835771314626700),(168,9224371956933029240979),(178,66498963579883003948712076),(184,76171182090802696644034728),(218,10957834394281592782856),(231,1126024165952250003),(239,34155733495849772466618390),(245,220455974060076),(275,34154847844943360432480276),(279,1400652473018236948),(325,572025878327296055),(339,215426352397781691466688806934),(359,155039394127890),(360,124826092160020613624643610),(366,194065480187912),(367,7674552683927042113669),(368,124258908332187),(387,103915996954781),(390,1445724207111176252),(391,139100905971886),(395,139644487065687),(396,138551150149788),(397,6715430092779323318406),(398,279253416688271382),(408,314473646385444452012183502896),(409,140200551833772),(416,38387564200847577482494000),(431,17181614233),(475,17181712585),(477,9371959420870940672028),(488,224306412503116),(515,14094852773211485626383),(517,968384434159108228),(518,124825649582289029129879566),(599,15790975927630359339028),(600,99516876472454),(630,3449173),(631,126941712488478997090025498),(635,176473294159880),(637,436899746759016496),(690,4649007398023202455628),(724,27112816739),(740,17249067104),(798,176478126571600),(813,2810165),(826,1927607717301207090),(846,175925887311889),(874,7748766872050519959116362566647870),(876,1157563659545469103),(898,1396146124611698710),(899,213856219611140),(900,216055242866692),(901,108312969494662),(902,4169450589554852831249),(903,1139532216055480524),(904,124824616366432827151122451),(905,222652312633348),(906,1265580222016356412),(907,224851335888900),(908,2793753),(909,75566202636138020875944082),(910,92363875885065),(911,213858904293420),(912,12987016795678822875185),(913,270242367599198216),(914,11843025890646184722440),(915,8707881132868618485957),(916,216057927548972),(919,3318025),(920,3350793),(921,3318029),(922,3350797),(924,213861052039244),(925,216060075294796),(927,3252501),(929,2629943),(931,3318039),(934,270242367599198228),(936,3514649),(937,3547417),(938,3186971),(940,3318043),(941,3416349),(942,3514653),(943,3547421),(945,3252517),(948,3252519),(950,3350823),(953,2892073),(954,972895731307806868),(956,3547433),(957,220458121805900),(958,222657145061452),(959,139103053717710),(960,126035018123768025208995866),(961,3514697),(962,224854020571180),(966,175930249445405),(967,1126024165750923431),(970,562996686222671901),(971,2548009),(973,37783433282889047305846804),(976,4612235505416387600413),(977,129661795582611912733114394),(981,940899719710343969995888762940),(987,3547457),(988,3252549),(990,3219781),(991,3252551),(992,3285317),(993,3318085),(996,26643054691),(997,3318087),(1001,3023177),(1002,810733700538114069),(1003,2695465),(1006,27381252195),(1007,3394583760612538630164),(1008,1878068121400131634),(1015,69823731201487537983512728),(1016,1400667318371532822),(1018,12581242458804897357844),(1020,2810153),(1022,3449175),(1024,2576145825548512402429170057527334),(1040,89464347903039054343880729),(1046,3383655),(1048,3449191),(1049,3481959),(1064,3481969),(1068,1860053722890649650),(1072,5608458778881888428056),(1076,8707881115274284695717),(1082,1261037034399662085),(1094,900799093062967305),(1148,1265544484197122068),(1193,12618036868861838114889),(1194,12618036870511105556559),(1195,188572754493520),(1196,562984041973194790),(1197,2892057),(1198,3579091739243838603272),(1199,1720444885033271358),(1200,1540282755446382614),(1201,114860497212369227316109380),(1202,1720444882952806462),(1203,110511187443849),(1204,1265563178176659478),(1205,3468379737509561810952),(1206,11363577188362316300313),(1207,11363577188362450542617),(1208,9408812373322977894598),(1209,3383639),(1210,2810185),(1211,1481735960290443286),(1212,3383607),(1213,2547993),(1214,2287643992258225815572),(1215,3136225745947647483926),(1216,3416445),(1217,3121505),(1218,1878069772278267964),(1219,7564052382712138514580),(1220,1139543212849496240),(1221,51510160846302822969162764022959882244),(1222,122610379243724),(1223,130857387319462),(1224,1261055728110739476),(1225,14093884496544566927422),(1226,1153061708313116883),(1227,1153060609606951132),(1228,1153060609002799323),(1229,2810137),(1230,1265563178176757782),(1231,115463853326531619990200342),(1232,12655038443398636167190),(1233,1540282755446104086),(1234,959353042293014660),(1235,8117414153834476961820),(1236,1153061709319864540),(1237,1531274456680013844),(1238,3383679),(1239,1013428127551529110),(1240,7969952822025367494789),(1241,11363464594523139842073),(1242,1387154318519672857),(1243,140204713017564),(1244,1067469668241768532),(1245,977380080823631924),(1246,119302649348120),(1247,119303454654488),(1248,2810197),(1249,1013431976379195542),(1250,192970331111500),(1251,1153061709319733436),(1252,2892119),(1253,3137889),(1254,210562987049040),(1255,17114833112),(1256,3121461),(1257,2941271),(1258,2548021),(1259,3416405),(1260,2892117),(1261,1040455773166575782),(1262,3514721),(1263,2892097),(1264,176478126587984),(1265,2629941),(1266,1720444884026638419),(1267,1153060609606778941),(1268,8117540287063797637321),(1269,314470925933311840535187865622),(1270,1153061709319864508),(1271,1720444884831944759),(1272,124259109470341),(1273,1148557008301686972),(1274,1445689568937787430),(1275,571987392601653286),(1276,8117540287063462060180),(1277,11363577185613537116185),(1278,14130714927699528908848),(1279,3023207),(1280,1153060609002799292),(1281,226505905651792),(1282,3320765255823988736044),(1283,117110136283270),(1284,1153060609605738557),(1285,990910679707459732),(1286,115465033918152339079348286),(1287,9445872513898734067869),(1288,139105066664108),(1289,21476401200),(1290,9335025395928627650708),(1291,121510330744989),(1292,972890232944377992),(1293,3416373),(1294,9445872508950931939516),(1295,9445872508949925167261),(1296,3579091736498750930966),(1297,2793781),(1298,1535756613347213332),(1299,25692699239112873404039188),(1300,25692699239113973116993556),(1301,1135011022027194523),(1302,89464679944432381115809817),(1303,7969952819276588228755),(1304,1445725306757038142),(1305,3137857),(1306,20737130544),(1307,3579082728199984545812),(1308,3514709),(1309,88521223381088),(1310,1720444882952871998),(1311,109958746873937),(1312,9335052421375286984858),(1313,1265558230038773780),(1314,139103053660317),(1315,1531270607113969684),(1316,222105241501740),(1317,180871340670984),(1318,9445872513899069612189),(1319,9371909852130196578344),(1320,115465033918152339079282710),(1321,118207768879236),(1322,85838345315539249942134796),(1323,118211661643980),(1324,13023973326523772584006),(1325,20871364668),(1326,279256165802983460),(1327,37783433305389451108917273),(1328,990910679572709509),(1329,1391681012522254396),(1330,119861063303365),(1331,14020088513049399885853),(1332,14563876950),(1333,1017930624781140102),(1334,972888033585070161),(1335,1544788004811014224),(1336,959353042293112966),(1337,13208364209916567248966),(1338,972894631594893460),(1339,886468435344661454830246084630),(1340,65289410570967669760229521),(1341,6715317451105014849557),(1342,12544348967910376710169),(1343,972891882211803145),(1344,1540278906014556182),(1345,38388006850642804537008153),(1346,38388006873147058443141158),(1347,14093884496544566927454),(1348,124258841370820),(1349,8855455092055700259016),(1350,12544348966810663755796),(1351,3624304664),(1352,116553870131224),(1353,14351814601070975533060),(1354,314474553079809160784370073648),(1355,15385147558008749203476),(1356,1396185707164614694),(1357,571990141716283430),(1358,3121473),(1359,563017029805129788),(1360,3137895),(1361,2531625),(1362,2629929),(1363,15503769766),(1364,124259109773476),(1365,117112150016204),(1366,1017933926403367090),(1367,1400688211777126460),(1368,1387154318989631508),(1369,83023128215684),(1370,12581147876616525348872),(1371,27917795388),(1372,1144052860663316655),(1373,33854018585810625662386222),(1374,972894631460675720),(1375,4685909891719534927910),(1376,15839543333),(1377,1724930340168548422),(1378,990910679573217481),(1379,3449161),(1380,13023869734385554604100),(1381,13023869734385554604040),(1382,31435650401713008532832264),(1383,1153061709319880926),(1384,3137847),(1385,38387896201690914952200230),(1386,5608458756888971116553),(1387,3320765255821304053764),(1388,2140029502323630850052),(1389,3320792278522472734724),(1390,1135039062660972740),(1391,3449129),(1392,4612235510914550038588),(1393,4612235510914415722556),(1394,1860016886029533206),(1395,9298240001319292731525),(1396,1387141674270367780),(1397,8302007728900404797638),(1398,178676679950412),(1399,12618144956902162448454),(1400,1013430327178879174),(1401,2793801),(1402,99517816225964),(1403,139103389196484),(1404,139103389196452),(1405,851279296895164548),(1406,972895730301067411),(1407,1396149973036736550),(1408,139100905914525),(1409,314470925933248783541657018376),(1410,1589840495638200382),(1411,563000536660877337),(1412,1126024165750956215),(1413,968374535333134468),(1414,3121495),(1415,3514711),(1416,2810167),(1417,2804229396311381688324),(1418,3320765255824928448516),(1419,226505905651804),(1420,42540407589477549259031706479166587036),(1421,3579091739247999860806),(1422,140204578291884),(1423,1144046262788087982),(1424,1396185707164639270),(1425,66497856833789775383339156),(1426,38387490413869084560539692),(1427,1139534965237235890),(1428,12544222866021097578525),(1429,886468435123296013548869959702),(1430,99136086640987943144570948),(1431,15167946821),(1432,14020088513049064480837),(1433,139104127500494),(1434,1711437685778513980),(1435,1585329197751713865),(1436,209463475404880),(1437,100067437764742),(1438,23689936956),(1439,436900847075967036),(1440,3481897),(1441,6715317457704702353462),(1442,37783433354950489835978820),(1443,11363757346091440709657),(1444,279807698323500495343442247728),(1445,1540282755446382662),(1446,1153054011731607725),(1447,12654934849062871531528),(1448,17181630677),(1449,15973802150),(1450,279256165802983444),(1451,2433305),(1452,1585329197751697481),(1454,17181630548),(1455,15200626083974682902576),(1456,1445724208050831420),(1457,257515709381291302889053274120),(1458,563017030878797872),(1459,100061396803607),(1460,572025875844210726),(1461,31133234447846165530722324),(1462,1544764912113598486),(1463,28412966809694825110355993),(1464,1265540635704983572),(1465,13208422760010325221446),(1466,1261048029516038149),(1467,12581242475300793319484),(1468,34155733401264832295256072),(1469,14020088513050473627693),(1470,14020088513050473570349),(1471,887308094182588581),(1472,180871340654600),(1473,3121493),(1474,1017933926738911410),(1475,1144052860663316653),(1476,114860497212360430753120276),(1477,11400650838089163833364),(1478,1261048031395127301),(1479,218254266122244),(1480,217707194990636),(1481,37783433282889045829394452),(1482,127008760193063),(1483,228700096462856),(1484,4381515518200931632743579271610500),(1485,1747458235386396716),(1486,13154230309),(1487,38386973855493776128655380),(1488,4132561614353581309996),(1489,9445741889717794308248),(1490,153941761531924),(1492,75868175800576053846638739),(1493,1153060609606951100),(1494,1391682107537244198),(1495,1499188),(1496,1261030437330010129),(1497,3547447),(1498,8855473099851636269140),(1499,1396170314471628838),(1500,1040433780048076967),(1501,99136086609449551411879944),(1502,99136086609449551411879961),(1503,8523296573793340145704),(1504,3547445),(1505,1035945576267300947),(1506,563003285439946777),(1507,8855401035659521876039),(1508,37783470176377193248497684),(1509,99135754459968184181399577),(1510,217709342736460),(1511,15385147558010427047996),(1512,72541747719780215866728457),(1513,1040455769877717127),(1514,3023201),(1515,34156139369260889183748144),(1516,141304357945456),(1517,141295700902000),(1518,11843318661460032880688),(1519,1153061708313157822),(1520,12101951378660031799304),(1521,28186230832),(1522,99136086640974748669059080),(1523,756683907134595081),(1524,11363577184513824161817),(1525,2531609),(1526,954875284611965093),(1527,34155733401264832295149588),(1528,1265559329550417942),(1529,1747420847360221188),(1530,1623493642813708484612),(1531,1623493642813708509190),(1532,3481929),(1533,9408852906269715513494),(1534,3449113),(1535,1481731012152557588),(1536,3210116313280386637844),(1537,9372026932528314458153),(1538,1860056471401062438),(1539,13614165544744260255752),(1540,3579082725447514095624),(1541,900799097895395409),(1542,139103388934308),(1544,1720444882952634419),(1545,1585320401457291293),(1546,2287643984011888607240),(1547,26297162157928486757777430),(1548,8523368653936024158343),(1549,1540314091997552710),(1550,257517220870620737397615394824),(1551,1261038133911289863),(1552,111225861386506744800010288),(1553,17249050750),(1554,2629913),(1555,176473294159892),(1556,131951059410985),(1557,1080961229026295973),(1558,8855121781692070961176),(1559,1153061709319880894),(1560,117651435364375),(1561,12618144956902162473030),(1562,6494006103054195196039),(1563,9335065929974743187604),(1564,132506319429833),(1565,9445746396616224669791),(1566,12544348966810663952413),(1567,15973802182),(1568,1720444885033402430),(1569,1135007172124975158),(1570,9445881516150320775340),(1571,1135033560404377661),(1572,1135017067729715261),(1573,93701196901639459355156502),(1574,309519165997544756919897989124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608010,get4 s2608010 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608010 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11bc3edc359001d 0x147c3fa8c3c8fc7 0xbdc46547e581d2 0x99456c47e785ea) (w 0xa0c0c287f584ce 0x114c55e48058512 0x202654b87ae900f 0x3a417a851f068a)) (q (w 0x22045d982a0902f 0x209e2b783d89047 0x2b3c37482350669 0xdbc5c748298d2a) (w 0x20ae25184a708d2 0x211617b82fd1175 0xa02429c9a112c1 0x2a940ea485b946a))) (q (q (w 0x11942318ad690bb 0x218e21883ae90bf 0x4ec432c7190909 0x21de28a80dd10d7) (w 0xa0a45dc5510979 0x28d650d89d7148e 0x2b625adcbc91725 0x1ba25c9c19f034a)) (q (w 0x4445c74ba78d2a 0x28f62aa8a3c9793 0x303e212842d07a1 0x4ea627c6790971) (w 0xa740ec4c5181b2 0x1544372429d8272 0x1b2c2c34c538c02 0x9341a24c558c9a)))) (q (q (q (w 0x316628283d098af 0xa763bc87530539 0x3156412885718a9 0x48c3a2c0070e89) (w 0x1df441e85e898b7 0x31762ad83d08bd3 0x155451e89cb0b05 0x9ac1504c5f8a0a)) (q (w 0x11f2631c11118c3 0x15542c14c658a0a 0xf62634c50518cf 0x19cc1504c6b8ae2) (w 0x31be1168c2a98db 0x1e92638c6990d85 0x1d02182c30503d6 0x14246334741800e))) (q (q (w 0x319e0d185c28f4b 0x31ce2a281070929 0x25c263ac3f70d85 0x15044f44c7786fe) (w 0x31e6067871293d3 0xa8a63dc5111409 0x177c3224c7d8342 0x3206216858898ff)) (q (w 0x4e25e4c1151791 0x144c2c44c8380d6 0x321e34786a8990b 0x4ac58542f185e2) (w 0x86c10e86ce9617 0x1e1e38f87869913 0x10ee21d87390fd1 0x2e9a3f4c6f1159d))))) (q (q (q (q (w 0x19c42e14c8b8de2 0x86c10c82a4991b 0x32460fc86ac991f 0x3c2649c2eb190d) (w 0xfc2e140f18e82 0x17c070813a8e83 0x101420485be992b 0x1d0601e8740992f)) (q (w 0x2f3264cc31f053d 0x33c2934c9b8842 0x1dec5c7880f01a6 0x19ec3614c9d979a) (w 0x1a4c3684c9f852a 0xe142e64ca18646 0x329603583ac9947 0x156c2c384030d99))) (q (q (w 0x32a6191833e994f 0x3c2655c4210759 0x16460f4cad8162 0x32be00d81d6983f) (w 0x2de06980b708fd 0x3242658c5e70d49 0x2d5c0ed4c9183f6 0x19a46534cb38276)) (q (w 0x1a4e34986ce996b 0x32de24b83f10a99 0x32a265cc61f159d 0x90c5244ca985d6) (w 0x6e42e74cbb8476 0x1ea41974cbd8c3a 0xd0c55281d88f53 0xe1c09584b8954b)))) (q (q (q (w 0x33063db833e997f 0x2812565cacb0b11 0x118c23e4ca19942 0x2ff43d8833e9987) (w 0x331e612813a998b 0xd0a664c9ad0da5 0x26b44cf4ccb9462 0x2fe41d7499f92f2)) (q (w 0x26b43684ccd8e9e 0x334634b83d8999f 0x1b32669c32d1491 0x8cc0f94cd58c02) (w 0x19dc34c85d10b9a 0x335e36386c30be6 0x336621f844b07b1 0x1b0266dc6990d81))) (q (q (w 0x33760f9830f0be6 0x2b8266fc3470755 0x19dc2e74ce18d16 0x338e37a86190dca) (w 0x24437286770b99 0x338e37a8ce30c32 0x2a7a672cbb3106d 0xcfa54fc51b05fa)) (q (w 0x15543be4b6196c2 0x15545e64ce78ab6 0x118c6324ce98ab6 0x3326664881898cb) (w 0x33ae23584c30929 0x1b4a676c6f516a1 0x18043694cef9102 0x277e4ef858299e3)))))) (q (q (q (q (q (w 0x33ce37d8311143d 0x4e267ac6ef13d9 0x33de0ec8b5796ae 0x20943db829d0685) (w 0x116a67cc24d0b0e 0x144c2c14cfb881e 0x10be217858899fb 0x4ec67fc95b0b0d)) (q (w 0x340e1bf83d89a03 0x34163d689790541 0x29b2683c46b1361 0xc341a24a6d868e) (w 0xf1a186c2fb0bc6 0x267a684c38700ea 0x8cc0df499f864e 0x2f8a685c5d10b9a))) (q (q (w 0x286422e4be397fa 0x1eb41a14d0d878e 0xc72687c327133e 0x3ec24b4d118346) (w 0x34560d18aa49a27 0x160c68bc9d908fd 0x346e11a862c9a33 0x33d268ecba7159e)) (q (w 0x13d43504c7598ea 0xe1c09584ba9a3f 0x3486239800e8257 0x348e2c189cb0d99) (w 0x26a2692c68b0d99 0x1a1a4d4c5f10a82 0x1e5c0eb4d278dea 0x34a6209862e8f2f)))) (q (q (q (w 0x12d2695c7cd06f9 0x16c1be4d2d86ce 0x161a1bec3af074a 0x1f0c41e4c97992e) (w 0xa7a697c5e7069e 0xa8a698c3250352 0x2e443898bc90356 0xffc2df4d339492)) (q (w 0x12d2201cc970806 0x32c2e74c978ae2 0x34de3648d358b9a 0xe5269cc2f70d4d) (w 0x1c7c5cd4d3b882e 0x34f621e85a29737 0xcc6301868b0661 0xcde19b81f10671))) (q (q (w 0x1afa19cc38515f9 0x21fc3694afd8dfe 0x3506428864c9a7f 0xe52581c36d1605) (w 0x11c5e94d438092 0x351633584a297a7 0x351e2c189c90945 0x3526345898510f1)) (q (w 0x14c11985cb0381 0x172e4b989528383 0xe52045c7350115 0x12e439ac4b7082a) (w 0xdac2df4d4b88e6 0x180c3694d4d8c0a 0x19345ea85889a9f 0x2ce659c86ac9aa3))))) (q (q (q (q (w 0x16c24ffc9ff0b89 0x12626a9c5ef0326 0x2442e74d558b5a 0x2c3c69f4d578b9a) (w 0x35662d585b09a7f 0x177c6adc5ab0b5d 0x1ab46afc3471abb 0x12e26b0c981179e)) (q (w 0xd5c24d4d6388d6 0x2a9a6b3c4d71acb 0x2c142c14d69837a 0x35ae2d58d56960b) (w 0x1c5a6b6c6090d99 0x10326b7c113022e 0x25cc3048369080e 0x274c2df4407935a))) (q (q (w 0x35c64e985c2881b 0x124a6b9c3470925 0x134c5624d7588d6 0x2c0e0338b02958b) (w 0x282a6b2c4d31ac9 0x20b453b4a0b897e 0x1f3c1d64a7792e6 0x35e64b984a49aef)) (q (w 0x351a4f5c46113d5 0x141c2a98d7b88ce 0x2d644c186ac9afb 0xd126bfc5170bc2) (w 0x360617d8c919922 0x11fa6c1c4530b45 0x1292274c4e709d2 0x16ac3414d858232)))) (q (q (q (w 0x362613182829b0f 0x362e249802f0929 0x4d2432c8650269 0x14542424d8d81b6) (w 0xc9c4d04d8f81ba 0x18046b54d918ab2 0x304e2ac8c129b27 0x166a6caca230505)) (q (w 0x126a6cbc453098e 0x16826ccc10506b2 0xe042e64d9b88b2 0x265a6cec6250703) (w 0x15bc3754d9f8d2a 0x3a41414da18c3e 0x369610881989b47 0x29326d3c3850789))) (q (q (w 0x2f041414da98d2a 0x293637e8a4c9b57 0x36b625b84150971 0x2e9a6d7c4c3096d) (w 0x275c6c74db18dde 0xfc424b4db38f5e 0x32dc24a4db5892a 0x36de682833e996f)) (q (w 0x1a2c4f74db985ee 0x36f637b86869b77 0x19d2550caa10b7d 0x14d424d4dbf961e) (w 0x12d402884b69b83 0xe361c684ba9b87 0x371623584c31b85 0x17340dd841b0c5d))))))) (q (q (q (q (q (q (w 0x104452b4dc78ba2 0xf1c50c84b90976 0x295e023804f099a 0x13246e4c7010d0d) (w 0x2fec25d8dc71b97 0xe442e8804f0992 0x37362f585b097f7 0x373e1d589751b09)) (q (w 0x4e26e8c2910b61 0x346c3744dd380ce 0x2ecc54c4dd58dca 0x2afe0d18abe9baf) (w 0x27a26ecc5591b75 0x28526edc46b0982 0x131623584c501fe 0x17426eec43f0791))) (q (q (w 0x377e1c485ab036e 0x166a6f0c6791b85 0x11bc24a4de38ada 0x336e2f58cda9bcb) (w 0xe326f3c2290cc5 0x8542ff438d824e 0x37ae2378a749bd3 0x29026f6c5ab0b65)) (q (w 0x36542404def8ace 0x37c650d82829b2b 0x2dea6f9c357077d 0xc9c1504b7b85f6) (w 0x37de08c8df584c6 0x19326fcc4711b85 0x21443254dfb849a 0x2a9c52b8d0a9bfb)))) (q (q (q (w 0x33be5d98cee94af 0x295e2d5838514ad 0x28026ffc9cd0da5 0xc445d54e018622) (w 0xb945d54e038d2a 0x199c209865e9c0b 0xdfc21f8df29c0f 0x3826311865e86ff)) (q (w 0x35d2705c3950969 0x11c425b4d7586ae 0x383e33e85ae9c1b 0x38462d98da50b5d) (w 0x3d46f54e138cfa 0x17ac37886be9c2b 0xf542bc4e178d2a 0x32e62b78cb89c33))) (q (q (w 0xcfa70dc20f0331 0x38c4c84e1d85ee 0x38864d182a29c3f 0x12ec25b83911a41) (w 0xc840588ad89a43 0x388e14f8d310546 0xf42712c22d0c5d 0x1a1a713c3e909ce)) (q (w 0x8345bf4e2989aa 0x38ae2d88b7f8b5e 0x17ac50086bf0cee 0x8840d64e2d8df6) (w 0x3532717c5bf0b86 0x3ac38b4d4d8bae 0x144c5e74e3181ae 0x14ac2388dee9c67))))) (q (q (q (q (w 0x38d622483d89bdf 0xccc6174e37887a 0x4644d182a09c73 0x7ca71dc97312f2) (w 0x1b0c35f821305a6 0x23242a2892e9c7b 0x1fda71fc0db01c6 0x1c5c7134e419766)) (q (w 0x1aa414186a70036 0x1fd41414e438502 0x325e2388c968feb 0x299e345830314cd) (w 0x622722c5fb0b69 0x1c4c3b1811d18fa 0x1ab2723ca491722 0x10743164e498402))) (q (q (w 0x39241404e4b846e 0x39264c08a1b0602 0x3936193855914a1 0x393e28d82fd15c1) (w 0x2b2a662ccc50269 0x5a40534e518862 0x130468341698156 0x2d4e0dc8b529a0f)) (q (w 0x4ea4f2c9e50945 0x2db42514e5380ca 0x39560c98c0c96db 0x395e23584c114e9) (w 0x328a72cc619185d 0x2b443674e5b8b56 0xd9c45d4e5d864e 0x156436648bb821e)))) (q (q (q (w 0x144c4d54e5f8d16 0x398e21985889cc3 0x29d2732c10f0979 0x105c1c94e6789b2) (w 0x1742735c5cf1cd3 0xf22736c1b70712 0x186469b4e6f87de 0x32062888c809ce3)) (q (w 0xefa739c6f11755 0x39d61a38367083e 0x356a73bc53f0d85 0x2f0441b4e79891e) (w 0x39f620885a49cf7 0x149a73fc6910fc1 0x19ac5774e8187be 0x1aa2741cca707fe))) (q (q (w 0x167a742c68b10e6 0x104c3184e878ada 0x30da744c65f0cce 0x37a2745c46b097e) (w 0x11ac6d74de987f2 0x39663788e589b5f 0x38526bac4c11ae9 0x134c4034e1589b2)) (q (w 0x380e3788e02900f 0x352a1bfc4c106fd 0x1a5463a4d4b801a 0x1f9618187e498eb) (w 0x101a186c2490619 0xf5c2bd44078abe 0x1bbc63a45778aee 0x101e21184068af7)))))) (q (q (q (q (q (w 0x217c7188c5908f9 0xeac214842100ba 0xf4262cc0eb074a 0x31e2746c5050a22) (w 0x14fc70040d981b2 0x327c33c8d5498f3 0xc442a286c30d8e 0x2b544534d55820e)) (q (w 0x2c943e44ad5911a 0x80c11282c71722 0x21fc352895f0d9a 0x2c3c4c087e10f02) (w 0x46c05989610ff6 0x2e42059c46104d6 0x1b341018225058e 0x260443f86a512be))) (q (q (w 0x47425287fb161e 0x1cf439f870706de 0x80c1638cd28e7f 0x260443f86a512be) (w 0x2e423e4c7fb161e 0x216443386a50406 0x334e14d82c7065a 0xf4407681590f45)) (q (w 0x21e443f87e104f6 0xdb43ee8cd30da2 0x1c5c3e484a106d2 0x47408c8b8f0e26) (w 0x5640a4473f8e7e 0x179c304877d09de 0xb1c196871f1072 0x1a944af86cd0406)))) (q (q (q (w 0x1f244c0887f0eb2 0x25843fd8b0f0ffa 0xd3423080b30e7e 0x1f7442c40b38692) (w 0xdb408d829b0e2e 0x1284251895f06de 0x11fa0acc973135a 0x219c3f686a90166)) (q (w 0x2ce230834d02b2 0x80c33a87850fb9 0xdb414d82c7065a 0x128c4af86a50d52) (w 0x25cc4d688710942 0x2cc23e87ed1472 0x2ad423e40b388c2 0xa6e3798ace82b3))) (q (q (w 0x199a277c6f91b35 0x1cfe2f9867584b6 0x11fc3d1ca230511 0x1afc360850305ca) (w 0x1a5c2998a0e8f93 0x334e1de865c9073 0x38826cdc3f30d8d 0x2fb2700c97912e6)) (q (w 0x3a462d88e8f87e2 0xdb423481130949 0x4d44cd89609d27 0x1aa45c18a8c9d2b) (w 0xa7a546c66d0ce6 0x17025c1c2c70592 0xdb42df4bb7976e 0x3a6608c81369d2f))))) (q (q (q (q (w 0x128a74dc6950d05 0xdcc56b4e9d8226 0x1cec40985629d3f 0x3a861b684a49027) (w 0x2c4c1e8850b08f9 0x9ac1514ea38e2e 0x2cc423e4ea58236 0x3a9e4c089d70a3a)) (q (w 0x3b2754c2210c2d 0x62a076c7070e7a 0xc5c46c4eab83ee 0x3abe36b86829d5b) (w 0x2b3a73ece7d0b3d 0x4740764eb18dde 0x1932076c1190236 0x35b2110c2190442))) (q (q (w 0x7ec2f44d6d8cd6 0x1aa2759c6450c9a 0x341419e4eb585f6 0x3ade19382631a0b) (w 0xa8414f803d0241 0x11402484ba8243 0x27f64fe86d29d73 0x3aee348855d0d99)) (q (w 0x281275ec7cd06f5 0x25b275fc55d0abe 0x11141ec4ec184ca 0x17e435f444588a2) (w 0x161c1ef85829d87 0x3b1e37d86869d8b 0x3b2626184db1155 0x3b2e49886fb125d)))) (q (q (q (w 0x3b36304860d128d 0x3b3e389876b035d 0x3a04768c77b101d 0x3b4e4f182809d03) (w 0x281276ac3710b85 0x2d52123c43b048e 0x33044404ed781c6 0x84410286609983)) (q (w 0x1c4383872a8cc3 0x2fa40e68bf69db3 0x2e443b481ac839b 0x3b6e21889fc97ef) (w 0x346276ec4310c99 0x3a5276fc5530a0a 0x112c32e4ee18232 0xc8465d4ee38be2))) (q (q (w 0xe92772c33f068a 0x1702773c42106d2 0x4a425b4ee98ce2 0x17ac3334eeb88e6) (w 0x366e1f88d9a9ddb 0x1b0436386970a95 0x22c443088a69ddf 0x3bc606d88c090c3)) (q (w 0x19b43ca4ef381c6 0x84c0ba47a18f42 0x202c2914ef5842a 0xe5425d4ef78e72) (w 0x6c5fa4ef99a42 0x1f725fac2810506 0x3bee1b6836f1c62 0x3bf60f681f10629)))))))) (q (q (q (q (q (q (q (w 0x17420f5c1eb0f51 0x29e23d4c1b70722 0x154c5e644cf899e 0x8743094a798aae) (w 0x368e17a8da29dff 0x126a780c34915ad 0x3c0e1ac810109b2 0x3c1613181190541)) (q (w 0x1732783c0490725 0xdea784c5cf00a6 0x2ca785cbcd0f7e 0x2bfa059c68b0ab2) (w 0x1a2c4c94f0d8346 0x3c4607181369e1f 0x382a789c753026d 0x281278acdc508d6))) (q (q (w 0x19c474b4f178bc6 0x3c6e1b683a49e33 0x3c7658a801f0511 0x380278fcaa30501) (w 0x4642534f218232 0x3c9603281d89e47 0x3af25f0c06b17c1 0xd9c60d4ebd8e2e)) (q (w 0xbc1b24c1b856a 0xa8c3398d84805f 0x21a643485b09e4f 0x343a794c11b0945) (w 0x129a687c5590232 0x3612795c5591b22 0x13741c94f2d98da 0x11ac6c54f2f8992)))) (q (q (q (w 0x26b45064f318a6e 0xc945024a0d92e6 0xb9c17987849e67 0x278e4f1833c9e6b) (w 0x3cde13282671725 0x281279cc06b1549 0x2caa79dc2eb05f6 0x1a92595c377023a)) (q (w 0xa7a79ec68d0a16 0x1ac0ed4c8d991a 0x12e46a181469e7f 0x3d0606b811e9a87) (w 0xd127a1c6071409 0x296c7824f4584fe 0x268c41186d294b7 0x156408c83271b22))) (q (q (w 0x7360e6813a9e8f 0xa0c15080b117e9 0x2dec0d582631e1a 0x2ecc34582f71642) (w 0x21e44c088811782 0x2b4a5fac3271e1e 0x364479589a30b7a 0x4641938f470ab2)) (q (w 0x68c08c89ea9e93 0x254c3378e9693d7 0x10c42ac85809e97 0x3d3e0718a349e9b) (w 0xd124efc9df0689 0x268c4114f51998e 0x208e08c8dbb1342 0x2b0c54349a1864e))))) (q (q (q (q (w 0x3d563e98ca49ea7 0x21ec33788311d2d 0xdb43018a871ea6 0x3d661938d149eaf) (w 0x171216ec2dd16b1 0x28cc19e4f5b99ca 0x1341ca4f0f9e1e 0x3c8e2ac8f229ebb)) (q (w 0xa027afc1110269 0x9a414f4f6184ca 0x156c30686cc9ec7 0x3d9e5c985c29ecb) (w 0x4da7b4c7131975 0x2f327b5c11301a6 0x3db65c7855d0abe 0x1a4a7b7cbc90269))) (q (q (w 0x2dc62d4f718646 0xebe03583ae98b7 0x303a7b9c4550b39 0x6845c74f758f0a) (w 0x141c6074f779722 0x1a9a7bcc5830b0e 0x28127bdc68f05de 0x1a2c5434f7d884a)) (q (w 0x3e0660785869eff 0x3e0e32681fb0c89 0x3c9a7c2c5110b11 0x3c9e08c803b0072) (w 0x193a7c3c7290ecd 0x10141d24f8987be 0x3e1c0d74f8b8802 0xca41918a489f0f)))) (q (q (q (w 0x3a9e2308ea69f1b 0x17027c7c10514c1 0x180c5438f918cd2 0x10be28b842e9f27) (w 0x2caa7cac11d171d 0x7141404b2b8356 0x2ecc5e0833d15fe 0x1d1409041c58f6e)) (q (w 0x80e101864e8243 0x2e3a3a2c5030b11 0x45c09b4f9781d6 0x1040ec4f9980b2) (w 0x19327cdc37b0076 0x12927cec4090802 0x3e7e6b7871706ee 0x231c4a48da91295))) (q (q (w 0x203c2924da9927e 0x14f41ec477b8ef6 0x1040eb4fa18a5a 0x1b1434486cc9f47) (w 0x31e637f8c789f4b 0x1b3a7d3c24d03b1 0x15741e84fa9864e 0x75c75581d89f57)) (q (w 0x5c1cf8b129d57 0x5c1cf8b149f5b 0x13a42528137080a 0x11fc24083e312c2) (w 0x16f4369439f88c2 0x3ec607188d09f5f 0x157c3458ea707a1 0x15a41ec4fb38aba)))))) (q (q (q (q (q (w 0x24143798d9e9f6b 0x367e48089071212 0x3ede1a6836915ad 0x17427dcc2cb10b1) (w 0x4c6574fbb837a 0x4c00d81da995f 0x60c17982889f7b 0x3d060758f409f7f)) (q (w 0x76a7e0c69107a1 0x1a4442c4fc383f6 0x11841a48fb71df6 0x182c3694efb81ae) (w 0x98c0c1898a9f8b 0x3f2638b87dc9f8f 0x30fa7e5c3ff0b0d 0xda41a74fcd8c32))) (q (q (w 0x202c40787390f82 0x2e423e0c3e30a4a 0x2f32407c245047a 0x3d827e7c51d0a16) (w 0xf8c5894f6185de 0x16d27e8c47f0902 0x38c47464fd38d7a 0xd241b78fb69fab)) (q (w 0x3e8e01d8fa29f6f 0x129401e803703ad 0x33444cb4fa39f46 0x3f661f2864e9faf) (w 0x3e263bd83e91f11 0x3e22014c0291c35 0xf4270dcf9d09ce 0x17027c4cc0f1fb2)))) (q (q (q (w 0x19c413382651726 0x60c17f82889fb3 0x3c3436585c49fb7 0x139c29246cb8346) (w 0x16ac30c85ce9fbb 0xdbc02e83aa9fbf 0x3f8e0d185c49fc3 0x14ac29d8cb907b1)) (q (w 0x24243798d9f120a 0x19dc2d74cb99202 0x3f96313829a9b3f 0x662630c11b18c1) (w 0x9343274fe78bf2 0x14ec29583d89fd3 0x5760ae833e9fd7 0x21627f6c53b07b1))) (q (q (w 0x89414f4fef84d2 0x3f8c2e186150ce2 0x9a47dc4ff18346 0x62e100818a9f73) (w 0x1a3c7f74ff383aa 0x3fd61928a489fdf 0x16c27d8cfb1113d 0x31127fbc18d0bde)) (q (w 0x21443234ff98666 0x1d063a08e2e9ff7 0x1ab2019c08f0065 0xec2524e2f85ee) (w 0x3ffe33682809ffb 0x400617382f31491 0x2402801c2fd1171 0x1aa2802c8ad01c6))))) (q (q (q (q (w 0x3fb471e4fff9ffe 0xa6c5d386270c4a 0x12927f6c6f30d2a 0x38c482500786de) (w 0x3a445150099162 0x401a805c7d5113a 0x28ec45b5007823a 0x22dc0bb88849477)) (q (w 0x144c28e8812a01b 0x15c09c500f89ce 0x95412c81f280af 0x404613c8fb084b3) (w 0x2e9c617841b0ae9 0x404e00f8fd08aeb 0x1b04333822d061d 0x3b8e2f8844b1dc6))) (q (q (w 0x229280ac20d0d8d 0xc3c3614a7b94f6 0x1e063468780a02f 0x406624090130509) (w 0x185c754832515fd 0x406e22883d89d53 0x2332809d0130511 0x181c326501d8a2a)) (q (w 0x408610f81aea03f 0xf42811cea518c2 0x31a47628d6f07fe 0x40962ac80e10b0e) (w 0x1c5a780c34d1e01 0x227a813c0d301c2 0x182c36750298232 0x39fe3ee8e7ea057)))) (q (q (q (w 0xcf2816c2010501 0x2df47c686cf0c6e 0x40be34582f70d4e 0x367a818cc890679) (w 0x87c0d650338bd6 0x3c0438b8e7e835b 0xc0c5bb4e7f869a 0x17425bbcc3d0a3e)) (q (w 0x2c7c2e74e6b9cd6 0x40de06e889ea06b 0x19324e9c9d31d41 0x37445a503997aa) (w 0x374456503b919a 0x4094250503d918a 0x118458789dd12c2 0x40de81b88b6a04b))) (q (q (w 0x345a81fc3e30ef5 0x304e2308c130a2a 0x271a68bcf010901 0x21fc7c949c78dde) (w 0x41063ff8b0f1066 0x303273bc6fd1ced 0x18742e7418d831a 0x120438c8990a087)) (q (w 0x35c46c2504588c2 0x15646c88960a08f 0x412e587839ea093 0x1e643cf89d70ea2) (w 0x101c1b48d76a09b 0x413e3018b729aef 0x2ca828c5f903e5 0x189c69b40b38a26))))))) (q (q (q (q (q (q (w 0x41565c78a78a0a7 0x3d3282bc7b710ad 0x29647a649d993b2 0x3c4e789880294b3) (w 0x35c282ccf270271 0x32747cf83770356 0x38406984611d1a 0x28826b8c5050a22)) (q (w 0x416e2ab842506e6 0x361282ec5130fbd 0x178478b505f86ce 0x1aa4830c68d1e2f) (w 0x419682b8342a0c7 0x419e20387cf1dcd 0x35ac6ad860118fd 0x41a65f1813898ff))) (q (q (w 0xd0a835c4231e2d 0xdbc5a7506d8482 0xda46e74b4fa00e 0x11845a7902707a2) (w 0x33366668138969f 0x2b7282fc97320bd 0xaf4468506f86ca 0x41ce5fc83aca0e3)) (q (w 0x2c3c419887f0da9 0x157c30684a10ffe 0xd542db46d586e6 0x13c42a550758bda) (w 0x41e62d58e70a0ef 0x410e0f98bb92085 0xa8283dc6770d32 0x1ffc5d988331e32)))) (q (q (q (w 0xf6278ccea11006 0xca4818507d8706 0x41fe02d8136a063 0xf141e4840f072d) (w 0x420e30085d2a103 0xa0a842cd6f07a1 0x157c78050879346 0x16a45958e30a113)) (q (w 0x20cc587877d0506 0x286c7d987e11d4e 0x1e743cf855f0aba 0xc9c15088530f32) (w 0x98c17b84610d16 0x1d4451c839e8fc3 0xe7e3c5879312e6 0x2cae071811912de))) (q (q (w 0x304a7d9c405201d 0x288c6d14c1381d2 0x403e1318b291447 0x227a4bac9750749) (w 0x4641cf508b8582 0x423e10585fea11b 0xa8a848c4771b0d 0x182450250938336)) (q (w 0x14742858a04a12b 0x10c45378952a12f 0x42663048ebc94df 0x103284dcd5f0c89) (w 0x3d5c1b689530cd2 0x42763018559081b 0xd9284fc4370b11 0x288c61e50a1889e))))) (q (q (q (q (w 0x3d42851c263187b 0xcfa852c06704a2 0x4643f04cc7998e 0x360e26e8d828fc3) (w 0x36144b08fb308fd 0x1e2c3c989731472 0xbdc59588d29f67 0x429e838908b0572)) (q (w 0x22ca854c1190fbd 0x11847d950ab8582 0xf8c7ee4fb38232 0x1f7c8228ee11022) (w 0x413478283250f0a 0x2cac17a82f305ce 0x429c15c89170232 0x11842be908b01c6))) (q (q (w 0xb045d14fdda0e2 0x25ba853c49d08f2 0x2f1448887e11f66 0x41c417b908b01c6) (w 0x42ac3f0c2b91fba 0xb9c1928c7a9f67 0x1f7c202855305e6 0x30047708b2b12fe)) (q (w 0x38c15c89170232 0x3f743f089431f66 0x3a7a3f0d07108c2 0xd9c8414c0186ee) (w 0x262c00a83aa98f7 0xbcc1738bb317f2 0x12046ca87f70fe6 0x3d5a4c5c2631452)))) (q (q (q (w 0x262c780855d0d22 0x1b5478c811d0236 0xc9c230836d0c06 0x286c4eb90188dab) (w 0x52c3aa87609317 0xbcc17381890a0a 0x11fc001811b0172 0x275c4c58283050a)) (q (w 0x118480782631436 0x1d565ee833c8173 0xa0c14282f30311 0x129400f87c09453) (w 0x368c142848108fe 0x1e7c50d89d7161e 0x98c23082a10f32 0x1e1476f8f808f83))) (q (q (w 0x4da74fc46105e6 0x45c3a587fb1ffa 0x120481f847e9e33 0x3f763898f8c9f67) (w 0xeac21580612109 0x12043f98bf9074a 0x3ff608984611e02 0x255a807cc8120a9)) (q (w 0x3eb46b784a1181e 0x255e08b8113002e 0x305a7d6c41307b1 0x2b6280cc1ab06ee) (w 0x3fd282ac321064a 0xc9c3e04ff58642 0x2c044f947c18aba 0xccc2ba50838a7e)))))) (q (q (q (q (q (w 0x96470445758a66 0x381a704c30b1602 0x17ac7048cdb04b2 0x381e22783d884b3) (w 0x286c4eb90131469 0x404e1a287af1c13 0x17dc1aa8d9f0d7d 0x40fe202903e9b3f)) (q (w 0x387a842c0e31dc1 0x387e1318da317d6 0x286c3c282f312dd 0x1d2c7468321064a) (w 0x4d42ab897f0fbe 0x1f8437e88daa15b 0x42c608c87c0a15f 0x1f8485786ef062d))) (q (q (w 0x1f8437d88dea167 0x42de15c88d2a16b 0x11846a7898b10f1 0x33c285cc32704c6) (w 0x33c64c58d6b10f2 0x20644eb84071a2d 0x3b7c21885871036 0x6b46a74d1788c2)) (q (w 0x10943b68f0b1f26 0x30cc2c38ec5181e 0x25cc41689ad1036 0x3a7a0d6c7ed13ae) (w 0x20941738c110652 0x1d4c704898b135a 0x5c09d874b0e92 0x70c0d684811fa2)))) (q (q (q (w 0x345c2308edf210a 0x3a540898117216a 0x42bc859908b01c6 0x1f8437788e320e2) (w 0x30ce26f88da835b 0x1dea68bc2bb1225 0xe9423e877b8856 0x168a74fc7ed0f9e)) (q (w 0x180c20650af89be 0x42ce4df8686881b 0x422a85ad09d11b9 0x4d285dd07101c6) (w 0x118475088030ea6 0x42dc8589084a17b 0x42ec35190712116 0x6b485350b18fc2))) (q (q (w 0x429e1cc90b10afa 0x22f412c8d9f1fad 0x140c60982b91216 0x1f840d690a71a32) (w 0x41c485d90b10ab2 0xae448a425988c2 0xb04457425984b2 0x98c2308cf199e2)) (q (w 0x4741938559210a 0x2d2a7ebd0490236 0x1fec43c8b211f5e 0x42ec0e180b90f32) (w 0x47419390a70ab2 0x96483890b12092 0x42c485382591fae 0x4d205cd0bb20e2))))) (q (q (q (q (w 0x42e467842598e92 0x4124842811d0236 0xc9c85390b10ab2 0x42ec05c90b704c6) (w 0x1b0a05cd07108c2 0x14ac71e4cf19602 0x1a545d38fed1fca 0x282650482829f5f)) (q (w 0x2f563228bd50b0d 0x19dc2d983472089 0xb944fd86c30302 0x38c29f8b2b073e) (w 0x3f5e08c8e1f119a 0x421407184612159 0x3f5c4a24fe58232 0x40fc6c24fd79fca))) (q (q (w 0x2c3c240847f09d2 0x3c143cc879f13ae 0x3f947eb8ba7063e 0x38c8428e1f0aa2) (w 0x118405c90b72116 0x6b43f086a320e2 0x6b642886488173 0x23523f0ccd51aad)) (q (w 0x241b24cd589ba 0x66c6f68af91cd6 0x39ae4fd82a30302 0x40627e3c1851f8d) (w 0x28245b54fed823a 0x20b436584a09413 0x3f1a365c97912e6 0x1fdc3f68bb31f72)))) (q (q (q (w 0x2896512847e9f73 0xa140c28fc91f71 0x98c3fb8bc10506 0x6841b78c169f73) (w 0x406631483d89f93 0x40fe20a840f0b41 0x242c822c4e10d0d 0x426601f9098a14f)) (q (w 0x2f92856c4e111a9 0x276423f4be580d2 0x1a45dd49d988c2 0x1b9c20d8ba6a163) (w 0x39a468550b98d2a 0x42ee4288edc9cd3 0x27ec3a981c7026d 0x25841cf8b6d1006))) (q (q (w 0x38c230811904c6 0x43067898960a17f 0xd9c861c19b154d 0x3ff624f8ffca18b) (w 0x3c02789cf131d41 0x3c02863c55f0aba 0x2632864c1170226 0x20124c6c6c30af6)) (q (w 0x17dc35f50cb9fb6 0x1642128c9ca19b 0x351c2c38c8118d2 0x1d4c07084610272) (w 0x25844b988191006 0x3f1c14250cf8ab2 0x43465f581369f8f 0x11e4826839f1cd5))))))))) (q (q (q (q (q (q (q (q (w 0x98c07185ab093a 0x4740d08b6c9cd7 0x16bc7f385b2a1a7 0xd6c0cb85b29fcf) (w 0x13e02785d0a1ab 0x37b286bc6270b9d 0x3e4a86cc35b0322 0x26b47c950db9102)) (q (w 0x8b45a94f93905a 0x40d681a85d0a1bb 0xa2286fc4531dd9 0x2ee486b50e197d6) (w 0xd5457b50d783e6 0x438e82282c295ef 0x7ca872c5330d85 0x186c1c050e78be6))) (q (q (w 0x249c26e89448703 0x43ae26e893ea1d3 0x231a876c0e31a31 0x15d2877c93f1cee) (w 0x38c80588b50626 0x118424e86bd0f92 0x38e63108e388aeb 0x38e22bac5750d7d)) (q (w 0x248271ccb010626 0x188c32e50eba1d6 0x30465198c10a1e3 0x43ce1938a9b067e) (w 0xef487ac2050ccd 0x356c87bc8690b62 0x138c46e90f98b56 0x1a1c2f5849d08f2)))) (q (q (q (w 0x235287dc6fb0576 0x1bec87d90fd876e 0x1a1c87c8e90a1f7 0x21a2748c5ab1ab6) (w 0x226c33b84570e7e 0x1bec2f58cf50d82 0xef4300865c8e7f 0x74433885b70b82)) (q (w 0x15d41418181038e 0x4ec39f82e50d6a 0x2f043a985eb1ca6 0x11fc3f6882d0fee) (w 0x138c716850308c2 0x1a1c24e84790afa 0x36c22bac2bb0df6 0x199c27882070666))) (q (q (w 0x16dc83a83bd0a96 0x27b471c87c90302 0x11842ba88b50d2a 0x15f42718e2d0bd6) (w 0x1bec343849d08f2 0x15642c143bd8576 0x11fc4eb881b077a 0xef6716850308c2)) (q (w 0x1bec2bad0fd11b5 0x394e87b85ae8e7f 0xef687d83bd0e7d 0x19745d586231601) (w 0x2914729843f0cee 0xef4071900b114e 0x1a1c71685eb0576 0xc8472343bd8df6))))) (q (q (q (q (w 0x2ecc7868d311d4a 0x28943fb8183030a 0x68c131846108fe 0xef485682c28e7f) (w 0x6621dec6fb0d0e 0xef44684a258012 0x21a487a85b0877b 0x21a410285b0a15b)) (q (w 0x31ee0cd8c7aa1eb 0x138a1dec3bd119d 0x43e634390f78576 0x3d9e13382651ecd) (w 0xc8c59250fb8ce2 0x2afa87ec6d10d9a 0x345c45750ff86da 0x3dac7b684a0a203))) (q (q (w 0x275c3a989731e32 0x3db623087f70fda 0x129425081172111 0xa0c1338fb708c2) (w 0x1d2c3a48a1b12e6 0x2fb2286c50d0276 0x19dc2d785b11b36 0x2fb62f586fb1756)) (q (w 0x99c1318fe1023d 0x2fe42db8283068e 0x1fcc0c081851782 0x11fc3e48b6b0fee) (w 0x1972844c5db08c2 0x20a431083d90822 0x2c0418585470a66 0x440e2f58919117a)))) (q (q (q (w 0x6042e18e7b0501 0x39ee2d785b70b4e 0x25cc41689551fe1 0x11f43fb87ed1766) (w 0x38c44248e7b068e 0x440c13181a31fda 0x140c2f5863308c2 0x39ee07482e50df6)) (q (w 0x422473d90ff11a5 0x4bc46e85db06da 0x12742be90f909c6 0x1bec34385030bd6) (w 0xe645f686b505ca 0x10740524e7b88f2 0xd94015802707b2 0x81c12e81810b6e))) (q (q (w 0x3bf432e86670f92 0x14fc2c885932016 0x43e415d853b0a56 0x1a1c2f58461093a) (w 0x11e45f686b50df6 0x30cc16146b59c5a 0x38b47488e7b0d6a 0xe6437d86870bd6)) (q (w 0x233c1de88d108f2 0x275c62c8a34877b 0x1ad63ff8bf90ff6 0x3efc28885051941) (w 0x3d923e4c559173e 0x1f263e482830cda 0x3462619cfbf1009 0x3f4262cc4610ab2)))))) (q (q (q (q (q (w 0x21e43a989d7192a 0x1a243f04e7b9102 0x2f0440247e18cee 0x1de44b98fa29fe3) (w 0x18b461750899c62 0x294115825e8c5b 0x1946595103815a 0x1dc43fd8fa2a20b)) (q (w 0x42563059094a20f 0x2812884c7af0679 0xf640f983fd042e 0x1b1c34b86990bf2) (w 0xbcc173910b8d86 0x44c809910d85ca 0x3a54887c461022e 0x443c3a651119b3e))) (q (q (w 0x1b0c35f82e50bee 0x144488889270d2a 0x118476f90ed0a06 0x206c64a900ea223) (w 0x275c08b81130ea6 0x118423f87df0fee 0x414634c9050a01f 0x400436186c7042e)) (q (w 0x1df4887874d05ca 0x403c28185111b3e 0x155c2308edf049a 0x403e46a824d2222) (w 0x403c34384e1113d 0x236a807c8d511be 0x403c2ba510f876e 0x44c8094575877a)))) (q (q (q (w 0x403e230874d022e 0x1afa2bacc230ae9 0x227a809c5f70a8e 0x444e87191118576) (w 0x167a88ac0e311aa 0x15d288bce7d1f6a 0x15d64678c23222a 0x1a243f090fd128d)) (q (w 0x445617282f30d86 0x206c6508fcb15dd 0x382411d82430ff6 0x3b7c73d9115201e) (w 0x118487685110a06 0x156474a8113022e 0x3b343be8f8c9943 0x39ec3f086cd0da2))) (q (q (w 0xb9417986c30d12 0x45c089824d201e 0x328476f85030a22 0x156423090ed1d2a) (w 0x14146cf910a8fc3 0x22ba650c5030a22 0x39ee30086031ad6 0x3b3635f867710d1)) (q (w 0xb94361850318b1 0x17643018ffa98b3 0x1f863f091129f97 0xcfc2c383231ef9) (w 0x90412487af1036 0x367c886900f1c12 0x140c28881170226 0x11848768e951dbe))))) (q (q (q (q (w 0x41144504d9f8ab2 0x1f863f088f31b3e 0xcf44f7868918b1 0x46c4c587af10f2) (w 0x98c1939049023a 0x242a62cc55908c2 0x248c1268c5921f2 0x11e42be87e111d2)) (q (w 0x32547ee47e1893a 0x1d4c3db824d0686 0x45c02c90c098b3 0x23543f0910e9b3f) (w 0x382619388d28fc3 0x17640d283771001 0x440413190d29003 0x1f842ba48019002))) (q (q (w 0x3e3469f47e1877a 0x11847a087130946 0x156407180d701d6 0x2bbc3fc81d29a7f) (w 0x351c01f803d006e 0xaec73d8ca11a7e 0x15640718461052e 0xbcc13f82e5049a)) (q (w 0x429c452427f85ce 0x9fc87147f981c6 0x3286071911084ff 0x2bbc369860906f5) (w 0x25e44b989ad1e1a 0xcf471887ad0f9a 0x1fe4131832721a6 0x237c126827f1942)))) (q (q (q (w 0x2c8213fc55908c2 0x182c0ce86d315a2 0x9fc46a437ba002 0x2b446a7427f919e) (w 0x9fc85947f99e1a 0x15d41de87e101c6 0x32cc2ec8f0a84ff 0x161c4ab8185084a)) (q (w 0x20942408fd115de 0xbcc62c87f71006 0x3a5480785110226 0x11848768d9f1dbe) (w 0x237c888824d0ab2 0x3a3423f47e191a6 0x6747dc86090f0a 0x2c8436982f305ce))) (q (q (w 0x1ebc3cc8879067a 0x434c3fc811b1316 0x1f8413183272092 0x156423088df049a) (w 0xf842f447e1919e 0x236a3fccdfb0c8e 0x34fa3f0c6fd0fc2 0x3ac38990010c16)) (q (w 0x1c4c1bd82f301ae 0xdee2ac80d701d6 0xdec2ac90d311a5 0x426213dc46104f6) (w 0x2bbc4b086d31a9e 0xcf43d68973135a 0x35c075846104f6 0x9ee650824d0ab2))))))) (q (q (q (q (q (q (w 0x18043018d6b1225 0x3284704827a86f7 0x236c3f088df119e 0xef42ba827f0dfa) (w 0x36c485c898c84f7 0xd0c1a2831f05ca 0x9ec468427f8d2a 0x15d602c813884f7)) (q (w 0x74c0ed85d90361 0xca43b58f8d03fa 0x4c41a183450e26 0x433c3da8777022e) (w 0x409468780d301c2 0x6c62ac824d0d46 0x39a20fec06b1a01 0xd1c7f387e18012))) (q (q (w 0x37ec42689d70902 0x16ac6b590f90c02 0xe64230849d08f2 0x255e21885dd0afa) (w 0x262e4b9895311b9 0x3efa4c6c4611096 0x141440185e91782 0x29bc4a986050a22)) (q (w 0x193446e84610d46 0x9344ab898d0c9e 0x255e46f85dd0862 0x11ec7f08ee71fa9) (w 0x2b1c4ee8581131b 0x18046fd884f10aa 0x316621885dd1ad6 0xdb44a9847b12e9)))) (q (q (q (w 0x2374218846114de 0x255c46f85dd18b2 0x25d63db834292af 0x180418f90651bf5) (w 0x154418b8eb11b62 0x237c12684310bba 0x2c04872495792ae 0x9945024c5987b2)) (q (w 0x255e4ab88ce9943 0xf640f9862916a5 0x1a5c34c85f70bf2 0x14fc58086c30d8e) (w 0xd9c60386489a7f 0x21a455386010bbe 0x16ac0f681b916a6 0x6045978f4e980f))) (q (q (w 0xbd409d8cb30e96 0x2cbe035824d0bba 0x3c1c44d817b0155 0x18a411b841f086a) (w 0x2d4c86e8c07154e 0x2cbc4668d3f0372 0x137c45a82c300d6 0xe6424e86870b56)) (q (w 0x22d2603c24d0bba 0x251460380e30142 0x3162603c8df12ae 0x189c31286952026) (w 0x192262cc5ab1a6e 0x356c25085df0736 0x1e441a3897310a2 0x98c6d18d950f16))))) (q (q (q (q (w 0x43e4462891105ea 0xe64230849d08f2 0x162c86683d88c93 0x31643248faf0ad2) (w 0x16ac69b86010c4a 0x1a5412685dd0d0e 0x137c0bc85a48c93 0x402c26f88c49a7f)) (q (w 0x3a43438c591a9f 0x301c46f89570c92 0x98c51189aa8c93 0x43e471e89110a06) (w 0xe6424e8479118a 0x2cbe59788b69447 0x36c434a8faf1445 0x288e62c8eb10c4e))) (q (q (w 0x316451180e91a9d 0x301c32485510d0e 0x4144363464992ae 0x2e4a511cb010d86) (w 0x28b47b5880505ce 0x1d4c126806b1b3e 0x200c5e08fbf0ef2 0x1fec4eb8481069a)) (q (w 0x301e230836d0942 0x201402e81a503b1 0x288c361821705ca 0x275c7df89ab0a06) (w 0x200c3fd87791782 0x17e4199891098b3 0x2c042818cf50e7e 0x3ac46d882351c7a)))) (q (q (q (w 0xdb462c84a10aa2 0x1cfe2308695127e 0x1282603cc0711b9 0x301c457836d18b2) (w 0x17742309083042e 0x20a2603c695049a 0xaec0bc8e7d1f6a 0x39dc185853f09be)) (q (w 0x420a185c6952026 0x15447588db1046a 0x93439f830b180e 0x43ea39fc8df0bba) (w 0x20cc7df8da3069a 0x1fec3ff8bc1146a 0x38f2603c2f51006 0x8d41e983d70a96))) (q (q (w 0x15447588db11baa 0x17741b68c070942 0x11e44a088c5127e 0x18b2603c69508c2) (w 0x27044d5462da172 0x38f41b685030942 0x270634a846111ba 0x140c3c98a391355)) (q (w 0x231c1318e3d1b46 0x27043164c599a2e 0x26ac4c587ec9383 0x270477e89f30a06) (w 0xcea4c5cc0708c2 0xbd4035813b184a 0x2e4a4e0c8c7115e 0x227417381850226)))))) (q (q (q (q (q (w 0x19c46d18283050a 0x20b47df8e970b8a 0x2dac3fb87ed1782 0xc526a7c36d1356) (w 0x27cc7618d9585a6 0x353c4e049f38d2a 0x22f417a833a9383 0x270415d8c591e1a)) (q (w 0x26ac3fb87b71766 0xc7c11a89f30a06 0x15447588db10c02 0x237c2ee824d1316) (w 0xcee34a873f180e 0x404239fcf011d3d 0x22dc19d88db0616 0x1924471833b01d2))) (q (q (w 0x27f2185c8cf12ae 0x1774218824d1c12 0x35ac87c860111be 0x15641cc849d08f2) (w 0x1f2434489e68677 0x288c7df821721fa 0x14442828bc110fe 0x2e7c4018b0f0a06)) (q (w 0x11844a3836d12a6 0x3efc50246498ab2 0x42d23e4cbc1080e 0x192623086490bba) (w 0x232446385dd2139 0x1184609833b0c92 0x21447df87f88c93 0x9343fb87f31782)))) (q (q (q (w 0xc2c32488da8ff3 0x255e1b28fe68c93 0x17dc1c9898b8012 0x2d4c7668aa70c52) (w 0xb0c51181ed0372 0x127423c89c18b56 0x284324853f0732 0x1ac7a849e78c92)) (q (w 0x28d428689aa93e7 0x1ac09d874b13ae 0x143646488b105ea 0x3f82597c5ab165d) (w 0x60461985b3068e 0xbd419e82890652 0x2f045fc8b2f113a 0x26ac3fb87f30f6e))) (q (q (w 0x9342ee85ab0a06 0xe4a597c4df0a1a 0x18bc2e785cd037a 0x301e0058956973f) (w 0x2c245cf83d708ee 0x17e42fb8efd062a 0xc562d586bf0d86 0x2e7e2fc90151819)) (q (w 0x7cc2fb901916a5 0x1a5c34c8b9f1d9a 0x137c1618b2f062a 0x11e44f386870b56) (w 0xc2c3648399093a 0x1fe47d943158c92 0x172a3fcc55f0aba 0x30cc292878b0aba))))) (q (q (q (q (w 0x3db4800880d1356 0xd241a68713171e 0x3c4c60e81170226 0x176c1b6806b042e) (w 0x11844a388b11446 0x1202292c1570d46 0x28e42508fe90736 0x1e443c9897310a2)) (q (w 0xb942ef8c330f16 0x177423090ef0d7e 0x118420688dc8b97 0x3ff409b480d8bba) (w 0x1fdc4eb87531e32 0x157c2ae84611f66 0x15f4351806b101a 0x1032406c5dd02ae))) (q (q (w 0x203445786030ff2 0x118435185250bba 0x14962be81570a7e 0x98c0d18dd71005) (w 0x1fe64a3891512a6 0x12044f78e7f10f1 0x172c3048fb90d12 0x214c10b89fd0236)) (q (w 0x345c5118263064e 0x17741268801081a 0x167c20f85510ff2 0x137c15d81791a7e) (w 0x55c29f8525025e 0x27ca292c57d08c2 0x172e46388af05ea 0x1ac85e90c91839)))) (q (q (q (w 0x157444f836d08c2 0x9342e5840d0abe 0x1436230850d0bba 0x98c365878b1b45) (w 0x232448a85db06da 0x368a2e5c461128e 0x231c68b880d84c6 0xbd419389e293cf)) (q (w 0x279e4638d1713ce 0x9344f386d511a5 0x143415d85cb0bba 0xc2c32483150a4a) (w 0x3bec1318f40862b 0x275c4b9847d12c2 0x296440d881906de 0x156407184611e9a))) (q (q (w 0xc2c19d88da8a1b 0xdbc35a8aee8677 0x1df410b8e312002 0x1414511906707a2) (w 0x231c281847b0a22 0x3a4230909d0a1a 0x3fb439f45258bba 0x237c29288da8b97)) (q (w 0xcee18a830b0676 0x11e4805853f1381 0xcec18a8399093a 0x30ea050c33b0142) (w 0x23243fc853f02f2 0x216434486be8a4b 0xcf43aa87ad0bbe 0xc9c3ee82172002)))))))) (q (q (q (q (q (q (q (w 0x38c43898a2304c6 0x154420688012202 0x5e469f859f083e 0x35c07584610a7e) (w 0x177412684df01c6 0x157c2ae85ca8c93 0xdb420682630d96 0x177432488c7117a)) (q (w 0x3ec426f82bb0a4a 0x35c19d857d0142 0x1a8c230831501d2 0x13ac0a540a18616) (w 0x28605088ce8297 0x3c047db805d1775 0x11f42c085570aa6 0x275c56389dd131a))) (q (q (w 0x1184426884f10aa 0xc2e06b84310bba 0x212c19183290f91 0x177476e89fd10ae) (w 0x364c2188559049a 0x23744ec85110a0a 0x236c23085dd213a 0x422218ac6fd1846)) (q (w 0xf443ec87cf0306 0x14144c686090bd2 0x14346fd864f0a22 0x177435184610616) (w 0x2d7a185c431049a 0xcee21184070c12 0x237c18a830b11b5 0x28605086fd1846)))) (q (q (q (w 0x233a185c2412001 0xef413d88d10142 0x3ef43eb88628143 0x14fc51143158026) (w 0x101e7aa8dfa877b 0x3d0a275c62716a5 0x24c1fd450d8c0a 0xfee4f083448127)) (q (w 0x2d52292c1830501 0x13f423b45cb9822 0x2c2417184fd8192 0x278c141464984e2) (w 0x3a35ac263064e 0x4747e4407380e6 0x1b5625f8f308d97 0x437a39fc7011b05))) (q (q (w 0x130c78a47c98dfe 0x1f762ee8be48faf 0x2a323fcc6f11c71 0x32e448348018a3e) (w 0x241e2338ede90b3 0x408a4c6c5d71ead 0x175c2064005800a 0x27062118d76881b)) (q (w 0x1f7a4ecc85f1d45 0x1bf41db49e38a06 0x278e4f18e3c93cf 0x2824f7c06b1d31) (w 0x15447704a23856e 0x2e9c11a89e294b3 0x118477085511d62 0x234c08c86ef0d2a))))) (q (q (q (q (w 0xafc51188e3113e 0x145445b49e38142 0x2cbe15f889e951b 0x2d7e2f58dd11755) (w 0x1a5c5f2c35507b1 0x17ac5af83811ab6 0x236a608c5ab0df6 0x234c08c904913ce)) (q (w 0x197411681f29827 0x304c46a422d8cce 0x10fc72a822c9827 0x336c1ec822d8cee) (w 0xc4467988390d82 0x2cba60ec5eb0df6 0x2844f18a231826 0x304e15b88d29447))) (q (q (w 0x31846c28fb70901 0x15744eb897912e6 0x27bc860874b0e92 0x1ac60983270232) (w 0x12745d14c2388c2 0x364c76d4ba38732 0x3e8c7804c338ab2 0x2ecc3bc897318c2)) (q (w 0x30ee23088571096 0x25cc63090071e01 0xe840ed876f12f2 0x177c0c08c3b1fd2) (w 0x11841a385af0b66 0x2cba61dc24d0bba 0x176c4a34c239846 0x308c4674c598bba)))) (q (q (q (w 0x278e05089e31446 0x3f5c4844a23a16e 0x236c7f290709847 0x278c160889f1973) (w 0x33546de4d4f9446 0x1bf485986fd1846 0x33565118d4f0afa 0x1b0c363869921cd)) (q (w 0x1f048424d4f9602 0x1a8c46881192092 0x33543e0ca232116 0x288e4f182bd13c6) (w 0x1a1c7f286ef1211 0x127423c857d09c6 0x28248774cd5825e 0x387c735839f05ca))) (q (q (w 0x4641cc82631656 0x38f452c8db0873f 0x34dc82986251fd6 0x21642eb89030b56) (w 0x1a5435180b9073e 0x335465c86fd1846 0x288c84590b70732 0x19c09d40b993c6)) (q (w 0x278c3e080b8873f 0x22d205cc9e3057a 0x275478647c19b7a 0x240e1f886be90b3) (w 0x275630486031d79 0x7524f1cce50b85 0x2b943a441d58bb2 0x288e35b85b09413)))))) (q (q (q (q (q (w 0xcfa52cc56f1a79 0xadc13d45cb8b96 0x3b48244ae58732 0x37407088bd119a) (w 0x17ac66d822c81db 0x33cc41c83d91756 0x9e4076822d8622 0xf6c7774b2b8df6)) (q (w 0x1c5c62f82e507a2 0x2afc07390f306e6 0x3074457889d0346 0x2c408e8c110bd6) (w 0x22d42ac9049064e 0x11e45958a8f1142 0x40f2073c6fb04f2 0x39e37d80e7045a))) (q (q (w 0x2452116c1192091 0x6c648c88e70362 0x3434c826d0e35 0x1fbc3148d0b03e6) (w 0x35ac72a8af707b2 0x20e423c849d0b56 0x1c6e13c80ed0d0a 0x351c5b686711ae1)) (q (w 0x305a547c11908c2 0x2cae08c90470ce2 0x20945eb87791fe5 0x320421685110eca) (w 0x2cac1bb8c010e26 0x416c547855316db 0x1c6c4a581a30bb2 0x34c07084610d46)))) (q (q (q (w 0x253c47b824d04f2 0x39c0d881192092 0xe240dd8aa681cf 0x236c073889e8e37) (w 0xe6405c827b15ca 0x141440c8f8081cf 0x11842518d4712e6 0x409c3a98c1e951f)) (q (w 0x11842518a8f1006 0x27246404a8f8232 0x409c75e83d11b0a 0x272606980e108c2) (w 0x307c685905f0e91 0x252c2d589c9006a 0x2a3c2a9855708c2 0x17645b649c991ee))) (q (q (w 0x2a3c2a989c90346 0x412447b894f049a 0x34c76381b10232 0x9e41cc846101c2) (w 0x19483449c9913e 0x2b944e488da951f 0x2e41cc80e704f6 0x9ee23c8bec81cf)) (q (w 0x3b613c80ed0622 0x1d4c23d882516b1 0x1ac2188139199a 0x23dc493894f0bba) (w 0x3b40d881192092 0x6c637d8ba281db 0x22c412685dd1865 0x43fc19388af0362))))) (q (q (q (q (w 0x229c45088b5114a 0x3b623c82b701da 0x275c42a8e1b08f9 0x10ac1d787d10f06) (w 0x24fc2d58c3b169e 0x17744f589c10aba 0x9ec4a08853049a 0x1ac18883270232)) (q (w 0x23bc4a2891101ba 0x3b4456891f207a 0x1a8c07380a1056e 0x282073c0b908c2) (w 0x74a073c0e7057e 0xad4389819b1976 0x3b60878131022e 0x16dc271862119a5))) (q (q (w 0xc24148868719ba 0x1a5423c85eb1756 0x304c05041b18dde 0x4e40e5864684f7) (w 0x25e45fe8851054a 0xd0c3d687b10f66 0x36c4567831f0c02 0x1bbc1268d470aa2)) (q (w 0x6c423088df0232 0x1a545078503093a 0x1bbc18889ed0bbe 0x2e413d9037113e) (w 0x20a2073c0e70142 0xafc07341b18dde 0x1baa073c8cf0142 0x197c2a5822909e2)))) (q (q (q (w 0x380c4cb85eb1dc6 0x1a545d5830f0c42 0x1ec0a3427b8de2 0x16ac3128d3690a7) (w 0x39e07388da9383 0x27261ec86291a69 0x18a42e7819b1829 0xc9c46a806b07b2)) (q (w 0x2caa4e4c1191392 0x36a462c81a306da 0x2b4415249eba1d2 0x43ac49181a31326) (w 0x1e5c1524993864e 0x1e5c0d188dc8f2f 0xc9c4c9806b18b2 0x1a8c08c89c913d6))) (q (q (w 0x20e40ab857d08c2 0x293434386890cee 0xef444f88cf0dfa 0x1b1c0c083b70bee) (w 0x14fc63c8311193e 0x33460990370dfa 0xafc05080e70172 0x293481b43bd8142)) (q (w 0x2841de82bf0d2a 0x231a050c0e70172 0xb4c19a40e781d2 0x332a1decefd0c5a) (w 0x20cc64647978c16 0x264e40187ff1766 0x27261a18e3b0f59 0x25e44b98bfd20b1))))))) (q (q (q (q (q (q (w 0x34c24f5c7ad0f62 0x27b6193860f19de 0x2e208fc377023d 0xaf405082c11f62) (w 0x9043c240a18142 0xc9c36940b98492 0x29361218304941f 0x114c18786210cb9)) (q (w 0x1a54378827b1756 0x2dfc6ac427b8bd6 0xe240074ae58b56 0xad418f86d2969f) (w 0x17442e9867f0c02 0x2bbc2518367021e 0x19fe2ac8973135a 0x2db61878c7103e5))) (q (q (w 0x247a5bfc4d70d0d 0x4d25d1c91b1c52 0x1e5c524499d933a 0x44c4ce47979f1a) (w 0xbcc3cb499d88d2 0x25a409a479785ce 0x1e5e185879692d3 0x332c3d689d51419)) (q (w 0x2dfa4eac5590686 0x1bf47144a0d8dde 0x247c37e8ba29823 0x23ac60888ee9747) (w 0x1bec2f58e529827 0x359a60ec5ab1d8e 0x16bc7f386b7005a 0x308e1ab8aa916fe)))) (q (q (q (w 0x308c619c0a111ad 0x39e42714c3b8b56 0x31c676385eb1c5a 0x9345f790c5044d) (w 0x31c446f88d518f3 0x30ee24e857d1876 0x38b46388e291d21 0x337a638c6fb0bd6)) (q (w 0x304446d4c8d86ce 0x28461d88d7193f 0x7cc5558b089877 0x1c4c80082829973) (w 0x45c030866d0652 0x4d409d86cd0da6 0x20643a98bc1135a 0x293c2c3899d104a))) (q (q (w 0x32e2527c49d11ee 0x1dfc35f8b9f0bee 0x1a5427589c10dde 0x18044798431149e) (w 0x308c6ab88e918e2 0x30ec47588e71826 0x239e2d580a1093a 0x31c44808c791209)) (q (w 0x23946118c1111f6 0x28424e88e711fa 0x161a473c89f0b56 0x11bc50a4a4fa072) (w 0x140c5ac4c1381f2 0x256e4ad81349877 0x340263cc4570cc9 0x126a65cc06b0862))))) (q (q (q (q (w 0x33361b189f1005a 0xd0a669ce830b0d 0x3e34185c33f0616 0x33762d58aa899ab) (w 0x16d62fb835d0b69 0x7ca473c2b911cd 0x239c46942298452 0x337e1c985d291cf)) (q (w 0x10d4677d0730e9d 0x3e32033c39f00ce 0x6444f84cf38492 0x263c60d49f18b56) (w 0x1b3418f86010ba6 0x156433f866b12ca 0x230233fc9ad12e6 0x29224b2c5370a7e))) (q (q (w 0xd12174c2e905f2 0x40024c7c33f19e6 0x263e66a898f03d2 0x9941414c1b8e26) (w 0x115622a83c899ab 0x3c8c7008c7b13c9 0x33ce60888d698f7 0x16241b783e3074d)) (q (w 0x28143b48429035e 0x34f62a985571722 0xbcc14481f70689 0x3c9c69e882a9acf) (w 0x2e443b481af0002 0x154459b4d3d8232 0x35c64c888e6966f 0x1da40d780011451)))) (q (q (q (w 0x98c1518b910ec6 0x3c1419283210232 0x286c4bc87b51ace 0x35c43a587490ea2) (w 0x28a647381c30b72 0x4644b989ad18f5 0x7e469e4c7b8ab2 0xa841528cc504d2)) (q (w 0x20943a78bf912e6 0x1d244bc8c8f0ea6 0x2412647c119026a 0xc7c72c8ba7166e) (w 0x273c13f89bb191e 0x1ed441289090dde 0x1d243a8875318f6 0x23f46088901026a))) (q (q (w 0x4642dc81c31452 0xb0a13fc0a111ce 0x9fc4738901852e 0x128c2348fc684ff) (w 0xa8c0d085590656 0x2dfc46a48e784c6 0x25cc4738e3a9213 0x1d2c3a48a1b12f2)) (q (w 0xbcc12486b491cf 0x9fe13f889e9377 0x2e4438987690009 0x2cde2a28cf09453) (w 0x233a5d3c40f07b1 0x92c0ed4c8f9852 0x37c02c8c1a99e3 0x45c60d4d3d81a2)))))) (q (q (q (q (q (w 0x25aa60dc0d101be 0x3af26b8c05b06de 0x45c2ba4d778076 0x35c608b8d708aeb) (w 0x391a6c1c1191c99 0xdec48a4d9f8306 0x304c3ed849a86f7 0x2c5e2ac8b168fb7)) (q (w 0x1ed46d4cf4503b5 0x4e43a787511682 0x3b1c26b8c709c07 0x380e1268e0298e3) (w 0x25cc2ac8d9313c9 0x10c44f04d93935a 0x237c46a85591836 0x60c07649e19b26))) (q (q (w 0x1ec41918f8d15be 0x1c4c1268c1b13aa 0x3b6068811701be 0x3344648e3f0fb5) (w 0x6f446780ed01b6 0x135c33f82ab055e 0x3b66c989e10732 0x1f8a33fcd3d11d1)) (q (w 0xf1c1e484950712 0x19fc49147db89ae 0x2f44281841f0fb6 0x4e42c1858700aa) (w 0x20643a487ad019a 0x237a33fc0ed0ab2 0x3b43d6867f1836 0x327c85b827f0586)))) (q (q (q (w 0x3b685b849d18e2 0x30ca33fc18303a5 0x2b4452840ed81da 0x15641938df51b22) (w 0x3b408c8c9f0fb7 0x32ea076c8d11866 0x1f8e1a2833f0646 0xf624eac2631b3d)) (q (w 0x3b447149e182a2 0x287e3fc8a1e81db 0x294603585dd1c05 0x128c25285571aed) (w 0x1edc3bc8da89837 0x2ef424f85869867 0x294461987d9104a 0x17740358431049a))) (q (q (w 0x2ef667f813894a3 0x1bbc6b58627166d 0x3b445b88db0d2a 0x235c13f80db1822) (w 0x9fe46880ed8142 0x3ba638c4670945 0x227a077c7070e7a 0x11a4794427f84fe)) (q (w 0x161c3d28c9a8e7b 0x7418a4c9b9d8a 0x9341fd43158bba 0x9344674d3d8862) (w 0x93412888869aef 0x364e1f58fac910f 0xa2263ec11d18f9 0x1a1a6cfc1db1546))))) (q (q (q (q (w 0x380e26f8da98dfa 0x17ac1ab8e0f14e9 0x14bc23684929c1f 0x386e00c81888a5f) (w 0x362271cc45f1429 0x38e271fc13517d6 0x23e409a4e39819a 0x98c08c80db11f3)) (q (w 0x286c4b990869c9b 0x396609a874b0e92 0x3962735c5eb15c9 0x11b43414e7981b6) (w 0x17cc10386629cf7 0x3a0e17a88bc9cff 0x3a460f681ef0669 0x2eaa577c67315dd))) (q (q (w 0x33bc09d4e958cee 0x3a66870813a99df 0x16ba74fc2f501b6 0x380412c4ea3891e) (w 0x292e52583ac84b3 0x186c247899914c9 0x3b1c2f58d6b1ab6 0xa8c33789e29333)) (q (w 0x424c2e849e3982e 0x156447389ee982f 0x19cc4f148e78232 0x189c6b54b2b9656) (w 0x111e22388929c03 0x2caa761c6011e95 0x3b360d18b2b8232 0x2cae0d1836d1655)))) (q (q (q (w 0x18a40dd838f0ba9 0x3b7e05d810a9db7 0x27ba117c22f1e09 0x19dc6e84b7196e2) (w 0x17ac4cb8a011c5a 0x248c2ec89209403 0xd9c7964c5998b2 0x1d242e9897912e6)) (q (w 0x46460a81390336 0x2cae2ed8b2a8ba7 0xcca6e8c5f107b1 0xba47724b4d969a) (w 0x3b8e28c85889dc3 0x8ec1a14ee78852 0x3b84777c3250477 0x33c60348cf09dc3))) (q (q (w 0x8ea77dc1071139 0x95c0f9423b8652 0x2634335840c84af 0xd5c26c8492881b) (w 0x3c4e83e83c0931b 0xd1419f82491fe9 0x3b8e2168ee29e2b 0x35ba768ced10a4d)) (q (w 0x17c6284f1980be 0x3c8e02f887498a3 0x334e4d6897319a5 0xbe617c82430689) (w 0x3ca636682250c25 0xf62796c7070f75 0x22da798c44d0882 0x14246074f4181fe)))))))))) (q (w 0xf427a1c5870b06 0x180c75d4f458852 0x3d4600d80ee9e9b 0xba47abc32520d9) (w 0x7b5c77d1e2a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,93702598165064096694992915),(3,220453289377796),(16,128450877253388956818538501),(20,98967322140813),(23,954875284611965077),(25,59243416400319521383055493),(33,125730867955240634914242567),(37,13825794191),(39,1040455772025315463),(43,1261021641035620359),(51,34155991655681863155089425),(57,689131017068421252),(69,15089778950056423038980),(72,127006949040225),(73,71334740861516989099909265),(74,1253428),(77,4422080338314117699579800034803847),(80,16979255381),(89,38388006895679902000422967),(91,12544200348019135275027),(92,224857711657009),(94,102265387180181),(99,100067639189659),(101,127006949040254),(108,1823973793681547270),(115,8486204891529061244949),(118,76473081297118850762317849),(119,25388475337673277540712452),(120,25389360799403214108672004),(121,1441214007326769169),(123,99516339626118),(129,100613703049240),(143,255041944849045820856086970372),(144,6287759921559154487898967522721796),(149,8191327264457543311495),(158,3579060210201847570461),(160,1253430),(161,8744680027829260558468),(162,124258572869796),(165,1270067325613342747),(167,66497856896835771314626700),(168,9224371956933029240979),(172,257519336601526065335468851208),(174,1441203012210237461),(178,66498963579883003948712076),(180,62870636581021727692275848),(184,76171182090802696644034728),(197,1315111018065862660),(198,139103388934313),(214,128452537793670347789828144),(216,1148557008100081846),(218,10957834394281592782856),(224,131404995559591),(226,130868507639794965915516969),(230,419274400750584712110366110221920976912390),(231,1126024165952250003),(234,89464680079540369936924708),(239,34155733495849772466618390),(245,4648863265240792809516),(254,29319919473868719998050324),(257,111225344837124888237309997),(272,13577312602188096593959),(275,34154847844943360432480276),(276,105015844151468),(278,4685909891720541560857),(279,215420307399717210549720915988),(285,175930383654953),(291,2271852729299684337516471455719470),(299,1085469776657350801),(300,28412966742131482971783188),(317,9408979020802975932597),(319,1139537711398584407),(325,572025878327296055),(333,1148557009174143198),(334,1072087508416986776079123554312),(339,215426352397781691466688806934),(359,155039394127890),(360,124826092160020613624643610),(366,34155733486834873408847880),(367,7674552683927042113669),(368,124258908332187),(372,222105442828317),(376,1711436584052023325),(380,175924880678941),(386,37478951172067865758367772),(387,103915996954781),(389,1819630178901934133),(390,68727060791341),(391,139100905971886),(394,34155733401252737667211269),(395,139644487065687),(396,138551150149788),(397,6715430092779323318406),(398,279253416688271382),(408,314474553079800153585719427120),(409,140200551833772),(411,17047216310),(412,8523368657784315240595),(413,38387564205347329960124464),(416,38387564200847577482494000),(431,17181614233),(445,8855256880339204448310),(446,54504960150234700186573878032471719961),(447,1085485721992159433),(448,1085494518957596873),(454,8191327264457945718919),(463,1261048029516038161),(471,99135754491495030840434713),(475,17181712585),(477,9371959420870940672028),(478,5192928284428276736183201126842524),(488,224306412503116),(509,436900846270644272),(513,108211847831768195333365839),(515,279807698175818439868155240473),(517,968384434159108228),(518,4685981958111276752969),(535,1585335794821341201),(541,33853243727977340482420752),(546,123709689569425),(547,8892339564757392293904),(554,8302007721202883371144),(599,15790975927630359339028),(600,99516876472454),(610,1139528917520195737),(615,64987179116064012466552977),(628,1531276106215890964),(629,140203236188335),(630,3449173),(631,77077913344508114605703313),(635,176473294159880),(637,436899746759016496),(638,117661972979867),(646,34156250045217882449068076),(658,11363464594523139973161),(663,1139531116745236676),(690,4649007398023202455628),(698,1261055727171215367),(699,139653010940118),(701,140204712763580),(724,27112816739),(730,1139534964834541732),(740,17249067104),(741,4685896367176086364180),(745,71939609054679745840750600),(756,4575283472122610548780),(790,77380661434356521609183406),(798,176478126571600),(804,619038331847659695132846284983),(813,2810165),(816,1085498366040055973),(826,9445818463005818855569),(831,89462466222551896017911816),(841,1720444884026376251),(846,175925887311889),(858,4685743240939995267092),(869,26297162171439285639913479),(874,1139534415213011077),(876,1157563659545469103),(898,1396146124611698710),(899,213856219611140),(900,216055242866692),(901,108312969494662),(902,4169450589554852831249),(903,1139532216055480524),(904,124824616366432827151122451),(905,222652312633348),(906,1265580222016356412),(907,224851335888900),(908,2793753),(909,127007083323527),(910,92363875885065),(911,213858904293420),(912,12987016795678822875185),(913,270242367599198216),(914,11843025890646184722440),(915,8707881132868618485957),(916,216057927548972),(919,3318025),(920,3350793),(921,3318029),(922,569517707998579934010404946054),(924,213861052039244),(925,216060075294796),(926,1540282755446136851),(927,1085491220154228896),(928,7261830578286269596025549368918039),(929,2629943),(930,193528878342224),(931,3318039),(934,270242367599198228),(936,3514649),(937,3547417),(938,34156139369251541321482288),(940,3318043),(941,3416349),(942,3514653),(943,3547421),(945,3252517),(948,3252519),(950,3350823),(953,2892073),(954,972895731307806868),(956,3547433),(957,2515298594319336799028898450448412),(958,222657145061452),(959,139103053717710),(960,126035128804232467466305562),(961,3514697),(962,224854020571180),(963,167679415926828),(966,175930249445405),(967,1126024165750923431),(970,562996686222671901),(971,14905541230838709461045),(973,37783433282889047305846804),(976,562997787881807901),(977,1535760461839237140),(978,1585336894333083677),(980,1040455773166313607),(981,940899719710343969995888762940),(987,3547457),(988,3252549),(990,3219781),(991,3252551),(992,1013428673615740952),(993,3318085),(996,1139543211977023664),(997,3318087),(1001,3023177),(1002,810733700538114069),(1003,8486502191235465855176),(1005,4685909891718528278550),(1006,12101573059248096878609),(1007,3394583760612538630164),(1008,591805162583386717836973244549),(1009,1819630179841441833),(1010,562996688168853533),(1011,138548934582325),(1012,1148557009375576286),(1015,69823731201487537983512728),(1016,1400667318371532822),(1018,762589200042650530362150666244),(1020,9408979020801432281245),(1022,3449175),(1024,4612068857384486019092),(1026,762589200042650530363560067078),(1027,1085491219550249096),(1028,11843372695856515293204),(1030,1387155418165714973),(1031,1783487578738401321),(1033,4649011904371877331020),(1035,562996686222655517),(1040,89464347903039054343880729),(1041,38388006882169101574660121),(1043,1148541615004664012),(1044,9445881522747390509238),(1045,119998505593084561550655492),(1046,3383655),(1048,3449191),(1049,3481959),(1052,1153060607526084765),(1058,98966516506685),(1064,3481969),(1065,65287897906426778783719557),(1068,11400551742402673942569),(1069,270245118056202276),(1070,11843278096073809510436),(1071,3136320334185749331972),(1072,8855337958878606925848),(1073,99136086640987943144554504),(1074,3394583752915957235732),(1076,1062973768954380456),(1077,3394583752915957219336),(1082,1261037034399662085),(1083,3579051193653321211912),(1091,92368641335345),(1094,900799093062967305),(1117,968389374981496855),(1139,2576106206328213556594696803000340),(1148,2213848007114865426452),(1152,98967322034231),(1153,9445872513899808006341),(1155,436899197473169428),(1156,17181614152),(1193,12618036868861838114889),(1194,12618036870511105556559),(1195,626465972009548977187404972164),(1196,562984041973194790),(1197,194065480204308),(1198,3579091739243838603272),(1199,1720444885033271358),(1200,1540282755446382614),(1201,114860497212369227316109380),(1202,1139534415614607388),(1203,110511187443849),(1204,3468379737509561810964),(1205,3468379737509561810952),(1206,11363577188362316300313),(1207,11363577188362450542617),(1208,9408812373322977894598),(1209,3383639),(1210,29058646064),(1211,1481735960290443286),(1212,3383607),(1213,2547993),(1214,2287643992258225815572),(1215,3136225745947647483926),(1216,3416445),(1217,3121505),(1218,1878069772278267964),(1219,7564052382712138514580),(1220,1139543212849496240),(1221,626465972009548977187404972167),(1222,990909030104375449),(1223,1819630179841876021),(1224,1261055728110739476),(1225,103669226418631032005124134),(1226,1153061708313116883),(1227,1153060609606951132),(1228,9445872508951670202465),(1229,2810137),(1230,423386195406520339),(1231,1860056471401062422),(1232,4686035996358532849689),(1233,1540282755446104086),(1234,959353042293014660),(1235,8117414153834476961820),(1236,9445881522748665798861),(1237,1531274456680013844),(1238,3383679),(1239,1013428127551529110),(1240,7969952822025367494789),(1241,11363464594523139842073),(1242,1387154318519672857),(1243,140204713017564),(1244,1067469668241768532),(1245,4685981931720245878804),(1246,119302649348120),(1247,119303454654488),(1248,17114652879),(1249,1013431976379195542),(1250,192970331111500),(1251,140204712886460),(1252,3468379733113528778777),(1253,3137889),(1254,210562987049040),(1255,17114833112),(1256,3121461),(1257,13245226163519336554518),(1258,51509349549918677013035279974718914564),(1259,3416405),(1260,6896328775943940990410314177626116),(1261,1040455773166575782),(1262,3514721),(1263,436900847075950640),(1264,75566055071188231870718099),(1265,257522661221262924919569956886),(1266,115465033918161135642271766),(1267,16980385993),(1268,9335025395928628043977),(1269,11843201538727361036295),(1270,4685936917164583174191),(1271,84628017435285879810891796),(1272,127007888580741),(1273,2693494877130267500564),(1274,1445689568937787430),(1275,571987392601653286),(1276,8117540287063462060180),(1277,11363577185613537116185),(1278,314470926191642825358326612016),(1279,13614192579538177277990),(1280,1153060609002799272),(1281,226505905651792),(1282,3320765255823988736044),(1283,117110136283270),(1284,1265541735216627734),(1285,1013430876867567764),(1286,140204712829129),(1287,1720444884026638391),(1288,139105066664108),(1289,21476401200),(1290,9335025395928627650708),(1291,121510330744989),(1292,972890232944377992),(1293,3416373),(1294,9445872508950931939516),(1295,77380661434357069687218333),(1296,3579091736498750930966),(1297,1157564207623544996),(1298,810742502202318983),(1299,25692699239112873404039188),(1300,551308944065778174971501659423508327874564),(1301,1135011022027194523),(1302,89464679944432381115809817),(1303,7969952819276588228755),(1304,1445725306757038142),(1305,3137857),(1306,15384967400829514850324),(1307,3579082728199984545812),(1308,3514709),(1309,88520954478620),(1310,1720444883154198590),(1311,109958746873937),(1312,9335052421375286984858),(1313,1265558230038773780),(1314,139103053660317),(1315,1531270607113969684),(1316,222105241501740),(1317,31435023117833409453539336),(1318,307027568001579957941950554140),(1319,34156213156237184156172336),(1320,279803768539683857622758531093),(1321,118207768879236),(1322,85838345315539249942134796),(1323,1040449724912943272),(1324,77380661308242536359862432),(1325,3210012724991399206937),(1326,279256165802983460),(1327,37783433305389451108917273),(1328,990910679572709509),(1329,1391681012522254396),(1330,119861063303365),(1331,14020097521897922011165),(1332,14563876950),(1333,1017930624781140102),(1334,972888029558087749),(1335,279805582297442758076450619465),(1336,959353042293112966),(1337,13208364209916567248966),(1338,972894631594893460),(1339,124825649627337670324174870),(1340,1783478785128718412),(1341,6715317487940734992405),(1342,12544348967910376710169),(1343,972891882211803145),(1344,1540278906014556182),(1345,38388006850642804537008153),(1346,38388006873147058443141158),(1347,14093884496544566927454),(1348,124258841370820),(1349,8855455092055700259016),(1350,85768417288277),(1351,2287612460463764455441),(1352,116553870131224),(1353,14351814601070975533060),(1354,314474553079809160784370073648),(1355,15385147558008749203476),(1356,1396185707164614694),(1357,571990141716283430),(1358,3121473),(1359,563017030140674077),(1360,14130701413602044952646),(1361,2531625),(1362,3837202016899514548232),(1363,15503769766),(1364,124259109773476),(1365,117112150016204),(1366,1017933926403367090),(1367,1400688211777126460),(1368,1387154318989631508),(1369,83023128215684),(1370,12581147876616525348872),(1371,27917795388),(1372,1144052860663316655),(1373,33854018585810625662386222),(1374,972894631460675720),(1375,38387195238940657773371433),(1376,15839543333),(1377,1724930340168548422),(1378,1013430876733325513),(1379,3449161),(1380,13023869734385554604100),(1381,31435650392705809278091272),(1382,31435650401713008532832264),(1383,1153061709319880926),(1384,3137847),(1385,38387896201690914952200230),(1386,900803498021822473),(1387,3320765255821304053764),(1388,2140029502323630850052),(1389,3320792278522472734724),(1390,1135039062660972740),(1391,3449129),(1392,4612235510914550038588),(1393,4612235510914415722556),(1394,1062976518337495208),(1395,9298240001319292731525),(1396,1387141674270367780),(1397,8302007728900404797638),(1398,178676679950412),(1399,12618144956902162350131),(1400,1013430327178879174),(1401,2793801),(1402,99517816225964),(1403,139103389196489),(1404,139103389196452),(1405,851279296895164548),(1406,9335178533710866424028),(1407,1396149973036736550),(1408,139100905914525),(1409,314470925933311835585707712529),(1410,4686022487209388245054),(1411,563000536660877337),(1412,1126024165750956215),(1413,118209782145156),(1414,3121495),(1415,3514711),(1416,2810167),(1417,2804229396311381688324),(1418,3320765255824928448516),(1419,1855552871975321687),(1420,42540407589477549259031706479166587036),(1421,3579091739247999860806),(1422,140204578291884),(1423,1144046262788087982),(1424,1396185707164639270),(1425,66497856833789775383339156),(1426,38387490413869084560539692),(1427,1139534965237235890),(1428,12544222866021097578525),(1429,3800421132487614603289),(1430,99136086640987943144570948),(1431,1482776),(1432,14020088513049064480837),(1433,139104127500494),(1434,1711437685778513980),(1435,9445872513898264248477),(1436,4612172460519632535612),(1437,100067437764742),(1438,23689936956),(1439,436900847075967036),(1440,3481897),(1441,6715317457704702353462),(1442,37783433354950489835978820),(1443,11363757346091440709657),(1444,279807698323500495343442247728),(1445,1540282755446382662),(1446,77380661380312225092722871),(1447,1040442028197036164),(1448,17181630677),(1449,130857387352239),(1450,279256165802983444),(1451,163279154626568),(1452,1585329197751697481),(1453,4612100396326377136148),(1454,17181630548),(1455,9445872513900143722677),(1456,563017030878871612),(1457,257515709381291302889053274120),(1458,563017030878797872),(1459,100061396803607),(1460,572025875844210726),(1461,31133234447846165530722324),(1462,9445872497403442348204),(1463,28412966809694825110355993),(1464,1764750391388116592179034271719444),(1465,13208422760010325221446),(1466,1261048029516038149),(1467,37783433354946641343717405),(1468,34155733401264832295256072),(1469,1711436586065731629),(1470,14020088513050473570349),(1471,17181614281),(1472,180871340654600),(1473,1396149423549374502),(1474,1017933926738911410),(1475,1144052860663316653),(1476,114860497212360430753120276),(1477,11400650838089163833364),(1478,1261048031395127301),(1479,218254266122244),(1480,217707194990636),(1481,31131979875570177766735876),(1482,127008760193063),(1483,228700096462856),(1484,4381515518200931632743579271610500),(1485,4132561606655657492524),(1486,13154230309),(1487,1153060607996166317),(1488,4132561614353581309996),(1489,1139520663330652232),(1490,153941761531924),(1491,119860794851527),(1492,75868175800576053846638739),(1493,1153060609606951100),(1494,1391682107537244198),(1495,1499188),(1496,1261030437330010129),(1497,3547447),(1498,8855473099851636269140),(1499,886458763938104537795170590758),(1500,1040433780048076967),(1501,99136086609449551411879944),(1502,3579091732646768853000),(1503,8523296573793340145704),(1504,3547445),(1505,1035945576267300947),(1506,563003285439946777),(1507,8855401035659521876039),(1508,1787959290313760772),(1509,99135754459968184181399577),(1510,217709342736460),(1511,15385147558010427047996),(1512,72541747719780215866728457),(1513,127008760733831),(1514,34156213174255431157792848),(1515,34156139369260889183748144),(1516,141304357945456),(1517,141295700902000),(1518,11843318661460032880688),(1519,1153061708313157822),(1520,99139185693982980500168729),(1521,18858098736),(1522,119860593500357),(1523,756683907134595081),(1524,11363577184513824161817),(1525,2531609),(1526,1139543211104600252),(1527,34155733401264832295149588),(1528,1265559329550417942),(1529,1747420847360221188),(1530,4686036006804967055413),(1531,17531416839961858464342022),(1532,3481929),(1533,1040455773837779079),(1534,3449113),(1535,1481731012152557588),(1536,31133160660864922755940356),(1537,9372026932528314458153),(1538,1860056471401062438),(1539,626465972009548977187404972179),(1540,3579082725447514095624),(1541,900799097895395409),(1542,139103388934308),(1543,1837530776884428881),(1544,16980386005),(1545,1139529467276009619),(1546,2287643984011888607240),(1547,93700274433818185980854294),(1548,8523368653936024158343),(1549,56826565865771390820551685318968942596),(1550,9335137995814312771752),(1551,1261038134985170951),(1552,111225861386506744800010288),(1553,9335070431924297564328),(1554,2629913),(1555,176473294159892),(1556,131951059410985),(1557,1080961229026295973),(1558,8855121781692070961176),(1559,1153061709319880894),(1560,117651435364375),(1561,130870057134768111030018056),(1562,6494006103054195196039),(1563,9335065929974743187604),(1564,132506319429833),(1565,1585388572453380169),(1566,4612068869479248314397),(1567,15973802182),(1568,1720444885033402430),(1569,1135007172124975158),(1570,9445881516150320775340),(1571,1135033560404377661),(1572,1135017067729715261),(1573,93701196901639459355156502),(1574,309519165997544756919897989124),(1575,1130522268155822230),(1576,1261030437598470149),(1577,1153061709117513823),(1578,1069618581506773910340428619824),(1579,175929444237353),(1580,1080990367828746281),(1581,6896247072203837765527830072967172),(1582,15053115174632360198220),(1583,572010485097603134),(1584,1396163717401862163),(1585,1396149973036507155),(1586,1531277205727518788),(1587,108202698242201285109932073),(1588,1585336894333083733),(1589,1148540514956067020),(1590,1396161518378606614),(1591,1080995314088083621),(1592,1540282755714834454),(1593,9335025395928627847325),(1594,1153061709319610556),(1595,9408812373322977894601),(1596,9445818464104860745873),(1597,124830113842983000930181145),(1598,11437373169107428777991),(1599,111229698683075594237517904),(1600,1585329197751640141),(1601,1261048030589820950),(1602,1585335794821406800),(1603,1711436584052031547),(1604,1720444884831576111),(1605,1148557009375445182),(1606,12101960436988187844616),(1607,131952670801969),(1608,14020966716625669029933),(1609,208915598639163),(1610,1261054627659587589),(1611,1148538315999994054),(1612,1396220891536703526),(1613,119696643221686665119080477),(1614,2515249074903823188992562502352900),(1615,16980287584),(1616,27203708975707367282163756),(1617,1071983720075550921),(1618,99135754491495030974652441),(1619,14094897809210108289103),(1620,175930384293947),(1621,99135754568059523376398344),(1622,25389360799404313821626372),(1623,10920940888539839766533),(1624,940944446718709459338985570348),(1625,31433842382078812268691464),(1626,14094897809208564785231),(1627,623989487689483388551901184148),(1628,34155733495842073737371668),(1629,222105241526313),(1630,1085494518957400239),(1631,7969961829224622252167),(1632,25703202876),(1633,1531274456948449348),(1634,279256163923705876),(1635,279256163923689480),(1636,1589840494832894014),(1637,572017632124321840),(1638,1017934476562047109),(1639,1860056473280430142),(1640,139105066926284),(1641,124834577955048839111696463),(1642,1387141674538803220),(1643,77380587593332082769182908),(1644,132505782591689),(1645,1153060609002537147),(1646,127007888842916),(1647,71939609626716073085943942),(1648,4686035998008270356540),(1649,1148550411634589793),(1650,2941239),(1651,1824027674583752780),(1652,1783495277937418316),(1653,120960709206164),(1654,140203907539157),(1655,31435023117833409453522952),(1656,10920940906132227260433),(1657,16980385876),(1658,140204713017532),(1659,31433842382079911780335624),(1660,2292169806060729590862042806558728),(1661,8855446076609772716231),(1662,1585335794821480533),(1663,154487894032464),(1664,3579091732646768836616),(1665,981902929958609095),(1666,2287666511357552230422),(1667,968391031363379333),(1668,7969961828125110313095),(1669,8523413684433464918150),(1670,594278926672802243065335120008),(1671,4685909891718528237593),(1672,3800308532600855928854),(1673,7969952822025031950483),(1674,31435871618512959398289416),(1675,126454105686070),(1676,3579091739247865643028),(1677,1080995317645164735),(1678,77380661434356521609445582),(1679,1144052860663341242),(1680,8523395679932774531204),(1681,4686022494356415168604),(1682,1720444885033402462),(1683,17114734808),(1684,1144046262788169902),(1685,15053002578593220976646),(1686,999917878962176071),(1687,33853944681730844303654916),(1688,1396172513025081391),(1689,51509674068472335329081600336944316420),(1690,130857387704446),(1691,140203706343650),(1692,1711436586065690677),(1693,1076486768202145926),(1694,4169401061504159547433),(1695,9445746396615687774361),(1696,15680241429891131244592),(1697,38219686411668413205998678092641648788),(1698,1540298698834763798),(1699,3579091739247999860758),(1700,1724948484660625468),(1701,8486475169636828758163),(1702,13208377720165357969481),(1703,9445872508950931685533),(1704,34156213156237184021954608),(1705,132506319233197),(1706,1153060607123431581),(1707,130857387704417),(1708,15839584420),(1709,15839584452),(1710,15503753325),(1711,15503040581),(1712,15385624957713340080188),(1713,972895731307823254),(1714,1013430876733251732),(1715,1441321209106374676),(1716,127006882062471),(1717,15973802081),(1718,14093884491595489370191),(1719,1842020078028251140),(1720,423386198627786759),(1721,990910679573217349),(1722,120960709206217),(1723,11275214897),(1724,1860034480363323414),(1725,3579091739248268337174),(1726,563003285842878486),(1727,4612194978516762697788),(1728,1711543788650594349),(1729,115465033918153988346667033),(1730,12617964804669589348377),(1731,137454457340082),(1732,1387141674270367764),(1733,990910679573217413),(1734,1261037034668236822),(1735,12544222866020157857817),(1736,12655038445049581330454),(1737,131406270963909),(1738,860291444757594268),(1739,77380144799411771899830473),(1740,8117540287063193264261),(1741,1153060606586691772),(1742,1148544913740783817),(1743,257509664014224383754369138696),(1744,9445881516150522241214),(1745,1387155418031472669),(1746,1067452079008948356),(1747,8523368657784315347080),(1748,16980386008),(1749,1950091627557437460),(1750,972895731106570390),(1751,122060220833942),(1752,140204712902846),(1753,11843246591219194896409),(1754,972894631594926228),(1755,279256165937201174),(1756,4611965271844411818006),(1757,1720444885033271351),(1758,17114603736),(1759,1544801748974714930),(1760,8302007727800557535380),(1761,999917878962176135),(1762,122060220833927),(1763,76775645023140106882039943),(1764,16175079640),(1765,16175079639),(1766,139104396001444),(1767,2109586025132282222282367259844616),(1768,1139543212782469326),(1769,1261048029516054545),(1770,77380661420845722727334094),(1771,1950128461331185702),(1772,14093884498192760496183),(1773,1139528917520589001),(1774,8892303534860459868296),(1775,127007083274375),(1776,1130525566757953671),(1777,77380661308244735987212496),(1778,990910679572709523),(1779,77380144857966262831538351),(1780,138554573168781),(1781,972894630990479507),(1782,15503753380),(1783,1139534415481462938),(1784,1878034033519509524),(1785,972894631460675782),(1786,1396185707164639254),(1787,11437553330685045284889),(1788,999919528296767623),(1789,13577312605488242360361),(1790,15680241429891399680048),(1791,4685968444013859700798),(1792,140203236122721),(1793,16980385945),(1794,1153060609606950973),(1795,1085491219885859022),(1796,12214853695),(1797,569519521424225367597751271558),(1798,999919528296767638),(1799,9335137987568781041812),(1800,1017921280006226052),(1801,950367285595668612),(1802,117111478493331),(1803,140204713058524),(1804,1144037465621381325),(1805,1315075283132653581),(1806,175930249560117),(1807,3210116305033915244569),(1808,103374594981762691779313686),(1809,6287802009404685512048074960191492),(1810,1144046262788145329),(1811,1837528577726980174),(1812,17181712597),(1813,1062973769558425768),(1814,1139543211641307304),(1815,1711436585126035509),(1816,1842018980395655174),(1817,15385147560759206117436),(1818,1013429776953229513),(1819,123709689569481),(1820,9335025395925070274581),(1821,15237433991081979469849),(1822,9445872513898734149806),(1823,2213857015963387609108),(1824,2793783),(1825,517280375533267470266346813816649917022214),(1826,1017926228882333860),(1827,51509349549918676902354817181729046532),(1828,15385147558008279416877),(1829,131957436235919),(1830,3210003715043230982169),(1831,563017030140936221),(1832,34155991763780352061521928),(1833,633898146602627617773323714728),(1834,139103388999853),(1835,118211795820692),(1836,28412966764657727445843988),(1837,130857387614409),(1838,1400689311288770615),(1839,14093884498193632993367),(1840,12544348973408069525524),(1841,1585320401322975249),(1842,999917328870719511),(1843,959382182840967316),(1844,591805162583386717836973244550),(1845,9335137995813507465384),(1846,1040455772226789511),(1847,8744729581171271827592),(1848,140203907670242),(1849,1148557009979580604),(1850,972888025867018309),(1851,1139548159779242141),(1852,28412966764657727714304022),(1853,1126024166355148978),(1854,9445746396616225054880),(1855,77380587593335930254500013),(1856,307037240588872628475169177628),(1857,819740898182479925),(1858,1945624866401779772),(1859,77380661308244735987212448),(1860,77380624486822979638263982),(1861,1139534415213011092),(1862,1837521980522930254),(1863,995412079304810661),(1864,12819284141),(1865,12618036865012607426579),(1866,1153060609002856636),(1867,108202919607636519910301769),(1868,2213847999418284015624),(1869,1148557008368713906),(1870,12617996332616565071891),(1871,238710573406298120),(1872,12618036865013211799574),(1873,1062973771706212565),(1874,1396163716931960851),(1875,15385147574503235821645),(1876,906265805156997957200971751477),(1877,732948758678933967724783665156),(1878,139652338819167),(1879,9482775003198496850098),(1880,140204713033950),(1881,7464233777429770646554098381996108),(1882,1711436586065559597),(1883,4685743240939995267094),(1884,999917878961578119),(1885,1720444884026613847),(1886,30830486416546749686530052),(1887,38386900045993434027507756),(1888,11363577188362718978073),(1889,886468440103921425847780302921),(1890,193520556818509),(1891,16980517080),(1892,119311306506264),(1893,1157541660789178452),(1894,31435871731111196889522201),(1895,30829305680793252013326340),(1896,37480131907821365579317276),(1897,1445688469291941924),(1898,108202698242201285311119367),(1899,3136225748696426758169),(1900,21762140573662811898560516),(1901,1040455772629491847),(1902,111225344864159682557190192),(1903,6641530511650326749316),(1904,1819630175009447965),(1905,1585329197751574557),(1906,1819630175345106985),(1907,1585320400316342301),(1908,13208364209916566986790),(1909,999917878961954963),(1910,1153060609002700976),(1911,175925551816745),(1912,7822122094977765023765),(1913,954848886466486293),(1914,8744747577974843482260),(1915,29017651170518961356374044),(1916,549710667369995835210221011076),(1917,7859128210505706209304),(1918,103915929854108),(1919,13503521126143398363185),(1920,27203967239142594794635270),(1921,990909029500002437),(1922,11437373172956055117849),(1923,963883583378350217),(1924,130857387704455),(1925,30830929165428868883472390),(1926,11437445230550093045801),(1927,38388006967746290587762736),(1928,10330559516384411435016),(1929,539807146797449369332682391687),(1930,1819630178901917751),(1931,37783101318059662709833774),(1932,15089828488003660734473),(1933,99135754595085519656919108),(1934,6247205010708643570906818345869332),(1935,1337602078235050020),(1936,15237433991081509568537),(1937,1261037035473543173),(1938,89464347790445215167488017),(1939,103374594950219900188172295),(1940,7748786679091591283086777245089855),(1941,4685909891719534927894),(1942,178671847522308),(1943,1013429226996031622),(1944,119860794826897),(1945,27203708975712865310138412),(1946,224854221955118),(1947,31131795439656287464644612),(1948,31434764813864688064708633),(1949,4612091385279905505326),(1950,1711436585126027349),(1951,89464347903039054343864345),(1952,117108257234972),(1953,15054128493344745832477),(1954,15052980062794308763721),(1955,4685968444013389733913),(1956,38387896242242555199545369),(1957,886468435344661454830715985993),(1958,14093884491596093415511),(1959,15384967400829514850329),(1960,25388807397082652290990086),(1961,314473646385412919117069566022),(1962,111527244142544980015390745),(1963,175929444196399),(1964,38387232159432809294143496),(1965,11474370266987869290534),(1966,1035941177416278159),(1967,1261038133911388179),(1968,1387177408666705956),(1969,1396149973305188390),(1970,14093884496543895789647),(1971,59485062437019034444321240645766553604),(1972,2140043011473245519876),(1973,96718234938697844852711453),(1975,14647975832659295371268),(1976,210015244632123),(1977,68010268698602296885641361),(1978,34155733477832074415423532),(1979,143617668984422448746939432964),(1980,15054128499942889365598),(1981,1711436585125765173),(1983,14093884498193834369118),(1985,13577312605488242360365),(1986,1585320400853270605),(1987,30829748429675369062522886),(1988,8276134276314787336632057165553712),(1989,12101532538946816909380),(1990,222109872152620),(1991,990910679572783237),(1992,13208422760010325221414),(1993,124826276857169123925016614),(1994,14647106637931078631428),(1995,14647097629632178044934),(1996,10330568516986596392967),(1997,6612798422729536300421297610293289),(1998,13577312602189103489072),(1999,1012738319093439253095324467204),(2000,123709890871453),(2002,945862663279975253389777682526),(2003,10920981455571303841800),(2004,1720444884832075831),(2005,15053115173532311601228),(2008,98966247743509),(2013,1040455772025577607),(2015,1387137825308483604),(2016,1837538475210555468),(2017,89464532510089730620424200),(2018,14093884491595489198127),(2021,128453054316015210472013865),(2022,140203907670214),(2023,1783494178157273166),(2025,9335070436322008604836),(2028,7261375016351812373411957227986948),(2029,11363433064927097757716),(2031,140203907670182),(2033,108202919607636518030991401),(2035,9335070422577039343748),(2037,139103322218702),(2038,3800421137435417001991),(2039,15237573608719084118071),(2040,1072074209863995599088341123078),(2042,222105577119788),(2043,132506319167657),(2044,9445881516150320717996),(2047,114859316620739711664037924),(2048,222105442885678),(2049,756690507694317608),(2050,8264952076524132671509),(2052,8855247886883912065045),(2053,810733705034899477),(2054,88520953921552),(2057,1153060609606656157),(2059,9445872513898734067886),(2061,1013429776953229457),(2062,9371648620262064889941),(2063,111225344837137533896097839),(2064,10847144917140509089798),(2067,1842018978516606982),(2068,83568722632727),(2069,14093884496544566591535),(2070,11363685274753373192237),(2071,1000371018179327176932072497205),(2072,14094753694022032130095),(2073,139105067212996),(2074,9372026980363782176934),(2075,85772108210197),(2077,9371648634557662142485),(2079,9445746396615621009568),(2080,103670075013913113367658534),(2081,8892371099299224060073),(2082,17181515929),(2085,1062255322732092060519150829588),(2086,11474266673745844420628),(2087,108203546882508916916019270),(2090,2324537475457372700676),(2091,3023169),(2093,4169428084752130891798),(2094,37782510914158511343714324),(2096,37783470270965980770811950),(2097,7707625168553632314864073836019758),(2098,24763678768),(2101,309519165997544758569232449582),(2102,175929444253743),(2103,76171182090807096301387908),(2104,1384500),(2106,132504910110884),(2107,8265145769249046364316),(2108,17114734823),(2109,9335183037310157815977),(2111,10330505457795518857223),(2112,69521204585161854402232454),(2117,1384472),(2118,11400479697453019504660),(2119,1135039063399170225),(2120,75566387103578757971460242),(2122,38387564236874176417710124),(2123,37782363340203724858834988),(2125,111229698309275175898185797),(2127,1585329197751697425),(2128,72846082621492610465308804),(2129,4612068869479382556701),(2130,4169292956418183430161),(2132,27808503967456348474646548),(2133,138549807513624),(2134,77380144848953566018568360),(2135,9445746397715199426713),(2136,99136086609449551411879953),(2140,1153061709319626942),(2141,128452537793668148296753200),(2143,28412966877248819520938009),(2145,15503769639),(2146,15502729255),(2147,314465485176818752197870370822),(2149,762589200042650528713487319046),(2152,1391626030229389320),(2154,124258304303237),(2155,9408879933363091505321),(2156,127007083274373),(2157,1069688397489406025485616136230),(2158,127005875380399),(2168,9445818463005819134127),(2170,1062973768954421416),(2171,8265118743802991411383),(2174,945824577910272770929064509484),(2175,38387195238940657974698025),(2177,594274089346039146732810502280),(2178,31433842382078812268691473),(2179,125732122554547016065908743),(2180,228702579818544),(2184,1499160),(2187,77380661308244735987122336)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608010 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3a7b6c11b1f29 0x5c1a84f7d8072 0x305a7c0c3ad074a 0x3daa24fc367093e) (w 0x6c0c44c179dc6 0x363608c8d8c9ed7 0x3e5606f80d10e2d 0xf621e1c3570785)) (q (w 0x9fc4574fa38a5e 0x2f2e1b68bca9f5b 0x3ebe1e48049077d 0x3a727d9c0d11339) (w 0x5ec7b94e9d88d2 0x45c1bb8a769ee7 0x3ede0f283c89f6b 0x1dac38480d916e9))) (q (q (w 0x63c4684fb98ece 0x3ef671b83c8831f 0x1c4a736c67d1cd9 0x38aa5bac0d916ea) (w 0x16b414a46b98d72 0x38ae17a8a5c8b5b 0x94a528ca5117dd 0xddc4b547878f0e)) (q (w 0x35127e3c11700b2 0x156408c8f491b22 0x3d261918a049a8b 0x12d27e4c4c91b79) (w 0x30fa7e8c46b097e 0x2ac423f4fd58c36 0x266637d89989faf 0x2d2612685d91691)))) (q (q (q (w 0x19827eec0e30269 0x7b41e9844b0c62 0x3dde0ce8f768cc3 0x1aa40ad82d1053e) (w 0x60c4c087ad12f2 0xa0c06a8281030a 0xcf43d78a1b04c6 0x3ddc57f4fe1849a)) (q (w 0x3547f08fe58d1e 0x60c14187ad12f2 0x286c1318281030a 0x3f86126833d0f5e) (w 0x1a2c7f4c5df1a71 0x1bdc2d588cd0b62 0x6047f088c5118e 0x260450d82630502))) (q (q (w 0x1eb44bc8f0d0f5e 0x23843f3824d067a 0x143c0774fe1812a 0x3fce5c78bcd1f9e) (w 0x3fee46287011191 0x3ff64a187011299 0x2a6c16881831eed 0x56c0ae87ad14ba)) (q (w 0xa2c07280d504c6 0x253c0adcb550d16 0x57613186f70e02 0x250437a815b1289) (w 0x3f847fd8ffd02ba 0x56e04a82630fce 0x21cc36786371a71 0x1ad43c58bc1135a))))) (q (q (q (q (w 0x57634582630506 0x177c52e85ab1581 0x3b3a168c68b1a72 0x37d4590902b007a) (w 0x21cc4338bb3135a 0x57406a80e505a2 0x23cc3458bf511e2 0x23bc37b870111ee)) (q (w 0xb040ad88f51172 0x56e04a82630fce 0x2ecc5e089d50501 0x1ebc17c42d184c6) (w 0xa043898a1b1fea 0x39413189d518fa 0x23c6192832101aa 0x238a560cdbd11b5))) (q (q (w 0x234c0ad83270b92 0x23c446c415b8576 0x1f5c46780d51fca 0x125465b84f107ae) (w 0x16dc33e85ab06ae 0x6c06685df0b62 0xa0c35686a90302 0x25e450d89810502)) (q (w 0xd1418687ad0f5e 0x22dc131857d0fce 0x146c45b47d78582 0x23c46bb87d691e3) (w 0x3b723ebc8df0582 0x1f5c47048f18bba 0xaec04a88d30d0a 0x205c46b47d782b6)))) (q (q (q (w 0x237c45b88cf049a 0x23843eb80950582 0x146c14588e28faf 0x1f5c37a88e1116e) (w 0x2543f382bb11a6 0xf942f347d782b6 0x3ddc5e482a2996f 0x3f8613180d101be)) (q (w 0x173c2e68053037d 0xa0c4e886aa9fcb 0x3fee18180e90a3e 0x3ff63a88a392095) (w 0x401e0c2834d144d 0x54a68ec6f31a39 0x1b0c06182d502ce 0x59e82b864a82a7))) (q (q (w 0x173a807c0a111b1 0x54c70650118566 0x37bc295859f0d2e 0x2f20a9c0a111b2) (w 0x11b461b850105aa 0x1b0c46b852b0d2e 0x54c295859f0d2e 0x103c1f783d8817b)) (q (w 0x16c4107886882a7 0x2f62b380bc85ab 0x37be2ad86090da5 0x38409d80170909) (w 0x206c4eb88250ea6 0x40661ab85b6a02b 0x393278dc5d71e35 0x4c09a50238606)))))) (q (q (q (q (q (w 0xbac75f40138272 0x4c38b502585f6 0x1ec44bc8bfd18c6 0x27c2c350398f5a) (w 0x38ec3a488190272 0x3df409c409f8232 0x1d4c63182a50026 0xf4421788251766)) (q (w 0x2e443c2809f0aae 0xd0c17d82eb047e 0x27e08c8d7d067e 0x4e4217803915ad) (w 0x318c15285570026 0x25e471d8bfd13ba 0x27c3d687b10f6a 0x2e4204fc1191afa))) (q (q (w 0x3412217cd811926 0x9c0f34d059fea 0x3f7a7bec1910b66 0x14927efcfcd00a6) (w 0x1a046da45258602 0x411e28383d0a07b 0x11fc01b801710bd 0x412609a813b090a)) (q (w 0x8fe11f82410875 0x243221dc1071415 0x1032505c90f0142 0x333c3d6504b8ab2) (w 0x414656390b0999f 0x414e28d82f120c5 0xcf282bc68f20c1 0x27fc478505985ee)))) (q (q (q (w 0xdb40ef49ff8bb2 0x417e1268f0e83bf 0x25cc53b8c53094d 0x119c2ae895294ef) (w 0x19b47f485b698a7 0xbdc14482830302 0x8be131822e9fd3 0x286c4b989b51d41)) (q (w 0x36c09a874b0e92 0x31ae2b98c6aa0c3 0xf4058801b1d9d 0x419e2f58d58a0c7) (w 0x1582834c3e91ded 0x15b414d4561938a 0x271634a8e728537 0x98c06b80eb0241))) (q (q (w 0x39ce06b8f968243 0x34b27cbc46508fd 0x419476e4d2d8aa2 0x1a4e1958692a0cb) (w 0x258e1a485e112c5 0xd0a096c12d0979 0x3612839c2a10e86 0x15b44e1465b8cb6)) (q (w 0x173c6de8b1ea0fb 0x9441a25083954e 0x10ee29c843aa10b 0x1aa281fd03f0725) (w 0xbec7fa50878a16 0x2d42849cf152113 0x98c6dc50998dde 0x258e28e89629b73))))) (q (q (q (q (w 0x427606980e10e25 0x17442e682330c5d 0x42ce2618496a14f 0x1e745d9883321b5) (w 0x3c460358f10a16b 0x2c8a85bc4d70925 0x180c74b4b23841a 0x43062b38dc2a17b)) (q (w 0x39ea864c66b0949 0x2bcc78d4e7b8d36 0x2b72579c46108fa 0x43361df8a899512) (w 0x291a867c101092d 0x275c50d8da301d2 0x434e0688708948f 0x436e6308f0501e1))) (q (q (w 0x39f42d285691c69 0x38d626e86f70b3e 0x196e230865b12dd 0x1ab454eca9d18ad) (w 0x1e6a870c2fd21bf 0x2e2c143866d0ce6 0x286c4c08ffe850f 0x2e2e33486a88f37)) (q (w 0x25aa5abcb5703b5 0x16227ffc55706d2 0x439621490e38a2e 0x3f525dec06b1779) (w 0x84474450e78716 0x2462102c1ed040a 0x68c3824e899656 0x2dc61318b708e0b)))) (q (q (q (w 0x206a874c3571c25 0x43b65ac90eb8f36 0x4645748beb0271 0x43be2f685ae97d7) (w 0x2ba2874d0e914e9 0x9340ea50f38302 0x297617b8a5c83ab 0x43e612685dd20c9)) (q (w 0x43ee0d1836d13c5 0x288282cc24d20b1 0x4e2880c5570842 0x282602d81ab1412) (w 0x19bc419821d0b8d 0xc94153879d20e6 0xa9e08c81a91a62 0x42ca2e3c46b2165))) (q (q (w 0x41ce2358031005a 0x2e9a859c1ed0c5d 0x167c2d185290a6a 0x13c420a8a64a217) (w 0x10562358d210972 0x44362e6841b0969 0x443e20b841b0975 0x444e02d803d0271)) (q (w 0x2baa027c04f1a15 0x3140074aeb8716 0x18562048614a22b 0x3c2a689c46f1a25) (w 0x29e421c4f0b880a 0x185c323864d0bc2 0x1f2c3df88470fd6 0x68c0e484051f36))))))) (q (q (q (q (q (q (w 0x11a4752821f094a 0x46407890db1d3a 0x94a0e4c05f00b2 0x1c4c3c4811700ae) (w 0xcfc10d8a490e52 0x28ac0ba4057868a 0xf741a8425382de 0x185e211877a8873)) (q (w 0x166a3bdc5671c19 0x433a3c4c4430e02 0x19641e447bf86b2 0x1fae07f88cc8f97) (w 0xd5c53a867d0b65 0x3ec24a4a2b89ae 0x19cc5bb4f9b88de 0xf9c5894b778cda))) (q (q (w 0x121405b805900d6 0x4d4628813b02c6 0x3743a8875d1472 0x433e2668ec687cf) (w 0xf2269ac5ab1a69 0x36c5aa407f80fe 0x102436750db84c6 0xf44d68ff31b76)) (q (w 0x14843d6801b01aa 0xcfc52e8b551b6e 0x1a2c1318a9b0516 0x446617e832721b6) (w 0x2922422c84521bd 0x153288dc23b19ce 0x338288ec3d307ae 0x190c6654ce18ab2)))) (q (q (q (w 0x2ec72b46439bfe 0x3c845ca84a6a23f 0x37025cac11912e6 0xc9c7874dc186ba) (w 0x4fc20784baa243 0x448e2b58e7d0b36 0x21da892c2370139 0x1bec5bf512780d6)) (q (w 0x410485a8e20a253 0x2fb2710c1a30bb2 0xe8c63f504185ca 0x240854c7f868e) (w 0x2ecc4188bb6a16b 0x2c0e1288b029063 0x2ec65d8843719fd 0x23ea5dbcbdf1aad))) (q (q (w 0xb8267fc5dd076e 0x9a47bb512b89fa 0x44be2668d26a25b 0x21ea792c24f1e49) (w 0x20c636788811062 0x44c62ee82450c9d 0x40fa411c5591045 0x16ac61f85cf00a6)) (q (w 0x14c59d5133876e 0x26aa89ac5cd0b9e 0x1a0a4d5c9ef0e32 0x2ec05f84b709f2) (w 0x10540628682817f 0x2fc24a849709ea 0x356a05fc5ab08d6 0x105653280c58bda))))) (q (q (q (q (w 0xe5227ac95b0b11 0x44924adcc971bf2 0x16c5c74df9883a 0x3f7c1c9512580c2) (w 0xdac7804fcd9f9a 0x26544b84fdf86e2 0x12d289bc413081e 0x281289cc4c308d6)) (q (w 0x19f456e513b92aa 0x44f626b8a7506ae 0xf5c20791390a91 0x19ac7d4513f87da) (w 0x7600e8b14a283 0x376c1ab8d03077d 0x7423f51438982 0x4364007401d88fa))) (q (q (w 0x16ac11985d0a28b 0x18ae315862f070a 0x240a68ec56d1a39 0xf4c70c490387e6) (w 0x187c2b987e89c33 0x1b4679486d08fd3 0x3ca62ad84210b01 0x11f23d4c5ab0f51)) (q (w 0x12e28a3c0e110be 0xe0c1e151498722 0x154456643c380f2 0x452e25c84b706ce) (w 0x36ba082c1051349 0xf62559cdc51566 0x3485a514d8a6a 0x326e6748c9aa16b)))) (q (q (q (w 0x10e61d684390755 0x37528a7c5711665 0x1bc44d451518d36 0x38f411a8ace9353) (w 0x33aa71ec6950dd2 0x11ac2618d8b1566 0x45563788e3ca2a7 0x2f040748ab11651)) (q (w 0x2ac640d89d7104a 0x25a594cec90929 0x3b2605380ab02ee 0x6328abc3270685) (w 0xfd41b2418d8b56 0x42ac47a51598056 0x17441da8deca157 0x7862d581e103ca))) (q (q (w 0x173c0f38651211d 0x3e341f4877c83cf 0x1b3c35386a90abe 0x26b44398ebb1a4a) (w 0x423e345878b1782 0x334a869c0df21a5 0x81c1144cd38ab2 0x19bc3a0420785a6)) (q (w 0x20b44b984a70942 0x456e1c48fba8453 0x7cc556c4751559 0x8d415a515d87b2) (w 0x23028afc1b916a6 0x84c14a516185fa 0x21da14ac1930b62 0x24a4461893515aa)))))) (q (q (q (q (q (w 0x29aa8b1c8ed1156 0xe447dd44b18962 0x2c9e2388b2694d7 0x315a7ddc24d13e5) (w 0x459603584f789ee 0x459e35083d70c5d 0x7aa2a0c5410d89 0x24e28b4c2410492)) (q (w 0x39127d3c8ed1f4e 0x39ec1ec4e458326 0x2844554e7b8c4a 0x284476516b9152) (w 0x403c46b516d91d6 0xfc457d8fd2a2df 0x1b8c36e8e3d0d82 0x1502371c5f70d2a))) (q (q (w 0xe4423b85b515f6 0xccc0c686e30baa 0xadc2d58e9b056a 0x15062fb8695037a) (w 0x435a2dac5f71ab1 0x16d42bd8afb041a 0x150413882b70b56 0x144553454187b2)) (q (w 0xad22a0c1bd0a82 0x25022dac6830dc2 0x20022eac8ef1bf6 0x32da371c79501d2) (w 0x35a40074801907e 0x3f4e53285ae9d37 0x23fc49d87951185 0x19c44448ff9252)))) (q (q (q (w 0x289c48288fb1146 0x222646b900b08c2 0x228e4828cff11c9 0x246c4928795117d) (w 0x23d43ca88b899ff 0x1e54464517191d6 0x45c42ee892f129a 0x23fc44488a319fe)) (q (w 0x228e2308c3c8f2b 0x24bc4a688c91272 0xd1c0c0879491ff 0xb5487a80a302ca) (w 0x163c2c585af0b62 0xaa40f986e90bf6 0x16d4130867b04e2 0x34dc23b810d09d6))) (q (q (w 0x16ac26a86f70572 0x15041ec81bd056e 0x1241c4839106ce 0x3c74d804d00a2) (w 0x37b46d28d5a8147 0x138c15c8a6502cb 0xe241c882b70146 0x28e15d800f1d36)) (q (w 0x24ba0b2c2b702c9 0x22a447e892b14a2 0x2392154c8eb1236 0x222448288fb0bba) (w 0xaa48058461144e 0xd1c0aa898722c6 0x9840c08afb014e 0x3abc2d890f51612))))) (q (q (q (q (w 0x1a1c69b8dbd0dae 0xadc08684770b56 0x5941fa83f307d6 0xe441b380a307b2) (w 0x3c02680490712 0x38c46b410d8576 0x124c2a190b482cb 0x356a130c681207a)) (q (w 0x98415a83330bf6 0x6f415b810d14ca 0x3c02880a307b2 0x42d2051c2b90576) (w 0x11b424b84930a62 0x3f4c0a18dec821b 0x356a0a1c5ab14ca 0x23c2130c3f907ea))) (q (q (w 0x2b546168bbb0fa6 0x29a154c8a71162 0x180445082a918de 0xfd655c8b1e8553) (w 0x21fc19e902b2049 0x1fec58787b71d4e 0x1e021fcc68b1006 0x1e322a0c4630a16)) (q (w 0x1fc0cc47818496 0x86c1f08a0480ff 0x324c1a2833f0d5a 0x15d45c747959b02) (w 0x3a3c83347d398a2 0x13ba444c5eb1ab6 0x10ec46844ef82f6 0xa8481082a28877)))) (q (q (q (w 0x23ee8a3848491cb 0xbec19e81fb0d4d 0x1e8e3d1848091fb 0x118408c87f10549) (w 0x241623890c08fe3 0x44da4c3c4d71be5 0xe2c8864ab98ae6 0x132e265912295f7)) (q (w 0x42f25e5c5db1795 0x104489f4c2d8bae 0x1b8e18186e298df 0x440267fc5ab2105) (w 0x92c8824da586d2 0x2a3e1258a8e9be7 0x3a0212cc11904b1 0x176c87d4e8187be))) (q (q (w 0x350e6d68d429d1f 0x282274dc0eb200d 0xef418c4a09822a 0x8fe11f8246877b) (w 0x2b4052822b0139 0x91e6ef91448457 0x11ec7178b9d0f35 0x2e7617b8981068e)) (q (w 0xa4129820d02e9 0x37a477a825282eb 0x3bd605088e09bbf 0x30f2803c3550189) (w 0x147c45b4b7796ee 0x2843f288e0a043 0x3eac36847e588c2 0x1aa2368cfc11092)))))))) (q (q (q (q (q (q (q (w 0x32c2424c68d09ce 0x1edc289868b11fa 0x32c643c89811102 0x4ec09c8115204d) (w 0x33a41e891251f57 0x10a47c24fc18ab6 0x2f2464e81349f0b 0xf447d5806100b6)) (q (w 0x14442828513179a 0x1c5c8138f5e993b 0x40967d5806100b6 0x22281ec1191a8d) (w 0x26ca833c00b001a 0xd6c2d949b38606 0x42f6093800ea107 0xb1e16482c70541))) (q (q (w 0x247a164c5ab13b5 0x28ac49a893f1656 0xd8c08485c71bda 0xe3c7ea45c7832e) (w 0x3c1ec8add13b7 0x125c68983f708da 0xf627eac5ab0936 0x276e2d590ef13b6)) (q (w 0x3ea26e1c56d1b85 0x3792660c3271982 0x3c2c2514de581f2 0xd0a785c1191b0a) (w 0x427465d8ee52112 0x1d4c3db85751322 0x17c0708136a113 0xa6447e8f76a183)))) (q (q (q (w 0xa6613582690cda 0xe5247ed1251721 0x166c6f084b50892 0xa9287dc67907a6) (w 0xa6619382a10532 0x89610f82250b89 0xeda2d1cab90b45 0xfdc6ad51018dee)) (q (w 0x173c3008fa8a20b 0x448e3138b1ca21b 0x3c4289bc29319b9 0x266e2308ea11336) (w 0x2ffe2308bff1795 0x429a796cf2d0871 0x1764610513f8726 0x2c1ea84769843))) (q (q (w 0x451633e8e1315ba 0x2b128a3c5391b31 0x334a8b1c46d0a52 0x45c63a48753104a) (w 0x342c1e9800920dd 0x342a8b9c5ab214e 0x34c60d51758726 0x430409a81391906)) (q (w 0x38828bbc11908c2 0x2eda710c1190ab2 0x3d0a8bcc6f50c32 0x1194780517b94f2) (w 0x45f6242847f08c6 0x45fe65d8f771041 0x4ea4aec06b12b9 0x438a78cc1351e32))))) (q (q (q (q (w 0x155c2a983d1181e 0x143474b4f799ef2 0x181c0cf85c09d2f 0x32ae1b48caaa1c7) (w 0x36da8c0c5591341 0x3de28c1c2eb04d2 0x69c81cc9dd2072 0x9041a1831d0f6a)) (q (w 0x40e43da41a78232 0x4644f550398232 0x25cc54082a093d7 0xfe42524a8192f2) (w 0xfe608c84611342 0x6045538c8d1bd9 0x2b7c0ec8f3f0336 0x95a252c06b158e))) (q (q (w 0x19f4866425784b6 0xfbc2db425b896a 0xd5450c83bf03ca 0x10bc849906c991b) (w 0x34c02d91250e26 0x1d4c4c081350272 0x2d64412881b0f6e 0x384c0128aa8885f)) (q (w 0xd34217506d8cfa 0x277466950938a26 0x13ea669c7ad0f6a 0x319a27dc2fd0a36) (w 0x3a3c338867313a6 0x3c1c5e98d0a93a7 0x8441f7807e9e0f 0x1fe6f68d5b15ba)))) (q (q (q (w 0x4616289846108f9 0x261640d866b1309 0x3f328c3c327067d 0x31c3414fcd9382) (w 0x1294427518989fa 0x10c46b586011bf6 0x20028c5c5dd049a 0x3ad47c648018f0a)) (q (w 0x1a2c43c8cb11302 0x3d5c5c8483d907a 0xc3480a842f1792 0x260464988250f6e) (w 0x2b32217cb591036 0x2c6a658c42106d2 0x19d275ac55308ce 0x179c79e46758bde))) (q (q (w 0x2c222f3c83f07a2 0x161a41fc1f3163a 0x3f44294f578842 0x16041f086a490a7) (w 0xc9438f518d8a2e 0x44c62f191308e3f 0x454283fc11520fd 0xb1c5c8515187ae)) (q (w 0x463e63191250262 0x22c220cc4191eb9 0xb8a7aec8c901ba 0x54c1e251918d3e) (w 0x16ac7f241538b5e 0xf8c59851938c32 0x46561ab89249663 0x1ba28cbc5ab1aa5)))))) (q (q (q (q (q (w 0x145449851998d36 0x15644d18db6a337 0x9045d04d919b22 0x2cf45ac519d940a) (w 0x413e8278a86a33f 0x44b28d0c1272291 0x458c1ec512d84d6 0x4696289847ea347)) (q (w 0x3842807d00f11c1 0xd5c53a8aa9005a 0x195487a4aa989ae 0x469e30c8d348cab) (w 0x2c128d4c4dd11b5 0x2c162ac8d470cd6 0x1a6c2b881510815 0xf961f28d2e82a3))) (q (q (w 0x27e2697c5711c19 0x2ecc63649f98a6a 0x46ae1c183be98db 0x1f5646887d51de1) (w 0x7060de81c11731 0x27e25ccc5671b2d 0x146c46049f989a6 0x8c0074d978a26)) (q (w 0x46b6071892c9de3 0x17fa8d7c4610f45 0x16ac6f685b106ba 0x34e44e88288a363) (w 0x2cce5998fd293a3 0x437a8d9c1992361 0x234417b88690bbe 0x46de1f387b4a36b)))) (q (q (q (w 0x325464080d31625 0x2774730847d0aea 0x1ec43da89d717fa 0x46e628984610f5e) (w 0x43541498fd51ab5 0x3f562d58cdd06ae 0x45261c8804f2291 0x46ee31781ed10d1)) (q (w 0x63483d8889132d 0x22264448a00a0f7 0x46f626b84cd1415 0x42828dfd1350cc9) (w 0x16648df50a18062 0x16c40cb8868a383 0xf4c56e85ff06ca 0x17340f681bb0726))) (q (q (w 0x470e2d58fe50b9e 0xa020b3c1670689 0x21ec5e087fd15de 0x218a577ce5f1102) (w 0x180421885dd2136 0x222284dc5ab1aae 0x7f28e2c999183a 0x8ec88d8a050842)) (q (w 0x47261738ec0a38f 0x3efc7c28c69238e 0x1d4c50d87b5104a 0x38c09d874b0ea2) (w 0x40043f151c780d6 0x133419c47e38476 0x393c24789a68673 0x2ec0618ead11ae))))) (q (q (q (q (w 0x2ea40e740bb8252 0xd941ec84910912 0x1c2c1f5868b0176 0x2b9416a88e30062) (w 0x39c42d88e530cce 0xadc15c86550c36 0xf6205dc5ab1aae 0x2e1427140c3955a)) (q (w 0x3c1b1835b07b2 0x17bc2f681f30186 0x186c65e857d0176 0x2f1409785ab1aae) (w 0x230a05dc2b711a2 0x604471817315de 0x177c2d88ae505aa 0x1a2427f8b61153e))) (q (q (w 0x123c2448a651b0e 0x138c1b3831f0922 0x29ac6b48051056a 0x15f405d81bd22b6) (w 0xbdc30d8e710c02 0x4bc2d58d570572 0x14634282b711a2 0x11b44d68e5f1251)) (q (w 0x1a7c69c868310ce 0xf640f9868b170a 0x43bc2ef85ef11c6 0x39c430080511ab6) (w 0x16ac6ab861b197a 0x14615b88d1178a 0x238c5358aef11b1 0x16bc2d8870b0302)))) (q (q (q (w 0x7cc55385ef06ce 0x14413982710556 0xbdc65e8e710c02 0xadc46885ab1aae) (w 0x2ee26d889e80a3 0x352472f412991ae 0x355c30082bb116a 0x234417b85ab1ce2)) (q (w 0x227a247c513056e 0x123c53488e100a2 0x14647080510252 0x1a9c2c383ff1741) (w 0x141c28b898113ba 0x2bbc670887910fe 0x4a63458e5f0ab2 0x14c424a80cd1d31))) (q (q (w 0x11b40358e9f1186 0x23b41ab8fd3123a 0xffe2d881811252 0x361c25b84f90d41) (w 0x2c2c385827308e6 0x238c09483ff14d6 0x7bc0fa889f178a 0x16c443481810062)) (q (w 0xaec34386510b5e 0x238417b80510572 0x23443198e710c36 0x16ac6ab8601056e) (w 0x10c4126816680a3 0xd6c475892f1236 0x73c494412986c6 0x462c47643ff9dd6))))))) (q (q (q (q (q (q (w 0x29ac48e8939091f 0x4412248c5ab22b6 0x16ac6668ae706c6 0xe141ad825a89f3) (w 0x1ecc42888f11236 0x24bc494824d18ae 0x124400784f911d6 0x1b6c15c860107fe)) (q (w 0x1c0c2d58d570dae 0xbdc2be80510d0e 0x96e15b88d1178a 0x45146ad8211107d) (w 0x462c48d835b2106 0x16ac27c88eb125e 0x1a1c38184eb0572 0x23445e2857d00a2))) (q (q (w 0xffe12d849d056e 0x3c6405780df0e2d 0x456c2ba8f79001e 0x1ed448d8bfd13ba) (w 0x24bc62b918b0f62 0x2f1417b85ab11d6 0x2352057c2b711a2 0x124646f88cf2316)) (q (w 0x2bc0e7800f22b6 0x1b5c15c825b07fe 0x1a1c38185ab1aae 0x3a057c57d00a2) (w 0x96e2d581cf09f2 0xffe1c2835b2199 0xffa057c0af11c1 0x2e745e743ff8b56)))) (q (q (q (w 0x23c45ad884d09ff 0x144c12682f7114e 0x65441f46559152 0xd6c84183ff228a) (w 0x13ac15c82b70b56 0x11d45f2914487ff 0x3c1398eeb1d5e 0x180412d865507fe)) (q (w 0x1b5c36d82b711a2 0x1c0c4e085ab1aae 0x144458857d0d0e 0xaec05788a11166) (w 0x2b1c1d243ff8572 0x23c4086884f068e 0xd9c05184310bba 0x456c6b488a70caa))) (q (q (w 0x9341ff800d0012 0x2bc45888b31142 0xaec34387031382 0x15f415b88d10572) (w 0x1442d58d570c02 0x15f487b80bb015f 0x14415c8491015e 0x124623a8d8687ff)) (q (w 0xae40cc49a78d36 0xd546ad8ded0bf6 0xadc4e089a707b2 0x260c2c14a6984e6) (w 0x84c0b98d971c5e 0x160a109c5df1bd2 0x8340b98d9721d6 0x84c2d882d50302))))) (q (q (q (q (w 0xd542a48ead02e2 0x16ac06491450182 0x2bc26b88e105ee 0x23442be80510572) (w 0xf4c0b840c9856e 0x1a841fa81ef214e 0x355c15b80c90d06 0x14415c82730b56)) (q (w 0x429c1d98adc8193 0x29a406483d707aa 0x16ac1ff915b001e 0x12f2064c0af00a2) (w 0x18bc2da86df0122 0x457c341906f07a6 0x2c2c007827308e6 0x32426684c314d6))) (q (q (w 0x2bc02885ab1aae 0x12a434286e88193 0x13ac41f8b1d0666 0x2f1449742138b56) (w 0x1a2c49943ff929a 0x2492254cbc516ca 0x12a42a4c8f52316 0x29c15483ff110e)) (q (w 0x429c712823706ce 0x134426182130c5e 0x2a2c13080af1aae 0x1442d5857d07a6) (w 0x946ad85fb0bbe 0x3241b08ded0322 0x3b4a154c2b711a2 0xbdc5b283450cda)))) (q (q (q (w 0xbdc0b345b58a92 0x221c2da88e110c2 0x6042ef8d570c02 0xadc4688ded0322) (w 0x429c41f847709b6 0x6e41b08d5b0bf6 0x241e983930ba2 0xaa41ea80510b56)) (q (w 0x16d605780c90016 0x2b5461487250d39 0x2534479889705ee 0x37b40c881810b6a) (w 0x136c0cd82b711a2 0x17ec853883f08ee 0x17440dc83611ab6 0x16ac00483d30726))) (q (q (w 0x2c15483d500a2 0x29a2dac0af0192 0x6e461585b50096 0x9415483930ba2) (w 0xd845458ded0322 0x15f42d583d304c2 0x12e064800900a2 0x242d58df91aad)) (q (w 0x116e209845a8553 0x355c22d82a9014d 0x22c2154c57d0b56 0x195445043ff87fe) (w 0x2f1409445b591c2 0xffc2da854905ee 0x177c5738d570c02 0x2b7438582b90b62)))))) (q (q (q (q (q (w 0x2c02885ab0096 0xadc46880c90012 0x247444388f08253 0x11f4230893911da) (w 0x38bc426886d09da 0x235c17b85131c66 0xaa409484d111c2 0xae42ef85ff0416)) (q (w 0x1c2c013802b0b62 0x12c56e8ae7068e 0x355c30082b711a2 0x2c05780510b56) (w 0x2282025c0c90012 0x23442898bc5236a 0x16d6275883e8253 0x22a4475824d0952))) (q (q (w 0x356c0ca85df0252 0x420c1ff914511c2 0x135c86c84cd06b6 0x2bc064804b09c2) (w 0xadc46885ab00a2 0x1462668da68097 0xd6c841802511b2 0xadc2d5804b04fe)) (q (w 0xadc13f88d8815f 0x12c057800f0672 0x1b0a057c5ab22b6 0x27740b382e50e8a) (w 0x302c064c64b10aa 0x30ac094c2a9110e 0x37b42ef8029004a 0x255c6ab86011ab6)))) (q (q (q (w 0x16ac02582b9056e 0x177c12f812882cf 0x9c01585b1181a 0x19e423981670e16) (w 0x106c25e89570d0a 0x6e415983d3221e 0x355c30085d1214e 0x29ac15b82b90096)) (q (w 0x35dc064402b8b56 0x32634b8685147e 0x207c4288d770c95 0x154446a84310b0e) (w 0x2c9c15680c91c1a 0x21a42ef85f707b2 0xac1c58b1f03da 0x12c2d58d570c02))) (q (q (w 0x2472015c2b70572 0x3268b6916b2316 0x30342fc820d19e9 0xac094c9cf0426) (w 0x16ac05782b90192 0xae15b804b04fe 0x23ca057c5ab0251 0x234415c8923238e)) (q (w 0xacc88740c9856e 0x1334164862b0253 0x24bc057894f0192 0x9fc01589391162) (w 0x12c2d58d57056e 0xae46982bb11a6 0x2be15c848f1239 0x3a064c2b91845))))) (q (q (q (q (w 0x1abc35b81cf199a 0x2bec31781ed10d2 0x130c5a88a6b08d6 0x59e2d582b70572) (w 0x9fc45580af1271 0x59a057c2b70096 0xaec06480af2132 0x16ac6ab82b70056)) (q (w 0x4712015c8d30096 0x12c01586fb0572 0x2fb2015c8d3056e 0x12e15b82b91cd6) (w 0x1c2c13984731b0d 0x426a057c5ab14d6 0x246a064cbf910a2 0x23ac497888f0e1a))) (q (q (w 0x2f9c56a8bbe82cf 0xf4c004913e832b 0x37b456e82110332 0x21b20e7c5ab1ab6) (w 0x93469c85dd094a 0x3cfc3368f1e841b 0x177417b824d041a 0x1a2c4e8420d91a2)) (q (w 0x253c80482f704e7 0x9ca154c8d1125e 0x249c19cc2f701c6 0x2344470820d1236) (w 0x123e3458b64841b 0xaa410688b5049a 0x41cc012805111c2 0x37b40c082110332)))) (q (q (q (w 0xaec4688d5b0bbe 0xce447b420d856e 0x238410688a111d6 0x6042ef88d10576) (w 0x356c108819920e6 0x2f2106cded056e 0x224a05ec6fd0992 0x38c2ee80a700ce)) (q (w 0x22b4495891f1516 0x8dc05e88ef1282 0x2c240f990dd16a6 0x17dc1ec869708e2) (w 0xa446882bb0b56 0x664012805120e6 0x37b415b8d5b0422 0xad2033c38b06ce))) (q (q (w 0xccc06586810966 0x83436484eb107e 0x37b410885ab00ce 0xacc25d40679ab6) (w 0x174410986870db6 0x37ca065c5ab0b9a 0x247c44980e30bba 0x23bc4a088ad1256)) (q (w 0x107405381290992 0x30ac06590a71a52 0x19c2e885cd0372 0x664839802500a2) (w 0x37b40c080290422 0xadc46885ab1ab6 0x7b40b840518576 0xf647578b27163e))))))))) (q (q (q (q (q (q (q (q (w 0xacc553838b0966 0xadc2d58687055a 0x32e26488da80cf 0xd8406580672021) (w 0x19e02885ab1616 0x4a6593877b0e05 0x15e2106c36107b1 0x21a40f786a10dfa)) (q (w 0x348423983f30d06 0x2994106800f06ca 0x29ac34382ab0252 0x328c0338051056e) (w 0x17341c58d370b9e 0x6d451641298b56 0x247c126806b0bba 0x13244778941115a))) (q (q (w 0x17340cd83670252 0xaec2d58ca30b9e 0x1752094c051068e 0x121417b84630c2e) (w 0x275c5238a350902 0x23bc2ee80e30fa2 0x66c11341b59282 0x6d41d583670ba2)) (q (w 0x1ac2ee84a5109e 0x24ac48f824d01c6 0x130c4778941115a 0x6d62d584c9099a) (w 0x7b462786d7163d 0x16ac2d88869015e 0x2c7a057c687056e 0x36f40b890a703da)))) (q (q (q (w 0x2bc1f988db0dfa 0x18040da8687221e 0x1441a380670252 0xadc46885ab0576) (w 0x37c2028c8d30056 0x315c5b287af0cda 0x22e2033c2f7049a 0x2322057c8eb16ee)) (q (w 0x2bc033892f16ee 0x5ec44f88d10faa 0x2c83781c10152 0x96c341845f08ee) (w 0x35a415583d7083a 0x33fc3178d2922ce 0x7b40f7820b163e 0x1bf44708de902e2))) (q (q (w 0x1a1c15b82bb0b56 0x9fc38140678bbe 0xfcc03340af926a 0x286c17b828880cf) (w 0x23443ea813b0e96 0x2a40bd889f0253 0x41bc1e381c100aa 0x35a41e9841d04b6)) (q (w 0x33fc3178d2922ce 0xc40f681ef163e 0x16c443482d50302 0x1bf4470806721ea) (w 0xaec34385ab015e 0x19b469c4067856e 0x16c414185df0153 0x28e40c08bc110e2))))) (q (q (q (q (w 0x118424087a30fee 0x19a057c2f701c6 0x73a033c6870b92 0xfbc23b83c90b6a) (w 0x16ac56e84f907aa 0x8440cc80250016 0x6d66f682b71ab6 0x70613f86fd1269)) (q (w 0xd5c44f80af11ad 0x84e1a388d10b56 0x96c23b800b20dd 0x5c40f786a10d06) (w 0x84c1c983d307ae 0x6f415588e111b2 0x19c2e785cd1a6e 0xaec34381c1036a))) (q (q (w 0x1e3a033c2b70b56 0x2c0f784770d42 0xf4c1eb836502e2 0x135426e8f2f039e) (w 0x173c0de85cd056e 0x2e1c6c341b58b56 0x19c0da88da837b 0x84e20b8f2e836b)) (q (w 0x459c23b82ab1b0d 0x5c483781ef0016 0x429c0dc83d307ae 0x135415b85ab0ba2) (w 0xfcc0b8423789ba 0x8dc58f81ed10d2 0xadc2d584dd039e 0x21a42ef8b64839f)))) (q (q (q (w 0x23442d58b1f03da 0x1a2c4a088ef049a 0x1a0a11bc8e1128a 0x2bc8b3892b0912) (w 0x2b740b8834703de 0x429c0dc82ab07a6 0x73c45682370ba2 0x238403385ab036a)) (q (w 0x28a0dac2b711a2 0x34004906f07aa 0x16ac69b89c10426 0x4662051c4dd09aa) (w 0x5ec44741b98ad2 0x4ec3ee80e30faa 0x75c3bb87510f06 0x73e468806b0bba))) (q (q (w 0x23440e780af1235 0x402417b91ae839f 0x23aa109c8d1125e 0x2be46881cf015e) (w 0x1774126885d18ad 0x2bc4df88a10206 0xfac0c085a10426 0x16bc2d8834707e2)) (q (w 0x13543748b1d0bf6 0x2272057c6f709ba 0x4a2081c8d70f42 0x16c40c08103032a) (w 0x384c052816f07e6 0x11dc00590670182 0x163c341809d09fa 0x2bc2c6858b0dbe)))))) (q (q (q (q (q (w 0xabc0dc83d904c2 0x17446b4819b0556 0x135426e86f70146 0x270469b84eb11b6) (w 0x14403385ab036a 0xadc468802b11c2 0x43141d5409d91a6 0x3d3c3b887d11f4e)) (q (w 0x24e447685dd00d6 0x14404e88d88147 0x24d204ec8d30576 0x552057c8d70142) (w 0x2c0b986970d32 0xbc1b2853f1cee 0xb9417a8d9b1186 0x24a41a391590146))) (q (q (w 0x60465940a3923a 0x1ac2ee80a31bda 0x1374494891d01c6 0x22ac49a824d09aa) (w 0x9fc0e0893911da 0x144033809d0576 0x234c01582b711a2 0x3074751804a80a3)) (q (w 0x1bec2f58ec71402 0x236a025c2b70b56 0x3ec4139406789aa 0x234417b88e311ae) (w 0x28e34f8648813b 0x60446d84df0139 0xadc6ad8ded0bbe 0x12c47085ab1ce2)))) (q (q (q (w 0x4284856409d80ce 0x194c89941038b62 0x1c0426485910b32 0xf6415780a28253) (w 0x40fc18c841b0ba2 0x16ac12985a12266 0x2352051c009056e 0x28d43a5813b17ce)) (q (w 0x5ec46b889f01c6 0x55646882e50632 0x186c332823916c9 0x2344344869f041a) (w 0x3cbc553416f856e 0xb8c23b82af07ae 0x28c0aa816f1b0e 0x456426f83470096))) (q (q (w 0x2c138802f0bbe 0x4a42f683650012 0x40c2f781f32256 0x137465e82b70e02) (w 0x361a051c5ab0992 0x5b2094c69f09e6 0x11dc2a78b0905ae 0x44ac05185930252)) (q (w 0xbc1b282710016 0x40c2f785ed03e6 0x1374264870122b2 0x12c2d58cbd056e) (w 0x19c02588e111b6 0x372446d402f813a 0xac4698051005e 0xd0a015c8d30572))))) (q (q (q (q (w 0x339c4c7402f984e 0x1463a98ba48097 0x1f4a04ecde5001d 0x11442d240a39d3a) (w 0x12ec33e804e8207 0x5561c5856b15d6 0xa0a0b6c2fb0f09 0x28446140a98152)) (q (w 0x1514675416f9182 0x2ef46968a4a832b 0x10c4035914b021e 0x6e628d90e0836b) (w 0x706738861917bd 0x257a0e7c41f1441 0x4da109ce1d1466 0x25cc3a88f0b1e4e))) (q (q (w 0x1e4c28e850b12f2 0x38c4b78b070f16 0x238417b84610232 0x9ac75e42378142) (w 0x43046c28405093e 0x1d4c4b98b951f32 0x413424087f70fda 0x94e08c84610b72)) (q (w 0x11c1e386571a51 0xa5c5538d0b0466 0x45fa023c5ab0056 0x384069909d073a) (w 0x26ac23e8c931b02 0xdbc05088e108c2 0x2d043a5898113ae 0x96e3a887b50e9e)))) (q (q (q (w 0x9ae0508e6111c1 0x262a138c3651c21 0x2c7c3178d0b07a6 0x1bec44442738b56) (w 0x126c08482c284ff 0x214c03942a99e06 0x154c6384073828e 0xaae2b38a64828f)) (q (w 0xab623584c30925 0x15a157c2fd22c9 0xd140fb87851ef2 0x1d444ee87ad0502) (w 0x1e643cf89791436 0x15e17b80df01a2 0x1e1469c8e270d51 0x155c4c089732192))) (q (q (w 0x25ac3a5874903ee 0x10409c8beb0e46 0x15c1518ecf0072 0xbdc52d83250642) (w 0x37c06882630232 0x16e401581c311c2 0xe6097827901da 0x4bc13c80ed11c1)) (q (w 0x15e17b8d888083 0x4d43a58a1b0082 0xe601581190072 0x3de43c28325034d) (w 0x26043da8c908083 0x7de17d874b0ea2 0x40e44ee83210081 0x460a159c7b513d6))))))) (q (q (q (q (q (q (w 0x463c76c42b58642 0x69c04f833f18c2 0x4e479380130566 0x25cc4128bb30ea6) (w 0x46415a80411032 0xc945148ff4834f 0x4e40098f27034e 0x20645d9875312e6)) (q (w 0x46415a8041104a 0x69e01c90708027 0x129a159c25107f5 0x29c215bc11d06de) (w 0x443216bc1951826 0x2a14433819b135a 0x57218cc68b166a 0x13fc5ad4333864e))) (q (q (w 0x48219cc51305ee 0xbcc84a4121807a 0x1b4c5688df486c3 0x12d425c8551021e) (w 0x48414f439d864e 0x36c2090c2630542 0xb662b88b2705b2 0xeae34c82751b0d)) (q (w 0xfae440914108f9 0xd941d58bb90591 0xfbe0c6800b08e6 0x1e645d989d707d5) (w 0x164489943eb9642 0x16ac0158297237e 0x2c7c02343fb8d0e 0x16ac01582971fca)))) (q (q (q (w 0x7a45d044518d0e 0x44b415241e99576 0x18bc7f242a18542 0xc9c471448983da) (w 0x137c6de44a98056 0x227c25488db0973 0x71613181c48953 0x139c1f4840903d1)) (q (w 0x2cd43538dbb0d9e 0x1a2c0e288731102 0x36f447141e985ee 0xac2dc81e9097b) (w 0x236c70188e109be 0x422c467889f0952 0x13ae85e8d2089cf 0x139e44f84e70129))) (q (q (w 0x2c8430481a11c85 0x25e450d8dbb1f52 0x1ebc43988810162 0x41640e28eb70f5a) (w 0x574131868b049a 0x5e40ba40b185ee 0x16ac34385b102b6 0x34e435485df0a06)) (q (w 0x234417b868b09be 0x418a0bac8e1057e 0x37d459082812056 0x219c5d98bc1135a) (w 0x334058817510e6 0x234413182f702ba 0xac2dc868b057e 0x236c70188e109ce))))) (q (q (q (q (w 0x2c6845889f0952 0x169473e85692035 0x2c425e41758b3e 0x2c644f88db09be) (w 0x362c07a91a1001d 0x1fa254c46b19d6 0x9da03fc5ab057e 0x49469044e783de)) (q (w 0x17ec87a44eb89d6 0x50a056d103015a 0x7bc13b8e7b07aa 0x146c77d8b2889e7) (w 0x13fe455846b0a06 0xa5c4e0862904e5 0xa5c52b42738056 0x135c7ea454f8056))) (q (q (w 0x82e10590f48b17 0x37a22c6c32703d1 0x1a1c15f82d50ca2 0x39ea16ac5ab09c2) (w 0x194438191b309ce 0x16c41b282bf06be 0x422c01582971bda 0x2c46b585ab0afa)) (q (w 0x26b46ec435f801a 0xbdc14088e30f16 0x23441388e7b04c6 0xa5c0f7819304ee) (w 0x35ac2d5908b0056 0x9c60c0800d0162 0xd7c13882bf0331 0x3aba138c6a32116)))) (q (q (q (w 0x37b21afc62715ea 0x2f4c60c4145828a 0xa5c7348d3689cf 0x31f482a458f8056) (w 0x16461318bb3038a 0x2a9c68681771869 0x13842d58bd30712 0x1edc64783448b33)) (q (w 0x237c62b88ce8b3f 0x16c40c0879b0f5e 0x167c4398e2f0bbe 0xed44f080a70a06) (w 0x342c0078df90762 0xd6c0b8820b0b32 0x1b5c17b807f06aa 0x1f5c46889c10db6))) (q (q (w 0x1a1c16a82bf0e06 0x422c015829709c2 0x16ac44f86a30afa 0x43ca03fc0b11ad6) (w 0x177c3d785b11436 0x221c605864b068a 0x5c62cf885711be 0x235c23090a3116d)) (q (w 0xbdc0b880ad02ee 0x422c01588d10286 0x9841ea8d6b0c02 0x2c42be83d31516) (w 0x2f4c13882bf0b56 0xa5c03f8e690012 0x16ac44f908b0056 0x233a03fc0b11ad6)))))) (q (q (q (q (q (w 0x2cbc056c8d103d2 0x18cc73888e3064e 0xac2dc85ab00fe 0x238a03fc8d92116) (w 0xac18f832722f2 0x23c446a41438162 0x35ac52b88510c02 0xa5c17b8c570f66)) (q (w 0x93403f80b10056 0x237c04a908b119e 0x13fc4544171913e 0xafc056420b8a26) (w 0x18cc015908b0b72 0x1df2056c1710286 0x22a441e8f291986 0xf6c0628415068e))) (q (q (w 0x21fc1ec89d713ba 0x1b3c1368b8510f2 0x1874453820b03e6 0x295c4688d530c02) (w 0x7a42d58d6b21ce 0x16e434580ad1142 0x2c4015908b052e 0x50c319807f093a)) (q (w 0x469c471407f82e2 0x8aa03fc17100fe 0x2264465808f02ee 0x2eec8588da300aa) (w 0x213c1b38bc1158e 0x1934685893110ae 0x934131800909f2 0x234427584310bba)))) (q (q (q (w 0x249454590ab17b2 0xafc4e786010db6 0x35ac52b89c10d0e 0xa5c2688d270b56) (w 0x2c42be908b0056 0x273c470408f80fe 0x3f9a062c07f015b 0x1bbc15f89571206)) (q (w 0x163c47080090d2a 0x16ac06284e109b6 0x23e047807f2116 0x316136812907b1) (w 0xc3c80b81f30af6 0x1bbc31382c31caa 0x16ac6b589c10d2a 0xac14b808f1166))) (q (q (w 0x23e03f80b12116 0x1b3c33690c3053d 0x215c4258bb3135a 0x105c19385dd1dba) (w 0x23c47180b1049a 0x233c46a86010056 0x83c6064143a116 0x8e461480a71d92)) (q (w 0x186c0a188de82e3 0x46ea0a1c0b11ad6 0x7a62d582bf1d8e 0x82e4348e2d2165) (w 0x17dc6ad83f1057e 0x1fc84588e107b2 0x16ac0a1889f011e 0x1c0a0a1c0b11ad6))))) (q (q (q (q (w 0x105c1ec8af7200e 0x16ac6b58687008e 0x1384058857d2116 0x50e44f808f0286) (w 0x2902107c46d1551 0x1a5c8c4857d0aee 0x7a435b802b052e 0x83c470868707ae)) (q (w 0x1fc0a185ab057e 0x422c44f84e1011e 0x5ba115c0b11ad6 0x60401481731c56) (w 0x11d40079083005a 0x1ae48c486b70456 0x83c470869703d2 0xafc1c488d104c6))) (q (q (w 0xa5c2708687008e 0xac193807f2116 0xf5c44f808f11c6 0x2c46b585ab0286) (w 0x7c413b8d868053 0x1a5c4ab862f08da 0xf5c01582971d8e 0xafc47085ab07aa)) (q (w 0x35ac44f808f00fe 0x45d4004800d0162 0x50c1eb85ab0052 0x5be01582972116) (w 0x247449c90511121 0x332c1a185590f62 0xd9c0268ec902e2 0x17ac8538e2508b6)))) (q (q (q (w 0xd944ab8d5b1caa 0x5bc26d88e122da 0xa48ba8f070012 0x1fc845857d052e) (w 0xac04788e3064e 0x50c1ea83d7113e 0x2c46b586010b56 0x12a460382768053)) (q (w 0x2c9c31786b703e2 0xf5c0478ec703d2 0x35ac2d5814307aa 0xac14b8a570162) (w 0x134434382bf2116 0xd92026c89f0052 0x356c018870b017e 0x13438186510b62))) (q (q (w 0x295c23886872292 0x16ac6b5802909a2 0x23c44f814307aa 0x15f4845802b052e) (w 0x1bbc71e40298162 0x1fe15e854e809b 0x3c34b826f0921 0x2bdc38d862907b2)) (q (w 0x16ac6b590d508a2 0x2bc4e78ec7057a 0x23e34386fd00fe 0x11f46c28e751909) (w 0x1d4c4eb8973104a 0x1184289874b0e92 0x11f45368c848163 0x1fec4b989d71032)))))))) (q (q (q (q (q (q (w 0x2c409c80551836 0x11843ef80e101a6 0x4641cc85b90a26 0x3c2a058c0290056) (w 0x11a43d6851712e6 0x178c38b8c5721be 0xad40208f7905f6 0x16402f81191afa)) (q (w 0x7240e58ea48287 0x21443c6813501e2 0x2ecc3a9877912e6 0x209440c881f0f6e) (w 0x17c02c80650286 0x102078c24d0232 0x1d4c17d8041904a 0xad4078813909ee))) (q (q (w 0x2c4475892f01e3 0x4648c088e31a4e 0xaf4014802b0b72 0xb8a058c8d10732) (w 0xd540f98ded0522 0x13f406083d9052a 0x189c36b86dd134e 0x30613785ab1d5e)) (q (w 0x465c803861d22b9 0x9bc20b80c10e06 0xac14b800f1a16 0x3fd2060c5ab21aa) (w 0x1edc1a18a37213a 0x3214126830d104a 0x464c20f83471272 0x1c6c2738047078a)))) (q (q (q (w 0x30401a838917a6 0x23b428985ab1ad6 0xa5c2be80b11252 0x1a1c15e80290056) (w 0x2c6468808f11c2 0x235a023c047187d 0x9341b3832707f2 0xaf4014802b008e)) (q (w 0x1a1c47188d911c2 0x233c46f88d1011e 0xa62060c8d1057a 0x1d245d98143a182) (w 0x2a0440187ad10ce 0x118419381191b0a 0x5bc1b3804682df 0x304380892b11de))) (q (q (w 0x238434382bd11c6 0x234405888d9011e 0x2c42e4802b0052 0x1fe468807f0d0e) (w 0x23e1938c8f0639 0x12c2058c2fd1981 0xf12060c46f0cfa 0xa2a0b8c38917a6)) (q (w 0x72647088c505fa 0x19f424581710181 0xd5c50384968183 0x2c12060c0c10712) (w 0x400c47a4171864e 0x7a665d83448397 0x7a60f48f1511e5 0x1172107cc7b162d))))) (q (q (q (q (w 0xefc1e283ed00ea 0x1a1c377858a80eb 0x30434382bd008e 0xaa2023c8d100fe) (w 0x364c2e640c186b2 0x125424d867d08da 0x3045a78987226e 0xa5c03f80471f36)) (q (w 0x11e46882bd0056 0x3e6c007810914c1 0x23cc00988f480ff 0x4604492401391da) (w 0x46463d87491906 0x1abc32887028183 0xa4c7578d870b62 0x16ac3438495051e))) (q (q (w 0x186c53289da8213 0x1a0424685ac8457 0x126c1498dec84e3 0xc2413886c48533) (w 0xa5473d81f30e06 0x8ac14c848d06ba 0x42433c868108da 0x16ac61f8aa70376)) (q (w 0xa620ddc07f0d0e 0x6ec1c7846d14ca 0x4242e7427180fe 0x6ec02982710b56) (w 0xa4c8d8407f80fe 0x33fc23681ed092a 0x12c41c7805314ca 0xa646e48f9b0b56)))) (q (q (q (w 0x6f48d840539b52 0x42624a8293051e 0x2c634580b11185 0x26c0588119011d) (w 0x23e618808e8137 0x97c04d81bb82f6 0x424340848d052a 0x104c300819b0b3a)) (q (w 0x2a9c6e383d71db6 0x238c02990a7187e 0x2f4c6d48dbd11c2 0x12c414c835d17f6) (w 0x3e6c014802b0b56 0x234403f8dc9057a 0x361c0f88d1e80a7 0x3c734826f1fca))) (q (q (w 0x1fe2d5802b052e 0xa4015825f0135 0x16ac784860117a6 0x854052808e8137) (w 0x66c04d81930b62 0x3c245e98cff083a 0x2994575807f1db6 0x16ac27c8add0916)) (q (w 0x1bdc2ca859711c6 0x372415e80290056 0x238429c85350a52 0x82404b407f8a6e) (w 0x1d2204dc0ab014a 0x225c08c8dd31502 0x1a1a052c9231272 0x267c3a4407f80fe)))))) (q (q (q (q (q (w 0x9bc7578d368213 0x45243bf800f0e06 0xac14b846b15f6 0x60451141bd857a) (w 0x4641578b5711c2 0x177412681bd126a 0x250446285c700d6 0xac014807f123e)) (q (w 0x361a0dec6870b56 0x356c2d8848b051a 0x8262d586b10d6e 0x39ec23683f71fa5) (w 0x16ac0c9828d06be 0x15240dc88be842b 0x4e20dcc0292316 0x1ac17e81190e2a))) (q (q (w 0x248c4a688c91272 0x177c014802b0372 0x16ac28182150b62 0x361a0dccd6b0412) (w 0x3714235800f04de 0x35ac36d86d70372 0x1c0c88e82bd037a 0x1a1c10484f900fe)) (q (w 0x4a20dcc2bd119e 0x35647e981f3051a 0x465c2d5861d0ca2 0x4a46b581c88253) (w 0x238c88e85030056 0x6e476386870dea 0x2344023805300fe 0x11bc68f8d868373)))) (q (q (q (w 0x3f9400781f104de 0x171c1ec861b1e12 0xa4015829711de 0x186c09441bd8b56) (w 0x1a1c37a81bd1ad6 0x2992094c07f057a 0x1a1c56e87031382 0x4640b841bd8b56)) (q (w 0x150c09481bc82e3 0x1fc0dc85450a62 0x14e02388d100a6 0x3cf2020d0890081) (w 0x21c41e88f3f0316 0x1fdc51c842b0ef2 0x1d947e7847d02b2 0x34c813909d171e))) (q (q (w 0x27ba03fc06b01c2 0xda41b7807f1486 0x1fe230806b1b9e 0x41ba081c17b0205) (w 0x4a62d591c30fc2 0x236a0acc513085d 0x464126807f2126 0xac01488e10bba)) (q (w 0x1fe46882bd119e 0xa403f918b1255 0x234415e8053119e 0x1fc8c5893480ff) (w 0x234415e88cf0052 0x1d2412d8d7880ff 0x144c23081191906 0x1fc4a0892f1272))))) (q (q (q (w 0xaf4467802b0052 0x1fe02988e111a2 0xd0c1ed85571e65 0x46e415a8d47061a) (w 0x46423081291afa 0x247448d8513049a 0x238403f891f1246 0x233c01582970052)) (q (w 0x234415e804700a6 0x2474116891a80ff 0xa48c589388317 0x2848c5892e8373) (w 0x273c471818b0372 0xac014807f015e 0xaf40238053119e 0x14c46b407f91a2))) (w 0x180443d8fa8815f 0xac14b91c3094a 0x1774470868b0052 0x18b849a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,93702598165064096694992915),(3,220453289377796),(9,343044507037031152513113393245623702200341),(14,841827035328706507723680350280),(16,128450877253388956818538501),(20,1892376),(21,1892406),(23,279249566853939220),(25,59243416400319521383055493),(28,8523156923722991312921),(32,20771479586611188047028014419789815833),(33,125730867955240634914242567),(35,127008090169396),(37,96718751551125146785382453),(38,140204712902876),(39,8523413684433464918167),(40,238054401056788),(41,127008090267700),(43,1387177408398270484),(51,14564368480),(57,534838459797035636284502196369),(58,4868332968815122207110636991185031),(63,8855477610054306938932),(69,15089778950056423038980),(71,594275902587086511547856764953),(72,127006949040225),(73,71334740861516989099909265),(74,1253428),(77,515044717463179285298995593348),(78,8117540287060240285828),(79,37782510923154717495468049),(80,16979255381),(81,983027764680769056538171252761),(82,4868308203664819191971329553653785),(84,114859316620748507757060116),(86,17114529916),(87,127008089210932),(88,64683287305559537762353207),(89,38388006895679902000422967),(91,12544200348019135275027),(92,224857711657009),(93,14564368408),(94,139103322202327),(95,69823546729544850930294916),(96,5111739208869347683144887982956569),(97,8338856175002692501651),(98,8523391170834851127477),(99,100067639189659),(100,128456891238776492731473928),(101,14564384864),(108,1823973793681547270),(115,8486204891529061244949),(118,76473081297118850762317849),(119,25388475337673277540712452),(120,11510719344380348117619965714004093472674624512022),(121,1441214007326769169),(123,99516339626118),(129,77379554481080115515334801),(130,117108525670534),(132,1265581320588156950),(134,66196658576715274691739783),(143,255041944849045820856086970372),(144,767548819398283230912360677397),(148,5111761501162440173450326042919080),(149,8191327264457543311495),(150,549710364954037452123342520454),(158,3579060210201847570461),(160,1253430),(161,517282373127898123041270041575401636175894),(162,127008761290916),(163,1540284404982276118),(165,1270067325613342747),(167,66497856896835771314626700),(168,631415919036265033522105000068),(169,68312352561535117703020680),(170,69823768090473735042547880),(172,37783101264013718066749465),(173,1157563653169553504),(174,314474553079592963810383011860),(178,116551789518869),(179,594275299304876420691143589956),(180,62870636581021727692275848),(182,1842040971165384750),(183,314474552120465860266473889817),(184,4685909894469454848025),(186,77380661308244735986761873),(197,343044507381946039508066623071896690303017),(198,139103724478633),(199,11342749748),(202,1139528917520195732),(211,1040424429165404185),(214,128452537793670347789828144),(216,1148557008100081846),(218,4381532852078428487447195391696921),(220,72544072536463456638410793),(221,39881403945597415452084898720764968985),(224,1153061708514517182),(226,15975159623998408925225),(229,1134999475543580712),(230,419274400750584712110366110221920976912390),(231,7711175923657333063702),(234,10920981455021548027940),(239,34155954870293305093595158),(240,127007083274377),(243,42706561118663945064181780216429183112),(244,122113314778240994331017271),(245,4648863265240792809516),(251,154489773064237),(254,29319919473868719998050324),(257,111225344837124888237309997),(258,9445877012551230136485),(259,12819341489),(261,5152358509229428293213060771250344),(262,119860593467525),(263,69820151992639304294129689),(265,572025878461530165),(272,13577312602188096593959),(274,13208337187766832455727),(275,34154847844943360432480276),(276,8377363106487111451337596602859560),(277,8892407130847169912967),(278,4685909891720541560857),(279,26296424243129542303227924),(283,30830818516487423853502489),(285,175930383654953),(287,277325772619590373231991144497),(291,127007083274386),(297,38386042418287130273573641274953768980),(299,132503634845841),(300,3468379729264097042452),(304,15503827085),(309,1531277205459083284),(313,5132043913184570672403687035797672),(317,9408979020802975932597),(319,9335137995815051133096),(323,37782326446705681499455508),(325,572025878327296055),(333,1148557009174143191),(334,1072087508416986776079123554312),(336,93694038664121072536961028),(339,31133049903827740552192025),(341,8302039254097997709509),(342,120960709206212),(345,4169401061504629309457),(346,68723436609558),(347,12617996332615961337863),(355,1396149423549374486),(356,127008023060646),(359,155039394127890),(360,71946229990064425484256049839284043780),(363,9335025397028340605062),(364,9408979012557108601019),(366,34155733486834873408847880),(367,7674552683927042113669),(368,124258908332187),(372,222105442828317),(376,1711436584052023325),(380,175924880678941),(386,37478951172067865758367772),(387,103915996954781),(389,1819630178901934133),(390,68727060791341),(391,139100905971886),(394,34155733401252737667211269),(395,139644487065687),(396,571996607144689908808975573042),(397,6715430092779323318406),(398,279253416688271382),(408,314474553079800153585719427120),(409,38388006967722650617946132),(411,17047216310),(412,1878069770600489013),(413,38387564205347329960124464),(416,38387564200847577482494000),(432,314470926228473253214082777141),(445,8855256880339204448310),(446,54504960150234700186573878032471719961),(447,1085485721992159433),(448,1085494518957596873),(454,8191327264457945718919),(462,534855084482612858585163948085),(463,1261048029516038161),(469,1139537713412137107),(471,99135754491495030840434713),(475,17181712585),(477,9371959420870940672028),(478,633902377990588220569183223964),(481,7859249837935705792647),(488,224306412503116),(498,4132561604457372418052),(499,129660688737417497971761177),(501,314470018833109745044652728358),(503,626467483277539990913313742995),(506,76776087835077566113988807),(509,77380144857963515193508000),(511,76171182027723709994508341),(513,108211847831768195333365839),(515,279807698175818439868155240473),(517,968384434159108228),(518,4685981958111276752969),(524,126457260597391),(540,812186592599899355134134648836),(541,1013428127953821748),(546,123709689569425),(547,8892339564757392293904),(554,8302007721202883371144),(580,628946084029563746230748946600),(583,572025879400980528),(591,767592648161374726387134816306),(599,15790975927630359339028),(600,1017930625921990790),(604,17114603673),(606,15101263998),(610,1139528917520195737),(613,9445746396616157946009),(615,64987179116064012466552977),(627,8523413694330814668935),(628,1531276106215890964),(630,3449173),(631,77077913344508114605678737),(633,2843670361141473598001469304208348198567297156),(634,3579082725447514112020),(636,9298240004068273201285),(637,563003285104361501),(646,34156250045217882449068076),(658,11363757328498919055401),(663,1139531116745236676),(672,15385147559110341468186),(688,3542202753600629358668),(690,4649007398023202455628),(698,1261055727171215367),(701,140204712763580),(710,38388006963242140734758953),(712,8782498778083925624519510183788548),(721,633902377437149884406499500192),(724,27112816739),(741,4685896367176086364180),(745,71939609054679745840750600),(755,1010273924621924162409415147564),(756,4575283472122610548780),(778,13503584177088541483054),(790,77380661434356521609183406),(798,176478126571600),(801,38387564232378824537129022),(813,26297272838395678129823769),(816,76775681912113108325081253),(826,1153054009718055057),(831,89462466222551896017911816),(841,1720444884026351671),(846,175925887311889),(858,4685743240939995267092),(869,26297162171439285639913479),(872,1010274529158620955365293539404),(874,1139534415213011077),(876,1157563659545469103),(881,68725181423645),(898,11437445226701668032534),(899,213856219611140),(900,216055242866692),(902,4169450589554852831249),(903,1139532216055480524),(904,124824616366432827151122451),(905,222652312633348),(907,224851335888900),(908,2793753),(910,92363875885065),(911,1751934893556162604),(912,12987016795678822875185),(915,8707881132868618485957),(916,216057927548972),(919,3318025),(920,3350793),(921,3318029),(922,569517707998579934010404946054),(924,213861052039244),(925,216060075294796),(926,1540282755446136851),(927,1085491220154228896),(928,7261830578286269596025549368918039),(929,2629943),(931,3318039),(934,270242367599198228),(936,3514649),(937,3547417),(938,34156139369251541321482288),(940,3318043),(941,3416349),(942,3514653),(943,3547421),(945,3252517),(948,3252519),(950,3350823),(953,2892073),(954,972895731307806868),(956,3547433),(957,1013430327178879126),(958,222657145061452),(959,139103053717710),(960,1441220602986995729),(962,224854020571180),(963,33852062992223840661471248),(964,8892344075504718643407),(966,175930249445405),(970,940931148534558578333876600892),(971,14905541230838709461045),(973,15385147558008749203492),(977,25692699239116721896062996),(978,1585336894333083677),(980,127008022798471),(981,940899719710343969995888762940),(987,3547457),(988,3252549),(990,3219781),(991,7969952822025367265413),(992,1013428673615740952),(993,3318085),(996,1139543211977023664),(997,77682376308355324911845512),(1002,954862087518232597),(1003,141304156881049),(1005,4685909891718528278550),(1007,3394583760612538630164),(1009,1819630179841384489),(1010,47834460495901),(1011,138548934582325),(1012,1148557009375387855),(1013,9371905340287721914396),(1015,69823731201487537983512728),(1016,26297272838396777641328665),(1018,762589200042650530362150666244),(1020,9408979020801432281245),(1022,3449175),(1024,4132561602807366795308),(1026,762589200042650530363560067078),(1027,1085491219550249096),(1028,11843372695856515293204),(1030,1387155418165714973),(1031,1783487578738401321),(1033,4649011904371877331020),(1035,562996686222655517),(1040,89464347903039054343880729),(1041,38388006895679900456771609),(1043,1148541615004664012),(1044,9445881522747390509238),(1045,119998505593084561550655492),(1046,3383655),(1048,314473646274736963220564008998),(1049,3481959),(1052,1153060607526084765),(1058,54407417829821393318674473),(1060,1711436584253612092),(1064,3481969),(1068,11400551742402673942569),(1069,270245118056202276),(1071,3136320334185749331972),(1073,99136086640987943144554504),(1074,3394583752915957235732),(1076,1062973768954380456),(1077,3394583752915957219336),(1082,1261037034399662085),(1083,3579051193653321211912),(1092,77380587593332082232328360),(1094,900799093062967305),(1105,4612077878327770497053),(1117,968389374981496855),(1138,767611684168060962188527058950),(1139,2576106206328213556594696803000340),(1144,111225344864155832655675433),(1148,2213848007114865426452),(1149,841827035144207538489986850822),(1150,22065036237469306539098121),(1151,623994323245169848737755209778),(1152,98967322034231),(1154,1013430327178879111),(1155,436899197473169428),(1156,17181614152),(1193,12618036868861838114889),(1194,12618036870511105556559),(1195,626465972009548977187404972164),(1196,562984041973194790),(1197,631418941461512557183219908808),(1198,29319919527911915526496276),(1199,1720444885033271358),(1200,1540282755446382614),(1201,114860497212371975625351241),(1202,1139534415614607388),(1203,110511187443849),(1204,3468379737509561810964),(1205,3468379737509561810952),(1206,11363577188362316300313),(1207,11363577188362450542617),(1208,9408812373322977894598),(1209,3383639),(1210,29058646064),(1211,1481735960290443286),(1212,3383607),(1213,2547993),(1214,2287643992258225815572),(1215,3136225745947647483926),(1216,3416445),(1218,1589839394113216572),(1220,1139543212849496240),(1222,990909030104375449),(1223,1819630179841876021),(1224,1261055728110739476),(1225,103669226418631032005124134),(1226,1153061708313116883),(1227,1153060609606951132),(1228,1139543212379775073),(1229,255041945365640239257001074710),(1230,423386195406520339),(1231,1860056471401062422),(1232,4686035996358532849689),(1233,1540282755446104086),(1234,959353042293014660),(1236,1148557009375371469),(1238,3383679),(1239,1013428127551529110),(1240,7969952822025367494789),(1241,11363757328498918924313),(1242,1387154318519672857),(1243,140204713017564),(1244,1067469668241768532),(1245,4685981931720245878804),(1246,119302649348120),(1248,17114652879),(1249,1013431976379195542),(1250,140204713058492),(1251,140204712886460),(1252,3468379733113528778777),(1253,3137889),(1254,210562987049040),(1255,17114833112),(1257,257522661221276443965124845590),(1258,51509349549918677013035279974718914564),(1259,3416405),(1260,6896328775943940990410314177626116),(1262,3514721),(1263,436900847075950640),(1265,257522661221262924919569956886),(1266,115465033918161135642271766),(1267,16980385993),(1268,9335025395928628043977),(1270,4685936917164583174191),(1271,84628017435285879810891796),(1272,127007888580741),(1273,2693494877130267500564),(1274,1445689568937787430),(1275,571987392601653286),(1276,1013427027905683604),(1277,11363577185613537116185),(1278,314470926191642825358326612016),(1279,2292184663154700393794777030926374),(1281,226505905651792),(1282,3320765255823988736044),(1283,117110136283270),(1284,3800358072196891090951),(1285,1139528367697477686),(1286,140204712829129),(1287,1720444884026638391),(1288,139105066664108),(1289,21476401200),(1290,9335025395928627650708),(1291,121510330744989),(1292,972890232944377992),(1293,3416373),(1294,9445872508950931939516),(1295,77380661434357069687218333),(1296,3579091736498750930966),(1298,810742502202318983),(1299,25692699239112873404039188),(1301,117111478583444),(1303,7969952819276588228755),(1304,1445725306757038142),(1305,3137857),(1306,15384967400829514850324),(1307,3579082728199984545812),(1308,3514709),(1309,88520954478620),(1310,1720444883154198590),(1312,9335052421375286984858),(1314,139103053660317),(1316,222105241501740),(1317,31435023117833409453539336),(1318,307027568001579957941950554140),(1319,34156213156237184156172336),(1320,279803768539683866969412804633),(1321,118207768879236),(1322,85838345315539249942134796),(1323,1040449724912943272),(1324,77380661308242536359862432),(1326,562984041838952484),(1327,37783433305389451108917273),(1329,1391681012522254396),(1330,119861063303365),(1331,14020097521897922011165),(1335,279805582297442758076450619465),(1337,13208364209916567248966),(1338,972894631594893460),(1339,8377269068686498840691419730460694),(1340,1783478785128718412),(1341,6715317487940734992405),(1342,12544348967910376710169),(1343,972891882211803145),(1345,38388006850642804537008153),(1347,14093884496544566927454),(1348,1135039062661013700),(1350,85768417288277),(1351,279245718563242001),(1352,116553870131224),(1353,14351814601070975533060),(1354,314474553079809160784370073648),(1355,15385147558008749203476),(1356,1396185707164614694),(1357,571990141716283430),(1358,209464548884521),(1359,563017030140674077),(1360,14130701413602044952646),(1361,2531625),(1362,3837202016899514548232),(1363,15503769766),(1365,117112150016204),(1367,1400688211777126460),(1368,13023838211936069525533),(1369,999917329071644804),(1370,12581147876616525348872),(1371,27917795388),(1372,9445881502405955821775),(1374,972894631460675720),(1375,38387195238940657773371433),(1376,17114529888),(1377,1724930340168548422),(1378,1013430876733325513),(1379,3449161),(1380,13023869734385554604100),(1381,31435650392705809278091272),(1382,31435650401713008532832264),(1383,1153061709319880926),(1385,38387896201690914952200230),(1387,3320765255821304053764),(1388,2140029502323630850052),(1389,3320792278522472734724),(1390,1135039062660972740),(1391,3449129),(1392,4612235510914550038588),(1393,4612235510914415722556),(1396,1387141674270367780),(1398,178676679950412),(1399,2576175537922622588514282166984740),(1400,1013430327178879174),(1401,279805582112943788293202976836),(1403,139103389196489),(1404,139103389196452),(1405,8523413694331284504783),(1406,9335178533710866424028),(1407,1396149973036736550),(1408,139100905914525),(1409,38387564200843729929707537),(1411,563000536660877337),(1413,118209782145156),(1414,3121495),(1415,3514711),(1416,2810167),(1417,2804229396311381688324),(1418,3320765255824928448516),(1420,42540407589477549259031706479166587036),(1421,3579091739247999860806),(1424,1396185707164639270),(1425,8117346605888185802900),(1426,38387490413869084560539692),(1427,1139534965237276850),(1429,3800421132487614603289),(1430,99136086640987943144570948),(1432,1711436586065436741),(1433,1139534965170151630),(1434,1711437685778513980),(1435,9445872513898264248477),(1436,4612172460519632535612),(1437,100067437764742),(1438,23689936956),(1439,436900847075967036),(1440,3481897),(1441,6715317457704702353462),(1442,37783433354950489835978820),(1443,11363757346091440709657),(1444,34156213174254881468891177),(1445,1540282755446382662),(1446,77380661380312225092722871),(1448,17181630677),(1450,279256165802983444),(1452,1585329197751697481),(1453,4612100396326377136148),(1454,17181630548),(1455,9445872513900143722677),(1457,257515709381291302889053274120),(1458,563017030878797872),(1459,100061396803607),(1460,572025875844210726),(1461,31133234447846165530722324),(1462,9445872497403442348204),(1463,28412966809694825110355993),(1464,215423631761244696245591810068),(1465,13208422760010325221446),(1466,122414069741441198682423302),(1468,34155733401264832295256072),(1469,1711436586065731629),(1470,14020088513050473570349),(1471,17181614281),(1472,180871340654600),(1473,1396149423549374502),(1474,1017933926738911410),(1476,114860497212360430753120276),(1477,1711436584522055740),(1478,1261048031395127301),(1479,218254266122244),(1480,217707194990636),(1481,31131979875570177766735876),(1482,124830114288837714772418585),(1483,228700096462856),(1484,77380144799410672321093833),(1485,4132561606655657492524),(1487,1153060607996166317),(1488,4132561614353581309996),(1489,1139520663330652232),(1491,119860794851527),(1493,1153060609606951100),(1494,1391682107537244198),(1495,1499188),(1496,34155733495824480477560849),(1497,3547447),(1498,8855473099851636269140),(1499,9445881514501657313377),(1500,1040433780048076967),(1504,3547445),(1505,1035945576267300947),(1506,563003285439946777),(1507,8855401035659521876039),(1508,1787959290313760772),(1509,99135717629532080812924953),(1510,217709342736460),(1511,15385147558010427047996),(1512,72541747719780215866728457),(1514,34156213174255431157792848),(1515,34156139369260889183748144),(1516,141304357945456),(1517,141295700902000),(1518,11843318661460032880688),(1520,99139185693982980500168729),(1521,18858098736),(1524,11363577184513824161817),(1526,1139543211104600252),(1527,34155733401264832295149588),(1528,1265559329550417942),(1529,1747420847360221188),(1530,4686036006804967055413),(1531,17531416839961858464342022),(1532,3481929),(1533,1040455773837779079),(1534,3449113),(1535,255041945365640247503338283028),(1536,31133160660864922755940356),(1537,9372026932528314458153),(1538,1860056471401062438),(1540,3579082725447514095624),(1543,1837530776884428881),(1544,16980386005),(1546,2287643984011888607240),(1547,871606505891877943168431743005),(1551,1261038134985170951),(1552,111225861386506744732450857),(1554,2629913),(1556,131951059410985),(1558,108203546837467422681391177),(1559,1153061709319880894),(1560,117651435364375),(1561,130870057134768111030018056),(1563,9335065929974743187604),(1564,132506319429833),(1565,1585388572453380169),(1566,4612068869479248314397),(1567,15973802182),(1568,1720444885033402430),(1569,1135007172124975158),(1570,9445881516150320775340),(1571,1135033560404377661),(1572,1135017067729715261),(1573,93701196901639459355156502),(1574,309519165997544756919897989124),(1576,1261030437598470149),(1577,12618144960200965808201),(1578,1069618581506773910340428619824),(1579,175929444237353),(1580,1080990367828746281),(1581,6896247072203837765527830072967172),(1582,15053115174632360198220),(1583,572010485097603134),(1585,1396149973036507155),(1586,1531277205727518788),(1587,108202698242201285109932073),(1588,1585336894333083733),(1589,140202699579596),(1590,1950104272545177622),(1591,9298167940976609992911),(1593,9335025395928627847325),(1594,1153061709319610556),(1595,9408812373322977894601),(1596,9445818464104860745873),(1597,124830113842983000930181145),(1598,11437373169107428777991),(1599,911193688549523680968172937225),(1600,1585329197751640141),(1601,1261048030589820950),(1602,1585335794821406800),(1603,1711436584052031547),(1604,1720444884831576111),(1605,1148557009375445182),(1606,972890232944378025),(1609,208915598639163),(1610,1261054627659587589),(1611,1148538315999994054),(1612,1396220891536703526),(1613,119696643221686663911120925),(1614,693275741882415855265152163865),(1615,16980287584),(1616,27203708975707367282163756),(1618,99135754491495030974652441),(1619,14094897809210108289103),(1620,175930384293947),(1621,99135754568063921825587208),(1622,25389360799404313821626372),(1623,10920940888539839766533),(1624,31435650401716857226207240),(1626,14094897809208564785231),(1627,1639371844329447468),(1628,34155733495842073737371668),(1629,222105241526313),(1631,7969961829224622252167),(1632,572024230267813943),(1634,279256163923705876),(1635,279256163923689480),(1636,1589840494832894014),(1637,572017632124321840),(1638,1017934476562047109),(1639,1445725307562344510),(1640,139105066926284),(1641,1445725305884565583),(1642,1387141674538803220),(1643,77380587593332082769182908),(1644,132505782591689),(1645,1153060609002537147),(1646,127007888842916),(1647,71939609626716073085943942),(1648,4686035998008136097852),(1649,1148550411634589793),(1650,2941239),(1651,1824027674583752780),(1652,1783495277937418316),(1653,120960709206164),(1654,140203907539157),(1655,31435023117833409453522952),(1656,10920940906132227260433),(1657,16980385876),(1658,140204713017532),(1659,31433842382079911780335624),(1660,2292169806060729590862042806558728),(1661,8855446076609772716231),(1662,1585335794821480533),(1664,3579091732646768836616),(1665,981902929958609095),(1666,122103721638091862309175318),(1667,968391031363379333),(1668,7969961828125110313095),(1669,8523413684433464918150),(1671,4685909891718528237593),(1672,3800308532600855928854),(1673,972894630655205523),(1674,31435871618512959398289416),(1675,126454105686070),(1676,3579091739247865643028),(1677,1080995317645164735),(1678,77078356133924276428005582),(1680,8523395679932774531204),(1681,4686022494356415168604),(1682,1720444885033402462),(1683,17114734808),(1684,1144046262788169902),(1685,15053002578593220976646),(1687,1148538315999994006),(1688,1396172513025081391),(1689,51509674068472335329081600336944316420),(1690,15973802110),(1691,140203706343650),(1692,1711436586065690677),(1693,1076486768202145926),(1694,4169401061504159547433),(1695,9445746396615687774361),(1696,15680241429891131244592),(1697,4665489063924366819391797042790548),(1698,4685936918815998140441),(1699,3579091739247999860758),(1701,8486475169636828758163),(1702,13208377720165357969481),(1703,9445872508950931685533),(1704,34156213156237184021954608),(1706,1153060607123431581),(1708,15839584420),(1709,15839584452),(1710,15503753325),(1711,15503040581),(1712,15385624957713340080188),(1713,972895731307823254),(1714,1013430876733251732),(1715,1441321209106374676),(1717,15973802081),(1718,14093884491595489370191),(1719,1842020078028251140),(1720,423386198627786759),(1721,990910679573217349),(1722,120960709206217),(1725,3579091739248268337174),(1726,563003285842878486),(1727,4612194978516762697788),(1728,1711543788650594349),(1729,115465033918153988346667033),(1730,12617964804669589348377),(1731,137454457340082),(1732,1387141674270367764),(1733,990910679573217413),(1734,10330568524685056909337),(1735,12544222866020157857817),(1736,38386973832962032418611222),(1738,860291444757594268),(1739,954848891298914397),(1740,8117540287063193264261),(1742,1148544913740783817),(1743,257509664014224383754369138696),(1744,9445881516150522241214),(1745,1387155418031472669),(1746,436896997912944662),(1748,16980386008),(1749,1950091627557437460),(1750,972895731106570390),(1751,122060220833942),(1752,140204712902846),(1753,11843246591219194896409),(1754,972894631594926228),(1755,279256165937201174),(1756,562984041973194774),(1757,1720444885033271351),(1758,17114603736),(1759,1544801748974714930),(1760,1013428677710028948),(1761,9408852906269715611783),(1762,122060220833927),(1764,16175079640),(1765,16175079639),(1766,139104396001444),(1768,1139543212782469326),(1770,77380661420845722727334094),(1771,1950128461331185702),(1773,1139528917520589001),(1774,8892303534860459868296),(1775,623994324093756118122775158932),(1776,1130525566757953671),(1777,77380661308244735987212496),(1778,990910679572783251),(1779,77380144857966262831538351),(1780,138554573168781),(1781,972894630990479507),(1782,15503753380),(1783,14093884491595690663998),(1785,3837107434709196111889),(1786,1396185707164639254),(1787,11437553330685045284889),(1789,13577312605488242360361),(1790,15680241429891399680048),(1791,4685968444013859700798),(1792,140203236122721),(1794,1153060609606950973),(1795,1085491219885859022),(1796,12214853695),(1797,569519521424225367597751271558),(1799,9335137987568781041812),(1801,950367285595668612),(1802,117111478493331),(1803,140204713058524),(1804,139653010940109),(1805,1315075283132653581),(1806,175930249560117),(1807,3210116305033915244569),(1808,314470925933356879279032705049),(1809,6287802009404685512048074960191492),(1810,1144046262788145329),(1811,1837528577726980174),(1812,17181712597),(1815,1711436585126035509),(1816,1842018980395655174),(1817,15385147560759206117436),(1818,1148541614803198112),(1819,123709689569481),(1820,9335025395925070274581),(1821,15237433991081979469849),(1822,1153061709319749852),(1823,2213857015963387609108),(1824,2793783),(1826,1017926228882399405),(1827,51509349549918676902354817181729046532),(1828,15385147558008279416877),(1829,131957436235919),(1830,3210003715043230982169),(1831,563017030140936221),(1832,34155991763780352061521928),(1834,139103388999853),(1835,118211795820692),(1836,28412966764657727445843988),(1837,130857387614409),(1838,1400689311288770615),(1839,14093884498193632993367),(1841,1585320401322975249),(1842,999917328870719511),(1843,959382182840967316),(1844,591805162583386717836973244550),(1846,1040447525889581191),(1847,8744729581171271827592),(1848,140203907670242),(1849,1787975784867209222),(1852,28412966764657727714304022),(1853,77077839584555616085573810),(1855,77380587593335930254500013),(1856,37480131907821365780660252),(1857,819740898182479925),(1858,1945624866401779772),(1859,77380661308244735987212448),(1860,628928550730809070446285496345),(1861,1139534415213011092),(1862,1837521980522930254),(1863,31133049917338539434254358),(1864,12819284141),(1865,12618036865012607426579),(1866,1153060609002856636),(1867,487303126885849985666127102890798314111020),(1868,2213847999418284015624),(1869,25692699261630871540932613),(1870,1540282755445891091),(1872,12618036865013211799574),(1874,1396163716931960851),(1875,15385147574503235821645),(1876,906265805156997957200971751477),(1877,732948758678933967724783665156),(1879,9482775003198496850098),(1880,140204713033950),(1881,7464233777429770646554098381996108),(1882,436899747497435206),(1883,4685743240939995267094),(1884,999917878961578119),(1885,1720444884026613847),(1887,38386900045993434027507756),(1888,11363577188362718978073),(1889,886468440103921425847780302921),(1890,193520556818509),(1891,16980517080),(1893,1157541660789178452),(1894,31435871731111196889522201),(1896,37480131907821365579317276),(1898,108202698242201285311119367),(1899,3136225748696426758169),(1903,6641530511650326749316),(1904,1819630175009447965),(1905,1585329197751574557),(1906,1819630175345106985),(1907,1585320400316342301),(1908,13208364209916566986790),(1909,999917878961954963),(1910,1153060609002700976),(1911,175925551816745),(1912,81923415285894),(1913,954848886466486293),(1914,8322211925),(1915,29017651170518961356374044),(1916,549710667369995835210221011076),(1918,103915929854108),(1919,13503521126143398363185),(1920,27203967239142594794635270),(1922,11437373172956055117849),(1924,130857387704455),(1925,56826565848440230270574403359164538886),(1926,11437445230550093045801),(1927,38388006967746290587762736),(1928,84627943648308485461057558),(1929,539807146797449369332682391687),(1930,1819630178901917751),(1931,37783101318059662709833774),(1932,15090697708021584437268),(1933,99136086636478846428848196),(1934,6247205010708643570906818345869332),(1936,15237433991081509568537),(1937,1261037035473543173),(1938,89464680084040121072164881),(1940,12987079838376689000521),(1941,4685909891719534927894),(1942,6652887866916055009955721760522244),(1943,1013429226996031622),(1944,119860794826897),(1946,224854221955118),(1947,31131795439656287464644612),(1948,31434764813864688064708633),(1949,4612091385279905505326),(1950,1711436585126027349),(1951,89464347903039054343864345),(1952,117108257234972),(1953,15054128493344745832477),(1954,15052980062794308763721),(1955,4685968444013389733913),(1956,38386715538020300621201452),(1957,886468435344661454830715985993),(1958,14093884491596093415511),(1960,25388807397082652290990086),(1961,314473646385412919117069566022),(1962,111527244142544980015390745),(1963,1585320401457242185),(1964,38387232159432809294143496),(1965,11474370266987869290534),(1966,8855139800492855173141),(1967,1261038133911388179),(1968,1387177408666705956),(1969,1396149973305188390),(1970,14093884496543895789647),(1971,59485062437019034444321240645766553604),(1972,2140043011473245519876),(1973,1315075283132653589),(1974,1787976884513071108),(1975,14647975832659295371268),(1976,210015244632123),(1977,68010268698602296885616785),(1978,34155733477832074415423532),(1979,17531453724441157293981700),(1980,15054128499942889365591),(1981,1711436585125765173),(1982,1017910284151734405),(1983,14093884498193834369118),(1984,812186592599899358982828531782),(1985,13577312605488242360365),(1986,1585320400853246025),(1987,30829748429675369062522886),(1988,8276134276314787336632057165553712),(1989,12101532538946816909380),(1990,222109872152620),(1991,990910679572783237),(1992,13208422760010325221414),(1993,124826276857169123925016614),(1994,1842001386330562566),(1995,1531274456545263635),(1996,10330568516986596392967),(1998,13577312602189103489072),(1999,1012738319093439253095324467204),(2000,123709890871453),(2001,9335025395928359600324),(2002,945862663279975253389777682526),(2004,1720444884832075831),(2005,15090697706923012333576),(2006,9334863232799689334808),(2007,972891882211803271),(2009,423386197285609491),(2010,124825649627337670323806215),(2011,7969930299079092674725),(2012,89168609702038896378003462),(2013,4169292956419257212948),(2014,8302016736648811282568),(2015,1387137825308483604),(2016,381137354413513131984105391771171156074514),(2017,89464532510089730620424200),(2018,14093884491595489198127),(2019,3800452665380647936007),(2020,17114603735),(2021,128453054316015210472013865),(2022,1148550411634524360),(2023,1783494178157273166),(2024,1013431976379195590),(2025,1062973771504853198),(2027,102770058275970783923052564),(2028,7261375016351812373411957227986948),(2029,11363433064927097757716),(2030,1261054628464893974),(2031,31133160651856074234175506),(2032,8052884153005523859052699559600149),(2033,108202919607636518030991401),(2034,8781690634856698331304),(2036,14020912712465017905172),(2037,139103322218702),(2038,3800421137435417001991),(2039,15237573608719084118071),(2040,1072074209863995599088341123078),(2041,2535531480880623379406947543465988),(2042,222105577119788),(2043,132506319167657),(2044,9445881516150320717996),(2045,37783433354946639397535773),(2046,15827698275141298602004),(2047,29319661214948087363190792),(2048,222105442885678),(2050,8264952076524132671509),(2051,132506654974153),(2052,8855247886883912065045),(2053,810733705034899477),(2054,88520953921552),(2055,14362312789),(2057,1153060609606656157),(2058,1589821251701121029),(2059,9445872513898734067886),(2060,129756667912356),(2062,9371648620262064889941),(2063,111225344837137533896097839),(2064,85770296336469),(2065,4612077861835095908377),(2066,15090697706924220538905),(2067,1842018978516606982),(2068,83568722632727),(2070,11363685274753373192237),(2071,1000371018179327176932072497205),(2072,14094753694022032130095),(2073,139105067212996),(2074,9372026980363782176934),(2075,85772108210197),(2077,9371648634557662142485),(2078,29319919527919614859599897),(2080,1139543211104600125),(2081,8892371099299224060073),(2082,17181515929),(2083,15053106167432971141196),(2084,841883854916015369390571855892),(2085,4685981958111478079561),(2086,11474266673745844420628),(2087,945894393560867997995703713862),(2089,7707625168553632337382071972773917),(2090,2324537475457372700676),(2091,4612240023311276949550),(2092,11806479219254102499369),(2093,4169428084752130891798),(2094,37782510914158511343714324),(2095,38388006967746290587762729),(2096,31133049917337438513209366),(2098,34156213156237182746738736),(2100,32946770778245046251143196),(2101,309519165997544758569232449582),(2102,64383085325809398305849481),(2103,76171182090807096301387908),(2104,1384500),(2106,132504910110884),(2107,8265145769249046364316),(2108,17114734823),(2109,77380587593332082232328361),(2110,1148541614467752086),(2111,10330505474288394600455),(2112,69521204585161854402232454),(2114,175929444237329),(2115,14020088513048997437500),(2116,1072093856163118581907668148249),(2118,11400479697453019504660),(2119,93394205601235258371964972),(2120,75566387103578757971460242),(2123,37782363340203724858834988),(2124,140204712845525),(2126,1824004580007124998),(2127,1585329197751697425),(2130,4169292956418183430161),(2131,9372026980363782439110),(2132,27808503967456348474646548),(2133,138546786926616),(2135,9445746397715199426713),(2138,810733705035423879),(2139,990909030104375492),(2140,1153061709319626942),(2141,128452537793668148296753200),(2143,28412966877248819520938009),(2146,15502729255),(2147,314465485176818752197870370822),(2149,762589200042650528713487319046),(2151,139104395911369),(2152,1391626030229389320),(2153,1769943792292634630),(2154,124258304303237),(2155,9408879933363091505321),(2156,127007083274373),(2157,2287666511357753401369),(2159,4612194984565083177001),(2161,108203030288100962167283753),(2162,1585335794821341257),(2163,132506655056079),(2164,65289853477487868126593156),(2166,309519165554831903600538984484),(2168,9445818463005819134127),(2172,4169459609948582821929),(2173,5192918373956085552022920585994445),(2174,945824577910272770929064509484),(2175,38387195238940657974698025),(2176,17114603721),(2179,125732122554547016065908743),(2180,228702579818544),(2181,77379554490087315307290784),(2183,1076479072627450006),(2184,1499160),(2185,1261048030455603207),(2186,98416425222276),(2187,77380661308244735987122336),(2188,572025875844210717),(2189,792320012116512374461324165161),(2190,1135030266232430748),(2191,968391031363133587),(2192,38388006967746290453504048),(2193,1148555909729673388),(2194,1787969185918369801),(2195,29319587400947447055491097),(2196,139104395894985),(2199,140203907539145),(2200,111225787599515054718165033),(2201,77380034145970576674177184),(2202,1071983720075280561),(2204,122060220833990),(2205,56826586148181901351099326660969087020),(2206,9298239994171863146644),(2209,9335034404227595763913),(2211,8302007727800288780421),(2214,1013431426824708302),(2215,9408979018604690989262),(2216,9445881515601102094555),(2217,122060556394709),(2218,1148557009375445212),(2219,175930383720496),(2220,116561655931021),(2224,954848891298807869),(2225,123709756711113),(2228,4649088447971208904753),(2230,1139528367697362984),(2231,16980295892),(2232,1265581320789745743),(2233,5152356033651396646854040734843048),(2234,571996610354788228586070671494),(2235,6937277361702058558327147574140953),(2236,1148550411634327649),(2237,1010278768700028940587551522845),(2238,102762089251001896586608646),(2240,4686035998007800291353),(2242,12544348973408069525572),(2243,175930383761463),(2244,75566202618122520841584795),(2245,8522904722142918942745),(2246,114860939934234693262360653),(2248,8080529691580627828890),(2250,1135024217307185224),(2251,132506654777517),(2252,1153061707239350462),(2253,9298113844446847803421),(2254,32946549349754468999503916),(2255,4169401060404647936060),(2257,1013427027972817097),(2258,12544348973407935283220),(2259,140203907670142),(2260,14564270176),(2261,7969930302377963323527),(2262,8486457093106046279701),(2265,623994323872363664041674342532),(2267,97019691607822510254694425),(2270,1139530016226721846),(2272,5192893617573372862592712822931617),(2273,5111761503278687556086030524661928),(2276,1387155418434150425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608010 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5be0b7836722e5 0x11c467802b052e 0x23446de88e3057a 0x14c03f8da911c2) (w 0x24e2057c0af0052 0x14c46780af0316 0x238c6d482bd008e 0x2be468807f1b7a)) (q (w 0x2bc48e816f1235 0x36a46de88e111c6 0x14c02388cf00fe 0xac14b82bd0052) (w 0x13c25d407f91a2 0x12cc18d8eae809f 0x65c1068dec815f 0x27046978d2102df))) (q (q (w 0x62c1c880ae8317 0x4bc69b86db009e 0xac14b82bd0052 0x3f92027c5ab0d0e) (w 0x11cc6c386d907ea 0x5bc0078ef904de 0xa5c0aa86870ef6 0x16ac5fd82bd0056)) (q (w 0x1a840f88fe4815f 0x9bc1ea8d8707ea 0x45cc2d5800f20de 0x17fa0c5c02b052e) (w 0x5bc2d883d50912 0x2bc259818b032e 0x1c0c8b9815517f6 0xac14b85ab009e)))) (q (q (q (w 0x14c0238687057a 0x37fa027c07f11a2 0x33a45e6807f8c12 0x307c6408ad6815f) (w 0x156c6318155992a 0x332c4bc8bfd13ba 0x18043d687b10f6a 0x9346b58c5f0686)) (q (w 0x248c48d891f064e 0x5be015802911d2 0x3f041e884211bfd 0x446a0c5cc5f204a) (w 0x1a4c36983430486 0x1d243a889ad0f6a 0x4440c541bd864e 0x62e19381bd1906))) (q (q (w 0xcfc11d86931499 0x449c3db89ad0686 0x3e141a488251032 0x462c300892f0316) (w 0x5bc35180291ad6 0x11c02986870dfa 0xac19388d1057a 0x236c02789cf11c6)) (q (w 0x233c02786870dfa 0x235a027c8d1057a 0x23540e4c8cf0316 0x35640cb836507b6) (w 0x35ac30086511ab6 0x238c01582bd0052 0x372446d86870dea 0x13c02988d1008e))))) (q (q (q (q (w 0xa948628d84808f 0x220443d8bb30ffa 0xa408c83271f52 0x31b4440404f8056) (w 0x4641938fa9009e 0x50a027c02b0052 0x2ecc3a989811862 0x3ea444088790f6e)) (q (w 0xac02788ed1252 0xaf4300868b0052 0x23442d58e7111c6 0xa5c8e083fa809f) (w 0x13c38085ab0056 0x1c0415e888911c2 0xa409784e311a2 0x16ac0a2404f808e))) (q (q (w 0x448c1fa917280a7 0x14c0c9828d1b0e 0x3409483d508ee 0xa5c2d582bd1cd2) (w 0xa4436341298056 0x50e57c85f70a76 0x2db4361862919a1 0x14ac3599090828b)) (q (w 0x356c1468291028a 0x39540a183651bda 0x39a400680090252 0xaf42d5802b052e) (w 0x164c04d808e8253 0x23e014802b0a7e 0x174c55285dd1239 0x29c4468c29014a)))) (q (q (q (w 0x25e19381bb012e 0x22404b808f2265 0x39548b691351a6a 0x8c40cd83670286) (w 0x3cbc2078fe50b9e 0x470c61f85ab1e12 0x4bc27186850252 0xa5c15e80470052)) (q (w 0x2242044c8d10056 0x28449c891d0e1a 0x456401380a702ce 0x16c46f685df068e) (w 0x8c42078089032e 0x173c89a916d1e5e 0x470c61f8f091fca 0xa5c15e86850252))) (q (q (w 0x138c2d588d10056 0x13c0238029025e 0x13c8d48046809f 0x13c0658046809f) (w 0x2267328c14809f 0x318c60f8c9515b1 0x2ecc3a98ca90476 0x238a047c3270f6e)) (q (w 0xac18f83270382 0x18942b98ace812f 0x11c033804e8137 0x156c2aa83d0809f) (w 0x26b481289631b76 0x20643a989d71302 0x10c464288251036 0x156437488e280cf)))))) (q (q (q (q (q (w 0x19e422f84a30aa2 0xac0148119009e 0x9242f1864a814b 0x23cc5e880130c02) (w 0x46044719179176e 0x4d4641813911ea 0x13c2dc87491096 0xac0148119093a)) (q (w 0x12648cc8a648253 0x2d642c385030aa2 0x1c7409c8753104a 0x234408381190862) (w 0x238c5db862511be 0x25cc052802b18f6 0x12742718d550252 0x15f40238029025e))) (q (q (w 0x2964688399009e 0x50e8bc8c7b11c5 0xac6aa8129014a 0xa4097849d09c6) (w 0xe64027857d008e 0x3243a740a591a2 0x292064c06b1906 0x32aa052c0470d0a)) (q (w 0x4a62ab836912ee 0x2920a2c6851aa9 0xb848c840a5a0e2 0xc1c0f9846d04da) (w 0x35ac734861d0456 0xa5c26185ab232e 0x13c02388d10056 0xf641ed81c882cf)))) (q (q (q (w 0x2e1430090e70056 0x4bc0b384e304da 0xe642be80470052 0x1874468919703e6) (w 0x59e2d5804f1ad6 0x92431c86930609 0x2b1c8ab837d0482 0x209440e83490f6e)) (q (w 0x2d648cf87cd07a2 0x10c462f8c9d204a 0x6ba0ddc3271bde 0x1db41638b83022a) (w 0x90412483d1140a 0x20948ab833f1f0a 0x6ec3a887530f6a 0x317c4bc89ad1bde))) (q (q (w 0x31742c341af864e 0x1d2440c90251f0a 0x23cc62f8431035e 0xe9a0d7c32711d6) (w 0x2b1c8128c1f1a56 0xd24412881d0ea6 0x62c1e58f850852 0x35ac8c58601125e)) (q (w 0xa42dc81af00d6 0x1a8c0a2804f0056 0x5160ab804711a2 0x1a2c7c289cb1f51) (w 0x18044a6892f0316 0x6e46b5918b0986 0xa4027802b008e 0x130c03388ea835f))))) (q (q (q (q (w 0x6bc47688f511e6 0x13c0238167028a 0x19e0158029014a 0xc4441c857b07b1) (w 0x56447a86ef0136 0x23b447984c311d6 0xa4027804711a2 0x462c014409b8056)) (q (w 0x13c04d88df028b 0x29603388e3014a 0x2920b3cd610e95 0x13c03388e322f2) (w 0x35ac0274067a0e2 0x121c1308172814b 0x9b416d8d871cf6 0xac14b8107066a))) (q (q (w 0x234411a8307008e 0x29403386e10b56 0x26c87c88de82e7 0x19c3009071063e) (w 0x5cc271849d014a 0x15f40238029025e 0x19c19b8399009e 0x26e83c802b052e)) (q (w 0x26c0158297066d 0x186418b406780ce 0xa401585d31c76 0xc7c0a1409b809e) (w 0x320c3a4806b0136 0xac0148119009e 0xa408c80c8814b 0x1df2064c04f0056)))) (q (q (q (w 0x23247708ee7028e 0x1ed441280a50192 0x1d243a8875312e6 0x19c0358c831ffe) (w 0xac0148119009e 0x1ed460b88f2814b 0x3263a988250ea2 0x32404d86f5012d)) (q (w 0x360c89288e30272 0x25e44b989ad000a 0xa408c804f0b72 0x1da403388b90056) (w 0x4e40679124800b 0x2f3400287491322 0x22e401580290232 0x14246bd400580ce))) (q (q (w 0x1dfc71e409b8aa6 0x7a40e589c10dde 0x9a44d1855119c6 0x16c5ba8fb911ca) (w 0x25cc4c88139019e 0x238c3db8bb30ea6 0x3b9c0b888251032 0x369404d80050a32)) (q (w 0x16e408c80a51172 0x4bc27180670056 0x13c2be80470052 0x2c449d40058732) (w 0x24e47e6899911c6 0x23b46b581450c02 0x4bc01584e3000a 0x13c2be80470052))))))) (q (q (q (q (q (q (w 0x62a002c0670732 0xcfc2c491610852 0x220443f87b713ba 0xc9c3458d971f52) (w 0x21dc1a4818a8137 0x1ac04d88cb1262 0xbf40b3813a8137 0x23244a68f5d0a26)) (q (w 0x26c47191a7125e 0x1ac033812f0056 0x5146b586010052 0xa345c2409b809e) (w 0x238c4e081b107b2 0x37b46ad818b0bee 0x25741a383490aa2 0x23247ae851510ee))) (q (q (w 0xa5c04d827f125e 0x130c0338399025e 0x18042d5806b008e 0xa400281451ad6) (w 0x26e027802b11a2 0x72c471868b1981 0x9fc738860111ea 0xe6401585ab1ad6)) (q (w 0x130c04d804f00ce 0x1212052c047000a 0x275c428813b18fe 0x209440d881f0ea6) (w 0x294479843116b2 0x22e406e804f0a2a 0x26c475802900ce 0x41c402380050986)))) (q (q (q (w 0x248c26b892e800b 0x223c11c8c7880cf 0xc7c2a8809f1392 0x18648bc86f519c6) (w 0xac027918111c6 0x246c26689290052 0x272204dc047000a 0x338c4c485510472)) (q (w 0x13c014802b0c32 0xd9c1728cd6813f 0x83c7958d910a06 0x223c22b809f11c6) (w 0x24c47658097151e 0x133449481190136 0x13c01588eb1236 0x1403390710052))) (q (q (w 0x3f344714097808e 0x23a448e89990182 0xac04b84d70986 0x19c8388029009e) (w 0x24e2033c047000a 0x284204bc923099a 0x35ac8cb8b5f0c3a 0x28404b86fb0b56)) (q (w 0x14027804711a2 0x23c440409b80ce 0x1a2c14586cf05f6 0x180447688e3064e) (w 0x16ac6b590711ce2 0x2384014802b0a26 0x25c02780670136 0x11c2668047000a))))) (q (q (q (q (w 0x25e47fa82a0812f 0xf743a481f70efa 0x209423e91770b12 0x23cc84487f71006) (w 0x3842a8855719c6 0x1f7c81e88e3034e 0x118411682b51afa 0xac28985b90232)) (q (w 0x19c04d88e10052 0x25c46a4067809e 0x4a033c00500ce 0xad43ef830d0082) (w 0x18cc2dc851308c2 0x127402780670d46 0x4e01580290232 0x16e400980f111d5))) (q (q (w 0x4640278067000a 0x23a2009c02b0052 0x4c23c84d701e2 0x19c00280470b72) (w 0xac0148119009e 0xac014804f2302 0x130c48e4013a0e2 0x46dc3c6404189ae)) (q (w 0x246c1268c49012f 0x19c35188e9117e 0x1046cb90710052 0x13c02380050026) (w 0x93417e80968137 0x133449488c311da 0x1040338d970136 0x41c40148047000a)))) (q (q (q (w 0x217a04bc04f0026 0x2ff400e8c1f192a 0x1df47fa83430f62 0x17846fe881e803b) (w 0x1fda04dcc81085a 0x1df400e8ff512ea 0x23a4126830d0136 0x1804015802900ce)) (q (w 0x1402790711ad6 0x32548138f6e803b 0x133446c409b983e 0x11c009801d013f) (w 0x23a426688ec803b 0x18fc1a78b44814b 0x1cdc0e981d70f7a 0x88c02980990302))) (q (q (w 0xd9c20b804307b2 0x1640d08d0b054a 0xa5c01a8001022a 0x2946b585ab0056) (w 0xf34002801320e2 0x74346846309ca 0x206c84f87710f32 0x13c03380470052)) (q (w 0x10e1d988d48003 0x26606980e113b1 0x3bbc52440b1a34a 0x3047af87128183) (w 0x7cc31388e28193 0x180401582c50d26 0x32402f802081e3 0x427c0608733011a)))))) (q (q (q (q (q (w 0x30484e8181079a 0x16c41a3819301e2 0x3cf42ef85e31ab6 0x2c43f98a3910e2) (w 0x1d2c40d88790002 0xa403388d10f5e 0x13c6b585ab0056 0x41c4052809702ae)) (q (w 0xf3402380050026 0x3cf2000c01d08c6 0x275c4c08c651abe 0x6027801d0002) (w 0xa5c01a80431a15 0x30419289f4803b 0x2a9a010cf771492 0xb140f982330086))) (q (q (w 0x38400e909d0042 0x11f4242867308ca 0x356c2d883470326 0xa446885df0bc6) (w 0x2946b585ab0056 0x4c83889d7000a 0x76023804f00ce 0x37a41fb814f001d)) (q (w 0x39140f98035032e 0x2c4c6f68d5b15ba 0x34c07083470c4e 0x469423e88e3019a) (w 0x74352866b0d16 0x275c4c08d6105ca 0x18cc00288d10052 0x35ac2d580670d46)))) (q (q (q (w 0x41e58097009e 0x7440d8c84803b 0x13c0338001084a 0x246c26689288003) (w 0x144c000401d8082 0x13c0238013003a 0xc7c6d84001800a 0x1a4c50240138aa2)) (q (w 0x37bc12482410c76 0x31a4640858922ae 0x21e440d87af064e 0x10616c83d88043) (w 0x189c18781f30af6 0x39540b788e31382 0x15f446885ab1ad6 0x23840338633009e))) (q (q (w 0x1334002800108f2 0x33242c14043808e 0x234415e8042811b 0x320458988fa8087) (w 0x27746318c1f192a 0x1ed42ad897917fa 0x455c66587ad0f62 0x2946b5824d0c02)) (q (w 0x28401089d7064e 0x19c002800111c2 0xac0148047009e 0x2c63428046812f) (w 0x189c5b680c503e5 0x238c72a8af71382 0xaf404b85ab1ad6 0x284021891d0162))))) (q (q (q (q (w 0x1402788d111c2 0x135c46b40438002 0x1446a80470086 0x343c40c87208087) (w 0x4642ac8f47133e 0x33a404d8e8c812f 0x9340de8ccb0ab6 0x14446b58601064e)) (q (w 0xac04b801d014a 0x10c00280470052 0x234415e804f00ce 0x1a547009016800b) (w 0x238400288e30dde 0x13c00080430a06 0x133446a400191a2 0x286c3a881cc800b))) (q (q (w 0x763cc879f13ee 0x14021c0ed11b1 0x413c8029025e 0x11e17a90da800b) (w 0x4bc00082790085 0x1c9c6ad40438052 0x28940df404f8b56 0x105c3148aa703ba)) (q (w 0x413c802b052e 0x244f8917480cf 0x1a5c6c340978b56 0x26e13b8b3308da) (w 0x6dc007846f0755 0x2ee455340a583e6 0x13c4ab84ad0bf2 0x141cc83d51482)))) (q (q (q (w 0x1a042d580430986 0x9e413b800b018e 0x2e01582970002 0xf642fb86850d7d) (w 0x3ea2005c67b0016 0x3163a480b1935a 0x7e417391131f0d 0x2ecc8ab833f1532)) (q (w 0xc9c7d488810f6e 0x361c34480c504c6 0x429c0e182170956 0x26dc10588e30c5e) (w 0x2c59383d90bee 0x9e4014802b0b72 0x16ac6b586010002 0x45f2005c043000a))) (q (q (w 0x232401080c593ae 0xc9c4bf8047022a 0x230417a919e8043 0x2342ad8021125e) (w 0x63486b88e3064e 0x18042d580050056 0x29143ea85031ad6 0x413c80290016)) (q (w 0xaa005c0430986 0x9e4014812f1202 0x2222005c00b0002 0x141cc86fb20f6) (w 0x236a010c0430986 0x10c26480210016 0x17dc020862e8017 0xac14b88691fca)))))))) (q (q (q (q (q (q (q (w 0x7bc2d5800104f2 0x11c462404183e2 0x35ac2808a45064e 0x238c853862f095a) (w 0xac23882d905c2 0x16ac26480010052 0x84005869903e2 0x11cc1d5408d8086)) (q (w 0xf640298191001e 0x2c02087a9011a 0x1202005c0210086 0x1a1436140419c82) (w 0x1a641318a9b05ca 0x13c2fc823303e6 0x238c553819b07a6 0x13243f785cd0056))) (q (q (w 0xe642d58029025e 0x402184c3000a 0x223a046c00b1382 0xfac4fb892f04a2) (w 0x2342818b3b014e 0x37b41a39159004e 0xa5c239800f0322 0x2704471802b04c6)) (q (w 0x104c3008aa70336 0x173413987a9083a 0xa409784c90fde 0x8400283990b56) (w 0x2c00082790986 0xeac096408d8086 0x106c0f987a9011a 0x17342fc823304e6)))) (q (q (q (w 0xf4c3f7804f154e 0xa5c2d580210016 0xac0008279025e 0x132400283990052) (w 0x1a1c002c0430986 0x861738b548017 0x2992021c327008d 0x13e156800f017e)) (q (w 0x2046c5511b5d 0xa40158327008e 0x2bdc0338fa28193 0x142d58cdd06ae) (w 0x3404d40f1831a 0x429c317839303e2 0x29481a409b8b56 0xac14b809b0c52))) (q (q (w 0x14763800104f2 0x3c44f8818d0b56 0x1ea43bf804e8137 0x27c404d846b15f6) (w 0x1bbc2d58d6b0586 0xac14b8c9f0016 0x413c8029025e 0x102027c8d7000a)) (q (w 0x37b40cd82a3068e 0x19c553845f021e 0x98c1c58afb221e 0x6342d5804f01c6) (w 0x9e401582970586 0xa409780050002 0x19ac058878a8083 0x14c0c08a2713f6))))) (q (q (q (q (w 0x11e4131834707de 0x3c471860101c6 0x429c0488e251efa 0x273c0278d6b0082) (w 0xa5c16187a90b56 0x4bc00082790056 0x19e0028ec70052 0x14044d68551141d)) (q (w 0x361c4fd80c70f16 0x1adc357818107b2 0x19c6ad8ded0bee 0x2447be800f08e6) (w 0x1ea402090a71c4a 0x18042d5804f1d8e 0xb0c4e788e31ad6 0x9e401582970d0e))) (q (q (w 0xa409780050002 0x3e1c10b90348083 0x2bfa033c5b90336 0x44408a8067003a) (w 0x26ec76b897f05ce 0x70c0208939064e 0x16ac4e788e30586 0x3b40158263052e)) (q (w 0x14763812f04f2 0xa4027800101c6 0x1600586fd11b6 0x104c6948c9707b1) (w 0x7840d983c70cae 0x295c72d82c9191a 0x1a1c0158297070a 0x7607188648017)))) (q (q (q (w 0x7449580391251 0x462428085031862 0xf641a3835708ea 0x3674005800515ba) (w 0x16ac69b86db0dae 0xa5c34382c3048e 0x4bc00082790056 0x39bc6ad401d8052)) (q (w 0xb0c0f0801d06aa 0xa4097802b052e 0x14381800104f2 0x1f2c6ad401d8d0e) (w 0xa5c16181e10d0e 0x4bc00082790056 0x195c61f40398052 0x9d406140418762))) (q (q (w 0x104273800f2086 0xb0c86c8ff70072 0x1a1c00e90070702 0x9e409782970b56) (w 0x76014802b0002 0xe63458e5d1be9 0xac2dc823711ad 0x236400083990052)) (q (w 0x25e424f8b948083 0x98c32d896f0f16 0x3344fc913c809f 0xc9c17b8dc902ba) (w 0x744708dbd11c6 0x19e0158001000a 0x33424a8e6d001d 0x8bc29c91471bca)))))) (q (q (q (q (q (w 0x11c03389391192 0xb0c47182f7064e 0xa5c0208dc91b7a 0x9e4014812f0056) (w 0x4002801d11c2 0xf8c785400b8016 0x31f42748a2708fe 0x38c13190bf08c2)) (q (w 0x28e43c5897312f2 0x23aa00ec9fb0f26 0x135c26e892b034e 0x13a020c0290016) (w 0xac02085ab05ee 0x400288e10052 0x10600584cd11b2 0x94a023c09f0015))) (q (q (w 0x6046f685ab068e 0x42dc80e3003a 0x1041cc80290056 0x2c26b88d7008e) (w 0x1d5c1678a5e8017 0x44408a8011000e 0x4ec09a8a5502c2 0x146c3c987510eba)) (q (w 0xac13189b30606 0x1e014800101b6 0x4ec24283a10b11 0xd1c6ae8ffa803b) (w 0x147c61e84850cd6 0x1e4c51c80db11ae 0x98c00288e11366 0x106014802b0002)))) (q (q (q (w 0x12f400091190055 0x11e00288e111b6 0x11c26a84c31269 0x1c49d40478082) (w 0x36ba033c047000a 0x3abc36d8dc5222a 0x16ac27c8d6b0d0e 0x18cc23584c3000a)) (q (w 0x238a048c0c911c6 0x2444a68d270086 0x11c03384c3000e 0xa401580010082) (w 0x144704007800a 0x45e280288083 0xfdc15640438082 0x2fc53283d91fa6))) (q (q (w 0x11ac4f88afb001e 0x235c3d485ab0986 0x4bc14b82c30086 0xa4015800104f2) (w 0x11e00588d48087 0x272033c2f70665 0x140c5fd88b713e2 0x238c2d582f70632)) (q (w 0x132400082631f92 0x60452e40918056 0x4131906f00a6 0x16ac6e4800b000a) (w 0x238c01583270992 0x375c439409b9f92 0x177c0f386a70336 0x37b402985b1004e))))) (q (q (q (q (w 0xbdc048809b0322 0x4002802b04c6 0x1a2c26486870b56 0x236c1618fc911c6) (w 0xac14b804311c2 0x413c8029025e 0x1e46c8007000a 0x20ac234814b0e21)) (q (w 0x1d645b8818513aa 0x25cc5c88a491fc2 0x4644bc82a3033a 0xda477b402784c6) (w 0xd4421c846710c6 0x1c1c2d487bb1fde 0x1aa42f080d10e26 0x3b047bd8d89030a))) (q (q (w 0x9c1778f610d1e 0x25e45fc852518fa 0x1d243a78a1b1302 0x177403582630e96) (w 0x25e41908f048087 0x141c56d886280a7 0x16a46df40918252 0x119c42487130946)) (q (w 0x202c21c852306de 0x76204dc6a90f76 0xdbc0d08ca50c82 0x1784048809b0e0e) (w 0x1dbc3e78f7b0d52 0xbbc347805310ce 0x3c442ee806b04c6 0x27bc06f80d10232)))) (q (q (q (w 0xdbc21c40538086 0x76440787b9171e 0x9c7bb876f0f9e 0x3cfa013c5dd00d6) (w 0x9140c185251546 0x43444d940918bba 0x344013409b81b6 0x14c4f780df1e22)) (q (w 0x1ac04d80910086 0xac2dc82630232 0x9e00080070052 0x1c01381a7119d) (w 0x18dc55740278052 0xbdc75b8df70072 0x235a01cc68b0232 0x236c37b80439c52))) (q (q (w 0xbdc01c804f11c6 0x401580270b56 0x445a013c029000e 0x9c02340398206) (w 0x46cc00684f2804f 0x364e0809722ea 0x9e002802711c1 0x2e447f08b111055)) (q (w 0x2392023c0df0232 0x18402d882b1622 0xff466f404f8232 0x397c368819b0c02) (w 0xd41b7887f16de 0x2e444158b8f161e 0x46424e85b90f0a 0x4634411832d0656))))))) (q (q (q (q (q (q (w 0x20642ac868b10ce 0x14e06f80d118f6 0x246180902d0d4d 0x16e4029804f026d) (w 0x2e443a485590232 0x1e2c04887290ece 0x98c3458c7b10ce 0x13e411832b065a)) (q (w 0x38c7fe879f1bed 0x1c0471488d70232 0x40158029000e 0x11c473405391c6) (w 0x219c3c5804f0122 0x208c63d832b065a 0x236c34582630ab2 0x1c00580290002))) (q (q (w 0x10447180270056 0x460448f404780a6 0xa40158053008e 0x238c02080070016) (w 0x35aa023c02711be 0xa5c49785ab001a 0x1274005800504f2 0xac0008bc5004e)) (q (w 0x11c01481a70082 0x12740058fcd000e 0x3f32002c007008e 0x1c023849d0016) (w 0x3ff43c98b468017 0x1bdc714892f01c6 0x464002800b1282 0x9c0158029000e)))) (q (q (q (w 0x602380010082 0x1bdc71a8a591f41 0x104c58c400589ba 0x45446ea86e507a6) (w 0x193c1ef850c800f 0x446e400b8c8e 0x9e5fa88d2801b 0x36e2014c701076d)) (q (w 0x4214445402b864e 0xc9c5aa4041922a 0x458c7de404784c6 0x3edc83a404f86ae) (w 0x37fa029c44b06aa 0xc9c30189ed1eea 0x25e0d181d48123 0x366204dc3210e3d))) (q (q (w 0x442c89c409d8a8a 0x15a48a8409f8992 0x17847c040a58002 0x2fe5d98afe8163) (w 0x1dfc061ca650559 0x3263358d22818f 0x15cc4b88417159d 0x3c61b1877481db)) (q (w 0x40e21285570b01 0x468a094c0ff1ccd 0x1e52096c449087a 0x21242b141379092) (w 0x5161b682288287 0x1e22083c10711a1 0x379c37341478ad6 0x141c75a414b8c42))))) (q (q (q (q (w 0x99410d913a829f 0x141c70e83450ce6 0x25cc3da82831ace 0x1d243a88a1b152e) (w 0x39ca0b3c2f70e96 0xbdc5ad416f9fda 0x59c28b8a9682e3 0x178459c41738e96)) (q (w 0x15c44ad418b885a 0x10c4564418d87ae 0x59e0b3813a8327 0x86c6b38ca10505) (w 0x2b820cdc33f068a 0x2d520cec68d0a0e 0x68617a8a9f0cda 0x1c4a0d3c0db1acd))) (q (q (w 0x58c08a81110022 0x1d7c78a81350276 0x2e220d7c7b70ea6 0x7aa0d9c7f710e6) (w 0xcfc0dbc241059a 0x1edc18681af0f1a 0x6be17e875f02c2 0x147c0d9875f02c5)) (q (w 0x42e13c810a8373 0x234207dc0fb11a1 0xc2446841bb8526 0x65e0cb88d0837b) (w 0x6620dfc2790585 0xa44468419984f2 0x72618888d08383 0x23420e5c30f11a1)))) (q (q (q (w 0x26c446841cd98e6 0x75650388d083a7 0x384a07bc0f711a1 0x341c46841d784f2) (w 0x78613c8efc83bb 0x402a0f3c2792009 0x9e480441e984f2 0x7be86a88d083d7)) (q (w 0x23420f8c2790779 0x9e46ca41f784f6 0x82e13c8fac8413 0x2342106c2791dbd) (w 0x9e4422420f9a26 0x85e25888d0842b 0x42d2086c2790219 0x9e46ef422384f2))) (q (q (w 0x8ae13c906c8453 0x2fa2116c27921d1 0x5c00a84810ce6 0x8c6000892c845f) (w 0x1b3c4af84090ac1 0x3f401942338d16 0x8d60c1828881fb 0x2eaa11bcb8110c5)) (q (w 0x9044fb4245a066 0x405464042478352 0x2442ad8ce71d1a 0x40041738f350e26) (w 0x3b5c08881151376 0x2464bf8c5f01c6 0x27f2129c7b70095 0x8da12dc251086a)))))) (q (q (q (q (q (w 0x281406f80610696 0x26b463186931a66 0x156c13185d712f2 0x180c2188dff0aaa) (w 0x191479a8e26846f 0x2064425833f16b2 0x9242ad82370f5a 0x175c12390651bfe)) (q (w 0x98c21883270c06 0x8c40508936846f 0x9864048c5684bf 0x75410b867d14e9) (w 0x83c1df83c90092 0x85e2ac8f9283ab 0x62a0b6c2eb02d9 0x14b4277418b8a2e))) (q (q (w 0x130463b42698ad2 0x2ff4051426d88d6 0x28e3d687b112e6 0x28c19f82f91f19) (w 0x14242ac877d179a 0x3644ce40a38a32 0x3e345c88575171e 0xbe411d8c510646)) (q (w 0x28c6699171067e 0x33c4ce40a38ab2 0x3663358e4e819f 0x2a650d89810151) (w 0x3bc2137cd75124d 0x13c6b2846f0446 0x447c4d7404f958a 0x35d429a852907b2)))) (q (q (q (w 0xf0475c8ef084e3 0x15ac235835714ea 0x131c1ec8e371a06 0x9c46ba85350a52) (w 0x1a6c2b886e484e3 0x2e3c7628bcc84e7 0x15b42d1427581be 0x9e63048ff284ef)) (q (w 0x9ee50d89d71fad 0x98213fc1831f85 0x68c5b4428d819a 0xa4666c83c8851f) (w 0x3e42149c1810f55 0x180c3ce88311066 0x20c214ac3271642 0x2fca14cc1a3064e))) (q (q (w 0x93c527409b8136 0xaa62868f908543 0x197a157cb930d1a 0x3d22103cc2f040e) (w 0xaf619f823b05f2 0xafe45e8303122d 0x38544b384d91579 0xb161f6854c8587)) (q (w 0x61433890e30fe9 0xb1e14482830306 0x2a5a11ec23d203d 0x54a164c3030a36) (w 0x11b433e84d906ae 0x54e1618e1512ce 0x458c29a8e371e25 0x3c03b898d06ae))))) (q (q (q (q (w 0x13640a987bf1c2a 0x1dfc3eb86868587 0x263409484d9081e 0x3c03b83c502a6) (w 0x54c26c87bf1c2a 0x3c03b83c906ae 0x13643df83571c2a 0x19645bf407782a6)) (q (w 0x4a40f290188253 0x11b453a8023010e 0xfb422b843f07b2 0x1dc1ab83c5077e) (w 0xd5c6ed8fa2810f 0x8ac53a412986fe 0x54e1ab80810046 0xf242db865916a1))) (q (q (w 0x395c1ab8023005a 0x662011ce571566 0x41d4693866100a6 0xb1483a83c9004a) (w 0x4a401184f10a9a 0x21c1ab8271070a 0x963808b7e8047 0x44742f586fb0cb9)) (q (w 0xe5c1dc8417004a 0x21c01180012102 0x201c2a6402386ae 0x8b433e80791872) (w 0x88c0868a751c1e 0x1dc1ab80230012 0x11bc666810a8047 0x8c249849b0cfa)))) (q (q (q (w 0xf62011c07706ae 0x3c61c80791bba 0x379433e846d03ae 0x8c1ab84931f1e) (w 0x3c21f83c2804b 0xd5c23783d903ae 0xf6421f91aa805b 0xb44d28a7480a7)) (q (w 0x942a1853100a6 0xa42016c3570046 0x94298802d02a6 0x3a011c3570046) (w 0x961ab8023041e 0xb6029844b1f5d 0x14e0f7867d03a5 0x14c1ab802d0049))) (q (q (w 0x30c448740258046 0x6ec2db402d96ce 0x11b453a86870cb2 0x14c012800f1f5e) (w 0x8e1ab8023041e 0x8a012c1191c7d 0x3ec007402389ae 0x1aec87881ca80a7)) (q (w 0x3e607c8dea810f 0x3ee4b989ad13c9 0x193a085c2f704c1 0x774029410d8bd2) (w 0x67c86540539cae 0x17145e081a50253 0x2a5c354882f10e6 0x54e18186030d16))))))))) (q (q (q (q (q (q (q (q (w 0x1ab4354863516e5 0x3c642ba8f948377 0x29cc25041d79ef2 0x18141b98973105a) (w 0x1e147a141dd8aae 0x6414441e5904a 0x57e3ad8a1b02be 0x3b1443f8ebb1da1)) (q (w 0x128c6a38819161e 0x416c2ac860301f6 0x156430180fa83df 0x71c79b828481f7) (w 0x8b637c8da08457 0x161a13ac2750505 0x3b406342918866 0x3b62188dfe818f))) (q (q (w 0x2f04847887316f9 0x80432342c58d16 0x80617982490502 0x19b4172896d0391) (w 0x453a167c6cd1f4a 0x38c1cf42d58ae6 0xb6e1948fc485b3 0xe52090c0e30241)) (q (w 0xb862648af1120a 0x12d42cd90fb174d 0x8647c842e38cf2 0xf5c17042eb9912) (w 0x6bc0d942e18002 0x6ce6d99186835f 0x11fc1ee80e11629 0xbdc09b42f988fa)))) (q (q (q (w 0xa4403641378802 0x1c245e6872d1f16 0xe9401d80d71ce6 0x10c463288630a22) (w 0x118406e90a88077 0x287206ecef50a3e 0x2cac48d43058a76 0x3bcc0f488a8860f)) (q (w 0xc3e08c89688613 0x1b0a12dc60304b5 0xc4634a862d03c2 0x1f8a059c0b31de9) (w 0x315a18bcf230e26 0xc6645888b305ee 0x421a18dc023114d 0x2e4c76a432b8d1a))) (q (q (w 0x9941338185058e 0x176c14182890ce2 0xac44ca84b6858f 0xcb637b84c90ada) (w 0xcb4158910f1a35 0x2a4a158c0010992 0x466c465432d8222 0x2d0c48643339b2e)) (q (w 0x24cc050893c866b 0x16c433b86c0866f 0x3a621a5c5eb0df6 0x289a1acc0df00be) (w 0x11943e18511069e 0xc5c3f18267016e 0x3a64035805906b2 0x4d450d87af1472))))) (q (q (q (q (w 0x16614487930ea2 0x326a0e0c1c117d9 0x4d477380611792 0xd3e3a889dd0276) (w 0x6ca0c7c18f119d 0xf5c2a541b3868e 0x94c42b435f87a6 0xd8e1268dfb149e)) (q (w 0x3e343cb818300b1 0x10942bf877d1996 0x1764288850506c6 0x1660718603049a) (w 0x4122064c0c91a31 0x1ebc3d889d717fa 0x10b421280c90096 0x42ec3a740c99aa2))) (q (q (w 0x2fbc113813b0b7a 0x89e12685d900d6 0x1ac79c801319f1 0x242009c24d0862) (w 0x2461318247064e 0x22fa123c51311ad 0x319a1b1c91b0a2a 0x461477a436999ca)) (q (w 0xdf613188a286df 0x2d8a1bfc2bb1231 0x4946a543818346 0x2352092c4d10002) (w 0x3341634385a096 0xe2e03b890a8713 0xe3e181851b0d59 0x1e121c8c2c91035)))) (q (q (q (w 0xcfc1a283230486 0xc1211dc23b1e6a 0x1be46f143058dfe 0xe5e37c8e288727) (w 0x2921cfc8490339 0x29f477a40a58dee 0xe960008d168743 0x91203dc07b01f9)) (q (w 0x2a0c77a40fd8df6 0xe9e0008dd4848b 0x3bd21d5ccfd1de9 0x8c0fb43b19d4e) (w 0xece011913c83ef 0x8f21dac5d921c5 0x155c658423d8bb2 0xe60bd80388773))) (q (q (w 0x2a210ec21d05d5 0x3940af40a985ee 0x6c65d781b082bf 0x40c20aec2f702b9) (w 0x5dc03942eb8d16 0xace21b82b280e7 0x21a103c6f1040d 0x6144ea40878d7a)) (q (w 0xefe0fd919c877b 0x13a117c0e1045d 0x98c682404f89a6 0xb0616088ce8783) (w 0x233a15cc2b9119d 0x214467425584aa 0x1e603c88ce810b 0x233a0c8c191119d)))))) (q (q (q (q (q (w 0x78c46740818102 0xf0e83888ce83c7 0x9720ccc1c30331 0x70c0df425d8386) (w 0x4e2ee8012837f 0x54a0b9c2f702e5 0x3bd40f741538bb2 0x16bc10881988387)) (q (w 0xbdc14541ef8b66 0x145c2f28b388423 0xf7460043c78852 0x20941b78d85190a) (w 0x34c07087f71006 0x118415a905d2112 0x312a069c1191afa 0xbf40d740e19766))) (q (q (w 0x42747cb8712835f 0xc945f18faa86df 0x161c2ad8e8c879b 0x20d482743d78b12) (w 0x144c71743db90fe 0x2bfc01f905487bf 0x1bc450f403f8546 0x51e264814687c7)) (q (w 0x76c0d2801f1e59 0x1ff456f8e931042 0x2b1c5e5806b06da 0x76e50b8d98803f) (w 0x76c64b853102a1 0x395c495415184da 0x3a1f5c0cd01c6 0x345203cc08100f2)))) (q (q (q (w 0x2062eb806b049a 0x2f343be8f6d0781 0x1ab434685e107df 0xef21fac2f70d52) (w 0xd1c14943bd8642 0x2b1c56f83a919e2 0xef404b429380d2 0x2d0414f8ea51a62)) (q (w 0x98c3c5879112f2 0x11ac063429f8346 0x1a1c4e7815a818f 0x21cc5c58c6682b7) (w 0xea63c58bc1105a 0x18043388c990dd9 0x25e44168fe318ce 0x1cd46b143bd8346))) (q (q (w 0xe1c0228d6287f3 0xda61b48f0c87f7 0x3442200c76f03b1 0x1c0c343440f849a) (w 0x7be33e81ee882b 0x29c0b4816b19d5 0x11ac1fc40a78156 0x1140248d6282d3)) (q (w 0x17647c98400808b 0x177c7e786aa8093 0x2d2c7f185b10812 0x260441986690b4e) (w 0x1e643ce83691326 0x2ba47118ff50302 0x98c0d180570a4a 0x3f8a0b5cef505ee))))) (q (q (q (q (w 0x20b46988b4b0c2a 0x1e2c14f897912e6 0x6041a5436984c6 0xa0c142894305ca) (w 0xb12142c26300ae 0xbbc66a43f98c06 0x32ec7fa8f628803 0xfa45cd44098486)) (q (w 0xca43078c4087d3 0xddc5f88f988857 0x6146cf442f822e 0x68c14a405f80be) (w 0x7bc85b443d8bb2 0xfb40a541ef86ae 0x17c463a86bf0396 0x14cc71e414b8d2a))) (q (q (w 0x8c493443f8ae2 0x112e33b8dcc8893 0x18c473f825d0cc5 0x11460d5917c84bb) (w 0x63c0438e951b99 0xc60188198810f 0x105c2b68dc31c15 0x11ac25f8fd10dd6)) (q (w 0x17d433144178ada 0x1c4c1854457889e 0x2e605c83d088b7 0xea22ecf3507a1) (w 0x7e4101403b88f6 0x6e00d809a83f3 0x12d2101cc6308b5 0x1bac33c8de11a76)))) (q (q (q (w 0xdd42df445b8dd2 0x5ee0bd888486eb 0x38f221fc43f1ba1 0x17cc7fc445f9fd6) (w 0x29141ec86c70ae2 0xf8c3fc86f10fd2 0xce1ad803287c7 0xcac5e685e10d59)) (q (w 0x18141ba446d9f9e 0x178462686691626 0x38cc19586ad0d52 0xf621bac9810a26) (w 0x1fa4378814b04e6 0x9ce8b788e08297 0x117e2b686f308bd 0x12ec33c83670779))) (q (q (w 0xef6382810f096e 0x11be37982771a39 0xce0cb807d0065 0x2d64113847b075d) (w 0x443c22f407d8862 0x1d8475541978536 0x4c6657832d0262 0xf7a0a1cf9d0285)) (q (w 0x1ab214dce4907ca 0x144c4c08e33196e 0xebe1318524865b 0xf9619c82f72211) (w 0xf7c7198c931001 0x117e17b89810a26 0x3bb2177c2ef190d 0x18840e544718de2))))))) (q (q (q (q (q (q (w 0x3d7a0a5c9c50296 0x23820e5c713213a 0xbdc0e244758296 0x11de80087f4838b) (w 0x5442058a2f1a05 0x54613684c103b6 0x24ca080c10101e1 0x8ec74641dba03a)) (q (w 0x10a411d83d08817 0x994010423b8aaa 0x1a548098c6a8043 0x11f602686ef08f7) (w 0x238428182b91232 0x182407644818a26 0x156c03f40ed8ab6 0xf5c4ee83da80ff))) (q (q (w 0x2e43c2855b06d6 0x293a1ebc4310492 0x180c1eb8c5504a6 0x94e19483230862) (w 0x37fc66584250171 0x2e46a087b287af 0xf6e2ad857f0096 0x842e5836107ad)) (q (w 0xf5e16088a686c3 0x2e441b5912519dd 0x25f412080b90222 0x271c4a5850d20ca) (w 0x2d5401082e505e6 0x90600082630862 0x2f040e58d671fe9 0x16c03087b70ea6)))) (q (q (q (w 0x38c2c38d01104a 0x154402688e2890f 0x38c1208431090e 0x140c28285110902) (w 0x1206160889e8483 0x275c56389dd0075 0x3ac3d787b10f6a 0x90612084808077)) (q (w 0x244c05c860320c9 0x28143059064890f 0x424344898172 0x3b401084891376) (w 0x94c000891281db 0x3b607180ed064e 0xec01089bb0911 0x141403f877d131e))) (q (q (w 0x3b446984310a22 0x90470485050a22 0x273a01dc8df0572 0x1fe4858919099a) (w 0x235426689cf11c5 0x286c4eb822e81db 0xbc1e687af1792 0x2f3405c8a050616)) (q (w 0x14442828e8d0efa 0x3b5c17980e30042 0xec076402f84c6 0x841ed836081db) (w 0xb3a120c5110a0a 0x20642ef8bc1135a 0x10942c38bd5104a 0x28d2129c6030ab6))))) (q (q (q (q (w 0x1ebc167ca1b1e3a 0x3a343be8f35131e 0x180c120832904a6 0x144428285031226) (w 0xd82129c00101c6 0x1444282802f0ab6 0x94c017c32701c6 0xd8616088a484a7)) (q (w 0x39cc7188c0f015d 0xa5430181ab0482 0x144428282c1115e 0x94c1b083270002) (w 0x2be01d82b901da 0x27b466584270f0d 0x3b6193855b1bfe 0x34c40d483791eb5))) (q (q (w 0x3b439d8a050f8e 0x841798115164a 0x22c41938ed712fe 0x251c160894f03d6) (w 0x98c2668001139e 0xec05789151246 0x1444282849d0572 0x1fa421f89b68077)) (q (w 0x2f046b340af8df6 0x1ed40cd40ed8f6e 0x6a63a587511436 0x6ae23c90411dad) (w 0xc9c19f87430241 0xc9c0d5889e8483 0x98c76384d1219e 0xae405788d311c6)))) (q (q (q (w 0x220410c80be815f 0x156c30886d31996 0x2bc01d40bf864e 0x18346ff403b8a06) (w 0x100a0d5c55b0842 0x209441b8881196a 0x3cd41678ab684a7 0xa5628885051d1a)) (q (w 0x3a3414a8f350481 0x9040234379864e 0x109c17987868483 0x18346ff85cb1996) (w 0x8601082950ab6 0x237c46a85d711b9 0x140c01d80af0002 0x1d441178874852b))) (q (q (w 0x1e7c38b8a1b13ae 0x2fc6988e8d0f32 0x25fc0108111022a 0x7ac4588263064e) (w 0x864a38915129e 0xde43d689791a61 0x1444321855b0096 0x7ae301832704c6)) (q (w 0x7aa1bcc0851105 0x22ba0f5c49d0732 0xb0400081eb005e 0xb0401088e311a6) (w 0xe6415c84cd139e 0xec0578001052a 0x3cd459e40218a06 0x108405f88110b0e)))))) (q (q (q (q (q (w 0xc9c76885270ab6 0xbcc17387868077 0x277419f83430522 0x28f4440887f0f6e) (w 0x16ec60240af8aaa 0xc9c7628dff1032 0x7ae37d8b5c817f 0xb5402642918042)) (q (w 0x8446b4295936e 0x253c5ed847a85ab 0x3862173d1530d46 0xbce2be83f3136e) (w 0xab41798c6b11c5 0x8e405342f3a2a6 0x27f420c8cfb1106 0x2294193839d04b6))) (q (q (w 0x180c218835d0572 0x42be88af114e 0x130c022855108d6 0x10c40c98586808b) (w 0x20940288d62814f 0x10c4053858706ce 0x154426188d500a3 0x35d42628045068e)) (q (w 0xb5c06688df05e6 0x454c15684c319d6 0x116281829105aa 0x2bc74080bf0075) (w 0x98c4f683270356 0xec6ba89228077 0x1a8c4a382e7122a 0x454c2a8800102ae)))) (q (q (q (w 0x9ba01dc2b90a06 0x229a053c94b0bae 0x80a057c8af0bae 0x18419387b71766) (w 0x161c6808913104a 0x2bc46a84310bae 0x29c6ba8551098a 0x33415c80350076)) (q (w 0x130c675909905ae 0xa4402288d722a6 0x8628180210002 0xee8c3834f0f69) (w 0x26dc02685711ba1 0xec49940458fd2 0x22a417a8ef3008a 0xb0419a8a8d1182))) (q (q (w 0x140c86783630572 0xc442fe82088077 0x1344e386ef18d6 0x22f2053c001136e) (w 0xb0444e802f0572 0x29c0ed85151192 0x8446b85030076 0xee02280a6805f)) (q (w 0x8341118d7502d1 0x33ac6c582c1014f 0x4017846b0986 0x142010c5030042) (w 0x237c46e88d50bae 0x15442618001113e 0x334156834722a6 0xbe45b8ceb01fe))))) (q (q (q (q (w 0x2dfc1a98c6b0e05 0x2fc28d802e817f 0x15f42819153055a 0x175c02890aa805f) (w 0xbc4928949129a 0x15441a380cd017e 0x454c15684c319d6 0x91c000857d0a06)) (q (w 0xbe01088e10042 0x235c028cced11c5 0x234a017c02f0a26 0x33ac15c80cd008e) (w 0x140c01788d705ee 0x8601088e10a26 0x1d2c0c18ba10151 0x7f409d8e990842))) (q (q (w 0x33446a806b1972 0xbdc8a98ceb0aa2 0x144c28b850711ae 0x235a017c5030042) (w 0x140c289802f1aea 0x11e3f588b4805f 0x235c6758f41113d 0x140c289851b005e)) (q (w 0x5a66198824805f 0x64e3db8753062d 0x193c6fd86050bd1 0x1ecc50d88511fb6) (w 0x9342188c570f5e 0x4320fec5db05ea 0x1ecc50d88511f7e 0x133a086c24d0f5e)))) (q (q (q (w 0x18146fd417782ee 0x17643d9810d10a2 0x373401885ae821b 0xc62f589970cee) (w 0x24ca0f6cd4f03da 0x33ac46b420388fa 0x2492106c503019a 0x3fc45982271aea)) (q (w 0x88e4a6893119d6 0x11f4023822704dd 0x55c1018ceb05ce 0x2354113889e808f) (w 0x80c65f88d28407 0x237c261846b087a 0x11c67584c5020a 0x11e46b85030446))) (q (q (w 0x146428481fd2329 0x253449888cb055a 0x249a101c0470a06 0x142415681fd06ae) (w 0x23340ed894f0a32 0x14640fe42238a06 0x299446a88b709ca 0x358c1c38dad055a)) (q (w 0x33ac07a800f024e 0x130c281846b1b16 0x33ac6c580a711be 0x140c000846b0986) (w 0x3dc47ed8a0481eb 0x286c212857f05b6 0x1eb43d7810d135a 0x146428482f5068a)))))))) (q (q (q (q (q (q (w 0x24bc5da88c1049a 0x80c01d822301ea 0x84281820d008e 0x11e0068001005e) (w 0x2384281847d11c5 0x3d402c889e81eb 0x3d607a843d0282 0x1d4c3da82530815)) (q (w 0x3d446f410d8ea2 0x227415d833481eb 0xec4668059087a 0x145407a83331192) (w 0x84281804708f2 0x2382023c00d005e 0x166017804703d6 0x130c6758d8b014d))) (q (q (w 0x3b1a053c00108d6 0x1bec01840f589a2 0x140c37d81ec8063 0x1ac086813a83d7) (w 0x7ac470410d8bb6 0x7a4086889c83d7 0x76c1b180f50a2a 0x7ac199803b219e)) (q (w 0x34023805908f2 0x862818021005e 0x236a017cda911b5 0x2e6417040479b96) (w 0x43670380598e02 0x76e0a387011a7e 0x236c0f4c56b0555 0xe9a0f5c2ad22a6)))) (q (q (q (w 0x15b42cd8ab905c6 0x235a0fec6f7014a 0x1bdc74341eb83d6 0x8428181ea8407) (w 0x836266868683d7 0x88e21e82bb1221 0x36a2123c02111b5 0x2a5212dc2470992)) (q (w 0x9be301833120d6 0x108c2028f551f39 0x9be2ec826f0ac2 0x9ba148cccf067d) (w 0x93482f83230652 0xbdc137c8df11aa 0x6947f842ab913e 0x12419488810bc6))) (q (q (w 0x93482f8f7f0662 0xbdc07188df0bb2 0xd5471b8a7e8093 0x237444f82ab0092) (w 0x15442b5856707b2 0x1262648001093a 0x286c4c0835b1fd1 0x3bac09587af001e)) (q (w 0x3dcc61481bf068a 0x127444f80e304de 0x237402484c905ee 0x14347ec40498002) (w 0x132400081fc8257 0x1240fec8e3034b 0x147428585031b96 0x7ac010825b11c2))))) (q (q (q (q (w 0x44844694049848e 0xbdc46f81eb849a 0x76c15d800111ba 0x132410141db8a06) (w 0x1240bc81db11c6 0x91c12d88e10a06 0x1a2c70482908093 0x166c2a888e305ee)) (q (w 0xf6415c844f0726 0x13240a3870100b2 0x80e15c88d283b7 0x446e88df17ea) (w 0x1240ed81fd03b6 0x140c12d88e1048e 0x29e05388d68093 0x17cc35f8677173d))) (q (q (w 0x115a0edc6fb0062 0x1a640f9863104ae 0xc1457e81e104ba 0x51c1ec85f1089e) (w 0x2f437e803b0002 0x13246d488e083c3 0x1e2408641f391b6 0x1bdc2b681a50b36)) (q (w 0x40840f9410d8992 0x1240108503014e 0x232421e88bc814f 0x132c05e80c2834b) (w 0x10f411840bd8dfa 0x78405e8a91125e 0xc9c0a040bd825e 0x113c2cd85510522)))) (q (q (q (w 0x51c380805907b2 0x7a415640c389a2 0x24bc0f9d15303d3 0x7f421e814083fb) (w 0x24b2061c68b0186 0x23843f380c303e6 0x2f646d8001017a 0x43405e81f31265)) (q (w 0x250205ec2c111b6 0x23842688ec70446 0xb04000893f128a 0x231428f88e10076) (w 0x28ec2d2403b8a06 0xf64470844f0a3e 0x51c380805903c2 0x16601d84d10a06))) (q (q (w 0x30e406832710b1 0x16415d81a511a6 0xbd435a83a4828f 0x251c46380e7049a) (w 0x238c0008059028e 0xb04281803b021a 0x140c02480a7017a 0x144c49640218042)) (q (w 0xc0411a403b9292 0x10844e68f648093 0x11942318fde80b3 0x2f65318d88814f) (w 0x1843898ff50615 0x3b409d907f0222 0x1d4c3db843109ea 0x23f2073cb59104a)))))) (q (q (q (w 0x4ec10d82cd016a 0x69c0b0834509ea 0x2d617a80db067e 0x263c6408ce70b05) (w 0x1d443a987b5104a 0x275c40d909e81db 0x48c00180b700e2 0xe01b872f0e8e)) (q (w 0x286c4eb822f18b5 0xdc001898f0f5e 0x38c076813b1fba 0x40544eb8c5a8007) (w 0x10a422e40719036 0x455c2c48f290432 0x20945908a3d067e 0x1d4c4bc89ad0f6a))) (q (q (w 0x2de19387490ea2 0x33a44ee84290b11 0xcfc59f8bc90f6a 0x1622076c3271b6e) (w 0x1ed44128583026e 0x1d2c3a887531302 0x10843db823a821b 0x2cd45718ae110e6)) (w 0x91c2f70d16 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,172882219708898739892581000439450946568217),(2,1148541613527793821),(3,348491517981192893463843736415967293112476),(5,61146779985817827149733313980473409580),(6,102),(9,5172640880746787761782233992839193),(13,2324537475458849349653),(14,7140250064340488503568605601013780),(15,8539151965798574574467002615013401),(16,14429167669),(17,16174981321),(18,3210003715043230949396),(19,6715186868710013722677),(20,16175079625),(21,572025875844210710),(22,117659958190103),(23,16980312160),(24,9335137989765051621417),(25,7416298264146329247796),(28,77380661308244735986737297),(29,9298194957618987671645),(31,6287722781242281955199821113606148),(32,11806997171149904248886),(33,17181712468),(34,1148557009375428823),(35,16174997600),(36,11363757328498583478292),(37,96718751551125146785382453),(38,140204712902876),(39,68010194880092555298668597),(40,132505581297790),(41,968391031362994228),(43,1387177408398270484),(44,38387896242242555669504073),(47,257509664014224383753630941189),(51,4686036006801745813524),(56,874013476202552426884661174278),(57,65287787225962336526418065),(58,4868332968815122207110636991185031),(59,14295834777),(60,110510717607976),(61,7231862353554964619397),(62,58492684724692180905938662918667444249),(63,9335020875280932208694),(64,34155954762189319702913049),(66,110510650499112),(67,633901773564531379452405776424),(68,4503227309703474267309133080502280),(69,15089778950056423038980),(70,118211795402847),(71,1072094462027980937174175784985),(72,314470925933356878179521175577),(73,71334740861516989099909265),(74,1253428),(75,10920981455022487576612),(76,6896328775943940990410314647511046),(77,2324537475458849349636),(78,9335025395928023670917),(79,9445746397715669622944),(80,16979255381),(81,314466089861098488447522545689),(82,140203840512219),(83,3800412130787126206533),(84,1878069771338424340),(86,17114529916),(87,8486403077402335715352),(88,54504919637412299927881258994663759942),(89,4685909891720541708343),(90,435612610697536555673146194331872943906841),(91,84931724737822168038432821),(92,4169369527510876241969),(93,14564368408),(94,37783433282875301598502932),(95,623994323614154302250219544773),(96,14906410395327604817961),(97,38387195184879868917915677),(98,126033911278583508199702534),(99,77380661434344426041958613),(100,172882219972599778625799881980870020767764),(101,14564384864),(103,423386195674996755),(105,309516143240260355626199490585),(108,563003286044172317),(110,391859900516638745),(112,130875665854789306477371414),(115,279803768724151299460170981396),(118,2576106207839370853632081523843076),(119,25388475337673277540712452),(120,972895731307413637),(121,1441214007326769169),(122,139104395911321),(123,86321663098932),(124,972894630990553235),(125,124826276857168573766492182),(126,139104395755708),(128,972895731307454597),(129,12987016787981905879119),(130,117108525670534),(131,117108525670452),(132,1265581320588156950),(133,4612194975766372753428),(134,1265580221278158901),(143,255041944849045820856086970372),(144,93694924242954495960981525),(145,38388006895682649974022185),(146,118210923012243),(148,6247237191708650112672660593999878),(149,3991987215448883062765640287931933026549047300),(150,123709354025161),(152,6003850750833714470338859465105429),(158,3579060210201847570461),(160,1253430),(161,517290349306787930545568838176837355405360),(162,8377363106487111451337596804186152),(165,1148557009375387700),(167,563003285842878534),(168,9408807868623234850973),(169,21104030014091578054018139993095249940),(170,479164097896686301396210441323106590203922),(172,37783101264013718066749465),(173,1148536662705512544),(174,38388006967723750129573908),(175,15384854802590412783621),(178,116551789518869),(179,2535556245424212792756328995127304),(180,106691540742475527535894536),(181,36907332309399765847870073426743565012320506658820),(182,224858516987950),(183,8052371654595078839079812725096469),(184,563000536660877332),(185,84931650977870220683026452),(186,77380661308244735986761873),(187,64987179102553213584441489),(189,123705863938064),(197,563012082338471996),(198,9408875425917187055816),(199,11073388584),(200,11074052136),(201,130870905684991652304928774),(202,1139528917520195732),(203,9408979012007151460502),(204,774709854475821097),(205,792374715751518958206014890004),(206,563003286044237884),(208,4612122901679660310548),(212,84930359593183523646119956),(213,4685936918815461417022),(214,128452537793670347789828144),(215,311998673001157324991556165652),(216,1148557008100081716),(217,487786762452263782043571429401),(218,4381532852078428487447195391696921),(219,38085332565777943988895771),(220,4612068857383009550348),(221,63145591211940777074078479154420432956),(222,139100906020916),(223,100065759109161),(224,9335137985368885076020),(225,2576173062949459788438932363116566),(226,15975443351874444894249),(228,139100905775156),(229,122414069795498687861932036),(230,9335025395928627650612),(231,7711175923657333063702),(233,7969952822025367101492),(234,7969952820925855989812),(235,7140101464690489066198192198328345),(237,1139543211640266793),(238,124825760307802113252712527),(239,34155954870293305093595158),(241,11879620648),(242,1069614349676064391340579192861),(243,8264825944947502260245),(244,1013432526470570197),(245,55010810828472432416227369),(246,77380587593326031226183721),(247,8117526769662610022441),(248,633902377990588220569183027253),(251,1148557009375273012),(252,13577312602188096708653),(256,911216960371609822567739047981),(257,442408),(258,9445877012551230136485),(259,9408979020804721049789),(260,860291444220592181),(261,9334737104521325355032),(262,17181630665),(263,972894630654926900),(264,572025878327255093),(265,572025878461530165),(266,47152719159955102896660521),(267,1022576860013929463193937829926),(270,115465624213968196416708655),(272,13577312602188096593959),(274,13208337187766832455727),(275,34155954870281757134102548),(276,623994324093756107127457480757),(277,6247237189592697886953732162265092),(278,1148550411231813822),(280,14227914836),(281,945824578020921707974638534718),(283,314470925933356871582451408921),(285,6490685539258469394116162760384553),(286,13577312601638340780073),(287,277325772619590373231991144497),(288,4685860351023451136053),(290,4685864854623078293529),(297,15938558894019246301263),(298,132503030849576),(299,132503634845841),(300,3468379729264097042452),(303,1139537163924963430),(304,37783101241481974692257812),(308,9408924968811823866001),(309,1531277205459083284),(310,1148536116775346377),(312,123709488275657),(313,14363033724),(314,3925350398936232487344904848179921076623654918),(315,77380661308242536896782496),(316,172884213875458014761597854124991433457668),(317,15384998935372755279892),(319,89464532510094128935411720),(322,93096180449829071236800532),(323,37782326446705681499455508),(325,572025878327296055),(326,45037098975620703600418857),(327,4686036001304187674665),(328,572024229194088508),(329,38459999267896462570816092550082410473740334080017),(330,140204712886487),(332,38387896273771601955577897),(333,4650222623862814055677757141945646512653877252),(334,1072087508416986776079123554312),(335,93393688993309356171108393),(336,279807698175895012607363719185),(339,31133049903827740552192025),(340,59485447827562119218148078881163542566),(343,3992003552159614616567580258142218239395119108),(344,9408920465211928338615),(345,508960090515537937),(346,68723436609558),(347,12617996332615961337863),(348,1499176),(350,792320011858181396235859337245),(351,9297978754047796494389),(352,1253416),(353,123709353959577),(354,765085332285332760028214951989),(355,59489200073338491438781840408640299028),(356,15385147560757058314260),(359,8457987659622369636435012406910996),(360,71946229990064425484256049839284043780),(364,10330559527381406785553),(365,1720444884227964975),(366,34155733486834873408847880),(367,7674552683927042113669),(368,123709756727496),(372,222105442828317),(373,14094753694022233456687),(375,1711436584052023349),(376,1711436584052023325),(380,6896247073412763711274038831153177),(387,524947026748403106550892535833),(388,954848893110493205),(390,68727060791341),(391,3468379737511575101460),(394,34155733401252737667211269),(395,792366254635728108021811920902),(396,96723363809130960600244248),(397,1085484618385784856),(398,279253416688271382),(405,1711436583985127484),(406,1032552009625782555438439956524),(411,1144053407936053374),(412,1878069770600489013),(413,38387564205347329960124464),(416,38387564200847577482494000),(421,139104395690148),(428,2213848002167801323525),(431,1008927826794635420),(432,100059182333976),(436,498224729159432235607303138732326305308713),(439,122416283436329223074136068),(442,4650192679014545312837061555430286757042733060),(444,7416275740093831118864),(445,8855256880339204448310),(446,4612077878327904739357),(447,139648245415990),(448,2109625638609076444636702149255176),(450,7379269648765816676439),(452,59489200162473197688741451840937623593),(453,959366786456289334),(454,8191327264457945718919),(455,14020088505352818434077),(456,13023964319322235707412),(459,140203907621077),(463,1711436584387829820),(464,1531271707766267929),(467,9445881521099331322062),(468,6267574083974059259697620790468649),(469,1585320401457307733),(471,11363757329598632009769),(472,1878068120661958733),(473,1135024217777578132),(474,13208377720165357707305),(475,17181712585),(476,3837359664329499680776),(477,9371959420870940672028),(478,562197982910791166730115368522131565879337),(479,4021795574921199829041),(480,122103721638093511576616982),(481,426024),(483,4612122909927339950125),(488,224306412503116),(491,109955994943512),(495,14020088505352818696245),(497,9408979020803177111709),(498,4612122914324648206384),(499,129660688737417497971761177),(500,4132561616001506328620),(501,67707778903647234107318293),(503,14955579715357439198443729642529849348),(506,517249969199400696251725309579028420984836),(508,765085332285332756179924254773),(509,7969961830873889316999),(511,76171182027723709994508341),(512,1387177408666705940),(515,279807698175818439868155240473),(516,14906365357681660993574),(518,4685981958111276752969),(519,4169428065508529610774),(522,1144052859925168344),(523,633902377621630835392587038910),(533,1720444885033345071),(535,31133049957863237821300743),(540,812186592599899355134134648836),(541,1013428127953821748),(542,4685981958108659228713),(546,123709689569425),(547,8892339564757392293904),(548,1144046810798473288),(549,139105067212964),(552,6896274308698090881428603099471892),(554,8302007721202883371144),(557,633902377621617325143594959038),(559,1032479775828377674835174998060),(566,119697676230356389088313404),(567,631425893449107672498288910496),(568,1148557009375330480),(570,1148550410560045108),(571,1000348640986259650151614300164),(576,327704),(583,572025879400980528),(599,15790975927630359339028),(604,17114603673),(628,1531276106215890964),(630,3449173),(634,3579082725447514112020),(637,563003285104361501),(646,34156250045217882449068076),(658,11363757328498919055401),(663,1139531116745236676),(672,15385147559110341468186),(690,4649007398023202455628),(701,140204712763580),(710,38388006963242140734758953),(712,8782498778083925624519510183788548),(755,1010273924621924162409415147564),(756,4575283472122610548780),(798,176478126571600),(813,26297272838395678129823769),(826,1153054009718055057),(831,89462466222551896017911816),(841,1720444884026351671),(846,175925887311889),(869,26297162171439285639913479),(874,1139534415213011077),(881,68725181423645),(898,11437445226701668032534),(899,213856219611140),(900,216055242866692),(903,1139532216055480524),(905,222652312633348),(907,224851335888900),(908,2793753),(920,3350793),(924,213861052039244),(925,216060075294796),(926,1540282755446136851),(927,1085491220154228896),(928,7261830578286269596025549368918039),(934,270242367599198228),(936,3514649),(937,3547417),(938,34156139369251541321482288),(940,3318043),(942,3514653),(943,3547421),(945,3252517),(948,3252519),(953,2892073),(956,3547433),(957,1013430327178879126),(958,222657145061452),(959,139103053717710),(960,1441220602986995729),(962,224854020571180),(966,175930249445405),(973,15385147558008749203492),(977,25692699239116721896062996),(978,1585336894333083677),(987,3547457),(988,3252549),(992,1013428673615740952),(996,1139543211977023664),(1003,141304156881049),(1005,4685909891718528278550),(1009,1819630179841384489),(1010,47834460495901),(1011,138548934582325),(1016,26297272838396777641328665),(1026,762589200042650530363560067078),(1030,1387155418165714973),(1033,4649011904371877331020),(1035,562996686222655517),(1043,1148541615004664012),(1044,9445881522747390509238),(1046,3383655),(1049,3481959),(1064,3481969),(1069,270245118056202276),(1077,3394583752915957219336),(1082,1261037034399662085),(1117,968389374981496855),(1144,111225344864155832655675433),(1148,2213848007114865426452),(1151,623994323245169848737755209778),(1155,436899197473169428),(1156,17181614152),(1193,12618036868861838114889),(1194,12618036870511105556559),(1196,562984041973194790),(1198,29319919527911915526496276),(1200,1540282755446382614),(1201,114860497212371975625351241),(1202,1139534415614607388),(1205,3468379737509561810952),(1207,11363577188362450542617),(1208,9408812373322977894598),(1209,3383639),(1212,3383607),(1213,2547993),(1214,2287643992258225815572),(1216,3416445),(1218,1589839394113216572),(1220,1139543212849496240),(1223,1819630179841876021),(1227,1153060609606951132),(1229,255041945365640239257001074710),(1232,4686035996358532849689),(1236,1148557009375371469),(1238,3383679),(1241,11363757328498918924313),(1242,1387154318519672857),(1243,140204713017564),(1244,1067469668241768532),(1246,119302649348120),(1249,1013431976379195542),(1250,140204713058492),(1251,140204712886460),(1255,17114833112),(1257,257522661221276443965124845590),(1259,3416405),(1262,3514721),(1263,436900847075950640),(1265,257522661221262924919569956886),(1267,16980385993),(1268,9335025395928628043977),(1273,2693494877130267500564),(1275,571987392601653286),(1279,2292184663154700393794777030926374),(1281,226505905651792),(1282,3320765255823988736044),(1284,3800358072196891090951),(1285,1139528367697477686),(1286,140204712829129),(1289,21476401200),(1290,9335025395928627650708),(1291,121510330744989),(1292,972890232944377992),(1293,3416373),(1296,3579091736498750930966),(1301,117111478583444),(1304,1445725306757038142),(1305,3137857),(1307,3579082728199984545812),(1308,3514709),(1310,1720444883154198590),(1314,139103053660317),(1316,222105241501740),(1317,31435023117833409453539336),(1320,279803768539683866969412804633),(1321,118207768879236),(1322,85838345315539249942134796),(1330,119861063303365),(1331,14020097521897922011165),(1335,279805582297442758076450619465),(1337,13208364209916567248966),(1338,972894631594893460),(1339,8377269068686498840691419730460694),(1340,1783478785128718412),(1341,6715317487940734992405),(1343,972891882211803145),(1347,14093884496544566927454),(1348,1135039062661013700),(1351,279245718563242001),(1355,15385147558008749203476),(1356,1396185707164614694),(1358,209464548884521),(1360,14130701413602044952646),(1362,3837202016899514548232),(1365,117112150016204),(1368,13023838211936069525533),(1369,999917329071644804),(1370,12581147876616525348872),(1372,9445881502405955821775),(1375,38387195238940657773371433),(1376,17114529888),(1377,1724930340168548422),(1379,3449161),(1381,31435650392705809278091272),(1382,31435650401713008532832264),(1383,1153061709319880926),(1385,38387896201690914952200230),(1391,3449129),(1393,4612235510914415722556),(1396,1387141674270367780),(1398,178676679950412),(1399,2576175537922622588514282166984740),(1401,279805582112943788293202976836),(1408,139100905914525),(1409,38387564200843729929707537),(1411,563000536660877337),(1413,118209782145156),(1414,3121495),(1415,3514711),(1418,3320765255824928448516),(1421,3579091739247999860806),(1424,1396185707164639270),(1425,8117346605888185802900),(1429,3800421132487614603289),(1430,99136086640987943144570948),(1432,1711436586065436741),(1434,1711437685778513980),(1435,9445872513898264248477),(1436,4612172460519632535612),(1439,436900847075967036),(1440,3481897),(1443,11363757346091440709657),(1444,34156213174254881468891177),(1446,77380661380312225092722871),(1448,17181630677),(1452,1585329197751697481),(1453,4612100396326377136148),(1458,563017030878797872),(1459,100061396803607),(1461,31133234447846165530722324),(1468,34155733401264832295256072),(1469,1711436586065731629),(1471,17181614281),(1478,1261048031395127301),(1479,218254266122244),(1480,217707194990636),(1481,31131979875570177766735876),(1483,228700096462856),(1488,4132561614353581309996),(1489,1139520663330652232),(1494,1391682107537244198),(1495,1499188),(1496,34155733495824480477560849),(1497,3547447),(1504,3547445),(1505,1035945576267300947),(1506,563003285439946777),(1507,8855401035659521876039),(1509,99135717629532080812924953),(1511,15385147558010427047996),(1515,34156139369260889183748144),(1516,141304357945456),(1517,141295700902000),(1518,11843318661460032880688),(1520,99139185693982980500168729),(1524,11363577184513824161817),(1526,1139543211104600252),(1530,4686036006804967055413),(1531,17531416839961858464342022),(1532,3481929),(1534,3449113),(1535,255041945365640247503338283028),(1536,31133160660864922755940356),(1537,9372026932528314458153),(1538,1860056471401062438),(1540,3579082725447514095624),(1543,1837530776884428881),(1544,16980386005),(1546,2287643984011888607240),(1547,871606505891877943168431743005),(1551,1261038134985170951),(1552,111225861386506744732450857),(1554,2629913),(1558,108203546837467422681391177),(1559,1153061709319880894),(1561,130870057134768111030018056),(1563,9335065929974743187604),(1565,1585388572453380169),(1566,4612068869479248314397),(1568,1720444885033402430),(1569,1135007172124975158),(1570,9445881516150320775340),(1571,1135033560404377661),(1572,1135017067729715261),(1574,309519165997544756919897989124),(1577,12618144960200965808201),(1579,175929444237353),(1580,1080990367828746281),(1583,572010485097603134),(1585,1396149973036507155),(1587,108202698242201285109932073),(1588,1585336894333083733),(1589,140202699579596),(1591,9298167940976609992911),(1595,9408812373322977894601),(1598,11437373169107428777991),(1600,1585329197751640141),(1601,1261048030589820950),(1602,1585335794821406800),(1605,1148557009375445182),(1609,208915598639163),(1610,1261054627659587589),(1618,99135754491495030974652441),(1619,14094897809210108289103),(1620,175930384293947),(1622,25389360799404313821626372),(1629,222105241526313),(1634,279256163923705876),(1635,279256163923689480),(1641,1445725305884565583),(1645,1153060609002537147),(1648,4686035998008136097852),(1651,1824027674583752780),(1653,120960709206164),(1654,140203907539157),(1655,31435023117833409453522952),(1657,16980385876),(1658,140204713017532),(1659,31433842382079911780335624),(1660,2292169806060729590862042806558728),(1662,1585335794821480533),(1665,981902929958609095),(1668,7969961828125110313095),(1672,3800308532600855928854),(1681,4686022494356415168604),(1682,1720444885033402462),(1683,17114734808),(1688,1396172513025081391),(1692,1711436586065690677),(1694,4169401061504159547433),(1697,4665489063924366819391797042790548),(1698,4685936918815998140441),(1702,13208377720165357969481),(1704,34156213156237184021954608),(1713,972895731307823254),(1715,1441321209106374676),(1718,14093884491595489370191),(1719,1842020078028251140),(1720,423386198627786759),(1721,990910679573217349),(1722,120960709206217),(1726,563003285842878486),(1727,4612194978516762697788),(1728,1711543788650594349),(1729,115465033918153988346667033),(1732,1387141674270367764),(1734,10330568524685056909337),(1735,12544222866020157857817),(1740,8117540287063193264261),(1745,1387155418031472669),(1746,436896997912944662),(1748,16980386008),(1749,1950091627557437460),(1750,972895731106570390),(1751,122060220833942),(1752,140204712902846),(1754,972894631594926228),(1758,17114603736),(1760,1013428677710028948),(1762,122060220833927),(1765,16175079639),(1766,139104396001444),(1778,990910679572783251),(1783,14093884491595690663998),(1785,3837107434709196111889),(1787,11437553330685045284889),(1789,13577312605488242360361),(1794,1153060609606950973),(1803,140204713058524),(1805,1315075283132653581),(1807,3210116305033915244569),(1808,314470925933356879279032705049),(1809,6287802009404685512048074960191492),(1811,1837528577726980174),(1812,17181712597),(1815,1711436585126035509),(1816,1842018980395655174),(1817,15385147560759206117436),(1819,123709689569481),(1820,9335025395925070274581),(1822,1153061709319749852),(1827,51509349549918676902354817181729046532),(1828,15385147558008279416877),(1829,131957436235919),(1830,3210003715043230982169),(1832,34155991763780352061521928),(1835,118211795820692),(1836,28412966764657727445843988),(1841,1585320401322975249),(1849,1787975784867209222),(1852,28412966764657727714304022),(1856,37480131907821365780660252),(1857,819740898182479925),(1858,1945624866401779772),(1860,628928550730809070446285496345),(1861,1139534415213011092),(1862,1837521980522930254),(1863,31133049917338539434254358),(1864,12819284141),(1865,12618036865012607426579),(1867,487303126885849985666127102890798314111020),(1869,25692699261630871540932613),(1870,1540282755445891091),(1872,12618036865013211799574),(1876,906265805156997957200971751477),(1880,140204713033950),(1881,7464233777429770646554098381996108),(1883,4685743240939995267094),(1887,38386900045993434027507756),(1889,886468440103921425847780302921),(1891,16980517080),(1893,1157541660789178452),(1894,31435871731111196889522201),(1905,1585329197751574557),(1906,1819630175345106985),(1907,1585320400316342301),(1908,13208364209916566986790),(1914,8322211925),(1919,13503521126143398363185),(1920,27203967239142594794635270),(1926,11437445230550093045801),(1927,38388006967746290587762736),(1930,1819630178901917751),(1931,37783101318059662709833774),(1933,99136086636478846428848196),(1936,15237433991081509568537),(1937,1261037035473543173),(1938,89464680084040121072164881),(1940,12987079838376689000521),(1944,119860794826897),(1947,31131795439656287464644612),(1948,31434764813864688064708633),(1949,4612091385279905505326),(1953,15054128493344745832477),(1954,15052980062794308763721),(1957,886468435344661454830715985993),(1958,14093884491596093415511),(1960,25388807397082652290990086),(1961,314473646385412919117069566022),(1963,1585320401457242185),(1964,38387232159432809294143496),(1968,1387177408666705956),(1970,14093884496543895789647),(1971,59485062437019034444321240645766553604),(1972,2140043011473245519876),(1973,1315075283132653589),(1974,1787976884513071108),(1976,210015244632123),(1983,14093884498193834369118),(1984,812186592599899358982828531782),(1985,13577312605488242360365),(1986,1585320400853246025),(1988,8276134276314787336632057165553712),(1990,222109872152620),(1991,990910679572783237),(1994,1842001386330562566),(1999,1012738319093439253095324467204),(2004,1720444884832075831),(2007,972891882211803271),(2009,423386197285609491),(2010,124825649627337670323806215),(2013,4169292956419257212948),(2015,1387137825308483604),(2019,3800452665380647936007),(2020,17114603735),(2021,128453054316015210472013865),(2024,1013431976379195590),(2025,1062973771504853198),(2033,108202919607636518030991401),(2037,139103322218702),(2038,3800421137435417001991),(2041,2535531480880623379406947543465988),(2054,88520953921552),(2055,14362312789),(2057,1153060609606656157),(2058,1589821251701121029),(2065,4612077861835095908377),(2066,15090697706924220538905),(2067,1842018978516606982),(2068,83568722632727),(2071,1000371018179327176932072497205),(2075,85772108210197),(2077,9371648634557662142485),(2078,29319919527919614859599897),(2080,1139543211104600125),(2082,17181515929),(2083,15053106167432971141196),(2084,841883854916015369390571855892),(2085,4685981958111478079561),(2086,11474266673745844420628),(2087,945894393560867997995703713862),(2089,7707625168553632337382071972773917),(2091,4612240023311276949550),(2092,11806479219254102499369),(2093,4169428084752130891798),(2095,38388006967746290587762729),(2096,31133049917337438513209366),(2100,32946770778245046251143196),(2107,8265145769249046364316),(2110,1148541614467752086),(2111,10330505474288394600455),(2112,69521204585161854402232454),(2114,175929444237329),(2116,1072093856163118581907668148249),(2118,11400479697453019504660),(2123,37782363340203724858834988),(2126,1824004580007124998),(2127,1585329197751697425),(2130,4169292956418183430161),(2135,9445746397715199426713),(2139,990909030104375492),(2140,1153061709319626942),(2147,314465485176818752197870370822),(2151,139104395911369),(2153,1769943792292634630),(2159,4612194984565083177001),(2162,1585335794821341257),(2166,309519165554831903600538984484),(2172,4169459609948582821929),(2174,945824577910272770929064509484),(2175,38387195238940657974698025),(2176,17114603721),(2179,125732122554547016065908743),(2184,1499160),(2188,572025875844210717),(2190,1135030266232430748),(2194,1787969185918369801),(2196,139104395894985),(2199,140203907539145),(2200,111225787599515054718165033),(2204,122060220833990),(2209,9335034404227595763913),(2214,1013431426824708302),(2217,122060556394709),(2218,1148557009375445212),(2219,175930383720496),(2225,123709756711113),(2228,4649088447971208904753),(2237,1010278768700028940587551522845),(2238,102762089251001896586608646),(2243,175930383761463),(2255,4169401060404647936060),(2262,8486457093106046279701),(2270,1139530016226721846),(2276,1387155418434150425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2608010 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162209bcf3703b1 0x11cc03941479562 0x48422840739a86 0x4861938b210356) (w 0xdc41b58c330189 0x398c56588251036 0x176c03484330496 0x1e6c0c1832c818b)) (q (w 0x2f043af80b4834b 0x41240258d6c834f 0x3534759404b88fe 0x12c45780af0c06) (w 0x214423f866f08c6 0x1d4c4eb882d135a 0x206c40c881f0f6e 0x28dc2c48349104a))) (q (q (w 0x1c2025c0e30862 0x275c090813b00b6 0x209440d8bb30ea6 0x12a038c4f50b12) (w 0x235c000804b960e 0x322090c89f0986 0x2352064c0e3049a 0x8740ec41218242)) (q (w 0x309411d419f833e 0x48609088de83c3 0x11fa0f9cab50909 0x1d244eb882d14e6) (w 0x21ac09d839b0e96 0x48609080ca83fb 0x2fe423f80a71949 0x7cc3a5874f13ae)))) (q (q (q (w 0x48447140a780d6 0x39c48641218042 0x6245f441f38572 0xdbc0fc86730eca) (w 0x275c13d885108fe 0x207c02d83a31782 0x30241a688251036 0x7e62188a3716b2)) (q (w 0x130c46f802111ae 0x35341df83448433 0x35fc571839f0cd2 0x20b417782f71c5e) (w 0x206c40c87b71302 0x44968b59104a 0x86210ec43101c6 0x235444f84c302ca))) (q (q (w 0x9340b440cb8196 0xb744a34169844e 0x18040fe80a68433 0xb942bd8c6b159e) (w 0x1bbc09d874b04f6 0x38c10c80e300d6 0x462c806b11ae 0x1edc5098c2e814f)) (q (w 0x16246a888250c02 0x22c4218824d03fb 0x316426186ef014e 0x5a45ac40a78002) (w 0x8620b4c06b125a 0x1ac0b480e3044e 0x18f418c416987fe 0x39cc4c0846c8433))))) (q (q (q (q (w 0x7641b8836b0ee2 0x76612682f716f2 0x862111ce490f31 0x29c1ff843102d2) (w 0x23540008c590986 0x132409080cb11b6 0xae448940a78042 0x285406680e70197)) (q (w 0x1edc05a88c708d6 0x2f043af84310ea6 0x44a38b59104a 0x252c025892d082a) (w 0x12e2be8001128e 0xd9c3bf8d731659 0x43c5638d631b5a 0x10c45ac84f5103a))) (q (q (w 0x2d601081f308d6 0x48645e82371199 0x65449982371219 0x175c05a41218242) (w 0x36c15c8120816b 0x29c02580b5019a 0x38c0fc404b8042 0x105446f80210096)) (q (w 0x12e44f857d014e 0x2d602580a7139d 0x37c8cf809b21d9 0x252407382f7061a) (w 0xbdc54b409b9226 0x2d6440d80e7122e 0x2cb41b3897081cf 0x33424b834714ca)))) (q (q (q (w 0x2d6440e8ac701ce 0xae404d85d708d6 0x8740f9409b8002 0x38c07341219262) (w 0x8415c809b0242 0x4053804b031a 0x2342c1404b816a 0x2a5c09a881b021e)) (q (w 0x12e02588de811b 0x2a5c3cd801b067d 0x1624412881b0f6e 0x229400dc2f7061a) (w 0x22cc21880210572 0x12e02588b1016a 0x462c846b0369 0x10c40358c088137))) (q (q (w 0x26e04d88d701c6 0x63405ac6ef018d 0x227c04d88de818f 0x39e11183c08137) (w 0x29c010809b0095 0x29c017804b91aa 0x353482b8e2e8137 0x1e6441788731a62)) (q (w 0x2f454b8bc10cd2 0x48617b826300ae 0x33406d83bb19d5 0x4108894b0242) (w 0x1a1c38182030243 0x2b0446f889f11c2 0x84053804b0136 0x656583892c82d3)))))) (q (q (q (q (q (w 0x24320f9cb071265 0x6540f98bf5160e 0x65647080010572 0x22d415c8bf51149) (w 0x40108195115e 0x6560b4809b11c2 0x6544588b07125d 0x5a404d88e10042)) (q (w 0x7ce583892a832b 0x36f445641f99b7a 0x23840b4819503f2 0x12c05380210136) (w 0xae45fa890a82d3 0x36a449280011242 0x247c6de8923124e 0x5a602580a702d2))) (q (q (w 0x1b5429b81e91565 0x11ac46d8c37032b 0x15ac8a681e883f3 0x484108894e83d3) (w 0x36c0a941218042 0x245448c88bd1226 0x33408588de8433 0x48410c8b0b01e2)) (q (w 0x36bc7e8853906ce 0x236c17081e922a6 0x29c01081f911c2 0x4860b480010096) (w 0x2c2c5d987051149 0x33435480f110e6 0x238418181530d16 0x14dc0878367113a)))) (q (q (q (w 0x454c6d78fd10a72 0x22bc45688b103d2 0x22b445a82e10002 0x12c05380210242) (w 0x9ec5cb40f182d2 0x54e07182f50243 0x26c4708b0711ad 0x235444f80f10042)) (q (w 0x12e02588da8137 0x1bdc22d82b1037d 0x26c02580010ada 0xb04025c0a702d2) (w 0x29e1d48d888137 0x34078c43d11c5 0x51e17a814682d3 0xc9c17b81c51d09))) (q (q (w 0x5040b4809a838b 0xbd48c341698096 0x5a60b488de83f3 0x42a581f10af5) (w 0xbdc05341f18dde 0x358c6da8367019a 0x3c6e2812718d6 0x29e268846b0202)) (q (w 0x3c3421a81ad0f39 0x177c87c893f1126 0x392c16982df19ea 0x20a418f800f0c02) (w 0x42e455c838d1d62 0x7c48098a4518d6 0x1a543778295016a 0x13440c68c59024a))))) (q (q (q (q (w 0x2d614b824d0002 0x29e00680a711c1 0x43c38980e70545 0x3ac0ec807300ba) (w 0x403445b80cd01ae 0x51c17b8171110a 0x10c446b88e1018a 0x68c131824d18b2)) (q (w 0x2d405388dd11b6 0x462c812509a2 0x4fc0cb405d8282 0x4fc04f407388de) (w 0x27e37b856d20fa 0x1c1d3817904ed 0x1ebc4c086a90d12 0x238404f82f720b2))) (q (q (w 0x1bdc22d831f00e6 0x1344000805d0ada 0x12c010816911be 0x2d42003c8d50136) (w 0x104489c404b8e06 0x14bc3bf91431a06 0x11ac4f483571aea 0x24444f405d899a)) (q (w 0x238c003805d11ae 0x24ca039c8db001a 0x1052048c951178a 0x1ce00384cd00e6) (w 0x174001c0031219 0xae41b0807f1222 0x127400383990042 0x2464001891080ff)))) (q (q (q (w 0x1fc02582b9114a 0x1c1cc849d00e6 0x46b445740038042 0x12e1938bf502ba) (w 0xd1c039c08508a9 0x19ac84284831136 0x286c05e8a390f5e 0x24cc4b780e30f26)) (q (w 0x1fe17b804b116a 0x222a04dc2b91219 0x120c1a380730572 0x421407182830ce6) (w 0x13b44398bc10f6e 0x238417b8b3510da 0xae4452409f9b52 0x26e04f809a814f))) (q (q (w 0x26c04fc2b91231 0x36a4470807f014e 0x4010800304e2 0xe46f8007099a) (w 0x285c89c80bf0925 0x1334056407f82a2 0x15440c88ab28137 0x19042ef85850b6e)) (q (w 0x206c43983451c5e 0x15c54b8bc10f5e 0x33450b87e70136 0x273c72b83571aea) (w 0x1fa05ac26d099a 0x9b426689cf1f92 0x2d446d407f88d6 0x2f1446b40b59f92))))))) (q (q (q (q (q (q (w 0x273c05fc8e1017b 0x250a062c0b5099a 0x273c7e480c503e6 0x8444f80b5099a) (w 0x58205ac0070006 0x1ebc3ae8345036e 0x36c0d082c9095e 0x1b2415c807f117a)) (q (w 0x235c04d830d05ee 0x244203fc09b178a 0x3f2403f809b8572 0xc01080b5014e) (w 0x3eba001c8df000e 0x133450b810518de 0x1fe6ba83571cae 0x235c30185d90191))) (q (q (w 0x1c0c02e800d113e 0x237c2be84cd0d0e 0x238c00380030042 0xbe266802e80bb) (w 0x238417b8a9d1669 0x1c0018021005e 0xbe47188df00ba 0x1f9c470826111bd)) (q (w 0x15f472b807f019a 0x2fc26686870dde 0x17626686870dde 0x1bbc4a0810b11c1) (w 0x1334343910107d6 0xa3472b405d80ba 0x1a1c37788e105ee 0x2e4c154407f899a)))) (q (q (q (w 0x260464986a90656 0x35c07585e1105a 0xc3486f87ad0f5e 0x1fc454831904c2) (w 0x1a1c37788e105ee 0x445785d9099a 0xc017805d1162 0x31aa001c0070042)) (q (w 0x1e641b383bd1432 0x362454b878b0752 0xaec07888d2805f 0x176160800d11be) (w 0x16c401f85a718cd 0x61406b8979105a 0xc343d685df0302 0x1a7486f885b04c2))) (q (q (w 0x98c2ec824d110a 0x1e6a01fc2f70346 0xd6c3cc807b0302 0x5dc0878a530e0a) (w 0xfc041802f019a 0x1dc46b88e105ee 0x23743eb81410bb2 0x1334343805d0dde)) (q (w 0xc46f80010582 0x45f2001c021000e 0x84447140078fee 0x3b1c15c88d311c2) (w 0x41044a4402f8986 0x252c49682110482 0x184663403f8002 0x176499832701da))))) (q (q (q (q (w 0x1d2c40d8a390039 0x1744b7827b0f26 0x3b4499401d84c6 0x98c00e80e301be) (w 0x6ac8128f44803b 0xc9c05b807118be 0xbdc498895101c6 0xfc00e82e517da)) (q (w 0x7624e802f0406 0xae417282411215 0x246c5e2892517da 0xbc24e801d124e) (w 0x19ac3068fa8803b 0x28e483f847f22fa 0x1e2c3c989ad0ea2 0x46e5893f050a))) (q (q (w 0x17658388e0807f 0x24ac0f3803f0135 0xbc00e8945123e 0x252200ec89f1b96) (w 0x4ea017c94b0246 0x1084035895d03c2 0x36b42988578807f 0x43c67588cd1b5e)) (q (w 0x23464180cd01b6 0x238417b8123021a 0x130c763846b1b96 0x372c46d801d11aa) (w 0x1ac01f8c0880e3 0x48203dc165007f 0xb9403d893301c6 0x1c400e806b17da)))) (q (q (q (w 0x24c4071803e80f7 0x7403d80910246 0x197203dc8d500e2 0x1d2c31182d9088e) (w 0x151c299827b07b2 0x17ac0ed82e51602 0x54c46286fb17da 0x372c495891f00d6)) (q (w 0x1ec49581e700ba 0x227c00e8dcb00e2 0x82200ec0030042 0x78c2db405d9d22) (w 0x41dc1f683f108e2 0x1884580805d1916 0x1145f685eb040e 0x11615c8ced0afa))) (q (q (w 0x1764968bc51291 0x1166768045017d 0x368c11581d11dd1 0xf9c3c982891f7e) (w 0x4ec0358921117e 0x9ec3a5882f1e46 0x81c184860111ae 0x2fb42f583e305ca)) (q (w 0x1140df8ced0002 0xc00e8ced017e 0x227c00180470042 0x433c01180be803b) (w 0x8c6e581f2808b 0x433c010804511c2 0x7644f8003003a 0x244c010c58d1291)))))) (q (q (q (q (q (w 0x234c14788e0808b 0x3d415d88e3008a 0x349c16086330002 0xe001801d09a2) (w 0x3d4a00ecb0f12a9 0x3e7a023c3730abe 0x3e3416781870ff6 0xa2405c82671e1e)) (q (w 0xbdc1fc91c90506 0xf443be846101c6 0x37ec00f884e80e3 0x13546e0401f849a) (w 0xf447ca8e5880f7 0x206203fcd711b4a 0x29e47a1876b028a 0x1848928d6f0e26))) (q (q (w 0x146408b811319de 0x294421880db20c2 0x5cc09a408386da 0xf4402d8f95011b) (w 0xdb40a78da51496 0x44947ca816680b7 0x53c2ab8a7907a2 0xbd473c409186da)) (q (w 0x7742128a028137 0x1d341329168814f 0xd1205ac8f9198a 0x204c4b040b797ba) (w 0x196c3c5837312e6 0x2e677a82f7168e 0x20bc5e081290b85 0x30f413d87f70ce2)))) (q (q (q (w 0x38c181851f0742 0x21d205fcef508c2 0x35bc7ca806102e6 0x35c428b83d100fe) (w 0x1a2c2ac8ce100b2 0x3e544ae406185ee 0x3162148e8107a2 0x31462981931005)) (q (w 0x35c44b58acd0226 0xee41b68ef50ab2 0x432062c06b0bb6 0x1ac6418a4b0afe) (w 0x146c086813a8193 0x7ec3c240e781b6 0x10ac65483451c4e 0x26b43da8b350d4e))) (q (q (w 0x1d2c3a487511302 0x41a435340ed8d16 0xfa2078c68b166a 0x2a5c05487b51ace) (w 0x4ec3a587511436 0xc8c7b440f585ee 0x2f2c1e786128203 0xd443cd85231a4a)) (q (w 0x60c2f289ad158e 0x123c3d687af0f62 0x204465d87e31f1a 0x3e5438988410f8a) (w 0x38c06f80d121a6 0xa44194832301ea 0x3d634582f71ae2 0x38c09d82cf0e95))))) (q (q (q (q (w 0x43617b81a8820b 0x35bc00a80170f45 0xbdc082810d026a 0x14741e8846101c6) (w 0x68c4f14015960e 0x3c04579410584c6 0x16044c28a6e821b 0x2b0c36641218862)) (q (w 0xdb42ed8acc8247 0x1a60348433024b 0x6e28d84310035 0x386c0a6850902c5) (w 0x3940af87630512 0xc8412487131722 0x1cf415b8759064a 0x25cc78a833f068a))) (q (q (w 0x20643db8bc10ebe 0x10c42c388251036 0x25c754412785ea 0x1cec2f488410306) (w 0x21444ee88f11dce 0x13ec05b897915be 0x1eb43d887b30f6a 0x10c462b824d0bba)) (q (w 0x36458d409785ea 0xadc7a840d98a36 0x90c22f41298e7a 0x2cfc4ef881b0436) (w 0x3bd417b85130756 0x51e7b68b90827f 0xbdc4c0829b179d 0x536289817101d6)))) (q (q (q (w 0xe020a8c87308d9 0x1df20aec5db06da 0x21f481789630656 0xbdc3d9886f0fe6) (w 0xcf45198c4082bf 0xc0c28d8ae282c3 0x341c288de82c7 0xc46c88db11c6)) (q (w 0x3482588de82cb 0x1edc3a981a682cf 0x20e0418b59104a 0x2212093cd3d024d) (w 0x8e412880550156 0x5fc2098d511ca2 0xe9c300841d0a06 0x1bbc2a88eb1009a))) (q (q (w 0x1b2055c4310d2a 0x3e2439580f3049a 0x30bc38b8707063e 0x11a44da8601002e) (w 0x254c7a58f1b08ce 0x25cc4168ac710a2 0x207c01b87b71782 0x2b344128819103a)) (q (w 0x2ac2c381df014e 0x341b685d705ea 0xc37788d90862 0x132053c8df02ca) (w 0x29dc2a888191876 0xdb434a86ef03be 0x29c45b40ab8bae 0x43e416040a791aa)))))))) (q (q (q (q (q (q (q (w 0x36c4758831f0c02 0x3cc2a8812681e7 0x2364053816505ea 0x154469e41278006) (w 0x3a0c16080f302d3 0x237c0b280a7024e 0x235405382bb116e 0xc46c40a791b6)) (q (w 0x6e00d88e081e7 0x34f42a98557012d 0x59436482f50036 0x22c200dc0a701e6) (w 0x49e81180978582 0xc9419080e5028d 0xea44ac8d89075e 0x49c62c81a31d1e))) (q (q (w 0x25345e383030a36 0xc131801b128e 0x6e00080a701e6 0xefc428850d0c99) (w 0x207c34785e30bc2 0x155c2c481631672 0x175c28d81210aa6 0x244c48b82bf0862)) (q (w 0x4079801b122a 0xe445ac401b814e 0x22bc4a480db0a36 0x10c404141278002) (w 0x1702041c2970bae 0x143441688510442 0x206440f85571e2e 0x19a434785e30bc2)))) (q (q (q (w 0x53c59c85890242 0x22cc181851b02c6 0x49c1b685d70106 0x3b9c04840838862) (w 0xb2408981171036 0xc5e3906101b2 0x22c406d8001128e 0x3cc00d8083129a)) (q (w 0x22dc00d82bb014e 0x305a00dc8db11aa 0x1d443a987b5104a 0x22d2041c9191b1a) (w 0x24cc04180a780ee 0x154c2ab8559129e 0x87c0f240839dea 0xbfc12c897d0ea6))) (q (q (w 0x393408c8d8d05da 0x6141ac40d981b6 0x4ec0e38288824f 0x20643a98bc1042e) (w 0x49c6b78f43104a 0x51e2ec80db1cb2 0x3ee09a80fb0e91 0x348c412866d1b55)) (q (w 0x110455541358b06 0xd5c1e490b7089a 0x222c04281350a06 0x180c17a82b3028e) (w 0x244c48b890d237a 0x3bd406d80d91232 0x1dc10540858002 0x366000800304be))))) (q (q (q (q (w 0x180c1938a3103f1 0x24ca09ac0d911c6 0x22cc160843d014e 0x20c00081351292) (w 0xe2c45240a79dea 0xe64053890d026b 0x3644a440a79dea 0x21405340d98002)) (q (w 0x237c00d80f30106 0x245c506890c8107 0x21677a82f51c9a 0x29e5ec8b7f125d) (w 0x2b20a3c0771165 0x3bd4056c399137a 0x3cc00d8083010a 0x35bc5c7917a8107))) (q (q (w 0x21677181170226 0x315c3a687b513ba 0xbd409380db049a 0x277c08b810082c7) (w 0x26c0678165967e 0x58c4a785590146 0x5ce17a82b9024e 0x22ba0bbc2bb1169)) (q (w 0x804502417f80ee 0xc8c3368373085a 0x3d34543904f0c9a 0x5fc2ec83410c06) (w 0x21440bb855905b6 0x1ecc41689ad1436 0x93462b87ad0f5e 0x235c15c82f50002)))) (q (q (q (w 0x61c03b88b0830f 0x5ce77a817311ae 0xae40b18ef5014d 0x3bd40b980ad02e6) (w 0x20e079801b0106 0xc0c8118ce11231 0x7fc04540a78a36 0x10dc2168c0f0032)) (q (w 0x4f448381b9050e 0x6628d830301d2 0x22e45a91191149 0x299c0c08a2b1265) (w 0x3343d789810f36 0x146c181826118ae 0x253c1458914815b 0x93440b80ac81d3))) (q (q (w 0x29c04582c101d2 0x212045c51b0606 0x245405a8a550022 0x408c073881b0eba) (w 0xc0c06d82c9095e 0xde41e440118a36 0xe3a042c41f086e 0x1614439855720a6)) (q (w 0x15c40d83251782 0x146c18182c90342 0xfdc33e8fd2814f 0x29d424d83d307aa) (w 0x21405380cd0766 0xb0445286a306ae 0x21416088a8810b 0x25c00c8399137a)))))) (q (q (q (q (q (w 0x391a042c6c90022 0x28ac496890d076a 0xbc40c0827d0cd2 0x20b44c0879b0d52) (w 0x3943d687af12f2 0xc3440b80cd01aa 0xc0c126826118ae 0x1dc47f40978002)) (q (w 0x25c48a88b104c6 0x22c3648011010a 0x146c351801b0006 0x75a008c0f30106) (w 0xae4164874b1036 0xaba03bc0db11be 0x20b44c086a905e2 0x5fc3d687af0bb2))) (q (q (w 0xc3406a80e50bc2 0xae4130821518ae 0xc0c000801911ae 0xaec45840198a36) (w 0x3cc00d80770032 0x75a008c0110106 0x1ec43da8bfd13ba 0x4445b401998ae)) (q (w 0x3044470401191b6 0x1de2af8f168037 0x20e001802d20c1 0x242a042c0251225) (w 0x3cc0428083004a 0x20e06d82f50002 0x3bd415c8fbb1745 0x36c17a857d11c2)))) (q (q (q (w 0x3eec15c408581e6 0x4aa045c0db05ea 0x286c7df89b30802 0x14843d687af105a) (w 0x42c62b805f0a1e 0x248415c8c59049a 0xbd400080850116 0x2fe421c408581b6)) (q (w 0x4ec6b7874f0f8a 0x31640358127017e 0x2f1c83081170572 0x2144a389391246) (w 0x400180db0106 0x33ca041c2f50022 0xc46c88e11dea 0x9e013800c810b))) (q (q (w 0x135401382c10f81 0x22e3f288d6804f 0x3afc8274027804e 0x178c2f0882d135a) (w 0x93462b8b650f5a 0x417c19483230d16 0x29e17a81ea812f 0x143c78b832112b1)) (q (w 0x181430386a91a72 0x21cc6338fe30cd2 0x3540728591106e 0x68c14f85250506) (w 0xe22056c2f504c6 0x1ec421a82932262 0x260450d87ad105a 0x2d63d988510f5e))))) (q (q (q (q (w 0x111429a8827215d 0x1bdc26a817d02ea 0x2d605a8780817f 0x246405280bf1116) (w 0xdb405380ad114a 0x22c17a84d5001a 0x4042802718b2 0xc04188d90022)) (q (w 0xbd404b402791aa 0xbd405a408b86da 0x20b402482c6812f 0x29e3d78a1b0f5a) (w 0x437c0dd823d20ad 0x15bc2cd85030d52 0x33403d83d907fa 0x20b44c08851014e))) (q (q (w 0x315c3d687af0f66 0x29404b8883088a 0x135417a88b50dee 0xc46c808b06da) (w 0x1f9446b800d0576 0x462c800311b2 0x9c46a80850572 0x9e46f80830022)) (q (w 0x9c00889e711c1 0x244c1be892c80f7 0x4cc08c80408107 0x2a5c02a87510f5e) (w 0x140c03983c9095e 0x458c02783571c6e 0x10618180db025e 0xb0c4528bf50f81)))) (q (q (q (w 0x4079804102fe 0x1ec013801109ba 0x2fd470f89328083 0x2464122890c80ab) (w 0x20c6de830300aa 0x22ba02ac4dd0002 0x238a039c0010582 0x1374041cdbd17ea)) (q (w 0x3cc02a807311a6 0x1ec01380110082 0x6fa020c2b911be 0x10401380110586) (w 0x244c88c894a80ab 0x24cc14f880c80e7 0x1b8c486408597ea 0x3cc6de8073010a))) (q (q (w 0x253a039c4dd0002 0x387c06188b102b6 0x251c49c8915125e 0x4001805500e6) (w 0x4401384dd0afa 0x13a02ac04100f6 0x4bc06d82610a06 0x13e181800102fe)) (q (w 0x19c41338c011ecd 0x20b450d89b30092 0x1eb43d7850f0a42 0x36c3c6805f04c2) (w 0x44442ec824d0606 0x4401380f3009e 0x46020807b00aa 0x1ec00886e311ad))))))) (q (q (q (q (q (q (w 0x57a008c8b711be 0xcec2ae8f171f96 0x103482f83290646 0x9e2ec824d05ee) (w 0x10626b809d03dd 0x263c74e8b8d0e25 0x20643db875312e6 0x15646b88587104a)) (q (w 0xe1446d40498862 0x2ac471404f801a 0x2364006804f0232 0xb405540558006) (w 0x13c00680551232 0xae446a800311b2 0x70a016c8e111b6 0x2d9c0ab80fb1c72))) (q (q (w 0x135c4e782b911c6 0x13e00188d911b6 0xf2485b867d1511 0x238202ac4d706ae) (w 0x44006802d009e 0x11a400b8708805b 0x2b1c4a987671e36 0x206440e8973028a)) (q (w 0xdb45668587006e 0x1202027c4310bae 0xb940b4402d805a 0x1244a589c7009a) (w 0x10449040498002 0x1262a280010092 0x235202fc36d14a1 0x1514024805f0082)))) (q (q (q (w 0xb400188d90022 0x1266cc81ee8083 0x10646d804111c1 0x193a02fc37f1169) (w 0x26dc53b85df1096 0x41402f86950dde 0x9341b6904b0862 0x2352039c5d90a8a)) (q (w 0x444de85450092 0xc46c8ef5005a 0x3efc23b407b8082 0x18c30380ef0e26) (w 0x57408d829f13fe 0xdb412681a3023a 0x3b0c61740638862 0x212c18f8973105a))) (q (q (w 0x15442ef864f0eaa 0x271c02689b705ca 0x1cc031805f0dde 0x176403d904b0862) (w 0x440ab8545001a 0xb412688d91dea 0xb6001804111b6 0x2382020c1471249)) (q (w 0xc139402d805a 0x235c00d88df005a 0x6e00188d91dea 0x19140588b3115d9) (w 0xdb4301868b1e36 0x10342af855d0bae 0xb642587cf10ce 0x285a026c04f03bd))))) (q (q (q (q (w 0x1541e290810706 0x41ab80f900f2 0x45c048404f89ae 0x10c46bf805b0226) (w 0x235400d82f70bae 0x13202ac0f3001a 0x3446a81df0232 0xc02780f300aa)) (q (w 0x236c00d86a30022 0x28847ca8f44809b 0x4641878a091b4a 0xf1c5c8405584c6) (w 0x37c0688b8f0122 0x9450482a7056a 0x16e17b82630232 0x62026c04d11bd))) (q (q (w 0x13400d80f305ee 0x10a4565401991b6 0x6446f404d8a2e 0x3d82039c0bb0033) (w 0x89419782491ed6 0xcfc1a28f150336 0x1f3c3db8bc1105a 0xbdc1b68f810fb2)) (q (w 0x1ee439d87a70efa 0x154c0c58a790ec6 0x10c417b85590aae 0x23542eb847907ae) (w 0xc46c88db001a 0xa0a03cc01b0032 0x2f044b98ae90252 0x1ee13187d90f9e)))) (q (q (q (w 0x1f1400b873100d9 0xd45968f81075a 0x3e3c452800f00f6 0x10c423c81570572) (w 0x145c15982c11bca 0x4841b685d70a06 0x441eb82f7001a 0x6446d801b11b2)) (q (w 0x13c03980790006 0xc00d86a30022 0x98c0318e8e802f 0x3444f81570282) (w 0xc46d801711b2 0x235400884790032 0xecc066810a8033 0x1a8c02485030a86))) (q (q (w 0x4400b801909ae 0x3200bc8df0036 0x6c00b84d50106 0xc15c890e8033) (w 0x18e00080ca806b 0x10ac7b88f8317ed 0x26b47da88510b8a 0x3c4016886f105a)) (q (w 0x157430185d706da 0x167420f840d0abe 0x2c0c206817b0aa2 0x27a016c57d02ae) (w 0xd4031802d1b7a 0x4423c853905ee 0x6c00b84d50032 0xb415c890a805b)))))) (q (q (q (q (q (w 0x126a00cc4810032 0x1ec40668ac717c2 0xb621a9085214a 0x15442ce841f003d) (w 0x5ec4718603081a 0x11e429c82f7005a 0x1bdc01c8884803f 0x135429c802d003e)) (q (w 0x235417b800118b2 0x4400d80f3001a 0x66200fc019002e 0x19f47c785b11646) (w 0x8a426a8539092a 0x3c2016c0ff02f2 0x14e401640359302 0x1a8c00c801f113e))) (q (q (w 0x6600880170036 0x1a8c0088003009d 0x6402480190036 0x4400b853909aa) (w 0x6608c802a802f 0x2daa00bc01711bd 0x11841318f6d02de 0xae02e893e803f)) (q (w 0x62443885e307bd 0xbdc13582871472 0x19a474b402d8a26 0xf7c35482ef0bc6) (w 0x1fec3ff89811066 0x2bcc1a485d705ee 0x118453785530862 0x19a43a040398a26)))) (q (q (q (w 0x1f3c4c0882d0d52 0x3a8401b83ad0fa2 0x7c0168e310072 0x29e41e887630ed2) (w 0xd241a685530aae 0x11842898af314de 0x175c1b6843111ae 0x6c00b88d505ee)) (q (w 0x3400188d911b6 0xb600b88d6803f 0x43401b803d03b1 0x255475080d70aa6) (w 0x144c01c817114de 0x2364218802d08c2 0x6c0008c590006 0x236c00f88d5001a))) (q (q (w 0x3afc1b98f52803f 0x1a2c230851d212e 0x6c00b80bc806f 0xf608c80b88073) (w 0x142c28e812f0096 0xe446d4049960e 0xb4473981508073 0xc841928c7d0206)) (q (w 0xf9413187991036 0x3ac15d89130672 0xb04126817101ae 0x144c17b8001115e) (w 0xb0401c889e8097 0x128c08f84a0809f 0xbdc3d78c5680bb 0x20d400e8c4c80c7))))) (q (q (q (q (w 0xdd471983df0656 0x18c23082f71302 0x17640b880d701d6 0xb4289804b009e) (w 0xe6401c88db11b2 0x237c00d8003003e 0x1024037867e803b 0x1dc4396869d1c46)) (q (w 0x1c4c38487af0f32 0x98c7f681a3029a 0x35c5e282f708c2 0x124469401f81d6) (w 0x30b201cc57d0002 0xa0c0af86711066 0x38c17b82c500e2 0x180c583850b0a3a))) (q (q (w 0x126230868b008e 0xb400682b90071 0x3cc00d801d002e 0xe615c8360805b) (w 0x24ca016c02d0901 0x147401e404ba202 0x101a01ecb070a16 0x44c78084230c0a)) (q (w 0x38c1b6899b17fe 0x38c285842f11aa 0x3446b8b0708c2 0x316400d801701e6) (w 0x2352027c001005a 0x5c00688d7004e 0xc46c802d0036 0x21cc0a18952804f)))) (q (q (q (w 0x164440a880310ae 0xa7c08d8f6d075e 0x9341b681051d36 0x235417b826308c2) (w 0x235c0008c590afa 0xc46c8027001a 0x6c00b801d005a 0x18e0a0889e804f)) (q (w 0x235a013c04f004e 0x5c079800d0092 0x440447140498036 0x740138049009f) (w 0x58408e82788093 0x3adc28e80d701d6 0x244c0e28067064e 0xbdc00088af0576))) (q (q (w 0x30045504067849a 0x99c75f90fd030a 0xa0c7df82890ce2 0x180c2ec868b07f2) (w 0x93478783230652 0x3afc2a0406d85ee 0x5242f0882f00da 0xddc3ac8b490b7e)) (q (w 0x19c413388051f1a 0x180c2ec82831f7e 0x93478783230652 0x441a036c2f707f2) (w 0x3fcc0c18b7b1302 0x1a2c28e8047006e 0xc8c19485d908c2 0x35c17b824d1e1e))))))))) (q (q (q (q (q (q (q (q (w 0x1dc610403781d6 0x26b44288f7f1e9a 0x1b2023c86710de 0xc8c0238b35006e) (w 0x235c0338f0f0652 0x171201bc24d05ee 0x11e60083ef0c0a 0x11c1e5851d07e9)) (q (w 0x164441b88730656 0xa0402b818501ae 0x98c0d1829f0a4a 0x252c0bb85d91232) (w 0x12c3e08179000a 0x137402488d9006e 0xbdc016824d004e 0x440ab80010006))) (q (q (w 0x237c00e80170036 0x68c5d68056800b 0x156c02c401184c6 0x6e14b81be802f) (w 0x286c5a081370505 0x49c3a5874f0306 0x38c12582d91be6 0x209200ec06b0bb6)) (q (w 0x43942a88ae301c2 0xf4402a85170852 0x4641b68da51afa 0x22046c188da804f) (w 0x37dc3cf8b0f1766 0x112c4cb402d81e6 0x15440e78988806f 0x2cdc8aa862104aa)))) (q (q (q (w 0x41841b688b70a8a 0x1434a80f30232 0x3447188e111b6 0x138c4e74047805a) (w 0x11c024c9311266 0xb409780030732 0x11c48488d6808f 0x16c6be8054808f)) (q (w 0x4644a5894506da 0x9617b802480ab 0x345048f95004d 0x236c17b80f304c6) (w 0x40798055004a 0xb402388d71212 0x9e011890a804b 0x3ac471e861f0e1d))) (q (q (w 0x94469402d9352 0xf2012c2b90086 0x11e4488802b0032 0x3cc77a8bc50142) (w 0x42345a3403d8002 0x3cc4698ef501c6 0x244a012c2b9004a 0x1bec47080010032)) (q (w 0x10e0798005004a 0x11e1b6814f00c1 0x644868911004e 0x1bec38088e1007a) (w 0x10c0798005004a 0x246402a84488033 0xf400c8bdb1266 0x1c0437a86330002))))) (q (q (q (q (w 0xae40798005004a 0xd147b2823e8033 0x200c58787b710fe 0x3446008a21094e) (w 0x674345808d01be 0xc8c17b8ce10a2e 0x349a012c5590426 0x4bc0df402789c6)) (q (w 0x28c01f403d8032 0x7b201fc0db05ea 0x10e00286fb0a8a 0x3cc00c803f118e) (w 0x334c3f140558002 0x35bc08983d10e26 0x145c283812700fe 0x1544a4802f05ee))) (q (q (w 0x1b2400c85591ae2 0x38a2017c0f30002 0xbc49f80558e02 0x2482017c0050002) (w 0x14000802f0046 0x15e1898030805f 0xfe023803f0189 0x2f2c3f183dd0ef9)) (q (w 0x1d3c3a88bf90f6a 0x176c0358a4b0272 0x11e2af855d06da 0x27cc0938101198d) (w 0x16603580db05ea 0x640218e291189 0x16e02c80050df6 0xfc0238113022e)))) (q (q (q (w 0x1860798019005e 0x35c44b5811300b5 0xfc035836d00c2 0x16e0798019005e) (w 0xc5c02c80350f5d 0x11c0768113022e 0xbdc01f855d0abe 0x3d40898058806b)) (q (w 0x1ac01a8d7112d6 0x201201ac03f06da 0x2a443f827f05d6 0x2c3c3db87791782) (w 0x11e17b88030ff6 0x16c01ac03511c1 0xbc23c80050c66 0x59202dc0f30032))) (q (q (w 0x26c06780a3024e 0x22fa030c55905ea 0x6400291290086 0x60c3068aee80cf) (w 0x1c4c5248c0107a2 0xca419185171ade 0x6740938113022e 0xbdc012821319c2)) (q (w 0x1b62ac8925004b 0x19a012c5590049 0x3cc00c806100b6 0x184011806c80c3) (w 0xbc00c80050c66 0x247a017c0f300b6 0x16c017802300aa 0x97c015402f800a)))))) (q (q (q (q (q (w 0x3cc0008003007e 0xae2be802f0032 0x7d44ef85030061 0x944988f8d1976) (w 0xbc000892d0056 0x15640028633027e 0xc619180f30032 0x2774336869104e9)) (q (w 0x1ed466982911436 0x1c4c3f180310f5e 0x24b47e38fb3024e 0x40028633027e) (w 0x3cc00c8559005e 0xd6c10281988063 0xc417280fd0696 0x24c4765891b0d92))) (q (q (w 0x4496802b004a 0x14319813f005e 0x9607980190ab2 0x14460896500ad) (w 0x44c08b80588057 0x145f6802b20c2 0x449680f30032 0xbc012892b0732)) (q (w 0x18cc000892d006a 0x64079802f000a 0x431c02389528057 0x44c2ed84611dea) (w 0x344cd8bff085e 0x1ac015846101c6 0x24aa015c01901e6 0xbc002891b0052)))) (q (q (q (w 0x48a012c02b004a 0xa62af860d06e6 0x2d6c285802b0029 0x3401480e305ee) (w 0x942308ef50d16 0x119c7cf401581e6 0x10e43dd87c50e72 0x10844b98bf91d26)) (q (w 0x33bc3a4874f0852 0x1ac06d81270276 0x9617a836d0bb6 0xae03580c912d5) (w 0xbe6b7804d07a1 0x3cc00c80250019 0x22dc02188e0804b 0xee401740318032))) (q (q (w 0xbdc0a7802b024e 0x94018402b80d6 0x342ed836d0056 0xac02480f30032) (w 0xe6400a812f0006 0xdb400c85db0afa 0x2512012c0f3001a 0x236a015c93300aa)) (q (w 0x1400a802b072e 0x54a012c8d7004a 0x54471402b8a3e 0x8b430f8b4c805f) (w 0x14f42f680928063 0x1164134803107b2 0x236c45b801d110a 0x2ffc1a3802f0dea))))) (q (q (q (q (w 0xbdc5e2802b001a 0x1ac0128ef501c6 0xf400c80f3000a 0x6422489328033) (w 0x242200ac005002a 0x1400a86f50032 0x2f1446d401591ae 0x1bd446a83b71dea)) (q (w 0x1400c8015005e 0x3d44574401581e6 0x1f6a00cc2630506 0x236416080392052) (w 0x764718003002a 0x504012c015113d 0x236400e800d21fe 0x349a006c8e30006))) (q (q (w 0x34002802509b6 0x1564224401d91ae 0xc6c002402b800a 0x235c1608015003a) (w 0xc01588d8805f 0x229c89488b28057 0x2482018c005002a 0x5446c800101b2)) (q (w 0x381400c40358006 0x1a2450d87ad03f2 0x2b4c08d879912f2 0xc9c3ed8a9906ee) (w 0x98c00e8449157e 0x68c001801511b2 0xd400286fb005e 0x54020801d0056)))) (q (q (q (w 0xaec09a4019803a 0x7400c80310057 0x844a54019802a 0x8600286330002) (w 0x14010828f0891 0x5418d40318d46 0x64018802b000a 0x349c0178015003a)) (q (w 0x5400e89bd000a 0x154002401991ae 0x6646b801911b6 0x11e400280271169) (w 0x2364059857d0732 0x641608003002a 0x6943d78ee4803b 0x1c4c17b80050c66))) (q (q (w 0x39cc41d8e9b01ae 0x1b2c77a851302e2 0x642308263003a 0x9a00ec00311b2) (w 0x9e23c80050006 0x34013801d0281 0x3600c83990afa 0x8200ec0150901)) (q (w 0x5aa010c0051a4e 0xa3c2ed836d06d2 0x1b2c08d87131dea 0x3a6c7478f6d1086) (w 0x6400e846104c6 0x284010800311b2 0x7400d84df11b2 0xc00688db0032))))))) (q (q (q (q (q (q (w 0x112006c01500c6 0x18cc000894b0576 0x6405080050037 0x86012800311b2) (w 0x156459a8b0d00b9 0x35c17b846100be 0x3bd4289817101d6 0x64001801511b2)) (q (w 0x8400f801d0042 0x5c400680050c66 0x236477a8513003a 0x2482010c0190006) (w 0x349a013c001208a 0x7c15d890b09c2 0x5c401086f5004e 0x144c0068633003a))) (q (q (w 0x3bd4012800511b6 0x3600c800311b2 0x236400c80a10035 0x1401282c10006) (w 0x3ac28e8ff28037 0x440e28fed01ae 0xa401282c104c6 0x6477a868b08c2)) (q (w 0x234c001801511b2 0x238c01282bb0036 0x9400684df1a4e 0x3d5c3be4003800a) (w 0x1677387a519ce 0x411a006cdad0efd 0x1dec0f440118a2e 0x1417482bc802b)))) (q (q (q (w 0x227c0018094800b 0x6e00183c28033 0x14c1c383fb0789 0x7600184c306ae) (w 0x7e00e8001018d 0x12010c1951d15 0x94c0cf87a51dce 0x26b45a087b5104a)) (q (w 0x1d3c3a88753105a 0x33da002c5db0e92 0x68c67c8b791176 0x10c42ee824d00d6) (w 0x9e00e88d4804b 0x334087800d19d5 0x251c002813b1906 0x1ac0da88c9129e))) (q (q (w 0x7c23581cd004e 0x742618ec718b2 0x2442002c0030002 0x1ac1268f59175e) (w 0x247c4a2893f1282 0x7c62c80050042 0x4261801d1d8e 0xc00d88e10032)) (q (w 0x63c37f8036800b 0x106c3bf400d8006 0x271470b802d040e 0x242a00fc6ef0bd6) (w 0x86490891f1a8a 0x9e00181bd19b5 0x222c20f82570ccd 0x1ac5958069024a))))) (q (q (q (q (w 0x4640848c828057 0xae2ac802b1226 0xac49f8b2b1221 0x1bec5d78021004e) (w 0x304400085eb0046 0x388446f40218006 0x3cc4150888a8057 0x7542ec852f083e)) (q (w 0xdec48a84d706ae 0x15645d780031216 0x2252015c0030056 0x244c79881191762) (w 0xd5c0ea8baf0a5e 0xac490894709ae 0xae00180010ab2 0x93c016c06519ed))) (q (q (w 0x3cc408c81a31126 0x7545d7852f1222 0x24fc2ec84d706ae 0x40158941123e) (w 0x236a015c0031822 0x6c010802b02ce 0x304400288d90032 0x3a244a5402191c2)) (q (w 0x6c00f8927175e 0x7e00180010046 0x300c44d85d90059 0x14bc4e78f31129e) (w 0xc26b835703aa 0x7c08c81a311aa 0x273c48c401f8036 0xae00184d7175e)))) (q (q (q (w 0xc0158baf1215 0x2484506894a8057 0x7e000802b003e 0xae0018b2b0785) (w 0x7c0158baf11a5 0x236447080190042 0x446e8003000a 0x7e3018298800b)) (q (w 0x28f419f90e51e75 0x26b43da88250856 0x5c3a487510ea6 0xf845d040178d16) (w 0x12fc00a89c28043 0x10248728ce6802b 0x1ddc4bc8c0513ba 0x305409d81310ede))) (q (q (w 0x68c2ed8f59002e 0x2374001832700d6 0x446988d511b6 0x5e002801b003a) (w 0x312462380811191 0x1a8c193828b05fa 0x245462181ea8057 0x454c281802b1226)) (q (w 0x372c170843b03d2 0x400286a3002e 0x5e001801b003a 0x9446f402b80a2) (w 0x9646a88db08d6 0x24844a381b5127d 0x6d448a402d98b2 0xb4012890b1222)))))) (q (q (q (q (q (w 0x462c84c308d6 0x238c37b8416804b 0x446f840f063e 0xbe2618dbc805b) (w 0xbc48c802d1295 0xac0128015021e 0x400e801b002e 0x75200ac01911b2)) (q (w 0x5e0018357025a 0x76814836d13a5 0x8c012cb2b11a9 0x237400a801b0032) (w 0x140c27a40238002 0x19f453a90b7019a 0xd5c0ea841f1512 0xae00180050d46))) (q (q (w 0x315c2c182fb0015 0x3c843d688191096 0xc9478b824d0346 0x2e08c905b081e) (w 0x15fc008816d016d 0x2f5c0b68c0e8023 0x3c5c005801121be 0x416c207800b864a)) (q (w 0xac62c8923049a 0x40028d7d056a 0x6459580230232 0x1d2008c0150036) (w 0x41c007911d06ce 0x29d40e990b71d9a 0x2a244a0867d0bb2 0xd5c0ea8017041e)))) (q (q (q (w 0x235400180050d46 0x6459580230022 0x2a008c01b002a 0xdcc15a840f1afa) (w 0x248c48f8ecd049a 0x4426a84d718b2 0x6c00080051656 0x8c00a80190232)) (q (w 0x16469800111ba 0x12005c003175d 0x235c002c003175e 0x562ec801e8023) (w 0x1a4c0d18ca71dfd 0xcfc65d84090596 0x934423832722ae 0x15540104017a2ae))) (q (q (w 0x7e65385830b12 0x86634902507a1 0x21cc440801f0d49 0xa2c17d808f104a) (w 0x3604060401f8d16 0x260460f81cb1926 0x206c80a87b70ea6 0x1ed400b4023904a)) (q (w 0x1d243a88979135a 0x3ca47c2802119ce 0x3b8c58a40178b06 0x27746f78d8f192a) (w 0x1ed44d689d717fa 0x317c3d687af0f62 0x6bc126832722ae 0x351419b40218a2a))))) (q (q (q (q (w 0x24c410681f711b2 0xc00282311d96 0x236486788e08057 0x282a015c02b1dea) (w 0x140158917219e 0xc9c044402b8032 0x6c40048933072a 0xfc483b892906ca)) (q (w 0x2cac035867d06be 0x373401b85b70346 0x9c0e081c90786 0x3b2c48d893117da) (w 0x42be82311372 0x22fa004c003000a 0x7242db89270366 0x17ac0e0814b05ca))) (q (q (w 0x2364002892517da 0x1022013c0031dea 0x3a343be902512f6 0x1de4098402d8a22) (w 0xb400b886b104a 0x3ce408881151e02 0x68c2ed81ab182a 0xc9c62f806b1292)) (q (w 0x277400b402d8006 0xb94281833f0f6a 0x2fb437d81c1006e 0x140008327005a) (w 0x21aa00bc003004e 0x140c81d802d868e 0x70401b81c90b6e 0x144a88bed0bd6)))) (q (q (q (w 0x2f6c23a8003025e 0x2364013806b002e 0xc00d80091dea 0x29ec035802c8013) (w 0x7241e185b70a06 0x17ac37d81c1006e 0x2434485891717da 0x4bc002802b0012)) (q (w 0x7a004c0030032 0x7e47180178a26 0x2362013c0110036 0x2372013c027225e) (w 0x400d802701a6 0x6400488d30022 0x4ec38c84e8804f 0x1dc44c085e68057))) (q (q (w 0x4540988243204e 0x311418f8c15154a 0x22142b286750056 0x3e1420f84210aa2) (w 0x176c6428cfd1cc6 0x144c46e80230346 0x1274001806b002e 0x7c69386f509c6)) (q (w 0x15f4008801b11aa 0x24002812f0002 0x237c4698019004e 0xa5428181fc8013) (w 0x19b44fb40178dde 0x560d1824d002a 0x1bbc470401f91c6 0xc1e1820d003e)))))))) (q (q (q (q (w 0x427c3b98f24803f 0xae0018032804f 0x43c1aa8a7f19ed 0x11cc63b84b707b2) (w 0x342407b802b001e 0x10942a8856509ca 0x321467e8c81083e 0x93424e88850046)) (q (w 0x3e0018513004e 0x4bc81b8021116d 0x7c3518703001e 0x15f40d185d9002a) (w 0x133410683990c66 0x3e00180110786 0x27746318def02a9 0x1ed44bc89ad17fa))) (q (q (w 0x455c62f87ad0f62 0x237200fc24d064e 0x2362007c001001e 0x6c008900f01a6) (w 0x460048019001e 0x422464287f705f1 0xad42ab801b0046 0xec08c8d7d207a)) (q (w 0x97c49b8bc3201e 0xe640078011125a 0x640048001000a 0x45427d8cac801f) (w 0x4c18a8cf71262 0x24cc218822700d6 0x18cc0008c591236 0xc00a81a3049a)))) (q (q (q (w 0x1f64412807c8023 0x934040806b053a 0x6c62c801111aa 0x3c00486330002) (w 0x252a008c0050032 0x3164126801f002e 0x5644a4900f0036 0x4449689210862)) (q (w 0x18cc0008005001e 0x2646980090032 0x236a001c003010d 0x2604649400f8012) (w 0x462048cbb0f32 0x1edc5d984090679 0xf440b682331102 0x68c307860d0efa))) (q (w 0x4e28e850b064e 0x347f584430005 0xe00289310dfe 0x454047909d000d) (w 0x2a9460a82430022 0x3c06b064e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,231),(1,1085491213576601640),(2,213),(3,172884213692869284189462344301131476549657),(4,1491041),(5,183),(7,1835190),(9,21104030009139818044554172419499548713),(10,572019281995685929),(12,24),(13,40),(14,45943018532041835499937833),(18,7379161548077886939161),(20,4686022490507453284431),(37,1013426477880819796),(39,15101141118),(76,6896328775943940990410314647511046),(80,16979255381),(87,8486403077402335715352),(110,391859900516638745),(189,123705863938064),(280,14227914836),(332,38387896273771601955577897),(387,524947026748403106550892535833),(398,279253416688271382),(472,1878068120661958733),(475,17181712585),(604,17114603673),(927,1085491220154228896),(996,1139543211977023664),(1016,26297272838396777641328665),(1232,4686035996358532849689),(1259,3416405),(1351,279245718563242001),(1429,3800421132487614603289),(1497,3547447),(1568,1720444885033402430),(1672,3800308532600855928854),(1765,16175079639),(2020,17114603735),(2086,11474266673745844420628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2608010 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x3442006cdcb001d 0x12c3e483270472 0xc1188b2b1236 0x238446c81190142) (w 0xec404c4003800a 0xddc3cc904d13ae 0x4608c87f1054a 0x180433282390639)) (q (w 0xa945d988811882 0x24a438081a30232 0x5e22983270462 0x4601481a30021) (w 0x1a2c19388d908c2 0x5ec39f401f8732 0x2a3c4d088c70aa2 0x7c49b811901ba))) (q (q (w 0xc00280170002 0xc9c00c800f001a 0xc1c49440178036 0x18340098006803f) (w 0x2448e85db0532 0x6400f81a30d16 0x2cac0084007800a 0x1400f800708c2)) (q (w 0x237434583270032 0xc00d80170002 0xe00c800f001a 0x1646c802511b9) (w 0xc00d804f0002 0x237c0078019001a 0x5446e400391a6 0x238c000801b0006)))) (q (q (w 0x360078fc9000f 0x22bc46a80af0039 0x1c37b84b9076e 0xc00488db11b2) (w 0xe00680010036 0xedc001800d0009 0x6c00780070dee 0x588d30002)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h44 h58 h59 h64 h79 h92 h114 h116 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have good : Claims4 f s2608010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z2806⟩,⟨⟨Z183,Z3886,Z183,Z183⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z500,Z4041,Z500,Z500⟩,Z1518,Z2325,(R u124 Z3307 124)⟩,⟨Z883,Z1797,(R (R Z2456 u44 44) u64 64),Z3522⟩⟩,⟨⟨⟨Z61,Z3762,Z61,Z61⟩,(R u21 Z1142 21),Z2016,Z2841⟩,⟨⟨Z393,Z3922,Z393,Z393⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),(R Z3155 u117 117)⟩,⟨⟨(R Z534 u15 15),Z4107,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u32 Z1554 32),Z2349,Z3335⟩,⟨Z944,Z1831,Z2485,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1191 32),Z2044,Z2875⟩,⟨⟨(R u65 Z441 65),Z3950,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u124 (R u92 Z1440 92) 124),Z2251,(R Z3206 u122 122)⟩,⟨⟨(R u92 Z603 92),Z4137,(R u92 Z603 92),(R u92 Z603 92)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2372,Z3417⟩,⟨(R Z985 u81 81),Z1866,(R Z2616 u59 59),Z3637⟩⟩,⟨⟨⟨Z156,Z3861,Z156,Z156⟩,Z1235,(R u57 Z2067 57),(R Z2908 u116 116)⟩,⟨⟨Z474,(R (R Z3979 u15 15) u79 79),Z474,Z474⟩,(R u85 Z1493 85),(R u124 Z2269 124),Z3252⟩,⟨(R Z694 u16 16),(R u114 Z1757 114),(R Z2404 u15 15),Z3488⟩,⟨(R u92 Z1023 92),(R u37 Z1908 37),Z2767,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1105 85),(R u37 Z1972 37),Z2814⟩,⟨⟨Z191,Z3901,Z191,Z191⟩,(R (R Z1314 u28 28) u58 58),Z2145,Z3105⟩,⟨⟨Z505,Z4049,Z505,Z505⟩,Z1533,Z2333,Z3319⟩,⟨(R (R Z906 u17 17) u50 50),Z1801,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),Z2022,Z2851⟩,⟨⟨Z403,Z3929,Z403,Z403⟩,(R u92 Z1368 92),Z2197,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z554,Z4114,Z554,Z554⟩,(R u32 Z1562 32),Z2356,Z3342⟩,⟨Z954,Z1841,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3610⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1197 32),Z2048,Z2882⟩,⟨⟨(R u65 Z450 65),Z3957,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1452 21),(R u124 Z2255 124),Z3211⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4152,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1723,Z2376,Z3432⟩,⟨Z995,(R Z1870 u116 116),Z2636,Z3645⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,(R u57 Z1248 57),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨Z478,Z4022,Z478,Z478⟩,(R u32 Z1503 32),(R u37 Z2287 37),(R Z3260 u123 123)⟩,⟨Z708,Z1770,Z2411,Z3501⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),(R (R Z2778 u50 50) u53 53),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3749,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1109 85),(R u101 Z1986 101),Z2826⟩,⟨⟨Z287,Z3908,Z287,Z287⟩,(R u92 Z1325 92),Z2158,(R u57 Z3117 57)⟩,⟨⟨Z515,Z4056,Z515,Z515⟩,Z1545,Z2340,Z3323⟩,⟨(R u114 Z925 114),Z1811,Z2472,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),Z2028,(R Z2858 u117 117)⟩,⟨⟨(R u1 Z408 1),Z3936,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1373 92),Z2207,Z3187⟩,⟨⟨Z567,Z4122,Z567,Z567⟩,Z1592,Z2362,Z3359⟩,⟨(R Z962 u17 17),Z1845,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1202 32),Z2052,Z2887⟩,⟨⟨Z462,(R (R Z3964 u15 15) u79 79),Z462,Z462⟩,Z1470,(R u124 Z2259 124),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z651,Z4167,Z651,Z651⟩,(R (R Z1737 u33 33) u50 50),Z2382,Z3437⟩,⟨Z1005,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2644 u116 116) u123 123),Z3653⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨Z484,Z4027,Z484,Z484⟩,Z1510,(R u101 Z2304 101),Z3292⟩,⟨Z720,Z1775,Z2420,Z3509⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),Z2793,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1130 21),(R u101 Z1997 101),Z2837⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z3916,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1352,(R Z2168 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z522,Z4064,Z522,Z522⟩,(R Z1549 u96 96),Z2344,Z3328⟩,⟨(R Z930 u81 81),Z1818,Z2479,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,Z2033,Z2866⟩,⟨⟨Z429,Z3943,Z429,Z429⟩,(R u124 (R u92 Z1429 92) 124),(R Z2220 u123 123),Z3199⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4129,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R (R Z1604 u79 79) u96 96),Z2368,Z3401⟩,⟨Z980,Z1851,Z2594,Z3620⟩⟩,⟨⟨⟨Z149,Z3833,Z149,Z149⟩,Z1221,Z2057,Z2899⟩,⟨⟨Z470,(R (R Z3971 u15 15) u79 79),Z470,Z470⟩,(R u85 Z1484 85),Z2264,Z3240⟩,⟨Z677,Z1753,Z2388,Z3447⟩,⟨(R Z1014 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2654,Z3660⟩⟩,⟨⟨⟨Z177,Z3882,Z177,Z177⟩,Z1288,Z2117,(R u121 Z2940 121)⟩,⟨⟨Z492,Z4034,Z492,Z492⟩,(R u32 Z1514 32),(R u101 Z2316 101),Z3298⟩,⟨Z816,(R Z1787 u33 33),(R Z2432 u79 79),Z3515⟩,⟨(R u21 Z1078 21),(R u101 Z1941 101),(R u114 Z2797 114),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1085 21),(R u37 Z1961 37),Z2811⟩,⟨⟨Z185,Z3895,Z185,Z185⟩,(R (R Z1311 u28 28) u58 58),(R Z2142 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z502,Z4043,Z502,Z502⟩,Z1519,Z2329,(R Z3314 u96 96)⟩,⟨Z894,Z1798,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1143 21),Z2017,Z2842⟩,⟨⟨Z400,Z3923,Z400,Z400⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3158⟩,⟨⟨(R Z538 u15 15),Z4110,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u32 Z1557 32),Z2351,Z3337⟩,⟨Z945,Z1834,Z2486,Z3589⟩⟩,⟨⟨⟨Z113,Z3821,Z113,Z113⟩,(R u32 Z1193 32),Z2045,Z2878⟩,⟨⟨(R u65 Z443 65),Z3951,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R u92 Z1441 92) u96 96),(R u124 Z2252 124),(R Z3207 u122 122)⟩,⟨⟨(R u92 Z610 92),Z4139,(R u92 Z610 92),(R u92 Z610 92)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2373,Z3424⟩,⟨Z989,(R Z1867 u116 116),(R Z2618 u59 59),Z3639⟩⟩,⟨⟨⟨Z157,Z3866,Z157,Z157⟩,(R u57 Z1239 57),(R u57 Z2070 57),Z2909⟩,⟨⟨Z475,(R (R Z3980 u15 15) u79 79),Z475,Z475⟩,Z1496,Z2271,Z3257⟩,⟨(R Z697 u16 16),(R u114 Z1758 114),(R Z2406 u15 15),Z3491⟩,⟨(R u92 Z1026 92),(R u37 Z1910 37),Z2768,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u37 Z1974 37),Z2815⟩,⟨⟨(R Z270 u5 5),Z3902,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1315 92),Z2148,(R u57 Z3106 57)⟩,⟨⟨Z506,Z4053,Z506,Z506⟩,Z1536,Z2335,Z3320⟩,⟨(R (R Z908 u17 17) u50 50),Z1808,Z2462,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1158 85),Z2023,(R Z2853 u117 117)⟩,⟨⟨Z404,Z3930,Z404,Z404⟩,(R u92 Z1369 92),Z2198,(R Z3183 u58 58)⟩,⟨⟨Z558,Z4115,Z558,Z558⟩,Z1566,Z2358,Z3351⟩,⟨Z956,(R Z1842 u44 44),(R u121 (R u114 Z2516 114) 121),Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1199 32),Z2049,(R Z2883 u64 64)⟩,⟨⟨Z455,Z3959,Z455,Z455⟩,(R u21 Z1456 21),Z2256,Z3231⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4153,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1725,Z2377,Z3433⟩,⟨Z999,(R u37 Z1873 37),Z2639,Z3649⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨Z479,Z4023,Z479,Z479⟩,(R u32 Z1504 32),(R u37 Z2291 37),(R Z3262 u123 123)⟩,⟨Z712,Z1771,Z2413,Z3505⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1932 101),(R u114 Z2790 114),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R Z2829 u53 53)⟩,⟨⟨Z288,Z3909,Z288,Z288⟩,(R u92 Z1328 92),(R Z2164 u122 122),(R u57 Z3118 57)⟩,⟨⟨Z516,Z4058,Z516,Z516⟩,Z1546,Z2341,Z3325⟩,⟨(R u114 Z927 114),(R Z1813 u97 97),Z2474,Z3569⟩⟩,⟨⟨⟨Z87,Z3789,Z87,Z87⟩,(R u85 Z1168 85),Z2029,Z2859⟩,⟨⟨(R u1 Z411 1),Z3938,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 Z1375 92),Z2211,Z3192⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4123,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1597,Z2365,Z3378⟩,⟨Z969,Z1846,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1205,Z2054,Z2888⟩,⟨⟨Z463,(R (R Z3965 u15 15) u79 79),Z463,Z463⟩,(R u85 Z1475 85),Z2260,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z665 u69 69) u79 79),Z1749,Z2383,Z3439⟩,⟨(R Z1010 u28 28),(R u101 Z1889 101),(R (R Z2645 u116 116) u123 123),Z3654⟩⟩,⟨⟨⟨Z172,Z3879,Z172,Z172⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨Z486,Z4030,Z486,Z486⟩,(R u32 Z1511 32),(R u101 Z2307 101),Z3293⟩,⟨Z722,Z1782,Z2425,Z3510⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),Z2794,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),(R u101 Z1998 101),Z2838⟩,⟨⟨Z333,Z3917,Z333,Z333⟩,Z1353,(R Z2169 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z528,Z4103,Z528,Z528⟩,(R Z1550 u96 96),Z2345,Z3331⟩,⟨Z936,Z1819,Z2482,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1187 32),Z2034,Z2869⟩,⟨⟨(R u65 Z434 65),Z3944,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u124 (R u92 Z1430 92) 124),(R Z2221 u123 123),Z3200⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4131,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2369,Z3403⟩,⟨Z981,Z1853,Z2601,Z3632⟩⟩,⟨⟨⟨Z150,Z3835,Z150,Z150⟩,Z1224,Z2058,Z2900⟩,⟨⟨Z471,(R (R Z3972 u15 15) u79 79),Z471,Z471⟩,(R u85 Z1487 85),(R u124 Z2265 124),Z3245⟩,⟨Z678,(R u114 Z1754 114),Z2390,Z3452⟩,⟨(R Z1015 u28 28),Z1905,Z2657,Z3661⟩⟩,⟨⟨⟨Z178,Z3883,Z178,Z178⟩,Z1294,Z2135,(R u121 Z2941 121)⟩,⟨⟨Z495,Z4038,Z495,Z495⟩,(R u32 Z1515 32),(R u101 Z2317 101),(R u124 Z3301 124)⟩,⟨Z818,(R Z1788 u33 33),(R Z2433 u79 79),Z3517⟩,⟨(R u21 Z1080 21),Z1957,(R u114 Z2798 114),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2812⟩,⟨⟨Z186,(R (R Z3897 u15 15) u79 79),Z186,Z186⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨Z503,Z4046,Z503,Z503⟩,Z1525,Z2330,Z3317⟩,⟨Z897,Z1799,(R (R Z2459 u16 16) u64 64),Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),Z2019,Z2849⟩,⟨⟨Z401,Z3924,Z401,Z401⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z542,Z4112,Z542,Z542⟩,(R u32 Z1558 32),Z2353,Z3339⟩,⟨Z946,(R Z1839 u44 44),Z2487,Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1195,Z2046,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z446 65),Z3952,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1447,Z2253,(R Z3209 u122 122)⟩,⟨⟨(R u92 Z611 92),Z4140,(R u92 Z611 92),(R u92 Z611 92)⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2374,Z3427⟩,⟨Z990,(R Z1868 u116 116),(R Z2619 u59 59),Z3641⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,(R u57 Z1242 57),(R u57 Z2074 57),(R Z2910 u116 116)⟩,⟨⟨Z476,Z4017,Z476,Z476⟩,Z1500,Z2276,(R Z3258 u123 123)⟩,⟨Z698,(R Z1760 u97 97),(R Z2408 u15 15),Z3495⟩,⟨(R u92 Z1029 92),(R u37 Z1911 37),Z2773,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),Z1983,Z2823⟩,⟨⟨(R Z271 u5 5),Z3906,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u92 Z1316 92),Z2152,(R u57 Z3111 57)⟩,⟨⟨Z509,Z4054,Z509,Z509⟩,Z1543,Z2336,Z3321⟩,⟨(R u114 Z922 114),Z1809,Z2466,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),Z2025,(R Z2855 u117 117)⟩,⟨⟨Z405,Z3931,Z405,Z405⟩,(R u92 Z1370 92),Z2201,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z559 u79 79),Z4117,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1571,Z2359,Z3352⟩,⟨(R Z957 u17 17),(R Z1843 u44 44),(R u114 Z2586 114),Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1200 32),Z2050,(R Z2884 u64 64)⟩,⟨⟨Z459,Z3960,Z459,Z459⟩,(R u21 Z1461 21),(R u124 Z2257 124),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4163,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1727,Z2379,Z3434⟩,⟨Z1001,(R u37 Z1875 37),(R (R Z2641 u116 116) u123 123),Z3651⟩⟩,⟨⟨⟨Z162,Z3876,Z162,Z162⟩,(R u121 Z1268 121),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨Z480,Z4024,Z480,Z480⟩,Z1506,(R u37 Z2296 37),(R Z3263 u123 123)⟩,⟨Z718,Z1773,Z2414,Z3506⟩,⟨(R u85 Z1060 85),(R u101 Z1933 101),(R u114 Z2791 114),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3753,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R Z2830 u53 53)⟩,⟨⟨Z291,Z3911,Z291,Z291⟩,(R Z1339 u122 122),(R Z2166 u122 122),(R u121 Z3132 121)⟩,⟨⟨Z520,Z4061,Z520,Z520⟩,(R Z1547 u96 96),Z2342,Z3326⟩,⟨(R u114 Z928 114),(R Z1814 u97 97),Z2475,Z3570⟩⟩,⟨⟨⟨Z88,Z3791,Z88,Z88⟩,(R u85 Z1170 85),Z2030,Z2862⟩,⟨⟨(R u1 Z417 1),Z3939,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1393 u123 123),(R Z2217 u123 123),Z3194⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4124,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R (R Z1600 u79 79) u96 96),Z2366,Z3380⟩,⟨Z971,Z1848,(R (R u114 Z2592 114) u122 122),Z3618⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,Z1215,Z2055,Z2889⟩,⟨⟨Z465,(R (R Z3969 u15 15) u79 79),Z465,Z465⟩,(R u85 Z1481 85),(R u124 Z2261 124),(R Z3237 u59 59)⟩,⟨(R (R Z670 u69 69) u79 79),(R u114 Z1750 114),Z2385,Z3441⟩,⟨(R Z1011 u28 28),(R u101 Z1891 101),(R Z2646 u123 123),Z3656⟩⟩,⟨⟨⟨Z174,Z3880,Z174,Z174⟩,(R u121 Z1280 121),(R u121 Z2109 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z489,Z4032,Z489,Z489⟩,(R u32 Z1512 32),(R u101 Z2310 101),(R u124 Z3295 124)⟩,⟨Z723,Z1784,(R Z2430 u79 79),Z3512⟩,⟨Z1076,(R u101 Z1938 101),Z2795,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),(R u101 Z2000 101),Z2839⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3918,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1358,Z2170,(R u121 Z3144 121)⟩,⟨⟨Z532,Z4104,Z532,Z532⟩,(R Z1552 u96 96),Z2346,Z3333⟩,⟨Z941,Z1821,Z2483,Z3577⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,Z2042,Z2871⟩,⟨⟨(R u65 Z437 65),Z3945,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u124 (R u92 Z1435 92) 124),(R Z2222 u123 123),Z3204⟩,⟨⟨(R u92 Z594 92),Z4132,(R u92 Z594 92),(R u92 Z594 92)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2370,Z3412⟩,⟨Z982,Z1855,Z2613,Z3633⟩⟩,⟨⟨⟨Z151,Z3840,Z151,Z151⟩,(R Z1229 u96 96),Z2061,(R Z2906 u116 116)⟩,⟨⟨Z472,(R (R Z3974 u15 15) u79 79),Z472,Z472⟩,(R u85 Z1488 85),(R u124 Z2266 124),Z3246⟩,⟨Z690,(R u114 Z1755 114),Z2394,Z3456⟩,⟨(R u92 Z1017 92),(R u37 Z1906 37),Z2666,Z3663⟩⟩,⟨⟨⟨Z180,Z3884,Z180,Z180⟩,Z1296,(R (R Z2138 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z496,Z4039,Z496,Z496⟩,(R u32 Z1516 32),(R u101 Z2320 101),(R u124 Z3302 124)⟩,⟨Z821,(R Z1791 u33 33),Z2435,Z3519⟩,⟨(R u21 Z1081 21),Z1958,Z2799,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3737,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1104 85),(R u37 Z1971 37),Z2813⟩,⟨⟨Z188,Z3900,Z188,Z188⟩,(R Z1313 u58 58),Z2144,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z504,Z4048,Z504,Z504⟩,Z1532,Z2332,Z3318⟩,⟨Z900,Z1800,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2020,Z2850⟩,⟨⟨Z402,Z3928,Z402,Z402⟩,(R Z1367 u59 59),(R (R Z2195 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z547,Z4113,Z547,Z547⟩,(R u32 Z1560 32),Z2354,Z3341⟩,⟨Z953,(R Z1840 u44 44),Z2488,Z3608⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1196 32),Z2047,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z449 65),Z3954,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1449 21),Z2254,(R Z3210 u122 122)⟩,⟨⟨Z613,Z4150,Z613,Z613⟩,Z1712,Z2375,Z3428⟩,⟨Z992,(R Z1869 u116 116),(R Z2620 u59 59),Z3644⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R Z2911 u116 116)⟩,⟨⟨Z477,Z4018,Z477,Z477⟩,(R u32 Z1501 32),(R u37 Z2278 37),(R Z3259 u123 123)⟩,⟨Z700,Z1765,Z2409,Z3500⟩,⟨(R Z1038 u116 116),(R u37 Z1912 37),(R (R Z2776 u50 50) u53 53),Z3680⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3746,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1108 85),(R u101 Z1985 101),Z2824⟩,⟨⟨Z284,Z3907,Z284,Z284⟩,(R u92 Z1317 92),Z2154,(R u57 Z3112 57)⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,Z1544,Z2339,Z3322⟩,⟨(R u114 Z924 114),Z1810,Z2468,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),Z2026,(R Z2856 u117 117)⟩,⟨⟨Z406,Z3933,Z406,Z406⟩,(R u92 Z1372 92),Z2205,Z3186⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,(R Z1579 u15 15),Z2361,Z3357⟩,⟨(R Z959 u17 17),(R Z1844 u44 44),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1201,Z2051,(R Z2885 u64 64)⟩,⟨⟨Z460,(R (R Z3963 u15 15) u79 79),Z460,Z460⟩,(R u21 Z1467 21),Z2258,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z650,Z4164,Z650,Z650⟩,(R (R Z1735 u33 33) u50 50),Z2380,Z3436⟩,⟨Z1002,(R u37 Z1879 37),(R (R Z2642 u116 116) u123 123),Z3652⟩⟩,⟨⟨⟨Z163,Z3877,Z163,Z163⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨Z481,Z4025,Z481,Z481⟩,Z1507,Z2299,(R u124 Z3291 124)⟩,⟨Z719,Z1774,Z2416,Z3508⟩,⟨(R u85 Z1062 85),(R u101 Z1934 101),(R u114 Z2792 114),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u101 Z1996 101),(R Z2832 u53 53)⟩,⟨⟨(R Z298 u69 69),Z3914,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1341,(R Z2167 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z521,Z4063,Z521,Z521⟩,(R Z1548 u96 96),Z2343,Z3327⟩,⟨(R u114 Z929 114),(R Z1817 u97 97),Z2477,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3792,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2031,Z2863⟩,⟨⟨(R u1 Z421 1),(R (R Z3940 u15 15) u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u124 (R u92 Z1424 92) 124),(R Z2219 u123 123),Z3198⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4126,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1602 u79 79) u96 96),Z2367,Z3384⟩,⟨Z972,Z1849,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3619⟩⟩,⟨⟨⟨Z146,Z3832,Z146,Z146⟩,Z1218,Z2056,Z2893⟩,⟨⟨Z469,(R (R Z3970 u15 15) u79 79),Z469,Z469⟩,(R u85 Z1482 85),(R u124 Z2263 124),Z3239⟩,⟨Z671,(R u114 Z1752 114),Z2387,Z3446⟩,⟨(R Z1013 u28 28),(R u101 Z1895 101),Z2653,Z3658⟩⟩,⟨⟨⟨Z176,Z3881,Z176,Z176⟩,(R Z1282 u81 81),(R Z2112 u97 97),(R u121 Z2939 121)⟩,⟨⟨Z491,Z4033,Z491,Z491⟩,(R u32 Z1513 32),(R u101 Z2313 101),(R u124 Z3296 124)⟩,⟨Z814,Z1785,(R Z2431 u79 79),Z3514⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),(R u114 Z2796 114),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),Z2011,Z2840⟩,⟨⟨Z372,(R (R Z3919 u15 15) u79 79),Z372,Z372⟩,(R (R Z1363 u28 28) u59 59),Z2188,(R u121 Z3150 121)⟩,⟨⟨(R Z533 u15 15),Z4105,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1553,Z2348,Z3334⟩,⟨Z943,Z1822,Z2484,Z3578⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1190 32),Z2043,Z2872⟩,⟨⟨(R u65 Z440 65),Z3949,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u124 (R u92 Z1436 92) 124),Z2250,(R Z3205 u122 122)⟩,⟨⟨(R u92 Z597 92),Z4134,(R u92 Z597 92),(R u92 Z597 92)⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2371,Z3415⟩,⟨(R Z983 u81 81),(R Z1865 u116 116),(R Z2615 u59 59),Z3635⟩⟩,⟨⟨⟨Z155,Z3854,Z155,Z155⟩,(R Z1230 u96 96),Z2064,(R Z2907 u116 116)⟩,⟨⟨Z473,(R (R Z3977 u15 15) u79 79),Z473,Z473⟩,(R u85 Z1490 85),(R u124 Z2268 124),Z3251⟩,⟨(R Z692 u16 16),Z1756,Z2399,Z3458⟩,⟨(R u92 Z1020 92),(R u37 Z1907 37),Z2753,Z3665⟩⟩,⟨⟨⟨Z182,Z3885,Z182,Z182⟩,Z1305,(R (R Z2140 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z498,Z4040,Z498,Z498⟩,Z1517,(R u101 Z2322 101),Z3304⟩,⟨(R (R Z826 u79 79) u96 96),Z1796,Z2437,Z3521⟩,⟨(R u21 Z1082 21),(R u37 Z1959 37),(R Z2803 u117 117),Z3721⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
