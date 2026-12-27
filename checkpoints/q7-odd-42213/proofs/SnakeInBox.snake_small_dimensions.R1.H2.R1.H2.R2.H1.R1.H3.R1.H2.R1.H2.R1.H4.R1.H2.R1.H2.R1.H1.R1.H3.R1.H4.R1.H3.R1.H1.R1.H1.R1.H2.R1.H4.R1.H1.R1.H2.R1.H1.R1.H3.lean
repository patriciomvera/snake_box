import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 86871887822876) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 15906611405) (lf 1144045712696983758)) (node (node (lf 11342585993) (lf 17046986878) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 47834326425623) (lf 141304224719085)) (node (node (lf 14295670933) (lf 16644735060) (lf 14295670933) (lf 14295670933)) (lf 16711622837) (lf 69825364451415) (lf 3211559)) (node (lf 999903581619609754) (lf 14295867589) (lf 61029942616103) (lf 3473761))) (node (node (node (lf 872488965) (lf 138548935098396) (lf 872488965) (lf 872488965)) (lf 10920940888539839889416) (lf 16040845519) (lf 2056437)) (node (node (lf 87420906365063) (lf 12080144436) (lf 87420906365063) (lf 87420906365063)) (lf 97318457409704) (lf 14967070931) (lf 141304358756543)) (node (node (lf 12416360585) (lf 138553498501216) (lf 12416360585) (lf 12416360585)) (lf 1024053) (lf 140202699612319) (lf 3473717)) (node (lf 15100813471) (lf 13893165191) (lf 57731273498665) (lf 3309933))) (node (node (node (lf 13221798021) (lf 16644292638) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 1008921229322190992) (lf 16980549845)) (node (node (lf 6493974569610265067656) (lf 123157516910646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 6863008549520194945170) (lf 68725987057693) (lf 3187075)) (node (node (lf 120407194820755) (lf 16913358972) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705591) (lf 12986944728738600452128) (lf 3547567)) (node (lf 29140078370853) (lf 15638077577) (lf 876643) (lf 3219847))) (node (node (node (lf 891803995215036551) (lf 14362632278) (lf 891803995215036551) (lf 891803995215036551)) (lf 15906218149) (lf 6241820693) (lf 8523849851)) (node (node (lf 46731190509587) (lf 15435874371) (lf 46731190509587) (lf 46731190509587)) (lf 1396149973036613654) (lf 121510330736797) (lf 3293449)) (node (lf 720662262378037388) (lf 401441) (lf 6913040483) (lf 3391829)) (node (lf 8412526040113757855906) (lf 1053962173398220994) (lf 130307497500845) (lf 9663963152)))) (node (node (node (node (lf 9518817198302440767492) (lf 98966515908636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 1695823) (lf 7315529777)) (node (node (lf 42333143965709) (lf 13087604776) (lf 42333143965709) (lf 42333143965709)) (lf 3288719401) (lf 14430126278) (lf 1153060609606975724)) (node (node (lf 117110136283269) (lf 125358687682646) (lf 117110136283269) (lf 117110136283269)) (lf 12819325107) (lf 69825364353055) (lf 3424553)) (node (lf 2214846481) (lf 14295801989) (lf 13208337187768711561254) (lf 3375461))) (node (node (node (lf 2483200005) (lf 92369580261406) (lf 2483200005) (lf 2483200005)) (lf 128104447402121) (lf 6510223439) (lf 2056419)) (node (node (lf 96217938911367) (lf 123157382692916) (lf 96217938911367) (lf 96217938911367)) (lf 1466419) (lf 9224371956933029675162) (lf 1153061709118423230)) (node (node (lf 12349243528) (lf 15772450916) (lf 12349243528) (lf 12349243528)) (lf 8389042221) (lf 140202699514015) (lf 3424567)) (node (lf 15100813457) (lf 127008023109831) (lf 15638257893) (lf 3375473))) (node (node (node (lf 2617319431) (lf 11275624488) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 5704933395) (lf 16443416757)) (node (node (lf 7674638256168252850312) (lf 15772074038) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101716973740181) (lf 139103322218715) (lf 3260675)) (node (node (lf 981886983952621714) (lf 17047683198) (lf 981886983952621714) (lf 981886983952621714)) (lf 96114251522628260181950494) (lf 141302345490641) (lf 3227975)) (node (lf 55528088969221) (lf 127556637982856) (lf 1925347) (lf 3441021))) (node (node (node (lf 1188959098322862084) (lf 15302156388) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 4228259887) (lf 117112149942421) (lf 8523833403)) (node (node (lf 10182836931262867980292) (lf 2031683) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 104465954169010) (lf 8265136760400524181660) (lf 3293455)) (node (lf 990879889489035404) (lf 581699) (lf 13134568226422340206660) (lf 3408215)) (node (lf 1368103) (lf 7315529805) (lf 1957999) (lf 100065222246416)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 7449731143) (lf 1657385142991847472)) (node (node (lf 112710479126669) (lf 125355600674856) (lf 112710479126669) (lf 112710479126669)) (lf 401455) (lf 23086235732) (lf 1153060609204256988)) (node (node (lf 47832446984211) (lf 16644751446) (lf 47832446984211) (lf 47832446984211)) (lf 16845856923) (lf 123710025162959) (lf 3162411)) (node (lf 53328528777233) (lf 8412670172895966150788) (lf 131407143297191) (lf 3506533))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123428) (lf 12396644407632502292496) (lf 1859763)) (node (node (lf 927837191354310790) (lf 15772057652) (lf 927837191354310790) (lf 927837191354310790)) (lf 3959873587) (lf 53332555816989) (lf 141304359002337)) (node (node (lf 17044376608787) (lf 15435915366) (lf 17044376608787) (lf 17044376608787)) (lf 4228341791) (lf 9371954918370892693662) (lf 3211583)) (node (lf 319523) (lf 15637995717) (lf 15638257833) (lf 3482023))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 14698586323) (lf 141303956185273)) (node (node (lf 82814444134824463330082835) (lf 14227767363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1098979476296319124) (lf 139103053766813) (lf 3350935)) (node (lf 6241394717) (lf 105015642808479) (lf 141302345474209) (lf 3244363)) (node (lf 99517413531813) (lf 745551) (lf 7315693645) (lf 3383707))) (node (node (node (lf 11342520455) (lf 1925155) (lf 11342520455) (lf 11342520455)) (lf 91277957943850287122137102) (lf 1098999269653364884) (lf 17114816731)) (node (node (lf 99516339626131) (lf 17046683715) (lf 99516339626131) (lf 99516339626131)) (lf 101717107974313) (lf 53332690034775) (lf 3227925)) (node (lf 86441664369572614550798350) (lf 1630403) (lf 130307766132933) (lf 3293529)) (node (lf 56628540153895) (lf 7315496973) (lf 8523735119) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 57727112241161) (lf 16040730831) (lf 1007667)) (node (node (lf 918828892453732493) (lf 16644374568) (lf 918828892453732493) (lf 918828892453732493)) (lf 401449) (lf 104576584825608357357961242) (lf 1720444884832075838)) (node (node (lf 47832446984199) (lf 126458870415456) (lf 47832446984199) (lf 47832446984199)) (lf 1024059) (lf 123710025097375) (lf 3326251)) (node (lf 10805829789) (lf 12027664488512300269574) (lf 1071984270166769830) (lf 3424615))) (node (node (node (lf 11074117765) (lf 125354929586206) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 15101206733) (lf 16712114405)) (node (node (lf 82209907429036952849072136) (lf 12214362166) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12148170899) (lf 68725987057749) (lf 141304291885280)) (node (node (lf 120407194837147) (lf 139653412798566) (lf 120407194837147) (lf 120407194837147)) (lf 8523341879) (lf 53332690051153) (lf 3440961)) (node (lf 1368227) (lf 15637995657) (lf 16712016041) (lf 3391859))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 892973) (lf 14698569875) (lf 136905574121656)) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 139103322218701) (lf 3547567)) (node (lf 121506572230805) (lf 860289795624386718) (lf 1153045214564941984) (lf 3391821)) (node (lf 125905424130181) (lf 1794253) (lf 68726792429645) (lf 3506559))) (node (node (node (lf 9731907717) (lf 2031779) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 5839151127) (lf 8389615725)) (node (node (lf 12147990677) (lf 125358553464916) (lf 12147990677) (lf 12147990677)) (lf 136901614297257) (lf 53332690001951) (lf 3490079)) (node (lf 122608365609119) (lf 55531042086981) (lf 9003056068993060733092) (lf 3293533)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 110621361574202983892762670) (lf 15771762704))))) (node (node (node (node (node (lf 286725) (lf 10469269532) (lf 286725) (lf 286725)) (lf 100616656707719) (lf 14832738445) (lf 1076488969238724782)) (node (node (lf 1187977) (lf 98967321215016) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 12617996332616565440534) (lf 141304224719069)) (node (node (lf 99516339626117) (lf 138552693194836) (lf 99516339626117) (lf 99516339626117)) (lf 16711622825) (lf 69825364451359) (lf 3227943)) (node (lf 999903581619609742) (lf 15369609413) (lf 13208364209916567371846) (lf 3490145))) (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331929608) (lf 16040714383) (lf 2007267)) (node (node (lf 96216999387271) (lf 13087703092) (lf 96216999387271) (lf 96216999387271)) (lf 97318457409680) (lf 14967070875) (lf 140204578824383)) (node (node (lf 101165808386184) (lf 139653010145376) (lf 101165808386184) (lf 101165808386184)) (lf 368669) (lf 140202699579599) (lf 3522869)) (node (lf 10805813393) (lf 15503909063) (lf 7047274537) (lf 3342701))) (node (node (node (lf 7231862348606289805445) (lf 138549069316126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 1728595) (lf 16980549813)) (node (node (lf 7674566190327676371080) (lf 125356540198966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 68725718556749) (lf 3195139)) (node (node (lf 981871590655615122) (lf 17046683755) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705567) (lf 123710025212113) (lf 3227973)) (node (lf 55528357437477) (lf 127557309087940) (lf 1007723) (lf 3375485))) (node (node (node (lf 1122313) (lf 15033172003) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 5704818709) (lf 8389615707)) (node (node (lf 46732801122323) (lf 15436636262) (lf 46732801122323) (lf 46732801122323)) (lf 105015777091751) (lf 139103053717661) (lf 3326217)) (node (lf 990879889489084564) (lf 175926021586976) (lf 15504023779) (lf 3490133)) (node (lf 8412490009117514285188) (lf 1679437) (lf 139104127393965) (lf 10939924496)))) (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 5436465223) (lf 1657385143260479568)) (node (node (lf 9887797121271134789636) (lf 116559507521576) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26941189333009) (lf 14899929286) (lf 1153060609606975708)) (node (node (lf 7822230220957683957892) (lf 126458199326806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819325083) (lf 123710025195735) (lf 3457321)) (node (lf 53328528793617) (lf 15369543813) (lf 13208364209916567142438) (lf 3391845))) (node (node (node (lf 4630683653) (lf 98966650126366) (lf 4630683653) (lf 4630683653)) (lf 101716168319113) (lf 6510223437) (lf 2056403)) (node (node (lf 113810124955783) (lf 125356405981236) (lf 113810124955783) (lf 113810124955783)) (lf 3691421747) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 12349341832) (lf 16644866148) (lf 12349341832) (lf 12349341832)) (lf 8389042205) (lf 9371954918371161194702) (lf 3473719)) (node (lf 1008894837821505680) (lf 118211393151111) (lf 128108608659625) (lf 3408241))) (node (node (node (lf 4764803079) (lf 12080021539) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 6107619411) (lf 141303956283625)) (node (node (lf 7674638256168252833928) (lf 16644489270) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973625493) (lf 123709890977949) (lf 3293443)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 105015911309471) (lf 123710025113761) (lf 3293511)) (node (lf 55528894341157) (lf 127557309087880) (lf 2056427) (lf 3473789))) (node (node (node (lf 9731907719) (lf 15435874339) (lf 9731907719) (lf 9731907719)) (lf 7449485359) (lf 121510330671253) (lf 17114833147)) (node (node (lf 10537312403) (lf 2031811) (lf 10537312403) (lf 10537312403)) (lf 101167352135846) (lf 9298167940976811278492) (lf 3457297)) (node (lf 1302559) (lf 680003) (lf 13134568226422340206628) (lf 3424599)) (node (lf 30239724216359) (lf 6241755205) (lf 8523735143) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 5302181903) (lf 1657384043480219696)) (node (node (lf 112710479093893) (lf 126455112319016) (lf 112710479093893) (lf 112710479093893)) (lf 26941055115281) (lf 1794139) (lf 2089087)) (node (node (lf 30238650327047) (lf 138552827412566) (lf 30238650327047) (lf 30238650327047)) (lf 1126004372998078618) (lf 140202833862871) (lf 3195179)) (node (lf 6509830173) (lf 1630279) (lf 1071984270166999238) (lf 3539301))) (node (node (node (lf 11074084997) (lf 116558836432926) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 15101206735) (lf 1728691)) (node (node (lf 1187857) (lf 16644472884) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 68725718605909) (lf 141304358969569)) (node (node (lf 50029859676187) (lf 15772467302) (lf 50029859676187) (lf 50029859676187)) (lf 8523341883) (lf 9371950412022486253726) (lf 3350935)) (node (lf 417827) (lf 13356277897) (lf 16712016101) (lf 3506545))) (node (node (node (lf 4764917767) (lf 548899) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 14295916691) (lf 140754200461544)) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (lf 9002839869819446395028) (lf 123709890928845) (lf 3416479)) (node (lf 1946329101) (lf 140200551833775) (lf 141302345375905) (lf 3260747)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 7315693613) (lf 3408255))) (node (node (node (lf 1122439) (lf 1335403) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 1098995421161226388) (lf 17114816699)) (node (node (lf 117108525670547) (lf 17047249022) (lf 117108525670547) (lf 117108525670547)) (lf 12416639157) (lf 69825498701915) (lf 3277079)) (node (lf 86441664369572614550765582) (lf 1728707) (lf 128108474179749) (lf 3342681)) (node (lf 56627600613383) (lf 100344827939109294114897932) (lf 8523735087) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 10469859356) (lf 1597587) (lf 1597587)) (lf 10920688686960707141640) (lf 14027448463) (lf 811059)) (node (node (lf 918828892453707908) (lf 138549740404776) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288670225) (lf 14967087323) (lf 1720444884831944766)) (node (node (lf 10256777031044682629126) (lf 15033262176) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8389091381) (lf 140202833862815) (lf 3457327)) (node (lf 88521357631633) (lf 12027736546106338197510) (lf 1071983720075411622) (lf 3457383))) (node (node (node (lf 13221601413) (lf 126454441230366) (lf 13221601413) (lf 13221601413)) (lf 368675) (lf 14027432081) (lf 16712114389)) (node (node (lf 82209907429036952849055752) (lf 13087719478) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550856883) (lf 53332555767837) (lf 141304291852512)) (node (node (lf 102814874558611) (lf 2031723) (lf 102814874558611) (lf 102814874558611)) (lf 4228243487) (lf 6510321745) (lf 3473729)) (node (lf 1466531) (lf 15638077637) (lf 1117020816129425576) (lf 3252619))) (node (node (node (lf 13355786375) (lf 14227767331) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 8043744303020015894674) (lf 140754200363192)) (node (node (lf 14161240211) (lf 15033983072) (lf 14161240211) (lf 14161240211)) (lf 1396149973036711974) (lf 123709890863261) (lf 3383707)) (node (lf 88521223348365) (lf 1144019321196298414) (lf 1153045214564843680) (lf 3211601)) (node (lf 125906229502117) (lf 1695939) (lf 110016824868412175078228012) (lf 3539327))) (node (node (node (lf 11342520453) (lf 16912449571) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 6376054855) (lf 1711436586065690716)) (node (node (lf 14295474325) (lf 126458065109076) (lf 14295474325) (lf 14295474325)) (lf 16711622839) (lf 69825498701903) (lf 3522847)) (node (lf 122606218076303) (lf 46734412128261) (lf 9003074083391570215076) (lf 3318163)) (node (lf 88859811120685952352403462) (lf 14832738501) (lf 140203773452495) (lf 16644177936))))) (node (node (node (node (node (lf 286727) (lf 10940022812) (lf 286727) (lf 286727)) (lf 127005875314855) (lf 15906480269) (lf 1144045712696787118)) (node (node (lf 11342585993) (lf 100066832859176) (lf 11342585993) (lf 11342585993)) (lf 16040452239) (lf 122060220809414) (lf 141304224653533)) (node (node (lf 117108525670533) (lf 139652204838996) (lf 117108525670533) (lf 117108525670533)) (lf 1116994424628740264) (lf 69825364418639) (lf 3375401)) (node (lf 1318945) (lf 13758931077) (lf 13208364209916567371814) (lf 3514795))) (node (node (node (lf 2483101701) (lf 10603487262) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331913224) (lf 8781650092566125265038) (lf 2007251)) (node (node (lf 113809185431687) (lf 116560312827956) (lf 113809185431687) (lf 113809185431687)) (lf 97318457376912) (lf 14698569883) (lf 1153061709118554334)) (node (node (lf 10738630792) (lf 126459138850916) (lf 10738630792) (lf 10738630792)) (lf 1024045) (lf 122609976598687) (lf 3359031)) (node (lf 15100813469) (lf 14430036103) (lf 7047258153) (lf 3285391))) (node (node (node (lf 1105927) (lf 139648580960286) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 5839167571) (lf 16443547861)) (node (node (lf 7674638247921714299016) (lf 126456051843126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557072917) (lf 105181121531399715726917660) (lf 3227907)) (node (node (lf 981886983952629915) (lf 17047576702) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216672815) (lf 141302345490653) (lf 3293509)) (node (lf 29139809902597) (lf 114362498449544) (lf 1941739) (lf 3391869))) (node (node (node (lf 22541129293831) (lf 15033720928) (lf 22541129293831) (lf 22541129293831)) (lf 1062946280693858444) (lf 12544200348022960848916) (lf 8389615675)) (node (node (lf 46732801187861) (lf 1925187) (lf 46732801187861) (lf 46732801187861)) (lf 105015642841255) (lf 139103053652125) (lf 3244301)) (node (lf 990879889489084556) (lf 1597507) (lf 8634112179769926238370) (lf 3539285)) (node (lf 8412526037914533249156) (lf 5436448837) (lf 1067481769849749676) (lf 92368640737296)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 7449747535) (lf 1657385143260479536)) (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (lf 3288719401) (lf 6510272597) (lf 1153060609606910172)) (node (node (lf 30238650327059) (lf 14362173526) (lf 30238650327059) (lf 30238650327059)) (lf 16845889723) (lf 140202833862875) (lf 3506473)) (node (lf 6509830175) (lf 125908377247941) (lf 13208364209366475784230) (lf 3424613))) (node (node (node (lf 4630814725) (lf 100066161770526) (lf 4630814725) (lf 4630814725)) (lf 128105521225897) (lf 5436448785) (lf 2056371)) (node (node (lf 113811198828687) (lf 126455917625396) (lf 113811198828687) (lf 113811198828687)) (lf 3959857203) (lf 53332555817045) (lf 1148555359906676926)) (node (node (lf 101165808386184) (lf 138553766936676) (lf 101165808386184) (lf 101165808386184)) (lf 1564735) (lf 9371954918371161194654) (lf 3506487)) (node (lf 1335331) (lf 127008023044231) (lf 16712016103) (lf 3441009))) (node (node (node (lf 1543626759) (lf 12080930868) (lf 1543626759) (lf 1543626759)) (lf 1532067) (lf 5839151123) (lf 141303956283577)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 828761849185206420) (lf 139103053766869) (lf 3318163)) (node (lf 6241361947) (lf 140200551866551) (lf 141302345490593) (lf 3342663)) (node (lf 55528894275589) (lf 127557309071496) (lf 1941613) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 15436374118) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 1098999269653364932) (lf 16980599003)) (node (node (lf 12147925139) (lf 16912449603) (lf 12147925139) (lf 12147925139)) (lf 104465954168998) (lf 9298154428528259072156) (lf 3490065)) (node (lf 52228882882575) (lf 811075) (lf 13134550210374361710628) (lf 3490135)) (node (lf 56628003282983) (lf 7315497029) (lf 7449927759) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 14027448519) (lf 1007715)) (node (node (lf 112711552966797) (lf 11275165736) (lf 112711552966797) (lf 112711552966797)) (lf 401453) (lf 6376104027) (lf 69826438225983)) (node (node (lf 47830836371463) (lf 139652339056726) (lf 47830836371463) (lf 47830836371463)) (lf 483381) (lf 123710025162911) (lf 3244331)) (node (lf 6509830161) (lf 56630687948871) (lf 1071984270166999206) (lf 3359079))) (node (node (node (lf 13221568645) (lf 117658348077086) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 14027448465) (lf 1126034062429536434)) (node (node (lf 18143082831881) (lf 138550545711156) (lf 18143082831881) (lf 18143082831881)) (lf 12282405043) (lf 51133398294557) (lf 141304224751841)) (node (node (lf 87421711769747) (lf 16644882534) (lf 87421711769747) (lf 87421711769747)) (lf 4228309039) (lf 1843297) (lf 3375425)) (node (lf 811043) (lf 15638077639) (lf 136904835899561) (lf 3539313))) (node (node (node (lf 4765048839) (lf 1597475) (lf 4765048839) (lf 4765048839)) (lf 401453) (lf 14698602707) (lf 1153058410180968632)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 1098977826827436180) (lf 139103322218709) (lf 3449251)) (node (lf 121506840682651) (lf 140200551833759) (lf 1153045214564942032) (lf 3293515)) (node (lf 99517145063557) (lf 1695949) (lf 8389501005) (lf 3441023))) (node (node (node (lf 11342520455) (lf 1925283) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 1098999269653250196) (lf 9372081034554964132026)) (node (node (lf 117110136283283) (lf 117661971955796) (lf 117110136283283) (lf 117110136283283)) (lf 136901614297269) (lf 53332690034719) (lf 3293463)) (node (lf 105014166282395) (lf 1859779) (lf 9003074085041039229124) (lf 3391835)) (node (lf 56628540203047) (lf 14027432133) (lf 69826438291535) (lf 125353990062096)))) (node (node (node (node (lf 873787397950718084) (lf 15771861020) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929636) (lf 14966972615) (lf 679987)) (node (node (lf 9961593097067841052678) (lf 139649252048936) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 401425) (lf 16846135515) (lf 1720444884026638398)) (node (node (lf 10256777044238822162438) (lf 15772418144) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 434221) (lf 140202699612375) (lf 3375413)) (node (lf 123705863954589) (lf 14430101703) (lf 1908841) (lf 3539303))) (node (node (node (lf 11074183301) (lf 10604077086) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 123709085556881) (lf 16712114357)) (node (node (lf 114908697059465) (lf 116560447045686) (lf 114908697059465) (lf 114908697059465)) (lf 12282388627) (lf 68725987057741) (lf 141304157634784)) (node (node (lf 120407060603027) (lf 2031851) (lf 120407060603027) (lf 120407060603027)) (lf 8523341871) (lf 53332555735073) (lf 3506497)) (node (lf 1859747) (lf 14027366537) (lf 893035) (lf 3449251))) (node (node (node (lf 13355835527) (lf 14228414548) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 1744981) (lf 1153058410180968632)) (node (node (lf 945853788618653843) (lf 15301640259) (lf 945853788618653843) (lf 945853788618653843)) (lf 1396149973036711958) (lf 139103322218653) (lf 3178761)) (node (lf 121506840682645) (lf 1144019321196232862) (lf 1153045214430625952) (lf 3293521)) (node (lf 125906229436549) (lf 1794255) (lf 139104127590605) (lf 85771570872336))) (node (node (node (lf 1122437) (lf 16912769148) (lf 1122437) (lf 1122437)) (lf 11745419407) (lf 6376054807) (lf 141304224768237)) (node (node (lf 12147925125) (lf 14227955796) (lf 12147925125) (lf 12147925125)) (lf 12416622761) (lf 53332689936415) (lf 3293473)) (node (lf 855771900802187406) (lf 55531042021381) (lf 1892455) (lf 3375457)) (node (lf 100617059377319) (lf 15906480325) (lf 140203773452463) (lf 138548129792016))))) (node (node (node (node (node (lf 286739) (lf 92369446043676) (lf 286739) (lf 286739)) (lf 127004935774343) (lf 8707854109071898083468) (lf 7449976881)) (node (node (lf 1384585) (lf 11274838056) (lf 1384585) (lf 1384585)) (lf 1450033) (lf 14899929298) (lf 9445872513900345131228)) (node (node (lf 117110136348821) (lf 123159664394326) (lf 117110136348821) (lf 117110136348821)) (lf 516155) (lf 69825364418591) (lf 3408169)) (node (lf 2214846493) (lf 15369674949) (lf 108202919607636519910162470) (lf 3539297))) (node (node (node (lf 4630585349) (lf 10940039198) (lf 4630585349) (lf 4630585349)) (lf 101716168335497) (lf 1712209) (lf 2007219)) (node (node (lf 113810124972175) (lf 117659824472116) (lf 113810124972175) (lf 113810124972175)) (lf 97318323159184) (lf 16846119067) (lf 1153061709118554302)) (node (node (lf 12349341844) (lf 15301697636) (lf 12349341844) (lf 12349341844)) (lf 1024029) (lf 140202699579551) (lf 3408183)) (node (lf 123705863938193) (lf 15503777927) (lf 136904835916005) (lf 3342703))) (node (node (node (lf 1543577607) (lf 11274616867) (lf 1543577607) (lf 1543577607)) (lf 1433763) (lf 6107603027) (lf 16443547829)) (node (node (lf 7674638256168252850316) (lf 12214689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387137825643986964) (lf 123709890978005) (lf 3252619)) (node (node (lf 981886983818403986) (lf 16913465468) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216672799) (lf 123710025212065) (lf 3211591)) (node (lf 55528894308389) (lf 1044949476048404616) (lf 1958123) (lf 3416479))) (node (node (node (lf 22541129293829) (lf 15301640227) (lf 22541129293829) (lf 22541129293829)) (lf 3288719399) (lf 121510330785941) (lf 8523833435)) (node (node (lf 46732801122309) (lf 1597547) (lf 46732801122309) (lf 46732801122309)) (lf 855785096552530086) (lf 9298167940976811344076) (lf 3244303)) (node (lf 990878240020267148) (lf 565315) (lf 1876069) (lf 3359063)) (node (lf 8412526040113556504708) (lf 6241787981) (lf 1135037413930401964) (lf 98965710602256)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 6375989319) (lf 1657385143260282928)) (node (node (lf 95118293082253) (lf 123156577386536) (lf 95118293082253) (lf 95118293082253)) (lf 3288719377) (lf 23086235734) (lf 1139548161054703836)) (node (node (lf 47830836371475) (lf 15772336214) (lf 47830836371475) (lf 47830836371475)) (lf 12550824091) (lf 123710025195679) (lf 3522857)) (node (lf 2214830097) (lf 125908377182341) (lf 128108608413863) (lf 3457381))) (node (node (node (lf 9463472261) (lf 10603749406) (lf 9463472261) (lf 9463472261)) (lf 6789194545579406164104) (lf 6510223377) (lf 1859795)) (node (node (lf 927837190414786694) (lf 12080472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 68725987057755) (lf 141304359002361)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 4228341815) (lf 9371954918371161129118) (lf 3522871)) (node (lf 303139) (lf 8486466157489704943750) (lf 136904835915945) (lf 3457393))) (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 1053944579064430754) (lf 14430150867) (lf 136905641238713)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 1098979476296319140) (lf 121510733455517) (lf 3326211)) (node (lf 2214830101) (lf 140200551866527) (lf 141302345474257) (lf 3195211)) (node (lf 88255274378863047984037892) (lf 647245) (lf 8389501029) (lf 3359103))) (node (node (node (lf 9731907719) (lf 876579) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 990909030104334484) (lf 16980598971)) (node (node (lf 14295408787) (lf 16913031292) (lf 14295408787) (lf 14295408787)) (lf 104465887019174) (lf 1826911) (lf 3490067)) (node (lf 86441664369572614550798358) (lf 1614019) (lf 13134568226422339960868) (lf 3539287)) (node (lf 30239321546759) (lf 7315628109) (lf 7449927727) (lf 116557896908816)))) (node (node (node (node (lf 1597575) (lf 125354795368476) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 14966989007) (lf 1007699)) (node (node (lf 918828891648401540) (lf 15771959336) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670225) (lf 6241869851) (lf 1720444884832075870)) (node (node (lf 47832447049751) (lf 125359358771296) (lf 47832447049751) (lf 47832447049751)) (lf 483357) (lf 140202833862863) (lf 3309867)) (node (lf 10625756950164884652048) (lf 56630687883271) (lf 1044962122311188646) (lf 3408231))) (node (node (node (lf 10000375941) (lf 123155906297886) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123400) (lf 123709085573265) (lf 16980582645)) (node (node (lf 82209907429036952849072140) (lf 139650057355316) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12550840499) (lf 53332555767885) (lf 141304291885304)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 4228309023) (lf 6510338141) (lf 3408193)) (node (lf 1351843) (lf 14027382921) (lf 15638241449) (lf 3359091))) (node (node (node (lf 9597689991) (lf 1335363) (lf 9597689991) (lf 9597689991)) (lf 368677) (lf 14430134419) (lf 140754200461496)) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (lf 1098979476296204436) (lf 123709890928797) (lf 3514795)) (node (lf 86322065875085) (lf 140200551768223) (lf 1013431976714698912) (lf 3342667)) (node (lf 125906229469349) (lf 1679555) (lf 8389500973) (lf 3473791))) (node (node (node (lf 9731907717) (lf 2031651) (lf 9731907717) (lf 9731907717)) (lf 11879702671) (lf 1761367) (lf 2072701)) (node (node (lf 10537312389) (lf 123159530176596) (lf 10537312389) (lf 10537312389)) (lf 12416639145) (lf 69825498701911) (lf 3359007)) (node (lf 122606352326811) (lf 1613893) (lf 9003074085041039229092) (lf 3277149)) (node (lf 56628540137479) (lf 14832771277) (lf 69826438291503) (lf 126453501706256)))) (node (node (node (node (lf 1089541) (lf 16644276252) (lf 1089541) (lf 1089541)) (lf 89464347790445215167578120) (lf 16040714439) (lf 1666398938913718322)) (node (node (lf 9961593105863934074886) (lf 100067638165556) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318390276241) (lf 14832853147) (lf 141304358887647)) (node (node (lf 12416458901) (lf 16644833376) (lf 12416458901) (lf 12416458901)) (lf 434205) (lf 122610245099679) (lf 3391797)) (node (lf 10805829777) (lf 15503843527) (lf 7047274597) (lf 3178861))) (node (node (node (lf 13221666949) (lf 15771877406) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 15101206673) (lf 16980549861)) (node (node (lf 114910844690577) (lf 117659958689846) (lf 114910844690577) (lf 114910844690577)) (lf 12550824083) (lf 53332555702301) (lf 3162371)) (node (node (lf 102815008776339) (lf 16912449643) (lf 102815008776339) (lf 102815008776339)) (lf 8523341855) (lf 6510223393) (lf 3522881)) (node (lf 1351717) (lf 15637979273) (lf 909419) (lf 3187075))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 6241820741) (lf 2056315)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 1396146124410372118) (lf 139103053717709) (lf 3211529)) (node (lf 121506572181645) (lf 516145) (lf 1859683) (lf 3375445)) (node (lf 6641602578041397330052) (lf 1794243) (lf 139104127590573) (lf 86871082516496))) (node (node (node (lf 11342520453) (lf 17046683683) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 5839052823) (lf 141304224768221)) (node (node (lf 14295408773) (lf 15772319828) (lf 14295408773) (lf 14295408773)) (lf 136901614280873) (lf 69825498701855) (lf 3227941)) (node (lf 999887088878043278) (lf 11953868503918561476612) (lf 57731273482279) (lf 3408225)) (node (lf 96218610196615) (lf 13758931085) (lf 131407143362735) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc7c34784e3103d 0xb3431382d6929b 0xb5e15a82e8859b 0x253e08181d50599) (w 0xd1c4a8c6610d35 0x25562d883c692a7 0x255e039807d0039 0x1eac3c5c7c70f15)) (q (w 0x256e1ff809692b3 0x1a3634886210d19 0x1d9a348c5230909 0x1f4439247678fa2) (w 0x1f163e387c492bb 0x3124afc5eb0d31 0x25861f0809b014a 0xb724b1c62b0d49))) (q (q (w 0x1cb44b2c69b0c32 0x1db436a86d70faa 0x143c1f046d58ed6 0x189423746d78a32) (w 0x18ac238446f88ea 0x45c15582dc88eb 0xafc15e835a92cf 0x25a63e887ce857f)) (q (w 0xe74245496b8f86 0x11ca4b7c51112db 0x25ce08489718712 0x19ec4bac7c50f55) (w 0x190c4a349778c16 0x68409549798c7a 0x25f62b0858292f7 0x19724bfc10108e1)))) (q (q (q (w 0x1ad418185b90c6e 0x22a444188b50cbb 0x19ac34549819166 0x1b6c3db861e9307) (w 0x261631d86528f6f 0x261e2dc86af0cb5 0x262617e83011131 0x260a4c5c1a10249)) (q (w 0x1abc329498d8d62 0x248448f85ad131f 0x247a4c8c9191246 0x248c4478921130e) (w 0x264e4ae871c930f 0x196a4cac35505d9 0x221446589978b72 0x266e1aa82e89333))) (q (q (w 0x1dfc3b0c7c70ec1 0x267e2db8574933b 0x1e0a4d0c3a30b2d 0x1f642a087838f0a) (w 0x1b4c38f82c69347 0x26961d184888da7 0x121a4d3c6370cad 0xe0423649a98a2a)) (q (w 0x220c18188b29357 0x19ac34449899312 0x26be1d2848a935b 0x19244bf49b18a4e) (w 0x26d619c869a9367 0x1cd24dbc7d10e69 0xd8c16d89b992ba 0x26f60cc817c9377))))) (q (q (q (q (w 0x26fe40481011021 0x5fa4e0c38108dd 0x1c9416d49c38332 0x271e3428574938b) (w 0x186415686970691 0x272608088828693 0x1f443d449cb9116 0x18444e7c795139b)) (q (w 0x18f431b88b493a3 0x2756293848a93a7 0x275e44f81011179 0x24024ecc5b90cb1) (w 0x1bd24edc8b30202 0x190448046cd8d9a 0x40445a46f58c6e 0x40448249dd9206))) (q (q (w 0x1dec3aa49df916e 0x278611e83d30e2e 0x278e32186371165 0x3d44f2c2b905a1) (w 0x27a61d2801c93cf 0x1c6611e86d10e31 0x19644f5c6250911 0x113c23849ed874a)) (q (w 0x27c6321868a93df 0x4924f9c527090d 0x3ec45249f58332 0x11c24dfc9bf01f2) (w 0x20a24fbc4e30c82 0xfd41e549f98332 0x1f1c38f49fb8792 0x21e4475801c8e3f)))) (q (q (q (w 0x27f61d2848891d7 0xe0427080f308dd 0xd361a6824e93ff 0xd8c4dbc9b70f9d) (w 0x1d8e3c287629403 0x12224f4c37113d1 0x15343454a038c66 0x6940cc8836940b)) (q (w 0x6dc0dc8234940f 0x282e2e6868c9413 0x122a506c50b135d 0x1f443ca4a0f8a2a) (w 0x2272509c7891423 0x199c34d4a158606 0x286631982ea942f 0x8f250dc66d0951))) (q (q (w 0x13544c647178e2e 0x146c2ad4a1d8c82 0xc0c48f4a1f8342 0x27343e74a21911e) (w 0x288e24f8558939b 0x8da512c9cd0d31 0x12a2513c5b1040e 0x257a09ec459027a)) (q (w 0x20c400e4a29936e 0xbac4284827904e 0xb42418c1b90376 0x1f22515c2b50c86) (w 0x13844e04a2d8f7a 0xf341fb846e945f 0x114c1f089570702 0x1ab435c495788a2)))))) (q (q (q (q (q (w 0xf8424d84cd093a 0x255c23984710702 0x3bc00e495786e2 0x255e1b8895701fe) (w 0x3dc518c31f1025 0x28c2519c301114e 0x229c519801d01d6 0x492519c1b90602)) (q (w 0x6543f88a358106 0xa644dd4a37830a 0x244c35789150672 0x22340f48a370642) (w 0xbec51988bf0556 0x194c18088a70606 0x17c2c783a30cb2 0xc8448949bb86e2))) (q (q (w 0x18f419088a69467 0x28e631b8a379226 0x4aa51dc1910a81 0x28e44dd4a3d8106) (w 0x18ac35649bb8746 0x229251cc52713e6 0xc0444f4a3f8602 0xbec45e4a4185f6)) (q (w 0x291619c82da9487 0x18dc523c3211205 0x292632d8653147e 0x18f4525c3211149) (w 0x3dc0964a4d891a 0x1c243de8738949f 0x293652689ba94a3 0x293432c8321147d)))) (q (q (q (w 0x163c4dd848d1206 0x26f40ab8124949b 0x204441980830182 0x6540c9818d0fde) (w 0x1b6c39a8363030a 0x9f413d82730e4a 0x222c10782db0532 0xbec18183390556)) (q (w 0x19644828a43147e 0x292452686370d5e 0x163c02f81e90372 0x14aa060c9bb091a) (w 0x60c0be841d0946 0x18d433f84708a57 0x120c36c876e8cff 0xe7c4ab49bb8e5e))) (q (q (w 0x16442c7805f0372 0xc0c107824b04f6 0x17c0dc853505f6 0x30431d86530cb2) (w 0xe1c2bc40c18b1e 0x1dae3de876a92af 0x290e0c6833f06c5 0x1ca2524c66b0d49)) (q (w 0xb6c394c7d50f7a 0x1eec3624a4d8d36 0x2956004871514a7 0x15d42bc82610bcd) (w 0x1c263de870894af 0xf4c0048a530ea1 0x1b6e36d89c494a7 0x271609c84d10951))))) (q (q (q (q (w 0xb6a52cc5dd0ae9 0xaac16d4a5b8c36 0x297e0e3856c94bb 0x60c0bf830b06b5) (w 0x1b3e36886ce94c3 0x18d2368c2b901b9 0x1e143b64a638576 0x279607889e48edb)) (q (w 0x1694532c1c70439 0x29a615d824e94cf 0x2932535c33914b9 0x29b633084ff068e) (w 0x194a537c5cf1185 0x93a538c6a70c42 0x1b1400446738ce6 0x18e42ba46c58d8e))) (q (q (w 0x29ce09b81808d8f 0xba253ac3ed0cf5 0x29a60dc820914d2 0x1c3a53bc2b5059d) (w 0x1b64397470f8db2 0x1a6253cc2db0e5f 0x1b643914a7b865a 0x295652a823c94fb)) (q (w 0x1ab238ac7150479 0x18542b44a7f865a 0x1d463a883d29503 0x1e043d7c7b10f5d) (w 0x24b4357892e9507 0x2a1e31682d4950b 0x19c429081390951 0x2a2e14f824e9513)))) (q (q (q (w 0x1c1a546c29914cd 0x1b643da4a8f8f16 0x1b66217873f0c26 0xb02548c03d05a1) (w 0xbd453b4a9381b2 0x2a5e17a82d6952b 0x1a6a54cc5df0aed 0x2a765228a9b8c32)) (q (w 0x1afe36086bf0011 0x1c2a360c7670e39 0x172c339470b8f62 0x2a7e19b82e08ce7) (w 0x202a550c66b0d4d 0x109c1e64aa38976 0x2a9e1c78578954b 0x2aa6313864d05d1))) (q (q (w 0x58a555c4ef090d 0x13dc44e4aad826a 0x4d406e4aaf911a 0x114c15e80f31563) (w 0x4d409d835c9567 0x2ade31d8658956b 0x1c9455cc7d10e09 0x2aee27184708e4b)) (q (w 0x226a55ec2970ff9 0xc0c32d4abf8606 0x2b0e0cc81269583 0x2972562c185024d) (w 0xcfc34d4ac7866e 0x2b2e2e7867a9593 0x121a566c303156d 0xc3c31a4acf889e))))))) (q (q (q (q (q (q (w 0x21c0964ad18622 0x196256ac30315a7 0x183256bc3010c7a 0xa3456cc697139a) (w 0x19844da4adb8be6 0x252a56fc4f715bb 0x18dc45b8ae18642 0x83a571c65315ae)) (q (w 0x9ec32d82fb0606 0x17c0dc8ae314e2 0xd8c4dc82e094e3 0x163c2c88a7095c7) (w 0x18f417a86548b23 0x248c35a8ae08cab 0x11ba538c5910182 0x2b5c45b4ae586ee))) (q (q (w 0x2b5a538c58f14e2 0x18e432c4ae78b1e 0x2b9c19088a895d3 0x1acc06086af1242) (w 0x8722c8c59114e2 0x113c2394a718e1e 0x2bae3e8878895cf 0xba2564c5071591)) (q (w 0x186c2b54aed85f6 0x1c8c3c68aef858e 0x1f343e487410f7a 0x2896512860c8e47) (w 0x1f3a578c5eb0d2d 0x273430847cf95d6 0x2bce3de87d495d7 0xd7257ac63b0cad)))) (q (q (q (w 0x165a57bc23f0486 0x1e3257cc5a70ac6 0x2a4454a4a2d945a 0x142c2424a91856a) (w 0x115c2444afb88aa 0x2bfe28d86a895fb 0xb3a580c5b30795 0x2c0e12182b703c6)) (q (w 0xb32582c05f05d5 0x107c3024b07837e 0x17d42fb89e09613 0x2c2e4e785828bef) (w 0x1962586c5630b29 0x1ef43d64b0f8b5a 0x8423d6c7990c1a 0x28641748b1184f6))) (q (q (w 0x1eb42c24b138c66 0x2c5602c812a8f5b 0xbac1748b051621 0x141c4a94b118912) (w 0x2c664ac860c962f 0x51a58dc6150b05 0x15720bec17d0a1e 0x1e3258ec4d90872)) (q (w 0x1734344478d8f7a 0x2bce5798798963f 0x20aa590c4ef0ab5 0x1b5e45188b10dae) (w 0x2c423cdc7b10f35 0x132c2ac4b119062 0x2ae43ca4b238a16 0x293e03e8a4e8f2b))))) (q (q (q (q (w 0x210a55cc5e90d49 0x2c96489894b0a0e 0x2c9e244858f05d5 0x49a3c7c7b10f1d) (w 0x2ba2594c12b0062 0x3e41664b2b8b4e 0x4de09b8312965b 0xb32597c3770789)) (q (w 0x2502598c0310066 0x17ac47d4b338d12 0x2cde02d8596966b 0x184a59cc10108e5) (w 0xb3a59dc67b12ea 0x2259ec6230c62 0x198459d46cf8d9e 0x2d06289848a967f))) (q (q (w 0xd325a1c20d05d5 0x9fc173434d86a6 0xb9e33583530d4e 0xad416b827b05d5) (w 0x26de4db869c968b 0xf2a5a3c5610b09 0x144c2434b49874e 0x1f643b684829697)) (q (w 0x2d3e19682ec969b 0x17a43564b5183d2 0x1cfe3a0873e96a7 0xd44176827d0305) (w 0x2d561a682d684fb 0xb425abc03902d1 0x29c2124b59856a 0x2d6e06b8634814f)))) (q (q (q (w 0x20c23ccc7bd0f31 0x22405d47bd85b2 0x1bee3a086fa96bb 0x2b223a0c6610d31) (w 0xc9c4054b5f8cc2 0xc9c40c4b61919a 0xb425b2c93716c7 0x25fe4bf8b678c66)) (q (w 0x28065af833f1401 0x2da642181171199 0x2dae34386290af5 0x19cc127834f0d51) (w 0xe412f81e296db 0x256e01d895a96df 0xb025b7c1b716dd 0x172c33a42c18376))) (q (q (w 0x18062e386008ceb 0x180a1d7c371075d 0xdd42b246038b8e 0x116e1b9845a8acb) (w 0x83a1c8c36f0721 0x6e4109420f8372 0x8460dc82108427 0x1792302c5c70c09)) (q (w 0x17142f345e58b8a 0x78e0db81e28bcf 0x7920efc1b703bd 0x6dc0f341e5836e) (w 0x7860db81e083cf 0x2a4a54ac63d1529 0x171c5844a93861e 0x176e2de85da9613)))))) (q (q (q (q (q (w 0x7ea0fcc1b103f1 0xda41cc41fb8362 0xe6e1b4839a8733 0x17e21bfc36706fd) (w 0x6bc0e745f98b7e 0x2dc6321898c839f 0x255a513c075144d 0x18fc54c49578c8a)) (q (w 0x2a4617a8a909533 0x2ce2553c645154d 0x45c54f4b398c92 0x2dae31f8b6a953f) (w 0x2532581c24d1605 0x190433f494d8c82 0x17de2df85f68cff 0x2582588c2d91621))) (q (q (w 0xaac1a44961802e 0x1b2e36580088693 0x22361c6c30011 0x1bbc06840098d92) (w 0x1b26388823c81a3 0x9c211ec7130479 0x1d3c1e942718e36 0x1c463a983d28ddf)) (q (w 0xf4a389c75507a5 0x1d641f943d38eae 0x12663ba849887e7 0x1bda30fc7b90c3d) (w 0x1f1c1f946f78fa2 0x12663e3849887e7 0x1baa30fc7c70c3d 0x1ec413846eb8f62)))) (q (q (q (w 0x1bb63c286ec84e3 0x34237cc7850df1 0x1efc36440d18f0a 0x1b0e3e086c28d93) (w 0x1bba11ec7c10479 0x1eec37846ef8f82 0x1bfe3dd86fe8de3 0x1d0a381c7bb0e05)) (q (w 0x1eec3a4471b8f76 0x263d280088e87 0x1b82388c7a50e21 0x1dec37446e18ef6) (w 0x1bf63bd86fc8dd3 0x1d2a3a2c77b0e89 0x1dec3ae47498ef6 0x1d3e3bd87708e97))) (q (q (w 0x1b2a3a9c77b0ef1 0x1dec38946cb8ef6 0x1b8e39986e28e27 0x721edc3db0039) (w 0xdbc00e437386e6 0x1cce42a801c86df 0x723aac8e70039 0xdc400e436586ca)) (q (w 0xdd61ba801c86e3 0x721ebc3d70039 0x222400e43df87be 0x1d6646f801c8eaf) (w 0x723aec8d30039 0x23cc00e477191de 0x1de646b801c8eeb 0x723bdc8bb0039))))) (q (q (q (q (w 0x236c00e478591c6 0x1ec6451801c8f4b 0x723dcc7ed0039 0x6c1f0401d901e) (w 0x1eee42c83e08037 0xf82008c01107c1 0x21d43dd4017802e 0x15960de856487c3)) (q (w 0x1cca3ddc1bb1525 0x21cc3aa4733835a 0xd9642b83648eab 0x2a421bac1bd06e9) (w 0x21243ab47bf8c7a 0x1d6643487588eaf 0x1dc23aec85d0eb9 0x22043ba477190fa))) (q (q (w 0x1de643087788eeb 0x1e123bdc8510ef5 0x21943d2478590da 0x1ec642687b08f4b) (w 0x723dcc7e30f71 0x29a4176401d900a 0x1f1e00589608f83 0x15ba3e8c1c715dd)) (q (w 0xc8441047e3838e 0x6c47547ed863e 0x201649e8011002e 0x203e19b811705b9) (w 0x21462868517002d 0x11c442ac62b0d15 0x218626a88598c82 0x1f140b7814d0cf5)))) (q (q (q (w 0x2c5c3ed87d30df6 0x173c3308507068e 0x21ce1a682e8829b 0x21d607780ff0ead) (w 0x2924354828306b1 0x17ac45648898cd6 0xcfc19b88ce9147 0x234e155880e9177)) (q (w 0x235e19083271011 0x236e50c820306e5 0x15aa46fc6411305 0x1a32471c7210f1e) (w 0x12ac2a048e789c6 0x23ce33489b491df 0xadc4b0c03d059d 0x2dbc0b44a699606))) (q (q (w 0x185433d4a91859a 0x2a4e3c587c50ad6 0x1126224844714a5 0x1792529c70f0449) (w 0x7cc52a4aef84c2 0x19ac3544b1783da 0xadc53482d096e7 0x17ac0f8858496eb)) (q (w 0x13cc50b4b778ac2 0x10a421583d296f3 0x2df6316868e96f7 0x23c04882d50bca) (w 0x182a047c16916de 0x18ac2444b7f8ba2 0x2e0e0f88b469703 0x18325c2c2b7026d)))))))) (q (q (q (q (q (q (q (w 0x8725c3c5bd0b7e 0x27125c4c1b1035e 0x2716336851f08aa 0x2e2e15c845701b9) (w 0x176a078c0f1026a 0xb725c6c7130f42 0x16944954b8f8566 0x2e4e2e689ac9723)) (q (w 0x2d1a5cac51d1009 0x7c42c44b978bd6 0xf125cdc5611733 0x41c2384b9d8742) (w 0x2e8632184e3173f 0x1a425d1c4010d15 0x137c4d54ba5873a 0x149428f88049357))) (q (q (w 0x160a5d4c487174f 0x24d45d5c5610bd6 0xb6a5d6c3930746 0x5c3ba4baf8c32) (w 0x32a5d8c9450022 0x23403c8011086a 0xd0e1a1869a9767 0x6bc0da856b10cd)) (q (w 0x2ede37d816e976b 0x1cbc4b2c96912c9 0x15a25dcc7870efa 0x23744768bbb8b9e) (w 0x2a4a5dec36706da 0x21ec5dfc5cf0972 0x19ea5e0c1af10ce 0x19244b94bc38b86)))) (q (q (q (w 0x2f161d1848492e7 0x2f0a5e3c5c10ad5 0x2a0433d4bc38b7a 0x14e02985889503) (w 0x9ae1358267168d 0x1aa2029c05100a5 0x2f2633583550a4e 0xdfa5e5c5271085)) (q (w 0x2f2c4a54bcd87ca 0x2f3e19682da9797 0x5ca5e8c5610ad1 0xe8c2c9409f813e) (w 0x2f1e2de8bc697a7 0xbba5eac04106dd 0x5c3ac4bd78412 0x2f525ecc0110036))) (q (q (w 0x13bc2454bd5836e 0xd8a5eec39317b7 0x19a434c4bdf8676 0x11cc1fd84ea97c3) (w 0x2f9600d837097c7 0x15b25f3c32d0d4d 0x5c3bc4be98392 0x2fae487801b0022)) (q (w 0x29461b18a510445 0x279a5f6c72f05c1 0x26dc1b149e78c92 0x13942688804936f) (w 0x2fc6337868e97df 0x2e0c5f9caf30d39 0x2e9e5d3848a97eb 0x88a4b2c95d12c9))))) (q (q (q (q (w 0x19b44024bf78f2a 0x19ec516856897f3 0x1622516c5d907ca 0x15842d08b830822) (w 0x113c5e24bfb83e2 0x2ff62f48696978b 0xf2a5ffc3930915 0x1efc0f14c018746)) (q (w 0x300e17a863d14ee 0x1e72602ca9715ee 0x13cc3894c078e5e 0x13cc3a84c0989f6) (w 0x1b6c3824c0b89f6 0x3036547856c8db7 0x2ec64a2801b1761 0x303e48285271065))) (q (q (w 0x2a764ae89691539 0x20ba608c5e90d39 0x1622609c8f10a4e 0x16842b081f117ee) (w 0x305635789ac97ef 0x2f9260bc4b91199 0xdc25f2c39d074a 0x2a0c2a04c1981ea)) (q (w 0x25ca60dc6131507 0xe141e64973889e 0x198c33d4c1d8876 0x2a961bb8aa4983f) (w 0x1212610c3a30915 0xf2a611c39d0a4a 0x10d41e54c2580de 0x27ec1c883c8984f)))) (q (q (q (w 0x259619c89649853 0x165c2c9827f041d 0x307603c8c1c9857 0x1592616c5650c69) (w 0xd41e145658b92 0xe441e14c2f8796 0x259439a83629863 0x13fc4db4c338672)) (q (w 0x7c45714c359176 0x30e60f88a50986f 0x30ee16c88311625 0x180a4b0c96105a1) (w 0x2dcc5248c3d8506 0x2e8e5d18c14987f 0x1e41c2843b0789 0x198451483629883))) (q (q (w 0x2d1c10b860c9453 0xdca621c7af0ad6 0xe441e24c4588ae 0x31261b98059188f) (w 0x1a5a625c4270a81 0x98454a4c4d8cc2 0x1abc3358c030d12 0xcfc4db4c4f8c7a)) (q (w 0x1ce2629c4ff18a3 0x181262ac3630f32 0xa3c5ef4c578832 0x2f7e1358362851f) (w 0xb6a62cc0550731 0xb7a62dc33503ea 0x102c2c14c5d83ee 0x14742424c5f881a)))))) (q (q (q (q (q (w 0x16462c8859498c3 0x78a631c6930b26 0x10cc2ad4c65870e 0x2ba634c51918cf) (w 0xa060c0817f0502 0x1f4a635c3dd0a1e 0x198456c4c6d8c3e 0x180c3534ad98bd6)) (q (w 0x31c635a89a698df 0x532639c6b30cad 0x57c04d414d822e 0x32412e80370806) (w 0x18ec23940378186 0x173c3308a248137 0x2896039875682bf 0x31d6093812b01da))) (q (q (w 0x4b263bc3a315f9 0x31d463cc07d01fa 0x151c5024c759106 0x31ee22d8634940b) (w 0x26d2593cb271621 0x1d8c2324c7d89de 0x2cde02c8b368ec7 0x31fe17580590251)) (q (w 0x1222640c44f13f9 0x10bc3094c839432 0x321e0398372990b 0x1222644c5b315d1) (w 0x67c0954c8b8772 0x17ac34e4c8d80d6 0x324619f84ff191f 0x15ce020857303c5)))) (q (q (q (w 0x3192649c3930b25 0x3dc3ab4c658712 0x3042ca4c9581d6 0xd4457640c18b26) (w 0x169c2b186c6992f 0x326e22784889933 0x2be2632cc6508dd 0x158c0604c9d841a)) (q (w 0x15845dd4c9f8b4e 0x32861ea84e89777 0x11b24e6c9cd0c15 0xe1c2364ca3889e) (w 0x329e26a868c994b 0x15aa654caf30d31 0xb6a655c5610b3e 0x18d2656c1b10366))) (q (q (w 0x11b2657c6390ac6 0x12942434cb18712 0xce44784cb38946 0x32c631d8cb0996b) (w 0x2f5265bc3011141 0x32e616682d10572 0x32d62ac86b31969 0x32ee28386d50905)) (q (w 0x11c465ec0d306c9 0x127c252863b1962 0x16cc3dd8c2c997f 0x195c32983010b5a) (w 0x30b647284a5094e 0x330631d848d11a1 0x2032661c11f0ab1 0x31e40d28cc5864e))))) (q (q (q (q (w 0x23b419088a10602 0x123446c4cc78d6a 0x23546168cc71993 0x331e6598cbf11a2) (w 0x32fc468848d11a9 0x33144764cb39966 0x30b41b286b5027a 0x32cc46c84a7198e)) (q (w 0x23b2616c4a3093e 0x18dc4508cb38642 0x30b66168cbf8c7a 0x45c5af85071699) (w 0x32f25a6c36b06d2 0x3f41b24cbd81fe 0x332e1c4846e998f 0x10fc2ab4ccd820a))) (q (q (w 0xd92668c1a7199f 0x30b44744cd38712 0x17ec1cf8592985b 0x1dbe5db876e99ab) (w 0x155a5dbc44f13e5 0x24c0b44cd7884e 0x1444219855699b3 0x2f4e2b18bd299b7)) (q (w 0x45c1b583691975 0xda43b784829977 0x21c182476f86d6 0xd9266ec125024e) (w 0x49266fc01b0022 0xe1c2394ce180fa 0x339618f88a099c7 0x77a673c41b0305)))) (q (q (q (w 0x21c0944ce984c2 0xdb41b48b9899d7 0x331e0698cc699db 0xb440ee82b906c9) (w 0x138c3474cef859a 0x30bc6184cf18c82 0x34c082836499e7 0x45c27c876e99eb)) (q (w 0x3fc2718cca99ef 0x78404c80429997 0x4941808303033e 0x271c32940998252) (w 0x137c03e80990b66 0x334c04d846f0c5e 0x332c0a381430486 0x2661b2863701fe))) (q (q (w 0x22840f0c30112c1 0x18dc406831f138f 0x33e631b81e099a7 0x150267dc30313b1) (w 0x1cf43c18cfd885e 0x20bc14b84ff06c6 0x4940d181990fd6 0x3dc03e8cfb110e)) (q (w 0x49267fc3390c6e 0x340e07b8d0180ee 0x33fc0c281950fd6 0x16b44704cff99a6) (w 0xdb41b38a5e9a0b 0x29c653887929a0f 0xa640e38d0703e2 0x16cc2d688dd11c2))))))) (q (q (q (q (q (q (w 0x194c181859d110e 0x271c35786370cae 0x271e67f88f10c6e 0xdb41b5865f0f6d) (w 0x5a4017812499ff 0xe8c2cc402f81ee 0x29ac30981e90b3a 0x23842e6895d0f5e)) (q (w 0x17ac34787350e76 0x30d418883630bd2 0x20bc0a4842f053a 0xbc0d181990fd6) (w 0xce41b28637185a 0x22e447486af11e2 0x1faa61ac48d11aa 0x6140ca8169011a))) (q (q (w 0x34261818656811b 0xce41b18299110e 0x19ac67f88f10e6a 0x18dc0468c350d16) (w 0x22e447480f70556 0x3dc670408d86ca 0x33e404688a0986b 0xd9466989c70956)) (q (w 0x30b4474809911a2 0xfe4008408d9172 0x6742ac855d0a32 0x1a34345866f0292) (w 0x1ad431b88e509ba 0x271e0d08c688133 0xc4434584d90022 0x1ad404c81470286)))) (q (q (q (w 0x30b4472808d11b2 0x2361b288e90c6e 0x5541808b310259 0x253c54840998206) (w 0x264180819919de 0xc3c0a481470206 0x18dc616808d0f76 0x1e4a046c36511d2)) (q (w 0xc3e163809994fa 0x6c4a7c39d0911 0x1592548c0db11ca 0x18d434785dd134a) (w 0x2cc606d863701b2 0x5dc18f8cb7024d 0x203460a852f196f 0x2cc426c84e50802))) (q (q (w 0x36c0698637090e 0x2342548ca9107aa 0x1a2c23886b51992 0x33260cf8a349663) (w 0x3394669c30105a1 0x138c672c80d19c3 0x34c31b848d11a2 0x13746724cef81b2)) (q (w 0x34c06c8cef11b2 0x34c06d8b310c6e 0x2a4654888d50c6e 0x3382598ccd31141) (w 0x32ec4174ce18c6e 0x364670880d026a 0x15a2672c33901a6 0x237434d87cf8f9e))))) (q (q (q (q (w 0x136434685cd0bba 0x13bc288859d0036 0x339446a84870ca6 0xdb41b388e50d6a) (w 0x339619c80db0c6e 0x121c244841d0a5d 0x20bc65d88d519df 0x33844064cf991e2)) (q (w 0xce46728cf9026a 0x23c406c80db01a6 0x2a46548865f0cd6 0x194a670c6af16e5) (w 0x32dc0a24ce58b5a 0x36c24380d3101a 0x22e4548808c996f 0x11ca046c8e9185a))) (q (q (w 0x11c2548c47107f6 0xcac4504be397c6 0x32f45f1863319a6 0x32f631d88ed101a) (w 0x33da67cc1950fd5 0x6140cc882f066e 0x4bc03e812519ef 0x113c46a836519ea)) (q (w 0x23a431d89711172 0x23465e836519ea 0x25c646c8c2d11d2 0x2cc267fc3370edd) (w 0x33d44b880d90642 0x23a4616863b197a 0x25b206cc08d11da 0x18f40f0496d8a4a)))) (q (q (q (w 0xd9409a8cc483c3 0xaa415588a103c2 0xdb41b586610f6e 0x32da0f0c75f11da) (w 0x1f41b28135027e 0x78423280df024a 0xd9c1b581771826 0x23540b588ed0972)) (q (w 0x203407288a0827f 0x49409481990602 0x168c676417781be 0x11943af8a1103c3) (w 0x1f4470888702ee 0x115c1b983a319f6 0x4fc243848b0c4a 0x12e41b3836b10ae))) (q (q (w 0xd8a09fc8d511da 0x1fac4438177852e 0x6140d18303066e 0x50c07b81250252) (w 0x36417800d00fa 0x221c45081f1158d 0x221a3f5c3030602 0x1fac094808703c2)) (q (w 0x34c06d89a511c2 0x1cbc39f800d06ca 0x20bc3af8a110eca 0xe8c2d689fa801b) (w 0x1d9619088a083c3 0x2cc609489718602 0xee465bcad70ec9 0x1f41b280db0912)))))) (q (q (q (q (q (w 0x3423280df1662 0xd9c1b588d5027e 0x12e44748c2d1172 0x23b406c88d111b2) (w 0xc0c443400d811a 0x2cc62f48582827f 0x364468848d0019 0x32dc476400d91b2)) (q (w 0x259a616c59d01b3 0x235419b81171376 0xda428d8513105e 0x2b724ddc4ef06d6) (w 0x26ec478866118da 0xaac1b6836b09de 0x31b62d986529377 0x18f43b24cbd8c72))) (q (q (w 0x23b44b88c73198b 0x36474808d001a 0x257c67acaf30b05 0x342e1b683690bd6) (w 0x1e243db82a919a5 0x342c4708b2b177a 0xc84450863d198e 0x3447886610672)) (q (w 0x25c41b6836b185a 0x22e4474808d11da 0x1da43c58bbc801b 0x20bc46a81170906) (w 0xda4277851b0a26 0x33d4578408d86d6 0x19841b683690bd6 0xd1c283876e8ed3)))) (q (q (q (w 0x25c62d386528edf 0x61421384ab0aad 0x1f2c1b186130cf6 0x1e2c3c7873f0f56) (w 0x23742e78bbd0f26 0xe2c2bc4c2d91da 0x33b2669c1dd198f 0x33d64438bbd1426)) (q (w 0x1edc2c1865f1571 0xdb41b583691422 0x341c0e3830e9573 0x34363598652861f) (w 0x33d2687c0730255 0x34142ce8cf58b72 0x344e45c8d118b66 0x18dc58186510d11))) (q (q (w 0xb540ac868e9607 0x18cc22a8b03028e 0x22840df85cd0c56 0x341c2b68569090e) (w 0x4c1b6836711ba 0x221c31b859d0016 0xeae1d5848a9607 0x20ba581c5b31605)) (q (w 0x1fae28a8c710fd6 0x345619b818d06c5 0xce46474d178532 0x13bc68b8c131a33) (w 0x1f5c58187eb11b2 0x1e6c39f872f0f16 0x221c676879d0f2e 0x16b447085b90b3a))))) (q (q (q (q (w 0x1fae00688b91a26 0x1cb2581c5a31a15 0x19e42b446f98df2 0xce45f985828cf3) (w 0x304e35788f10bd6 0x304a689c5a3110d 0x344a609c36d06d2 0x194c32c8c130606)) (q (w 0x13bc65b88ed0c6e 0x1fac00688b9135e 0x82c2108604996f 0x5a689c5970b26) (w 0x1224245841708aa 0x345e02c83cb13f6 0xeb468dc62f0911 0x2d04689848a9a3b))) (q (q (w 0x345c2cb4d13875a 0x23841d68d1d1a2f 0x3447287eb196e 0x32de0d285588fd7) (w 0x33fe08b818519fd 0x77a68fccc10ca5 0x362690c5790bc2 0xc7c4064d238d5e)) (q (w 0x349267bccf71a4b 0x228467b812501f6 0x12344688ad700e6 0x16b456b4cf78b5a) (w 0x23b419088a11a4f 0x33de67b88d90d6a 0x18ec31c8b371851 0x16b41d386530c46)))) (q (q (q (w 0x6742ac4d298016 0x22e467b8d289a57 0x1fac46a800d025e 0x34b619c82dc99ef) (w 0xc2c6374d2f8556 0x52429982490622 0x15642ae84a3082e 0x13bc67f43118026)) (q (w 0x1da2637c82f025e 0x30f43544cff8a0e 0x1dbc4784d318d4a 0x10cc00b84a71a62) (w 0x61463785550872 0x236409788e50622 0xc4646a882f022e 0x156c4288b4d11e1))) (q (q (w 0x55447680170866 0x127c0a184dd09b6 0x236400988e50622 0x23b20a1c8d5105e) (w 0x1acc35a88f1169a 0x236446a882f0286 0x167417f86588287 0x342c31e8155910e)) (q (w 0xc8419c88a11606 0x1ad447888ed0cc2 0x1cbc52243118d66 0x1dbe30c84a78f3a) (w 0xda42f58b030b1a 0x163619c81f106da 0x2364188865b027e 0x31be45c8cf711c2))))))))) (q (q (q (q (q (q (q (q (w 0x16e4699c58d110d 0x22e467b88e118de 0x34d66348d3098df 0x19ac670817582ea) (w 0x16cc67a4d378a36 0x5d457f4cf58b3a 0x34dc67a86530c42 0xc4463788f10a36)) (q (w 0x1fac00688d90286 0x50e67b88e11172 0x194a0baccf51a3d 0x2a3445043118c6e) (w 0x347e0f8830118df 0x347c094810118dd 0x1c3c039848d11a2 0x221c0f88ced0f3a))) (q (q (w 0x16742d985b911ba 0x235400681750622 0x33dc47088b90fd6 0x13dc68c400d8286) (w 0x31be31d89d882eb 0x12344688d198606 0x5d45798cec9a3f 0x33d406c41758b46)) (q (w 0x5d447886af01b3 0x50c0068d1f110e 0x1fac46a8cf711c2 0x2d9c59c400d9172) (w 0x338a0bac1010287 0x19044d547eb8c8a 0x2aea671c44f1357 0x113c55dc64101f6)))) (q (q (q (w 0x3600688e899ef 0xb7268fc0730249 0x187a37cc16f0df2 0x128c5114d378556) (w 0x34e621c85569447 0x34ee21c83830789 0x40469ec38708dd 0x35062278ca49a7f)) (q (w 0x2e2a6a1c44f1365 0x283400b4b8b81da 0x114c2384d4592de 0x352622789a49a8f) (w 0x337e472801719bd 0x1cc1d28d3b1a89 0x351613185e69a77 0x15e26a5c4530fd5))) (q (q (w 0x14642ab4d4d8ac6 0x35461fd868e9a9f 0x354e285851119bd 0x355628686710951) (w 0x1aae20b84190d55 0x355e28c850f19bd 0x1c9a6acc32b1019 0x6946924d5b8c3e)) (q (w 0x136c6ac88ec9a4b 0x10cc66f4d5d89b2 0xf2a6b0c4c91abf 0x18ac3434d63810e) (w 0x19041fa83f908da 0x359e22a84869acb 0x2b5a6b4c07d0789 0xc0458788e119ea))))) (q (q (q (q (w 0x35744504cf58c7a 0x195a6aec4d919ea 0x35b61808d6b8c7a 0x33d66b686b519e9) (w 0x15726b7c6b51965 0x33d44508d6f1a4a 0x342c4704cf59aba 0x22e2692c59d0b5a)) (q (w 0x341267ac8e919ea 0x284447488b919da 0x23a432b813f0b3a 0x23c40468ab89abb) (w 0x237450883691756 0x18e445082ab1a0a 0x22e46ae863d0c6e 0x2ae2046c59d11d2))) (q (q (w 0x167c5d588f11376 0x26ee1558a1106d2 0x355455cc4cb1ab1 0x355663185fb19be) (w 0x355447886610f6d 0x237415589bb11c2 0x18dc31c88a111da 0x194c31186250c7a)) (q (w 0x22e41b6836b011a 0x23667a88e9001a 0x26ee4748cbf0ca5 0x18e45de859f11b9) (w 0x287c4174d558c6e 0x1cbc45088b9158e 0xc040f88ced0f3a 0x16743c48d5518e6)))) (q (q (q (w 0x22e4474808d1376 0x35544788c73027e 0x236474808d0f12 0x234699830311d1) (w 0x265c443413f9172 0x22e4046813f0b1a 0x23a44dd8d0511d2 0x2d346ab882e811b)) (q (w 0x55209fcd5311aa 0x23b43308d0b1606 0xa6461641558c7a 0x16742d385af110e) (w 0x4fc0aa88e115ae 0x23b445086610672 0x1acc35a8d6f11e2 0x23a445c8cf5011a))) (q (q (w 0x19846928ad6811b 0x35bc4788cb51142 0x194c2a786b30aa6 0x23a445c86771a22) (w 0x1634470413f811a 0x2ae4450415591e2 0x1884312863d0952 0x23a40068d5f027e)) (q (w 0x19b4345400d811a 0x2346b08d5f027f 0x3447686b50c6e 0xd1c65d400d91d2) (w 0x143428788f1105e 0x354c20b88d519be 0x3604688b9001a 0x324ddc5af0cb1)))))) (q (q (q (q (q (w 0x195a006c08d0872 0x341c450808d8602 0x237467687970f16 0x16b42d9888711c2) (w 0x194c2ce88b90b72 0x2d3614c86109573 0x2ae2616ccc511d9 0x1ebc3074ab9997e)) (q (w 0x17343eb853f196b 0x17a464c869d136e 0xd8a65fcc9f070e 0x37c39f8cc919f2) (w 0x1694683830f0f26 0x12344688cbf11ba 0x20bc14c858d11c2 0x228465d88870556))) (q (q (w 0x330432c8ad70606 0x3446c833909ee 0x304c470430f9172 0x1ae4187859d0b5a) (w 0x3446c869309ee 0x23c2006c8b91572 0x16b455c800d1a46 0x1abc06c88b8861f)) (q (w 0x238455c800d11e2 0x345c615400d861e 0x49a06cc5ad0746 0x304e406830f81f2) (w 0x269265dc56301b1 0x163447080d90c5e 0x1abc67d88f1110e 0x239419088ed0c6e)))) (q (q (q (w 0x3446a8ab91172 0x221c3578154801b 0x2b5c67d8d110b5a 0x228455c88b90c7a) (w 0x3ec4f7400d801a 0x24406541558c76 0x22e61cf83ca8b1b 0xd92472c2070469)) (q (w 0x2ae607f80ef13fa 0x2c42006c00d11d1 0x32fe4d280870242 0x23a4574c2fb15d1) (w 0x33a42ba4cc1801a 0x337e312862f0af2 0x34674c2fb11d1 0x33d60778d4a99db))) (q (q (w 0x26da67cc1a5024d 0x16cc6604d0b8bd6 0x2ae42394cc191d2 0x1abc32b4ab9889e) (w 0xbac0064d118c6e 0x345c15a87649a2f 0x2384508858903d2 0x23b45de85ad0f12)) (q (w 0x16741b683691a22 0x341c450436d801a 0x33ec3c5888702ea 0x23741b48bab0f2e) (w 0xdb4478859d0c76 0x330424688d1156e 0x12344688ab71a0a 0xdb60068ce911d2))))) (q (q (q (q (w 0x5e435084170a5d 0x343c4d783a5078a 0x2c44108845500e6 0x9ec17285ad19f6) (w 0x2ae23b2c6590cae 0xdb446a88e90c76 0x1e4425d87629573 0x37c07b8d07101a)) (q (w 0xaf409488a106ca 0x27f458883b9056a 0x341b3836b0912 0x1d8e443859d19da) (w 0x18cc50c876505d1 0x19645878cfb0ec6 0x2374676800d0a6a 0xdb446a88e91982))) (q (q (w 0x11923b1cab911a2 0x61406f8541133a 0xf340958129084e 0x13bc2dc80870972) (w 0x121c4d28b1111da 0x1d8c31286270c6e 0x33b44748ab911a2 0xd9c1b5836d11aa)) (q (w 0x32fc095436d801a 0x121c32d854d024e 0x189c1b688d90c4a 0x2c9a3b1c00d05f6) (w 0x189c3b187658b72 0x1d8e00682fb0c4a 0x228440680f916b1 0x23b43b18321064e)))) (q (q (q (w 0xbec1b688d918e2 0x304c4504763801a 0x20bc19083270342 0x2ef43c4896916be) (w 0x1964639859d11e2 0x236463888ed1982 0x235400682fb06da 0x21c4bd47638ec6)) (q (w 0x23b466287628f23 0x236400682fb18e2 0xe8c5a0436d86da 0x1354320846c8ec7) (w 0x267610282ea901b 0x2ae6080864905a5 0x23a25afc6251349 0xfc094436d86da))) (q (q (w 0x16c6414bbd806a 0x294c3c94c1380b2 0x32fe1ec852e94a7 0x196c0bc83910d42) (w 0xe740958ae9156e 0xba424383b30762 0x2ef415e845715fa 0x5e42974cc185f6)) (q (w 0x195c17483d50d42 0x113c22a8a191892 0x16cc1dd86250c66 0x27f41d289af1a1e) (w 0x2ef4660836513da 0x23a417d836d10ae 0x34446594c49801a 0x1e245088bab11e2))))))) (q (q (q (q (q (q (w 0x238408088a11a0e 0x16b446e88870252 0xe1c67d859d077e 0x1234468863b156e) (w 0xdb41b48c4911aa 0x236400688e905f6 0x19641d8848891a3 0xcb458188e08763)) (q (w 0xba41b2820d110e 0x18cc22b8a1911b6 0x31cc47886610762 0x234463888ed10ae) (w 0x3447482fb177a 0x167c3b443b186da 0x23c427783a311c2 0x2d2c243848911ba))) (q (q (w 0x23b41d886250c72 0x23a417d88d118e2 0x31c461643b1801a 0x3447482fb11a2) (w 0x25ec67f882e8ed3 0x16741df88f111c2 0x1da432c8c73161e 0x235463888ed06da)) (q (w 0x23a417d88d10762 0xbec55b436d801a 0x1da62d98ae88763 0x7ea417c0870255) (w 0x97c0ef48578e06 0x237603c83c491a3 0x5c008801b0eb9 0xd3c5c24b0391fe)))) (q (q (q (w 0x3b407e875c970b 0x121c1d68c44985b 0x9e43024c458916 0x75c15b82ce9893) (w 0x330631b86589967 0x331601f846b0721 0x265a674c04103bd 0x10d40534ced85f2)) (q (w 0x2fc65f8824e814f 0x5a0a3c30b028d 0xb02185c4330872 0x350206ac0d50592) (w 0x115463042c18c8a 0x51e0a3817e8593 0x31861ee852916e6 0x33fe14284230c05))) (q (q (w 0x341652287251711 0x212a683c63d16b1 0xbec6838d178642 0x6cc0d88a6d109e) (w 0x212c195880294db 0xbec0938d070332 0x121c221861e9a0f 0x293427784f710be)) (q (w 0x213c52283390e4e 0x6d40d981b11a0e 0x110e53688250cc2 0x492526c2991a09) (w 0x86c1b18063030a 0x1cac4ae870b0e6a 0x213c14c8a450672 0x6c418182fb108e))))) (q (q (q (q (w 0x23ba536c1af0366 0x114c38684710f06 0x1f84399821b085e 0x20c03e8073108e) (w 0x6140d781b1010e 0x29b40948063024e 0x20442348ef89ee 0x341614e82990fc2)) (q (w 0x18dc24688ef10b5 0x4a4682844310f6 0x2942477c0df14da 0x2044128847067e) (w 0x18c0c281b1033e 0x184434a85409a0f 0x1c3c3c187b508c2 0x6c410d8a510e1a))) (q (q (w 0x54c4014695835e 0x216c3768cf70176 0x211c10d86950e1a 0x341c3f0842f010e) (w 0x6bc0d886590b3a 0x18c09381850c6e 0x37c53681291a0a 0x54c477885e82a7)) (q (w 0x54e06f844310f6 0x2ec30983f10115 0x1c3438786ed0f6a 0x345a045c23b0006) (w 0xc8407440bb95ae 0x86c04586e50de2 0x21c3f08847085e 0x167419388030346)))) (q (q (q (w 0x6c409381850176 0x37c0d780070006 0x1e682806310f6 0x1c045c3011a2d) (w 0x54c43f86af10f6 0x1c0458128800f 0x54c43f86af10f6 0xc9c401400781be)) (q (w 0x21fc5368127034a 0x218c35a86b310f6 0x2b5a003c0df000e 0xa645c4408b8b5e) (w 0x2d12074c70f0177 0x744627415385ea 0x6b443882cf069a 0x8ee17a82b50c7a))) (q (q (w 0x1ccc2b2830d16b5 0x7441018205049e 0x18f415a8871035a 0xb44076873287e3) (w 0xbd415a863d0f7e 0x10bc4e88b468887 0x32343f082990bd6 0x16840d88c7110c6)) (q (w 0x219c423820d10d6 0xfc4534844306ba 0x1efc167887f05d6 0xbd415a815305a2) (w 0x21aa0a9c23b0c7a 0x1da40a9423b8bd6 0xbd46b54153952e 0x2c1446d8c3a87e3)))))) (q (q (q (q (q (w 0x122c2438c4501da 0x2a5c35082d112c2 0xbd431e82b5035a 0x198c3db41ad87e2) (w 0x1a436f86ef0896 0x87c309842b085e 0x1e2c2f6870f0f56 0x2ed43d687930f12)) (q (w 0x211c43585cf0532 0x1da467d85ad10ce 0x19642ce81ad10be 0x1400181b30362) (w 0x21bc42981b5035e 0x54c43d82f50c7a 0xc63988628007 0x2bb2001c2f50c7a))) (q (q (w 0x2a3c5da4005865a 0x219c14c85cf1712 0x16742d785a7108e 0x1f5c53d8a96835b) (w 0x21ac2f585850f36 0x6c456b859d035a 0xc43f8661036a 0x1612001c15310f6)) (q (w 0x82458641538bd6 0x110e22787ea843f 0xb42225c2f31689 0xbcc34ac6490202) (w 0xe00188768dbf 0x54a372c29d06c5 0x54e2ce81b50362 0x2ee395870b0175)))) (q (q (q (w 0x1bb618086430cad 0x21da378ca4510fd 0x26e465646ed8dda 0x167432c470d86c6) (w 0x190c43b83010fc3 0x1abc526887e90a7 0x21dc437c1b30362 0x214c3768003109e)) (q (w 0x214e5f985848ddb 0x1bb4423864319f5 0x1ca434c46ed90ee 0x198452288db8672) (w 0xc42781b30362 0x21aa477c6ed10f6 0x1c1450885851976 0x21c40d882991712))) (q (q (w 0x2e224e8c215036a 0x216c5e082990e0e 0x1bb400189d1176e 0x274467d884693a3) (w 0x18f43f049d18c7a 0x26ec43547e18602 0x1cac423879b0b0a 0xcdc3868cad0532)) (q (w 0x6c44e88825031a 0x18f4001884f036a 0x2b5a386c7e10602 0x18ac24349d18b72) (w 0xcdc51c8824949b 0x1c144ae8cad065a 0x274442382991712 0xc427870d0bd2))))) (q (q (q (q (w 0x18f463988630fc2 0x6b411d470d8602 0x1c3443f88ef0cb2 0xc0431e86ed10f6) (w 0x6c463986f08477 0x18f4001884f0366 0x54c639887e8007 0x1e6c32c81ad10d6)) (q (w 0x1bb443d80030e56 0x1e4a001c3010c7a 0x219c2e7856b01d2 0x6bc2dc85b3108e) (w 0x1674376887b036a 0x6b61808ab681d3 0x123442d40e981d2 0x218c11d885f01d2))) (q (q (w 0x345c001c8770006 0x8ee1fc83cc81d3 0xfe42ba46ed8aea 0x1c3617c86588de3) (w 0x10143f0c2630bc9 0x32b41af8b8891df 0x29aa534c72f0e1e 0x19ac30f887f0e4e)) (q (w 0x6d40d981b10cbe 0xb1a536c0031096 0x212c0d781b3000e 0xbec6384a7b8006) (w 0x2c3626e868a95db 0x6cc16380e51006 0x200e001884b035e 0x21fc1968aff1049)))) (q (q (q (w 0x25745358a5d158e 0x213c53688030e3a 0x123443186b515da 0xc42584450362) (w 0x3a443d88770c6e 0x216c32086529007 0x218e074887b1006 0x2914536c6d30e4d)) (q (w 0x212c0d781b30362 0xec44274aff8006 0x1abc43f800715fe 0x216c074887b10c6) (w 0x29f43ce48639006 0x16bc4358153058e 0xc42581af0366 0x1b4c383415390c6))) (q (q (w 0x211c14c8b890da7 0x195c43f800702a6 0x6bc0d982fb1a22 0x216c32080031096) (w 0x1674074887b1006 0x16cc431400790c6 0x2bfe2dc886282a7 0x1c427859d14d1)) (q (w 0x29a657f884710c6 0x21bc320862b0d11 0x1c4278aff108e 0x200c42d80e910f6) (w 0x29a43c9856b0b9a 0x218c2ce81af036a 0x47c630887e8d13 0xc425865714d6)))))))) (q (q (q (q (q (q (q (w 0x2ac0d8859d10de 0x257416f8117104a 0xb1c399871d002e 0x3fc07784df099a) (w 0x2aec04d846d01be 0x1e4c2b683770d12 0x21c40d981b114d2 0x216c32081b5035e)) (q (w 0x213c57f88471006 0x1674074887b000e 0x1e001884b10c6 0x1e003815310cd) (w 0x1572074c0870249 0x1c43b4153882e 0x6ce15d8136800f 0x6d631286271621))) (q (q (w 0x2bf41e4838b0e65 0x21ac1d18cbb193a 0x219c2ce85a300c6 0xa645468b890436) (w 0x6bc43881b1042a 0x1c42f80031096 0x1962003c7210e16 0xc8443d41af8606)) (q (w 0x6bc399c6370d13 0x1c42380031096 0x29ec00388470b72 0x211c05d8a6a800f) (w 0x6c417d8d09109e 0x1c2ce80031096 0x1e2c2d98bb48177 0x2e2460a87070b9a)))) (q (q (q (w 0x211c05d829910fe 0x167431b8d090cae 0xc4258689000e 0x1c39986528177) (w 0x21dc001884b0176 0x1e28984848007 0x1eec09c86750c69 0x2bcc57840bb95a2)) (q (w 0x6c60d280e8835f 0x3312202c4051a89 0x18dc60a43fb87f6 0x1cce31d89ee8d13) (w 0x3292401c1011859 0xfdc6b248258c8a 0x212e2d68cc0908f 0x2dda427c6471965))) (q (q (w 0x167c5d5485b8b46 0x218e3358ba290bf 0x2e32147c189051d 0xf9c51648678b7a) (w 0x21be0c68c5290d7 0x2fd20bac64902e9 0x8fc15348718b42 0xf7429842a5854a)) (q (w 0x16845c142a78a5a 0x14c635788628a5b 0x218e1e4803f1851 0x21644c80850ff5) (w 0x21de25684b707a5 0x27c243dc56114bd 0x1904271810708ea 0x21fe477816888eb))))) (q (q (q (q (w 0x14c52a49ef8d1a 0xb1c1348307019e 0x29f452e82df043a 0x7c4155872f0e1e) (w 0x95410e42698006 0x9560f8870f04d2 0x9ac13786db0439 0x9a629681f10b42)) (q (w 0xac02980cf0d95 0x2574163856d05be 0x1c1c382871f0f16 0x158416c800d0556) (w 0xc0f885a1038e 0x95401182c68057 0xb6400682ab14fa 0x1e4c303856a80a7))) (q (q (w 0x88410e805380a6 0x7c42d087170056 0x71c15582690ac2 0xae001852d0b7e) (w 0x87429685bf00a5 0x15840f885a10442 0x7360e682c680a7 0x1e8212ac6b11491)) (q (w 0x10fc2ae42698e96 0xb1c04c856c84d7 0x8e41398a8a8133 0xc1e0eb884f046a) (w 0x2f62303ca5b0b09 0x19ac31a46db9252 0x4c005810a8e97 0x1e862e885688217)))) (q (q (q (w 0xb7a084c1091831 0x49a427c1110566 0xbdc4ce49f181da 0x54c2ac499d8c4e) (w 0x28b63578a4882a7 0x1f4252ac4dd0d1d 0x14408d4a5b8f16 0x122a08dc2dd05b6)) (q (w 0x2bac34e4a5f80be 0xfb42e989e094d3 0x29ee001856d0ad6 0x2372545c3a315f5) (w 0x1bc62348dd8712 0x140434b4aeb8016 0x1d341cd4aff8cce 0x140428289e08737))) (q (q (w 0xc2fb4b5b8006 0x2c5e0018b168bef 0x2235fc0030d7d 0xc36140098006) (w 0x112600184488d87 0x1b12367c0030d9d 0xc36546c58006 0x1c5e00187168d97)) (q (w 0x1c5238cc0030e31 0xc36447158006 0x8f6001823c8d93 0x23aa001c00313c1) (w 0x5c24f0c0eb01ee 0x14ba026c16f009a 0x5c6244841d0936 0x1c325bbc5a917a5)))))) (q (q (q (q (q (w 0x18dc67d4b838b72 0x26742d7870c9713 0x2e3617d884a933b 0x214a5cbc1e9172d) (w 0x2e8e2b085eb0b3e 0x7e235fc6bf0db9 0x1a720fcc7150e06 0x5c3d246dd89ee)) (q (w 0x2eae48e801b0022 0x16125dac6cf07a5 0x115c2434bc18c36 0x2f660e382c697a7) (w 0x29da5f9c26302d1 0xd343564bf585e2 0x10041fc8556982b 0xe2407f846e9833))) (q (q (w 0x165402f8592985b 0x2972623c5c90b8e 0x19844af4c4f83e2 0x318615a863498a7) (w 0x162a64ec5eb02bd 0x175c0014bff97fe 0x32962d9865a8baf 0x313c1a082590055)) (q (w 0x15ac3828a1112ba 0x15840e387070f16 0x29c42b543418b42 0x32b61a0821c94e3) (w 0x15da1cdc6cf0735 0x33a42ba4cb3837e 0x17141228cc58aee 0x6a40954ce98b92)))) (q (q (q (w 0x45c0c68c329a0b 0x34c1b84c3389ee 0x3ac1b84d07807e 0x34260d1812501ee) (w 0x121a36fc2b50dbd 0x149c3564d179432 0xcdc19c883f128a 0x20fe2e385cb065a)) (q (w 0x1c624c7c637131d 0x3272691c315063a 0x71c6564c9d8b3e 0xf2a656c5a103e2) (w 0x1b3c3a64d258106 0x10462088d338732 0x1a26a0c3931a49 0x85415046bf8d7e))) (q (q (w 0x354e0c2812a9a8b 0xb326aac2ed1191 0x12cc33d4d578202 0xce46aa4d598cc6) (w 0xc845994d55865a 0x8722e2c5c50b96 0x20c68245cb962e 0x341602f84889667)) (q (w 0xa3d3c7190f4d 0x1e545a34d5d8bde 0xc844a0479594ca 0x22c4329863714cb) (w 0x311c10746558caa 0xc444a04c478b2a 0x32ac509802a9abf 0x171c6234a13838e))))) (q (q (q (q (w 0x284a125c5c90496 0xc6e2e783290636 0x225c4588ce91252 0xc0c12589330602) (w 0x92e32a88c91abe 0x18f4194c3211161 0x92e32d8d5f0496 0x22c414c8cad1251)) (q (w 0xc04464889719d2 0x18dc66082fb0606 0x30449986af128a 0x171c12586b5123a) (w 0x1a84243424b8b92 0x189431382e90b8f 0x250456b83288b93 0x1e34621424b8496))) (q (q (w 0x1f0c3e487cb1422 0x17c58943298ac2 0x195668b84870916 0x1f5c306835f12bd) (w 0x173c508879b0f52 0x13aa509c6610bd6 0x310e236809b01f6 0x225e12585b9112d)) (q (w 0x311e1908c031161 0x6140ca8a3d0ff1 0x299653288b08ff3 0x355468b84ef136d) (w 0x232454b88b09983 0x22c40df8d5699d3 0xa640f8831b14e2 0x232218dc5cf0ac2)))) (q (q (q (w 0x1674122831b188e 0x16b44998897042a 0x23fc12585b31252 0x15cc166431b891a) (w 0x23220bac10102ea 0x32b43ca89b716a2 0x17ac27b81751162 0xc6c4a08d11128a)) (q (w 0x91424688ff0ff2 0x225c14c82150b3a 0x16cc49485ad1266 0x2cb440e41758496) (w 0x7c45388327037e 0x22c42e785610532 0x300c464431b8642 0x250419088b10636))) (q (q (w 0x225c10a859d048a 0x16cc49485ad1266 0x315442d431b8496 0x300a2b9c299107e) (w 0x91644b8215048a 0x22c43ca81e91981 0x17ac2b988c9048a 0x1fe418d8d11128a)) (q (w 0x24cc4948175121e 0x92c2ce85ad0b66 0xa0bac8970532 0x2992122c5d30ba2) (w 0x24746398d110c7a 0x31c448e431b82ea 0xcb4674417582ea 0x284c64e832110b6))))))) (q (q (q (q (q (q (w 0x167449981751282 0x251444b82990496 0x16b412541758636 0x92c2d9892902ea) (w 0xc042e288b082eb 0x92c0ba864f0ca2 0x92e19c8c3882eb 0xc6e27d85f50d2d)) (q (w 0x15ce0e4837d0ad9 0x1b122e2c33317c1 0x184a2fac71503de 0xfa42ed464f8532) (w 0x20763308af08ff3 0x1b1241fc2910005 0xccc38b48978096 0x2c6c4af48b1867a))) (q (q (w 0x23fe0758aac9193 0x1612487c6251351 0x17ac578891d8c2a 0x24ce0f48a8c9253) (w 0x16124a0c1190d89 0x4a2137c26d04de 0x24379494581fe 0x7bc36540098236)) (q (w 0xddc21383c48de7 0x2f8615e8ab094cb 0x1b12601c19502ed 0x5d449e4c3981ce) (w 0x24f60e1871682eb 0xd440c04c478e26 0x1c443bb84c498ab 0x13161e884c48e23)))) (q (q (q (w 0x1a5e347865f0d2d 0x2d1a3bbc2f305ad 0xac438b4217842e 0x33a603987709983) (w 0x28ae07c82f31455 0xa6aac2f305d5 0x1c526abc39503da 0x8342cb4d5f90ae)) (q (w 0x8c01482249ac3 0xa615a8d548047 0xd0a145c28b0e29 0x177c2bd43438cd2) (w 0x35ae1f785da9acb 0x205a145c2930515 0x172a149c91709ba 0x8822e5c31d062a))) (q (q (w 0x1c5414582670d7e 0x1c52110c36d0d8a 0x1312133c3310676 0x88410e428b879e) (w 0x19ea110c36d162e 0x19b45d843cf8c32 0x35be0d08800898b 0x184a06ecab501b9)) (q (w 0xe446843ed87da 0xf4a6b8c57b156b 0x8821f6cb7b07da 0x7c42c54221855a) (w 0x4c408780d0855b 0x2e3e0888b8e81a3 0x93a6b9c5df03bd 0x5d43e3424f82ea))))) (q (q (q (q (w 0x1f060ba87c08f8f 0xd3252bc17514ad 0x5d45b6434d82ea 0x2d560ba8b5496db) (w 0x42439c17510e5 0x5d400b401182ea 0x6e0ba801a802f 0x2eca428c17510a1)) (q (w 0x5d45f24bb382ea 0x34ee0ba8d3a97cb 0x32ea06cc17501b1 0x5d41854cbb82ea) (w 0x2fc60ba8bf08617 0x3052183c175060d 0xac43db417582ea 0x443d847b78cca))) (q (q (w 0xad417982d0982b 0x1c5a6bbc6471aeb 0x6c3bd4d79866a 0x35f61858d7b8022) (w 0x446bfc01b0ee1 0x360621c84330616 0x2ec249ec6cb1279 0x1e126c1c4390866)) (q (w 0x3616008801b002e 0x305600d80171829 0x361e008801b0ead 0x22226c4c357049d) (w 0x51c0c142b7856e 0x16ac6a640ab8156 0x4400b8d7e828f 0xc5418e87168b57)))) (q (q (q (w 0x35fe19388069a9b 0x2052569c1a515a5 0x1f726b7ca071ade 0x1f7a6c5c199033e) (w 0x36366c588010346 0x27e44034d8f885e 0x35561018d5493f3 0x1e926c8c6b10ab1)) (q (w 0x1f926c9c0eb01ee 0x75c5fa4d95999e 0xd2c1274bf58c8e 0x2a4030434b86a2) (w 0x5c00e41ff83fe 0x1c5a6cbc0110036 0x5c6c34d99862a 0x35ea6cdcb1d1b0f))) (q (q (w 0x12ec4114d7b802e 0x367e2f786109b3b 0x36860d084dd1559 0x30526d1c5f30d31) (w 0x93a6d2c50f0a32 0x93a539c34b14e6 0x95c0e74da784c2 0x161449841cf858e)) (q (w 0x17042df81e9040a 0x2b4e07c8ad284af 0x16526d4c1a1024d 0xe141e24dab9612) (w 0x35544754dad8872 0x265a6aac0fd01da 0x1abc4c14daf8d66 0x2c3635a8b0c9b63)))))) (q (q (q (q (q (w 0x35526d9c01f0d95 0x27626aacceb056a 0x4aa6aacd550c7a 0xc9c4048db5834a) (w 0x36de45480871302 0x355610a848d1aaa 0xbc617c82f11165 0x132c4024d559aaa)) (q (w 0x10dc21e88049b73 0x93c3398b849b77 0x36f628c8804970b 0x23aa0a0c14118d5) (w 0x36fe07680fd0156 0x22226e0c5211009 0x177c1274dc38486 0x371e193881e9b8b))) (q (q (w 0x3726246891f15a6 0x1f3e2b087cf191d 0x2df2472c5b111c9 0x141c3e782cf0b9a) (w 0x25223e7c8e5126a 0x12ac22f87cf16e2 0x3b407e88eb1082 0x123448f879119d6)) (q (w 0x104c5da47cf810e 0x199c241837906fa 0x1dac068817308ca 0xaa437d87610c3e) (w 0x1f6c3e987d50fb2 0x11142838c8f059e 0x24d42b08045030e 0x214415b40d191ca)))) (q (q (q (w 0x1ac44c682cf09b2 0x1f3c06f80d11292 0x33ac07680fd11d6 0x207c043800d066e) (w 0x1e44420811715a6 0x25e4465848d123e 0x14ca068cdc9128e 0x6a4417437d87b2)) (q (w 0x218a209c29d0ff6 0x24d23e7c5b1074e 0x23ac20987cf1a16 0x21c2838ceb01da) (w 0x207c0c388cb066e 0x7542b3884115a6 0x26b426c85e48827 0x104c4a486b1131a))) (q (q (w 0x11742b380d103a2 0x1e446e4894712f2 0xa8a068c48d123e 0x9cc59e83071532) (w 0x16dc0e8c2350472 0x34449581d7060f 0x35540438dc9128e 0x21c18340d190f2)) (q (w 0xff42f3430783ae 0xf32209c5790aee 0x30a41ea84150722 0x2b4e39f87b491cb) (w 0x2cf629885e50d11 0x7460eb8a0903a1 0x1832068c9d101a1 0xc2c2ab4a0984a6))))) (q (q (q (q (w 0xf541c8895496e3 0x166413c8c4918ae 0x1d41038a27074e 0x17bc0fa858484f3) (w 0x17562ea85d68723 0x6a2ebc6b5132d 0x29ea4aac4cb09b6 0x21c6da4a278c2a)) (q (w 0x3442468db696fb 0x103430640d1842a 0xa441b1440d8c26 0x312626e8d2a976b) (w 0x34610a898901a1 0x952685c0ed11d5 0x136c6dc42558bf6 0x143428b88049aab))) (q (q (w 0x36de2948dc09b6b 0x36e626484d91829 0xf241e68415075d 0x60c67f86ac9b83) (w 0x372e09a88ea9b93 0x207a6e6c4391009 0x6c606f80e50362 0x56409c8b7111d5)) (q (w 0x56606981a101ee 0x84a5b8cb0506e1 0x8e411a827384e6 0x37462f880029b9f) (w 0x374e26184b30005 0x201237ec6fd0e2d 0x146c6954dd58a1a 0x34d628d8d349a57)))) (q (q (q (w 0x18424cbc303132d 0x185434d4dd78f56 0x376e21786109bb3 0x6543724ddd8f52) (w 0x377e3d786128dcb 0x378626484d91009 0x156463484c91009 0x2c7448f4de3963a)) (q (w 0x31a428788049bcb 0x37a614e8c849bcf 0x29226bcc32f1af1 0x13744c64a498bf6) (w 0x247c0d08de29bd7 0x37b619f8c8e9bc7 0x6846f18de51bcd 0x177c4d64de3923e))) (q (q (w 0x231457689189bcf 0x37c607288229bdf 0x31ee3dd813518f5 0x14a5fecbfd0181) (w 0xb1c38e8df39422 0xd0615581c70682 0x313a6fac84b1031 0x29826fbc72f0672)) (q (w 0x108e2ff84210846 0xa0c142852b15f1 0x230a295c60504fe 0x1c3c6f94a618b66) (w 0x71c2b587930f12 0x10845b94df38ac2 0x14aa353c66b0d4e 0x13246be452b8846)))))))))) (q (q (q (q (q (w 0x35f62ac855b18d2 0x1f426fcc50f1af5 0x379c5b647d19416 0x2a1a505cb7306ae) (w 0x1f840b24a8796de 0x4de09b824e8fc3 0x15d401c868502d1 0x83447540398af2)) (q (w 0x2dbe25d881e96db 0x1a6c2f985f1144d 0xe2513c3430d3a 0xe631f838b01ee) (w 0x18fc2ba8d730af1 0x35ce03988ea96e7 0x3f4076827911d5 0xe2c0ec814684f3))) (q (q (w 0x7661c98c28828f 0x1cac385879b00a5 0x25a44944053838e 0x36ac2cb4de79422) (w 0xbbc10481369b57 0x37ee31f892a826f 0x1f3a52cc38314b1 0xd2c09b407580ea)) (q (w 0x4e404a8804826f 0x2fbc3e7c16302d2 0x37fe03e8d729bfb 0x2a6c1634e01826a) (w 0x6ce0d9824e9c07 0xce4702c053189d 0x38260ca80689c0f 0x382e33684d10d1d)))) (q (q (q (w 0x13126c4c34f1b11 0xbc46844c582a6 0xbec32b48d182d2 0x37dc3ed8c8e9c1b) (w 0x383e3d5860c9bef 0x2c740a9866d1b09 0x2a82708c1a50d16 0x260c49c4e138c06)) (q (w 0x2c742624e1589ba 0x131626e81a50d16 0x32aa708c4dd1c21 0x143c6c34b199632) (w 0x6746248b1d02a6 0x68469a4c4989ba 0x385e0f487ac9a6b 0x1e123e0c34b0f81))) (q (q (w 0x49c5948d0f01d6 0xbec0954e1985f6 0xb1c15782209c37 0x2972110c7050e3a) (w 0xcd40f58a8d0e4a 0x1c9617d8126855f 0x37126e8c5f31ba1 0xd2c0d94dc58cde)) (q (w 0x31b20d9c68f0bbe 0x90c1ad4e1d8c6e 0x6846be435b812e 0x230458e88c1105a) (w 0x385e70b82ee9afb 0x387e01a80330af1 0x86c04e80b506c5 0x257438582710e6a))))) (q (q (q (q (w 0x17cc0f58a6b0e56 0x1b2c3628d4d0dce 0x222204ec3390532 0x36e42198517143e) (w 0x31b459e898d0486 0x68c09540b58c6e 0x1b9e0d2855c84e3 0x37163458dc50d19)) (q (w 0x2062709c6a71c25 0x25643274e21863e 0x38961288cc49c47 0x99a713c2911a99) (w 0x357219dc33b10ae 0x355c58548578bda 0xc5442b8795169a 0x2c2e2b08299063a))) (q (q (w 0x139421d8091080d 0x15626aec5dd0706 0x13741354dd59baa 0x61c0c4881f0ff6) (w 0xcea135c91f030a 0x2a34112831d0092 0xa6439f870f06c6 0x172a19dc5a5038e)) (q (w 0x98c0b245cb858a 0x5ec06182a484c7 0x27840b2826500e6 0x143c4028dfd012a) (w 0x13740d085490a32 0x37f40ab84a882f7 0x10e42198265100a 0x5ec6678557054a)))) (q (w 0x29543128627026e 0x4de26e81a110f2 0x55e1a58bd717e1 0x18457580a506f9) (w 0x4944f083a7041a 0x34b8106 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,262470492037476332793191841836),(2,136901480038463),(3,1148541614467727558),(4,51509329287318229683920250671667920900),(6,1491011),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,10920940892388331790341),(20,12282405030),(21,886396201694690895436865437737),(23,120957017759877),(27,66800826099900788803485832),(28,636377653311096785364902453381),(38,86441664369572614550798343),(41,11474338740137988890665),(58,8523422699328428482695),(66,136348636086288),(69,136904701288617),(70,140754200461493),(71,42041784839208411000856598761012625553),(76,257522057164172478927826354196),(77,1121513419298078868),(78,1416241612791580781522221453503705581789167620),(79,389327891109150983242244042177918649106438),(83,8781650092015765151889),(85,549711271537550549223010877575),(90,633902378470289154669760905268),(93,42208100637574250414168774627279741083),(96,9187550532977523703905),(104,6235476935654773530676),(106,837771247731761301),(108,9187519004480523124904),(110,628937015609960920239196766355),(116,11342708884),(120,968373436358566035),(132,7859209291242790887558),(133,954862087519248519),(141,767606847874518221259964399634),(155,2865990165309914553650213686288463813345009821),(158,9224371956933029240979),(159,1153060609204125915),(160,68010157747890537280700550),(161,9002970482455380140180),(163,1099005318040723589),(166,314474552636983693281715281949),(169,1153045214430617760),(170,1121517267924459677),(171,42041784859018777614340225029996036255),(172,74961702850826717118029973),(175,38388006954236044078727216),(184,76775054691298201841582238),(186,77078245444448234050519202),(187,1441185968370745361),(189,349852315060713395819292024361680849068189),(190,4564094339509986466144404324368526),(214,136904768659637),(215,1616862093402497118),(216,9150598463390533197845),(217,42041906573282835690019043597608018077),(218,9039940542241825022120),(230,11363649242107861958661),(231,762659319474213650280250245124),(232,76473118411300978417803400),(236,8560316187473632854087),(239,810742502202318980),(240,1121523315238346888),(241,1026915284316102788),(242,1026919682362613892),(243,1026919682631049348),(252,262460819745340580137078677510),(253,10847144912193109417990),(255,7305698876043176247431),(263,819750800968704134),(264,1035923583082487942),(265,1035927981531652230),(267,886398317425758372751909134373),(271,8781695141208258961583),(272,560802955066276368370714448957946359496708),(285,1067480668794552456),(286,1769972931565568044),(290,269902968825080357342314709038),(293,314468205850073573737623715848),(295,102266259734690),(298,9408979015306290381007),(299,13208693008427788361832),(305,8744747577974843482266),(307,1783483730783207455),(308,2990417),(309,9445872512790899728415),(311,13208337187768711503919),(312,101165607035016),(313,1035927981732978822),(316,42208019478226786686130367370028720277),(318,8191183131675536392351),(320,67102983767833649421090950),(325,12839492374438441771036),(327,175925014814737),(329,9335079443514820132892),(338,11879645328),(339,1144037465621446814),(342,108202919607636518030991401),(343,454893802491338793),(347,633902378470167533840254787742),(351,1144019320726470803),(352,125908847091925),(356,140202431144134),(358,101167217803412),(363,104465954169013),(371,77380661434325732129390767),(376,101717107875892),(387,9335083926778918805666),(389,123709689569415),(391,101167217770653),(392,140754468937960),(397,14093884496543895789647),(404,115154243088435586265817129),(413,8782545832500836679886891393482783),(416,38387195256937462955843604),(417,1720444882952609823),(420,7748667831708851914846762539794462),(421,23204104099491496180087301522852453756643126255761),(422,1148522920622260386),(429,628935202221249512693071716484),(434,80273342496835),(438,67),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(447,1459212463857246212),(456,13208337187768711438383),(460,1468220762757849094),(461,30830486412040401280090116),(469,122060220784775),(471,1035945575865442438),(472,136904768659639),(487,1711436585126035507),(489,15053020595190753755202),(491,923326993851793540),(493,932334193106534532),(495,986377388634980484),(496,119860593524899),(502,67798091974239577311694488451628417072),(504,140754199961781),(505,126034501605920164077404172),(509,125359158239381),(514,16913375373),(518,1657384043480211504),(520,33550864654078496276004868),(521,76171329691790631067025572),(529,76775608129641511350698143),(545,125908511531156),(548,262468981064678267941168398340),(549,12282405039),(557,981902380739747986),(567,120960574849172),(570,1153060607123431581),(588,126035018123768025208995866),(595,1616862088905768998),(610,77380624540870572877521022),(661,42208039777967550924743663001556746399),(662,13208364209366676987945),(664,1148557009912496333),(690,15436906723),(697,107598235323386772274356229),(710,62871706577752443885592712),(712,75264413966151874183225470),(725,1135026966690889852),(738,210015244632123),(739,1157565306396885183),(740,9482775006496293322935),(741,402911936814960925253049617778423736975364),(746,309517956961044677848063229998),(747,1139547610023395497),(749,13429788191944442740780),(754,130307430383788),(755,138554371571884),(762,17613609726801645310645872814238875652),(763,314470321470415540720478142508),(764,13503584176538181550126),(768,139654017630414),(769,131407076245678),(770,139654017433774),(771,886458763938104537795170590758),(783,1878068121400131634),(807,1657384043480219689),(810,69521425950584991823233186),(814,139104932864169),(825,1148555905367113890),(826,1144052860663316666),(828,107599010185720359486767172),(831,77682818980671849376399508),(836,140204713124076),(838,140754468831452),(840,1148536116574019782),(842,117110337872050),(843,945862663575195233755354480734),(851,1153061709319626942),(853,1153061706366836926),(863,2435051291319650533380),(864,2810165),(865,1769950938648330244),(866,1787965337157812228),(867,9187541525778134745284),(868,1751958533056086060),(869,1823994134176776196),(870,3318039),(871,1842008532686258180),(872,945855437886095507),(873,1337598229742911508),(874,12655038443398636167190),(875,8302039248048467902494),(876,11843296141262402748433),(877,1026940575633997924),(878,14093884489946423287870),(879,14295687349),(880,3318025),(881,3350793),(882,175928370511889),(883,1153045214430625949),(884,3318031),(885,3481873),(886,73753035317191154129731720),(887,14499618272979467206722),(888,73753035317191154398240964),(889,122406174453919455710953476),(890,16980549716),(891,3383583),(892,232751467765222564116929134614),(893,3547423),(894,1301598570319036460),(895,3252517),(897,3252519),(900,3449129),(901,3481897),(902,1121530463204597929),(903,3547433),(904,2515281263158786803703400460992540),(905,14942340130748496445506),(906,1783483730447679532),(907,1819512527466643500),(908,1842030525603495980),(909,3252549),(911,3416373),(913,115154169283443240294711316),(914,136901479891092),(916,3137847),(919,3547447),(921,1121517267924459668),(927,3547457),(928,1720444885033402430),(929,3252551),(930,3318085),(932,3318087),(933,9408979022453182972082),(935,3318105),(936,14610298737421724516418),(937,3318109),(938,80273342496875),(939,756685010740740136),(940,1026900988382969956),(942,954843394345042004),(944,3416405),(945,140203236532439),(946,75264229422138395731615922),(947,3383639),(948,16711983287),(949,3449175),(950,3514711),(951,1616862093469212710),(952,1134987379439861884),(954,1143994578694602878),(955,12752183477),(956,963850593599782998),(957,819735405523927094),(961,3514721),(962,1035908187637710950),(965,3416421),(966,3449189),(967,3481957),(968,123707407540383),(970,272378244514577812723161440294),(972,3449191),(973,3481959),(976,13134550210374361784388),(978,1008886589873487968),(979,1652879341253935148),(982,33249445004553216239992870),(983,3481969),(984,810728206269186100),(987,15237573608719084118071),(988,657604719426961424),(989,100067639189659),(990,12349530275),(991,136901480063109),(992,8523224525002107011231),(994,3416445),(995,4422080338314117699579800034803847),(999,614084758006465190030046634132),(1000,59156893428488453847951138301866745876),(1008,71637267518368469103124634),(1009,107598382910851808959569961),(1013,125908377288852),(1014,16912711733),(1020,13429788191944442781740),(1025,99515802632276),(1026,136354073264332),(1030,1139534415078768836),(1031,1396163716932059167),(1038,1720444885033345118),(1042,125908847075538),(1043,711649014467035166),(1047,12349415584),(1048,12349366326),(1055,262470492037476332793191866412),(1059,1153060607123661005),(1061,139104932913336),(1063,1396163716931960851),(1064,1148541615004549255),(1065,314470019275912684102266372134),(1066,1153060609204125907),(1067,274854729056008853637237784620),(1068,1153060607593455764),(1069,13208440770560342286377),(1071,1612358492500041798),(1072,1153060607929000084),(1073,8560316187477793742984),(1075,307042076661112988414421516332),(1077,37783433336941040001228877),(1079,572017632325533727),(1080,314470019239010186554421731369),(1081,9408668240540568223906),(1082,959359089606967336),(1083,123314344747336099095494722),(1085,107598235332395619655786537),(1087,8744783632610385698964),(1092,77380661434346623051677854),(1099,14647034586384019038212),(1105,1035926878865449012),(1112,1819524075560099884),(1116,1044962121103302792),(1117,139650191056927),(1124,945894393560854487196821405758),(1128,66497561663366597893660820),(1129,1396163716932083743),(1131,12080873597),(1133,1400689311288770615),(1134,959381083127947397),(1135,1153061709319733461),(1137,11400574283493642354724),(1138,8560316187478397616260),(1139,1153060608667197597),(1141,136349240836228),(1143,15906668685),(1145,1720444882952609847),(1151,990879889623326867),(1159,134705275658399),(1166,13208422760010325221414),(1172,115465624213968196417077286),(1177,1333157305701015593),(1182,17614319630945720442027993338986151940),(1184,119989097627488584571437060),(1186,117110337503365),(1190,9335178537559157022773),(1191,14430126287),(1192,1720444885033271358),(1193,14093884498192558907423),(1194,1013431426018943123),(1195,1044961022799683748),(1196,3023205),(1197,108313439240333),(1198,3383607),(1199,1720444884832018494),(1200,1098979476296319109),(1201,1153061708313116883),(1202,1860056471401062422),(1203,11437373172956055117855),(1204,3383679),(1205,3137917),(1206,14430101663),(1207,15101255887),(1208,1153058410180960485),(1209,118211795656837),(1210,3121521),(1211,37783433363966486458892368),(1212,16443154556),(1213,123707407458440),(1214,13208364209916567396422),(1215,9003002016998620569748),(1216,810716109090488360),(1217,1153061709319930076),(1218,140754200363221),(1219,8264970076630870130728),(1220,12415565864),(1221,123705729646728),(1222,1148557009576796380),(1223,140204713124072),(1224,9003019983564347064416),(1225,2548021),(1226,1148519072331514015),(1227,17181909161),(1228,1153022671890858024),(1229,1148519072331612319),(1230,136904701305001),(1231,9003074083391570215081),(1232,1044962122311327910),(1233,14130642861308592652320),(1234,15503909074),(1235,140754468937912),(1236,123709488251039),(1237,139102516822221),(1238,1153061709319930092),(1239,14899929223),(1240,140202162249863),(1241,120960574963893),(1242,1720444884831944759),(1243,4685968442362444513312),(1244,2629943),(1245,1121530463137497257),(1246,855771350912155790),(1247,81919253839900),(1248,120960574922900),(1249,999886538988011662),(1250,1139531116677685405),(1251,140752589545631),(1252,959359089606295592),(1253,756686656652083240),(1254,1724939137671037008),(1255,3023207),(1256,16711590057),(1257,136905640345652),(1258,140202162569375),(1259,819737051435286580),(1260,136905573728425),(1261,136349441753140),(1262,1134989028035821620),(1263,1143996227424780340),(1264,136349979156614),(1265,16980549684),(1266,1098979476296147091),(1267,117110337872019),(1268,968383332164452484),(1269,16443433158),(1270,1121523864993988743),(1271,77380587534779236272545940),(1272,101167217770643),(1273,140202162667679),(1274,87421711712392),(1275,1139527817807241364),(1276,756693250768879644),(1277,127557107761288),(1278,14430126215),(1279,117111746961555),(1280,4686035992507624718367),(1281,14430027955),(1282,9335178535359395651745),(1283,88521222914078),(1284,13577299093589848334373),(1285,633902378470266638873331515551),(1286,123709756727431),(1287,123709488152735),(1288,3383655),(1289,13245334270802591015013),(1290,1144051206965936168),(1291,1720444882952871998),(1292,116010826260646),(1293,9335052421375286984858),(1294,140204712927445),(1295,1153061707440586911),(1296,123157718237224),(1297,1153045214363123867),(1298,756685010942066728),(1299,4259926916113489062430877611627308053745139743),(1300,4686036001304657395744),(1301,139100503318685),(1302,1148557009912447198),(1303,117111746961556),(1304,117658213859381),(1305,138552827101237),(1306,10738630801),(1307,1135044011738447958),(1308,1148548761293144223),(1309,106389051217826614903808017),(1310,12349341841),(1311,1121512867863625780),(1312,136901613240372),(1313,1441221706256875551),(1314,1396185707164614694),(1315,138552692867125),(1316,9445881522747994783951),(1317,116560313163860),(1318,16846143703),(1319,101165808459909),(1320,31434358922440823179313160),(1321,13171443669380897210376),(1322,9335178535360133865629),(1323,76171329691790631067287748),(1324,9335151507164830122189),(1325,1032535084037082625523725967380),(1326,1396149973036736550),(1327,122060220457095),(1328,1121524412534521910),(1329,9224471039422762541239),(1330,108860778618949),(1331,10920927384338698674214),(1332,38387453524886736060530736),(1333,1396185707164639270),(1334,1400648624526098452),(1335,1026920778988101686),(1336,267426484283635801780595769380),(1337,549700692219197857197966221469),(1338,14020088513049064480837),(1339,1098979476430561444),(1340,1950092727203282982),(1341,484579704875981214396874133141171615416356),(1342,3547445),(1343,1148555359906676799),(1344,940942028867007175288410570820),(1345,13614134027244725207072),(1346,9482747975546707083364),(1347,75869098218846183092289677),(1348,9408830389920510238877),(1349,127008694296791),(1350,1333121018595975206),(1351,2924841),(1352,1098995421161300116),(1353,126035128867289459990429732),(1354,136901480063140),(1355,136901949841589),(1356,9335097462319832473764),(1357,1720444882952634419),(1358,15237582613717973393446),(1359,1396163716931960863),(1360,1153061709319880894),(1361,6715317457704702353462),(1362,127552476291141),(1363,8560320698775009263749),(1364,1157562009875103927),(1365,14430126175),(1366,8117288055794293702803),(1367,9371909852130196578344),(1368,7748434239113395339411),(1369,959367336615452819),(1370,98967322140813),(1371,136904768659640),(1372,959367887847833764),(1373,139102516822173),(1374,1134986279256465449),(1375,1135044007711178792),(1376,140754200363177),(1377,101165741351060),(1378,12349243425),(1379,1396146124611698719),(1380,1720444884831887391),(1381,1711436586065633372),(1382,136904768659625),(1383,14899929301),(1384,1099002567986733211),(1385,3023169),(1386,136900540366996),(1387,16712007861),(1388,38388006945228844958466096),(1389,38387896264764402096791593),(1390,1720444885033271351),(1391,14093884498192760496183),(1392,139654889193525),(1393,2287643989510319243286),(1394,120960574455877),(1395,1098996520874180756),(1396,136904768790711),(1397,68916594074382001775976583),(1398,139104932864183),(1399,130307430383781),(1400,1720444884832018526),(1401,3137895),(1402,140754200207544),(1403,139650795937950),(1404,1121523316177813670),(1405,123709756727494),(1406,14430027923),(1407,1720444884026613847),(1408,1121522215256899720),(1409,981901280825409620),(1410,896317493198864519),(1411,101167217672229),(1412,139654017376430),(1413,144297005627761392682917318652687825674281),(1414,9335178538109449805981),(1415,136905574113464),(1416,69521167673649961752740008),(1417,69521019982603231002116230),(1418,101166278246535),(1419,2150190453584585897409895756611588),(1420,33249445004553216441319460),(1421,13208422760010325221446),(1422,1153060607928934560),(1423,1153060609606975597),(1424,1153045213624926303),(1425,9445746396066401747101),(1426,9372081014208897974367),(1427,70427862038360933633769640),(1428,12349341829),(1429,136904701681848),(1430,101167217803421),(1431,114362497957957),(1432,13208945174268498165830),(1433,15101001873),(1434,1035944471051493460),(1435,1044962122310688903),(1436,117112082825397),(1437,37783433354957087375491120),(1438,9408979025203170148524),(1439,38388006945228844220153904),(1440,140202833797318),(1441,1040432681274720391),(1442,101167352160431),(1443,13208364209916567396390),(1444,1044962121102721159),(1445,140202833797330),(1446,1657385142991847465),(1447,101167352037439),(1448,101167351193639),(1449,1148555358832672879),(1450,9408668240540769550498),(1451,8117310574342186369157),(1452,1098979476430561428),(1453,2576128491667288936085707345477676),(1454,673463562728653939856134774792),(1455,16443564247),(1456,138550680191030),(1457,126454307201126),(1458,138553901416550),(1459,1098994319904645268),(1460,9297978755151536250903),(1461,77380587570812985120686244),(1462,9150625492690382504068),(1463,1116978476005171285),(1464,60150848751903525773131908),(1465,626467786025566774630070681732),(1466,9003038031501988372648),(1467,130857387729111),(1468,1720444883154198590),(1469,15053020599039849799746),(1470,123707407540381),(1471,13577299091390624038989),(1472,16846086342),(1473,136905573720233),(1474,77075699505508196780597405),(1475,202317321011248),(1476,16980582569),(1477,118209647952019),(1478,139104932913335),(1479,1396163717401862163),(1480,136354743525417),(1481,1153061709319929965),(1482,9408956492909435797708),(1483,13208620927739778359397),(1484,108202698242201285109932073),(1485,108202698242202934377373737),(1486,936862535100989575),(1487,9003002017000365400221),(1488,1139527817807437981),(1489,4685936921015491215398),(1490,140202162667727),(1491,1117010918779699359),(1492,1117010919182401695),(1493,1008926177124515936),(1494,108208011408953200889102437),(1495,1396183508611162150),(1496,1144034165945630846),(1497,65893984233300869403254917),(1498,175926021578784),(1499,140202162692255),(1500,13023973324872827199510),(1501,13134644787616139747396),(1502,13221953669),(1503,126035128849273411945013284),(1504,13208364209916566986790),(1505,208915598762076),(1506,127008492937429),(1507,1603340298196131876),(1508,9445881522746920722591),(1509,9298163434072474353694),(1510,1459212464192790532),(1511,1396220891536703526),(1512,13134568226422474448964),(1513,14899929235),(1514,108312969494662),(1516,11363649242107862130708),(1517,14430027871),(1518,14429184071),(1519,886461786031288140784453672992),(1520,7748456757111532191891),(1521,623995532539951397781544075412),(1522,8043748802220791185540),(1523,1153061709118554175),(1524,107598235323386771133505541),(1525,981902380337037398),(1526,1950092727203184662),(1527,1139547059999326365),(1529,8744747577974843482260),(1530,125906363785385),(1531,31133566412661804285370376),(1532,1139548711078707404),(1533,13208332683068297371689),(1534,7748497032860723172618638663098462),(1535,108207052178212438181470246),(1536,1044962121573073032),(1537,1441205211233591313),(1538,76775977050998992453042334),(1539,2941239),(1540,122408425186410819356295234),(1541,119688342092277903713206338),(1542,10957834409676634619940),(1543,8228216247351033626654),(1544,1720506457818644542),(1545,968375087236456583),(1546,981897982156111924),(1547,9297978721614351212598),(1548,1067476821644779680),(1549,267426484136043858984283013152),(1550,127557107327109),(1551,1711436585126035547),(1552,15503966423),(1553,118211594543263),(1554,1044949476047986823),(1555,1044948926292172936),(1556,8560316187477793636484),(1557,70126220951332925597876358),(1558,14765695109),(1559,127557309087877),(1560,70126110207823587592159364),(1561,4685909891718528237599),(1562,10738704517),(1563,31132127499066211769253910),(1564,119989023840511190087385094),(1565,8486452634595120971910),(1566,131407076245695),(1567,9445881522747927675086),(1568,112713230590085),(1569,5111783788012525185950839473799364),(1570,1040453574143000708),(1571,17614319690372888063741565640026431525),(1572,77380587521239850021003304),(1573,12987449133546267705376),(1574,1720444885033402462),(1575,11437445230550093045801),(1576,4685968442361504858143),(1577,1720444885033345086),(1578,8191178623676855869594),(1579,139654017458350),(1580,1468220762757849127),(1581,1396172513025081391),(1582,11437445226701466550279),(1583,13208337187768711651407),(1584,9224471039422762508469),(1585,9408961004756541432034),(1586,8117526753722108256404),(1587,1153045214564835488),(1588,1153045213557817503),(1589,68010157747890537750462598),(1590,140754200461541),(1591,136903493353641),(1592,139104932864184),(1593,1148554810553540792),(1594,828754701150748712),(1595,15503909011),(1596,101167217770629),(1597,340322912959174280365257703783054166958235),(1598,1720497661725851703),(1599,828762948696703111),(1600,14430150791),(1601,968382783885336742),(1602,13577290084191100600337),(1603,950348591616041092),(1604,16711983288),(1605,128107534762121),(1606,101165741252743),(1607,1720444883556876350),(1608,1720444883556900895),(1609,1071984270166999111),(1610,756691059061342248),(1611,1121496924476006559),(1612,1121526065091354820),(1613,14430150854),(1614,4686036001307274756144),(1615,1121527164602982497),(1616,8265136760400524206236),(1617,1098999269787607236),(1618,140754200338616),(1619,1153060608667295957),(1620,1616862093402554430),(1621,1603340847884836900),(1622,38387195256937462955900969),(1623,9224493560170953719986),(1624,1121517267790217349),(1625,9003074085041039228965),(1626,1914090322020401200),(1627,1153045214564941981),(1628,9002898418264070848646),(1629,9187519006129790566568),(1630,17181909221),(1631,9371954918370355814558),(1632,14905446623357811671084),(1633,9445746397716004937877),(1634,604186074354943536044875022504),(1635,9003056068993060470917),(1636,10671521937),(1637,139102516387973),(1638,120960574529669),(1639,1013431976714305681),(1640,1013431976714281105),(1641,9003056068993060610181),(1642,1148545463832297679),(1643,1013431976714305617),(1644,8117490718327281188997),(1645,1013430876867518624),(1646,1116992775226917012),(1647,70126147096801536703266948),(1648,1148557009912316094),(1649,139102651064525),(1650,140754200461543),(1651,8191295734861366821023),(1652,1134987379641188476),(1653,12349415572),(1654,140754199961769),(1655,9371954915622180765854),(1656,1139548160517644445),(1657,8560316187478465282246),(1658,15369674899),(1659,139102651064477),(1660,123707407442068),(1661,16712106153),(1662,12986944728738600058897),(1663,16040902799),(1664,87970863521925),(1665,87971467501701),(1666,118211594215559),(1667,7342691439533838475398),(1668,7342533810797430243462),(1669,1116992223390515332),(1670,1148554810553598177),(1671,12349341831),(1672,140204713124024),(1673,8560329705975069728903),(1674,1441205210763886623),(1675,999917327125766310),(1676,16711852201),(1677,15235473606),(1678,127008828481671),(1679,10738630791),(1680,40546261376989397139897642915099639940),(1681,224857241853998),(1682,127557309087889),(1683,16711999669),(1684,140754200354951),(1685,9445881507354093281437),(1686,1396185707164614678),(1687,1396185707164639254),(1688,9445881521098660233422),(1689,25994783133581884581265412),(1690,9445881521098660257951),(1691,15385134050509878386741),(1692,1013431976714674336),(1693,125909182636167),(1694,125908847075476),(1695,125908847075509),(1696,127557308653639),(1697,120960709206197),(1698,97318457409577),(1699,1098999269652856979),(1700,15503909077),(1701,125908376780947),(1702,222108462784558),(1703,8302025739450421870751),(1704,9335178535360133701829),(1705,12349145121),(1706,1117016417478754461),(1707,144296839210555928168030771995941166981159),(1708,1711436585126027349),(1709,1400686560898859058),(1710,1139536613564719249),(1711,262474118076966323544475885574),(1712,8560329705973257527431),(1713,127557309087913),(1714,76473561133181838197891236),(1715,14899962071),(1716,114362498449541),(1717,13429788191944442880044),(1718,17181909173),(1719,88517128732700),(1720,604186074244249544311061151885),(1721,136349240860804),(1722,134152700993684),(1723,125906363785364),(1724,1819512527802261548),(1725,981897982156128310),(1726,633901772863379437870247231518),(1727,92369446740008),(1728,1135030815786934396),(1729,1144038015041675390),(1730,1035947774888738918),(1731,981897982156013608),(1732,1148522919883980959),(1733,88521356574736),(1734,88512699531280),(1735,725132871756660764),(1736,9408979012007554154656),(1737,1008892638194090080),(1738,68010268698575905854128144),(1739,981897982155915292),(1740,1819512527131099180),(1741,633901772974222057192690024488),(1742,9371648620262064889941),(1743,13577272069241694453807),(1744,9335065898634903191699),(1745,1720444884831682607),(1746,8302039248048468779060),(1747,1067455377946484898),(1748,123707407458452),(1749,9371990951566763212966),(1750,1013422629388877957),(1751,1148554809278136489),(1752,1148557009912496348),(1753,1824030971037630470),(1754,1148554259522642124),(1755,1148554259388268703),(1756,9335065932723052249140),(1757,1117016417277452433),(1758,9150598493086273863839),(1759,5030587292977151910264283461812373),(1760,8560325195776425787526),(1761,77380661434346622783168670),(1762,77380587606841782139469986),(1763,16644276349),(1764,77078245408419437501218975),(1765,9150301219222755262596),(1766,1117016417277452494),(1767,574473698252265855907775185030),(1768,314470321581096005162735452204),(1769,2535563671855448907461402672087084),(1770,633902378285713624794440237216),(1771,1873557925105631280),(1772,1720444883288440894),(1773,13577299091390355341329),(1774,15200612569876795883537),(1775,1914089222240337968),(1776,1139547060267884750),(1777,1153060609472061536),(1778,9445872512798215635040),(1779,15237582619218283315238),(1780,1657384043480358929),(1781,1148557009576796317),(1782,1720444883556876319),(1783,9335174024054931456054),(1784,9371648620261259255829),(1785,32644834516288609951588393),(1786,9335173998769787944988),(1787,38387195225416113989263401),(1788,68010305529033451176714294),(1789,139104865919076),(1791,16644194441),(1792,1116980129299652745),(1793,945879281988037223644999745556),(1794,3800484176835083935785),(1795,4685936921012873895977),(1796,9740317738225044078596),(1797,1139544861982810269),(1798,140754200461495),(1799,1873557925374263344),(1800,77380587606842332230688870),(1801,9445881522747927412910),(1802,633901773675252385633803419750),(1803,3854110964549453572723746473263152),(1804,9187514477237704564838),(1805,136901479891080),(1806,140754468937957),(1807,9003056068993060249733),(1808,126454307012661),(1809,1607844447579144233),(1810,604186074354943536044874989613),(1811,222108462784561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82462b8d4f0c09 0x4921bec5930b2e 0x2f5e1d383b313c2 0x2f5c4f088d10af1) (w 0x158c31f837d074e 0xdf626e81a10b52 0xe2c092803d0af1 0x54c5fc4bf180fa)) (q (w 0x69426e8de50d16 0x173470b4bf9923e 0x157c0d98a5506a2 0x137431f86290c62) (w 0x20c54c895a9a9f 0x37f60b4812511a2 0x2d3270bc305024d 0x379c3da84ef19ae))) (q (q (w 0x172c58b87050e1e 0x168c14c831d062a 0x128c0a44cd78bd6 0x36c252845a8947) (w 0xaec531831301b7 0x129631b85308627 0x21ea298c63912e1 0x6a4667487b8b42)) (q (w 0x298e31b8b0c92e3 0x334a667c303105d 0xdac2244cd38c8e 0x112631d808c86d7) (w 0x1afa509c59f1425 0xda41cd46bf86da 0x50600981408737 0xc1a59ec6371679)))) (q (q (q (w 0x18fc6e2430785fa 0xade15a82b69b8b 0x108a055c0130155 0x16f42ea44238bf6) (w 0x9162de82448bab 0x1e5242bc5bf10ad 0x16846f947958b42 0x2c662cf8b189be7)) (q (w 0x355a194c5a30651 0xf746df436986d2 0x6ce31f81b29aaf 0x29ea1b3c36707d9) (w 0x8c2e543ed978e 0x279632189e48b97 0x2aa53dc6b515e9 0x3ac6d040ab87ba))) (q (q (w 0x355e07c8d569b43 0x33921b3cb8706cd 0x212a6dfc6370d6a 0x282c4444e298602) (w 0x282e3cd82ac9113 0x7a45a689cf168d 0xe7c29580a69c57 0xf7c050817e9c5b)) (q (w 0x19b42688139027a 0x35740cd8e2d1756 0x29e20bfcdbf10ca 0x323c42987db0c36) (w 0x1234447419b8bd6 0x38b621b8d8694f3 0x245a386c70d1181 0xa4c4c64e2f8b3e))))) (q (q (q (q (w 0x71c3698a8c8527 0x245c369c1f10556 0x344417d8e1d1182 0x248c4c888a90d5e) (w 0x387631b8677111e 0x37ac718c31f1015 0x2bb431b88cf113e 0x38d618f88229c67)) (q (w 0x388271bc8b7098a 0x200270ac8ad1c2a 0x14c6f5880f063e 0x37ac4034e398556) (w 0x385405a8e39063e 0x36fc71b866b1a6a 0x38cc57686b50c6e 0xc4635a83109a6b))) (q (q (w 0xa4a6f5c5b3125d 0x18dc2d988ab063e 0x387469a83111bd6 0xbec32c4293891a) (w 0x185433383ec9a6b 0x1a744da83150be2 0x29ac23e81eb0b4a 0x25744b4878f1a5e)) (q (w 0xaac163871d0e42 0x18dc69a88c10672 0x38560e3848d06da 0x281c6878d93024d) (w 0x1e2c2b982209c3b 0x71c3e989690443 0x141c6f64e338ac2 0x38e618f88149c6f)))) (q (q (q (w 0x174c7198e371c3a 0x1e5458c82fb03e6 0xd042f582991182 0x38542ce85ad1232) (w 0xd06246891b038e 0xe9c1d98d930249 0x1f6c34e85e90b26 0x4e463d4e158e5e)) (q (w 0x2a644ad816498f7 0x11940bf81bf0956 0x1c7c3b084ef058e 0x111423b87271c2a) (w 0x1da446082ab0d26 0x16cc31b86530072 0x16524adc3770ac6 0x1a4c53581e90a56))) (q (q (w 0x19f4659452b8ac6 0x256c38f8c7b058e 0xe45b9852b0e4e 0x11dc22e88371ade) (w 0x20542b182ab0672 0x194c3b488c1063e 0x19f645485b30c6e 0xe4c3ed8c110b25)) (q (w 0x259c36a84830e5e 0x158c33e81170a0e 0xce42d988a9088a 0xab233ec7691182) (w 0x168c2f58df708f6 0x2464627872b0f36 0x1da446083390cfa 0x223c4548341122e)))))) (q (q (q (q (q (w 0x31a46cd4341891a 0xa4c18883408cfb 0x22b47088e2092b7 0x2a666df86b50c6e) (w 0x31a458e8df91af9 0x38dc4168c118342 0x1e542e981f31c66 0x231c2f582991632)) (q (w 0x2bb435a81c71c0e 0x19b4264868a98f7 0x19f60d0867c9967 0x35f64b387291c6d) (w 0x221419c867d1052 0x1ad46598aed18f6 0x11f45f6467d8c6e 0x14b45f6c19b0f3a))) (q (q (w 0x227c451833903e2 0x167454c867d1106 0x2bb42468dbf12b6 0x304233ec2930682) (w 0x11ec5054c1182d6 0x313c2f58df70e56 0xce454c88911156 0x256c2ce8a610b66)) (q (w 0xa4c1a0867d15da 0xb8423f85888527 0x216a1a0c7270f2e 0xce42d081f117da) (w 0xb8460382ac8cfb 0x256e0cd847d08f6 0x1ea42b68a650c21 0x2d1c3cb8a110f16)))) (q (q (q (w 0x2c1403982eb03d2 0xb440df80ed0f4a 0x18dc15a8a770f7e 0xc0468889230bd6) (w 0x1efe71489190ac2 0x248c3df867d1181 0x24642d183011a22 0x1efe24682991c52)) (q (w 0x23040f8833912b5 0x168c3df89170ed2 0x248c71489190bd6 0x223c24683011a22) (w 0xc0463887bf891a 0x66466742938526 0x282e19c8d7c92b7 0x282c41b895b1c71))) (q (q (w 0x261c48c85b90e1a 0x260418186371376 0x19dc2468293042a 0x256e14983030bae) (w 0x24640e88e2f01a1 0x175c2dc80871236 0x7464dd82ff0586 0x1234149895b05fe)) (q (w 0x143c6de42938c6e 0x256e314868e8baf 0x1812532c09702c9 0x7fc1e585990836) (w 0x7fe1d3820700c2 0x342a20dc0730795 0x6846d48b291a1e 0x9e449a4a9985e6))))) (q (q (q (q (w 0x347c6e5816284f3 0x68407c84dd005e 0x92413a817c960b 0x30c12e82a112e2) (w 0x23ac05080c9006e 0x332421f80ed01fa 0x4201bc1a10106 0x29a0bec4390866)) (q (w 0x300a053c5290bf6 0x369a12ec6ad065a 0xb9c16789ad16ea 0x76c5aa427585e6) (w 0x872173c2f3059e 0x29244024bed8b46 0x167c26484d9126a 0x21e4183892b1306))) (q (q (w 0x260e48f86b10c86 0xf322fcc7a70bf1 0xf123d3c68707fa 0x1f0409089e1074e) (w 0x21e42f183fd10fe 0x5ec31681568bc7 0x68443c85e3026e 0x55e2eb854909ba)) (q (w 0x1e6c2e687d70d2d 0x5ee2f5885f1632 0x382c09c826314e5 0x8341d380610152) (w 0x10cc475880500e6 0x55c2ab8da10872 0xbc0f2817b126a 0x21e418f881f09ba)))) (q (q (q (w 0x71c2b381a10532 0x8820bdc8991166 0x1e543cb8a1100a2 0x24d42f5885f0ac2) (w 0x1a0401781e5026e 0x5ec40f86210d06 0x71c2d2831d063e 0xa64459893b0ace)) (q (w 0x5ee0d088cb1132 0x2540ef8d4f0af5 0x17741c184070126 0x18fc43c85490bae) (w 0x25644c85a309ba 0xcb4110c1390301 0x10e42198a69100a 0x168c04a8557084e))) (q (q (w 0xdf426e89350bd6 0x2560d089491132 0x254131c31f103d 0x378c0bd892b012b) (w 0xa644a488b3123e 0x380a0bdc8cb1132 0x1cdc3ed837d8e3e 0xcfc14c83630676)) (q (w 0xd2c4b8433b838e 0xcec0c487fb087e 0x694465893b0afa 0x2264420831f103e) (w 0x37b219dc5671292 0x169419d89351c66 0x210418e893b08ba 0x278219dc9491132))))))) (q (q (q (q (q (q (w 0x2dcc6fe8bd71ac2 0xd2e01785a90ac6 0x186c58b81c5058d 0x29f43cc85830b16) (w 0x168c6f687db0faa 0x24ac1a589350bd6 0x207c26e81a50676 0x43c18a831d063e)) (q (w 0x232c0bd8841022a 0x247c474893b08ee 0x2524459847d08fe 0x43e1498899091a) (w 0x207c03989e1024d 0x210418f897b0342 0x43c16c8117060a 0xa4c246891f1166))) (q (q (w 0x15cc49e83ec821f 0x50447541158b4a 0x29641cf83a7100a 0x16a42b18cd30b32) (w 0xb6c0f481151256 0x2a6c30a86670cd2 0x25744b4878b136a 0x17ac39a8737126a)) (q (w 0xd8c2f485f10be6 0x44408c818f136e 0x232c40f87fb0672 0x2a640d08b05006e) (w 0x123448f88e91276 0x2524087864308fa 0x5ee14988990532 0xbac07680fd16d9)))) (q (q (q (w 0x26dc2f5893516b2 0xbcc515881f030e 0xcfc08b88cb056a 0x190c14c817b1082) (w 0x252444c847d021e 0x25a41be410f8526 0x4da0bdc7350e6e 0x175c0ab85e30c42)) (q (w 0x55e26e81a10aae 0x19b409c87e1026d 0x55c21c8433100a 0x38ca09bc4dd0342) (w 0x24d46478ba303e6 0x137401781e5026e 0x24ec18e831f103e 0x22cc44c85a50ace))) (q (q (w 0x137413141578342 0xbc0f28136838b 0x98c2b3802f8342 0x247c4598de3038a) (w 0x120a09bc293091a 0x18641b482c70d82 0x17447198af115fe 0x1e5458c81f30ba6)) (q (w 0xccc09b89350bd6 0x24ec2228de302ae 0x2524087848d123e 0x22cc0e385a50532) (w 0x278209bc2931132 0x20c19d8125008a 0x6140c484dd0ff6 0x5ec18f8363103e))))) (q (q (q (q (w 0x232c09b8841067e 0x2524246891f08ee 0x226445981c70532 0x1c7416341378526) (w 0x43c09b82ab12ca 0x226445981c71292 0x174458c41378526 0xbc49a85eb1616)) (q (w 0x23a449d831f103e 0x16942b382991292 0x109c44c88b3038e 0x13bc45981c50aae) (w 0x141c42081a10a02 0x29b469741579292 0x378c0ab88cb0556 0x71c09b85071082))) (q (q (w 0x123448f88991166 0x4de08782931292 0x4cc02786150229 0x120c56483430262) (w 0x25a43c5816f02e6 0x1cd439b86f70ece 0x26dc1b185f10be6 0x21040c38507067e)) (q (w 0x11145158a99103e 0x123448f88e91276 0x226414c8949021e 0x2cba027c1370526) (w 0x1fec2328083087e 0x1fea098c18f02a2 0x3e4420808f0312 0x4c440f84dd160a)))) (q (q (q (w 0x120c1b18393030a 0x259436a87350ebe 0x43c246891f088a 0x190c2b388990532) (w 0x13c4658339026e 0xfca047c2931292 0x9141bc8089085a 0xd8c0f5873716b6)) (q (w 0x1fec031818f14a2 0x23a449d8037024a 0xce444c85a50532 0x21040d085010a0a) (w 0x207c18b83230a0e 0x232c2558de11aae 0x2c140d084ef009e 0x252404785071082))) (q (q (w 0xa4c09b848d123e 0x7ac15882448113 0x1ebc17082dd0c9e 0xd8c39a873b12ba) (w 0x155c3fd8427031e 0x2c1440f808912e2 0x141428088410342 0xce404784ef0a0e)) (q (w 0x169409b804f1196 0x43c246891f11d2 0xa4c44c82991292 0x247c04a8de2809f) (w 0x22645988990532 0xfa42ed82690861 0x1ebc241860d072a 0x1f543eb81890ed6)))))) (q (q (q (q (q (w 0x168c6f689b714d2 0x23e19f82990bd6 0x694047834b1269 0xc7418f881f09ba) (w 0x111433b80891082 0x2524087848d123e 0x22cc027892b1132 0x31540d940898526)) (q (w 0x10cc402866d0272 0x21e426e85570872 0x141c42081a104c6 0x123448f808909de) (w 0x22cc027892b1292 0x27846fe40898526 0x16a42cc8b73162a 0x24d41c985e90ac6))) (q (q (w 0x22646fb84830d3a 0x23e52788b31292 0x21046d08d730255 0x694527808f0a0e) (w 0x207c3b687db09ba 0x34bc18f872d0e5e 0x22446583050672 0x123448f84451166)) (q (w 0x13c4958949021e 0xe4c09840898526 0x1cd43af848306c6 0x207c19c89650daa) (w 0x111454c8b051196 0xa4c4a4848d123e 0x16a46498482811f 0x1cd449a87670ac6)))) (q (q (q (w 0x26dc1b185e90bd6 0xcfc515881f030e 0x3e451a40959292 0x61c0c4881f0ff6) (w 0x259439a8363030a 0x210419f80951196 0xa4c4a48445011e 0x1c5c1bd86ca811f)) (q (w 0x7bc0f5846516b6 0x1cdc4ae876105c2 0x23ac1b180cd0e6a 0x4943fd807d031e) (w 0x23a449d8445006e 0xce40d088990532 0x141c4208a991196 0x355c40f83170646))) (q (q (w 0x13bc2558de10156 0x141c4208b050342 0xde149848d123e 0x7ac10c8b5d16b5) (w 0x1ebc2e682e10c9e 0x1cec347895d0dd6 0x20141b1866d0e6a 0x109c21c8433031e)) (q (w 0xdc4b885570ff6 0x23a449d8323062e 0x13bc31f88990532 0xce4582881f0342) (w 0x141c4208a991196 0x23c149848d123e 0xa64027892b0112 0xa4c4a48899021e))))) (q (q (q (q (w 0x13e0d28262806f 0xc7c044cbf9103d 0x2560a98dd4811f 0x3784055c51718cd) (w 0x247c3588de5012a 0x207c18f88b2812b 0xdc087c095034a 0x4c6149848d123e)) (q (w 0x4de32182b504e9 0x6fc167811f05a9 0x15842d08a7102a3 0x378412a893503e2) (w 0x26b44c682b70b9a 0xa5c358866b140a 0x232c32181a90ff6 0x21e42b3813702af))) (q (q (w 0xdc04a86b11bc6 0xa4c44c848d123e 0xad417341738262 0x8720bdc64310f2) (w 0x2a7c395870b02a2 0x95449a81f10b46 0x28144c682b71bc2 0x1fec14b88410cd6)) (q (w 0x5ec46586430352 0x5cc49581518d62 0x1ac46f180950262 0x123448f8899006e) (w 0xbdc41740378526 0x5ce459804f0263 0x1d6074807513c1 0x1e64697847f10bd)))) (q (q (q (w 0x5ee3ed87d50e5e 0x11f42c18c071a5d 0x167c0bd8c8f08f6 0x5ee19c85610bd6) (w 0x117418f8075103d 0x24d40278293006e 0x159c0b988cb02f6 0x252401b848d123e)) (q (w 0x278203ac2931166 0x5ce04380e903fe 0x2014103813d07bd 0x17a421985490b32) (w 0x2b2434e83cb0cbe 0x1cbc24187db0726 0x141c08b880f0daa 0x158c52c81731082))) (q (q (w 0x18fc0438879028e 0x4c446583390b6e 0xa0a3c4dd1292 0x15fc1f38d370cce) (w 0x35ac145860d0c1e 0xb43d1828708ca 0x1c640df82330ea6 0xb1c0f48d990d96)) (q (w 0x1ebc5358b8f18b6 0x1f5c3978a7d0ec2 0xaac22287db0fa6 0x29920b9c5eb0672) (w 0x25c40ac85dd0bbe 0x323c32f84ef14aa 0x3dc022817312be 0x282c42080e913c2)))))))) (q (q (q (q (q (q (q (w 0x207c26e8147126a 0x19dc18a831d063e 0x21c474893b088a 0x252419c82ab0b6e) (w 0xdc09888cb011e 0x22cc03a892b0c7e 0x13c149848d123e 0xa4c246891f1166)) (q (w 0x13c17e8cea809f 0x167c13c4075806e 0x24ac17e845d00ea 0x3442ce8879060e) (w 0xa4c49d80370586 0x247c087804f809e 0x201203ac293091a 0x14342a3854b0f4e))) (q (q (w 0x3442ce89830a2e 0x25403a82c30c86 0x21c027866b0d62 0x24ec246891f006e) (w 0x82c57c40378526 0x25a471b404f874e 0x21ec40a87891c3a 0x245c6f788a901ca)) (q (w 0x118c3df888f1246 0xbec3b48b8d091a 0xf2203ac03705b2 0x2dca047c38b0b66) (w 0x11dc2b1852b1c2a 0xce46fb89190b5a 0x3a6454888f1182 0x3a448b82af1a99)))) (q (q (q (w 0x35bc365812500fa 0x11f408b8119106e 0x22a4460891b06da 0x86a074c88f102a) (w 0x5fc0f787f300ca 0x141c2828837013a 0xe45b98e1509de 0x246c1b684770ac6)) (q (w 0xd8c0c2872b0e16 0xce4454895d0e6a 0x223c14c89231182 0xe631b8ce50b5a) (w 0xabc54686f31a99 0x24642d185ca813b 0x1c2c04e89170072 0x3a4697872b058a))) (q (q (w 0x246c1b680df0532 0x248c45488c1111e 0x39407180e7102a 0x1d424687bf1152) (w 0x53c1b14039806e 0xe4246891e80eb 0x3a62f4852c8073 0x43e35786431111)) (q (w 0x158c2d385fb18c5 0x21ec5478a8c8263 0x16cc460891703e2 0x194c4c88e0d1152) (w 0x18dc35784630f7e 0x1a4c246891f111e 0xe601b86770072 0x14ca0a3c30118e1))))) (q (q (q (q (w 0x14d4608814f9966 0x13740d281530ab2 0x131433e86da82b3 0x54c58e8e111966) (w 0x53a0b9c4dd034a 0x36fc0ac81731892 0x13740d2855902a6 0x2bb431b86b508ee)) (q (w 0x227c072880a829f 0x5ce6f888b682b3 0x5fe45680e51031 0x6ce45580e5102d) (w 0x5fc576867d02b1 0x6cc31b86b519ca 0x201c0728980838b 0x19dc0a78173038a))) (q (q (w 0x53e01c8535006e 0x5ce31b866b1619 0x3942e68df3100d 0x5640bf80b50d12) (w 0x5cc0d98aed19ca 0x18dc01c86b5029e 0x2d601c8147006e 0x2d40a3c6b51979)) (q (w 0x13744f740b58072 0x1374017414f834a 0x25a46ec856c805f 0x56638387050f16) (w 0x1c540b9c5f3136d 0x12435f86c50312 0xc740ac8a8d044a 0x71c283833f062a)))) (q (q (q (w 0x294c43d41598532 0xbc092893500c6 0x69449588b3038e 0x385c44c82991722) (w 0x53c5c881591082 0x69423180951292 0x39407180e7103e 0x14d401b80df1166)) (q (w 0x2264474893b0072 0x2952017c0b51256 0x190c43f8169150e 0xdc06f81a509ba) (w 0x232a0a7c02f0072 0x5fe32181599aea 0x21e409b81570129 0x226429a8de31256))) (q (q (w 0x199c1228568826f 0x1e2c34d83430c2a 0x1cdc2f885f312d2 0xcfc1b189b70e6a) (w 0xa6409b89490a0e 0x378c42081871722 0x23a401c853508c6 0x207c017892b1132)) (q (w 0x4de01b80b5029e 0x19a42f885f30229 0x1a7408c86150cce 0x25a419c89650d36) (w 0x7bc0f581148233 0xb74170861b0562 0x46423e85050a02 0x1cd439b895d0f16)))))) (q (q (q (q (q (w 0xa64070833900ea 0x4562a9812c81c3 0x1ac44a480e102fd 0xbc0a7881f026e) (w 0xe401b80df1256 0x2d444c88e91276 0xe429a8de2805f 0x39404440e1816a)) (q (w 0xe429a80371166 0x22605a802f0c7e 0x25629a81510129 0x25a454d880f02b1) (w 0xd8c08cc73512ba 0x14d4135833f0532 0x2544a485070c7e 0x37c07088410112))) (q (q (w 0x2d444c8039006e 0xd2c70b4089805e 0x13740d28cd7126a 0x39407180e7103e) (w 0x24ec01b80df1166 0x1ac44a4802f11d2 0x2d401c80891132 0x193c3d7872a812b)) (q (w 0x1664056820e81c3 0x10cc211839f084a 0x347c47581410036 0x334c52c85d71992) (w 0x68431f85630b52 0x24744af40ad9532 0x17ac2d1813783e2 0x28444b480ad126a)))) (q (q (q (w 0x232c19c80750e6a 0x226414c80df1532 0x1fea056cb05103e 0xd8c0a7c189146a) (w 0x232c08b89650e6a 0xcfc2838a2b034a 0x46403a41519082 0x141c19f8151103e)) (q (w 0xa6404a80ad1082 0x18fc04486b11292 0xe405a8899005e 0x35ba017c03701be) (w 0x16e456a870d1416 0x265c35a89871232 0x12344dd898101ca 0xdc06f86770606))) (q (q (w 0xe631b802f042a 0xe417f848d03a1 0x262201cc02f0c6e 0x247c10a80370362) (w 0x33ac0178039091a 0xbe01b80df005e 0xde38f878b0fa1 0xc7445881730e2d)) (q (w 0x114c5584039862a 0xe6713803880eb 0x383c044c71f14b5 0x1ad44c240958b4a) (w 0x12602481fa815b 0x12205aca8d044a 0xc74136823d0e02 0xf46324049862a))))) (q (q (q (q (w 0x1b1c5b982610d0a 0x3961c389570ca6 0x46626684df1b0d 0x546079845313ed) (w 0x2a9c0abc03d08dd 0x389c1b14159871e 0x158c2d4895682e7 0x133426f880482ff)) (q (w 0x133426f8d968363 0x137440841b389c6 0xc8c38b41c589aa 0x3cc3d841d1862e) (w 0x7fe0798aac83f7 0x1a2a105c5ad156d 0x21544fb421989c6 0x95627186410437))) (q (q (w 0xf8400b801b06dd 0x3052134c38f071a 0xf841b8426b88a2 0xe241c0845308a2) (w 0xf34238839f074e 0xdca136c5ad0796 0x114c2cb8b370372 0x11bc01a83b30c5e)) (q (w 0xd62d6826d08e2 0x9aa09ec13d0035 0x7ac52e426b99aa 0x12fc001426d868a) (w 0xa6414e87e484eb 0xa2e18f801c84f3 0x5a149c0a10185 0x26ea15bc3f50832)))) (q (q (q (w 0x284401542c58606 0xb9e228846c8057 0xd6217ec641099a 0x2bd217fc23f0486) (w 0x2c7c6f943078606 0xd0e2d88d628677 0x20321a2c4330aa9 0x329c34585710c56)) (q (w 0xdca1a5c4d50c82 0xd2c056435987c2 0xa261448362815b 0x11c40928453190d) (w 0x3ec271834b985a 0xa2619e828886d3 0xf121bdcaff0e25 0x4046ba437d8106))) (q (q (w 0x138c43f8cf0871f 0x17b41ca897c87c3 0xfa62d483cc87cf 0x361a1f6c0fb08dd) (w 0x2ec21f9c43b086a 0xda2211c43b086a 0xcd45da43698c82 0x3ec094442583a2)) (q (w 0x12fe0d187e888c7 0xe1c04385b70799 0x4460888940898b 0x3532280c4351171) (w 0x6641b4452b8e26 0x151e2db895686d3 0x15b601280270add 0x15be1fc83f50ae9))))))) (q (q (q (q (q (q (w 0x201a2b8c01106e5 0x3fc66f457f863e 0x172e2288a888b17 0x1c54365811118b9) (w 0x25922f1c32f1af2 0x323a334c507022e 0x28444b4885f08f6 0x205c18f88aa8cfb)) (q (w 0x1a0e07d857e8d03 0x1a5e3478aef05a9 0x24ba1f0c62b07c1 0x32aa360c9391be6) (w 0x1f72379c5a11c46 0x289a380c193032a 0xce4442470d942e 0xff434b4753913a))) (q (q (w 0x11bc315863319e2 0x190427181071742 0x1d864f58d348d2f 0x1dae31e82f516b1) (w 0xbec6888321127d 0x3b410687548f4f 0x18f43b5802912c2 0xbec3d388af056a)) (q (w 0x250c463893b1262 0x18942e38aa88f4f 0x26ba2e3cced1706 0x112c54b82110d42) (w 0x195c19088af0052 0x24fc2be85c7036a 0x2512014c2fb1a22 0xaf43aa81b580fa)))) (q (q (q (w 0xa449d45c785d2 0x1e9c4a188c7121a 0x1e9e19088ae8053 0x22523dfc44f0909) (w 0x16745c382990b72 0x257c12b8b4e8f83 0x16742e185af1262 0xcb4277869c84af)) (q (w 0x122a3e8c2ed1a2e 0x257c27789310b1e 0x1f862df85c30d3a 0x22bc5338769124d) (w 0x7a43f0832d152e 0x95c44a82990fa2 0x1ea43878a1112d2 0x18dc69a87c10f6a))) (q (q (w 0x2efa12bc2fb0b7e 0x23f43cb891b038e 0x171c2c3854d124e 0x24c459488950ed2) (w 0xe4c2c787550b72 0x121c2448d050b3a 0x18cc15e86571a6a 0x2a5c17488af0c4e)) (q (w 0x7a417d85c10b7e 0x214c58789308b8f 0x16fc2e0859d0c96 0x192c56b87a68c97) (w 0x171c19681e905f6 0x161a325c257127e 0x16742c789311952 0x121c1c986251a6a))))) (q (q (q (q (w 0x170c32584ef0916 0xcb40f485c10b7e 0x161e12b893f0b8e 0x195c32d86250ec9) (w 0xbec2e382e50b0e 0x1e9a172c257127e 0x24fc17282eb056a 0x231c49d82fb04ae)) (q (w 0xb96312848484af 0xa648682570051 0x150212bc5ad0b25 0xe1c64c458789fa) (w 0x202419388b48b1f 0x17d22e3c3010b83 0x162c23645f583d6 0x339c2ab458b88de))) (q (q (w 0x1fb42e3464b8a32 0x6fc2af85768ecb 0x1c2c3cd821d0b0a 0x1f0615a82ea8f4f) (w 0x20423f0c2030216 0x200c452880d863e 0x66417c81290fc2 0x18323f0c0871c36)) (q (w 0x83a429c5cf0b4a 0x21562ca859300be 0xbc321831f114d 0x69440984c9027e) (w 0x13242ac8d67005e 0x222437a8cb29113 0x22e602f82ee9113 0x249e452802f114d)))) (q (q (q (w 0x24f6488802f0de9 0xd124a0c39d0909 0x1e2c5e843458a22 0x238e4718bd8928b) (w 0x319a4a0c5111281 0xbc58149578a22 0x18bc2cd498197d6 0x12124c3c4851307)) (q (w 0x26ee31f85790c5e 0x1a1a4f7c50b1111 0x14ba343cb8113d6 0x27ae24584890942) (w 0x27de27d85f10d39 0x164a2e5c4cf0b95 0x2d6a1d4c5fb0752 0x1c5250bc3250632))) (q (q (w 0x1aea513c3250632 0x28ae346868f0cd6 0x29262b185a70b25 0x1e2c3cc82170ad5) (w 0x17ac56c87d30faa 0x85e2e78561103a 0x2a42529c0830fcd 0x121252dc6270c66)) (q (w 0x22f252ec37106e6 0x176a532c8bf005e 0x2dfa2edc7190f46 0x26fc1684a678856) (w 0x240c536c2c3064e 0xbec15a863d15da 0x105c15087c694e7 0x14bc57b81ab07aa)))))) (q (q (q (q (q (w 0x2c54350845502f2 0x297c6828c130406 0x18f432b80f91006 0xad41758b45152e) (w 0xbec47a8b5905f6 0x23e2150ca730c7a 0x14be27b8ba30b66 0x241435783271205)) (q (w 0x7a410688fb0a5e 0x200c54b82eb065a 0xfc456b876b137e 0x23dc15a82c305f6) (w 0x15e2150c2a114e6 0x3444523452f8b4e 0x240c31b8d348ed7 0x291e1508a4a8f8f))) (q (q (w 0x240a3e3c5ad0f8e 0x1daa525ca471712 0x1dae15088a505f6 0x141c32ac65511e9) (w 0x3142539c85d09de 0x23dc0c68a878532 0x29cc523890315da 0x222c3b58905166a)) (q (w 0x1dae3e382fb1496 0x10bc0c28a3d0fdd 0x176a51eca69136e 0x2d3430681c10856) (w 0x1e5438287a9043a 0xcf417681e91bce 0x23f451e832d0666 0x19520e0c2990b46)))) (q (q (q (w 0x2cd40e084ef09ee 0x2bb468888f7120a 0x229417d885d1206 0x222c3e388fb0542) (w 0xc843b588330fc2 0x165a0e0c2a1114a 0x3052150c1b9037a 0x21f232ac5230a3a)) (q (w 0x1f1e4c7876b8642 0x6dc0dd863d059d 0x257c2d1891c8377 0x1cac397879b0fb6) (w 0x1f1a167c1f1189e 0x20415147c78b66 0x5412082311b9e 0x6de12381b9036e))) (q (q (w 0x8c63bd82fb0f79 0x90600a800f0032 0x6da0ddc3010375 0x15f40dbc3030b72) (w 0xa8e43c824105b2 0xce415182cf0ead 0x6ec3d885eb0482 0x21e400c800f002a)) (q (w 0x2a343e388688483 0x1dd4627872b0e16 0x21e40dd87b10482 0x54007801903e2) (w 0x1dac3578e128547 0x15f412382a3065a 0x6ec3d882410eea 0x54007801910f2))))) (q (q (q (q (w 0x9040db88488483 0x8c443c857d05b2 0x64007801510f2 0x16b43578daa836f) (w 0x91c0de81b919ca 0x21b4190887d0c6e 0x21e40dd87b1036e 0x3e00a800f0032)) (q (w 0x34e200ac4210915 0x39c00441b789b6 0x1fb2004c2ab01c6 0x38c61c41b9834a) (w 0x6f62d082168377 0x21ba118c5cf1bbd 0x31642c142418bd6 0x12bc60f42478b0a))) (q (q (w 0xb3e26b846e8547 0x2be42ca8d0d1611 0x1562210c6390b4e 0xdc424444af898e) (w 0x263a3b5c00f06e6 0x149c52e47bd8b72 0xad4321874a8f8f 0x164c13f86048c87)) (q (w 0x16b4615474b8b2e 0x16cc31c8a568fc3 0x10bc14d861290bb 0x2604190877090d3) (w 0xf7c1eb83db0ed6 0x1854471486d801e 0x71c3918acb079e 0x21743ac85cf0b4a)))) (q (q (q (w 0x37c1eb83750cee 0x18ec23684ab0136 0x21b4007836f06e6 0x1dc4271828a8e47) (w 0x21b431d846d0e46 0x23ac007837306de 0x1c8e04383c88517 0xa2c3ab88050b72)) (q (w 0xf6c1ef837106de 0x1c8a145c00f07ae 0x3c2dc837106de 0x16b42cb472391d6) (w 0xdd40f481f10f0a 0x215c1f2864e90db 0x1ebc2b481c30a5a 0x1cac3c58a930f36))) (q (q (w 0xf962e783650e4e 0x29c40e181c90bc5 0x213c16d8299066a 0x1dac5f583650eaa) (w 0x1f843c2875710da 0xf6c1ef872305b2 0xdd4007837107ae 0x198c33283e511c7)) (q (w 0x1d642e786190c2a 0x1d5c1b7867710ba 0x201416c87e10f0a 0xf5c1ed83df0e46) (w 0xf961ba800f06e2 0xac43db848105bd 0x72442786cb0e2e 0x16242b583970386))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc508878d0bde 0x1f343e187c90652 0x1e141f285611596 0xd943aa886d0fc2) (w 0x173c391875706e2 0x19dc402885d0eb2 0x2fac16c837506de 0xf7c1eb83db0ed6)) (q (w 0x109c1be43e5801e 0x1d5c6f4864f0f72 0x2dd433a8c731756 0x18d4391836f10ba) (w 0xa2c3d882f5056a 0xdcc1eb83db07be 0x1ebc1ba800f06e2 0x18d432f8acb0f96))) (q (q (w 0x173c1f2877b056a 0xdd4402885d0eb2 0xf6c1ef837306de 0xa2c3d8800f07ae) (w 0x31cc33a437d8cee 0xa2c3d8830116ea 0xdbc1ba867710ba 0x3c1eb83df0e46)) (q (w 0x1c9c332861e87cb 0x17b40e188e30006 0x1d543d68a710bde 0x130c22285cf06ca) (w 0x1d7439187570966 0xdf41b984ab08da 0x1d642b0876b17d6 0xf6c1ef867710ba)))) (q (q (q (w 0xdd4007836f07ae 0x21b415487850532 0xdc41ba86350fc2 0x2eac1f287230eae) (w 0xdcc236875d0972 0xf7c1eb83db06de 0x1dec1be84ab001e 0x12e45d583e518c2)) (q (w 0xdbc1ba846d0eba 0xf5c1ed83df06e6 0x12ac14587b1001e 0x26021b2c8eb06fa) (w 0xdbc1b287711672 0xf6c1ef876b06e6 0xa2c3d8800f07ae 0xd9431e88ea86cb))) (q (q (w 0x1d2a1b2c28b0f62 0x1e1442e8c2b0c86 0x16942d188050db6 0x1c8c3ab83650b3a) (w 0xf7c1ba828b0f62 0xf5c1ed837106de 0x2b32145c00f06e6 0x18ec62143658b5e)) (q (w 0xdf60c48a0086eb 0x295a1efc6b11111 0x183a1f2c3c30de2 0x12062e78acb12ea) (w 0x1de2259c0ff08e5 0x2f7a261c0ed01fa 0xa2a321c56104de 0xc2c00d86758022))))) (q (q (q (q (w 0x157428686db8872 0x1bc6359855902a6 0x33ca391c06f0525 0x4a23aac5ad073e) (w 0x18ec56b8143077e 0x22dc48289df0602 0x28605080c48287 0x29c23acc5671bd5)) (q (w 0x25223bdc1f10ac2 0x1040ab41438286 0x1e161c38cde82af 0x3fc3dcc0330251) (w 0x1e163c287ea8f9b 0xb0c3e6875903c9 0x239c4114759956e 0x984190831f1296))) (q (q (w 0x2fb23e6c2c303be 0x6640b448e38532 0xc7c41184e301f6 0x1c144ae8ac7108a) (w 0x1ae414c85a3043a 0x239e29a889d03e2 0x24e247ec51f1acd 0x97c3e688e70b1e)) (q (w 0x6fc0f281df04c2 0x1d6417d88cf0586 0x108c1fb84408b1f 0xf246e083cd073e) (w 0x114400585350ca2 0x3fc31d8473089e 0x24e419d894a91cf 0x26146728deb0642)))) (q (q (q (w 0xbec467889d11ce 0x3fc31d84730c56 0x163c019804102ae 0x55c3e644738eb2) (w 0x11cc49186b509aa 0x25220abc94915c2 0x24140a181571a32 0x5620f80148287)) (q (w 0x55e27084cf0021 0xf1e1d3806f078d 0x23fa239c0730ee9 0x142c6b3458f8332) (w 0x18e42b1852e8eb3 0xbd617a86588a5f 0x1f3611a8d051b9d 0x208a259c3890965))) (q (q (w 0x133c23848e781f6 0x208c55d894a92eb 0x19e251ec321063e 0x3ec16746798c2a) (w 0x291e26b8556859f 0x2922525c6371bf5 0xeba2c8c5630b22 0xfa6005807d07d2)) (q (w 0x29266888c731241 0x3ec22e87ed13b9 0x33e43f64a5d94f6 0x4b252eca7b14ba) (w 0x11c459c8551077e 0x27742248ab716ce 0x29ec22e8a5d116a 0x5de0c48176825b)))))) (q (q (q (q (q (w 0x1c5a1dfc2d91481 0x13aa144c2891812 0x294a2a8c3d507ba 0x105c22049dd832a) (w 0x2f941ce801094bb 0x2a2621a87e694e7 0x1694455856301c9 0x167442582c51312)) (q (w 0x1d2a549c8b30c82 0xe8c64f8563002a 0xf5420c87549533 0x262212bc2570e96) (w 0x167454c88ab0b4a 0x168c4c44a9b9166 0x1ad44548a9b115a 0x278c32c8653131e))) (q (q (w 0x2a6e2ce89271166 0x126c20b83f71829 0x2ab634f86b8953f 0x12ac26089bf08e1) (w 0x1444f4ab188ba 0x1633089b50d36 0x22b234dc90f0cad 0x16cc2d688ab042e)) (q (w 0x156c50f84ef116e 0x167406888830342 0xbc45a88af0cb6 0x1202487c69b114e) (w 0x22ac3f388a30536 0x109c2d9843f0b5a 0x167406888830cc2 0xbc45a88af0cb6)))) (q (q (q (w 0x1206487869b114e 0x106460a84cb11ad 0x156431083f70d4a 0x120445b851b18e6) (w 0x68401788b5121e 0x2292240c69b114e 0x235a240c48115ea 0x319c60a469b89ae)) (q (w 0x68426d84cb1b4a 0x109c59f88b6921f 0x235c48786e71a56 0xa6445585cf0b4a) (w 0x3052240c4811312 0x22d2487c43d086e 0x10542454ad5934e 0x168c5e08a4495c3))) (q (q (w 0x1962577c5eb03e2 0x220c4c48aff8b6a 0x1f54397879915de 0x18e419c8c530fb6) (w 0x1ad445a86b3116e 0x1da444f4b03997a 0x136c66c4b039606 0x2cdc1d98c2a960b)) (q (w 0xf2c20c874a9617 0x1ec402783a710aa 0x295c585812501d6 0x34d42b182c50d66) (w 0x171c0d286390b4e 0x1ad458188ad1656 0x348464c404f997a 0x18e4162804f0706))))) (q (q (q (q (w 0x2c0c45685630b4e 0x3dc70f8124809f 0x2cac2e381a5009e 0x2c0c45685a70ac6) (w 0x13e31c8cbd0d6a 0x4922e3c1a511ad 0x32a42964b0381ee 0x249a586c8a31617)) (q (w 0x2c344564b17985a 0x19ac45b833901b2 0x2c5c34586290cbe 0x2bb444f804f1156) (w 0x1ad456a89890606 0x249a586c9d3116a 0x135458bcdb912de 0x2b2a586c8b5161a))) (q (q (w 0x2c76330895312d6 0x1f446b81a51605 0x237c4934b03961a 0x10e437388d7116a) (w 0x1572586c8b70d66 0x1702487c1a9121e 0x2c346dc8b1f89b6 0x14342898517182a)) (q (w 0x16b44564b0d916e 0x22d44418217165f 0x22bc452892701a2 0x532068c59d08ee) (w 0x202436b889f030e 0x135c2698e0d116a 0x22ac068863b09aa 0x151458684ef009e)))) (q (q (q (w 0x135c20e8c3081a3 0x120446b853309b6 0x12ac3498b03009e 0x2c3423b849b153e) (w 0x249a068c54501a2 0x11dc06888b509aa 0x36e458f8c1481a3 0x126c06888a70a22)) (q (w 0x107668787b081a3 0x2b2c3e1896918f9 0x13c4558b0d0cc2 0x33e4075841c8903) (w 0x6942408a41083b 0x1072240cb0311ae 0x235c5818a41034a 0x85c01a88ac883b))) (q (q (w 0x26243d8830b0b4a 0x11c467c845308a2 0x13c455863b01f6 0x2c3406884ef1606) (w 0xc946e9421791ae 0xce40af85f10632 0x1b5e2d2829915b6 0x2b6e2e786611312)) (q (w 0x1b5a58fc5f11ba5 0x85c45285cf0cc2 0x13bc5868481083a 0x2284457804f1156) (w 0x1b5c5be88828daf 0x235c10b88a515b6 0x22ac45788a1083a 0x120458684ef009e))))))) (q (q (q (q (q (q (w 0x120614b837c842f 0x1a2c423866d1829 0x218408f855d02a6 0x22d435a8ad501a2) (w 0x311a36bc21713a6 0x26d4479870d0cce 0x17cc2f889690f16 0x5dc4db87350e6e)) (q (w 0x20ac1f187e70312 0x144428a8c15121e 0x169436b892713de 0x227c4c483390532) (w 0x22d435a8aed15aa 0x13bc58680d1042e 0x13c45588af1142 0x249c526868a81a3))) (q (q (w 0x6942e080d10c6e 0x30f210bc0d10ab2 0x1aa42e0c4190b5a 0x2cec45b865f0d4a) (w 0x22ac2e7829d167e 0x13c3f384270b3a 0x12ac2e3855b0cb6 0x156c21f821701a2)) (q (w 0x1b5e45a80d10b8e 0x197c45b84190d49 0x132c59d8b3f182a 0x156c46b842707ee) (w 0x26242d285c70532 0x34445a85cf0dae 0x85c255804f1156 0x218210bc217162e)))) (q (q (q (w 0x156236bc4d51986 0x1b5c45a869b0b8e 0x85c57a821701a2 0xb9e31d82e6842f) (w 0x22b434dca1310bd 0x21342458c450726 0x262442d8a408daf 0x171e2e3812a921f)) (q (w 0x21c441885b0839 0x1ad445a88ad1426 0x22ac10b86b3116e 0x284c48785c7009e) (w 0x22ac35a88b5115a 0x85c35988b7009e 0x171e0758cf8883b 0x95c1d387b111ae))) (q (q (w 0x2c3c2d6820b0c46 0x85c35986b5116a 0x216e20e804f1606 0x153c26b875512a9) (w 0x294c240882b0b1e 0x22d436b88a7036e 0x2c0c06886b3116e 0x262420e804f1156)) (q (w 0x1ad442d8765034a 0x1ec40758125042e 0x1ad43b281a51606 0x30a2068c21710b6) (w 0xe9c0398d1f01f6 0x1074581804f01a2 0x216c3b281a50ca2 0x1502027c2170d6a))))) (q (q (q (q (w 0xaf433f40d19772 0x92c3d8889f08a6 0x614031807d00e6 0x167c14c81270252) (w 0x22dc2b3857d0aca 0xce443842179a22 0x18ec10b8e0d113e 0x17ac02788a909ee)) (q (w 0x220a10bcd11116e 0x85e45a821718de 0x1a92125c3391745 0x1cd42948a1101d2) (w 0xcb459e836305fe 0x202460a81930d4e 0x216412a84df099a 0x3a62b3866b0d5e))) (q (q (w 0x3a445b84f70495 0x2624520829903e2 0x13c454821705f6 0x9146f440e9916a) (w 0x25a43d78b7911e6 0x1cd439d85f30be2 0x1f9c38086e5136e 0x30cc41583691992)) (q (w 0x263c45b84f70672 0x2e342d68299113e 0x22b416288830b4a 0x22a4450884d01d2) (w 0x3a645a863b009e 0x243c19c876f1615 0x29044c481f10bd6 0x9562e68688842f)))) (q (q (q (w 0xa642cf85610f5a 0xbfc59e441d83e2 0x28b455085270b1f 0x1abc2b3841d0bd2) (w 0x11346ad441d916e 0xd9a226c2b3109e 0x2b2c3278bcd095a 0x1e2c3e287a917a2)) (q (w 0xe5c2c487971422 0x1dec0e4844d0d96 0x15842e787ad0bda 0x1d142cf81f10532) (w 0xb7c5bd80e0889b 0x44422686190cc6 0x1c5438c8a39114e 0x70c0e485e91af2))) (q (q (w 0xdb42e7877b0f5a 0x7c414c859f0ac2 0x85c45b88af1312 0xcbc196804f1152) (w 0x290419b882b066a 0x129460a40e18602 0x1abc67086a70a42 0xcdc41580e1116a)) (q (w 0x85c45b8a41065a 0x119c31a40e18602 0x257416d88df0552 0x19ac35783630e6a) (w 0xa644df88b70326 0x15f42b280e9042e 0x249c01789d30ace 0x13c4548477116a)))))) (q (q (q (q (q (w 0x386070898903e2 0x2612088c5b3131d 0x85e45a86af0b66 0x2bd417d8bb70b1d) (w 0x85e10b88b50d5e 0x1a9c28e8ce31829 0x22d4357821719c2 0x29040708b2e842f)) (q (w 0x263c4558217114e 0x274c63688b51a22 0x22d2070c8b50d5e 0x1ef445a41118222) (w 0x1abc4e98e0c842f 0x1074597444d916a 0x194c441889f124e 0x44445589d30d5e))) (q (q (w 0x113445a869301c2 0x33ec44140e1842e 0xe8c68d80d88223 0x22b44518136842f) (w 0x1cd45088969042e 0x22dc16c833906c6 0xa6410a8a9b01c2 0x2c6a09bc8b5124e)) (q (w 0x25a4245895f0726 0x26dc39a84ef1422 0x199c578441d86c6 0x1d0c3778c0b089b) (w 0x16cc71244678e8e 0x157c2b088ab0bb6 0x10a42e68467048e 0x1ebc5a6860d0856)))) (q (q (q (w 0x1cd439d8a1112d2 0xbc4e988af1142 0x117414c82151536 0x148607088b7116a) (w 0x122c6b38a5914e5 0x2bc445584ef0b66 0x213430a855f0ac2 0x22d407088b713a6)) (q (w 0xe4c50182ee8acb 0x163e2c2858303d2 0x96400182890899 0x2d34306842b0852) (w 0x15942c78a110f52 0xccc19688af1142 0x22dc54d841d067a 0x22d4493829901c2))) (q (q (w 0x10ac12c85da8513 0x163c5a6860d0ac2 0x1f543eb87990f5e 0xccc19e85210512) (w 0x22b4451841d065a 0xa6454d88b7115e 0x249c0708137113e 0x95a09bc8b508ba)) (q (w 0xe8c4d28a990c5e 0x249c07081370b5a 0x274c08888b508ba 0x26bc277819a8223) (w 0xce4456876b03e2 0x85c44180eb01ee 0x1f9c67d8a35113e 0x27740ca88091c36))))) (q (q (q (q (w 0x274c08881850326 0x249c0708a9b116e 0x2c2a088c8b508ba 0x1e7439781f1175e) (w 0x13c45441378a5a 0x1222088c1110513 0x338c567851f14e6 0x2b3c4534333889e)) (q (w 0x168c0cd84ef09ee 0x7c402788a90672 0x229407088b7115a 0x107652088830222) (w 0x193c2b481211549 0x22ac2af824501d2 0x327c0608b7911e6 0x17c44b4878b0f5e))) (q (q (w 0x1cdc39d85e90be6 0x64c1b189b70e6a 0x2a4c41583691012 0x228442684f71866) (w 0x22a45208339114a 0x16b407088b7009e 0x113645a81110532 0x10742268d49114d)) (q (w 0x10764418111114a 0x168c19c81f10335 0x22c4214837a889b 0x17442e986110fae) (w 0x2d1c3d687a90f36 0x17ac27b8de71746 0x28c1ae437b8ac2 0x1ec4184819f00c2)))) (q (q (q (w 0x3bc17682eb0256 0xe4c46e80e914a6 0x323c3ea879910be 0x29a4213842f0fce) (w 0x22bc1bd81e9169e 0x19642d988ab1142 0x13dc226889f13a6 0x82c45685eb0b46)) (q (w 0x22d420e8a7b1152 0x220c14c8111114a 0x20aa030c0e1116e 0xa64426833310de) (w 0x228c03088a71106 0x107453d820b1152 0x229407088b7116a 0x274c67d40618222))) (q (q (w 0x2a3c111406180c2 0x1e6430340a38ad2 0xcfc51440e18e5e 0x44625c88a481d3) (w 0x3392158c2b10be9 0x3843ea43098c76 0x1962070c6990fb6 0x91a1aec0c10c46)) (q (w 0x28444b4837b88ce 0x119e56588aa883b 0x2ea290c5ad0cb5 0x195424340bb81b6) (w 0x181e539848a8acb 0x1a4233fcd671829 0x13c459469192c6 0xa2614488b28daf)))))))) (q (q (q (q (q (w 0x1a4620c84150d21 0x12741ee83a31a61 0x34c2377c2c9153e 0x123445247458b5a) (w 0x229c329863b0e8f 0xf7424e87450dde 0x127654f88b30512 0x3832377c3390d31)) (q (w 0x2b7c002889f0c4e 0x1df44b4806109ee 0x229c27b8541000b 0x359c45347459ace) (w 0x202426788a5091a 0x127445b87450326 0xa2454f84ab084e 0x300c4c4449d9166))) (q (q (w 0x22dc3558af5065a 0x30543c380050e7e 0xa2429a849d09ce 0x22cc030867707ee) (w 0x26141dd8374800b 0x150427b88b712c6 0x12ac2138195000a 0xa2429a84e7153e)) (q (w 0x106445980610cee 0x2a241fb849d182a 0x161fb849d182a 0x2a7c00287bf114d) (w 0x19dc144853509ce 0x305420a88b300c2 0x4a2002c3f7093a 0x139c07d83b10782)))) (q (q (q (w 0x19dc1fb83dd0aa2 0x227c144853500c2 0x9c21bac8b31482 0x110446b83b18106) (w 0x184144853507ee 0x22cc52083751166 0x3054267874686eb 0x18446b828907ee)) (q (w 0x18bc42e43bb9166 0xb7224ec7eb070e 0x186432f872f14fe 0x306c59d87b508fa) (w 0x22ac2e785a51bd2 0x33ec07d8883093a 0xa7431d80610cee 0x12ac21384350fce))) (q (q (w 0x154420c8375153e 0xfdc1dd83dd09ce 0x19dc14485350d72 0x16459800500c2) (w 0xeec00281951511 0x1efc27340058512 0x19fc1fb83dd082a 0xa2429a8005114e)) (q (w 0xfdc45980610cee 0x25a44644005953e 0x28ea1bac5eb1422 0x149460a43bb885e) (w 0x9fc2cb449d8a3e 0x18141d185630b52 0x1cc1e244e78c02 0x22ca300c28b0aa3))))) (q (q (q (q (w 0x1f4643467f80c2 0x1d161ea8cbe8d57 0x1d1e1c28093080d 0x12223b7c5071639) (w 0xaf417547bd875a 0x216e4a287aa8f7f 0xdc242ec9cf0c15 0x2a4407f80ef1902)) (q (w 0x122442688b70aca 0x1596459844f0c76 0x22b43e2853108cd 0x262456e844d0fa6) (w 0x1ae47068af5113e 0x2ac456784ef0cee 0x13c454844f0c76 0x1842b286610d26))) (q (q (w 0x4140fd44679166 0x11b468384a8820b 0x323c5a8892883f7 0x15963388d308953) (w 0x300a338c63b08d9 0x18543d648718672 0x228e19c85eb01c2 0x1832464c2830c09)) (q (w 0x216e2f5859f10b6 0x23760d280f71609 0x237e6f68af310bd 0x8ac2cb83b30a5d) (w 0x89e2b185b3044e 0x1c8a115c10b19d5 0x35c420347238876 0x46c06782c6880f)))) (q (q (q (w 0xaac39587211a5e 0x9c1bf47218672 0xdfe1d38d60804f 0xb8c1a688c90b29) (w 0x249e15a831305a2 0x82410f828305dd 0x165c20f8926843f 0x90c00c86470ac6)) (q (w 0x35c22b84530c56 0xad417182d08507 0x191c2b1831285c7 0xc4e22b84530c56) (w 0xc4c17182830b29 0xa0e323856301ae 0x1b4416b82cb0825 0x18d4568866f061a))) (q (w 0xad42b182430506 0xc9c40842838c8e 0x76c07682d48597 0x191c15a8209049e) (w 0x104c2830032 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,262470492037476332793191841836),(2,121510062096436),(3,1148541614467727558),(4,51509329334361160360861263422269071366),(6,1491011),(7,163),(8,119860593524869),(10,16040779983),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,10920940892388331790341),(19,1459212463857246217),(20,7181353014),(21,1022569606016082725675769102377),(23,16979255381),(26,75264635322571110884180116),(27,8458398706495535807934369781587988),(28,14905541226990418698272),(36,32040297639335176773623817),(38,86441664369572614550798343),(39,136904298627124),(41,11474338740137988890665),(48,136901278269492),(58,7859114703555652649107),(66,136348636086288),(68,126034501659974902867107860),(69,136904701288617),(70,140754200461493),(71,1121522214585303173),(74,33249444991014926211686420),(76,257522057164172478927826354196),(77,1121513419298078868),(78,6003855716497035109320900632264708),(79,389327891109150983242244042177918649106438),(80,62870636590026727588167815),(81,2190757759251544578262481582211080),(83,9408879922918536241297),(85,1153061707440578720),(86,9445872513349582594261),(90,402943173672859405474122124121791330066468),(93,345768760423008260602903235024471647821979),(96,9187550532977523703905),(104,2576106208444534829790038247866390),(106,837771247731761301),(108,9187519004480523124904),(109,117661972979867),(110,628937015609960920239196766355),(112,314473646274736963220564008998),(114,5132066197616472053826709005697192),(116,4686036001303717740575),(120,968373436358566035),(130,7859123709654858776628),(132,7859209291242790887558),(133,954862087519248519),(135,5172640921855136240223457207820450),(136,7822230203911763632180),(138,9482639878714182238344),(140,9335047913926496157736),(141,767606847874518221259964399634),(150,9187577550725788926076),(152,1148554809681158351),(155,38387453520386983515840553),(158,75566055071188231870718099),(159,1153060609204125915),(160,8302021209459294101648),(161,139649050722388),(163,139104932896993),(166,314474552636983693281715281949),(167,1116980678450487327),(168,139102516387987),(169,1153045214430617760),(170,1121517267924459677),(171,995412629462950021),(172,8560320698775479427205),(175,38388006954236044078727216),(184,76775054691298201841582238),(185,14906410421716353720352),(186,77078245444448234050519202),(187,1441185968370737169),(189,4685936921015021396021),(190,123709689569413),(191,127008962683044),(205,38387232159454250710523942),(214,136904768659637),(215,1616862093402497118),(216,1139547059999383758),(217,1139532216055480348),(218,14295695493),(219,1013431975707672733),(220,138553565913141),(221,14647097636781151133702),(222,4686036001307275018281),(224,136903426236500),(226,1139534415614607388),(230,11363649242107861958661),(231,762659319474213650280250245124),(232,222108462727197),(236,8560316187473632854087),(239,810742502202318980),(240,1121523315238346888),(241,1026915284316102788),(242,1026919682362613892),(243,1026919682631049348),(252,262460819745340580137078677510),(253,340322912878049595222002457726033773895814),(255,8117526747124434444435),(260,70126220964835478075662483),(261,136904701550776),(263,819750800968704134),(264,1035923583082487942),(265,1035927981531652230),(267,1121523315238158504),(268,9445872513900344942749),(269,77380587606836833867243668),(271,8560329707621518295215),(272,8191340761509778415773),(275,9187519006127777194121),(277,7822248248551675232391),(280,15680295469787923480624),(285,1067480668794552456),(286,1769972931565568044),(288,572013784034836511),(290,32946955232168386186657838),(291,886463599641382996314285588558),(293,4685936921015491158054),(295,102266259734690),(298,140204713123949),(299,628948804149573897389529006278),(302,792358703388087824163717586961),(305,16644276277),(307,1783483730783207455),(308,1031444175731146949),(309,5172588922933209345002986626514996),(310,11437553313092724973609),(311,13208337187768711503919),(312,101165607035016),(313,1035927981732978822),(314,17614238568165740544017971682778382365),(316,11275468849),(318,8191183131675536392351),(320,67102983767833649421090950),(321,70126220964837677233250451),(324,12080382004),(325,9798992004),(327,175925014814737),(329,62870046294216368882516103),(336,127558852591779),(337,1711436585126076507),(338,11879645328),(339,1144037465621446814),(342,108202919607636518030991401),(343,454893802491338793),(344,2150098842696874520912291057254404),(347,1076480171736342663),(351,1144019320726470803),(352,125908847091925),(354,136905574113449),(356,140202431144134),(357,116558702551124),(358,101167217803412),(359,123709353918621),(370,134705074331846),(371,1121517268192895172),(376,101717107875892),(378,1121530463204597941),(382,139102919499972),(383,105015575683230),(387,140754200207529),(388,140754200355029),(389,123709689569415),(391,101167217770653),(392,139104932921569),(397,14093884496543895789647),(404,14056914439506230026281),(409,1139528917520236703),(413,5192923331761572231898179614187561),(416,1029997548557217048855180664870),(417,127007553274025),(418,1153045214430683343),(420,7748667831708851914846762539794462),(421,9003002016997144002708),(422,1148522920622260386),(428,65894242622850078675615876),(429,628935202221249512693071716484),(430,9187550532977523359841),(434,136904701550761),(435,1010270297069634516180458315824),(436,1139527814586032285),(437,32039670540121858879045636),(438,67),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,15237582619218283118654),(445,34897343597547565584627032956023066920596131119170),(446,4686035992507624710161),(447,1044962122311065735),(455,134154714276021),(456,13208337187768711438383),(460,1468220762757849094),(461,3763487110841554223108),(468,9408884439714182652111),(469,122060220784775),(471,1035945575865442438),(472,12349317265),(477,12986944728738600034321),(479,136901614297140),(483,8560329696077518348423),(487,1711436585126035507),(489,15053020595190753755202),(491,923326993851793540),(493,932334193106534532),(495,1148557008301703387),(496,76472970765305636701053076),(498,76171329691790631067238596),(499,13208337187768913027151),(500,69218899316263053487014021),(502,120960574849181),(504,140754199961781),(505,981899629007347752),(509,125359158239381),(514,16913375373),(515,40546241087151246336802813209816236200),(518,1657384043480211504),(520,33550864654078496276004868),(525,127557309087879),(526,4605276765218004650449807174307656252156117058),(528,75264155698221294521008294),(529,1144034166146474110),(530,14906410421715883786269),(545,125908511531156),(548,140754200207541),(549,12282405039),(550,572013783833567273),(557,981902380739747986),(561,117110337675400),(563,118211795648564),(567,120960574849172),(569,1143994578895929470),(570,1153060607123431581),(576,4686035992507154948113),(588,126035018123768025208995866),(590,8228216242956611608628),(593,1004404982089474194),(594,140204713124045),(595,1616862088905768998),(596,945894395664112087016959434846),(599,9445746397715938058400),(601,134154714497157),(607,819743653404000272),(609,963869836059918422),(610,125908377272489),(627,1144045712361316558),(640,1044962121035686024),(656,140754200355000),(661,32039854985043497655377966),(662,13208364209366676987945),(663,1121523316177797284),(664,140754200355045),(675,1031448573777354916),(680,114362498449543),(690,9445881510103007060174),(694,13134568226422339477509),(695,9003056068993060839629),(696,65894242622850079749456006),(697,107598235323386772274356229),(703,92369446150184),(707,106389051208812818512216095),(709,604184865318402917431044898984),(710,62871706577752443885592712),(711,886430054901723530367471509602),(712,9187550532977523728510),(725,1135026966690889852),(736,1121527714492850367),(738,210015244632123),(739,123707407442067),(740,9482775006496293322935),(741,1148538315798208669),(746,37782953658532082238308398),(747,1117016417612955807),(749,307042076882518952194490089516),(753,3456759802611396243639982158753626492445540356),(754,130307430383788),(755,138554371571884),(762,2150098843603716459575852614696964),(763,314470321470415540720478142508),(764,311994441502579288907440308268),(768,936857587298746500),(769,131407076245678),(770,139654017433774),(771,999918978473754786),(783,1878068121400131634),(801,108210667240147478122979360),(805,8302025738899525206175),(807,1657384043480219689),(810,9408843898519966613556),(814,139104932864169),(820,1860056470931300383),(824,1121517267790217412),(825,1148555905367113890),(826,981897982155833478),(828,13134644798061567320132),(830,15237582618668393226302),(831,12080611380),(832,125356406440036),(833,959359089606303784),(835,9445872506202152952006),(836,140204713124076),(838,140754468831452),(840,9445881505704490705103),(842,117110337872050),(843,1139536064345972893),(845,572025879065829446),(851,1153061709319626942),(853,116009349562505),(863,81073589989720068),(864,628943061603883831368224251945),(865,1769950938648330244),(866,1787965337157812228),(867,9187541525778134745284),(868,1751958533056086060),(869,1823994134176776196),(870,3318039),(871,1842008532686258180),(872,945855437886095507),(873,3800484172986658922516),(874,12655038443398636167190),(875,15100969012),(876,11843296141262402748433),(877,123709689569486),(878,14093884489946423287870),(879,14295687349),(880,3318025),(881,3350793),(882,175928370511889),(883,1153045214430625949),(884,3318031),(885,3481873),(886,73753035317191154129731720),(887,1720444884832075831),(888,1148554809278431392),(889,3984960646213588557860),(890,16980549716),(891,3383583),(892,232751467765222564116929134614),(893,3547423),(894,1301598570319036460),(895,3252517),(896,85771571437601),(897,3252519),(900,3449129),(901,3481897),(902,520010609877134895316269239687404719472671),(903,3547433),(904,2515281263158786803703400460992540),(905,14942340130748496445506),(906,1783483730447679532),(907,1819512527466643500),(908,1842030525603495980),(909,3252549),(911,3416373),(912,1049857178344326024372406222878),(913,7563885733582201782407),(914,136901479891092),(916,3137847),(919,3547447),(921,1121517267924459668),(927,3547457),(928,1720444885033402430),(929,3252551),(930,1144037465621373086),(931,8707854109071897763973),(932,3318087),(933,9371990951566763475142),(935,3318105),(936,14610298737421724516418),(937,1144014372185038888),(938,75264155693709997171663052),(939,756685010740740136),(940,15101288663),(942,954843394345042004),(944,1121523864994103479),(945,140203236532439),(946,138555176722588),(947,3383639),(948,16711983287),(949,118207298977924),(950,3514711),(951,38388006913697049423044639),(952,1134987379439861884),(954,1143994578694602878),(955,12752183477),(956,963850593599782998),(957,267426484357436292723076571172),(961,3514721),(962,70126147105799939059515524),(965,3416421),(966,3449189),(967,3481957),(968,123707407540383),(970,33249260523574189116170278),(972,3449191),(973,3481959),(976,13134550210374361784388),(978,1008886589873487968),(979,578520570006689967676944960313174677332006),(982,33249445004553216239992870),(983,3481969),(984,810728206269186100),(987,15237573608719084118071),(988,101166143930501),(989,100067639189659),(990,127008023134343),(991,101167352037523),(992,101167352160422),(994,3416445),(995,77076953830054865602134148),(998,4706088545452770078841890384674952),(999,614084758006465190030046634132),(1000,115460348701911729182859374),(1008,75264155684695099590377606),(1009,107598382910851808959569961),(1013,125908377288852),(1014,16912711733),(1020,13429788191944442781740),(1025,99515802632276),(1026,136354073264332),(1030,116558702215221),(1031,1396163716932059167),(1038,1720444885033345118),(1042,125908847075538),(1043,711649014467035166),(1047,12349415584),(1048,12349366326),(1055,262470492037476332793191866412),(1059,1153060607123661005),(1061,139104932913336),(1063,1396163716931960851),(1064,1148541615004549255),(1065,13577366648683569217577),(1066,71939646596776408078729384),(1067,33551491928950896100589612),(1068,1153060607593455764),(1069,4685959440113609506864),(1070,1616852746614145104),(1071,1612358492500041798),(1072,1153060607929000084),(1073,8560316187477793742984),(1075,307042076661112988414421516332),(1076,13577290084191100542993),(1077,37783433336941040001228877),(1078,616553986779243125488627294247),(1079,572017632325533727),(1080,11806488217656794357777),(1081,9408668240540568223906),(1082,959359089606967336),(1083,123314344747336099095494722),(1085,13134545706772720951337),(1087,8744783632610385698964),(1092,1153060607929073883),(1099,14647034586384019038212),(1105,38387379737915387346812966),(1112,1819524075560099884),(1116,896320791733747847),(1117,139650191056927),(1124,139654017433791),(1128,66497561663366597893660820),(1129,1396163716932083743),(1131,12080873597),(1133,1400689311288770615),(1134,123708816728197),(1135,4685936921015491280927),(1137,1333122117302272036),(1138,8560316187478397616260),(1139,1144031413340717084),(1141,136349240836228),(1143,15906668685),(1145,1720444882952609847),(1150,14698602655),(1151,990879889623326867),(1159,108208048167293775457853492),(1166,13208422760010325221414),(1177,1333157305701015593),(1182,139104865919190),(1184,123709488251087),(1190,9335178537559157022773),(1191,14430126287),(1192,1720444885033271358),(1193,14093884498192558907423),(1194,1013431426018943123),(1195,1153045214095073440),(1196,3023205),(1197,1139544861982875868),(1198,3383607),(1200,1098979476296319109),(1202,1860056471401062422),(1203,11437373172956055117855),(1204,3383679),(1205,3137917),(1206,14430101663),(1207,15101255887),(1208,123709958094993),(1209,118211795656837),(1210,9002997513400737833108),(1211,37783433363966486458892368),(1212,16443154556),(1213,123707407458440),(1214,13208364209916567396422),(1215,9003002016998620569748),(1216,9335034403677772824780),(1217,1071983719068778662),(1218,140754200363221),(1219,8781690632659889864870),(1220,12415565864),(1221,123705729646728),(1222,1148557009576796380),(1223,140204713124072),(1224,9003019983564347064416),(1225,2548021),(1226,1148519072331514015),(1227,17181909161),(1228,1153022671890858024),(1229,1148519072331612319),(1230,136904701305001),(1231,9003074083391570215081),(1232,1044962122311327910),(1233,14130642861308592652320),(1234,15503909074),(1235,140754468937912),(1236,123709488251039),(1237,139102516822221),(1238,1153061709319930092),(1239,14899929223),(1240,140202162249863),(1241,120960574963893),(1242,1720444884831944759),(1243,4685968442362444513312),(1244,2629943),(1245,626467786025548770678129852580),(1246,855771350912155790),(1247,81919253839900),(1248,120960574922900),(1249,999886538988011662),(1250,1139531116677685405),(1251,140752589545631),(1252,959359089606295592),(1253,756686656652083240),(1254,1724939137671037008),(1256,16711590057),(1257,136905640345652),(1258,140202162569375),(1259,819737051435286580),(1260,136905573728425),(1261,136349441753140),(1263,1143996227424780340),(1264,136349979156614),(1265,16980549684),(1266,1139511872942481555),(1267,117110337872019),(1268,968383332164452484),(1269,9371954913972309246110),(1270,1121523864993988743),(1271,1153060607929049303),(1272,101167217770643),(1273,140202162667679),(1274,87421711712392),(1275,1720444883154100286),(1276,756693250768879644),(1277,127557107761288),(1278,14430126215),(1279,117111746961555),(1280,4686035992507624718367),(1282,9335178535359395651745),(1283,88521222914078),(1284,13577299093589848334373),(1285,4685936913316292501535),(1286,123709756727431),(1287,123709488152735),(1288,3383655),(1289,1616862093603823717),(1290,1144051206965936168),(1291,314474552821487180410968883246),(1292,116010826260646),(1293,9335052421375286984858),(1294,140204712927445),(1295,1153061707440586911),(1296,123157718237224),(1297,1153045214363123867),(1298,756685010942066728),(1299,217711691776046),(1300,4686036001304657395744),(1301,9335169528160879116508),(1302,1148557009912447198),(1303,117111746961556),(1304,117658213859381),(1305,138552827101237),(1306,10738630801),(1307,1135044011738447958),(1310,1144031417434357813),(1311,1121512867863625780),(1312,136901613240372),(1313,1441221706256875551),(1314,1396185707164614694),(1315,8302034749398522790045),(1316,9408961008051854213216),(1317,16980549732),(1319,101165808459909),(1320,31434358922440823179313160),(1321,98965240840208),(1322,9335178535360133865629),(1323,76171329691790631067287748),(1324,9335151507164830122189),(1325,117111747141780),(1326,1008928926104912016),(1327,122060220457095),(1328,1121524412534521910),(1329,1139548161390157981),(1330,1139528367697477686),(1331,13577299091390624178253),(1332,38387453524886736060530736),(1333,1396185707164639270),(1334,9002839869819446075476),(1335,1026920778988101686),(1336,267426484283635801780595769380),(1337,981902929958592674),(1338,14020088513049064480837),(1339,1098979476430561444),(1340,1008898681346891816),(1341,1139547610023633080),(1342,3547445),(1344,940942028867007175288410570820),(1345,13614134027244725207072),(1346,9482747975546707083364),(1347,4685968442361035096095),(1349,127008694296791),(1350,1333121018595975206),(1352,1098995421161300116),(1354,136901480063140),(1355,136901949841589),(1358,15237582613717973393446),(1361,6715317457704702353462),(1363,8560320698775009263749),(1364,1157562009875103927),(1365,14430126175),(1366,1157563658740170975),(1367,9371909852130196578344),(1368,73752334255292427660927028),(1369,959367336615452819),(1370,98967322140813),(1371,136904768659640),(1372,959367887847833764),(1373,139102516822173),(1374,1134986279256465449),(1375,1135044007711178792),(1376,140754200363177),(1377,101165741351060),(1378,12349243425),(1379,1396146124611698719),(1380,1720444884831887391),(1381,1711436586065633372),(1382,136904768659625),(1383,14899929301),(1385,3023169),(1387,16712007861),(1388,38388006945228844958466096),(1390,1720444885033271351),(1392,122060220801231),(1393,2287643989510319243286),(1394,120960574455877),(1395,1098996520874180756),(1396,136904768790711),(1397,68916594074382001775976583),(1398,139104932864183),(1399,13209264942486424838185),(1400,1720444884832018526),(1403,139650795937950),(1404,1121523316177813670),(1405,123709756727494),(1406,14430027923),(1407,1121530463003279529),(1408,1121522215256899720),(1411,101167217672229),(1412,139654017376430),(1415,136905574113464),(1416,69521167673649961752740008),(1417,69521019982603231002116230),(1418,101166278246535),(1420,4058770141607484588068),(1422,38388006913698149270216735),(1423,21104030009140724628202379155176013868),(1424,1153045213624926303),(1425,9445746396066401747101),(1426,9372081014208897974367),(1427,70427862038360933633769640),(1428,12349341829),(1429,136904701681848),(1430,101167217803421),(1432,13208945174268498165830),(1433,15101001873),(1435,1044962122310688903),(1436,117112082825397),(1437,37783433354957087375491120),(1438,1148557009912365228),(1440,140202833797318),(1441,1040432681274720391),(1443,13208364209916567396390),(1444,1044962121102721159),(1445,140202833797330),(1446,1657385142991847465),(1448,101167351193639),(1449,1148555358832672879),(1450,9408668240540769550498),(1451,8117310574342186369157),(1452,1098979476430561428),(1455,16443564247),(1456,138550680191030),(1457,126454307201126),(1458,138553901416550),(1460,9297978755151536250903),(1461,77380587570812985120686244),(1463,1116978476005171285),(1464,60150848751903525773131908),(1467,130857387729111),(1468,1720444883154198590),(1469,15053020599039849799746),(1472,16846086342),(1473,136905573720233),(1474,77075699505508196780597405),(1476,16980582569),(1477,118209647952019),(1479,1396163717401862163),(1480,136354743525417),(1481,1153061709319929965),(1482,9408956492909435797708),(1483,13208620927739778359397),(1484,108202698242201285109932073),(1485,108202698242202934377373737),(1486,936862535100989575),(1487,9003002017000365400221),(1489,4685936921015491215398),(1490,140202162667727),(1491,1117010918779699359),(1492,1117010919182401695),(1493,1008926177124515936),(1494,108208011408953200889102437),(1497,65893984233300869403254917),(1499,140202162692255),(1501,13134644787616139747396),(1502,13221953669),(1503,126035128849273411945013284),(1505,208915598762076),(1506,127008492937429),(1507,1603340298196131876),(1508,9445881522746920722591),(1509,9298163434072474353694),(1511,1396220891536703526),(1512,13134568226422474448964),(1513,14899929235),(1514,108312969494662),(1516,11363649242107862130708),(1517,14430027871),(1518,14429184071),(1520,7748456757111532191891),(1521,623995532539951397781544075412),(1523,1153061709118554175),(1524,107598235323386771133505541),(1527,1139547059999326365),(1528,9003056068993060438149),(1529,8744747577974843482260),(1530,125906363785385),(1531,31133566412661804285370376),(1533,13208332683068297371689),(1534,7748497032860723172618638663098462),(1535,108207052178212438181470246),(1536,1044962121573073032),(1537,1441205211233591313),(1538,76775977050998992453042334),(1540,122408425186410819356295234),(1542,10957834409676634619940),(1543,8228216247351033626654),(1545,968375087236456583),(1546,981897982156111924),(1547,9297978721614351212598),(1548,1067476821644779680),(1549,267426484136043858984283013152),(1550,127557107327109),(1552,15503966423),(1553,118211594543263),(1554,1044949476047986823),(1555,1044948926292172936),(1556,8560316187477793636484),(1558,14765695109),(1559,127557309087877),(1561,4685909891718528237599),(1562,10738704517),(1563,31132127499066211769253910),(1565,8486452634595120971910),(1566,131407076245695),(1567,9445881522747927675086),(1568,112713230590085),(1570,1040453574143000708),(1571,17614319690372888063741565640026431525),(1573,12987449133546267705376),(1574,1720444885033402462),(1575,11437445230550093045801),(1577,1720444885033345086),(1579,139654017458350),(1581,1396172513025081391),(1583,13208337187768711651407),(1588,1153045213557817503),(1589,68010157747890537750462598),(1591,136903493353641),(1592,139104932864184),(1593,1148554810553540792),(1594,828754701150748712),(1595,15503909011),(1596,101167217770629),(1599,828762948696703111),(1600,14430150791),(1601,968382783885336742),(1602,13577290084191100600337),(1604,16711983288),(1605,128107534762121),(1606,101165741252743),(1607,1720444883556876350),(1608,1720444883556900895),(1610,756691059061342248),(1611,1121496924476006559),(1612,1121526065091354820),(1613,14430150854),(1614,4686036001307274756144),(1615,1121527164602982497),(1616,8265136760400524206236),(1617,1098999269787607236),(1618,140754200338616),(1621,1603340847884836900),(1622,38387195256937462955900969),(1623,9224493560170953719986),(1624,1121517267790217349),(1626,1914090322020401200),(1627,1153045214564941981),(1628,9002898418264070848646),(1629,9187519006129790566568),(1630,17181909221),(1632,14905446623357811671084),(1634,604186074354943536044875022504),(1635,9003056068993060470917),(1636,10671521937),(1637,139102516387973),(1638,120960574529669),(1639,16711491744),(1640,1013431976714281105),(1641,1044961022799421573),(1642,1148545463832297679),(1645,1013430876867518624),(1646,1116992775226917012),(1647,70126147096801536703266948),(1648,1148557009912316094),(1649,139102651064525),(1650,140754200461543),(1652,1134987379641188476),(1653,12349415572),(1654,140754199961769),(1655,9371954915622180765854),(1656,1139548160517644445),(1658,15369674899),(1659,139102651064477),(1660,123707407442068),(1661,16712106153),(1662,12986944728738600058897),(1663,16040902799),(1664,87970863521925),(1665,87971467501701),(1668,7342533810797430243462),(1671,12349341831),(1672,140204713124024),(1673,8560329705975069728903),(1674,1441205210763886623),(1675,999917327125766310),(1678,127008828481671),(1679,10738630791),(1681,224857241853998),(1682,127557309087889),(1683,16711999669),(1684,140754200354951),(1686,1396185707164614678),(1687,1396185707164639254),(1688,9445881521098660233422),(1689,25994783133581884581265412),(1690,136905574121655),(1693,125909182636167),(1694,125908847075476),(1695,125908847075509),(1696,127557308653639),(1697,120960709206197),(1698,97318457409577),(1699,1098999269652856979),(1700,15503909077),(1701,125908376780947),(1702,222108462784558),(1704,9335178535360133701829),(1705,12349145121),(1706,1117016417478754461),(1708,1711436585126027349),(1710,1139536613564719249),(1711,262474118076966323544475885574),(1712,8560329705973257527431),(1714,76473561133181838197891236),(1715,14899962071),(1716,114362498449541),(1717,13429788191944442880044),(1718,17181909173),(1719,88517128732700),(1722,134152700993684),(1723,125906363785364),(1725,981897982156128310),(1727,92369446740008),(1728,1135030815786934396),(1729,1144038015041675390),(1730,1035947774888738918),(1731,981897982156013608),(1732,1148522919883980959),(1733,88521356574736),(1734,88512699531280),(1735,725132871756660764),(1736,9408979012007554154656),(1737,1008892638194090080),(1738,68010268698575905854128144),(1739,981897982155915292),(1742,9371648620262064889941),(1743,13577272069241694453807),(1745,1720444884831682607),(1748,123707407458452),(1750,1013422629388877957),(1751,1148554809278136489),(1752,1148557009912496348),(1753,1824030971037630470),(1754,1148554259522642124),(1755,1148554259388268703),(1757,1117016417277452433),(1759,139104932913377),(1760,8560325195776425787526),(1761,77380661434346622783168670),(1762,9445872502353861918882),(1763,16644276349),(1764,77078245408419437501218975),(1766,1117016417277452494),(1767,574473698252265855907775185030),(1768,314470321581096005162735452204),(1769,2535563671855448907461402672087084),(1771,1873557925105631280),(1773,13577299091390355341329),(1774,15200612569876795883537),(1779,15237582619218283315238),(1780,1657384043480358929),(1781,1144051210187161700),(1782,1720444883556876319),(1783,9335174024054931456054),(1785,3984960646211910934569),(1786,9335173998769787944988),(1787,38387195225416113989263401),(1791,16644194441),(1792,1116980129299652745),(1794,3800484176835083935785),(1795,4685936921012873895977),(1796,9740317738225044078596),(1797,1139544861982810269),(1798,140754200461495),(1804,9187514477237704564838),(1805,136901479891080),(1808,126454307012661),(1812,139104932913333),(1813,50476711721037977019351081),(1814,68010121075103512023670824),(1816,100066027552821),(1818,139648446742581),(1819,1720444883556818975),(1820,123155772080181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbbc31a86a31191 0x107c32382b501ae 0x158c10485950b2e 0x191c0ed82d481af) (w 0x82410f824e8413 0xad400c828301ae 0x35e2b1837e8033 0x35c3ae802f0ef1)) (q (w 0xa0e2b18cd30032 0x295c2bb837f17a9 0x18d422d83d90bce 0x191c15a85630ce6) (w 0xdba141c2830032 0x8242bc803f06fe 0x191c15a856303b6 0xf6c3a542d78032))) (q (q (w 0x642b180d706e2 0x158c66982d70506 0x35e00782b5043e 0xa0e2bc8aa706dd) (w 0x164c106837103ba 0x6432385630b2a 0xa2a16bc0d7001e 0xa0e323828303ba)) (q (w 0x76c10484690af1 0x2c24351834d0c6a 0x8342cb821f05de 0x191c15a85630506) (w 0xb5c06b800f0032 0x8261d68d6081af 0xdbc01f8bd505a9 0x7743b5403f8c8e)))) (q (q (q (w 0xad4150803f0af2 0x35c10480190c8e 0x16a406b83a30ac6 0xfe26f868e8033) (w 0x223206bc507136d 0x3592104c88b005e 0x15d210fc64703b6 0x2442134c64504d2)) (q (w 0xf6a141c901005e 0x22ca150c0ef01fe 0x77a16bc6df0642 0x3fc14542e387d2) (w 0x169c2c840ff81de 0x185459886ac861b 0x142c2ad43138cbe 0xdfe31b893c86df))) (q (q (w 0xf7a1edc63b1c19 0x41c08243df8a1a 0xfa631f8a58820b 0x4b2056c6b50159) (w 0x1ad4430412d8c76 0x116e29186908827 0xd201fc641007d 0x16f42ed40358c76)) (q (w 0x10862b1842088d3 0x162a2c8c3d50ea9 0x16843bd458b8c8a 0x39631c80e48b27) (w 0x289a2dec30111ad 0xdb400445db9786 0x19be5e3870c8013 0x32c06182770161))))) (q (q (q (q (w 0x9de20281688163 0x23e2276c3d509d9 0xf0a339c909005e 0x3041cf85ff18ae) (w 0x180c0ba45ff8b5a 0x5a2301c2430492 0x1984565469189ba 0x1c362d48cc68d47)) (q (w 0x1d562b185a91341 0x32da391c0910e45 0xce4070475d8996 0x21862898d908ef7) (w 0x2aea079c0f31a8d 0x54c2ac8d850942 0x23ec49a86b509ba 0x3612250c90b005e))) (q (q (w 0x12842a588890866 0x23ec49a86b5108e 0x224a250c90b005e 0xc1c2ce87d3006e) (w 0x249449c89851592 0x298c056898d0cbe 0x11d4456837f01be 0x12842ae819d1076)) (q (w 0x23ec49a84dd0d6a 0x24d4209890b005e 0x2b6485802f11f6 0x1b9a183c3451b09) (w 0xc1a1a2c6b509ba 0x27bc26e83450872 0x2b649a80ad0d6a 0x88206bc33f01ad)))) (q (q (q (w 0x274c04642218332 0x288c635408d80c2 0x347a183cd81087e 0xb0c0d083070216) (w 0x360428784ae860f 0xc7c41043458342 0x1282257c4d70943 0x1fb2167c3f5059e)) (q (w 0x16ac228847101f6 0xc0445a863b02a6 0x6942504153825a 0x12bc16781530943) (w 0x54e0968301116a 0x24b444d8e07126d 0xb3e2d985b90b5a 0xfdc22d8d670b55))) (q (q (w 0x144c35985590ab6 0x116e359808d0372 0x2e8a257c7ed0119 0xbac17481e9065a) (w 0x237c49b454b85f2 0xe4c277884316be 0x122424389a91296 0x18e4496862508b6)) (q (w 0x2ef447283ae924f 0x69443183cd0456 0x333c0438ceb0aa6 0x25e42be8abf0cb6) (w 0x226c2dc863b0c72 0x1e44592422b924e 0xe4c396876d0906 0x36bc4a582571a5e)))))) (q (q (q (q (q (w 0x16e44e986390c46 0x233431d8903088a 0x24dc55f8913133a 0x8ae44d89270456) (w 0x2ca43b585c70fd9 0x210c46f89371a26 0x252c1c984ef0a9a 0x122424389a90cb6)) (q (w 0x152c49b43af88b6 0x1e445b48b25133a 0x244c56086b31296 0x18e449685b9075e) (w 0x188c312862713a6 0x8ae44d822b157e 0x2afc11589d91135 0xd161a28a1e875f))) (q (q (w 0xd14183875d1b01 0xc1e50f851b011a 0x145c28684d30b55 0x156a1a2c55b0aba) (w 0x1aa4352865b0b82 0x2340dc8c730c42 0x12840a983448a97 0x12840464153811a)) (q (w 0x136c1e086e6868b 0x145c28685ab095e 0xd1432d812b0a96 0x38c073809c8943) (w 0x1c2c65e892d17b2 0x234c393872b0e3e 0x128417d88cd0556 0x2341d788ed127e)))) (q (q (q (w 0x54c481845b1226 0x54c183884282a7 0xc1e26d87ec82a7 0x22d46c085ab0aba) (w 0x1d743f6445b8602 0xc0445a845b0a1e 0x25ea22dc1a118d2 0x116e22d865b0782)) (q (w 0x12ba057c0bd015d 0x143c28c85ab09b6 0x68422d855d0ab6 0x23345898486817b) (w 0x26dc09b891309de 0x4ac0c2833f01ae 0x2f4421821510fa 0x252c2f58ca5125a))) (q (q (w 0x2af4290893702a6 0x26ba22dc3af1666 0x26dc48984a189de 0x17ac0c2833f01ae) (w 0x54c4a5845b0256 0x148449b80bd1086 0x116e1d78b33157a 0x157424d84ed0a65)) (q (w 0x2342e381b90ab6 0xee4039877115fa 0x54c22d807d0782 0xf0632d812d017a) (w 0x14c49b8d290fc1 0x8543118639125a 0x37b449b4053919a 0xe4c0298ce508b7))))) (q (q (q (q (w 0x2da459284450906 0x1cbc3ed872d0eda 0xc0445a891312ce 0x54c4a58347075e) (w 0xbec46680bd1086 0xc2422d40538782 0x1cbc3ed80531206 0xd1c4898b2512ce)) (q (w 0x2f442181531296 0xc0445a82fb119a 0xc1c2d540538782 0xd142ad836f0a22) (w 0xf0418088b500a6 0x2f437387ec817b 0x2f61e08301116a 0x6e42ac850b1b01))) (q (q (w 0x14c1e08301116a 0x2b842d54153817a 0x54c2a183f71ace 0x3602029c053017a) (w 0x2ca43b840bd8eb2 0xbec687813d02a7 0x19a456488cd0cbe 0x1ff40bb873512d2)) (q (w 0x153c1d78439087e 0x1acc4a585530a92 0x1fb4219891300a6 0x343c0a940bd817a) (w 0x2a41ad413d85f6 0x4e411089c302ca 0xb0c3b88d1f0216 0x4e43b240a98282)))) (q (q (q (w 0x2a40058b290502 0x10e421f8141027a 0x15242a786b31b02 0x210c21980530aa6) (w 0x2ba054c45d017a 0xbb40c1864b162a 0x210c17d8e1b04fa 0xcb419c833f119a)) (q (w 0x15242a786b31296 0x33a2057c0530aa6 0x4ac0938b2901da 0x42e03080bd8602) (w 0x14c2a980af0152 0x11344d289368153 0x1dc422b848709de 0x14c359894b075e))) (q (q (w 0x344a057c07300fa 0x17343d341399a3a 0x17ac0f882991146 0x1cac49681418b46) (w 0x4e449b8c4f1c0e 0x194407580f70ee2 0x4ac092864d0eca 0x252c19c81b9075e)) (q (w 0x2be05780530d66 0xf2c07583a70ee1 0x210a09ccc35024a 0x1c144aa866911fe) (w 0x18c03982250ee2 0x16943f68c350272 0xa644968591038e 0x6e4054845d075e))))))) (q (q (q (q (q (q (w 0x252c0578913059e 0x2342057c0530d66 0xecc1cf852f12aa 0x1cc09087710fc2) (w 0x158c3b28bf10272 0x85405786391912 0xb6416180a9075e 0x1acc4a582cf0372)) (q (w 0x18e40a040a980a6 0x313c703872b125a 0xce416780a9126e 0x14c359894b075e) (w 0xaf40dc813c8153 0x4f2057c2fb05d6 0xd8c3f681850b8e 0x1c2c39d82fb0532))) (q (q (w 0xebc05781e9151a 0x4f2057c769125a 0xba442182bd0342 0x252c057832d067e) (w 0x233417d80530d66 0x35c48940a98152 0x24dc4218a5f0bd6 0x8344bd81850a9a)) (q (w 0x3f43b88059162a 0xad45ac82eb01da 0x14c14c86b31296 0x18418089d3075e) (w 0x349c49b40af8152 0x1cd44ae8a1115de 0xebc14c818506c6 0x233419c80a900c2)))) (q (q (q (w 0x14c359894b015e 0xd2054c0a90216 0x24b465689371b02 0x234431784510aee) (w 0x3ec26b847104ee 0x194446688b5034a 0x4b417d83010eca 0xa6405489030c76)) (q (w 0x85402986b31296 0x17ac09b4053875e 0x2be0db8a728153 0x42e22884c71049) (w 0x26bc096c6a105d1 0x16b431986511626 0x4e60298946826f 0x4f607e80ed0ee1))) (q (q (w 0x50609c848d1241 0x33a20a9cc5b0bc5 0x4a415c818380fa 0xe8c69241b985a2) (w 0x114426389b28443 0x134c08089c084fb 0x4e609c89208503 0x60a167c301128d)) (q (w 0xb3c080812913ce 0x3f40768b708307 0x27444a342cf856a 0xd1605f81aa860f) (w 0x251a1adc4571695 0x4dc59340bd817a 0x35b456b8301056a 0x1e4c2b986be86df))))) (q (q (q (q (w 0x2b8c39f8047021a 0x210c19b836314a2 0x11e0c287fd033e 0x2cc0d580f90371) (w 0xdbc46681f1008e 0x158414c887d0d72 0x24b44bc8b0f126e 0x35b402983011912)) (q (w 0x244c4a38ad70b3a 0xc1c44d80bd0282 0x6e2023c1831206 0x1ae402389b1027a) (w 0x14c1808d6d12f2 0x60c48181411226 0x1ae41844047928e 0x19fc33b86d70167))) (q (q (w 0x2f645288b3115a 0x16b4517862f04d5 0x229431d89bf1562 0x15a209ec4c11012) (w 0x4f433f41b992b2 0x22cc45680bd0512 0x2ce33b80b2817b 0x4f60a589bf1991)) (q (w 0x28bc1c083c70209 0xa261d38c2484d7 0x7a403183770145 0x16641e583c30abe) (w 0x30542fd839f19aa 0xa240828035099e 0x10bc3f385ad04d6 0x19fc2e785a5084e)))) (q (q (q (w 0x229a051c8a51166 0x150427784f9178a 0x26fc5174105831a 0x13bc35685fb182a) (w 0x300c0ca832d0a82 0x20ac2e5813d0fce 0x1cfc0a588a5020a 0x184c3d987830f6a)) (q (w 0x28c59d865f0532 0x1b5c45480b311ae 0x173c2d288a5017a 0x22b445982990cfe) (w 0x88424688a68147 0x13c454842f0fce 0x22cc05185ad084e 0x21b411140b3915a))) (q (q (w 0x227c031807300fa 0xe8c3b08c770792 0x19e41bb848d114e 0x13c45484b91676) (w 0x1e2c3da870f0b5a 0x169414c86130f56 0x28c059867f0b9e 0x1c62051c8ad1166)) (q (w 0x16941b388530bde 0x2292059c6650cc6 0x2f625584b907da 0x2e64082ca410761) (w 0x28c2b0879b11ae 0xddc1e283930fce 0x193c2138de914a6 0x22a42d2867f0b9e)))))) (q (q (q (q (q (w 0x2ca09ec8b3009e 0x1f2c05e8acb064a 0x28c4578377027a 0x193c21488d70532) (w 0x22a42d2867f0b9e 0x1a2059c8b3009e 0x2e6411181c90096 0x4142b081f10b26)) (q (w 0x1f2c15183d30dc6 0x1e243c7870f1422 0x1f9c0598bd10f26 0x193c6f484290856) (w 0x28c2d288a1115e 0x13c45488d70532 0x1a633f85cf1166 0x235c3f38a5304e1))) (q (q (w 0x11ec12340b38cfe 0x1ab418985e9081e 0x306c2ed84ef0e86 0x1b940ca832d04de) (w 0x22dc32f80b3085e 0x158405e86a31596 0x13c45488d70532 0x1f143da873f1166)) (q (w 0x2f441bb87a91422 0x28c03487ab0f16 0x2ce2d2867f0b9e 0x194432f8be705b5) (w 0x2f41e48acb079e 0x88c2f4839300c6 0x22dc0f8852d1732 0xddc059890f1482)))) (q (q (q (w 0x1e2c3e28a1117a2 0x1eac3d4872f0e1e 0x22a446b80690f6a 0x169414c88b3009e) (w 0x28c2b0867f0b9e 0x17bc0f6858480d3 0x12e423388a48147 0x2f603488aa8167)) (q (w 0x18e467d41058b66 0x8fc1098236827b 0xe941c281e704b6 0xf2c1e686250f9a) (w 0x21c67d830303c2 0x2f4c3b541e78b72 0x84c29388b68427 0x1841c983a50d36))) (q (q (w 0x189435c86528427 0x88624584890a4e 0x8841d182131159 0x4f416c81e68427) (w 0x18433b821283cf 0x13f40014213809e 0xc641518391064a 0x12e43e28a111836)) (q (w 0x321445287ab0f52 0x115c2b0859f0ce2 0xe941d1876b115a 0x1842e788a1115e) (w 0xa7402788a9032a 0x88404389fa8443 0x22ac2dc82131056 0x1421383e3027a))))) (q (q (q (q (w 0x79c21d87e707ea 0x160c19288568443 0x1f1450882a30632 0x167c64287ab0f52) (w 0xf2445683930ac2 0xa74110807f03c2 0x79c21d83f50fce 0x13c45488a107c6)) (q (w 0x4f445585cf0b72 0xc0c6e741e180c2 0x22dc32a8d6683cf 0xe8c53988ad0d36) (w 0x4f4455884d0726 0x79a110c1e100c2 0x195435c41e78afa 0x188c3178653090a))) (q (q (w 0x96e02780610cee 0x95c2fd82c90021 0x79c456825b0182 0x8841e483890082) (w 0x13c454800b00fe 0x78409e85b905b2 0x119c0888b1c8083 0x1842778655116e)) (q (w 0x29ca03fc04f1152 0x20ac03f848b1ace 0x22ac0f080410426 0x1062dc884d027a) (w 0x13c45480b300c1 0x2aa435086b880ff 0x2e0c6768625090e 0x18433b8041113e)))) (q (q (q (w 0x1e0c6254041809e 0xe0c39e83c30167 0xa6445583630b66 0x1fc02788a900d2) (w 0x63419b80411106 0x22a432a85271056 0x1ec2088c4ef009e 0x244620843b0526)) (q (w 0xa64521413d8e8a 0x20c09e849d1056 0x1f9c46b8afd0346 0x2b743ed873f10e2) (w 0x22a408888b709de 0x1044418061009e 0x4f63b480bc8223 0x44444f80411106))) (q (q (w 0x4dc31286568223 0x4de17d87610912 0xf32096c12d1c19 0xe0c031873d0166) (w 0x22ac52883630b66 0x168c0f880690532 0x227c19b83a3115a 0x104441807f027a)) (q (w 0x63432a811109de 0x13c45485271056 0x2ce31c80bc80d3 0x3ac0b1840302c1) (w 0x66461a87b1026a 0x4441d2806111ae 0x4f6034804f0e8a 0x19ec4be85d90bed)))))))) (q (q (q (q (q (q (q (w 0x1f143cc8319064a 0xcfc4a887d30faa 0x29cc24e84931056 0xe8c45685a1027a) (w 0x220c03f88a1109a 0x4441c984ef0082 0x18403488b70cc2 0xe940418d0880ff)) (q (w 0x1f6c39f8870827b 0x290409e8add0fce 0x1fc4558c890b7a 0x13bc0888069116e) (w 0x18402788a9109a 0x122a034c0411106 0xe2c376407f827a 0x115c355837314e6))) (q (q (w 0xe942438d670c5e 0x18e4034884d0916 0x10444180bd0b66 0x1467d858a8083) (w 0x18ec2d98387079a 0x12344544005817a 0x10445388a5009e 0x9841fc82e280d3)) (q (w 0x14bc64c8a5707ca 0x1ec46a580bc8223 0x26fc002807300fa 0x22a44c4848d114a) (w 0x1602088a7009e 0x1408280b30cb1 0x220c63780688083 0x18419380050082)))) (q (q (q (w 0x36c3dd8634800b 0x13e2f082688083 0x25a41ba8bdd191d 0x1a6313868e80c3) (w 0x1592059c3350d91 0x2bc5a040bd87ba 0x1445940db9ace 0x4161f58a74800b)) (q (w 0x14181884b1465 0x1fc20b0c5ad15ae 0x6140d183630db2 0x8c067809c83c3) (w 0x2574044870905ba 0xa6439a87370e72 0x27615583390b4a 0x8940f7856d1c11))) (q (q (w 0x1c84385878f043a 0x235404e83631486 0x1b3437081c70b4a 0x243419c82991a9a) (w 0x1b84704409d855e 0x7bc11282af1a9a 0x71c2d28299043a 0x46c4c981cc819f)) (q (w 0x1c2c06780010046 0x71c2d2818d0e42 0xa641558d4d0d9a 0x6157890d0672) (w 0x17c44b48b790489 0x41b189b70e6a 0x353404e85d11812 0x235448682af062a))))) (q (q (q (q (w 0x5a000c3390532 0x240a011ca0d1282 0x18946ba409d8976 0x46e0cc8838819f) (w 0xa2a0e6c5231729 0xacc15841e78f7a 0xad41798ab88427 0x244c0a08902843b)) (q (w 0x96e28e80bc8443 0x55a06cc62301b1 0x9a61458ccd1846 0x9ae63b83a30c01) (w 0x30d409280730515 0x9c628e8d6684df 0x2702149c0eb0515 0x343c14542a389a6))) (q (q (w 0x2b9a158cc7913e2 0x2c42171c6491972 0xa2c15e8c7708ae 0xc1e687882f1652) (w 0xc4e25c84c11021 0x179a025c04b0731 0x18e42978577071a 0x2caa19ac5a70ac6)) (q (w 0x77c19a43678606 0x22fc24688bc866b 0x13e0278d7a86eb 0x13c1ec838714ad) (w 0x10040ac404f8ac6 0x13c66283350bce 0x18e435c813106ea 0x169c2b183670a62)))) (q (q (q (w 0x23442bb404f9182 0x69426b80fb04ee 0x315c20d820e82b3 0x158c42a84211612) (w 0x9de29886b30b4e 0x306429980bb02c9 0x179c1ea83d90802 0x9dc11f8cc5080a)) (q (w 0x1acc3b281a502b2 0x169c2b18639009e 0x13e1b38b2b0a62 0x2cac02782c31481) (w 0x2992027c3671976 0x13c1b3845d1976 0x17fc17e8d7a8177 0x263c2b1838707d2))) (q (q (w 0x13c35a88c10b4e 0x13e05d88bd0a62 0x2ee302823f1989 0x13e02785a715d1) (w 0x24820acc6b513dd 0xbc483427780a6 0xd7455682e4866b 0xe8c18182c5132e)) (q (w 0xd9e4ce88c10b5e 0x23041b3848d117d 0x18dc1624367933a 0x22f21b3c36706eb) (w 0x26742d78367159a 0xe36190800486cf 0x36fc46683af95ae 0xd9e1b3899d0b5e)))))) (q (q (q (q (q (w 0xece66680f30515 0xf0671883691059 0x22ec33743c79486 0x1e2c39a8969001a) (w 0x71c2d283c10e6e 0xf1c4678321119a 0x263c46088cf09ee 0xa6400785ad1b7e)) (q (w 0xd9c4428321119a 0x22fa1e0c04f1186 0xf0652083c11a92 0x85a1e3c4dd0d19) (w 0x29021e7c8bf06ce 0xf3c01781410642 0x2c3a1e0c3c1117a 0xe340a040d981b2))) (q (q (w 0x18f458743cf805e 0xf3e1e083cf07d7 0xd9c1e780d9117d 0x82c45e40d98782) (w 0x33e206cc3c101b2 0xc9438c436781f6 0x1452083ea8783 0x171c14543cf8642)) (q (w 0xc7c40b43f59652 0x100e19388168803 0x103e408802f1025 0xf3e1e78dbf00a5) (w 0x36220dc5cd0129 0x124112442185f6 0x1cdc3838363151a 0x12614c85a5038e)))) (q (q (q (w 0x1a7c2d683a304ad 0xd7431182e50cb6 0x95e2d68b0f0746 0x95a172c6af1791) (w 0x13e02784210416 0x1c921aec0770515 0x88222dc0fb0346 0x13c10583211096)) (q (w 0x1234445404f8842 0x13c1f580048417 0xfac1c6404f8842 0xfac425892087d7) (w 0x2642027c04f079e 0x13a1e7c9210c6e 0x386a027c0d905f6 0xbd206cc083033e))) (q (q (w 0xf2a17ac0050c7a 0x9fc02c842198ae 0x13c16c8af90fc2 0xa6442944678ac6) (w 0xbc1908140893b 0x12be6938005122a 0x12bc22e830304ad 0x2a2c6c1834284af)) (q (w 0x12bc1d182571246 0x12bc02782d9042e 0x89c100842084af 0xc346448cbb0eaa) (w 0x12bc2d683a304ae 0x2412100c04f05b2 0x12113c20106ca 0x16b456b8453147a))))) (q (q (q (q (w 0xe3212bc201120a 0x3d416a430d9a4e 0x1bc3ba40f58572 0x71c04c407980f2) (w 0x11c406f89df0556 0x16942af84cd0687 0xddc3a584510d72 0xf2421a8423087e)) (q (w 0x18ec02783a70512 0x5fc49785ad0612 0x227410089050286 0xbf435c4289844e) (w 0xe241e68423087e 0xc242d682890516 0xa2612b8201120a 0x30b41fb854f0881))) (q (q (w 0xf241d3839f0516 0x153c35c42fd879a 0xb5418f80048843 0xadc41180c10c62) (w 0x248c21084cd09c6 0x50c31d854f08d6 0xe2414583a70796 0x95c184828905fa)) (q (w 0xade10089050b5a 0x304317855f0685 0x18ec22085a50832 0x22740a1817f125e) (w 0xe9c1e5838106ee 0x89c17e83890516 0x16b412b804f0612 0x248c15b8201120a)))) (q (q (q (w 0x6e432742b78512 0x1d2c2d285cf0abe 0xadc6df843300a6 0xa2c1d383cb084e) (w 0xa2417e83770712 0x5fc49783090b5a 0x227410089050286 0x360a0bfc257044e)) (q (w 0xdca0dcc54f05ce 0x30b4113c62f166e 0x1dd2144c5ad0ce2 0x166404d80590062) (w 0x11042ff84190c5e 0x6e4491828907ee 0xc2444083b7077a 0x1e410089050b5a))) (q (q (w 0x1dd2018c25702fe 0x16b41e183a700fa 0xc6018825702fe 0x5fc018838908e5) (w 0xc6100890504ae 0x494681806b06e5 0x1e2c3e28a8080d7 0x18ec65140798b9e)) (q (w 0xc84045800482ff 0xd941ba89028117 0xdd413b41b98116 0x12340b0408b8116) (w 0x22045c08b0372 0x34bc53582c700a2 0xaac19c872f14fa 0x22c5af82c48013))))))) (q (q (q (q (q (q (w 0x22e19a88f680a3 0xb6442a8b0908cd 0x5862d38563009e 0x3416e821305c1) (w 0xce401841b985b2 0xc8413b4201809e 0x95e31b8ce48427 0x35b4002832104ee)) (q (w 0xade35782128513 0xa2415b8d270009 0x9da100c2010513 0x35b400242b787d6) (w 0xa2435c8321058b 0x2b5c00242e78cee 0x7c113812485fb 0x3ec27181ff1576))) (q (q (w 0x234c40a85f5106e 0xc7c18a831d14d6 0x2e3c47b8ad7000a 0x246c16c800d005e) (w 0x234c6b7401f809e 0x1418f804f003e 0x1ac04b401f95ae 0x6140b48bf30076)) (q (w 0x7c4ae873506c6 0x11bc3158cf107fa 0x3ec27180f31576 0x2b5c002831f102a) (w 0x223c01788f70b5a 0xb6410b401f8c6e 0x7c483803b809e 0x7e44782990062)))) (q (q (q (w 0x9da04bce290009 0x14414482e7003e 0xada00fc201001e 0xe320ffc01f1b7e) (w 0x9dc0ff82018602 0x2ff200fc01f1b7e 0x1c7430a855f12d2 0xddc06f8bd90132)) (q (w 0x13c155867108e2 0xb8c0024099838e 0x16b456b811083ff 0x4c41c385630c72) (w 0x4c6028803a8223 0x29a113c45112e9 0x2cdc5a440a7873e 0xade32f8b3a8513))) (q (q (w 0x2efa171c19f024d 0xc0418742e7960e 0x24b45428256861f 0x32ec349830d04af) (w 0xcd6028804f05b2 0x1444c781110441 0xcd412b85a7061a 0x2ea088c693061a)) (q (w 0x169c2b1863915ae 0x16ac07289808177 0x95c1f486b884af 0x32ec2988467083e) (w 0x13c16c8563193e 0xc3400f853500a2 0xda420042578b5a 0xbc61988f91072))))) (q (q (q (q (w 0x7c018804f001e 0xc344968299000a 0x16b456b82571122 0x242219ac0510222) (w 0x2b5c12b8335042e 0x14402782d90b5a 0xda434042578222 0x30cc47c8e291072)) (q (w 0xa640988909005e 0x144007892d1122 0x444018804f061a 0x39452b4131803e) (w 0x39631c83d9070e 0x332414c8701136d 0x35427782a7137a 0xce429a8caf1436))) (q (q (w 0x82458785e90062 0xb6433680411192 0xf7405d8685009e 0xa14124863919ca) (w 0x2b5c072822102c2 0xc3412b85630b4e 0x4c464f80510222 0xc7c20740d5803e)) (q (w 0x1c3401e8ab502ce 0x1a1406a845906e6 0x88433680bb0082 0x2b5c1d3800501ca) (w 0x3c16c8ce508ce 0x444027830d00a2 0x158c31c825707ba 0x7c0988c9f0b4e)))) (q (q (q (w 0x13c16c81311976 0x13940b4403d80a2 0x2ee18780048083 0x10ac62340d58346) (w 0x91430a86130ad6 0x1ebc5bc89b511e6 0x17cc2f889690f16 0x1cd439b873b0b7e)) (q (w 0xb640068363136e 0x2232072c3390532 0x114404c40018002 0xf400f81b31b2e) (w 0xc2435780310c76 0x2662d68ad7000a 0x2641c0843b0799 0x7c38080830a02))) (q (q (w 0x3ec1f040998b5a 0x3940c280991576 0x159c00f85a5063e 0xc243578031007a) (w 0x13c2d68ad7000a 0x5c20c80c08133 0xecc3178381006a 0x2aec1f680fb044e)) (q (w 0x18ec2d6801f09c6 0x1402880990afe 0x7c27b85ad15ae 0xd618486af0062) (w 0x1401a8d490001 0x13c357803115ae 0x16b401e801f00a2 0x303454640358612)))))) (q (q (q (q (q (w 0x166404d81e906ee 0xe7c2fd862f0abe 0x89c51785ab19aa 0x169418f882101f6) (w 0x11c00281c70d72 0x18ec18480351136 0xc3400f853500a2 0x88201ac5ad007a)) (q (w 0xd418680510076 0x3060d18a348133 0x1fbc2d2819501c9 0x4104802f09ee) (w 0xd401e801f042e 0xc4028804f05b2 0x604c85ad131e 0xe9c684401f8182))) (q (q (w 0x3c00f808310c6 0x401a803d0ace 0xec20740018b5a 0xd40288001063e) (w 0x604c80970132 0x15c200fc17d185d 0xc621c84330616 0xd61d38b370791)) (q (w 0x226a01dc01106b1 0xc9c409403d9afe 0x14600b8674809f 0x25e26d89550996) (w 0xb72028c01b00a1 0xce430e861711b6 0x4461438ae28133 0x14201dc0170075)))) (q (q (q (w 0x18dc252868b0936 0x142098c66b0d5e 0x1420b0c4d109ca 0x25a0bec4cd09be) (w 0x2ae35986f10156 0x6ce4e8838d00a5 0x6ca10bc3271045 0x94c45841b38cba)) (q (w 0x314c655860d0e92 0x25a43c687af048e 0x1f0c3e487cb18be 0x284c2b086a312ee) (w 0x19842cf85cf0bd6 0x94e4e88004848b 0x222210bc1a5042d 0x10ac20e42578d6a))) (q (q (w 0x167c56589770f86 0x19842b085eb0b9e 0x14e442e837a850b 0x207418d8285097a) (w 0x173c330859f0ac2 0x72c58c42858bd6 0x1ae20e5c2950ba6 0x1a4c0d989971712)) (q (w 0xc3622a84888613 0x2aa187c1f111c5 0xc6e447857f034a 0x1e12059c32f0165) (w 0x1aac56b8dc10016 0xe1c2d980010136 0xc844e5409b99ea 0x11dc44588490136))))) (q (q (q (q (w 0xbac1a88210866b 0xd0e3ab82bd05d2 0x156421c850b1b0d 0x11c21a8c9570aba) (w 0x19b4266864103f6 0x428680bc83f7 0xd662248004817b 0x1a8a1b2c59f1775)) (q (w 0xa16142837592d6 0x154209fc4cd027d 0x11b443a83f7074a 0xdee1c0844f17c6) (w 0x30b21c4c0fb145d 0x2584002415782ae 0x174c504856a876f 0x224c0008898877b))) (q (q (w 0xf861138e2c8787 0x326a1f5c3870b15 0x26cc00244018726 0x107e07c838c883b) (w 0x61468744219afe 0x41e08380048847 0x110633b803d0642 0x1126138894f1b0d)) (q (w 0x224a22cc6b31ad9 0x227435b85eb0002 0x27cc3158d3088cf 0x122c02f8c3a88db) (w 0x2622239c4871a2e 0xb44002449b8642 0x9e40d1803c895f 0xcdc173873706c6)))) (q (q (q (w 0xdbc15888850842 0x22442cf889b1092 0x63400088931912 0x22744f98829071a) (w 0x221c6448891050a 0x11dc0008893112a 0x226c24d889b0972 0x108424d812886df)) (q (w 0x222c1b784570d56 0xdea1b7c89b1092 0x2a441ec853501f6 0xdee1b7863b089e) (w 0x11744c48a5b14d9 0x226c4e480050c76 0x121c6c89b0642 0xe3410540f981f2))) (q (q (w 0x361a105c37b111a 0x226a1bdc8fd12da 0x2a5c002438d8842 0x10860cf8d0087b3) (w 0xdbc105844f0891 0x11262928d868417 0x227422182451121 0xdbc39984ab0416)) (q (w 0x224c44d889508ee 0x12105c38d0002 0x262409342458572 0x18ec4c4897e8573) (w 0xbec63f436f800a 0x203c03c87268887 0xad459c888506ee 0x167416882a90c66))))))))) (q (q (q (q (q (q (q (q (w 0x12ac19a8891156e 0x1431e898906de 0x20a4190848d1116 0xcd6190889a85a3) (w 0x5ac4fc83210571 0x82c44682d10296 0xae601e889b071a 0x3a2168c2fb08e5)) (q (w 0xc0400240e98312 0xb4e16980048603 0x12080c1010009 0xb3400242d585aa) (w 0x40e0818004859b 0x12076c0ed0009 0x18f400240fd81fa 0x11ce3248004871b))) (q (q (w 0x1224dc6470009 0xbcc00241d583aa 0xad615a800485e7 0x120ebc1d70009) (w 0x77400241db83b6 0xc16161830483bb 0x7920efc2c303bd 0x25e400241e58586)) (q (w 0x130653b8004897b 0x12266ca950009 0x2d6400244ed9672 0x14065aa800489fb) (w 0x12078c0f10009 0x34fc002450d980a 0x14665c580048a1f 0x12290c8030009)))) (q (q (q (w 0xb0c66f45258da2 0x14be4b980048a5b 0x12298cd430009 0x27c400241ad835a) (w 0x11d623a80048a67 0x12084c1090009 0x2e14002444b8896 0x15265fa80048a87)) (q (w 0x122a5cb2d0009 0x2794002410f821e 0x15466bb80048a9f 0x122a9ccd30009) (w 0x29b4002438f871e 0xfc61f880048ab7 0x122afc7770009 0xb0c66e45658d2e))) (q (q (w 0x15b634a80048ad3 0x101a2b8c6df0009 0x87c00244078586 0x6600c8004843f) (w 0x1213ec27d0009 0x11c00245738f82 0x60e0c18004808f 0x12167c2cf0009)) (q (w 0xac4002421d843a 0x130e26180048563 0x12067c0cf0009 0xa0400240f581ea) (w 0xb9e17380048503 0xfaa2bbcb9f0009 0x116400242c38586 0x240400088fa800b))))) (q (q (q (q (w 0x4ac03984c287d7 0x1cc3bc4459824e 0x293c093812b01d6 0x15842f582468987) (w 0x133c2708050848f 0x2c541148210899f 0x242a114c12b05d6 0x1b6a2c1c3eb005e)) (q (w 0xde403c458b8866 0x1f146ac8dd30006 0x127c0a240798b9e 0x2c8c6e6855c828b) (w 0x379a24fc9571aaa 0xc641e0459189ee 0xe8c6b4826a8783 0x16662278ba484d7))) (q (q (w 0xf5a2d3c3231161 0x320461680ef001e 0x2bec00b42a38546 0xa2a00bc3a512de) (w 0x30b4151844f0046 0x8c3ac801a8047 0x8e22782a31282 0x131c227894100a1)) (q (w 0x29ca011c02309a6 0x49a151c4c909b2 0x502263cd0f0a42 0x139c5bb4141805e) (w 0x1366464859a8993 0x2e8a2d5c0cf090d 0xf5a1a3c4ff068e 0x36c21ebc0f701d6)))) (q (q (q (w 0xce405445ad8c6e 0x16be35a8a328153 0xc8440983c71225 0xf1e6f985cd063e) (w 0x28ca2dec3010251 0x16bc1e388bf15da 0x2424000890b111a 0x22321e3c9110366)) (q (w 0x448581b30152 0xe3463989151212 0x284c5cb41b38602 0xbd448982eb0b3a) (w 0x6cc45f8aed056a 0xc041c68c73122a 0x2444000890b078e 0x129c48e41b39212))) (q (q (w 0xce407083c78c32 0x3843cd891c894f 0x29ac2f580e18e56 0x7c43bd45af8672) (w 0x13c07c84fc8b83 0x22fc17d83210b8f 0x19842d185eb0b82 0x1ad43598913122a)) (q (w 0x4485888d197a 0x172e48881b30c72 0x18e42e5830315fd 0x24420d9c9110366) (w 0x2452129c32104a6 0x24441818d110612 0x1cd2129c2531226 0x6cc4838871153a)))))) (q (q (q (q (q (w 0x242c129888d03e2 0x2a1a184c9110002 0x17ac129888d09fe 0x241c48880011216) (w 0x22fa2e5c1850366 0x23470689090676 0x2234000890b197a 0x1abc335837f04a6)) (q (w 0x244448985cb122a 0x176664489088b97 0x176e2e586771465 0x241c19b81e1009d) (w 0x448585a30366 0x94c44682991222 0x22fa0f0c5cb0b9e 0x19dc51b81e10b8e))) (q (q (w 0x17642e589110bb6 0x172c48882011222 0x20d40cc804e83c3 0xc7c180404f83c2) (w 0x20d40cc88131222 0x17ac715420183c2 0xbac2ce8909085e 0x241c15a8d350ed2)) (q (w 0x1fc4129888d0366 0xdfc0f08835033e 0x244c1008d11122a 0x2444000890b009e) (w 0x42d1890a8b8f 0x172e129888d1222 0x186c1598d331731 0x2944522806500ce)))) (q (q (q (w 0x13ec4ae8a110b96 0xce443883090e6a 0x23542e388bf03e2 0x6cc48380011216) (w 0x67c3f88297030a 0x78441a8253111a 0x244c1008d11122a 0x204c18f8911009e)) (q (w 0x13e0f088350332 0xbec02784c31461 0x32f448840679222 0x4485833b1212) (w 0x22fc1bf8253111a 0x2454357866b00ce 0x22fc0f885af1222 0x2444000890b00ce))) (q (q (w 0x168c5198253111a 0x223448880011216 0x13c22c406784a6 0x13e48880670602) (w 0x19e0f880e1189d 0x12ba03ac24500e9 0x3ec3f540e1848a 0x78619089468367)) (q (w 0x34f40f084e304c5 0xf342d983a10542 0x33d43558387078a 0x77416a4201801e) (w 0xe8415083710402 0x1aac1e286330c8a 0x8061c38cf5001e 0x138426f8dc70305))))) (q (q (q (q (w 0x114401d85b30a1e 0x1aac1c383cd0402 0x1fb20c1ccf5001e 0xec0c184e109be) (w 0x94e67a84510402 0x101c1f685dd0fd9 0x80401d818304a6 0x18bc1c38645098a)) (q (w 0x13aa0c1ccf508a2 0xcac40f420187ee 0xb0c2d98253928e 0x11440c180310402) (w 0x179a100c00f19ea 0x151c4cf81d307f2 0x60c31783870c8a 0x3ec04d81e083a7))) (q (q (w 0x74c227800f0402 0x4620a801083a7 0x9d2100c28d1b3d 0x105401d42758962) (w 0x16dc4cf83c907f2 0x114431783870c8a 0x60c67a800f0d56 0x14b41f48010851b)) (q (w 0xfa008c62f0792 0x1144315803b07f2 0xa86315894c807f 0x17ac27b8a830c21) (w 0x207c0c8829b0567 0x226448f89350ff6 0xbbc46542c3809e 0x1b740f481f1065a)))) (q (q (q (w 0x25a431985eb0b22 0xc2412e89488613 0x184c3da87a90e7e 0x247c49a87fb0536) (w 0xa842e6804f1132 0xfc20c8435082e 0x442ce85b30b52 0x113c315838703a6)) (q (w 0x60c01884270d56 0xa3467a8451001e 0x7c408b8ae28023 0x36244658841007f) (w 0x25243568175065a 0x138c40f82c30322 0x247c02784ab043e 0x22643fd829b126a))) (q (q (w 0x1a94159894882eb 0x109c0ba86bd032a 0x24d448f804f0956 0x16a444c87fb0536) (w 0x105420b83c90b3a 0x26c01d8419086a 0x44287810107ee 0x1aac0c18031051a)) (q (w 0x18ac3178451089e 0x4667a8387001e 0x134c1858b9d00a1 0x1cc41283870216) (w 0x442598cf50516 0x10d45ce409b8c8a 0x5d619589468217 0x94a0c1ccbd04a5))))))) (q (q (q (q (q (q (w 0x1af40c141918eca 0x10540be81911912 0xe1c0d9809b09da 0x5d204dc011104a) (w 0x98a0bac81f02fa 0x13b404d83c90b66 0x12cc67a828b00e6 0xe1c00881b30c8a)) (q (w 0x16cc1d081748137 0x1cc04d83cd078a 0xe1c2768cf50516 0x209432284b30366) (w 0x114401d40118022 0x1bc050409b88a6 0x1be037810a8143 0xd72085c8670c25))) (q (q (w 0x98405080c501ea 0xa1c344810f11de 0xd8c20c87e5063e 0x30f41a78d890dca) (w 0x28b46708cff065a 0x64c00086411092 0x67c26340a19132 0x1b943f2831f1312)) (q (w 0x28622e80a10ea6 0x284320831f071d 0xefc15a856c818b 0x27a087c899063e) (w 0x120c37d8395072e 0x38dc36a80990fb6 0x26619b81170bd6 0x129417f8cbd0bc9)))) (q (q (q (w 0x227467086af0d12 0xa4438b86e90132 0x345418b8323053a 0x20a427c810f110a) (w 0x64c0008893112a 0x76c16a40999132 0x43e0088890813f 0x7ea0bac51f0891)) (q (w 0x326c1d28a730a3a 0x12120bec9ab1092 0x27f40ba805103f6 0x113c42489ab1846) (w 0x60e4d18dec82eb 0x22420bec44f02f9 0x13fc43a88df0fd6 0x223c200817d113a))) (q (q (w 0x113c00088930046 0x6460ba88291132 0xb041c3806f0231 0x237c437889104f2) (w 0x223c44e84010bd6 0x4449802302fa 0x121c27781751052 0x46622788990322)) (q (w 0x4641058023111d 0x4041b740239132 0x15dc01885568233 0x89c26b80f3033a) (w 0x2124220803d0642 0xc633b88990c76 0x95c079c58b0aa9 0xc402986b509aa))))) (q (q (q (q (w 0x6942bf40319132 0xf820bac8990232 0x9e4220803d087a 0x8c446863b01ae) (w 0x365206bc8991136 0x119c44e80d70312 0x155c2ac86b50d66 0xc4414889902ea)) (q (w 0x135426b803c8063 0xc7c4c440318062 0xc444782b91a22 0x31404c40d79132) (w 0x223444c82b90e6a 0x316018888f0046 0x31450889690951 0x18ec69a82fb0b3a))) (q (q (w 0x2abc44c80011126 0x223c06b889d0046 0x28404c40c58062 0x224c64787db0e7e) (w 0x227415c888d0002 0xc44478023155e 0x226406b80c50ea6 0x2861b488288133)) (q (w 0x2164357889d1416 0x224c42480fb0232 0x201c44284e30002 0xc444782b90132) (w 0x31644c8023111a 0xa445d1831503f1 0x17ac0e5886f067e 0x225444885650142)))) (q (q (q (w 0xecc02282d9155e 0x8c0008893018a 0x201c2718db1113a 0xc444782b90132) (w 0x11644c88490c76 0xe1c17a852d0ce1 0x31466580450b66 0xae404c880709c6)) (q (w 0xc644c8031111e 0x4fc2c5811f0ab9 0x29ec35a84d50826 0xb8a022c8990c76) (w 0xc7c3f283010202 0xda439f88070dca 0xce41538c8f0fb6 0x444988490d26))) (q (q (w 0x226401884ef0046 0x116022888f110a 0x11444e86af06b1 0x138c2bf40999132) (w 0x11444e80990b5a 0xf6c44c40459132 0x6d403983428133 0x1abc15382fb0252)) (q (w 0x8c00086830132 0x14d444c80450062 0x223a04cc0450ae2 0x2264022809915da) (w 0x187c23c8d2e808b 0x25443ed87d30e5e 0x223444e87530cc2 0x158401884ef0046)))))) (q (q (q (q (q (w 0x226c44c80011126 0xc6c44282ab008a 0x11415c83db06b2 0x226465e88911132) (w 0xd942208ae48047 0x31343e9878b0a8a 0x8c359889d08ce 0xc427782b9111e)) (q (w 0x444980451136 0x49a011c10f1132 0x1164c4803181f2 0xf41908099834a) (w 0x226415c888f0143 0x28442c740c58cee 0x1d4c1968af10c2a 0x223434985eb0d3a))) (q (q (w 0x11946b5860c81af 0x73c163802d06be 0x27e4392410f863a 0x1e8c37f810f01be) (w 0xc7c18e87190e2a 0x35c38e875f0f52 0xcb419e875307b2 0x1a742e286190c2e)) (q (w 0x1a4c44a8ded15e2 0x222c0a088990bd6 0x1da444c410f8046 0xa5412c860c8233) (w 0x16cc1f4837a827f 0x3520baca431052 0x12ec3d188071a46 0xd8430485411ad6)))) (q (q (q (w 0x223c37287e502ea 0x1a3434786b50c52 0x22342b388950b9a 0x18fc011888b0282) (w 0x361a09fc13f1136 0x14ac1ce83830926 0x20c17e8d25079a 0x225421584290b66)) (q (w 0x15720bac427110e 0x5d444786b50352 0x182c306842704f2 0x504446889b027e) (w 0x7d439f80231116 0x46444287530336 0x1f5c3ec87af0f06 0x1a4c2b3810f0fb6))) (q (q (w 0x43e06288990bd6 0x4f418683f31a49 0x1b9418f87e5100e 0x1d4c64787db0e7e) (w 0xc4444782fb05fa 0x2264087859d1912 0x3140a0889b111a 0x1a4c011888b1092)) (q (w 0x18e46d882b8818b 0x43e062889d1132 0x226409fc6b31979 0x31444e810f111e) (w 0x18bc24340c58786 0x312087c0c509de 0xcc4dd41759556 0x16cc31c808f07ca))))) (q (q (q (q (w 0xcc11d417d8716 0x1b1c0be857914e6 0x115425083730716 0x16cc087817508ae) (w 0x13bc42488990c72 0x4fc447410f818a 0x43c10488990572 0xc8402241758046)) (q (w 0x223c4458141033a 0x8c10488990572 0x5d444e85071052 0xf4062810f111a) (w 0x116011810f0412 0x1d5a062c3270281 0x23c44c410f95fa 0x2c04182408f80fa))) (q (q (w 0xeac0948175882e 0xeaa087c10f00e6 0x3254687807302ea 0x43e022810f02ba) (w 0x43a0bac5b305f9 0x13940b08a73011e 0x226415c817509a2 0x212408c848d111a)) (q (w 0x23e02280231116 0x201c44c831f02e9 0x282047c08f021f 0x504047888f005e) (w 0x361a050c0231116 0x223c02284db0996 0x25bc6c34045811e 0x43c4b780448233)))) (q (q (q (w 0x23c44780a1111a 0x136c2658118808b 0xbf435a8334811f 0x12241a883b91132) (w 0x30d4092875708ae 0x28604781a5192a 0x226c087c6250d1d 0xff42dd8321134a)) (q (w 0x3e41858651078a 0x2bec6148b81002e 0xe940398d1f1a1e 0x23c1a880a10016) (w 0x2e0228023034a 0x8c57e8a251851 0x16b415c408f808a 0x2e04328868a8143))) (q (q (w 0x3dc1d28d0f011e 0x1144778169192a 0x223c44c82b90c6e 0x194468741198016) (w 0x23e57e808f0eae 0x1f9413c8a111bb9 0x21241c9813d10be 0x22442cf800b111e)) (q (w 0x1a1a0bec5eb008a 0x46461a817d011e 0x227415c80011126 0x2c44788990142) (w 0x9042d6889c811f 0x415c889304f2 0x23c0d189f91132 0x23e005888f0296)))))))) (q (q (q (q (q (q (w 0x1abc59e85231b85 0xe7444e80a1826e 0xae444981610482 0x27e413c88990002) (w 0x11442481a30332 0x23c005888f0296 0x11442480a08233 0x223c15c8161073a)) (q (w 0x1d5a050c08f0016 0x9e41f98bb315d6 0x28444e8241050e 0x1344272839d15fa) (w 0x415c889302c2 0x2c44780450046 0x22640b58119011e 0x58415c88988143))) (q (q (w 0x223c050882912da 0xa005c08f0016 0x13cc27d8a67077a 0x35c3d786430b8a) (w 0x1e0439f8a1112d2 0x221c44a87870efa 0x114448859f0ac2 0x167c1e1408f8bd6)) (q (w 0x23a050c0451122 0x19f2047c77f0f16 0xd9442d878906be 0x20c13c40d78b9e) (w 0x11ec1bb83c515b2 0x1a6c06b80a10726 0x10cc05585cf113a 0x50402288911b0e)))) (q (q (q (w 0x69444c80011126 0x8c445800b111a 0x313422f83748233 0x1acc233889d01ae) (w 0x10e40db855d09de 0x824022889109b6 0x226400088930282 0x222c005888d034a)) (q (w 0x20fc56c41378046 0x11ec1bc83250632 0x284c34d80d707ce 0x28405585cf113a) (w 0x1144488887112a 0x226400088930282 0x222c005888d034a 0x4dc08c84930046))) (q (q (w 0x35e18c80788143 0x4663e98291052a 0x2c44680a114f1 0xf2005c0231116) (w 0x2c011888b005e 0xf6005803c8143 0x19dc35a831f0119 0xf601e800b100e)) (q (w 0x18dc61f8ca11b61 0x23600086af04b6 0x223404685230261 0x223c01182b90142) (w 0x1d240e8408d8016 0xa4402a84290732 0x90446f83470a82 0x31d202ac19309fe))))) (q (q (q (q (w 0x26dc13c8301033e 0x20a43a9831f0bd6 0x22740c9808f00aa 0x8c44584bb110a) (w 0x2840008893111e 0x114448800b100e 0xedc1b94055912a 0xc04243863308ae)) (q (w 0xc7c02a84ef135e 0x2844468849011a 0xae431b800b100e 0x1f9202ac03d111e) (w 0xb4406c84ef0776 0x23c011888b0976 0x223415c82e5113a 0x224c00588070326))) (q (q (w 0xf444780a10002 0xc7c286402380aa 0x1540118e0d0d5e 0xf444782b90c6e) (w 0x22640058807008a 0x1ac41ef80f28017 0x46c240238a26 0x142c402403d900a)) (q (w 0x404067841c808b 0x2360d7885e80ab 0x2a047c1e91745 0x305c45e40a18a92) (w 0xc4c04e8820826f 0x5f655188bc813b 0x15f40008b6f07d5 0x241401789148323)))) (q (q (q (w 0x1e1d180068337 0x6be1ea83dd09d1 0x33820d9c3990119 0x4c635786a70262) (w 0x2a0e7c9cd0d31 0xfe41e241d38472 0x75c00541f587fa 0x189431984ae83af)) (q (w 0x3b412282d283f3 0x18ac3368cee8413 0x343c29988ea8417 0x38607680e0843f) (w 0x4a402d81f90911 0x1c6038800a80b7 0xa2a0fcc2350015 0xbcc280423598ee))) (q (q (w 0x338c0fd8a728473 0x242a0fdc3a5089e 0x64c00e423b8002 0x63440042538f4a) (w 0x61c41342578326 0x7607e80ed003a 0x2b1400e8b1505d5 0x761798185056a)) (q (w 0xa2a12cc2f30845 0x9646d480fd01da 0xbaa00ec2f3003a 0x2b1202cc2b500b2) (w 0x7407c825985e6 0x1fcc0c78814803b 0x1dc019854b0e02 0xbcc0c280fd0246)))))) (q (q (q (q (w 0x2f843d24033803a 0x3e409180cf00b2 0x3234129405985e6 0x1fcc12c80ed00ef) (w 0x20dc02c8815031e 0xcc00e82f3030a 0x95c03b870080b3 0x7417980f901da)) (q (w 0xbcc02c8ac50066 0x63401888148067 0xbcc00e8033030e 0x2e0c005401d830a) (w 0x113c0fd84848063 0x147429180508067 0x1de0d1872280b3 0x48e27284d11af5))) (q (q (w 0x8aa00dc01b0075 0x11cc07a403b8c6e 0x2f635980bc81eb 0x15da0c7c0011bdd) (w 0x148c61041fb88e6 0x94e0008d308457 0xb3a051c5a30145 0x3c622425985e6)) (q (w 0x9762df85f884b7 0x3862100c5a30401 0xc842ad42798002 0xa862398ab0851b) (w 0x3a2126c24d0c05 0x68c03540e9853a 0x37615f80dc80d7 0x21ca123c59f048d)))) (q (q (q (w 0x2a153c2d91062 0xafe32d82b98606 0x2a14fc29f0015 0x16e400542c18b6a) (w 0xb3e2db800a8587 0x2a168c5b10015 0x8b400542e585f2 0x206040800a845b)) (q (w 0x2a043c0870015 0x1b4005407b80f6 0x7560ea800a80db 0x2a17bc2f70015) (w 0x7f400542f185e2 0x81e103800a83fb 0x2a102c2050015 0x8bc00542038406))) (q (q (w 0x8de11b800a845f 0x83a005c2330015 0x854108420f842a 0x78e10a81e28423) (w 0x7920efc21503bd 0x85415241e5842a 0xa9610a85ba8467 0x77a10ac2150609)) (q (w 0x1b1c2bc82f984c2 0xbe42ba43038c72 0xae432c42f98af2 0xc0c184c639060b) (w 0x30385fa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,262470492037476332793191841836),(2,140204444491828),(3,1148544913673740498),(4,1072094460589134899425434697758),(5,8560081975006121230376),(6,1491011),(7,163),(8,1876181),(10,16040779983),(11,123709488201863),(12,127008962437172),(13,119860929085644),(14,12281348129),(15,1044958823239434373),(17,1148557008301686999),(19,1459212463857246217),(20,7181353014),(21,1022569606016082725675769102377),(23,16979255381),(24,136905573720104),(25,1139532765945569442),(26,1044962122311172231),(27,8458398706495535807934369781587988),(28,14905541226990418698272),(29,1121531012490166312),(30,119860593524838),(31,255041944517008944324290019359),(32,9334975827192111595660),(34,9150598493086072553676),(35,16912449588),(36,1029998152983246860678685073440),(37,1468220762757849097),(38,86441664369572614550798343),(39,1753174),(40,14631420108),(41,138555177050236),(42,120960574742580),(44,140202699579596),(45,968375084887629876),(48,15237978948629942820926),(51,314470019275912664308439752745),(52,1139548160517701811),(53,7785255668566660890769),(54,79723788034088),(55,113812608000135),(56,9195020328),(58,7859029134062616993844),(59,923325345322639495),(60,567611759361752436411184634296069907660844),(61,9195003944),(63,999917325649158289),(64,9731907624),(66,136348636086288),(67,1122344),(68,126034501659974902867107860),(69,1139533865390080096),(70,4686022490508392906822),(71,6161784534403293888574),(74,33249444991014926211686420),(75,123709890871453),(76,123705594642472),(77,117112150016204),(78,1135023664799686749),(79,9003042530153074950196),(80,125906362728488),(81,1612345298024521769),(83,1148544912465322129),(84,572013784303329321),(85,1148554809277939869),(86,1139537164662710374),(87,557140121105158535093331165341),(88,515045321926098099812703469702),(89,1751958533391704108),(90,402943173672859405474122124121791330066468),(93,136899936362548),(94,140204444491995),(96,10537304209),(98,5839167517),(103,116010758864948),(104,2576106208444534829790038247866390),(106,136899734937652),(107,69288544843963920460349686803719372844),(108,136901479882897),(109,77077323035183104834928797),(110,76774538038323107482206355),(112,134152767823924),(114,314468205776475773916842106912),(116,572025879065255953),(118,10000425012),(120,968361341596360756),(121,1153045214564942042),(122,117108995416116),(124,10537312308),(126,10000310324),(127,14295408774),(128,14295408692),(129,86321663090740),(130,1711436586065436741),(131,117108525670452),(132,7859209280796557885492),(133,500916249251174298405531002997997876674604),(135,1139548160517701843),(136,6530426655509198405654),(138,9482639878714182238344),(140,7768472395248782714905823583682609),(141,1026909236263419934),(145,9335047910076594757686),(150,77078208577982234218651826),(152,140204713124030),(155,9298113876332685008950),(156,16912449632),(158,968383332164542609),(159,140204444524769),(160,8322211925),(161,139649050722388),(162,995397782834741403),(163,139104932896993),(166,314474552636983693281715281949),(167,1116980678450487327),(168,139102516387987),(169,421967749342211455522458759613479662010372),(170,1121517267924459677),(171,117111814070405),(172,1139547610023682263),(175,38388006954236044078727216),(176,139103053660317),(184,76775054691298201841582238),(185,14906410421716353720352),(186,16711983156),(187,1441185968370737169),(189,4685936921015021396021),(190,7822239228153448603702),(191,1121517267924459716),(193,314467903397433405773155926047),(199,1139547601768284214),(200,1040448072624906333),(205,1144053407936053374),(214,136904768659508),(215,1008927826794635420),(216,1139547059999383758),(217,6612380004436461027237247475892230),(218,14295695493),(219,1013431975707672733),(220,767554863178799545422083964932),(221,14647097636781151133702),(222,4686036001307275018281),(224,136903426236500),(226,1139534415614607388),(229,495452590638014509),(230,1148554259388358860),(231,38387896273773801046147134),(232,222108462727197),(233,8560118009300698333224),(234,90718635196456),(235,125905154768936),(236,8560316187473632854087),(237,125905692565556),(238,125905155432500),(239,774709854475821097),(240,16913465397),(241,1026915284114505769),(242,1026911433608568873),(243,1040449725516628100),(250,130305886830728),(252,8560118003803140194344),(253,990909030104014900),(254,100617059360808),(255,7933059319580740075572),(256,1657381293090267177),(257,100616522227752),(258,127005875298344),(259,127004801294376),(260,1098979475155214388),(261,9372085538153920389278),(263,819750800901324841),(264,1035923583015108649),(265,138555175993397),(266,1116994424627699753),(267,1144038011215790205),(268,9445872513900344942749),(269,77380587606836833867243668),(270,117110270623796),(271,1116993873396138036),(272,138552828133500),(275,1098998719897116820),(276,70428415323589004517294240),(277,140203236450511),(278,128105521225768),(279,6789194543930004275240),(280,15680295469787923480624),(281,11879448617),(282,127008022511748),(283,8560118009300832550952),(284,1148518521837469748),(285,136903559790678),(286,1769972931565568044),(288,572013784034836511),(290,12013690932),(291,108210888704659154067439694),(293,4685936921015491158054),(294,77078245408419438575182007),(295,102266259734690),(297,9445881521099935301838),(298,140204713123949),(299,86871888371745),(300,896316942033526836),(301,127008492937348),(302,38085258954455229361668140),(305,16644276277),(307,1783483730783207455),(308,64987622063105061868945542),(309,127008023118020),(310,11437553313092724973609),(311,87971467526290),(312,17114554583),(313,1035927981732978822),(314,2150175606465101724096830399414301),(315,138555176222816),(316,1121496923267899494),(318,123709756710964),(320,123709353992244),(321,139104865665236),(322,2576175536713918192893777844813890),(324,1044962122311270535),(325,9798992004),(326,1098979476094558292),(327,175925014814737),(329,86321663099012),(335,97318390079528),(336,7859258800048003850292),(337,9335065932723656384674),(338,1117020816129425449),(339,1148519072331612332),(342,108202919607636518030991401),(343,454893802491338793),(344,12349341748),(345,2576123542325352440744480675856416),(346,12282388532),(347,75864707353282348636045360),(348,16711622696),(351,140754200363048),(352,136904835899432),(353,16712015912),(354,17181909044),(356,140202431144134),(357,116558702551124),(358,101166076821556),(359,15638241320),(360,15638257704),(361,9002839868169239298100),(362,1098976176620339252),(363,136353737531517),(369,101165741277329),(370,136901614297128),(371,8458220411392071066916766610006068),(376,101717106917416),(377,12416639028),(378,136904768413748),(379,12416639016),(380,604184865318429929678664278057),(382,16712007732),(383,105015575683230),(384,16711622708),(385,9187523509730156249220),(386,136905574121512),(387,118209849516192),(388,136904768790568),(391,1333122118241820708),(404,14056914439506230026281),(409,1139528917520236703),(413,5192923331761572231898179614187561),(416,1029997548557217048855180664870),(418,8265082694661584437404),(420,7748667831708851914846762539794462),(421,9003002016997144002708),(422,1148522920622260386),(429,140202833797267),(434,1603350193733673028),(435,123709353820317),(436,1139527814586032285),(437,32039670540121858879045636),(438,67),(446,4686035992507624710161),(452,14295867549),(454,16712114228),(456,13208337187768711438383),(461,3763487110841554223108),(468,9408884439714182652111),(471,16712007805),(472,12349317265),(475,1098979476094623796),(477,12986944728738600034321),(479,136901614297140),(480,224858517356590),(483,38387933167259749374681126),(487,9187487424301442580576),(489,15053020595190753755202),(491,923326994590113926),(492,136901949841460),(500,1139538264443338957),(501,14227914836),(502,120960574849181),(504,140754199961652),(506,1013411081966821510),(509,125359158239381),(513,125354795573348),(514,16913375373),(518,1657384043480211504),(519,1139528367697264668),(520,33550864654078496276004868),(521,1139547610023633044),(525,71632913550755697346813972),(526,120960574963764),(527,10537312381),(528,87421107708037),(530,14906410421715883786269),(545,1121496924475785351),(549,12282355764),(550,572013783833567273),(557,1121513417485820049),(561,117110337675400),(564,37480722248663321169739820),(566,77380661330763833568510111),(567,120960574849172),(569,16443416628),(570,1153060607123234868),(576,4686035992507154948113),(588,126035018123768025208995866),(589,16443547700),(590,1657393389731881001),(591,9445849982156366151837),(593,1004404982089474194),(595,4685968447862754172966),(596,945894395664112087016959434846),(599,1098979476094746676),(606,16442687540),(607,819743653404000272),(608,1098979476430422068),(612,1144041314314805454),(614,136901479923764),(615,121510330744989),(620,76775312959217785179201702),(627,1144045712361316558),(630,117112082825268),(638,1098979476430290996),(652,118207835955252),(656,81922609545268),(658,945840594076459060),(663,118211795263540),(664,120960709206068),(673,77075441242078467832651828),(677,101166076895284),(679,1139511871331786804),(680,125906363514932),(681,1044961022799028276),(687,12752183348),(690,1139536064345776180),(692,1116992773884641333),(694,117110337847348),(695,9003056068993060839629),(696,14295687220),(697,101167352037428),(705,1139537163924963430),(707,106389051208812818512216095),(709,15101280465),(710,62871706577752443885592712),(713,32644797613767974040444964),(716,140202162692303),(723,1819524075560099869),(725,999917327058370612),(726,140204713124060),(727,4685941425712012894246),(734,136899130884148),(736,38387896273771601955577897),(740,9482775006496293322935),(746,37782953658532082238308398),(747,1117016417612955807),(762,2150098843603716459575852614696964),(771,999918978473754786),(820,1860056470931300383),(824,1121517267790217412),(825,1139536064413335652),(830,15237582618668393226302),(835,9445872506202152952006),(838,140754468831452),(840,9335065899184659005580),(845,572025879065829446),(849,1711437685778587740),(851,1153061709319626942),(853,116009349562505),(864,628943061603883831368224251945),(865,1769950938648330244),(866,1787965337157812228),(869,1823994134176776196),(870,3318039),(871,1842008532686258180),(873,3800484172986658922516),(874,12655038443398636167190),(878,14093884489946423287870),(882,175928370511889),(885,3481873),(886,73753035317191154129731720),(887,1720444884832075831),(889,3984960646213588557860),(890,16980549716),(891,3383583),(892,232751467765222564116929134614),(894,1301598570319036460),(896,85771571437601),(897,3252519),(900,3449129),(903,3547433),(904,2515281263158786803703400460992540),(905,14942340130748496445506),(906,1783483730447679532),(907,1819512527466643500),(908,1842030525603495980),(909,3252549),(911,3416373),(914,136901479891092),(916,3137847),(919,3547447),(921,1121517267924459668),(927,3547457),(928,1720444885033402430),(930,1144037465621373086),(931,8707854109071897763973),(932,3318087),(935,3318105),(936,14610298737421724516418),(938,127008962699430),(940,15101288663),(945,140203236532439),(946,138555176722588),(947,3383639),(948,16711983287),(951,38388006913697049423044639),(961,3514721),(965,3416421),(970,33249260523574189116170278),(972,3449191),(976,13134550210374361784388),(978,1008886589873487968),(982,33249445004553216239992870),(983,3481969),(987,15237573608719084118071),(988,101166143930501),(991,101167352037523),(994,3416445),(995,77076953830054865602134148),(999,614084758006465190030046634132),(1000,115460348701911729182859374),(1009,107598382910851808959569961),(1014,16912711733),(1020,13429788191944442781740),(1026,136354073264332),(1030,116558702215221),(1031,1396163716932059167),(1059,1153060607123661005),(1063,1396163716931960851),(1064,1148541615004549255),(1067,33551491928950896100589612),(1068,1153060607593455764),(1069,4685959440113609506864),(1071,1612358492500041798),(1072,9408979012007419895968),(1073,8560316187477793742984),(1076,13577290084191100542993),(1077,37783433336941040001228877),(1079,572017632325533727),(1080,11806488217656794357777),(1081,9408668240540568223906),(1083,123314344747336099095494722),(1085,13134545706772720951337),(1087,8744783632610385698964),(1099,14647034586384019038212),(1112,1819524075560099884),(1116,896320791733747847),(1134,123708816728197),(1135,4685936921015491280927),(1139,1144031413340717084),(1141,136349240836228),(1143,15906668685),(1150,14698602655),(1177,1333157305701015593),(1190,9335178537559157022773),(1191,14430126287),(1193,14093884498192558907423),(1197,1139544861982875868),(1198,3383607),(1202,1860056471401062422),(1204,3383679),(1206,14430101663),(1207,15101255887),(1208,123709958094993),(1213,123707407458440),(1217,1071983719068778662),(1218,140754200363221),(1219,8781690632659889864870),(1220,12415565864),(1221,123705729646728),(1223,140204713124072),(1226,1148519072331514015),(1228,1153022671890858024),(1229,1148519072331612319),(1234,15503909074),(1235,140754468937912),(1238,1153061709319930092),(1239,14899929223),(1240,140202162249863),(1242,1720444884831944759),(1243,4685968442362444513312),(1244,2629943),(1250,1139531116677685405),(1251,140752589545631),(1254,1724939137671037008),(1258,140202162569375),(1259,819737051435286580),(1261,136349441753140),(1263,1143996227424780340),(1264,136349979156614),(1265,16980549684),(1268,968383332164452484),(1269,9371954913972309246110),(1270,1121523864993988743),(1273,140202162667679),(1274,87421711712392),(1275,1720444883154100286),(1277,127557107761288),(1278,14430126215),(1279,117111746961555),(1280,4686035992507624718367),(1282,9335178535359395651745),(1283,88521222914078),(1287,123709488152735),(1288,3383655),(1289,1616862093603823717),(1290,1144051206965936168),(1291,314474552821487180410968883246),(1292,116010826260646),(1294,140204712927445),(1296,123157718237224),(1300,4686036001304657395744),(1301,9335169528160879116508),(1311,1121512867863625780),(1312,136901613240372),(1313,1441221706256875551),(1314,1396185707164614694),(1315,8302034749398522790045),(1316,9408961008051854213216),(1317,16980549732),(1320,31434358922440823179313160),(1322,9335178535360133865629),(1326,1008928926104912016),(1327,122060220457095),(1328,1121524412534521910),(1332,38387453524886736060530736),(1333,1396185707164639270),(1335,1026920778988101686),(1336,267426484283635801780595769380),(1337,981902929958592674),(1341,1139547610023633080),(1342,3547445),(1346,9482747975546707083364),(1349,127008694296791),(1350,1333121018595975206),(1352,1098995421161300116),(1369,959367336615452819),(1371,136904768659640),(1373,139102516822173),(1375,1135044007711178792),(1377,101165741351060),(1379,1396146124611698719),(1383,14899929301),(1385,3023169),(1388,38388006945228844958466096),(1390,1720444885033271351),(1393,2287643989510319243286),(1396,136904768790711),(1397,68916594074382001775976583),(1398,139104932864183),(1400,1720444884832018526),(1403,139650795937950),(1405,123709756727494),(1418,101166278246535),(1423,21104030009140724628202379155176013868),(1424,1153045213624926303),(1428,12349341829),(1437,37783433354957087375491120),(1438,1148557009912365228),(1440,140202833797318),(1441,1040432681274720391),(1443,13208364209916567396390),(1446,1657385142991847465),(1448,101167351193639),(1449,1148555358832672879),(1451,8117310574342186369157),(1455,16443564247),(1456,138550680191030),(1457,126454307201126),(1458,138553901416550),(1461,77380587570812985120686244),(1467,130857387729111),(1468,1720444883154198590),(1469,15053020599039849799746),(1472,16846086342),(1479,1396163717401862163),(1480,136354743525417),(1481,1153061709319929965),(1484,108202698242201285109932073),(1485,108202698242202934377373737),(1489,4685936921015491215398),(1490,140202162667727),(1491,1117010918779699359),(1492,1117010919182401695),(1493,1008926177124515936),(1494,108208011408953200889102437),(1499,140202162692255),(1503,126035128849273411945013284),(1509,9298163434072474353694),(1511,1396220891536703526),(1513,14899929235),(1516,11363649242107862130708),(1517,14430027871),(1518,14429184071),(1520,7748456757111532191891),(1521,623995532539951397781544075412),(1524,107598235323386771133505541),(1527,1139547059999326365),(1531,31133566412661804285370376),(1533,13208332683068297371689),(1535,108207052178212438181470246),(1536,1044962121573073032),(1537,1441205211233591313),(1540,122408425186410819356295234),(1543,8228216247351033626654),(1545,968375087236456583),(1549,267426484136043858984283013152),(1550,127557107327109),(1552,15503966423),(1555,1044948926292172936),(1556,8560316187477793636484),(1559,127557309087877),(1561,4685909891718528237599),(1562,10738704517),(1563,31132127499066211769253910),(1575,11437445230550093045801),(1581,1396172513025081391),(1592,139104932864184),(1593,1148554810553540792),(1595,15503909011),(1600,14430150791),(1601,968382783885336742),(1602,13577290084191100600337),(1604,16711983288),(1605,128107534762121),(1607,1720444883556876350),(1608,1720444883556900895),(1611,1121496924476006559),(1613,14430150854),(1614,4686036001307274756144),(1621,1603340847884836900),(1624,1121517267790217349),(1626,1914090322020401200),(1630,17181909221),(1632,14905446623357811671084),(1636,10671521937),(1637,139102516387973),(1638,120960574529669),(1640,1013431976714281105),(1642,1148545463832297679),(1645,1013430876867518624),(1649,139102651064525),(1659,139102651064477),(1662,12986944728738600058897),(1671,12349341831),(1672,140204713124024),(1674,1441205210763886623),(1679,10738630791),(1681,224857241853998),(1682,127557309087889),(1686,1396185707164614678),(1690,136905574121655),(1693,125909182636167),(1696,127557308653639),(1698,97318457409577),(1702,222108462784558),(1704,9335178535360133701829),(1705,12349145121),(1706,1117016417478754461),(1708,1711436585126027349),(1710,1139536613564719249),(1711,262474118076966323544475885574),(1715,14899962071),(1719,88517128732700),(1732,1148522919883980959),(1733,88521356574736),(1734,88512699531280),(1735,725132871756660764),(1737,1008892638194090080),(1742,9371648620262064889941),(1745,1720444884831682607),(1750,1013422629388877957),(1753,1824030971037630470),(1754,1148554259522642124),(1755,1148554259388268703),(1757,1117016417277452433),(1762,9445872502353861918882),(1763,16644276349),(1764,77078245408419437501218975),(1768,314470321581096005162735452204),(1771,1873557925105631280),(1773,13577299091390355341329),(1780,1657384043480358929),(1781,1144051210187161700),(1782,1720444883556876319),(1785,3984960646211910934569),(1786,9335173998769787944988),(1787,38387195225416113989263401),(1791,16644194441),(1792,1116980129299652745),(1794,3800484176835083935785),(1797,1139544861982810269),(1798,140754200461495),(1808,126454307012661),(1816,100066027552821),(1818,139648446742581),(1820,123155772080181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83a185c0870791 0x11cc16a430d84f6 0xc4e101828a8623 0xc6e49d80011261) (w 0xf741ea88790c0d 0x35740e6807e866b 0x1fec1a1c949067b 0xc843728c91128e)) (q (w 0x1ed43d4873f12d2 0xb1a1a3c33710f2 0x2c38a81bf0376 0xa5418a81e903ee) (w 0x345462d8ac7050e 0xaac39f872f14fa 0x32441a18946852b 0xb3c14a87db0642))) (q (q (w 0x23a449d8879010e 0x313c4dc8d148687 0x2b1a1a7c3370532 0x183c39a858112ba) (w 0x10bc14e8de90dca 0xd1c1a783430ff6 0x80c6414343866e 0x21c09489e1074a)) (q (w 0x10a42c3434785ee 0x26c422b87c686a3 0x21e422e828313e6 0x1f44fa4359928e) (w 0x12ec1ac881f01ee 0x116288804486b3 0x15e0658057018d 0xa4a038c0710515)))) (q (q (q (w 0x31e09581271826 0x30bc14542939652 0x158c27384190512 0xd761d18b770b52) (w 0x8421afc3211241 0xaf43df82e906a6 0x21c039828b18ee 0x24821a9c12900fa)) (q (w 0xd866888129083e 0x1a92160c2c10611 0x562938253002a 0x26c461a84570515) (w 0xc2641b8a0713e6 0x32f40ba86af06bd 0x3814180435f923e 0x448c833706c2))) (q (q (w 0x230417d812c86c3 0x18cc4f4848b06c2 0x189443284570d56 0xdbe17d88c0825b) (w 0x4b407b83610252 0x4b643284570d56 0x2fdc70280630b79 0xbec1a94361866e)) (q (w 0x1fcc14b83611182 0xe4c1d2813d07ae 0x2e9413884891756 0x21941af8917025a) (w 0xc2448f80011232 0x4a44f68d92825b 0x4b415c80870586 0x26bc1084309923e))))) (q (q (q (q (w 0x1c603d807086bf 0xd8624489fb08ae 0x7c43d685ef0781 0x15c424888c10ee6) (w 0x24642b0891b08ba 0xa642e7859d0002 0xdc648f82fd0586 0x1c9c1a0884f02a5)) (q (w 0x17b416982a901ae 0x6fc0e481c30bde 0x15840f88a710f5a 0x230206bc2990b9e) (w 0xdc447b80d709fa 0xe3417e859d0586 0x246c46c830101f2 0x448c8309120e))) (q (q (w 0xeba06bc321123e 0x247c06b89170b66 0x19ac357821881af 0x35c13b86370116) (w 0xa2a06bc309123e 0x86631984530886 0x2922169c0d71c71 0x2f3c3564309864e)) (q (w 0xab45cc85e90c36 0xab60f8895d1422 0xb4c180838d0611 0x35e06b8815123e) (w 0x4a409380810355 0xc2616182fc85a7 0x1f4427781e917fd 0x17ac50889690952)))) (q (q (q (w 0x26941028a188683 0x5dc3f9437185ee 0x35bc0d18373867e 0xdd606b8923102a) (w 0x24621bdcc7706b9 0xdfe48f80010b3e 0xdfc48b85a30581 0xdfe48f80011232)) (q (w 0x230419c806705f9 0x248c2f585b315d2 0x19e000891901ae 0x1d3c1ba85a706c5) (w 0xc1c2478735030a 0x246448d84770682 0xa6406b89230002 0x15c21bac91f05f6))) (q (q (w 0x17ac48d88b10396 0xd8a1c7c0d71246 0xe3c33e87351aa6 0x22c0a084910e9e) (w 0x230417d8375120e 0xa6403389170152 0x448c80d71246 0x19e490837f123e)) (q (w 0x19c51082c30cb1 0x19e48f89210c6e 0x8da1bac2c3057d 0x19a11bc1e9050e) (w 0x1ae4162437f8642 0x19dc48f80d706fe 0x17ac2e0406780ce 0x3f40ea82cc86ff)))))) (q (q (q (q (q (w 0x7a40df800a871f 0xe6603087348017 0x19a17cc62f05f1 0x13bc6fb43a180e6) (w 0x21c645848705fa 0x1e9463b891908ae 0xce41d0806700fa 0xe9648f80d71246)) (q (w 0x1efc174827b0421 0xaf448f82fb04f7 0x1e9463b83a51182 0xe84033808700fa) (w 0x9ee15e827a85d3 0xc8440a8d6f0175 0x1fcc14b837d064e 0x19c06b89230106))) (q (q (w 0x2ee174891f120e 0x2ec49080110115 0x1e92045c2e9122e 0x4039807d04f6) (w 0x1f648f806705f6 0x11ec23f89650e09 0x7c42d08bf70446 0xa5c04187f28177)) (q (w 0x247c00089190176 0x248c045807d1182 0x241c033806301ae 0x18ec018406385d2) (w 0x19c031808680fb 0x74c13981f880c7 0xbb40fe824e80cf 0x22e439834d0576)))) (q (q (q (w 0x266c4ca82bd0625 0xc6437e81968177 0xb0c55b40d7864e 0x168c0f885ae832f) (w 0xe1c17c867083fb 0x16aa139c63b0b66 0xa8c5a0429784b2 0x142011c00f0046)) (q (w 0x3b427e42a38a2e 0x80c036822e8577 0xbc4101857280db 0xaf622b8be0845f) (w 0x2062176c2f70255 0x29402842f1815a 0x29602b80c90122 0x29421e843700a1))) (q (q (w 0x9c41eb8050814b 0x3c4b689b10ad2 0x25b413880508193 0xc4e14e8dda85f3) (w 0xbb21a6c7590b15 0x1e82176c1a5010e 0xa5c5a0437986f2 0x19a14bc00f0a26)) (q (w 0x8d202fc1f900be 0xe8c168830b0716 0x142103c755040e 0xb24115823593f6) (w 0xc2e1d182d1010e 0xdf60d2858b0ab9 0x218a064c1990191 0xe4c1564387854a))))) (q (q (q (q (w 0xe86243848b0c56 0x1ab4177827f0421 0xc7c178427f9172 0x24da178c321126e) (w 0x18cc13f43a58642 0x2d343fc860c84ff 0x1a3a1d5c5e90f3e 0x16a41f443af82c2)) (q (w 0xeac35643b38ac6 0xd8c191832d0166 0x2d5c16a40b38532 0x126c04f41038206) (w 0x36e28980da813f 0x96c164838500a1 0x96e1d1822b04d6 0x122a1c2cd5d0549))) (q (q (w 0x9ba13fc48704fe 0xeae0cc80f901e2 0x158c01a85fd041d 0xe0c5bb87550b52) (w 0xef609e8d24806b 0x7fe080805b03fd 0x3c67180590065 0xf0619088cc8067)) (q (w 0x9c44f489ff14e5 0x55e007859902ae 0x11cc22781011521 0xf264fe828a8787) (w 0x19621eacd9d1209 0xf6e161863705ca 0xf763728ad30625 0x269a1edc3db068d)))) (q (q (q (w 0x4aa1efc6af0572 0xf7c46743e18332 0x285432c43df9196 0xf9631b82c3131e) (w 0x1cd44ae8c5b1a45 0x12b443b871302e6 0xcdc0c682ab096e 0x7d4087848882e7)) (q (w 0x1fec03f813d039a 0xcdc0b985ed07ba 0x21c1858841126a 0x252449d80c90cd6) (w 0x3425583df07ca 0xc1203fc00f07b6 0xf7631b810f8586 0x17344fb85f11399))) (q (q (w 0x14dc01c868d0e26 0x12dc25684ab0a76 0x27821efc3391276 0x25b4664880500ee) (w 0x6343fd8841138a 0x232c35d83df032a 0x14d403f869307ba 0xb1a03fc3db001a)) (q (w 0x1cbc53e8a6b0016 0x18b4034400b850e 0xd0c2e68a2a80d3 0x292c49585350956) (w 0x2102163c07f0b3e 0xb1e33b82c706b2 0xb1c1efc30b1269 0xf6e1ed88ca858f))))))) (q (q (q (q (q (q (w 0x348c43b42c7858e 0x26dc230800a87cb 0x30244fb85f10fb6 0x12dc2568d4d0006) (w 0xc5418e83390556 0x1cec29c8cb48017 0xa442f98363136e 0x1a3404385cd0016)) (q (w 0x23a449d84ab0672 0xb1c4a486bb07b6 0x2e03f859d0a6a 0x4f44e2896d0469) (w 0x63404287fb1082 0x1fc2ce800b032a 0x256c1f4400b801e 0x167418242358bba))) (q (q (w 0x2e03f800b0c6e 0x1fe0058cf71201 0x3c5398c2700a1 0x1fc37a810e8523) (w 0x2e1ee82630016 0x326a03fc2b9032d 0x2c0f0410f82ae 0xe0402c86b882af)) (q (w 0x2b3c0bf82c3130a 0x196a0bfc5350956 0xb0c17280310b92 0xb1e4a588cd0063) (w 0x1ed45a382370c21 0xa5421485ed0f3a 0xf842cf884302e6 0x2afc6448087125a)))) (q (q (q (w 0x24fc476809d058e 0x5fc4818001126e 0x1ae415f41738586 0xc8416181730d26) (w 0x2e0ab800b0a6a 0x1420abc0fb1031 0x16a41d983a90592 0x98a0b9c3a30ac6)) (q (w 0xc84480894719ee 0x1ebc18e810a82ff 0x37a2085c2990e76 0x1e2c11bc7fb0f56) (w 0x173443f87e30346 0xd7215fc5a50ace 0x5fa0b9c92b02e6 0x345402442c788c2))) (q (q (w 0x1260c682990e6e 0x2242e68b5f1455 0x169449d85350092 0x22649a8c7702e6) (w 0x1a1c02886ab03e9 0xd644b686bb134a 0xb1c0448841138a 0x14d42558c770746)) (q (w 0x207c19089470016 0x3c49a817f0976 0x1a3c42b841a85cb 0xc1614c831d062a) (w 0x375a19ec00f0679 0xc7418a878b10ae 0xd762d1829910f6 0x42c3d785ed1699))))) (q (q (q (q (w 0x732085c5a30e76 0xcb413f868f0bba 0x24ac525810b06c6 0x19ac22f853b06ba) (w 0xd3c12088cb1292 0x251c47484ab031a 0x5fc25b84ad0642 0x2c14c82e50afa)) (q (w 0x17345d686868217 0xde01b80950f2e 0x177411f81df16d5 0xdc4958dc50706) (w 0x1aec61a80510bd6 0xd640cc896d1292 0xb1c0858841138a 0x14d425582990b46))) (q (q (w 0x207c19089470016 0x3c172817f0976 0x25617d8292806f 0x3884000814b02ad) (w 0x3742085c0010e66 0x24c4437831d062a 0x27dc1f241cd91c2 0x1cd44ae896904da)) (q (w 0x77e19c829906c6 0x1fdc664807707ad 0x14446281df032a 0x27140cc896d04f2) (w 0x16b449c81cd1076 0x12b425d84b71032 0x12ac14c810b07d6 0xc8449b89310016)))) (q (q (q (w 0x3c01b800111c2 0x42e2d6890480ef 0x7f40e0c1c11179 0x77e0aa8902839b) (w 0x552085c1550215 0x77c08581cd0956 0x3204145410b8956 0x113c658873301de)) (q (w 0x2c085880d0956 0x3be03b80370642 0x1ff4217845f06b9 0x23b446680950346) (w 0x118436984b7095a 0x66410583048217 0x18dc17d80951a22 0x16b4467415586da))) (q (q (w 0x12ac369810b02aa 0x118425b84ad0a6a 0x215c29e8b4c8217 0xc74196831506c6) (w 0x18ac39a87a91b92 0x2f2c4f981990742 0x1da409b834f1086 0x4476894b125a)) (q (w 0xa6425b84ad08ba 0x24ba0aac10b0b46 0x34446f541cd8b5a 0x77e31b82fb1a6a) (w 0x25b4105c23500a1 0xd3c42289c51bd6 0x77c0e685ad119e 0x12ac08581550c6e)))))) (q (q (q (q (q (w 0x25a41a48bd88217 0x2d343da87a914fa 0xa646048b7b14d2 0x1c6411e873106da) (w 0x72c3ca81ed0e2e 0x9042f585a3062a 0x18e470641558532 0x14d449686b9119a)) (q (w 0x7f401481550d26 0x12b425b846108ee 0x2543b4811a839b 0x25b44e2820a8237) (w 0x46c4618a61105a 0x55414c82410956 0x118423b81fd0052 0x73431b84ad096e))) (q (q (w 0x1da40be410b8216 0x208c0aa81fd102e 0x42c04e881b0b5a 0x12b425d84b708c2) (w 0x2c25580ef08ba 0x2e03b80370642 0x246201bc0111259 0x144c0794077815a)) (q (w 0x18204ec6b3017a 0xfbc38840ad8672 0x68c39a8372817b 0xbec04a83411ade) (w 0x168c0a581fd1182 0x3ce00582e881df 0x42e35a815906f9 0x9ea079c4ab01e6)))) (q (q (q (w 0x84a009c0010026 0x4aa079c00b01e6 0x7f4405411b810e 0x736576831f02b3) (w 0x471082e90fda 0x12ac174809d1c6a 0xae463887ec813b 0x2c07982e9013a)) (q (w 0x1fec0d3858c813b 0x162c143829d010a 0x13bc2858045136e 0x14541a68556810b) (w 0x351402b40f3834a 0x128c4f082430492 0x6940b2816901a6 0x142c6dd84ab01e6))) (q (q (w 0x2c48f80450122 0x1746924057813a 0x32c06180b1045a 0x24402b80810256) (w 0x142c28881a51b76 0x247c25580f3008a 0x295202bc09d0016 0x3342ee81e70c56)) (q (w 0x2a3408e892b1496 0xc5401c8d5f0d9a 0x26d40b7804d063a 0x19dc3888667092e) (w 0x52c474893b08ee 0x17cc02288dd07c6 0x1ce438486f70be2 0xa744db85eb126a))))) (q (q (q (q (w 0x5dc39a89690312 0x210419f80570ff6 0x252427784ab01e6 0x274005891f0a26) (w 0x13435b849e809b 0x2c48f8513034a 0xbdc063404d813a 0x199c4a9871080bb)) (q (w 0x1cd42f88969136a 0x1744658363136e 0x1fec0c4829d009a 0xf8c46e833f00ae) (w 0x13bc28980451292 0x6940a588e91276 0x2c48f80f31082 0x24d2022c09d0956))) (q (q (w 0x142405e404d9842 0x17ac6f6860f092a 0x1cec4b487af009a 0x62414e83630e6a) (w 0x1adc33b8cd10ff6 0x23a449d8693067e 0x156407988410296 0x12ac0228557084e)) (q (w 0x274005891f034a 0x252443081e0808b 0x247c25581a5008a 0x274131800b013a) (w 0x1162f581ce8017 0x2c7a026c2c30cb5 0x27f413440578be6 0x14202ec44f1566)))) (q (q (q (w 0x1d64402408191fa 0x1d64028409d92de 0x3c12740bd92de 0x31e0078a728187) (w 0x150a066c00f0211 0x3c1b440d3801e 0x426007834a81e7 0x1aaa08ec00f1b11)) (q (w 0x3c09e4165801e 0x2be00780ae827b 0xcca0b7c00f04b1 0x3c03541a7801e) (w 0x73e00789e880d7 0x22a0efc00f0471 0x3c06d408b801e 0x3e00783bc81b7))) (q (q (w 0x2f62105c3410f51 0x1ea418942138556 0xcd211cc5eb0682 0x18ac13f423d8a46) (w 0x8fe293835513e6 0x82e2f5820b0c21 0x60e0c684ff0305 0x4ac09380eb00e1)) (q (w 0x73c0fa868680e3 0x30d45f7880501d6 0x6644b689c5024a 0xd0c123892a8493) (w 0x10a430487490f32 0x60c43780390faa 0x21040c684ff1922 0x251c67b89010492)))))))) (q (q (q (q (q (q (q (w 0x21c1a388cb0642 0x98c49d800b08ee 0xaf447542478bd6 0x782090c0730242) (w 0x30d418381210492 0x90446588410332 0x1aec123829903fa 0x48648f82631292)) (q (w 0x2dc1e980210d9d 0x4340b684f50172 0xb741a8854103ee 0x25743758783158e) (w 0x10bc39a873b0e7a 0x634155829d0dca 0x8b40654021866e 0x10ec048811b06c2))) (q (q (w 0x843fd81a3027a 0x8f4138880507c6 0x21c49d88e90016 0x210413183471196) (w 0x24613183470192 0x8042a084f50ba9 0xa6c2178c8506a2 0x210205bc5a30316)) (q (w 0x98c16c834f0192 0x24c0b340b98122 0x2f4c12681cf0292 0x19ac138823f0916) (w 0x11a449982ee8127 0x1a84198831d00d2 0x1c3c3468c03051e 0x306c3c385cd0e7e)))) (q (q (q (w 0x63414c84ef0a82 0x278404940c9885e 0x2fbc1388805135e 0x4f41c34093847a) (w 0x1fec041833d0182 0x251c5f780930192 0x11742d182630016 0x24411f884102fe)) (q (w 0x8f4138880507c6 0x48448f80b91196 0x2e9a048c321126a 0x30d407581cf13f6) (w 0x24e13181990ad2 0x2e6089810d0d89 0x32e11e82711009 0x69428a81b70139))) (q (q (w 0x62405287fa813b 0x2bec4fd8085045a 0x27840e78017135e 0x21c61a856901d6) (w 0x232c19b81a50236 0x24404e884105da 0x252449a85eb04c6 0x98c04881a501b6)) (q (w 0x1fec1c2800e802f 0x2f439a858b02ee 0x1adc19f80610eb2 0x21040d2849f1292) (w 0x168c0488263013a 0x69406d8017126a 0x342007c2630122 0x1364177401789fe))))) (q (q (q (q (w 0xeb410686330c5e 0x18607589e103ce 0x30a2042c30d130d 0x33dc089810d1b66) (w 0x6344a380170072 0x23a40058bdb0642 0xf2c21382631276 0x5e19c800f0746)) (q (w 0x5c48f8a8b0b15 0x252446580931082 0x81c18583710796 0x3c1d182d1010e) (w 0x9240b289a4802f 0x1c0c05a403998ee 0x17cc39c87150e12 0x21bc52180e5063a))) (q (q (w 0x251c01c8841031a 0x2e440e38321062a 0xdec35d8bdb1256 0x15f4131893b1292) (w 0x5c14c800f0746 0x1c245464039923e 0xc7439c83150bea 0x1fea048c2991a2a)) (q (w 0x2694610806b0192 0x39c07180911196 0x2240b98b9101be 0x2c33b81610766) (w 0x31dc2be893b11d2 0x2754420891f002e 0x20141c4890107c6 0xe411583a30592)))) (q (q (q (w 0xe60f08263001e 0x10468780610429 0x201446e83ff11d6 0x31dc35b84dd19b6) (w 0x98c0d2849f002e 0xe4545858b04d6 0x144c12d4017801e 0xe4545858b002e)) (q (w 0x177c08e400f801e 0xe60d18094802f 0x42a020c00105e1 0xe641b1406189ba) (w 0x1ff401c882080d7 0xa144614039919a 0x6ca044c029001a 0x30240aa83d10cce))) (q (q (w 0x18400740938376 0x1ae4190803a80c3 0xb0c32c8637009a 0x68c08d403b8572) (w 0xde401087fd0fda 0x167c2b082950f26 0x24fc4818843119a 0x413b8937125a)) (q (w 0x65c160808706da 0x196431289f30c6e 0xec01882b90586 0xe0c37640218642) (w 0xbe4317845702ca 0x4f4244403193e6 0xe0c60e83028077 0xec31784550522)))))) (q (q (q (q (q (w 0x31a01dc0830b66 0x13bc1f1848b1ace 0x2de44fb85410006 0x25744b4878304da) (w 0x21c421787350e7a 0x206401d87f7032a 0x246418e8315063e 0x24e446280410672)) (q (w 0x841b680011262 0x58411a403b8ed2 0x1364b688fd00a2 0x7f41a78823108a) (w 0x1ae418f86390b66 0x20b204accbd0a6a 0x233c7188241009a 0x1da429a86b9012a))) (q (q (w 0xa6431c85b3197a 0x248c0fe88c0809b 0x1da40268277028e 0xee010803b0642) (w 0xc41a783211085 0x18e42d983a50782 0x1da465e803b0d5e 0x1d9409680010042)) (q (w 0x32f401d813f0d5e 0x2c00780211912 0x27dc5bc83d28063 0x2402887db07c6) (w 0x11dc0b5896d11fa 0x392004c33906da 0x20ec01dc4ff031a 0x206467b88fb0012)))) (q (q (q (w 0xabc48c831f1a46 0x71c49c89310082 0x8419089370b4a 0xc7c6fa40098002) (w 0x1fda020c2fb0332 0x1cf40d1878319fa 0xc7c27f8a431032 0xc1c0c280411076)) (q (w 0x24462818f05f6 0x249414c8321126e 0x2601080011272 0xae38283150055) (w 0x7c449785d3151a 0x24a020c1fd0d82 0x1c5c38a81c10e9a 0x7b40f98ce30e32))) (q (q (w 0x72c18a8795119a 0x233c46185eb0112 0x11dc014829906da 0x1361f180010082) (w 0x66441182391b15 0x13417d8307063e 0x168c4b688fd00a2 0x20b2026c0210012)) (q (w 0x3632044c8cf0482 0x4a2049c2410472 0x2e040b2868f02ba 0x73a04ac39d129e) (w 0x58402883b50e8e 0x1734705809513d6 0x34d43ff842f0de6 0x208c0e386370346))))) (q (q (q (q (w 0xc7c049892f1296 0xbec18380130642 0xa6429a804d0112 0x8400480410b46) (w 0x1840e6404d8002 0x233c460832100a6 0x401080090082 0x2c0078031009a)) (q (w 0x248c077881480c3 0xc8418f827718e2 0x84026806105f6 0x2c00780310012) (w 0x38c07380908013 0x20ec024871f0426 0xbec00a83cf118a 0x19ac357802311f6))) (q (q (w 0xc8449b80331a22 0xdb40008931124a 0xc8454240338d26 0x94c1d08705151a) (w 0x25b44f985270c56 0xcc0f885a30d26 0x37cc12a88428093 0xd3c02488390642)) (q (w 0xbfc35340498066 0x38c42d68b3d0246 0x233433586af002a 0xa9a00ac0490642) (w 0x27f42e6863304ca 0x79414582330de6 0x3dc0ad81a3085e 0x71c18f87ed0072)))) (q (q (q (w 0x4c6888321125a 0x5417d8353060e 0x4e01080330092 0x245c190802304ed) (w 0x37cc12a8276802b 0x5601980150642 0x9dc688802306dd 0x8400980150642)) (q (w 0x3c00580310012 0x15642b785d68013 0x1414046400b8aba 0x86a007c661072a) (w 0xc7c40f84e301f6 0x1bd414185350d76 0x244888141128e 0x37fc09240138642))) (q (q (w 0x861688934802b 0x207c07d81990ad1 0x23bc0b34031863e 0x4bc37a84e31456) (w 0x207c37c894701f6 0xc7c19b81170642 0x14d4018884109f2 0x232c15580091222)) (q (w 0x15a2018c01108ba 0x6140c9881f01f6 0x123448040318062 0x2448880310067) (w 0xbdc0da80ba8063 0xbac13080688073 0x3fc14f820300da 0xbdc04381290116))))))) (q (q (q (q (q (q (w 0x3fc235806e8093 0x21c02481b10252 0x118c0d5404985ee 0xbdc09580390092) (w 0x118c40f4039810e 0x251c04382f70656 0x14d400980310072 0xddc15f894c8063)) (q (w 0x207c07d84e307da 0xc844a3866b063e 0x4c008892b0062 0x4e00489110066) (w 0x9ba018c0970f9d 0x251c141815101f6 0x98c0d283210012 0x65a009c013123e))) (q (q (w 0xb0c4c78221157e 0xe40bd88228073 0x5044088011102e 0x440c80091026) (w 0x1abc5c940398026 0x205c01c80411be6 0x208440886370022 0x206400488130282)) (q (w 0xe619080130002 0x17ac3ca8b51136d 0x1f4411829909ee 0x50441088111a22) (w 0x205c17d80011032 0xe440583210ed2 0xc7c00488130026 0x36401c880a8093)))) (q (q (q (w 0xc7c02482570e02 0xdd201cc0630026 0x21c4bd40498d6a 0x9e38d8026809b) (w 0x103c35a82c31309 0x2142030c53504ee 0x15742ac8823108e 0x2bb408f80ff02b2)) (q (w 0x31c435a80011032 0x103c0e280610826 0x204c29a82770282 0xc7c01c80130012) (w 0x10d402840398642 0x34b439486dc80c3 0x1b62f582ab0672 0x9ca037c07f0025))) (q (q (w 0x664392407d999a 0x20ec61988c48113 0x466580f30432 0x216435789391576) (w 0x52c009800102ae 0xe427180630532 0x23607980388117 0x3ec048c2191575)) (q (w 0x904665808d105a 0x18c14c803903fa 0x4c027806f0116 0x1abc42c408d8012) (w 0x4020809381f6 0x233a020c4e300fa 0x24c0a588e70122 0x138c0468ccb0082))))) (q (q (q (q (w 0x13c037808b0072 0x862020c0090026 0x3ec31d8471199a 0x21ec013826680fb) (w 0x1c3c3c58c03044a 0x15043c3877f0e7e 0x12ac044884309f2 0x1bcc2e885d300fa)) (q (w 0x116c3fe8195085e 0xa64004804f0282 0x449b85a3127e 0x9e0e3801301f6) (w 0x2334187831d0055 0x24dc01b81c7004e 0x403780630082 0x66a013c0130072))) (q (q (w 0x42c1806d1a22 0x13c0a081c11206 0xae00982b90012 0x45c419819900e1) (w 0x70401c82b90056 0x4c004804f0282 0x19cc00b81308057 0x19ac35789ad0676)) (q (w 0x7f41a7819b1066 0x23dc31b81c10056 0x401389030b06 0x24009804f0282) (w 0x14c07d8412802f 0x7f4055819a804f 0x9c0e081a50092 0x5c29a805300ee)))) (q (q (q (w 0x4004804f0282 0x2619080390026 0xfd2009c2b906cd 0x5e0d282fb1a1e) (w 0x40d08c970451 0x1bbc4a1402785f6 0xae2e185bf0052 0x18201bc58b1801)) (q (w 0x25bc26440398876 0x21c16880368083 0x25b404040379516 0x2418081fe80c3) (w 0x1be004807480db 0xb8416e81eb1981 0x242b8407184a2 0x2426b81fa80eb))) (q (q (w 0x1f6004898880ef 0x19e145807b00cd 0xf2c4fd80bf14b9 0x74c0fc805f14be) (w 0xb3c04382b100ce 0x75c24d8209040e 0x13c03e85350012 0x1ee0c9881880bf)) (q (w 0xdfa040c0090755 0xdec49a80898b46 0x1fea045c6930cc2 0x2407c80b70182) (w 0xe8c164803c811b 0xd649a822b006a 0x1e0c18c808d1b8d 0x345439d873d0f5e)))))) (q (q (q (q (q (w 0x25b4236403d8532 0x15f401e88410a4e 0x12e40458949006a 0x14d400680470d7a) (w 0x2446580111202 0x7c42d183c6807b 0x24d4045c5eb0112 0x1612046c69306f6)) (q (w 0x186c01285890822 0x284438482db061e 0x1ce4089810d12ba 0x345461b8a510e6a) (w 0x7c414c818d066e 0x64c05940918b46 0xe8440f87350f52 0x24442085270102))) (q (q (w 0x252401a866b0b46 0x159c01e8677011a 0x232c49d805f001a 0x4401940359222) (w 0x240ba4035806a 0x13a01ac035007b 0x24257405f8282 0x24e00482d48103)) (q (w 0x41a04ac0090599 0x24076409d8012 0x2ae00480fc814b 0xe32059c0090489) (w 0x244f140b58012 0x2ee0048472816f 0xad205ec0090935 0x240ed40bf8012)))) (q (q (q (w 0x31e00481dc8183 0x275a064c0090839 0x2425e40d18012 0x36e00489da81b3) (w 0x28fa06fc0090981 0x2426640e38012 0x3ae0048a4081cf 0x13b2076c00905f9)) (q (w 0x2407840ef8012 0x3de00483d881e3 0x146207dc009076d 0x2416240fd8012) (w 0x41e004852481ff 0x14c2085c0090a5d 0x240d6410d8012 0x4860048474823f))) (q (q (w 0x13f2066c0090199 0x2406941238012 0x4ae004854a81a7 0x1542096c0090a9d) (w 0x242a9412f8012 0x4f600489de8263 0x157a09fc00907e1 0x242b241498012)) (q (w 0x556004856c82a3 0x4020abc0090541 0x2400c41018012 0x56600485728033) (w 0x5ba023c009008d 0x2410e415b8012 0x58600482f482bb 0x33a0b2c0090561))))) (q (q (q (q (w 0x2407a40cf8012 0x59e004828081eb 0x9f20b5c00905cd 0x24290416d8012) (w 0x35600480d482df 0xefa0b9c00905e5 0x2400241758012 0x5ee0048300800b)) (q (w 0x75a07cc00901f1 0x24070417f8012 0x62e004821e81c3 0x75202dc00900b5) (w 0x2400e418f8012 0x1560048054803b 0x112a0cac00903bd 0x24104419b8012))) (q (q (w 0x28600480a0835b 0x2620d9c009071d 0x2415d40998012 0x6de0048308836b) (w 0x8ba0ddc0090621 0x2404f41c58012 0x40e0048102813f 0xa5a0e3c0090785)) (q (w 0x34ec03340098012 0x2f403e81ad059e 0x5ec638406782fe 0x72e01a8062835b) (w 0x5920e6c11d0301 0x2e40dc41d58342 0x10403381ca8173 0x2320dcc1cb0d26)))) (q (q (q (w 0x11c0dc81cb028e 0x368c30c8a44811b 0x25a44ae833903d6 0x111c0998498828f) (w 0x4ce3338503096a 0x1984044803d1269 0x1a4c02081b9011a 0xb0448040418396)) (q (w 0x1f4026408d8022 0x2646e3404d9082 0x13c0a082c10373 0x2360e5808d0082) (w 0x22e008808b07d5 0x35020ebc23b1221 0x1fec36a8483087e 0xce408b84810a0e))) (q (q (w 0x271c6aa800a83b7 0x2f40d281db1082 0x24d440f85630b52 0xc9c33b86930d6e) (w 0x198404481d7088a 0x104046808b00be 0x6940b2400b8396 0x440c817b03af)) (q (w 0x198404483270016 0x72c046808b00be 0x2241f5400b8082 0x25243b180668083) (w 0x2c01a891f009e 0x61c0f4811080cf 0x207c0fc81d3066e 0x1f404c8087022e))))))))) (q (q (q (q (q (q (q (q (w 0x247c0bf82cf009a 0x19e1608067006a 0x22619b818706c5 0x10142bd86310125) (w 0x2ac063838b0086 0x8c69d8dff0516 0x2c05e894906b6 0x10e488803500c6)) (q (w 0x45c19b814f186d 0x69407c82991082 0x4d404f81cc8117 0x146c07c826f0166) (w 0x371c0d2808b011b 0xffc6da408b8282 0x25c414480b1079a 0x2c666a843f0106))) (q (q (w 0xa2c061813b02c5 0xaa41d385fd013e 0x7a416e85970b2a 0x62439a8ae312ba) (w 0xcdc05887fb02ee 0x16a40988841022e 0x2340d280f90ac6 0x16a466a81a5012e)) (q (w 0x22c49a8dc70ac6 0xa6448089490282 0xd400580630086 0x2e01e80670022) (w 0xa641b183a10e69 0x2c01e88ca806b 0x2d8406a87e88017 0x231463888cd01d2)))) (q (q (q (w 0xf6465800101d6 0x2a021c48d00c5 0xcb403540678142 0xa64005801d0292) (w 0x37a033c0670b46 0xcb40a4408b8182 0x640338934811b 0x22c0ca40198016)) (q (w 0x252400580bd02e6 0x6600587690032 0x50409780f91b8d 0x6402780111202) (w 0x2e00587690016 0x51412181e301e9 0x46005810d01fa 0x2f4a00cc1c700c1))) (q (q (w 0x404145847102e2 0x1a4c05d810b13fa 0x3345f14067889e 0x326c0d3805d13fa) (w 0x17622780bb11fa 0x64080807d05a5 0x113c4a784ce8033 0x210200cc019021a)) (q (w 0x645c8803b1752 0x24ac465844f038e 0x18c48889010016 0x6402e80668033) (w 0x1d447a405d9202 0x9ba00cc01900ba 0x207c42080f101f2 0x1760c28193031a))))) (q (q (q (q (w 0x1a2a033c0f90251 0x73c5c089eb035e 0x36403e81b301c2 0x19c40f8327008e) (w 0x210401d807d010e 0x1aec48f892b08ba 0x8201dc00b0d26 0x73c14e8c2900d6)) (q (w 0x67c05280ab0ff6 0x1f404381650252 0xe8c5ed40218016 0x8405480e5126a) (w 0xce4495845d0076 0x86005891f00ba 0x63c030834503a5 0x30a41e589fb00ce))) (q (q (w 0x21c49a81650746 0x16745c8859f00fa 0x24ac465845d0042 0xa2a00cc0190016) (w 0x4a405280218156 0xee0e282f7010e 0x66c610835f02b1 0x56c245406182e6)) (q (w 0x19e05b81730246 0x33c06e8dff0251 0x66c0a4817301f2 0x78c0bc8af680d7) (w 0x36407d80df0316 0x1840a48173017e 0x207c34983270016 0x64349803b00d6)))) (q (q (q (w 0xee0db80199222 0x37c035caf703c5 0x2b0a045c0ab02f2 0x1ee4145409781f2) (w 0x1ae402d812b025a 0x1a4c07f817b01f2 0x7c4253405b8032 0x2ac094409f8bd6)) (q (w 0x122c5e981cf0772 0x249407284ef0143 0x16740b28185013e 0x2c00080ed02f6) (w 0x109c3a28aea8163 0x8440ad81790fea 0x1840ac82390416 0xa640a4819b0246))) (q (q (w 0x5942d180b51186 0xec05880eb0002 0x2c00c869300da 0x7b409980028167) (w 0x102c2158323062e 0x237c0c18ba30fa6 0x20b427f833f1922 0x23a001c80b02fa)) (q (w 0x1840ac832d09de 0x2f741dd408f8292 0x1ecc508878310be 0x67c3f483130f52) (w 0x17ac2d180290006 0x2cc047817d1016 0x16c0b2806d0382 0xec05880eb06da)))))) (q (q (q (q (q (w 0x22c11440038032 0x66c09186b900ce 0x3b407f80bf0292 0x2c40758003118a) (w 0xec05a80010d26 0x13c031800b0032 0x66005892a8007 0x202014c48d0381)) (q (w 0x20201dc4710c66 0x16e0ba80bf016a 0x404036c0870251 0x64c072408b80fa) (w 0x22c09085a5103e 0xc27b80470032 0x50448086930d76 0x1d4465408f8006))) (q (q (w 0x504480808f0163 0x18cc0ab408f8006 0x1f4c3e2828d0d46 0x2ec22e84f715ba) (w 0x23c001801900fa 0x14fc11840b18162 0x2b7414c80e50fae 0x640058b9109ee)) (q (w 0x2c6058808f0006 0x232c0b980bf0519 0x23c05880bb08ba 0x65a047c0030066) (w 0x4492817b089a 0x21c1e540b18016 0x1fc04740b38586 0x2a403d80e4817b)))) (q (q (q (w 0x54405880bd0b4a 0x400184f7008e 0x230a03dc00b011e 0x4a2058c00b00ea) (w 0xacc21787e90106 0xa640c9803b0956 0x40402d88c51016 0x16940a880b50002)) (q (w 0x1fc05880eb0016 0x23c001807b008e 0x1ae407f808e8077 0xee349803b0cee) (w 0x1e640c781d910bd 0x21c0f487d503f2 0x13dc19c824b191e 0xfac16182b911f2))) (q (q (w 0xc23b808f00be 0x17c0e0800b0076 0xec0018477011e 0x16c22681c080b7) (w 0x13dc23b805f07d6 0x16e01d808f0006 0x19dc35c8375011d 0x10203dc69300b6)) (q (w 0x198401d8003091a 0xec014807b00b6 0xe0318003011e 0x2ac5028b150515) (w 0x56c03381591702 0x371a014c123036a 0xc465817303ae 0x10604c80028077))))) (q (q (q (q (w 0x16e0d08101024d 0xc9c040809d103d 0x97c0f140678176 0x5a408181bb00f7) (w 0x18cc005809d0176 0x40c03d809280ff 0x694348887f00d2 0x137405b807d01f2)) (q (w 0x1a600580470006 0xa01ec03d0005 0x1a640f806903ae 0xac0e8874f091d) (w 0x22439a8969028e 0x1f4015c299007a 0x1a400185350d26 0x224056873480f7))) (q (q (w 0x5940d487fb053a 0x642cf8003009e 0xc01b8934811f 0x23c4654037809e) (w 0x1a403d802b006e 0x210400185350d26 0x24d41d18a0e8057 0x40408440378006)) (q (w 0x1a60d080b709aa 0x2e4404f8037009d 0xac0d0816500fa 0xae465800b0006) (w 0xc40f81a5093d 0xc9c34986770d6e 0xa015c02b009e 0x13c0b980b70052)))) (q (q (q (w 0xb6401d40298056 0xa60158029008e 0x2c461809f1249 0xde04f8b648057) (w 0x69401b803d1059 0x40db81650342 0x167400181ad02f6 0x122a01dc02901da)) (q (w 0x48c114815b0a9a 0x2fc05a80010336 0xc0b0813f02ea 0xa6014804f0076) (w 0x15a01dc00b0805 0x1d0419286a30632 0x1cd439b89690f8a 0x22f404f83ea807b))) (q (q (w 0x23e10282ea80f7 0x449285a30055 0x100a015c00b1256 0xae453d80530026) (w 0xac005892b0006 0x32431981548133 0x27e00184d500fa 0x15ac3ad802d0d85)) (q (w 0x1e2c2188b8f06ca 0x1f4c14e886b0e5e 0x1bbc64e80450fb6 0x198400185350672) (w 0x15842f5800f0b9e 0xb6014869b072e 0x34404381150165 0xe4c01688cb1332))))))) (q (q (q (q (q (q (w 0x26422e800d0d36 0xc29a809f0272 0x4c5b2404580fa 0x232a009c0030002) (w 0x210440f8187029a 0x264014805b06ce 0xc29a809f0272 0x167c022405b80fa)) (q (w 0x27c04c805b0026 0x1161b380028027 0x222016c59f0059 0x207c42086690e6a) (w 0xa4465815100d2 0x2c00982990006 0x69403f807680b7 0x4e4193881f09ae))) (q (q (w 0x4c001853500b6 0x11401b8b6080b7 0x16c000817b14f6 0x26400985a50006) (w 0x28c0828a168027 0x284c42d81bd0652 0x231c46285eb0ac2 0x4e40248900806f)) (q (w 0xa400185350282 0x104062881e808b 0x12600980291202 0x11433b802d16c9) (w 0x10401d8b610002 0x3402286770092 0x2c8456e402d8026 0x1e459d87d3084e)))) (q (q (q (w 0x17cc2f88057030a 0xf40af8363064a 0x24ec46586b70672 0x1984017800d0d26) (w 0x173c14c80030632 0x4c2d2807b0282 0xbe016802b0052 0x198414c800d006d)) (q (w 0x169403d81410b9e 0xb401580290026 0x35a017c02f0002 0x1f4c56e8a17085a) (w 0x1e43b78b3b06c6 0x17cc2f88057007a 0x2a40af831b064a 0x173c18c802f0672))) (q (q (w 0x169403d81410cc2 0x4c01682990056 0x3401480030a6a 0x240426a80550027) (w 0xc29a81390282 0x2fc033802b8052 0x2b62016c01305ee 0x24ec2838af10232)) (q (w 0x3c2e7866111d2 0x24ac2cf802b0052 0x2404001804d0016 0x23c49a400f805a) (w 0x4c17b80bf001e 0xac16b8012801f 0x24ec01e8362805b 0x2404015892b11d2))))) (q (q (q (q (w 0xa64009801d005a 0x4c046800b001e 0x14d46388138801f 0x4c00781750006) (w 0xb60db800e8057 0x2fc00180271a69 0xe00780b50026 0x3c514832d01ed)) (q (w 0x74015802d0532 0xc41d40278026 0x28040078001004e 0xac014802d0532) (w 0x4a2001c013003a 0xe0404d400f8202 0x36c0d880c908de 0x1f4036401388ba))) (q (q (w 0x28aa00ec45d01b6 0x10ec1e281f507f6 0x29405581ab039e 0x21c065812901f2) (w 0x1f405b81650046 0x8e001800b1292 0x21c0948bd30041 0x25240118527135e)) (q (w 0x22c480805f00fa 0x8da010c003008e 0x173c07c81a302d6 0x167c00c80211b8e) (w 0x21c08d800f1202 0x247a007c07d0032 0x8400780198372 0x8600e8032801f)))) (q (q (q (w 0x2524488800f07bd 0x6401080238006 0x3c00e83eb00be 0x34a007c02308ee) (w 0xc0ce89490062 0x3e0db800e8033 0x1e2c65581bf0129 0x1bc3ef401d8b9e)) (q (w 0x49403980830516 0x52c6c6809d186a 0x8e03286ca8043 0x21040cc806f0029) (w 0x47200ac09d022e 0x9e007832d00e2 0x42c5db80110791 0x46007844f021e))) (q (q (w 0xa60078337007d 0x59c2c582a3148d 0xb6a015c1a502da 0x14480402d82a6) (w 0x24140a1815c805f 0x5ec04a40318006 0x25240018143027a 0x63401440338006)) (q (w 0x88c01280228053 0x1c3c212884f061e 0x7c414c873f0e5e 0xcbc13a4023801e) (w 0x11fc2e983bb186e 0x2e6c1c8886908f6 0x8c3c3879d0f6a 0x3c0c985610532)))))) (q (q (q (q (q (w 0x960808cc88047 0x207c01280230ff5 0x24d4014884101e6 0x24ac49d8b910532) (w 0x2c00780130812 0xe6c1bb8be88047 0x1874317848301de 0x203c5c7859b0c36)) (q (w 0x1d9c3c581e903de 0x1cd439b8ae312ba 0x45c27c8d15066e 0xde007857d031a) (w 0x11f42788713004d 0x174434784ab0776 0x1ebc3c188690b9a 0x1cd439d873d12ba))) (q (q (w 0x1ab440f832d0dca 0x29c29480f30ff6 0xe7c2fd80371082 0x19ac00984090046) (w 0x24ec5c880bb0532 0x4e005800f1256 0x1cbc04982a905bd 0x21a440f87b5002a)) (q (w 0x6fc01287fb064e 0x7c401485931082 0x40405d8299126a 0x3c49585cf1722) (w 0x103412e40158016 0x2b8c3d781eb093a 0xcdc18c873b064a 0xa640c681171a2a)))) (q (q (q (w 0x8e00780030b9e 0x84352842f056d 0x36dc08485fb0956 0x89c1c4819900a2) (w 0x2e4408080bb0532 0x210449585cf0d7a 0x8c6e3800f0016 0x4c02380150afa)) (q (w 0x13c0318b911256 0xb2009c00b001e 0x1c9c0e181c9109e 0x20400e85930552) (w 0xa441e88390b9e 0x3c05d829903e2 0x8c49240158016 0x5600580151076))) (q (q (w 0xc9c3d588690fb9 0x3c01d85cf003a 0x54171809716c6 0x5ec357859d008e) (w 0x4c00080ff023e 0x4e031804f0202 0x21a43f483b116c1 0x11c2e7801d0f56)) (q (w 0x4040008d11118a 0x230c46580eb0b4a 0x44031800d0026 0x46019800b001e) (w 0x16942d180011249 0x4e005800f1722 0x4a2008c0750021 0x26bc245816f0772))))) (q (q (q (q (w 0xdb40278091181e 0x38c1f588f701da 0xc00889010382 0x25c1654015801e) (w 0x240c00a80291066 0x23dc07181c11a22 0x44480890507d6 0x46001800f0532)) (q (w 0x208c42287370111 0x24e41b381d5003a 0x104c000817b008e 0xc4467813d1292) (w 0x2c0018299125e 0x28740234015801e 0x140158dc6803b 0x560088015003a))) (q (q (w 0x4400a802f1209 0x5622e80118006 0xeba00ec0031291 0x8602380d90cd6) (w 0x35640e480b90ea1 0x173c5df832506a2 0x1cd44ae83370972 0x1cf43c187370f8a)) (q (w 0x4400782991a2a 0xe46a8826a8047 0x14463b8dff03ea 0x19ac11583a30592) (w 0x1ab44d78084804b 0xc4c1dd85e909de 0x207c0c880250ff6 0x11c06c80210cd6)))) (q (q (q (w 0x1440fa83e30046 0x1ebc3c182c91bfe 0x1cf41d18c770456 0x24468a89350e76) (w 0x232c474892b1276 0x3c14c891100ba 0xc4a010c00b002a 0x1fec19687a916a6)) (q (w 0x2ac2108035055a 0x30841c981cf126a 0x27cc4ea8bd30c56 0x232c01088410a4e) (w 0x3c00e891100ba 0x602010c91f0026 0x66407c81251c02 0x247c2468020804b))) (q (q (w 0x2d0c1c340218022 0x56c052828b1bfe 0x24440b983530156 0x3c00e8021017e) (w 0x247c24680150016 0x36b400d40218022 0x1c1d18a8b0456 0x207c057801e800f)) (q (w 0x121c0c2818708aa 0x4c2898337006a 0x262c420401b801e 0x1c49a82a50036) (w 0x26bc6ff828b0156 0x2c007851306b6 0x2400e80211196 0x1032003c01d0042)))))))) (q (q (q (q (q (w 0x1cec0f580790f5e 0xc941b18ae30e6e 0x173c14c80130632 0x45c0a7800f0022) (w 0x23a4495893b066e 0x694465805f1222 0x26005801101f2 0x213c11188971735)) (q (w 0x1c5439387070f2e 0x164c0e181c900f2 0x7c43d685ef0bda 0x3c00985cf0ac2) (w 0x3c14c83190022 0x314004881e8027 0x260a004c0111222 0x83c083839f0bf6))) (q (q (w 0x347c1ab81350032 0x68428d802504de 0x4c49a800f01f2 0x24ec49588e91196) (w 0x246e3800b1082 0x26008891100be 0x371c004817303ad 0x8400e800700be)) (q (w 0x1d2402540078022 0x10941118bfb1736 0x1df439f870f1422 0x28427783bb0f0e) (w 0x67c41183d50ffe 0x2440f88845012e 0x24e42d088f11286 0x5940c28299125e)))) (q (q (q (w 0x248c0bd800101da 0x54001800f08ee 0x1ac07340098016 0x48c03080ab02f2) (w 0x59400488cf0292 0x3c00380b502f6 0x592004c0030016 0x6b40bd8053042e)) (q (w 0x2600380090006 0x245c41c80911249 0x2c007800d1186 0x5ec05080ec8033) (w 0x244007401b800e 0x306c1938d8e803b 0x12e40c282990b9e 0x8a00fc011001e))) (q (q (w 0x61400f801d0636 0xdac3db8078803b 0x7240e185ed0bde 0x1eb408987350e6e) (w 0xcdc61b83630b26 0xa642e7856103e2 0x7448d8919106e 0x440c280070002)) (q (w 0x12fc405401d801e 0xa6460d8327085e 0x744608a6f026e 0x149c02c801907c6) (w 0x5940c2801b09de 0x3b4688859d008e 0x11dc003800102f6 0x54007800d0012))))) (q (q (q (w 0x1a8403040158016 0x5400780ff0292 0x240028009000e 0x10c0274009800e) (w 0x13a007c0110012 0x1449740158012 0xc005800f000e 0x17c4a180128017)) (q (w 0xb640068009002a 0x1400880030016 0x24e2005c00f000e 0x4005800f000a) (w 0x17a000c003000e 0x160088009064e 0x233c00280171045 0xc0008007001e))) (q (w 0xc0758c728007 0x40078007016a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h44 h56 h58 h59 h60 h64 h75 h76 h100 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3940,(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,(R u101 Z1939 101),(R Z2853 u120 120)⟩,⟨⟨(R u76 Z184 76),Z4016,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1169 85),Z2185,Z3195⟩,⟨⟨(R u76 Z501 76),(R Z4121 u60 60),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u76 Z1436 76),Z2394,Z3500⟩,⟨(R Z773 u75 75),(R u100 Z1749 100),Z2601,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3959,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1013 u28 28),(R u101 Z1998 101),(R u121 Z2931 121)⟩,⟨⟨Z331,Z4036,Z331,Z331⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2313 101),Z3247⟩,⟨⟨(R u76 Z605 76),Z4139,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u32 (R u30 Z1513 30) 32),Z2424,Z3568⟩,⟨(R u76 Z810 76),(R u100 Z1798 100),Z2651,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3978 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),(R Z2061 u120 120),(R u121 Z2978 121)⟩,⟨⟨Z400,Z4056,Z400,Z400⟩,Z1282,Z2345,Z3318⟩,⟨⟨Z657,Z4159,Z657,Z657⟩,Z1566,(R Z2459 u64 64),Z3620⟩,⟨Z894,(R u100 Z1863 100),(R u37 (R u21 Z2719 21) 37),Z3868⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3998,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1109 85),(R u44 Z2130 44),(R u57 Z3106 57)⟩,⟨⟨Z466,Z4089,Z466,Z466⟩,(R (R Z1366 u28 28) u59 59),Z2373,Z3357⟩,⟨(R Z718 u94 94),(R u32 (R u30 Z1620 30) 32),(R u57 Z2490 57),Z3708⟩,⟨Z931,(R u101 (R Z1904 u69 69) 101),Z2798,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3944,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,Z1958,(R u56 Z2875 56)⟩,⟨⟨Z262,Z4021,Z262,Z262⟩,(R u32 Z1187 32),(R (R (R Z2220 u75 75) u108 108) u123 123),(R Z3206 u94 94)⟩,⟨⟨Z505,Z4125,Z505,Z505⟩,(R u85 Z1484 85),Z2402,Z3510⟩,⟨(R u32 Z785 32),(R u100 Z1753 100),(R Z2618 u59 59),Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1025,(R u56 Z2019 56),(R u121 Z2939 121)⟩,⟨⟨Z343,Z4041,Z343,Z343⟩,Z1235,Z2325,(R Z3260 u123 123)⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z4143,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,(R u30 Z1518 30),Z2428,Z3575⟩,⟨(R u76 Z821 76),Z1808,(R u100 Z2676 100),Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3982,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),(R u57 Z2074 57),(R u121 Z2982 121)⟩,⟨⟨Z404,Z4060,Z404,Z404⟩,Z1317,Z2358,Z3323⟩,⟨⟨(R Z670 u69 69),(R Z4166 u60 60),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1579,Z2469,Z3645⟩,⟨Z899,(R (R u100 Z1868 100) u108 108),(R u101 (R u85 Z2745 85) 101),Z3876⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4002,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1131 21),Z2152,(R u57 Z3118 57)⟩,⟨⟨(R Z480 u12 12),(R Z4097 u60 60),(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1390 u75 75) u123 123),Z2377,Z3388⟩,⟨(R Z723 u94 94),(R u37 (R u1 Z1672 1) 37),(R Z2562 u58 58),Z3718⟩,⟨Z936,(R u37 Z1908 37),Z2806,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3950,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u37 Z1970 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z288,Z4026,Z288,Z288⟩,(R u56 (R u32 Z1191 32) 56),(R (R u44 (R (R Z2249 u12 12) u36 36) 44) u60 60),(R Z3210 u94 94)⟩,⟨⟨Z528,(R Z4130 u60 60),Z528,Z528⟩,(R u85 Z1493 85),Z2413,Z3517⟩,⟨Z792,Z1763,Z2639,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1037,(R Z2033 u36 36),(R u121 Z2943 121)⟩,⟨⟨(R Z352 u69 69),Z4045,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1248 57),Z2333,Z3293⟩,⟨⟨Z619,Z4148,Z619,Z619⟩,(R u32 Z1556 32),Z2433,Z3608⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1847 100),(R u100 Z2683 100),Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u121 Z2096 121),Z3096⟩,⟨⟨Z429,Z4081,Z429,Z429⟩,(R Z1337 u94 94),Z2365,Z3328⟩,⟨(R u30 Z687 30),Z1596,Z2477,Z3665⟩,⟨Z920,(R u37 Z1879 37),(R u56 Z2765 56),Z3881⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4006,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1154,(R Z2166 u108 108),(R u121 Z3143 121)⟩,⟨⟨Z491,Z4101,Z491,Z491⟩,Z1422,Z2383,Z3415⟩,⟨Z748,(R u101 (R u65 Z1698 65) 101),Z2579,Z3730⟩,⟨Z945,(R u37 Z1915 37),(R u56 Z2814 56),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨(R Z297 u69 69),(R Z4031 u60 60),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u56 (R u32 Z1200 32) 56),Z2299,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z532,Z4134,Z532,Z532⟩,(R u32 (R u30 Z1504 30) 32),Z2417,Z3525⟩,⟨(R u76 Z804 76),(R Z1787 u36 36),(R Z2645 u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3973,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1041,(R u100 Z2048 100),(R u121 Z2974 121)⟩,⟨⟨Z378,Z4051,Z378,Z378⟩,(R u121 Z1271 121),Z2341,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z648,Z4153,Z648,Z648⟩,(R u32 Z1560 32),Z2437,Z3616⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1854 100),(R u100 Z2693 100),Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u30 (R u21 Z1085 21) 30),(R u121 Z2109 121),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u65 Z449 65),Z4085,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,Z2369,Z3339⟩,⟨Z704,(R Z1600 u96 96),(R Z2484 u108 108),Z3672⟩,⟨Z925,(R u101 Z1891 101),Z2770,Z3885⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4012 u60 60),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1159 85),(R u44 Z2174 44),(R u30 Z3167 30)⟩,⟨⟨(R u76 Z497 76),Z4116,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1429,Z2389,Z3465⟩,⟨Z760,Z1729,Z2591,Z3747⟩,⟨Z957,(R u101 Z1934 101),Z2832,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3941,(R u1 Z6 1),(R u1 Z6 1)⟩,Z970,(R u101 Z1940 101),(R Z2855 u120 120)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4017,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 Z1170 85),(R Z2196 u59 59),Z3196⟩,⟨⟨Z502,Z4122,Z502,Z502⟩,(R u76 Z1440 76),Z2398,Z3501⟩,⟨(R Z775 u75 75),(R u100 Z1750 100),(R Z2615 u59 59),Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3960,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1014 u28 28),(R u101 Z2000 101),(R u121 Z2932 121)⟩,⟨⟨Z332,Z4037,Z332,Z332⟩,(R (R Z1232 u96 96) u120 120),(R u101 Z2317 101),Z3252⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z4140,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,(R u32 (R u30 Z1514 30) 32),Z2425,Z3570⟩,⟨(R u76 Z814 76),(R u100 Z1799 100),(R u56 Z2654 56),Z3817⟩⟩,⟨⟨⟨Z87,Z3979,Z87,Z87⟩,(R u85 Z1062 85),Z2064,(R u121 Z2979 121)⟩,⟨⟨Z401,Z4057,Z401,Z401⟩,Z1288,Z2346,Z3319⟩,⟨⟨(R Z666 u69 69),Z4160,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1569,Z2463,Z3635⟩,⟨Z896,(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2720 21) 37),Z3873⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,(R u85 Z1112 85),(R u44 Z2132 44),(R u57 Z3111 57)⟩,⟨⟨Z469,Z4090,Z469,Z469⟩,Z1372,Z2374,Z3359⟩,⟨(R Z720 u94 94),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u121 Z2516 121),Z3713⟩,⟨Z932,Z1905,Z2799,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3945,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u37 Z1959 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z272 u5 5),Z4023,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1188,(R (R (R Z2221 u75 75) u108 108) u123 123),(R Z3207 u94 94)⟩,⟨⟨Z510,Z4126,Z510,Z510⟩,(R u85 Z1487 85),Z2409,Z3512⟩,⟨Z786,(R u100 Z1754 100),(R Z2619 u59 59),Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1029,(R u56 Z2025 56),(R u121 Z2940 121)⟩,⟨⟨Z344,Z4042,Z344,Z344⟩,(R u57 Z1239 57),Z2329,(R Z3262 u123 123)⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u108 108),(R Z4145 u60 60),(R (R u76 (R Z616 u75 75) 76) u108 108),(R (R u76 (R Z616 u75 75) 76) u108 108)⟩,(R u30 Z1519 30),Z2429,Z3577⟩,⟨(R Z827 u96 96),Z1809,Z2677,Z3827⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),(R u57 Z2076 57),Z3089⟩,⟨⟨Z405,(R Z4062 u60 60),Z405,Z405⟩,Z1328,Z2359,Z3325⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,Z1591,Z2470,Z3649⟩,⟨Z901,(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2746 85) 101),Z3877⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4003,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1133 21),Z2161,(R u121 Z3132 121)⟩,⟨⟨(R u76 Z486 76),(R Z4098 u60 60),(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1391 u75 75) u123 123),Z2379,Z3395⟩,⟨Z724,(R u37 (R u1 Z1677 1) 37),(R Z2563 u58 58),Z3719⟩,⟨Z941,(R u37 Z1910 37),(R u56 Z2811 56),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u37 Z1971 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z291,Z4027,Z291,Z291⟩,Z1194,Z2276,Z3211⟩,⟨⟨Z529,Z4131,Z529,Z529⟩,(R Z1496 u94 94),Z2414,Z3519⟩,⟨(R u32 Z793 32),Z1765,(R Z2641 u123 123),Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3970,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1038,(R u100 Z2042 100),(R u121 Z2944 121)⟩,⟨⟨Z353,(R Z4047 u60 60),Z353,Z353⟩,(R u57 Z1251 57),Z2335,Z3296⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,(R u32 Z1557 32),Z2434,Z3613⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1848 100),(R u100 Z2687 100),Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3989,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R u121 Z2100 121),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u65 Z437 65),Z4082,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1338,Z2366,Z3331⟩,⟨(R u30 Z688 30),Z1597,Z2481,Z3666⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R u56 Z2766 56),Z3882⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4007,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1156 85),(R Z2167 u108 108),(R u121 Z3144 121)⟩,⟨⟨Z492,Z4102,Z492,Z492⟩,(R u76 Z1423 76),Z2385,Z3427⟩,⟨Z749,(R u101 (R u65 Z1703 65) 101),Z2583,Z3732⟩,⟨Z946,Z1931,(R u56 Z2815 56),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1010 u28 28),(R u101 Z1988 101),(R u57 Z2927 57)⟩,⟨⟨(R Z298 u69 69),Z4032,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1201 56),(R u101 Z2304 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z534 u12 12),Z4135,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u30 Z1507 30),Z2418,Z3540⟩,⟨Z805,(R Z1788 u36 36),(R Z2646 u123 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3974,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1045 21),(R u100 Z2050 100),(R u121 Z2975 121)⟩,⟨⟨Z379,Z4052,Z379,Z379⟩,(R u121 Z1274 121),Z2342,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z650,(R Z4156 u60 60),Z650,Z650⟩,(R u32 Z1561 32),(R u44 Z2446 44),Z3617⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1856 100),(R Z2695 u120 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3995,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),Z2112,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u65 Z450 65),Z4086,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u28 28) u59 59),Z2370,Z3341⟩,⟨Z708,(R Z1601 u96 96),(R Z2486 u108 108),Z3690⟩,⟨Z927,(R u101 Z1894 101),Z2778,Z3886⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4013,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1166 85),(R u44 Z2175 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u76 Z498 76),Z4117,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u76 Z1430 76),Z2390,Z3467⟩,⟨Z765,Z1730,Z2592,Z3756⟩,⟨Z962,(R u101 Z1936 101),Z2849,(R Z3915 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3942,(R u1 Z10 1),(R u1 Z10 1)⟩,Z971,(R u101 Z1941 101),(R Z2856 u120 120)⟩,⟨⟨(R u100 Z186 100),Z4018,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1171 85),(R (R Z2217 u108 108) u123 123),Z3198⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,(R Z1442 u96 96),Z2399,Z3508⟩,⟨Z777,(R u100 Z1751 100),(R Z2616 u59 59),Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3961,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1015 u28 28),Z2009,(R u121 Z2933 121)⟩,⟨⟨Z333,Z4039,Z333,Z333⟩,(R (R Z1233 u96 96) u120 120),(R u101 Z2320 101),(R Z3258 u123 123)⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z4141,(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,(R u32 (R u30 Z1515 30) 32),Z2426,Z3572⟩,⟨(R u76 Z816 76),(R u100 Z1800 100),(R u56 Z2660 56),Z3823⟩⟩,⟨⟨⟨Z88,Z3980,Z88,Z88⟩,(R u85 Z1064 85),(R u57 Z2067 57),(R u121 Z2980 121)⟩,⟨⟨Z402,Z4058,Z402,Z402⟩,(R u30 Z1305 30),Z2353,Z3321⟩,⟨⟨(R Z668 u69 69),Z4161,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1571,Z2464,Z3639⟩,⟨Z897,(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2736 85) 101),Z3874⟩⟩,⟨⟨⟨Z147,Z4000,Z147,Z147⟩,(R Z1128 u94 94),(R Z2142 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z478,Z4092,Z478,Z478⟩,Z1378,Z2375,Z3375⟩,⟨(R Z721 u94 94),Z1659,Z2537,Z3715⟩,⟨Z933,(R u37 Z1906 37),(R Z2802 u120 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u37 Z1961 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z284,Z4024,Z284,Z284⟩,(R u56 Z1189 56),(R u44 Z2224 44),(R Z3208 u94 94)⟩,⟨⟨Z524,Z4127,Z524,Z524⟩,(R u85 Z1488 85),Z2411,Z3514⟩,⟨(R u32 Z787 32),Z1755,(R Z2620 u59 59),Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3965,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1033,(R u56 Z2027 56),(R u121 Z2941 121)⟩,⟨⟨Z346,Z4043,Z346,Z346⟩,(R u57 Z1242 57),Z2330,(R Z3263 u123 123)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4146,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,Z1553,Z2431,Z3578⟩,⟨Z830,Z1811,(R u100 Z2681 100),Z3828⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1069 85),(R u57 Z2080 57),Z3091⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,(R Z1335 u94 94),Z2361,Z3326⟩,⟨(R u30 Z681 30),Z1592,Z2471,Z3651⟩,⟨Z903,(R (R u100 Z1870 100) u108 108),Z2753,Z3879⟩⟩,⟨⟨⟨Z173,Z4004,Z173,Z173⟩,(R u21 Z1140 21),(R Z2164 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z488 76),Z4099,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1392 u75 75) u123 123),Z2380,Z3397⟩,⟨Z742,(R u37 (R u1 Z1678 1) 37),(R Z2565 u58 58),Z3722⟩,⟨Z943,(R u37 Z1911 37),(R u56 Z2812 56),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3952,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z293,Z4028,Z293,Z293⟩,(R u56 (R u32 Z1197 32) 56),(R u37 Z2278 37),Z3231⟩,⟨⟨Z530,Z4132,Z530,Z530⟩,(R u32 (R u30 Z1501 30) 32),Z2415,Z3521⟩,⟨(R u32 Z797 32),Z1782,(R Z2642 u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1039,(R u100 Z2044 100),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z358,Z4048,Z358,Z358⟩,(R u121 Z1265 121),Z2336,Z3302⟩,⟨⟨Z645,(R Z4151 u60 60),Z645,Z645⟩,(R u32 Z1558 32),Z2435,Z3614⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1850 100),Z2688,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u30 (R u21 Z1078 21) 30),(R u121 Z2102 121),(R Z3100 u123 123)⟩,⟨⟨(R u65 Z440 65),Z4083,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1339 u94 94),Z2367,Z3333⟩,⟨Z701,Z1598,(R Z2482 u108 108),Z3668⟩,⟨Z923,(R u101 Z1889 101),(R u56 Z2767 56),Z3883⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4008,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1157 85),(R Z2169 u108 108),Z3155⟩,⟨⟨Z495,Z4114,Z495,Z495⟩,Z1424,Z2386,Z3428⟩,⟨Z753,(R u101 (R u65 Z1704 65) 101),Z2588,Z3735⟩,⟨Z954,(R u101 Z1932 101),Z2823,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3956,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1011 u28 28),(R u101 Z1995 101),(R u57 Z2928 57)⟩,⟨⟨(R Z322 u5 5),Z4033,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u56 (R u32 Z1202 32) 56),(R u101 Z2310 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z536 u12 12),Z4136,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u32 (R u30 Z1511 30) 32),Z2420,Z3563⟩,⟨Z807,(R u100 Z1796 100),Z2647,Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2052,(R u121 Z2976 121)⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R u121 Z1277 121),Z2343,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z651,(R Z4157 u60 60),Z651,Z651⟩,(R u32 Z1562 32),Z2450,Z3618⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1857 100),(R u37 (R u21 Z2710 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1105 85),Z2117,(R Z3104 u108 108)⟩,⟨⟨(R Z455 u75 75),Z4087,(R Z455 u75 75),(R Z455 u75 75)⟩,(R (R Z1364 u28 28) u59 59),Z2371,Z3351⟩,⟨Z710,(R Z1603 u96 96),(R Z2487 u108 108),Z3694⟩,⟨Z929,(R u101 Z1895 101),Z2796,Z3896⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4014,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1167 85),(R u44 Z2177 44),Z3186⟩,⟨⟨(R u76 Z499 76),Z4118,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u76 Z1434 76),Z2391,Z3473⟩,⟨(R Z771 u75 75),Z1732,Z2594,Z3758⟩,⟨Z967,(R u101 Z1937 101),Z2850,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3943,(R u1 Z15 1),(R u1 Z15 1)⟩,Z972,Z1957,(R u56 Z2863 56)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4020,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1182,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3205⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,(R u30 (R u21 Z1449 21) 30),Z2401,Z3509⟩,⟨(R u32 Z780 32),(R u100 Z1752 100),Z2617,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3962,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,Z2011,(R u121 Z2934 121)⟩,⟨⟨Z335,Z4040,Z335,Z335⟩,(R (R Z1234 u96 96) u120 120),(R u101 Z2322 101),(R Z3259 u123 123)⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u108 108),Z4142,(R (R u76 (R Z614 u75 75) 76) u108 108),(R (R u76 (R Z614 u75 75) 76) u108 108)⟩,(R u32 (R u30 Z1516 30) 32),Z2427,Z3574⟩,⟨Z818,(R u100 Z1801 100),Z2675,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3981,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1065 85),(R u57 Z2070 57),(R u121 Z2981 121)⟩,⟨⟨Z403,Z4059,Z403,Z403⟩,(R (R Z1312 u28 28) u58 58),Z2356,Z3322⟩,⟨⟨(R Z669 u69 69),(R Z4165 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1572,Z2465,Z3644⟩,⟨Z898,(R u100 Z1867 100),(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨Z153,Z4001,Z153,Z153⟩,(R u21 Z1130 21),Z2150,(R u57 Z3117 57)⟩,⟨⟨Z479,Z4093,Z479,Z479⟩,(R Z1389 u123 123),Z2376,Z3385⟩,⟨(R Z722 u94 94),(R u37 (R u1 Z1666 1) 37),Z2541,Z3716⟩,⟨Z934,(R u37 Z1907 37),(R Z2803 u120 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u37 Z1969 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z287,Z4025,Z287,Z287⟩,(R u32 Z1190 32),(R (R u44 (R (R Z2248 u12 12) u36 36) 44) u60 60),(R Z3209 u94 94)⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,(R u85 Z1490 85),Z2412,Z3515⟩,⟨(R u32 Z791 32),Z1758,Z2630,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3967,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1036,(R u56 Z2031 56),(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),Z2332,Z3291⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,(R u32 Z1554 32),Z2432,Z3579⟩,⟨(R u21 (R u1 Z836 1) 21),Z1817,Z2682,Z3829⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),Z3093⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1336 u94 94),Z2362,Z3327⟩,⟨(R u30 Z683 30),Z1595,Z2475,Z3663⟩,⟨Z906,(R u37 Z1873 37),(R u56 Z2764 56),Z3880⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4005,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1144 21),(R Z2165 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z489 76),Z4100,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1393 u75 75) u123 123),Z2382,Z3408⟩,⟨Z747,(R u101 (R u65 Z1692 65) 101),(R Z2567 u58 58),Z3724⟩,⟨Z944,(R u37 Z1913 37),(R u56 Z2813 56),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3953,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨(R Z296 u69 69),Z4029,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1199 32),(R u37 Z2285 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z531,Z4133,Z531,Z531⟩,(R u32 (R u30 Z1503 30) 32),Z2416,Z3524⟩,⟨(R Z799 u12 12),Z1785,(R Z2644 u123 123),Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3972,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1040,Z2046,(R u121 Z2973 121)⟩,⟨⟨Z377,Z4049,Z377,Z377⟩,(R u121 Z1268 121),Z2340,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,(R u32 Z1559 32),(R u44 Z2436 44),Z3615⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1851 100),(R u100 Z2689 100),Z3833⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u30 (R u21 Z1081 21) 30),(R u121 Z2106 121),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1340 u94 94),Z2368,Z3337⟩,⟨Z702,Z1599,(R Z2483 u108 108),Z3670⟩,⟨Z924,(R u101 Z1890 101),(R u56 Z2768 56),Z3884⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4011 u60 60),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1158 85),Z2170,Z3158⟩,⟨⟨(R u76 Z496 76),Z4115,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u76 Z1428 76),Z2388,Z3460⟩,⟨Z754,Z1712,Z2589,Z3746⟩,⟨Z956,(R u101 Z1933 101),Z2824,Z3911⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3958 u60 60),Z35,Z35⟩,Z1012,(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z323 u5 5),Z4034,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1220,(R u101 Z2311 101),Z3245⟩,⟨⟨(R u76 Z603 76),(R Z4138 u60 60),(R u76 Z603 76),(R u76 Z603 76)⟩,(R u32 (R u30 Z1512 30) 32),Z2421,Z3564⟩,⟨(R u76 Z808 76),(R u100 Z1797 100),(R u56 Z2648 56),Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3976,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u100 Z2055 100),(R u121 Z2977 121)⟩,⟨⟨Z399,Z4055,Z399,Z399⟩,(R u121 Z1280 121),Z2344,Z3317⟩,⟨⟨Z656,Z4158,Z656,Z656⟩,(R u32 Z1563 32),(R u44 Z2453 44),Z3619⟩,⟨Z883,(R u100 Z1860 100),(R u37 (R u21 Z2716 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3997,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u44 Z2128 44),Z3105⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,(R (R Z1365 u28 28) u59 59),Z2372,Z3352⟩,⟨Z715,(R u32 (R u30 Z1608 30) 32),Z2488,Z3707⟩,⟨Z930,(R u101 Z1898 101),Z2797,Z3897⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4015,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1168 85),(R u44 Z2179 44),Z3187⟩,⟨⟨(R u76 Z500 76),Z4119,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1435,Z2392,Z3491⟩,⟨(R Z772 u75 75),(R Z1734 u36 36),Z2598,Z3759⟩,⟨Z968,(R u101 Z1938 101),Z2851,Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
