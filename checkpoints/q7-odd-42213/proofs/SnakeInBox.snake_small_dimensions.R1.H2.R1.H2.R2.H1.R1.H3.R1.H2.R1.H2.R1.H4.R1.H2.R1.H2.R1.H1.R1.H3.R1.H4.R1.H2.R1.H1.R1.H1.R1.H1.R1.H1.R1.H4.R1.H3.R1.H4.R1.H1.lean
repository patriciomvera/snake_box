import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659019165736) (lf 57349) (lf 57349)) (lf 7315234853) (lf 5436465223) (lf 141303956299961)) (node (node (lf 96217938927759) (lf 117661971955796) (lf 96217938927759) (lf 96217938927759)) (lf 12282388627) (lf 2040023) (lf 3383707)) (node (lf 87421711769747) (lf 1548349) (lf 13134568224772871192612) (lf 3490133)) (node (lf 55528894341157) (lf 1153027620231119024) (lf 7449927727) (lf 126453501706256))) (node (node (node (lf 4630814725) (lf 125356405981236) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 12396716465226540220432) (lf 1711436586065690716)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759956) (lf 53332555817045) (lf 3326247)) (node (lf 121508719730829) (lf 139100906021045) (lf 61029808136231) (lf 3490145)) (node (lf 1368103) (lf 15369674949) (lf 141303419363537) (lf 126454307012636))) (node (node (node (lf 9597689991) (lf 15772074038) (lf 9597689991) (lf 9597689991)) (lf 62126769446957) (lf 132506252353681) (lf 9335178535360133824700)) (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 7010591510958326464662) (lf 139103322218701) (lf 3522869)) (node (lf 999903581552427150) (lf 35738356211759) (lf 909419) (lf 3375473)) (node (lf 127005875298439) (lf 1712327) (lf 2007267) (lf 126454441230366))) (node (node (node (lf 9731907719) (lf 14227767363) (lf 9731907719) (lf 9731907719)) (lf 106114751733905) (lf 1531274456545771540) (lf 141303419248833)) (node (lf 47832446984211) (lf 864792845495992488) (lf 1008928926440472734) (lf 3195205)) (node (lf 794641) (lf 864796144299262110) (lf 132507057823917) (lf 3383707)) (node (lf 828759099802173576) (lf 1925327) (lf 16712114389) (lf 15033172003)))) (node (node (node (node (lf 1204357) (lf 11275165736) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 14966989007) (lf 1153058410315284664)) (node (node (lf 113811198828687) (lf 14227955796) (lf 113811198828687) (lf 113811198828687)) (lf 33538661834789) (lf 2040033) (lf 3522835)) (node (lf 120407060603027) (lf 35738221977629) (lf 1099008066820260004) (lf 3424599)) (node (lf 95119098552453) (lf 680003) (lf 132507191861423) (lf 138548129792016))) (node (node (node (lf 13221568645) (lf 131953475846196) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 132506252353743) (lf 14020088513050138345532)) (node (node (lf 14161240211) (lf 15772418144) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 68725987057749) (lf 3195179)) (node (lf 990895282651873420) (lf 139101174472885) (lf 1108016365720846534) (lf 3228003)) (node (lf 56628540203047) (lf 1630279) (lf 1153054011731837104) (lf 138548935098396))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (lf 106114751783081) (lf 5704933395) (lf 25636585534)) (node (node (lf 117110136348821) (lf 2031851) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651826838) (lf 121510330736797) (lf 3506487)) (node (lf 6509813789) (lf 4228341815) (lf 1958123) (lf 3506547)) (node (lf 1384489) (lf 1712265) (lf 2023651) (lf 11275624488))) (node (node (node (lf 11342520453) (lf 15033172035) (lf 11342520453) (lf 11342520453)) (lf 8855301943827497320616) (lf 14832803989) (lf 3162371)) (node (lf 118208171532435) (lf 1531963) (lf 141302345490653) (lf 3342663)) (node (lf 319523) (lf 106115691421873) (lf 139104127590605) (lf 3539327)) (node (lf 1417379) (lf 7315529805) (lf 16980549813) (lf 1925283)))) (node (node (node (node (lf 1335431) (lf 138549740404776) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 13893165199) (lf 8389615675)) (node (node (lf 936828446616682632) (lf 138552693194836) (lf 936828446616682632) (lf 936828446616682632)) (lf 1387137825643986964) (lf 12765696388745191374874) (lf 3522841)) (node (lf 981886983818403986) (lf 68723570810925) (lf 1099008066820014244) (lf 3359067)) (node (lf 125905424130181) (lf 1728707) (lf 1974385) (lf 100066027552796))) (node (node (node (lf 11074183301) (lf 12214362166) (lf 11074183301) (lf 11074183301)) (lf 11745419407) (lf 16174948557) (lf 141304224653533)) (node (node (lf 5704425491) (lf 126459138850916) (lf 5704425491) (lf 5704425491)) (lf 1396146124410372118) (lf 68725718556749) (lf 3326251)) (node (lf 105014032031887) (lf 103915996946589) (lf 1108016365720617126) (lf 3457383)) (node (lf 96218610196615) (lf 14430101703) (lf 1007715) (lf 98966650126366))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 132504104607919) (lf 14295916691) (lf 141304224751841)) (node (node (lf 1237015) (lf 16913465468) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 8265136760400524181660) (lf 3309885)) (node (lf 6509813777) (lf 106115691405495) (lf 68727060930661) (lf 3219847)) (node (lf 97318121824421) (lf 745551) (lf 2056403) (lf 12215148598))) (node (node (node (lf 112710479126669) (lf 15435874371) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 188022327492630) (lf 3252619)) (node (lf 118209782210711) (lf 4228341787) (lf 106993846205060452603936802) (lf 3260747)) (node (lf 1368227) (lf 106115557171377) (lf 8855504637150434525356) (lf 98965710602256)) (node (lf 1532079) (lf 15906513101) (lf 16712130791) (lf 16912449571)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 8781650092566125265038) (lf 16980598971)) (node (node (lf 936845489248239752) (lf 14362173526) (lf 936845489248239752) (lf 936845489248239752)) (lf 101716973625493) (lf 14967070875) (lf 3178789)) (node (lf 86322065875085) (lf 106115557187765) (lf 7449927751) (lf 3342685)) (node (lf 125906229436549) (lf 55531042021381) (lf 7584194609) (lf 116558702215196))) (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 132505178579089) (lf 9445872513900345131228)) (node (node (lf 5704425477) (lf 138553766936676) (lf 5704425477) (lf 5704425477)) (lf 105015777091751) (lf 139103322218715) (lf 3391797)) (node (lf 855771350710796430) (lf 9298023808194401632412) (lf 7584129065) (lf 3342701)) (node (lf 127004935774343) (lf 14430036103) (lf 679987) (lf 116558836432926))) (node (node (node (lf 2751537159) (lf 15772155968) (lf 2751537159) (lf 2751537159)) (lf 132503030833321) (lf 8043744303020015894674) (lf 141304224555201)) (node (lf 5838725143) (lf 106115288703145) (lf 122610245099679) (lf 3375425)) (node (lf 794653) (lf 106115691307167) (lf 68726792429613) (lf 3441021)) (node (lf 6789194545579406164104) (lf 1794253) (lf 1728691) (lf 14227767331))) (node (node (node (lf 9961448981879765196806) (lf 2031683) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 12282405043) (lf 9076798001593970114710) (lf 3416479)) (node (lf 188437) (lf 16845889723) (lf 55531981545509) (lf 3178833)) (node (lf 29140078370853) (lf 869299194305118384) (lf 7584211047) (lf 116557896908816)) (node (lf 1053944579064430754) (lf 14832738445) (lf 16577781943) (lf 105564391079976))))) (node (node (node (node (node (lf 155653) (lf 123156577386536) (lf 155653) (lf 155653)) (lf 7315365933) (lf 7449747535) (lf 16712130745)) (node (node (lf 113810124972175) (lf 123159530176596) (lf 113810124972175) (lf 113810124972175)) (lf 12550824083) (lf 1843413) (lf 3408135)) (node (lf 102815008792731) (lf 35738222026805) (lf 130307497681061) (lf 3539285)) (node (lf 55528894275589) (lf 1153027620096901296) (lf 110620845065368920025317422) (lf 15771762704))) (node (node (node (lf 9463472261) (lf 126455917625396) (lf 9463472261) (lf 9463472261)) (lf 4228243471) (lf 15101206735) (lf 1711436586065690684)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (lf 9002839869819446395028) (lf 68725987057755) (lf 3408169)) (node (lf 846763051944411276) (lf 139100906021021) (lf 13208364209366475784230) (lf 3514795)) (node (lf 30239724216359) (lf 15369543813) (lf 141303419363505) (lf 15771861020))) (node (node (node (lf 10134560903) (lf 131953610063926) (lf 10134560903) (lf 10134560903)) (lf 62126769446953) (lf 1728595) (lf 9445872510601273245884)) (node (node (lf 117110136283283) (lf 16107044971) (lf 117110136283283) (lf 117110136283283)) (lf 9076653869361651925158) (lf 123709890863261) (lf 3359031)) (node (lf 8191210140077751713934) (lf 4362592311) (lf 876643) (lf 3482023)) (node (lf 6715398561535624495238) (lf 1630345) (lf 2007251) (lf 131951999451166))) (node (node (node (lf 11342520455) (lf 14228676692) (lf 11342520455) (lf 11342520455)) (lf 132504104607913) (lf 1531270608053633044) (lf 1157563659344281824)) (node (lf 47832447049751) (lf 1116994424628740264) (lf 1843297) (lf 3227973)) (node (lf 794689) (lf 1581121) (lf 139104396091597) (lf 3408255)) (node (lf 828759099802157192) (lf 1794243) (lf 16712114357) (lf 15033720928)))) (node (node (node (node (lf 1335429) (lf 15771959336) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 16040730831) (lf 2056315)) (node (node (lf 927837190414786694) (lf 15772319828) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661834773) (lf 136354475983060) (lf 3375385)) (node (lf 120409073885339) (lf 68723839311925) (lf 1062975421309026468) (lf 3473751)) (node (lf 125905692598437) (lf 811075) (lf 131407143362735) (lf 86871887822876))) (node (node (node (lf 10000375941) (lf 16644472884) (lf 10000375941) (lf 10000375941)) (lf 11879702671) (lf 123709085573265) (lf 141304224768237)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307680295) (lf 53332555767837) (lf 3244331)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 1108016365720846502) (lf 3309923)) (node (lf 56628540137479) (lf 56630687948871) (lf 1085498367919390896) (lf 10603487262))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 6107619411) (lf 25636487230)) (node (node (lf 117110136283269) (lf 16913358972) (lf 117110136283269) (lf 117110136283269)) (lf 9076653868811560468630) (lf 139103053717661) (lf 3522871)) (node (lf 253969) (lf 4228309039) (lf 1925347) (lf 3252619)) (node (lf 22542605918217) (lf 114362498449544) (lf 2023635) (lf 12080021539))) (node (node (node (lf 11342585993) (lf 15033983072) (lf 11342585993) (lf 11342585993)) (lf 8855301943827497320592) (lf 9003002017000365523092) (lf 3187075)) (node (lf 118209782145171) (lf 4228358203) (lf 1153045214564942032) (lf 3162443)) (node (lf 417827) (lf 106115691389105) (lf 139104127590573) (lf 85771570872336)) (node (lf 1532077) (lf 6241755205) (lf 16443547861) (lf 16107462768)))) (node (node (node (node (lf 1597575) (lf 100067638165556) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 16040845519) (lf 1007707)) (node (node (lf 7674638247921714299016) (lf 123159664394326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136010772) (lf 14967087323) (lf 3162395)) (node (lf 981886983952621714) (lf 68723570810909) (lf 1892455) (lf 3440987)) (node (lf 99517413499013) (lf 1859779) (lf 62129856946257) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 13087719478) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 14027432081) (lf 141304224653501)) (node (node (lf 3557007381) (lf 15301697636) (lf 3557007381) (lf 3557007381)) (lf 1396149973036613654) (lf 68725718556701) (lf 3178801)) (node (lf 122606218076303) (lf 139100905971885) (lf 7584145509) (lf 3228009)) (node (lf 127005338443943) (lf 15503843527) (lf 1007699) (lf 100066161770526))) (node (node (node (lf 13356032135) (lf 125357211287616) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 14698602707) (lf 141304224751809)) (node (lf 3691175955) (lf 106115288719529) (lf 123710025195679) (lf 3211583)) (node (lf 6510092319) (lf 106115691405471) (lf 68727060930637) (lf 3375485)) (node (lf 101716168335525) (lf 12175328519692063703106) (lf 2056371) (lf 12885426211))) (node (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (lf 3557187603) (lf 1540278906820018198) (lf 3293443)) (node (lf 118209782145159) (lf 12819341499) (lf 15504023779) (lf 3293515)) (node (lf 1466531) (lf 141300197728441) (lf 9298240007368015970476) (lf 100065222246416)) (node (lf 1925295) (lf 14832738501) (lf 16712130775) (lf 16912769148)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 1712209) (lf 16846119099)) (node (node (lf 1204243) (lf 15772336214) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 14698569883) (lf 3227941)) (node (lf 103914386186381) (lf 106115557187741) (lf 7449927719) (lf 3318163)) (node (lf 6641602578041397330052) (lf 11953868503918561476612) (lf 13577312605488510795824) (lf 117658213859356))) (node (node (node (lf 4764917767) (lf 125356540198966) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 16175079633) (lf 9445872513900345131196)) (node (node (lf 5704687637) (lf 15435915366) (lf 5704687637) (lf 5704687637)) (lf 105015777091735) (lf 123709890977949) (lf 3424565)) (node (lf 999886538786652302) (lf 1564735) (lf 197919610028132) (lf 3162479)) (node (lf 100617059360903) (lf 15503777927) (lf 1666398938913718322) (lf 117658348077086))) (node (node (node (lf 2751537157) (lf 131954281152576) (lf 2751537157) (lf 2751537157)) (lf 106114751766673) (lf 1744981) (lf 141303956250849)) (node (lf 3691175943) (lf 136902151184565) (lf 122609976598687) (lf 3408193)) (node (lf 6509797393) (lf 105015911309471) (lf 110016382146554406048989228) (lf 3506557)) (node (lf 828759099802173604) (lf 1925325) (lf 9224480056518695862450) (lf 14228414548))) (node (node (node (lf 9961593105864873607183) (lf 2031811) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 12550840499) (lf 1761493) (lf 3449251)) (node (lf 153933104447496) (lf 12550824091) (lf 7315693637) (lf 3375445)) (node (lf 29139809902597) (lf 9445602264933595545776) (lf 7584211023) (lf 117657408552976)) (node (lf 1417261) (lf 15906480269) (lf 16577650871) (lf 11274838056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 7449731143) (lf 17249018101)) (node (node (lf 113811198713999) (lf 125358553464916) (lf 113811198713999) (lf 113811198713999)) (lf 6863008549520194945170) (lf 16711950549) (lf 3211535)) (node (lf 120407194837147) (lf 68723570860085) (lf 130307497435301) (lf 3359063)) (node (lf 88255274378863047984037892) (lf 565315) (lf 132507192058063) (lf 131951059927056))) (node (node (node (lf 10000343173) (lf 12080472116) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 16174948559) (lf 1711436586065559612)) (node (node (lf 14161207443) (lf 126458870415456) (lf 14161207443) (lf 14161207443)) (lf 9002857884217955877012) (lf 68725718605909) (lf 3522857)) (node (lf 990878240020267148) (lf 106115557138605) (lf 127008828350631) (lf 3539297)) (node (lf 30239321546759) (lf 125908377182341) (lf 141303419347121) (lf 131951865233436))) (node (node (node (lf 11208302727) (lf 16644489270) (lf 11208302727) (lf 11208302727)) (lf 91880723694654925561987088) (lf 5839167571) (lf 25636585582)) (node (node (lf 99516339626117) (lf 16108052592) (lf 99516339626117) (lf 99516339626117)) (lf 9076653869361651925142) (lf 139103322218653) (lf 3408183)) (node (lf 253981) (lf 4362592303) (lf 1007723) (lf 3359091)) (node (lf 8486285992611741450374) (lf 1712325) (lf 2007219) (lf 16644292638))) (node (node (node (lf 92918464454789) (lf 14362001475) (lf 92918464454789) (lf 92918464454789)) (lf 132503030800529) (lf 1531274456545656852) (lf 1157563659344281792)) (node (lf 47832446984199) (lf 1116998273120780456) (lf 6510321745) (lf 3293509)) (node (lf 10625756967207314882576) (lf 4362592317) (lf 139104396091565) (lf 3441023)) (node (lf 10994736881380318609442) (lf 1925339) (lf 16980549861) (lf 15302156388)))) (node (node (node (node (lf 1597573) (lf 131952670539816) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 14966972615) (lf 1024123)) (node (node (lf 97316510998665) (lf 131955623329876) (lf 97316510998665) (lf 97316510998665)) (lf 1387141674136125476) (lf 1794139) (lf 3408153)) (node (lf 102815008776339) (lf 68723839311917) (lf 1099004218327990436) (lf 3490135)) (node (lf 99517145063557) (lf 1614019) (lf 1080995317913600174) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 138550545711156) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 132505178595473) (lf 139105067180253)) (node (node (lf 1220629) (lf 16644833376) (lf 1220629) (lf 1220629)) (lf 1396149973036711974) (lf 68725987057741) (lf 3260715)) (node (lf 990895282651824268) (lf 139101174472877) (lf 1071983720075411622) (lf 3342691)) (node (lf 88859811084653856798556166) (lf 56630687883271) (lf 1153054011731607728) (lf 10940039198))) (node (node (node (lf 13355835527) (lf 116561118134336) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 5839151123) (lf 210014909087806)) (node (node (lf 954848892909928580) (lf 16644964464) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115288719541) (lf 139103053652125) (lf 3178813)) (node (lf 532511) (lf 4228309023) (lf 2056427) (lf 3449251)) (node (lf 2751782921) (lf 647245) (lf 2023603) (lf 12080930868))) (node (node (node (lf 86321394720901) (lf 15301640259) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 1761367) (lf 3195139)) (node (lf 100615985488007) (lf 4094124059) (lf 1859683) (lf 3195211)) (node (lf 811043) (lf 141300197744825) (lf 130307497500845) (lf 86871082516496)) (node (lf 1925293) (lf 7315497029) (lf 16443547829) (lf 2031651)))) (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 14966972559) (lf 1007675)) (node (node (lf 936845489248256140) (lf 125358687682646) (lf 936845489248256140) (lf 936845489248256140)) (lf 99517816152213) (lf 14967070931) (lf 3195163)) (node (lf 1286173) (lf 95507501207548606221221916) (lf 6913024071) (lf 3277149)) (node (lf 125906229502117) (lf 1613893) (lf 7584211025) (lf 10469531676))) (node (node (node (lf 13221798021) (lf 116560447045686) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 132506252353741) (lf 139104664527069)) (node (node (lf 5704491029) (lf 15772450916) (lf 5704491029) (lf 5704491029)) (lf 11437260579116744491030) (lf 105180088500219139439820828) (lf 3244337)) (node (lf 105014031999119) (lf 139100905971869) (lf 6913040425) (lf 3178861)) (node (lf 100616656707719) (lf 13893165191) (lf 1007667) (lf 105563719991326))) (node (node (node (lf 7305658333200028598407) (lf 126456722931776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751766697) (lf 14430134419) (lf 141304224686305)) (node (lf 5838659603) (lf 136902151184567) (lf 123710025162911) (lf 3309887)) (node (lf 237585) (lf 106115691372719) (lf 68727060930605) (lf 3391869)) (node (lf 101716705222823) (lf 1695949) (lf 1859795) (lf 12886237248))) (node (node (node (lf 918828891648401540) (lf 16107044931) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959873587) (lf 188022327394326) (lf 3326211)) (node (lf 963857191810515078) (lf 16845873339) (lf 1876069) (lf 3342667)) (node (lf 1859747) (lf 141300197728433) (lf 9298226494919463764140) (lf 105562780467216)) (node (lf 1532067) (lf 15906480325) (lf 16712130743) (lf 98967321215016)))) (node (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 62128917192783) (lf 1135045110511911098)) (node (node (lf 82814444134824463330082835) (lf 131955757547606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 6936804533563976614036) (lf 9224371956933029675162) (lf 3211559)) (node (lf 121506572230797) (lf 139101174472891) (lf 6912794663) (lf 3375457)) (node (lf 8412490009117514285188) (lf 11953940561512599404548) (lf 141303419363565) (lf 123155772080156))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 15101206673) (lf 9445872513900345000124)) (node (node (lf 46732801187861) (lf 15772467302) (lf 46732801187861) (lf 46732801187861)) (lf 101717107859607) (lf 121510733455517) (lf 3473717)) (node (lf 999903581552459926) (lf 35738356244535) (lf 197918938923048) (lf 3285391)) (node (lf 127005875364007) (lf 8486466157489704943750) (lf 2023669) (lf 123155906297886))) (node (node (node (lf 2751602697) (lf 16644571200) (lf 2751602697) (lf 2751602697)) (lf 132504104607917) (lf 1531274456545771588) (lf 141303956250817)) (node (lf 5838659591) (lf 136901614280873) (lf 1008928926708973774) (lf 3547567)) (node (lf 6510092317) (lf 105015642808479) (lf 139104396091621) (lf 3539325)) (node (lf 792726454291169416) (lf 1695939) (lf 16980582645) (lf 14362001443))) (node (node (node (lf 87420906365063) (lf 16912449603) (lf 87420906365063) (lf 87420906365063)) (lf 12148170899) (lf 1843415) (lf 3514795)) (node (lf 10404224882845128286226) (lf 16845856923) (lf 6778560549) (lf 3391829)) (node (lf 55528894308389) (lf 1153027620231151800) (lf 7584210991) (lf 123154966773776)) (node (lf 4094042157) (lf 8707854109071898083468) (lf 1117028512710705334) (lf 13087604776))))) (node (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 12322920481182758518798) (lf 17249018041)) (node (node (lf 96217938911367) (lf 126458065109076) (lf 96217938911367) (lf 96217938911367)) (lf 1482805) (lf 2040021) (lf 3391763)) (node (lf 102814874558611) (lf 35738221977645) (lf 1099008066820260036) (lf 3408215)) (node (lf 99517413531813) (lf 581699) (lf 132507192058031) (lf 16644177936))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 14027448465) (lf 14020088513050138345532)) (node (node (lf 12013756563) (lf 15033262176) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424645268) (lf 53332555767885) (lf 3162411)) (node (lf 990895282651873428) (lf 106115557138589) (lf 131407143297191) (lf 3195235)) (node (lf 56628540153895) (lf 8412670172895966150788) (lf 1153054011731837136) (lf 16644276252))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 91882494649641645491191824) (lf 6107603027) (lf 210014909087806)) (node (node (lf 117108525670533) (lf 2031723) (lf 117108525670533) (lf 117108525670533)) (lf 9076626847213796245654) (lf 139103053717709) (lf 3424567)) (node (lf 4362330141) (lf 4362592287) (lf 1941739) (lf 3391859)) (node (lf 8486322024707295297670) (lf 1613961) (lf 2056439) (lf 138549069316126))) (node (node (node (lf 9731907717) (lf 14362894422) (lf 9731907717) (lf 9731907717)) (lf 132504104607889) (lf 14295916741) (lf 1157563658807279808)) (node (lf 100615985488019) (lf 1116998273120764072) (lf 193520556802128) (lf 3227975)) (node (lf 303139) (lf 1441187619047702576) (lf 132507057627309) (lf 3506559)) (node (lf 1433773) (lf 1053962173398220994) (lf 16980549845) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 16644374568) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 16040714439) (lf 8389615707)) (node (node (lf 792713258540826760) (lf 16644735060) (lf 792713258540826760) (lf 792713258540826760)) (lf 1387141674136125460) (lf 6241869851) (lf 3490073)) (node (lf 120409073901723) (lf 68723839311901) (lf 9003074083391570215076) (lf 3539287)) (node (lf 125906229469349) (lf 1630403) (lf 1076488969238724782) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 15101206733) (lf 139105067049149)) (node (node (lf 3556941843) (lf 138553498501216) (lf 3556941843) (lf 3556941843)) (lf 1396149973036711958) (lf 68725987057693) (lf 3309867)) (node (lf 87421577519247) (lf 139101174472861) (lf 1108012517094375590) (lf 3457381)) (node (lf 100617059377319) (lf 12027736546106338197510) (lf 1153054011597390000) (lf 92369580261406))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 14698586323) (lf 141304224751857)) (node (node (lf 954862087049461892) (lf 138554572243056) (lf 954862087049461892) (lf 954862087049461892)) (lf 101717107974313) (lf 9298167940976811344076) (lf 3277117)) (node (lf 794655) (lf 96111964126363120197550110) (lf 1941613) (lf 3187075)) (node (lf 10920688686960707141640) (lf 745549) (lf 2056419) (lf 12214255651))) (node (node (node (lf 95118293082253) (lf 15302418532) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 188022327492678) (lf 3227907)) (node (lf 118208171532423) (lf 8254890043) (lf 6913040483) (lf 3244363)) (node (lf 1351843) (lf 141300197744817) (lf 139104127393965) (lf 10939924496)) (node (lf 1433763) (lf 7315628109) (lf 16443416757) (lf 2031779)))) (node (node (node (node (lf 1597587) (lf 12080144436) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 16040714383) (lf 16980599003)) (node (node (lf 936845489248256136) (lf 126458199326806) (lf 936845489248256136) (lf 936845489248256136)) (lf 103916265447589) (lf 16846151899) (lf 3211553)) (node (lf 33537051025429) (lf 95509714830349899919622172) (lf 6913024039) (lf 3293533)) (node (lf 125905692565637) (lf 55531042086981) (lf 7584194641) (lf 13087506460))) (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 123709085556881) (lf 139104127525053)) (node (node (lf 3556941829) (lf 16644866148) (lf 3556941829) (lf 3556941829)) (lf 101717107957927) (lf 105181121531399715726917660) (lf 3375413)) (node (lf 122608365592719) (lf 139100905906333) (lf 7584145449) (lf 3309933)) (node (lf 127005875314855) (lf 15503909063) (lf 811091) (lf 13087522846))) (node (node (node (lf 1122313) (lf 12885778496) (lf 1122313) (lf 1122313)) (lf 97318390276241) (lf 14698569875) (lf 141304224686273)) (node (lf 3691241495) (lf 136901614297257) (lf 123710025097375) (lf 3350935)) (node (lf 532509) (lf 106115691372703) (lf 68726792429645) (lf 3416479)) (node (lf 101716705222821) (lf 1679555) (lf 1859763) (lf 1597603))) (node (node (node (lf 918828892453707908) (lf 16107724912) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405331) (lf 14430036119) (lf 3350935)) (node (lf 963870385950048390) (lf 12819325083) (lf 59930162520101) (lf 3457359)) (node (lf 1351717) (lf 141300197695665) (lf 1957999) (lf 13087408144)) (node (lf 1925307) (lf 15906611405) (lf 16577781975) (lf 100066832859176)))) (node (node (node (node (lf 4630683653) (lf 123157382692916) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 62128917192721) (lf 2072701)) (node (node (lf 10134659219) (lf 16644751446) (lf 10134659219) (lf 10134659219)) (lf 9002857885867424759972) (lf 1810525) (lf 3309863)) (node (lf 103914386137229) (lf 103916399665309) (lf 61029808365639) (lf 3408225)) (node (lf 8412526040113556504708) (lf 15369609413) (lf 132507192107185) (lf 125354795368476))) (node (node (node (lf 79187223900077411688054791) (lf 12214689846) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62126769446959) (lf 16174948497) (lf 9445872513899808129212)) (node (node (lf 99516339626131) (lf 16644882534) (lf 99516339626131) (lf 99516339626131)) (lf 135802505322663) (lf 139103053766813) (lf 3506485)) (node (lf 999903581552459918) (lf 4362592315) (lf 893035) (lf 3342703)) (node (lf 127005338427527) (lf 1630405) (lf 2056437) (lf 125354929586206))) (node (node (node (lf 92918464454791) (lf 138551351017536) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833297) (lf 12544200348022960848916) (lf 141303956119745)) (node (lf 5838921751) (lf 136902151184553) (lf 1008928926708973726) (lf 3178821)) (node (lf 532497) (lf 864796144299327662) (lf 132507057823949) (lf 3359103)) (node (lf 828755251310133384) (lf 1794255) (lf 16712114405) (lf 14362632278))) (node (node (node (lf 113809185431687) (lf 16913031292) (lf 113809185431687) (lf 113809185431687)) (lf 12550856883) (lf 16711950551) (lf 3547567)) (node (lf 10404369013426501156891) (lf 9224227824150620029082) (lf 59930162274341) (lf 3424597)) (node (lf 29140078338053) (lf 1153027620231151792) (lf 7449927759) (lf 125353990062096)) (node (lf 4094009381) (lf 1695823) (lf 17249018103) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb0616085cd0591 0xa7614e85c5054d 0x64e06281930662 0xa72164c2790589) (w 0x1922469c0c5031a 0x235e1a688d58c1a 0x48a46cc44508e1 0x192246dc20b041a)) (q (w 0x14420c48dd8b66 0x8b408984d70282 0x18fa089c1f10452 0xa3a31fc6430b7e) (w 0x237e13786438176 0x1b0a470c7610e09 0x1d5c3aa48e38ec2 0x1884473c71f11cb))) (q (q (w 0x16402d800491d3 0x142c2e0851091d7 0xd2c0d182ac8a17 0x1a64355818503ca) (w 0x19a4337866b0ce2 0x175c2954511800a 0x15e432346998b9a 0x23be470868a91db)) (q (w 0x1b2432485b5055d 0x1c3433d867d0eca 0x16e423848f18e12 0x23d613782ae91e7) (w 0x1d7a47bc44508c1 0x23ee3a988f98ec2 0x23f630686250c92 0x23fe08080bf0245)))) (q (q (q (w 0x111407188f108e1 0x240e059828e9203 0x446140827f0221 0x2082482c0d908e9) (w 0x241e414882d0aba 0x2426329865110a1 0x2424457865f10bd 0xd4c1ac81f89217)) (q (w 0x243e243881a921b 0x121c42649119056 0x1bea48ac85d1227 0x246638289178ec2) (w 0x246e34087450b75 0x1ada48ec74d0d75 0x1d5c37e491f91c6 0x1c82491c71f1243))) (q (q (w 0x183432247218e46 0x249e3ad8624924b 0x1912494c74d0dfd 0x1d3c366492b8b66) (w 0x24be33e8766925b 0x117a498c60d0c8d 0x22d40fc445f888a 0x24ce0b78187031e)) (q (w 0x183449ac3430c91 0x24e63b086d8926f 0xa8234ac7510d29 0x9540fc493b8b9a) (w 0x24fe1318382927b 0x19124a0c26f0521 0x177441649438b6a 0x16d432349458bc6))))) (q (q (q (q (w 0x25262ae863e928f 0x252e2ee85e7111d 0xa7a4a6c2630b51 0x1c6c379494f831e) (w 0x25460f283d30d5e 0x254e2f485dd1055 0x30c4aac27d0541 0x25661dc801892af)) (q (w 0xb124adc1870539 0xca431e495d8676 0x79433b86b092bf 0x258646e846e8d63) (w 0x258e19a85e90c79 0x192a4b2c61903f1 0x8140fc49678af2 0x25ae3ab86b892d3))) (q (q (w 0x21ee3f7887b0031 0x25b626685630c7d 0x25be38087230d7d 0x25c60db85f90a61) (w 0xb024b9c3350541 0x24e43af4975835e 0x9540c381e29273 0x25e6391870092ef)) (q (w 0x25624bdc2dd0c11 0x98c0f14959871e 0x5bc0b881de92fb 0x26062da864892ff) (w 0x118a4c1c4bf07cd 0x1abc0f249858b72 0x261e0dc81e08d5f 0x12724c4c4c512c5)))) (q (q (q (w 0x11c2084c4570212 0x1edc00c498b91ba 0x17ec16347ad8f5a 0x5c40b987d10f6f) (w 0x9e42f48972931b 0x263e13181e092e7 0xa3c48ec91d0eb1 0x2cc25783130c4a)) (q (w 0x264e30686249323 0x188a4cac60d0c45 0x89c1bc48fb91f6 0xfd42b94997845e) (w 0x103424c84dc9333 0x143224cc1410272 0x1c14237499b8742 0x1c344b0499d8d02))) (q (q (w 0x1b2433d867d0eca 0x25861a182ad0d8e 0x1d944cfc74d0e11 0x24d44d1c46f1343) (w 0x25864b085b50b72 0x1b1e3b2874d0d8d 0x19ba4d2c649055a 0x1435589a78e96)) (q (w 0x143410785729353 0x83c0f149ab8a0e 0x7e24d6c5730412 0x1bba4d7c3210666) (w 0x269e1e98005134e 0x1a044d8c7530c41 0x23a647484e69367 0x1bba473c8e70c49)))))) (q (q (q (q (q (w 0x9e415149b58e96 0x26764ce86fa936f 0x26e608284bf0939 0xab24ddc5690a0d) (w 0xcdc0fc49bd84de 0x13344c143238646 0x4ec17b835e9307 0x19dc33a42f78282)) (q (w 0x19d613e80aa86bf 0x143410485a51331 0xb740c7850903c6 0xd6c10581f88b4b) (w 0x9e416482a30542 0x266605f80188cef 0x141a4dfc27f0bb5 0x270e22e89c1872a))) (q (q (w 0x1c324e2c8e10ea5 0x272636489c78e46 0x25524e5c0a301ed 0x234c00c8955817e) (w 0x273e13f81f8939b 0x23524e8c0c512e5 0x1d4c3b2862506ca 0x1c1438486810cf6)) (q (w 0x12a4306844508de 0x2756306862093a7 0x275e25580bd08c1 0x18641f3856f03f1) (w 0xc8c31f863d0c2e 0xd344d249839306 0xd441be49d98c1a 0x2776180837e93b7)))) (q (q (q (w 0x277e0b080970ee9 0x278641d85511085 0x26f24f1c44508dd 0x27963a986810d86) (w 0x27944f3c3b71039 0x16b410485a693d3 0xf042d6888c93d7 0x7540e149ed890e)) (q (w 0x58c42749ef844e 0x5c40e182df13e3 0x27d6243888093e7 0x11d44fbc9c90561) (w 0x20d24fcc0df04de 0xea44fc89fb890e 0x68416a82db1222 0x27fe24387fe93fb))) (q (q (w 0x1ed2500c1631229 0x280e271814f0932 0x27f64fa89fd1401 0x281641789f91029) (w 0x27f2348c67f0d21 0xf042d349fd876e 0xe04195890c940f 0xc6c1be4a098706)) (q (w 0x282e12a81f9121a 0x1ee43cc8a0d9412 0x20d413789d91322 0x6840b881b70366) (w 0x1de2507c60d1116 0x284e1338a1182c2 0x1ffc50985391119 0x283c29c87fe9427))))) (q (q (q (q (w 0x149c5078a1313da 0x177c4428163109a 0x18242f085e31036 0x20da4f6c9fd0be2) (w 0x27f62308445076e 0x20a24f0c94d13c1 0x25362a78551129a 0x279e230844513cd)) (q (w 0x282c507c1631029 0x1a043af88d70f62 0x20a2505c8270ea6 0x18842a78551140e) (w 0x282e30684a91416 0x153c2a885a91051 0x25841a189e89427 0x235c3d88a09102a))) (q (q (w 0x18843a986810ebe 0x5c41d48a0b1426 0x6cc25485270342 0x178c41381b71026) (w 0xedc4f949e98c1a 0xb7c40a89611417 0x14c0d083a913d2 0x6dc2f188130366)) (q (w 0x18844a68a0e93d3 0x1e3a4a6c60d0eb2 0x27a44f38a13816a 0x178c4a6867b0dfe) (w 0x283a4a6c4a90a4e 0x182416e89e785be 0x18224a6c5f1129a 0x17c441085df13ce)))) (q (q (q (w 0x178c4bd494d929a 0x279e494875892f7 0x153c1ca862108ca 0x282a4f4c5090a1a) (w 0x1a0436182b101be 0x282e02981a10ea6 0x153c2a885a910b5 0x27a44298a0b0c42)) (q (w 0x1494293860d02c6 0x17c430480bb0952 0x16cc2304a0b84de 0x19f43ac87010c4a) (w 0x283e35d86bf0cf6 0x25340d981b71415 0x7540e982df12f6 0x27f20eac5f10c12))) (q (q (w 0xc2c312875b12f2 0xb7c0ea882f0c1a 0x2ec0db84a90c12 0x7562f8897b129a) (w 0x1aac0f283b71131 0x36c002866f0ce2 0x27f44f282b10696 0xc4418281670042)) (q (w 0x1114224828f0522 0x119423083850b72 0x19ec36186bb0dfe 0x2ec3a987590d02) (w 0x27cc1be884e93cb 0x1b0c156833b076e 0x13fc14886b70d02 0x9bc0d981b700a6))))))) (q (q (q (q (q (q (w 0x118422284650342 0x283227fc4a90176 0x1efc45a879f05be 0x19bc002479f90a6) (w 0x1aac1c487bf8ce2 0x13dc0c181e50b76 0xd2c06980db02ce 0x1afc15682b10522)) (q (w 0x1a0433e86c30e8a 0x1e7c27f86fb0e02 0x6cc0b8826f13b2 0xc4418081630176) (w 0x14fc3128313060a 0x6840db89e50c42 0x20ba156c60d0952 0x18842a782ad13c2))) (q (q (w 0x684306816313ca 0xab60db84a90a4e 0xab227bc30111bd 0x25ec4a681d50bbe) (w 0x177c4f441d58be2 0x19ec37f8460855b 0x189414787590b72 0x177c28344ff941e)) (q (w 0x177c2a888948e8b 0xb545038609113a 0x153c2378837109e 0x19ec38287590c42) (w 0x118437d86ff0d02 0x12a41d485b904de 0x11bc44a479f8c1a 0x153c2a881770a16)))) (q (q (q (w 0x1d6435f86210522 0x1a0433d867d0e0a 0x118437d86ff0e02 0x225237fc60d0952) (w 0x25362a785510e8a 0x5dc0be82ad1129 0x19ec35d8291055b 0x11144a686210eb2)) (q (w 0x1bfe30684a90dfe 0x2676222899d08c1 0xe5450386ff1139 0x1c0431084650a9e) (w 0x1afc33d867d0eb2 0x1e7c15682910d76 0x149429385f1076e 0x13fc18583a9133a))) (q (q (w 0x1182156c4a90c1a 0x89c1bf46bb8b72 0x2ec1564701845e 0x106c2d342ad93da) (w 0xab41db88008f3f 0x12a41d480bb133a 0x15d2156c9ed03aa 0x27862d485ad07e2)) (q (w 0x18824f9c1030279 0x1bec3a9845d09f6 0x111423787050d02 0x20841db860d103a) (w 0x12a41d485e30bbe 0x281e180862493fb 0xb543a981c30e02 0x274c38288150d02))))) (q (q (q (q (w 0xedc40e844508de 0x12a402981710752 0x253444e4a0b8c1a 0xf040b189de941b) (w 0x70c11882270786 0x5c450582d105b6 0xab44fe860900a6 0x7562f889ed03aa)) (q (w 0xab605d830b09fd 0x18824efc6b10e7d 0x273c16249ed87da 0xa7a505c171037a) (w 0x19fc3524a1584f2 0x1b2e33f86ca8d4b 0xa84469827d0031 0x28660d981f8942f))) (q (q (w 0x20542a8865d1051 0x40c0944a1b9042 0x250605d8940943b 0x79233fc67f0d81) (w 0x65450a46c19352 0x26de16889b69353 0x283e2da8a0f051d 0xab6156830b0176)) (q (w 0x1182355c6ab03c9 0x188250fc62113ce 0x1bec3a984610b66 0x16d42dc8a1e9443) (w 0x289637783d29447 0x7e2513c3271399 0xc7c0fc4a298632 0xb7450b8a2b8662)))) (q (q (q (w 0x11742d98624942f 0x28b633c86fd0eaa 0x1a32517c5d30549 0x1e92518c6b90eae) (w 0xe543a24a33816a 0x28de01882a0946b 0xa4251cc20b0541 0xb7c3044a3b8176)) (q (w 0x284a51ec5dd0ca6 0x29c1424a138176 0x28fe1688a14814f 0x1422520c2d10591) (w 0xe542314a438ad6 0x35c1594a458a1a 0x58c0ac8792948f 0x19ac33480049493))) (q (q (w 0x19ae16e89cc8cd3 0x22e24e6c34d148d 0x292e2ef894502fa 0x1182526c35706f1) (w 0x1bf634686790dfa 0x70a527c4ab08c1 0x1ea41938a27132e 0x5c40b1815910be)) (q (w 0x294e29c88b894a3 0xb6c52ac16310bd 0x28ac3d44a5194a2 0x232c05680b50542) (w 0xa84018899894af 0x9e41688a2b147e 0x12ac1d4899c9333 0x232c0de89990f52)))))) (q (q (q (q (q (w 0x295c1c7817100a6 0x5c40de82d104f2 0xe3c52883b71142 0x238435b4a5180a6) (w 0x37c4a0847314af 0xb5452a4a59888a 0x29661d48a59108e 0x217c16a89f9108d)) (q (w 0x22840d083a902c6 0x296e528882d076e 0xa4c0fc83011439 0x26ac0bb820f00e2) (w 0x1e24529850d0e8a 0x232c0a781610f8e 0x6f435b8811119e 0x211c3d48681036e))) (q (q (w 0x27e424f84ab0e0a 0x217c32e899d08de 0x2ec22281a102e2 0x1912529c5f10c12) (w 0x294a497c70d125e 0x20b452d83bf02c6 0x228429283a914a2 0x27dc2394a51876e)) (q (w 0x296e06f826f14a7 0x197452ec539119d 0x217c3e3835706fa 0x192252fc163029e) (w 0x297a530c2c50676 0x1a0435b82930602 0x296423780bb0e0a 0x211c0db88111496)))) (q (q (q (w 0x177c4a288b914b6 0xea4450844514a2 0x2672525c3b70342 0x29662548a518176) (w 0x27f252dc0d108e9 0x28ea4fec3a914b2 0x1884511875d0cfe 0x197444e860d0aa2)) (q (w 0x2ec156817d109e 0x27f440e8801112a 0x177c2f184a9036e 0x27964f2862093fb) (w 0x197444e860d0aa2 0x207444a82ad109e 0x177c2f184a90342 0x258450d4a5f93fa))) (q (q (w 0x1b2415885b50c42 0x1c34340867d0ea6 0x204c06f84730e0a 0x27f452f844514b2) (w 0x6841d485e30bbe 0x24b439d49618952 0x100c2c98583062a 0x80c175853f044a)) (q (w 0x189431088d50c8a 0x1c743a9876509ce 0x1c1438486810cf6 0x26744e9846f016a) (w 0x12a428983a90c1a 0x5ac51d473b888a 0x296439d492d82ce 0x288c37f473b8752))))) (q (q (q (q (w 0x6dc40083bf141a 0x227405d85250752 0x12a4156884f0cba 0x1bfe1db81d50e76) (w 0x1bfc1df8a0d13c9 0xab4427865d0c1a 0x1cec25485250342 0x1e6a37fc3b703aa)) (q (w 0x5c451389d382b2 0x14c1c789f105ba 0x1cec37f881d12c2 0x27961db8a4b03aa) (w 0x1eec15880d10931 0x288c34089d90d86 0x22741df894d1442 0x8c411789f10cba))) (q (q (w 0x138c41b89e50386 0x149402981a102e2 0x292c0ea873b0952 0x26644e946c3876e) (w 0x5c41c786c3037a 0x207444d896100a6 0x292c0ea873b0dfe 0x6f44cc46c3876e)) (q (w 0x285c0e1494d82e2 0x5843bd499982e2 0x64016809313b3 0x5c4150829d04fa) (w 0x27c24f2c2270462 0xf041e189e5064e 0x11724f2c053071e 0xb6c4f849fd872a)))) (q (q (q (w 0x1e6c4a6899913ca 0x207436180ad016a 0x258439d889b0dfe 0x7541db8053071e) (w 0x165427346c39496 0x191438286810e3a 0x68406f82b10b6a 0x20bc386867d0d92)) (q (w 0x11bc384867b0eca 0x49a37fc3a9088a 0x3ec0568a031396 0x1fe4337823111d6) (w 0x1bbc33586710386 0x12843c983d3066a 0x1bfc24f84ab094e 0x16d413b86450af6))) (q (q (w 0x37c47882b10676 0x5c41c7882f140a 0x1f4c2ee80530342 0x193c42d88571092) (w 0x1d9438286810d16 0x19f436487090cf6 0x213c222846f0e1a 0xea43618653076e)) (q (w 0x5f428688528cdf 0x53c1a7467182ee 0xf4c37687510da6 0x1914324857b0afa) (w 0x19c451d85b504e2 0x205405d8463072a 0x129c2508793129a 0x1494029838f0956)))))))) (q (q (q (q (q (q (q (w 0x1adc42c88571092 0x1d9438286810df6 0x111423787090cf6 0x6dc3fc82a90752) (w 0x253452888148ce3 0x19bc33881590f26 0xe3c427885910b6 0xedc2ee80530752)) (q (w 0x19be361864f0ca6 0x19ba338c27f05fd 0x5c44f7466f82c6 0x213c16a88368cf7) (w 0x20544eb87928cfb 0x20bc0de82d11306 0x1bb62ee817110b2 0x1c02377c0d90f65))) (q (q (w 0x275c3c8873b865e 0xb6c16a81c31026 0x1a0437d86ed147a 0x19f422289e30e0a) (w 0x17743048171071e 0x1bb61d485f100a6 0x23ae5098a4f0f1d 0x1c1434086fb0e76)) (q (w 0x68422289e313f2 0x56439d879a92c3 0x28f416d81c312c2 0xaa42ee860902e2) (w 0x15a429c88528e77 0xcd430b863f07ce 0x12ac3fc879312c6 0x281437f897b093e)))) (q (q (q (w 0x1cec427885910b6 0x1bb4154867b0b5a 0x18241e083b302c6 0xedc36185dd0cde) (w 0x6842f883a9071e 0x27d2293c52700a6 0x19ee293866f876e 0xac2361c5271401)) (q (w 0x27e433746ed84de 0xb5424388351036 0xea430486c305b6 0x177429381a10be2) (w 0x1b0e1db88808cdf 0x194c37fc1631099 0x22d2337c5270cde 0x121c337473b8a72))) (q (q (w 0xe961d2850c8cdf 0x5c40d98a2b0cd5 0x25c3bc466b8bc6 0x8c41e083c302c2) (w 0x25862938487044e 0x25344c1c1590f31 0x222c2f18053071e 0x26ca4a6c527090e)) (q (w 0x221438284af0aa2 0x19ac2d284750f32 0x20d40e183c301be 0x22344b0867b129a) (w 0x58c426865d0c1a 0x121c445889103aa 0x5c41d4838f0bc6 0x19bc293852500a6))))) (q (q (q (q (w 0x22141df87448cd7 0x19bc448854f0aa2 0x4b233dc5270a4a 0xfec107819b0062) (w 0xefc3a2850d1356 0x6dc29281710bbe 0x253629c88848a4b 0xc0425787990a4a)) (q (w 0x19ec310849f0c46 0x6dc3ff888b0b22 0x19ac40d89f9106a 0xea40d0866f1122) (w 0x104404545258a4e 0xcac1bc849904b6 0x3444c88a0b0f32 0xd5c23784750b72))) (q (q (w 0x14c27185f105aa 0x27e441a846d1116 0x206c0d0866f1122 0xea448287b90cd6) (w 0x1a0438286ff0a4e 0x183429385250ea6 0x1496293866f1122 0x19ee446865d0dfd)) (q (w 0x20d433d81bd0a49 0x206c0d083a913f2 0x149c44881d50cd6 0x75629386c30cde) (w 0x752292c101024d 0x1bc04a41d5890e 0xa3c2da86248a4f 0x19ae33c86b90eaa)))) (q (q (q (w 0x252337c74f0d25 0x404055467984be 0x189a340c0c10cf7 0x193c2d646278c1a) (w 0x1ae61a689008d27 0x1882361c105024d 0x5b44ef47558aa2 0x100c11285bb0b06)) (q (w 0x80c2c983050516 0x139c32288d50a7e 0x1d943a486210c4a 0x1d3439187530e3a) (w 0x1c14384870d0ec2 0x183422289e3133a 0xbec2ed428b8952 0xc4431142fd85fa))) (q (q (w 0x8c404544038aaa 0x1c161928a288117 0x182219cc20b0671 0x1422384c5e305a2) (w 0x1d36286870d87ea 0x13fa1a3c3470c91 0x1892480c3130966 0x4407a490593ce)) (q (w 0x93c3824961802a 0x1e424c8c38106fa 0x12cc47b4999816a 0x81414f49b3816a) (w 0x272e104863b0ba6 0x2416259890508c1 0x20404b49df8c1a 0x27be2bc864493cb)))))) (q (q (q (q (q (w 0xd82501c4b308c1 0x14ba502c1e703d6 0x3d2506c5f109e6 0x28fa50bc009000e) (w 0x277a50dc279146e 0x24642304a23816a 0xcac0fc491991b2 0x1d443704a278636)) (q (w 0x9ec0ce829e8dc3 0x14c1634a2983d6 0x103c2c64a3780a2 0x15fc2c08950947b) (w 0x293e279852a9497 0xe041c18355144d 0x7e451389da94a3 0x276e528825d04a2))) (q (q (w 0x1d7a52cc9e70c51 0x974486475f922e 0x1cc248bc37d0706 0x12cc47e47318e86) (w 0x154431148fd8626 0x1cbe3a1872e94bf 0xa8c15082f30671 0x243411383808673)) (q (w 0x2432531c3250e0a 0x29961be838304b6 0x243412780810471 0x2994192870514c6) (w 0xd5412e81f894c7 0x299e1be838306a2 0x684534c3a90a5d 0x29b60de82c294d7)))) (q (q (q (w 0xbfa537c35103f1 0x268446c4a718206 0x94013829c94e7 0x29de2bb852894eb) (w 0x18ea53cc103024d 0x111444b4a7b8aba 0x19644c44a7d910e 0x25a6114896894ff)) (q (w 0x2a060718a7311ad 0x25a2023c0470a5d 0xe0c15082a704f6 0x11744f38620854f) (w 0x17042eb829e93cf 0x17042eb82a29507 0x2a1e21d85ac950b 0xdf21afc35f0009))) (q (q (w 0x1c12544c3010676 0x7041634a8b84a2 0xe041aa8704951b 0x10f404b4a8f8706) (w 0x2a4e54087c49523 0x25a54ac0810281 0xbcc1b04a9780fa 0x17b40cc82a286c3)) (q (w 0x2a6e11982c29533 0x9e4164822f058d 0x2a7e2fc8a6c953b 0xd82550c5f90591) (w 0xa8a1b0c2c9153a 0x110404c4a399472 0x2a96016812c9547 0xd1c553c9a108e1))))) (q (q (q (q (w 0x9a2555c60d1553 0x19dc1b04aad840a 0x2abe13c82a1153a 0x2ac6022804b011d) (w 0x277e05a844513bd 0x332559c90d0701 0xb0a55ac00f000e 0xe7c2834ab7809e)) (q (w 0xc740fc4ab98abe 0xea453b4abb865a 0x2f45014a778c8a 0x2af629b88be9407) (w 0x246255fc4f30a51 0x23ec46a4919888a 0xd1e306834691f7 0xe741e989b50dc5))) (q (q (w 0x2a3c5458a668dc7 0xc9412e8382936b 0x2a3e2e7850e9517 0xa9c2e985470c75) (w 0xa9e194837d0542 0x2b06016820d0339 0x2b02045c04b0115 0x5cc1424ac182de)) (q (w 0x18762a6861c850b 0xef22c7c5490b1d 0xe4422c43bd871e 0xe9e1c683a688b3) (w 0x71a0e1c1710385 0x5c40e241c782e2 0x16362a4858c838b 0x15ca2b8c5470ae1)))) (q (q (q (w 0x151c2ba45738a8e 0x6760b7819c8aeb 0x67a0cdc16f0335 0x178c51f419f82de) (w 0x29062fa8a40947f 0x29a4dbc5e3136d 0x17d438440a785f6 0x1c260b7896885f7)) (q (w 0x156a4b4c5491479 0x5a40d6455b8a7e 0xe761c2839c835b 0xe6a1d7c387075d) (w 0x15042c1439b870a 0x13c62a184f08b07 0x261a0c2c1670309 0xb644bb498780c6))) (q (q (w 0x266e2f5899a92ef 0x286a51ec5e51485 0x17ac1d24a1b85a2 0xcce19989ca874b) (w 0x26b24e5c5f91415 0x2f448049ad8a8e 0x7d60fa8a289203 0x44a505c5411495)) (q (w 0x2a7433b41138456 0x16962f185a48cef 0x12288c1670a21 0x19b400246738ce6) (w 0xfe341803e800b 0x272336c6870139 0x1a9c0f2409d8d12 0x1a1e35481e48d07))))))) (q (q (q (q (q (q (w 0xf4a0f2c6ad03c9 0x1bc41e946898dd6 0x1aa637983d28d4f 0x101a1e9c6f507a5) (w 0x1c4424844078dee 0x124638984908d5b 0x13c2375c72909e1 0x1c9c27846f18e5a)) (q (w 0x13c639584f08de7 0x16ea37ac7470b75 0x1d8435645bb8e92 0x19b63ab866c8d5b) (w 0x101a37ac7570de9 0x1c8c34744078e86 0x27636e809c8d1f 0x1a22341c74f0d05))) (q (q (w 0x1d4400246898e9e 0x1a1e3a88686800b 0x1a6a36ec7510de5 0x1d2c373469b8e96) (w 0x1bce3a587328dcf 0x792375c74b0dd5 0x1cf435341e58e7a 0x1b9638d86e48d4f)) (q (w 0x19ca37bc71b0e2d 0x1c6c35446738e36 0x1a8636b86a08d53 0x621eec3dd0031) (w 0xe3400c43918722 0xe3e1c78018871b 0x621c9c3930031 0xf8c00c43d787ae)))) (q (q (q (w 0x1b5e3fe801887c7 0x62388c86f0031 0x212c00c471390c6 0x1c6e43f80188e2f) (w 0x62391c8770031 0x20cc00c472790ce 0x1cae43980188e53 0x62396c86b0031)) (q (w 0x1ddc00c47339032 0x663cb80188e7b 0xf9a00bc01707cd 0x341f347438fae) (w 0x4e00983e6801b 0x29a1f3c7e90e85 0x5d41c940a782e6 0x1d0e2f18a1a8727))) (q (q (w 0x13c2378c16d0de1 0x5b436e44f182da 0x1bae0b686ea8dbb 0x1c4236bc7c90dad) (w 0x1f6c38947118fca 0x1c5e3ea87168e27 0x1c8a38dc7f30e35 0x1f7c39347238fd6)) (q (w 0x1ca63e887288e4f 0x1cb2395c7e70e55 0x1f34399472d8fc6 0x1cf63b7873c8e67) (w 0xcca00cc78d0031 0x272c16043338bd2 0x44e00781128e8f 0x1b0613982710d81))))) (q (q (q (q (w 0x1d26149828f02f6 0x28e43a5c0270339 0x5c43d474f8546 0x1d46464800d0026) (w 0x6dc3abc5f90a5d 0x1dbe36582ae8ec3 0x15e441147778ed2 0x63415147979052)) (q (w 0x1f9647888d88faf 0x29ba3f4c1b70a55 0xe0c1be824f04b6 0x20661aa83808ffb) (w 0xa7a419c5770c8d 0x7d413d884b8062 0xccc11481f903eb 0xa9e153838306fa))) (q (q (w 0x269a431cac10259 0x15c2224c449088e 0x18f414f83f7041e 0x219e2e385cd0c76) (w 0x25ac4908985051d 0x18f4104896490d7 0x283c27f486f8c7e 0xca42f482a689ff)) (q (w 0x9ec0fa82a0854f 0x96c12781f883eb 0x21de06987be90e7 0x190243fc33b06f1) (w 0x1c415285710ba6 0x25960968ac100de 0x21cc30c827b14e1 0x114c4dc498586fe)))) (q (q (q (w 0x2aa229c61709b2 0x40413e845501d2 0x21cc3c349a7817e 0xb124dcc7ef1192) (w 0x14e445b49cb86ae 0x286e250845c941f 0x15c2514c2cd1429 0x252521c63b07ee)) (q (w 0xd343254a4b8106 0x136c26c875094df 0x4c00b871689b7 0x6941584ac3801a) (w 0x1b40338098958b 0x2a5e0308a96958f 0x262564c2cd06f1 0x1b4033800d084e))) (q (q (w 0x2b36037808e9597 0xb341624acf80fa 0x2b261ab8ac895a3 0xaba43bc0db10ed) (w 0x183452f40d781ae 0x2b56366831495a7 0x189256bc0f908c1 0x2a5c43d46118c22)) (q (w 0x15444ea4ad9958e 0x3a4077887a95b7 0x86c10e864695bb 0xe241c2845c95bf) (w 0x86c10e864a95c3 0xa9413c82e4843b 0x1a0c3594ae3853a 0xb341504247848e)))))) (q (q (q (q (q (w 0xc9c3d446b384f2 0xca43594ae58652 0xca450a4ae78bd2 0x2432574c2cd0bd2) (w 0x174c31e4aeb8aca 0x15043224aed854a 0x17a45764aef8a8a 0x2bc61db852895db)) (q (w 0xe32568c27915a1 0x15940ce4af3806a 0x2bde0e582b095eb 0x2b0a579c16f15e5) (w 0x99c3b94ac390b2 0x18543234af99086 0x2bf656383a695f7 0x10b6041842d0129))) (q (q (w 0x160a57fc017071d 0x153c2d745838e7e 0x2bac2d7473f8c42 0x6f42954aeb86fe) (w 0x4c3934b018b0e 0x2c0e44d8017001a 0x223a582c3011325 0x1e7a583c4a908f6)) (q (w 0x19223cfc5770a9e 0x18643204b098ed2 0xc9c06486b29617 0x99c1bf4b0d8bde) (w 0x99c21f8aea961f 0x15dc3224aeb8cae 0x2c1e58388d09623 0x14bc294823303f1)))) (q (q (q (w 0x18f42b285cf0c32 0x16143a84b138c7e 0x10942188750962b 0x2c6629a88be962f) (w 0x273446bc6c711ad 0x2c7621f8ad89637 0x1f143c389a704ce 0x53c0b087a710ba)) (q (w 0x227c466815902c6 0x186431d4b1f941e 0x28543a1819c9643 0x14c2591c2d10bc6) (w 0x17cc23b8b258b0e 0xd845028b22964f 0x4c57943619482 0x286e2238a1a9647))) (q (q (w 0x2ca6327833512d9 0x298c4c882350e09 0x9440fc499194ca 0x5bc14f4a6384ba) (w 0x32c00c4b2b82e6 0xc9c14e40198192 0x2cbe16d8608965b 0xee61d883b915fd)) (q (w 0x2bfe1528ac10245 0x48a598c2530129 0x30c00c4b33820a 0x14a411981c28033) (w 0x14d43954b358a5e 0x221429a8886966f 0x2cee29a88549673 0x212c1504b3d90a6))))) (q (q (q (q (w 0x2cfe2408b1e9097 0x2d0612980810129 0xa82536c35d14d9 0x27c25a1c0c91456) (w 0x14e444e4b45967e 0x2d2629a8896968f 0x2d2e560827d0549 0x178c30485f11691)) (q (w 0x2d1416d8b3f112a 0x2c7c5a2865d163e 0x212c57a829e963f 0x2bd62e385cd0c76) (w 0x2d1a5a2c40b0b19 0x2c7e59f8895163e 0x1cda59fcae110c1 0x1cde2ad839d0dca))) (q (q (w 0x19cc43b81ab0561 0x1c5a5a3c6af0d56 0x25c04c807d00da 0x25c01180949693) (w 0x2d3e0d782c2969b 0x2d461cc80b908c9 0x18725a9c30b0c45 0x29422c4b5585f2)) (q (w 0x25c011807696af 0x11642ed4023812a 0x2d6e2ae863896b3 0x18a2546c5f91519) (w 0x11402345578aae 0x18a62af85ae808f 0x11c25aec8e108e1 0x2bd44334b5f8b66)))) (q (q (q (w 0x19a436f839c95eb 0xa8c51c819c96c3 0x15840ca850896c7 0x2d9e2f8860896cb) (w 0x14aa5b4c8e111b1 0x14220eac52903aa 0x13cc3a24b6b89e6 0x23a5b7c54f16db)) (q (w 0x2a6a5b8c081044e 0x7045064a9b846a 0x17d455b8a4096e7 0x193c3044ab784f2) (w 0x2dde02781c496eb 0x2de618d88731411 0xb0c04f804f0dad 0x13cc0ea4b7b858a))) (q (q (w 0x17743044b7d8be2 0x2de45324b7f8ca6 0x2de6439837894cb 0x16ba5c0c2270389) (w 0xcc44d44b838876 0x2e160628a989353 0x24fa5c3c0df08e5 0x13cc2ed493f85b2)) (q (w 0x9bc1474b898bbe 0x2e361a182ae9717 0x2bca570c4a915c1 0x11ac14e82a104fa) (w 0x2d4255846495e7 0x2e461a188f0971f 0x2e1c06f86531092 0x2df25c9c3870712))))))))) (q (q (q (q (q (q (q (q (w 0xe1c5c34b958aee 0x121c4304b978712 0x18f419488169733 0x257e329895e9737) (w 0x5025cec96f051d 0x11042754b9f846e 0x2e8e1d985289743 0x2bc25d2c0890281)) (q (w 0x2e9e2798af18bee 0x66a5d4c60d1235 0xcbc31f4bab841e 0x2ebe282846a975b) (w 0x19025d2c4d71749 0x1c3a5d8c5e70996 0x13cc4cd476f8ede 0x2ed60b188489767))) (q (q (w 0x278a5dbc48110c9 0x212a5dcc6fb11c2 0x171c3044bbb85b6 0x246c35b828e977b) (w 0x2f0616d82a0977f 0x2b825e1c26f01ad 0x9bc37a4bb99772 0x2f0e1a68bc2978b)) (q (w 0x16325e3c48910f1 0x14bc29481bf0826 0x3be07784789793 0x21f25e5c55d0a11) (w 0x17842ee88611772 0x2ec2314bb9870e 0x21a25e6c3850712 0xa5c2844bcf8912)))) (q (q (q (w 0x2f4e30586f497a3 0x141a5eac5e31781 0x17945ad4bd78742 0x76c117838096b7) (w 0x2c862ae8b2097b3 0x14325edc2150ae5 0x179453d4bdd89e6 0x2f7e038812894f7)) (q (w 0x37c5c6c26f1719 0x2406306890097c3 0x21a430482df1769 0x2f345cd4be3978e) (w 0x2cfc43e8861093e 0xd0c30684871092 0x24843b3864b0c8a 0x20c45cb8707138e))) (q (q (w 0x17c443885790b8e 0x14dc4384b3f97c6 0xb6c5da48718be2 0x121c4308bcd102e) (w 0x18225cdcbc710d2 0x1c1c4908b9b10e2 0x2cfc3fd8831172e 0x183450f47fb976e)) (q (w 0x21a425483890176 0x177c4368551178e 0x178443085dd10fa 0x1fee3fd85e3102e) (w 0x1c1c4908ae11731 0x21a41c4838708de 0x194c43e886d978e 0x2e4c33348718ff6))))) (q (q (q (q (w 0x20c43fd8591178e 0x21923fdcbb710e2 0xa82436c48110da 0x2e5a301c5cd0c06) (w 0x219441880df1722 0x2f3440b48718902 0x182424382db10c2 0x21c4424865d0bba)) (q (w 0x1c1c49087fb10ea 0x20c42408865172e 0x127c056845e8ff7 0x1e544af83271782) (w 0x21845e68b8f102e 0x1fec24385c70b9a 0x24845dc886d10fa 0x20c41c28b970e0e))) (q (q (w 0x12044328bc710d2 0x2623cac8711092 0x20c621c87fb80e2 0x2522432c5e3165d) (w 0x20cc5be486d866a 0x162421285ac9067 0x16bc20585a890e3 0x21f6279850690eb)) (q (w 0x77a3cac79510f1 0x2eac2834ae18372 0x2cbe2e185d50a1a 0x143259fc1b703bd) (w 0xb2a5c7c4f30322 0x17745ba4b938bf6 0x2e5e0db82c696eb 0x2e6613c85ed0545)))) (q (q (q (w 0x148a5cdc20d0335 0x43417f45238342 0x2ed616782a09757 0x2ede167818f1731) (w 0x20ba5dcc06903bd 0x23cc1584bc181be 0x3400b8712978f 0x16325e6c88b0026)) (q (w 0x9ec14f4be3845a 0x92449e4be5831e 0x2f9e2fc82c2927b 0x25424dfc5f9137d) (w 0x20525f4c3490696 0x2d405d879312c6 0x2fb601a819a97d7 0x173c28487450416))) (q (q (w 0x193c2ae89490c72 0x2fc619a879297df 0x2c2a5f9c4f30ec1 0x4a585c1f90646) (w 0xaba211c423085e 0x238447180df11e6 0x1b06360828e885f 0x23625fac3431315)) (q (w 0x2fe63648bf7938e 0x5ac2228bf70b75 0x121c3ec4bf782da 0x2b424f891897f7) (w 0x58c3e98ae712be 0x2fdc305860d0fe2 0x12043ee4bf78bc6 0x2ff60b187d28fbb)))))) (q (q (q (q (q (w 0x36452087ab06ae 0x121c3ec8bf701a2 0x194c43247ab8fba 0x2ffe1d4847497ef) (w 0x1eae24487ab0fc1 0x2aa5a7c355169d 0x940ef40ab8b86 0x6f45274c01831a)) (q (w 0x300e2bb8924949f 0x11c23d5c7ab0fd9 0x15c431d492b9256 0x37c1584c058982) (w 0x30264fb8470980f 0x23624fbc9f711b1 0x2fec3d587cf01be 0x37c15886c9138e))) (q (q (w 0x1eac3e7816b02d2 0x65451e47ab8fba 0x303611689689817 0x27a2607c6c70c8d) (w 0x18344f74c11815a 0x5ac0b48c069827 0x301e25488f682d3 0x2f92592c1b31649)) (q (w 0x305616c85ed0632 0x11aa3d5c7ab0fd9 0x1fb260bc5eb0742 0xb0a3ecc7d9090e) (w 0x9840f04c1984fe 0x30762ef86089837 0x59c4a0891f02d1 0x24b20b3c7ab0f96)))) (q (q (q (w 0x2ea43d587cb0d6e 0x1f64222816d02d6 0x5ae24f89fc82d3 0x5b61fd82150ae1) (w 0x17742fa82d50c11 0x1eae0b487f10fda 0x59e3d581670f9d 0x1eae2fa82d70c11)) (q (w 0x1fb424481630fc1 0x2ff20b3c1670fa6 0x1fc432887e10ca6 0x59e3f6816702d2) (w 0x2fea0b4c4c50c79 0x92c4f2416782ce 0x59e0b387ec8f97 0x29c23e7c5f9149d))) (q (q (w 0xe545b647d384fe 0x59e0b387dc8fb3 0x26523eec4a909fd 0x102c2c747e18616) (w 0x16ba3f8c5a90b5e 0x1fb221ac563086a 0xcbc53d416782ce 0x247e197896c8fdb)) (q (w 0x29c082861d0bb5 0xe2c278492d85fa 0x1bae1c586ea89e3 0x1b72378c38b0de1) (w 0xfec5ed438b8716 0x26561688ab68dbb 0x75248fc657123d 0x17e453641d58be2))))) (q (q (q (q (w 0x26a62f689a8949f 0x2eea536c5e51641 0x17c45c44ab78bc6 0x257e2f1895e9643) (w 0x180a5c4c5ed17c9 0xf7c08946038b7a 0x26d616689b48227 0x2d0a433c5bd10cd)) (q (w 0x16f457a4b438bde 0x2bce2f78af295eb 0x2fba5d4c24917b1 0xb441b04bbb8bbe) (w 0x137c1ef84e086c3 0x14b42e4853089bf 0xd862fa836089c3 0x1e1a296c32f1309))) (q (q (w 0x21ea298c80f00d6 0x2ba24c2c80f00c6 0x129c1e94bd9830e 0x13144364bdb8942) (w 0x2bb42e88bae90db 0xcd4265863d0c7e 0x5c5914baf8192 0xf142d685891647)) (q (w 0xfd40ce857103ae 0x11ac15081f9006a 0x186430b816f041e 0x18fc2a685d10ba6) (w 0x32419a896315da 0x4b201ac5e70996 0x2fbe31f8be582da 0x16ba5b0c16716c1)))) (q (q (q (w 0xa4a5fdc56504be 0xc04230896f92de 0x2ff631c863b093e 0x20bc60fc0df1231) (w 0x16b412987749843 0x10940fc858902c2 0x186431f8ac30aca 0x258c59483350c2e)) (q (w 0x308424f84ab0f26 0x122442888590faa 0x2454240884f05f6 0x2b0c2c281d49847) (w 0x258c0d384bf10aa 0x9b42e985d70562 0x1d2a612cb290c9e 0xecc2c283cb13d6))) (q (q (w 0x12fc4b1474b884a 0x75459d4c278c2e 0x2524429848910a2 0xb743fc85890c9e) (w 0x18642b281f916ea 0x258c31f85c70b9e 0xcd432788590faa 0x213c0568c209853)) (q (w 0xbec30485f30c06 0x30ae19a864f0bba 0x127c61582d11841 0x2b0c61484cb109a) (w 0x30863278c271652 0x157453d85cf0a11 0x2b414c8c21163e 0xb743fc83350bba))))))) (q (q (q (q (q (q (w 0x2144265884d1856 0x2b0c614849f098a 0x30863278c271652 0x169a616c481109d) (w 0x7e43a28589078a 0x29b453d81950b9e 0x30be19a864f0aba 0x1fe4327874b1675)) (q (w 0x30bc22e839510a6 0x1b2c4908c25054a 0x37c46c870f0e0e 0x1f546108c2d088a) (w 0x1fe419a85dd10b2 0x30ac168882f05ba 0x2144265884d093e 0x2ca45618c29098a))) (q (q (w 0x18fa3a5c64f184e 0x23845e34b2987ea 0x116c4894b3b91c6 0x1e4c05a8c22978f) (w 0x2f1c426864f0e96 0x2f1e21d84ea8e97 0x11c2477c8ef11b1 0xefc2354c2181aa)) (q (w 0xf4c252845c9847 0x30960b3835f16c2 0x30a607082770561 0x248425889ed08b9) (w 0x56c3c549ed91ca 0x5443b5415b8eda 0x1cf20a8c15b0292 0x1e0c009800d002e)))) (q (q (q (w 0x1e0e262864082b7 0x1e2e1ab82d30581 0xaca5dac2791769 0x1912615c34d01c6) (w 0x3644954c2f8c26 0x30ce06c84709863 0x190a61ac6e9075d 0x10ac006464384e2)) (q (w 0x59c5054c37886e 0x1d260b387489417 0x12334c1670cd1 0x59c224400582ce) (w 0xd7e0b3835e8893 0x19ca3dfc1670f7d 0x59c357467382ce 0x1ac60b386b08d5f))) (q (q (w 0x1a0a355c1670d55 0x59c343468382ce 0x7960b381e48d0f 0x91a4a8c16712a1) (w 0x59c43b424782ce 0x2d1e0b38b4690ef 0x1b025f4c16717d1 0x17c441e416782ce)) (q (w 0x30e632787aa8d83 0x1a7e339869f0359 0x1fa261dc699058d 0x5f44004c3d89e6) (w 0x163c2d54c3f912a 0xb1c0d781f89883 0x310e2e385d30c32 0x311610782050b55))))) (q (q (q (q (w 0x1cb261cc5dd1871 0x22a400b800d0026 0x158c21885a6988f 0x312e51383829893) (w 0x16041a58c0f1379 0x15742d74c4d8352 0xfcc5944c4f8876 0x2ca60be829087e7)) (q (w 0x31460f0802703b5 0x314e10a82130259 0x285250cc1711431 0x6bc4e74a15859e) (w 0xb5c2fa82c1058a 0x2e5e2fc8b96939f 0x315613780df055d 0x315e2a5854903a9))) (q (q (w 0x315c62cc4891151 0x2314131880a98af 0x31762fc8c3c98b7 0x152c2a385eb17ad) (w 0x1fa62fc87e897af 0x14a262fcc571191 0x152c2a4852b00a6 0x289437383ae98c3)) (q (w 0x318e2ee863a8dcf 0x291a632c1a71379 0x18344764a47834e 0x151c2a68c6291db) (w 0x14cc29a8c5a98c7 0x315262dcc5f117a 0x226c3068579181e 0x210449985f3104e)))) (q (q (q (w 0x1eac46285090c12 0x151c0fb81f304c6 0x22f41b5833b0a96 0xda463188cb18be) (w 0x316c45a85df06de 0xf143a241f79192 0x2314499c5a706d3 0x22d40fb880b0a6e)) (q (w 0x317c45e88c918b6 0x152c2a3854906de 0x152432e893283ef 0x24ce464854b0a8e) (w 0x2312607c69101f5 0x202c45a89330a6e 0x2394503837c9267 0x12a430689250ec6))) (q (q (w 0x316e2aa8950940f 0x24ce40585351265 0xb1262fc65318c5 0x23225bbc2c316ee) (w 0xa3a633c93305be 0x2f5c26849439286 0xf6c29988b50912 0x18e419784d187ca)) (q (w 0x23242ee865318be 0x23142a3854d1196 0x222a62fc93304c6 0x12242438c47140e) (w 0x15e41f283e107b6 0x98c4628c671192 0x7de62f81f71266 0x232432f8161188d)))))) (q (q (q (q (q (w 0x7dc1f283e107b6 0xf6c499826102b6 0x31620adc3e507c2 0x315c45e41f783aa) (w 0x2cea0adc8c902b6 0x37c23a43db81be 0xf961af8c3487c3 0x24ce16583a914b5)) (q (w 0x151c2a685dd0c71 0x14245f68506940f 0x152c2a381ed14b7 0x30d6070847083db) (w 0x22a262bc04f0385 0x2e4423a4c5f82c6 0x152c2a487e898cf 0x56c62f88588fd3))) (q (q (w 0x56c24488c882b7 0x317e13c82c282b7 0x49a634c4811135 0x232a015c1290056) (w 0x17141614a07940e 0x31b625482ac98d7 0x281a637c16310b1 0x1882503c49f0952)) (q (w 0xa7a638c60f094a 0x222a639c5bd0b9a 0x14dc45e4c75890e 0x152c0fb880b18ef) (w 0x56c2d488c505ae 0x7b20fbc5470a92 0x31840e141ed8bbe 0x22f4630c5f10a56)))) (q (q (q (w 0x7cc16f880b0a6e 0x56c2d488c50a96 0x31e60fb85470a92 0x1e8a63dc47f1135) (w 0x58c0ab88a9098a 0x177431c8c7910b2 0x1e8e2a3854d1196 0x152c0f9854918c1)) (q (w 0x202c0f6873a83e7 0x31bc0f6c2db05be 0x15240ad85a9118a 0x1214445473b8a8e) (w 0x209c185884111be 0x216439d88a905ba 0x23140fb87a303da 0x151c2a4815b0b52))) (q (q (w 0x238c62a8c7a8f47 0x1cec45487a30d6e 0x21641a182dd104e 0x56c2d488c503da) (w 0x7dc42085470a92 0x202c0f98c7683db 0x56c2d488c503da 0x7b60fb85470a92)) (q (w 0xcbc5b384d11179 0x232c2ee8c630c72 0x56c2d488c50a9a 0x7ce0f685470a92) (w 0x1d944cf88d918e9 0x226c2bc80df124a 0xc041c141f78be6 0x2ec50384ff09a3))))) (q (q (q (q (w 0x182441385e11116 0x75445e81f710ca 0x56c2d488c50a96 0x7cc0f685470a92) (w 0x7ce62c8c6f18b2 0x202c3f485331179 0x23142ef88b50a72 0x151c2a4815b0b52)) (q (w 0x7cc42085f50c12 0x14cc45a415b83da 0x15240ea88bd17ae 0x22a432e88c50a96) (w 0x23620f6c15b0cbe 0x222c254844515ae 0x1d94490899f03da 0x194c46589250ec6))) (q (q (w 0x22a40ea88bd0af2 0x23142a585490cbe 0x56e634815b0cba 0x2e4447987770c95) (w 0x31ba0f6c0df0686 0x26920adcc5902b6 0x2e4463388f30a42 0x7b606f834303da)) (q (w 0x23c40f9c8f30eed 0xd0c06f893703ef 0x15264d189ee8a8f 0xd9a2a5c17d0519) (w 0x19122a6c8ed1272 0x1a0c39a473b9416 0xa0407386808eef 0x6943df468188a2)))) (q (q (q (w 0x3741af47a38d56 0xb3c16447e981aa 0x6b4343869c9017 0xd1419f86ae904f) (w 0x56e0ad88c8867f 0x6b2420c44513d9 0x5e43a448598d3a 0x13145d6488b8526)) (q (w 0xd2c341489b8cb2 0x19ea366c3170d9a 0x9bc604467b8502 0x16406e80fa9153) (w 0xd7c1d68472916b 0xcfc32548bd8fd2 0x195419a8168918b 0x11bc202892482d3))) (q (q (w 0x1a9c38a84b69193 0x104403e83bc8d4f 0x122a1dec3cb012e 0xeba208c3cb0876) (w 0x1ba438c84b707a2 0x3ec06e87e902ae 0x11b41d4841100ae 0xf461948bf0875f)) (q (w 0x104638b80611691 0x21b2374c60b0c89 0x40c09c47158caa 0xc5c0f286ce90db) (w 0x37406a8b6083cb 0x6041494317870e 0x19641c146cf860e 0xbbc48d48cb8652)))))))) (q (q (q (q (q (q (q (w 0x23ce0e0852e85df 0x24de2e3860b14c1 0xd441aa817103f1 0x268e0ad82c5058e) (w 0x26962a285431235 0x27b60bc83070525 0xeac2bc8c2f0dc5 0x9bc0bc8510940f)) (q (w 0x1f402a451182fa 0x1854175864880ab 0x1e44197882e8c2b 0x12c42528a2494c3) (w 0x2d262ae850a95af 0x2eb641c84c50f21 0x118423183eb16c1 0x2f5e2da862096c3))) (q (q (w 0x1fb63c787ed1051 0x2fc61948a7b1085 0xb0a5cdc02d1735 0x141a62cc17302e2) (w 0x15ac0cd4c618b9e 0x7e60ad81f898c7 0x1d1a486c15b1219 0x56c33b474782b6)) (q (w 0x28260ad8a088cef 0x27822d2c15b0b49 0x56c19149e182b6 0x28ae0ad8a2a8647) (w 0x1c124d5c15b1355 0x56c513470582b6 0x29460ad8a50944f 0x26d248bc15b122d)))) (q (q (q (w 0x56c38449b582b6 0x299e0ad8a668e13 0x2aea559c15b1565 0x56c4d74abb82b6) (w 0x2abe0ad8aae935f 0xa9a006c15b0019 0x56c3fe42a782b6 0x14b60ad852c8ffb)) (q (w 0x21ca437c15b10dd 0x56c009487382b6 0x5e0ad80168027 0x2c4a575c15b15d5) (w 0x56c5654b1382b6 0x2d0e0ad8b429597 0x298a4c8c15b1321 0x56c4ed4a6382b6))) (q (q (w 0xee60ad83b893b7 0x29925bcc15b16f1 0x56c49e4a6582b6 0x108e0ad8422927b) (w 0x30da585c15b1615 0x56c5914c3782b6 0x273e0ad89ce9647 0x2862625c15b1895)) (q (w 0x56c6214a1982b6 0xbbe13a82ee82b7 0x1e74621c3270d65 0x3b41604c679072) (w 0xd061a086ae98d3 0xa9a56ac68315a9 0x5c39442a79656 0x2ea43824c6f801a))))) (q (q (q (q (w 0x24f41bc4ba9831e 0x18646024c75921a 0xccc49e886f182a 0xca4465893f0492) (w 0xd4449e43338bd2 0x2062465c38306fa 0x232c18e8abb127a 0x232e2de893a9033)) (q (w 0xa3249dc0bb0f61 0x2ec40f4c058b6a 0x31e613686f498ef 0x31ee0b9816f0545) (w 0xf2a63ec1b103bd 0x1eb263fc4270766 0x7823d6c0150016 0x63c5ee4c8184ca))) (q (q (w 0xb1a642c5ed1907 0x23a4b0c17112c2 0x4b409783230496 0x23a643c06d024a) (w 0x9640fc4c898102 0x40c0fc4c8b849a 0x4b4093806f191b 0x63c50a4c8f8646)) (q (w 0xd6c0fc4c918bda 0x17145384c9386ba 0x325e25f8ac2992b 0x190250ac1871429) (w 0xfc41e54c5398a6 0x326e0108b609933 0x32762b583370c81 0x7e2637c01318dd)))) (q (q (q (w 0x9e45cb4c9f86a2 0xc8c53c81f89943 0x2e5c2eb876094f3 0x329610f81ac9947) (w 0x20bc42f89730f25 0x32a60db8be6994f 0x49c63ac10318e9 0xfe413080749957)) (q (w 0x2434655812306f2 0x19641994cab98ea 0x5bc57487f28667 0x32b60da8c6895d3) (w 0x782657c33b0281 0x24f40f14c8b9916 0x7e260ac18f182a 0x9544864cb18c32))) (q (q (w 0xc7449e8ab29967 0xd5464f4cb5865a 0x6b635081ac993f 0x1a8607380ed0e59) (w 0x32de05880b906bd 0x1a9a4bac35d12e9 0x32e61d589ef0c26 0x17e45f989691879)) (q (w 0xf0c13f8c8a987b 0x322e0db8ca3172e 0x13aa100c2010519 0x276a214c6550852) (w 0x27cc0fc4cbb8cc2 0xc8c62949f39926 0x175c165835d1926 0x2e7a629c5cf0b82)))))) (q (q (q (q (q (w 0x1d84295896906ba 0x5cc5cb87e6973f 0x10d41168c48997b 0x1e2c3d644358646) (w 0x6123d6c01102e2 0x298c1bf418583fe 0x32fe1248a269893 0x280c259831314b1)) (q (w 0x3b4073887a94b3 0x330e4b4852a9983 0x1e72662c0b50f4d 0x8d44b44cc7816a) (w 0x2e5c34c82c11993 0x23625cbc1b71946 0x2aba651c9c701f2 0x268e13c8a391346))) (q (q (w 0x1c12101c20315a9 0x3645554ccb969e 0x1a9e1f586a69557 0xd746498a2b1429) (w 0x18341878904942b 0x333632d87aa920b 0x25a2665c2791995 0x1a643b082351916)) (q (w 0x17d416385d70582 0x333e25589189917 0x8a44c2809f0581 0x72460081db03be) (w 0x26bc0d7818f176e 0x1fbc46888b71922 0x19145ca8822976f 0x62c51e4cd193de)))) (q (q (q (w 0x32060358c8099a7 0xc9c469895b1955 0x33562c3852a92b7 0x1d4266bc4bb0ea1) (w 0xa8266cc42b086e 0x9f405f81010156 0x9340d881e08157 0x337626b875099b7)) (q (w 0x1e9a214c4d70851 0x2e4446c4cdf82ae 0xccc4564ce181be 0x24fa199c85d0fde) (w 0x2f6a671c3290cae 0x15ec2be82b5035a 0x6b6325898112ce 0x98415ac1610f0d))) (q (q (w 0xdc0d6833b06f2 0x7244ad80bf10f6 0x12ac3d388d30fde 0x2f6e0a787c4835b) (w 0x271c3658767035a 0x233419488d90e1e 0x25c3c341ad99c6 0x53c4ad87c499c7)) (q (w 0x1fbc48c80ad198a 0x2344199885d035a 0xcce1c58858835b 0x7e21c5c05f159d) (w 0x28f40fc48598ad6 0x89c4d78b891506 0x31f24adc1df03c6 0xcc1c681f9130a))))) (q (q (q (q (w 0xa7c2868a3d04fa 0x7245c4829d1506 0x256a019c18f0fde 0x13824adc18f12fe) (w 0x303c3874acf845a 0x2b860318ae09713 0xf54607c3a70795 0x8b45f18c7d968a)) (q (w 0x6e44c383bb09c2 0x61c0fc4ce580c6 0x339e150829d04f6 0x95c1c54ce99456) (w 0x2554672872c8717 0x257a675c33511a6 0x257e2f18653177a 0x234c4aa8ce50e2d))) (q (q (w 0x257c3a5879310aa 0x116c24f84ab07a2 0xf1c2d24ced8bc6 0x316e2a98c5a8b4b) (w 0xf443b589550e79 0x5a3b5c15902c2 0x191a677c4bb0986 0x4143a842218442)) (q (w 0x33ce27088be99e3 0x2afa67ac0df0fc9 0x130c66b4abf8aee 0x157c1cf850a99af) (w 0x98c194838299ef 0x16ba67cc2dd0e96 0x15ac486436986d2 0x236267dc63b06fa)))) (q (q (q (w 0x15dc2704cfd8e0e 0x34060db8c8a99ff 0x340e06f8bf918a9 0x21ea682c3b317c5) (w 0x2da435b4d078202 0x273a684c8df16d3 0x37c68449cf9926 0x16f42e4850c9a17)) (q (w 0x343e0c883a31a1b 0xe3a688c9c511b1 0x2da41474a37946e 0x39c076871a9a27) (w 0x345e5f486469a2b 0x27c07b8007019d 0x12c425289509a33 0x1dde3bb855a9a37))) (q (q (w 0x18344928593143d 0x1c7c27384a9088a 0x118437d892111f2 0x2dba68ec4a9088a) (w 0xdbc60c4b6f872a 0xd741654c19927a 0x2a4e54988449a3f 0x248e230892309cd)) (q (w 0x348635f89791405 0x1eaa691c4310b5d 0x5c40ed4d258bbe 0xf0c0f04d2782de) (w 0x2efa694c1b70ec2 0x9bc05d844509a2 0x34ae244883889a3 0x118a67fc3a919fd))))))) (q (q (q (q (q (q (w 0x24841488b610042 0x129c3714d2d92d6 0x34b423184610006 0x20c04b40039242) (w 0x1dbe3b788d89a5f 0x12dc2bd86f71189 0xc1c4a144b78d4e 0xfac35384b70af6)) (q (w 0x55c490876708c6 0x24645b48707138e 0x1bde05d844511b2 0x22fa353c1570d4d) (w 0xea45f986a70756 0x25e4237846308c2 0x111435b86bf11c2 0x1a9e45b80bb10f2))) (q (q (w 0x15dc45f8c5d1089 0x184c61789ef126a 0x24d60b08530918b 0x1e1c3e282611499) (w 0x250e1698161029e 0x250430a81ff0d99 0x250c4228d0b11e2 0x1c3c4e3867f0ece)) (q (w 0x58c42e832f11b2 0x1b360ac87a70c3e 0x116c23684e30915 0x6ac1d68a52949b) (w 0xcf619e83408357 0x4b21a0c4170281 0x9244374d318602 0x1d4421a896c9a67)))) (q (q (q (w 0x1fbc2148bc709a6 0x5343e24435898a 0x9fc66a81f8978f 0x17e464982cb0bae) (w 0x21ac64d82929a6b 0x18e264dc96b1242 0x17942b4839f18c2 0x1c3c33f88de8c73)) (q (w 0x9bc46c876f06ca 0x7fc0f24c6181be 0x1ac0f141e585d6 0x340616b8d009a6f) (w 0x2cfc38b8031190d 0x1f545cb80ed01ce 0xd7c3784c8780d6 0x34ee24488aa9a73))) (q (q (w 0x1d9c6174d3d9872 0x30be46c86f7138e 0x2d66053810116b1 0x1faa64bc4cd192d) (w 0x29ba5e5c16f1796 0x77a553c0e3154e 0x25040d0805702ee 0x1a4433f82b101f6)) (q (w 0x1114238870f0d96 0x34fe06f826f0176 0x32ce5048cb306f9 0x1eca3c8c7ab0f21) (w 0x1eb43e84d418f56 0x34406c8d411966 0x127c5de863c8f5b 0x1e4419787ad1232))))) (q (q (q (q (w 0x1e4605d85dd02b2 0x1e443d6c7ab105d 0x1ba23c8cd3f0bba 0xc040ff863d1416) (w 0x19fc3b388df1282 0x1284253870f138e 0x24642388349093e 0x9bc05d84450ede)) (q (w 0x18f433f84f6977b 0x2464238849f0e1e 0x75227bc0bb088a 0x35063b38b119622) (w 0x14426a1c7ab1071 0x3940d5451182f6 0x3516114886e8357 0x14426a3cb671149))) (q (q (w 0x1c0c37d86cb05de 0x1afc4bc89d685df 0x5ec69c82ee9a93 0x1c0c33f828f0522) (w 0x243409e42ef84de 0x352e01681229a73 0x18b42b5819b16b2 0x12fc2ee87450a1a)) (q (w 0x104c20b82f696b3 0x126450642f78b16 0x8cc11a8d4d846e 0x17d441e4d4f8b1a) (w 0x353a6a8c60916ce 0x251c06b42f785ee 0x2bac1bf87b10676 0x1a4c2bb85871576)))) (q (q (q (w 0x5843b88267087e 0x1c3c4e386cb0ece 0x1f3440980df11b2 0x271c6a040d78ca6) (w 0x13dc46c85cf0c16 0x16ba4a3c5dd01be 0x14241e28bed04ba 0x17742ae84f30e8a)) (q (w 0x1ba431e4d418ca6 0x24644e3849f0ece 0x12c65746e991b2 0x283459a864b1792) (w 0x267437d83a911f2 0x15dc279844508c2 0x290c4374caf96fa 0x21cc127825b0c32))) (q (q (w 0x5643c74a4386fe 0x72c27c88048f1f 0x248407d894108c6 0x271c2dd86910cfe) (w 0x3024305870f0e0e 0x37c13784f711b2 0xdfa27cc0bb088a 0x1e043f3832f10e6)) (q (w 0x2ef430c833b0f42 0x13dc3f2815902c2 0x353e15480df0f2a 0x3ea6a9c43f0b5d) (w 0x1c3c4a086910396 0x9bc46c8b691812 0x2ec0e5c44501be 0x2e265c488d89aab)))))) (q (q (q (q (q (w 0xe41a583330b75 0x1dbc27a860b138e 0x13dc46c8b891812 0x37c05d844509f2) (w 0x3645c4433384de 0x14241968bec8b77 0x15746abca7b0e8a 0x1f0667d87c09ab3)) (q (w 0x2bd267dccfb0f5d 0x2bd632982db0652 0x204a6adc34d0edd 0x27da6aec2db05aa) (w 0x21524fbc0df04de 0x2df4305885b13de 0x15dc31e8bbb0ece 0x11c4374849f138e))) (q (q (w 0xa1c2ee84451232 0x81404c4d5f8176 0xf141e38bed041a 0x5843ba87450a12) (w 0x173c14385dd0c5a 0x4045a684109ac3 0x1e4c0a081390812 0x2240ac8775044e)) (q (w 0x7e456181610596 0x18fc2b585691926 0x174c30b86191ac2 0x3440a787b50faa) (w 0x16444544119abe 0x222e05d8b8916d2 0x1d2410c83231491 0x1c0c06e81790cfe)))) (q (q (q (w 0x18dc230891917fa 0x1f544248445093e 0x75231bc3010176 0x191442a8bfd8aee) (w 0x357e2e7860b13de 0xa3c176866f01fd 0xe74139809d0dbe 0x164490846316c2)) (q (w 0x1284387870700b6 0x11c45c48b69094e 0x2ec0a784451232 0x248451a8462813b) (w 0x173c3158d5f0ec6 0x3fe327885b088a 0x1c5c13e810115fd 0xecc1e5806700c2))) (q (q (w 0x139c3da83950836 0x127c64b814f08ba 0x1e4c05685dd088a 0x1c1c49080b507a2) (w 0x13d446c88e10e3a 0xbb4299885485db 0x325c207852e85db 0x182c6048beb0342)) (q (w 0x15dc41786450b6a 0x11142798b7d05f6 0x2152337c0b50f26 0x15dc2bc85cf03aa) (w 0xf4424f86e912c6 0x17740ac89190f26 0x215251ac74b10b6 0x1d9c4f78645172a))))) (q (q (q (q (w 0x28ba57fc8d9138e 0xbb44b24a2f9582 0x1d2c42d85dd10a6 0x2d41e88793015a) (w 0x18c43ec845c85db 0x162c56147d9893e 0x1bc081810503f2 0x1f64096812700e2)) (q (w 0x1f6648487d516fa 0x2e5641782d1194d 0x16d442a81a71811 0x11141768aff0fb2) (w 0x1ae43da83d10f26 0x1dd446c87071242 0x2d45ca80df02c2 0x1fe43a5885b015a))) (q (q (w 0x2502176c9090c3e 0x1adc36280fb15ee 0x9bc4d286f50d16 0xb7c16a8809107e) (w 0xf4605d85430a8a 0x26961d9858509c1 0x1dca288c5110521 0x1ecc3e88aeb02c2)) (q (w 0x35241494af7829e 0x210c57b830114c2 0x1fdc41d817d0a72 0xb5416f844509f2) (w 0x2ec2ee86530c12 0xcce6aa833289f3 0x15ac637858b03f1 0x18fc31c86170c32)))) (q (q (q (w 0x344657849f0c7a 0x35040ac8a61013a 0x1f443d9883d16fa 0x13e427a83330fee) (w 0xb543ca82df10ca 0x194c30480bb029e 0x2be46a943338bba 0x210c2ae81610ee6)) (q (w 0x1fdc29a85371076 0xb7c19985131a9e 0x1774329860905aa 0x208c06b88288667) (w 0x2d6206bc5350a72 0x182c31e849f13fa 0x20a435c8cd11276 0x116c22284f31a82))) (q (q (w 0x248416f82d508da 0x23644e387670e0e 0xcbc0568d5d01be 0x21942ee86091426) (w 0x2bac49d44f98ca6 0x69c29b89cd1052 0x284c19784f91046 0x5843b886cb0f9a)) (q (w 0x357406f88d90e1e 0xb7c3fa80d71042 0x21942ee860905aa 0x30a45b044f98ca6) (w 0x2e2445a81cd00b6 0x1a4449080d709f2 0x236438787070d96 0xccc3fa8d5d01be)))))))))) (q (q (q (q (w 0x1e5416f8865088a 0x1774329860905aa 0x2b0c30b863c81af 0x29c40fc4333992e) (w 0xae4113862d09f3 0x169c34989eb056e 0x10942c28b1309c2 0x1f544b683330766)) (q (w 0x215452485dd0c12 0xa1c170814f0f6a 0x34d2199c5dd0c12 0x10fc5fd8323037a) (w 0x275c06887750f26 0x23844bc847102c2 0xc0414986b70d7e 0x5f429c885b0666))) (q (q (w 0x1ed442a87d5088a 0xb843fc80bb029e 0xcce2ee8609050e 0x27ca317c62f0c6d) (w 0x15ac2c586378826 0x104431e863b192e 0xb840a787b50faa 0x2df42ee8609050e)) (q (w 0x24ee0de8d4c8c73 0x34431c832306ba 0x2df40ac8793013a 0x1fe4170833310a6) (w 0x1f5442484e308da 0x53c3da8855050e 0xcce06b85dd0c12 0xccc3d58947105d)))) (q (w 0xcce06b88550bba 0x2fb4556820d0129 0x14242c58417084e 0x17743188c9716da) (w 0x31cc4f30c9e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,38091568498561244912161653757231522440353801207814),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,959366236432547868),(17,62871669684270893469147278),(21,990895282651873413),(25,626472622282261061759160197289),(26,9445872501803636400285),(31,125730867955240634914242567),(35,1108012517093875847),(42,59847953106111429574983815),(69,113260906021007),(78,2028481147030061226545485948616726),(83,100067639189659),(85,56826302738945650591973523),(107,626472924587340762090417332288),(119,74357129229057803179778183),(127,349852315121592812279050234684621959200788),(132,9224371956933029240979),(136,981885336094474395),(137,68009752131199995640766599),(168,86871888756833),(173,626473526762809309505936179350),(179,51177427936563469212387987540404125700),(180,76473782561672965406498973),(181,1531345382561980498),(182,131957302001805),(194,10773348932546904498180),(201,828761848849604741),(205,810742502202318980),(206,1026915284316102788),(207,1026919682631049348),(213,3800421137435417001991),(214,2765542882517062519157446353380155362535464982),(225,819750800968704134),(226,1035923583082487942),(227,1035927981531652230),(229,3210116305033915342868),(234,1121527164602957921),(242,307041168638461097597651427356),(246,549495785227034679),(249,14131746239366994255894),(250,73752887558569537844977832),(251,1724926490199908374),(252,102266259734690),(256,11363685274753373192237),(257,269902967459890680502558244892),(270,25635987503),(272,1720442132025958439),(291,277330607695589446404865884176),(322,837769598330101906),(325,37782695435645196773670965),(334,846777897163456660),(339,5192923329947593612037681023721640),(342,563000536660975669),(346,16644178017),(352,855785096552431766),(356,9076653869361651949718),(374,42706581430772320971590946820947705877),(375,3802421353022731113800506731092599344665346054),(379,338961119141196149875875578382673721417878),(381,140754199961781),(382,9076897086833086128283),(395,30226355566147163803279364),(401,1139514621251829917),(409,42540427931315524071137449212618735669),(412,5111771392894879038909064716451988),(414,14905446628856175190060),(415,1819512527936544812),(416,8818543580162647384214),(419,210015110045727),(431,1842008532686258180),(432,616563055420211393316076634262),(436,77380440019382242476048560),(453,6383334645262242160775),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(461,1459212463857246212),(462,1459221259950268420),(466,1031448573777313925),(467,1026937276964839556),(471,14062228303199680988610893594489524792490923387508833636220932),(476,8043748802220791185540),(478,569517103277352646072276754568),(488,616552477060693021924853719062),(489,15053020595190753755202),(491,923326993851793540),(493,227054990057510),(494,932334193106534532),(496,188022327394359),(497,986377388634980484),(498,30830486412040401280090116),(499,119860593524899),(505,1153060606586691772),(513,14020088513050473570349),(515,15680227902597896912910),(520,1569464773852847200081018476492790285893757450098062131253),(529,123709689569415),(532,9335137992517053178015),(534,8892262985418564313228),(535,227054990114871),(538,77380587624862778054140061),(548,262468981064678267941168398340),(553,1139531116677685405),(556,981902380739747986),(559,12544200349122673803284),(584,15495814511654205014042),(588,67707742001203571594543246),(603,34894734391302860137297692217898057938496884408348),(616,42539210825785944399843587178107428917),(621,1117015317564457119),(623,123160269340830),(624,130857387475110),(632,222108194734179),(635,5192923331761572159831789483237398),(636,5071072874953927396989990335668381),(639,4612100396326377136148),(645,129757741613220),(648,3457034751261902909926668778704163414525231110),(657,13208620918393862373446),(658,8117414156583860076691),(659,7674638263315883761806),(662,5192923314532387405344066262769809),(664,136348636086288),(675,68725315739703),(676,4501514517373711433798),(677,11363649245956354228265),(678,37783101291024319976538160),(683,114852565098902885036040252),(685,13429734148748914294828),(696,1080994217999302828),(697,1135039063399170220),(698,1135037413527748780),(705,15053047628335000698926),(710,131957436039342),(711,131407076245678),(722,636377351706831180216216756393),(733,391859898905952264),(769,1121532109519233172),(776,1711436584052031547),(778,25636085819),(782,138555311210682),(787,1711436585126035516),(788,9445818459157528420528),(791,23386847573714374747996477509148477995329465524265),(795,4848008457763789867772343982727318),(796,23478191432856195072906537646855362529508593901632),(799,1153060608667254972),(801,1387155418501308469),(820,1751936540138848260),(821,15385147558008749203476),(822,126033542186047456325828627),(823,2341844771498457829627203661269914248049777713781997223957),(824,9224227824150620070042),(825,1823994134176776196),(826,7748447747163028619411),(827,4990076932854822215709697988804756),(828,8892267487367984693388),(829,63475357754257671850197139),(830,9187442420738211446838),(831,3547445),(832,959367336615452819),(833,1751958533056086060),(835,1769972931565568044),(836,14352044320389790793794),(839,3514649),(840,3547417),(841,9335174030111373131952),(842,3219739),(844,130857387319462),(845,3252517),(847,252559716987521837668862312452),(848,8264965591174996852832),(850,3547433),(851,28228015912472455447897389731727633565554991177781),(852,14942340130748496445506),(853,1783483730447679532),(854,15237560094622271291418),(855,1819512527466643500),(856,1842030525603495980),(857,9002880406064719110292),(860,47834460512287),(861,1531274456545517588),(864,1121532109115932726),(865,8117553784115361456276),(867,3137847),(869,3547447),(870,5132063699064385191233711912689686),(871,11363649248705133256724),(875,756685010740740136),(878,138554573168781),(880,3219781),(881,262473514794756239832709087236),(882,3318085),(883,262474119257666047147430658054),(884,5192923329946117498657483205558292),(885,218259904036963),(886,1396146124611698710),(887,819741999438938135),(888,224307217989731),(889,3252585),(890,1878068121400131634),(891,168798831488399069493199487152311226507286),(894,1265562078530912276),(895,116561118240852),(896,1153027620096827559),(898,869298644079460514),(900,105015844151461),(902,9003042556543501901988),(904,1026900988382969956),(905,954843394345042004),(906,9335137994716411764893),(907,864771401797632064),(909,1134987379439861884),(912,3514721),(913,1080944183911415920),(915,963850593599782998),(916,819735405523927094),(917,1035908187637710950),(918,1008886589873487968),(919,3481957),(920,3481959),(921,810728206269186100),(923,33853944789819434383802372),(925,945823066051963421149261938732),(926,657604719426961424),(927,940911810001611834206425399388),(929,1121499673590669445),(930,1121526064957112516),(931,8523251547150365327510),(932,51177427936563469212387987541813526534),(933,9335174030108285902912),(934,1099004218328064164),(935,604183654732200676539210301577),(936,136354073264332),(938,14020088513050473963612),(939,1040455772025577638),(943,3137877),(944,1040455772025577641),(949,5132053800080309955052452721729600),(951,3210116308882340331542),(955,277331515939669825596911108140),(961,76473782561670216627486877),(965,7121267464103569645718),(967,98966516277300),(968,42540427931296788192797128337490706485),(970,1491011),(971,1080990366486618164),(975,1153054003207970897),(977,17613609726801645310645872814238875652),(981,1153058410180567209),(982,77380440032868848074489910),(987,7932928714643804045462),(991,1787965337157812228),(992,2854839792710568097585145105566979306893918238),(997,7674633757517367353480),(999,1071983720276615343),(1001,75564874335441879613825181),(1003,73751264213560905203613829),(1004,2084386268921826794428020408280977116863820640122674233408),(1006,4612122914324513988628),(1008,1711436585125814325),(1010,391859900986613782),(1012,1842020080779714564),(1014,5192923331761019234943369325477916),(1016,9445818463007295275182),(1021,7674768869354344947848),(1022,77378373745326616365777041),(1029,9076653868811761819798),(1036,77380587377133459648880802),(1043,262474118076930293647676858374),(1048,8892253978219175354504),(1049,115461603292203209733185598),(1056,15385147574503235821645),(1061,9002857885867424759941),(1068,9335119980315284979874),(1073,68916889132195395157598356),(1074,1153058410314866869),(1075,633901773785977887723682726069),(1077,15384967400829514850324),(1078,7010605008561659625614),(1079,633901773675207329297907171490),(1080,1153054009650970799),(1081,869296994543485073),(1082,1153054011597381808),(1083,1787965339640979460),(1085,136349240836228),(1086,1099008066954502340),(1087,869298094524989503),(1093,2150150845246021628379958494961686),(1101,1139540463197888669),(1108,3210102794235033206806),(1114,1261055727171174407),(1118,1012738319093439253098075930628),(1122,115461566389674877106479169),(1124,14094852772111974023247),(1125,1112492474403037332),(1129,6936804533563372576901),(1130,25636610110),(1131,170982447177759),(1132,188022327517206),(1133,779213455781740692),(1134,25636266046),(1135,1387155418501275701),(1136,3383639),(1137,3383607),(1138,3416445),(1139,1589839396126556220),(1140,4612235516962065317968),(1141,102765336197724889177276468),(1142,1720443784716410942),(1143,154487222870038),(1144,188570405363734),(1145,9076838540037124972679),(1146,1396149973036736534),(1147,1531274456680013844),(1148,3383679),(1149,563017030878871612),(1150,562996686826676253),(1151,6936791010669057171596),(1152,68725181423645),(1153,1387141674136125469),(1154,4612068869480053448724),(1155,8744567407048492089396),(1156,1157564209166024768),(1157,1157562001754161216),(1158,869299742987010207),(1159,136901277941812),(1160,12080283700),(1161,136902083248192),(1162,12885590080),(1163,77380144655277889709949087),(1164,414379000178327572),(1165,1860053722890649650),(1166,3121461),(1167,1139543210634780829),(1168,3416405),(1169,3579082728200118861844),(1170,25636610158),(1171,1927609368179343420),(1172,3449173),(1173,1720563081526566934),(1174,41875671944170399535920279178701938843),(1175,23019339886),(1176,210015110414398),(1177,846825343151766333608108015703),(1178,136348636553256),(1179,14094442976987919564950),(1180,3137857),(1181,338960952825432446660494643003013591195798),(1182,869296994543542434),(1183,9445818439364976746665),(1184,1387155418165714980),(1185,9150454358654395424865),(1186,136905640345652),(1188,9445872508951536042172),(1189,16980549716),(1190,1026937270857007145),(1191,73752924452056035795288233),(1192,262470492037476332793191841836),(1193,16980549684),(1194,9002857885867424587923),(1195,9002970478057333629075),(1196,968383332164452484),(1197,9335083926778918805640),(1198,9076626847213796114495),(1199,9335174018563480944821),(1200,74356833941526190629347486),(1201,9445872513898734067869),(1202,344406301646204036991230573809203758137489),(1203,210014305050686),(1204,131957435981998),(1205,3416373),(1206,9445872508949925167261),(1207,1535760461839237140),(1208,1071983718196240553),(1209,9334881264245931221140),(1210,6789226074075533926550),(1211,869294245496037512),(1212,3514709),(1213,1153058410314768553),(1214,8892199939422498881672),(1215,101166412488840),(1216,25636094003),(1217,116558702321748),(1218,1116972981131706408),(1219,1040432680804884615),(1220,9445872513899069612189),(1221,1720563079982858262),(1222,968375085894385718),(1223,8892199939422498898056),(1224,77378373727310567179542673),(1225,208915598639164),(1226,1121500773102297223),(1227,869298094524981415),(1228,819740899793092629),(1229,125909249728676),(1230,414379000178720788),(1231,3449175),(1232,3137879),(1233,609140250592629665003625169044),(1234,132506654990502),(1235,968373436358566035),(1236,8449437548707872874653),(1237,76171329727819428086251716),(1238,76171182140342292813521032),(1239,1139514621721690274),(1240,1855551774141546588),(1241,1531292598621872157),(1242,9445818439364641202338),(1243,1121496924677243028),(1244,1116998822943662096),(1245,9335151505515361181892),(1246,1396149973036736550),(1247,75566866777478066511241399),(1248,1099008066820259909),(1249,841872979896949730667626405970),(1250,3121495),(1251,3514711),(1252,2810167),(1253,74356059178275094828146838),(1254,170427993604127),(1255,75262384554053699334561942),(1256,9334881264245931221125),(1257,117658213949526),(1258,208915598770268),(1260,117657408643158),(1261,77380144655275690619584669),(1262,1153027620231053373),(1263,562997787881865245),(1264,77380550699847784177467564),(1265,188022327517254),(1266,7674638264415529607304),(1267,37783433354950489835978820),(1268,4949474988139360190908788021829652),(1270,11363487112520941248532),(1271,210014909112423),(1272,117660629868630),(1273,549700692219197857197899096214),(1274,136903559659604),(1275,391859900516835366),(1276,391851654179627046),(1277,136901412159542),(1279,136900472635432),(1280,12885696596),(1281,12544348966810663952413),(1282,105565935476894),(1283,519970234150824897970266585852669946511364),(1284,77378373727307818400473245),(1285,33551491928950896100589612),(1286,1121523316177813670),(1287,136354743590953),(1288,116557897015380),(1289,98966516178965),(1290,604172472131475748123720278173),(1291,117658348609669),(1292,1040433780048076967),(1293,1531277205727518788),(1294,8117414171977157157004),(1295,37783433354950489835978772),(1296,15200680126069894455316),(1297,562996688168910877),(1298,14610298737421724516418),(1299,869298643609600157),(1300,9002880406064719110308),(1301,851279847053607069),(1302,15385147558010427047996),(1303,621519652608819464237596442765),(1304,2531609),(1305,1080949679992774677),(1306,348491185613203099542800100269009777377300),(1307,609126650177158998776142250116),(1308,9002839869819446468756),(1309,1387155418031472676),(1310,1139536614974136484),(1311,1121499673590669476),(1312,1121500773102297238),(1313,42540427918934314938566133290661855377),(1314,841872979638681768751480324116),(1315,11437445230550092947487),(1316,12886179937),(1317,7674777876553733906572),(1318,136345952116821),(1319,8523224525002509770911),(1320,77378373727311667630719133),(1321,26297162157928486757777430),(1322,138551351017569),(1323,2810165),(1324,37783433354946641343717405),(1325,73753182891143742128226472),(1326,1135039055815024681),(1327,14020088513050473963580),(1329,1085473625552068770),(1330,77378373727300121617735825),(1331,77380144655277889710121122),(1332,1108012517094113351),(1333,1108012517093335079),(1334,9445872508951535780027),(1335,210014103330847),(1336,75564874335441879278280861),(1337,210562315886614),(1338,846777897163235461),(1339,14094420484831191187527),(1340,626464157218722869561510830228),(1341,9445872513900143747260),(1342,1035945576267300947),(1343,9335178524911887360157),(1344,562997787881824287),(1345,1022420481855627428),(1346,1022418282630906004),(1347,1153054011731746992),(1348,1153027619827474493),(1349,9445818439364708311213),(1350,8523224525002509566087),(1351,9261364533069014925476),(1352,1013406682913554568),(1353,9150404802561926946901),(1354,8191210148874180280465),(1355,936845490187804807),(1356,8449437547608159715461),(1357,9076874545743393079471),(1358,9076626847213997645974),(1359,8523251547150365376687),(1360,8523251547150365401238),(1361,8892344050210917417096),(1362,8117414159882394960005),(1363,495443793269940255),(1364,4501397412237050896406),(1365,562997787680579615),(1366,8855301943827497287845),(1367,4990076935272710757444748573851796),(1368,792725353370058887),(1369,77378373727307819071586463),(1370,116558702747783),(1371,9187347846801680384133),(1372,1099010815599329485),(1373,1139516821281816738),(1374,136354877808681),(1375,1108012517295702127),(1376,125355601207437),(1377,981897982156210240),(1378,11437229051169969717255),(1379,936845490053587077),(1380,7121289989799294664863),(1381,8043699247228908609669),(1382,6494033123002691993736),(1383,1040440377453437094),(1384,9076667383459068944534),(1385,1711436585461653564),(1386,262462633392378466706752110620),(1387,119688268305299409180672066),(1388,74961075454362628134158481),(1389,1711436585461653596),(1390,1117010915759415428),(1391,210014908588079),(1392,1040432680335081607),(1393,614092011044941609281114112148),(1394,869298644079050780),(1395,1139516820879220884),(1396,869295345544487036),(1397,76473450290566916352499857),(1398,77380587498732848476881044),(1399,3129451),(1400,130857387704535),(1401,544758000333941088814342766726),(1402,76473745681688467896443048),(1404,7121262964898364047376),(1405,210014103388219),(1406,564564738657337358001124909201),(1407,41376866516010594269143408079536652310),(1408,9076883578784056795311),(1409,981902380337037398),(1410,208919893876828),(1411,1135043459968409693),(1412,28992028734),(1413,626471413061253001856599474333),(1414,959372835784401053),(1415,9445818439365111021713),(1416,14094433995630073299041),(1417,42540427923887284501313768215067197602),(1418,9150670559477277343948),(1419,136355616866513),(1420,136354877710377),(1421,68723168034847),(1422,74962292939471492964565137),(1423,1026920227353051177),(1424,9224493560170953719986),(1425,981897982156251301),(1426,9076883578782177681577),(1427,75264524642103917297320087),(1428,11363649242107862130708),(1429,1098981675520925859),(1430,7121271974300132548756),(1431,8449559153044570308740),(1432,8892267488467496321164),(1433,8080520668436440973452),(1434,74357461319984127709347974),(1435,8486159873128128094249),(1436,1035953272848547881),(1437,1860034478551121942),(1438,1035953271506206761),(1439,8523224525001905701000),(1440,8892267488468435869836),(1441,64382089111547529435299997),(1442,131957436063918),(1443,421967749342159459622661963987299036446724),(1444,1139543212245418148),(1445,604183654879774623629986390157),(1446,936845489248256133),(1447,74356059178275094828277929),(1448,1531279404817883141),(1449,14020088513050138124341),(1450,138555311210687),(1451,981902380739747991),(1453,9445872513900143747292),(1454,227054990278678),(1455,188024743452694),(1456,6896266878942124250284575321800708),(1457,604183654732200676539210301572),(1458,9003096601389706944685),(1459,1153058410180960440),(1460,169880385658902),(1461,1099008066954502308),(1462,1121526065091354820),(1463,1121523316177084485),(1464,6457112614357020278920),(1465,9187519006128649724039),(1466,1139547611433148600),(1467,609136019573626447386241253544),(1468,58337681405932864185581713),(1469,4989943235330579381132507864924200),(1470,1121527164602982497),(1471,1139547611432755384),(1472,1035925232349929606),(1473,1153054011597529264),(1474,8449437547608159789189),(1475,1540278906820018231),(1476,391859898301972488),(1477,1387141674270367764),(1478,1396151622304178198),(1479,9003051565391419875461),(1480,188570606690326),(1481,7932955736241568268438),(1483,8855477588061859422358),(1484,8449437548707872800916),(1485,98967322140813),(1486,1535760461839351828),(1487,40878629220687650142526348374419169430),(1488,9445818456959444811921),(1489,1108016365720846543),(1490,8301967182757513912470),(1491,130857387729111),(1492,633894518238582132217281323170),(1493,75564874335441879278280851),(1494,9335047896876683018268),(1495,77380587606841781669765277),(1496,9335178530960543547549),(1497,127008962683044),(1498,9002857885317668872340),(1499,74960190042184382900306020),(1500,828755251310133381),(1501,76473745654667421699965096),(1502,348491185511570672809737794654009398042646),(1503,36875853429412795251048468),(1504,864791189852258327),(1505,170427993727007),(1506,15385134050509878386741),(1507,16644292673),(1508,74357793383910848532627591),(1509,9335151505515360837744),(1510,981901280825409620),(1511,16710893635),(1512,73753182891143742732312757),(1513,1878139039900123186),(1514,9187347846801680384148),(1515,1711436585126035507),(1516,9334921796642577686697),(1517,16644292705),(1518,1099005318040944804),(1519,8117490733720444027025),(1520,1396163717603188789),(1521,131957436039345),(1522,72544293960510362747117716),(1523,8523251547150365376678),(1524,262470492037476332793527459884),(1527,633901773527669423098173825172),(1528,5192923331761019234944473468108854),(1529,1040457421293019305),(1530,14094852751219776479254),(1531,1139547611432755381),(1532,170979897286678),(1534,1121523315975774305),(1535,188029843726358),(1536,6789217063577542893701),(1537,25637544061),(1538,1387176309222187044),(1539,12544348973408069525524),(1540,3210102794234831880214),(1541,1139536614974202029),(1542,131957435982001),(1543,68916594074382001775902852),(1544,4949474988139360298996830359486549),(1545,210015110439015),(1546,69218124444911820720062600),(1547,1031445275242807444),(1548,5213188392975267728530726674808994),(1549,7121271967703196901512),(1550,1153058410315161784),(1551,414379000178597908),(1552,188022327492627),(1553,9003002017000365547668),(1554,3791296842547965798877896812522907600360095748),(1555,1153060607526084765),(1557,1396163716931960863),(1558,136902083264576),(1559,168798831569553468521980605875541976195094),(1560,1720563081526566943),(1561,188022327492639),(1562,1540278906819895315),(1563,1013429776952729733),(1564,1139547611097129129),(1565,74357719596911461265621142),(1566,8855477612800871088297),(1567,8412679160296561352741),(1568,72846488530926476014780590),(1569,9002880403315805626516),(1570,1085498366040055973),(1571,1008926177124515936),(1572,77380144655278989490208930),(1573,77378373727307819205804189),(1574,549495783079452719),(1575,9445872508951536083120),(1576,828759099802173573),(1577,344406633689511840148722944417352366866580),(1578,1396163717401862197),(1579,819750800968704151),(1580,1107989974287311011),(1581,2535581007852476998544656895000622),(1582,1071983720276615337),(1583,9076653869361651949734),(1584,391859901187940405),(1585,76473302878739515617616004),(1586,11437445230550093045801),(1587,604182446138422438739300499484),(1588,7010591510957521100935),(1589,9076901570639759335590),(1590,563003285440045109),(1592,1711436585126027349),(1593,1112492474403037348),(1594,3914970574576477838236887830208667),(1595,1008905279020638229),(1596,1878099459092267090),(1597,1098979476296196244),(1598,4868370109131773383393844093059204),(1599,1040445326530584712),(1600,1085468676608802961),(1601,9003051565391419973801),(1602,1040457421158785193),(1603,2821370977072288912156034824261674728600772672),(1604,6494042131301458346120),(1605,616563961819428192511400886422),(1606,6420241645857945133211),(1607,626464157218677831915835392145),(1608,1031427681043259561),(1609,860288145685758111),(1610,75566903486297736943493277),(1612,1067465824917815432),(1613,69288037731723697135210547218877661190),(1614,76473782561666368001122461),(1615,869299743725289634),(1616,8523224525002711048342),(1617,235851083325461),(1618,10847144917140509089798),(1620,8523251547150365376681),(1621,32071438946930506450836585105069342852),(1622,7010591510957722427527),(1624,1139548706112372898),(1625,633883637721715633571864240285),(1626,633901771793499819991524196511),(1627,1842018981268070406),(1628,4259611131750837436435789549657676732948824092),(1629,72846082535910472508784797),(1630,6789226070776596316262),(1631,7121294490099581730973),(1632,1116993323573371012),(1633,74357793383910846921818278),(1634,136349911523349),(1635,1008892084881104917),(1636,131957435982015),(1637,609124836972901523919157403810),(1638,9187577559522687246505),(1639,3579060210198424764436),(1640,945861454095721041458751086644),(1641,1139536614974136489),(1642,9076883578784056729766),(1643,1117016417478754461),(1644,1117016417277452433),(1645,8892159402078049992839),(1646,9150598493086273863839),(1647,16644276289),(1648,47834460594231),(1649,9150521906048984481808),(1650,594281042735735438685389250692),(1651,604171565474004528048507207828),(1652,604170356437472921030434726036),(1653,2821376423085764338078893920369088448953557088),(1654,344407132170203536808645906796215358103616),(1655,1013431426018943123),(1656,9150512914244033552539),(1657,1117023562760503398),(1658,47834460569655),(1659,132506520756388),(1660,77380587629366374728802368),(1661,2854839792710568095098384510134223162824785950),(1662,228704257744918),(1663,127004733988935),(1664,9187518980837935956118),(1665,391859900986613813),(1666,1080995317712216241),(1667,9150301219222755262596),(1668,3210116307782828728342),(1669,391859900852396085),(1670,135805055565988),(1671,135805055344773),(1672,209462804258838),(1673,26297272793355833229623316),(1674,9297983259302731743356),(1675,63473111525080226932717212668506071084),(1676,7896161326736329597077),(1677,2535563671855448907461402672087084),(1678,4612194978517433884692),(1679,74355690216367624021074070),(1680,11400650834240671752221),(1681,1153054011597365424),(1682,1153058409173934249),(1683,101166882300067),(1684,8523413676736950698153),(1685,136901412257846),(1686,69288037731723697135179020372218626054),(1687,7674777876553733906568),(1688,990878239617548349),(1689,5192923329947298464132501201035426),(1691,828759099802157201),(1692,67102504206532578104262806),(1693,136905304703072),(1694,9335173998220904628320),(1695,6789162975296601120821),(1697,77380440032886440260796470),(1698,633901773675207330947912835234),(1699,77380440032886441267478624),(1701,6936718951975306297477),(1703,42540427918931291332312609362066989109),(1704,9445854496199273136182),(1705,1153054011597127825),(1706,391859900516835369),(1707,2854839792710669544299112827973251643418771624),(1708,348491185633626653356825264856604696019112),(1709,3210116305033713934358),(1710,1121502422502916148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324c49d86370b19 0x34407f8639193a 0x1ed43ba8b7d105e 0x5844298d55013a) (w 0x11b43fc8539029e 0x1f5442484e30bba 0x193c42d80bb050e 0x118a07fc1590f26)) (q (w 0x24844a0863789fa 0x236438787070cfe 0x18e605d844501be 0x58424f8c870ee9) (w 0x340416b80d11232 0x1ed43ea8639105e 0x1f6249dc0bb029e 0xbdc3ba89211a32))) (q (q (w 0x23640b083010e0e 0x116c41780df1a16 0x1ed414384e308da 0x24ec4298b7d029e) (w 0x11140ac879301fe 0x8b469442f78c9e 0x2df417b82d7187a 0x193c49d885309e6)) (q (w 0xccc07f81590f26 0x1fe207fc0d710aa 0xbde29a86390f5a 0x2eec317841114f5) (w 0x1fe4170853710b6 0xbdc4298609050e 0xbde06b85dd01fe 0x1eac4178bc11779)))) (q (q (q (w 0x35c42485dd05ee 0x1a1403c42f781fe 0xc0ff84070d0e 0x1c1c38584a11282) (w 0x139417581a90a3a 0x236448c8b6902c2 0x342c0d58c090ede 0x53c222826f01be)) (q (w 0x148c0ef40038176 0x118c0bb801d140e 0x248439887670522 0x15c25385b50b62) (w 0x2bfc383870b138e 0x23645c4891916d2 0x15e405d8849088a 0x1d7c325401d90a6))) (q (q (w 0xe5419d846300f3 0x15ac2eb850b058a 0x3444e78cd30316 0xc41782d7003a) (w 0x2124222814f0f6a 0x1fe42bc80bb0faa 0x216c29988530a6e 0x35c07f82f70c9e)) (q (w 0x1d9c3378a34803b 0x14e446c8853138e 0x25ec41787f901be 0x3fe3a5885b05f6) (w 0x73457f85b51811 0xbb429c8b8910a6 0x1d2c42d84450ff2 0x1ac3e541a981be))))) (q (q (q (q (w 0x292420d877519d2 0x24642738161015a 0x1f542ee84f519da 0xb7446c88e10e3a) (w 0x320c1e3895a8357 0x6a416e81ab10a6 0x177406f86b90f6a 0x7440a885501fe)) (q (w 0x2d5c4df40ff81ae 0x7e41ef82c90c32 0x2df40ca858d1926 0x26bc51f85dd09e6) (w 0x6a61688279149e 0x1fe465080d10355 0x1ed40d488530a72 0x3fc41782d1029e))) (q (q (w 0x216c3ea846d08b6 0x215400e88150e96 0x18cc54140ff81ae 0x256c1e3850d0a16) (w 0x214c4bd82dd031e 0x3fc29b85330ff2 0x7440a874b10b6 0x200a00ec0d70bba)) (q (w 0x122440f40d78912 0x6a629a80d681ff 0x35c6958d5501fd 0x182416a82df10ca) (w 0x6ae2ee801d1212 0x2142176ca3101f5 0x740d582f78912 0x3144196819e803b)))) (q (q (q (w 0xcec0d0837b03b6 0x6ae222876f1812 0x194c2ae826306d1 0xda667c88668667) (w 0x208c16d832915ea 0x20f432985dd1a9e 0x2292203c5f50be2 0x17c420384118912)) (q (w 0x35a203c4f5003a 0xb7c3fb87f51a9e 0x17d42f885dd05b6 0x353c3fa44a18ca6) (w 0x17c42ee87f715ea 0x1932272c6530bea 0x1ec419d89cd0a36 0x1f341978a0906f6))) (q (q (w 0x1b2c0d585b50f1e 0x23644e387670e1e 0x194c414826301be 0xda20d5c53309ea) (w 0x204a1b4c6530652 0x13943c883690356 0x128427a86530bea 0x6ae00e84070a6a)) (q (w 0xda6194893f10cd 0x6a4695863901fe 0x101c29a84a10356 0x194c00e85f509ea) (w 0xca435c87c08353 0x17746a7882305b6 0x17d441e86530b8e 0x22c420885f10fce)))))) (q (q (q (q (q (w 0x356442141ab8be2 0x171c2ee84079076 0xb6c32985f50b92 0x241c6ab44a185be) (w 0x12846aa88211052 0x171c2ee861f0a6e 0xb6c0d586530b92 0x37c27b44a185be)) (q (w 0xb7c25087f70fea 0x17d42e385dd05b6 0x355420344a18ca6 0x72432985dd050e) (w 0x3fc0ac87ec880f 0x139632985c71042 0xa8424f80ad183d 0x1774272832912be))) (q (q (w 0x2fc441d44e58b9a 0x14dc20384e51026 0x194c2fa85c90b8e 0x31520d5c4a10356) (w 0x2fe45b4828f1512 0x101e05d80df04de 0x101c3fb87911a55 0x6ac32984a10bea)) (q (w 0x33ea203c01d0352 0xca42448803029e 0x177440287c90fea 0x2082272c6530b8e) (w 0x284a1b4c65306d2 0x23aa27bc6e91966 0x1ec449084f7065e 0x207c46c8aa70e0e)))) (q (q (q (w 0x11143e687970912 0x37c32985f10bba 0x148e194894e89ef 0x13941b4833309ee) (w 0xcce2e685c90bba 0x1fdc40985231075 0x12840d584070666 0x17d42e685dd0352)) (q (w 0x2ef442841a9803a 0x216a0d5c8150912 0x72429b82e10e96 0x1fe416e81aa86d3) (w 0x1e542ee860106d2 0x20bc06f85f110aa 0x6ae00e85f50352 0x27dc1b4c74b1029))) (q (q (w 0x215429b81a710b6 0x17d40d4882f0be2 0x34fc40a4407803a 0x2154299885b0e96) (w 0x742fa882f0be2 0x6a420387f90356 0xc28d8c088943 0xe06f844504de)) (q (w 0x256c03580630ed5 0x343c4288003102a 0x1fe425088530912 0x215441781ab080e) (w 0x17c42fa87950352 0xf42001c5dd003a 0xb54412883f01be 0x17c45b38865003b))))) (q (q (q (q (w 0xb6c00e41a9888a 0x1344412401d888a 0x20244618cf904c6 0x150c2a285350a66) (w 0x177430485f5107e 0x2e1a0d5c8570ca6 0x1b1438382b10a3a 0x37c222826f178a)) (q (w 0x14dc53d88c287a3 0xf4441283330652 0x17d441f81ab1166 0x22ec00e86090b8e) (w 0x150c42b86530352 0xe2ee80030a8a 0x298c00ec5850b59 0x185c30c8751162e))) (q (q (w 0x16142d341a98fde 0x18d43a88b170357 0x29c45314333897e 0x21c0fc43d186fe) (w 0x101e11b8498810f 0x302224cc0e31ab5 0x1262250c0e5034a 0x318c28644d184de)) (q (w 0x1432272c5e50a0e 0x191227bc3a30332 0x1c743b384e70b2a 0x14ba28dc8e1138e) (w 0x6b44224523809e 0x2f740b5886e8b2b 0x17941bf81d70492 0x327c1408be682d7)))) (q (q (q (w 0xe7c43a8b2283af 0x1424283861714c6 0x25fc49e81e08b63 0x29b42e785b08c03) (w 0x16c62ae85e514f6 0x270a317c3a3171d 0x1c1c24f86311242 0x19be38f84e68c6b)) (q (w 0x14d446685b1116d 0x1392374c7ef0a6e 0x53c456470b8b9e 0x15943e28b830e63) (w 0x1d2e3f78c9f06ae 0x26e408186190ce1 0x19c60a781610f8a 0x22b23b5c22d0f9d))) (q (q (w 0xd023c8c671098a 0x135c2978529057a 0x130425c87510766 0x5140ac87c5115a) (w 0x1dac43787910f4e 0xb8c2fc87ef06d6 0x13cc2f281c9050e 0x1e46661852e8683)) (q (w 0x1e5e1bf83550572 0x1f1408181550f4d 0x1e1c17f805d0b76 0x298c133861904fe) (w 0xa1c17180bb06d6 0xdfa3d6c7ef0392 0xa1c17187ad0e96 0xd043cb474b8392))))))) (q (q (q (q (q (q (w 0x1d2c4668a0f09e6 0x72414382e30bf2 0x16ea1a0c003117e 0xd5c3c387c500ba) (w 0xcec68188450ffa 0xd0405d87ef06fa 0x24840b543418006 0x1dbc45b87070676)) (q (w 0x37c137863911b2 0x1fbc22282d3108a 0x34fc40c884482d7 0x203c00187ef02d6) (w 0x5ae00188bf0682 0x247c0d48a7f0915 0x1e1c0b088ac8353 0x2fbc52184c50683))) (q (q (w 0x1d2e66280ad0fde 0x1d2c3b7c33b0fc9 0x11b422d8cc50352 0x1d2e166884501be) (w 0x2bac3c3805d1711 0x6a43d381450f8a 0x37c3f7846d08b6 0x13d43a582cd108a)) (q (w 0x14b43c341a98006 0x1fbc35c87c502c2 0x1d2e66282cd108a 0x15a4096887300e9) (w 0x262444d84c50c32 0x1fbc1bf874b115a 0x37c3b78cc5015a 0x13cc60582cd108a)))) (q (q (q (w 0x1e1c29687a68e97 0x53c0b087c502b2 0xecc270452d8fde 0x21bc3a88701045a) (w 0x309c44d84c50ad2 0x20c048476f8fde 0x12e4260875100ee 0x1e1c127843d10de)) (q (w 0x1fbc5c4815500ae 0x2b3a03bc7a701be 0x1dc3e247018e02 0x22b43b787a7028a) (w 0xb34422837f0a5a 0x13cc27b874b1816 0x16437d8b6080ef 0x16ec217827700b6))) (q (q (w 0xcec48687c50932 0x13dc605874b00ee 0x21e422288b709e6 0xc16688450fde) (w 0x126650788cc80ef 0x22fc03b84f50352 0xc0b5882b12a6 0x22b43b787a680ef)) (q (w 0x1f140a781450706 0x13cc605837d121a 0x1dc00187ef054e 0x5ac4158953117e) (w 0x6b203bc1c90006 0x231c30f81a981be 0x6b616c800310f2 0x6dc5ec8c9f17cd))))) (q (q (q (q (w 0x2112153c2d904f2 0xc3f782a7035a 0x5ac4158077101e 0x11ba03bc003117e) (w 0x34416585d714d2 0x1adc4b588e119fa 0x111445b817d0526 0x5ae45f81bd0bf2)) (q (w 0x6b643c88c71115 0x50409c84d30221 0x22b40d680d10596 0x20ac3e7823702b2) (w 0x1e9c0a287c50432 0xb8c0b581bd0bf2 0x20ac55d8301117e 0x5143e2890d0392))) (q (q (w 0xca419787a71426 0x26e2088c7ef065a 0x2434088838102aa 0xc7419681450f8a) (w 0x1dc19787a70fde 0x342c42241118006 0x75c4c2416b85a6 0x34fc3008c51108a)) (q (w 0x203c50c893d02d6 0xc74194882b0222 0x1fbc03b8301065a 0x283a03bc003117e) (w 0x6f427c41118006 0x14ba0d6c5f90596 0xadc34c81f9080e 0x296c31581ad04fe)))) (q (q (q (w 0x29da0ebc4f30bf2 0x23e451d846f0b6a 0x1c0c37d867f11c2 0x141c0bb839508c6) (w 0x3440eb856b147a 0x44427a84f3013a 0x17e43f7887908da 0x1e9c45f81c905c6)) (q (w 0x53c3e2844502b2 0xc456882b0176 0x2742f28a0e813b 0x2d2c04a409d8006) (w 0x1d4420d808315b2 0x127c25f84cd09ce 0x2b62088c5e912ca 0x4040388751084e))) (q (q (w 0x75e093812d020a 0x331408884f30c6a 0x1c742f481c9015a 0x11c40b0878711c2) (w 0x15c43204407888a 0x1d44047861700de 0x127c213843300fa 0x2fc48c8ad910f6)) (q (w 0x1c742f48111018a 0x446222847111c2 0x127c31889c108bd 0x75c14c8a4488bf) (w 0x1e9c08884f308be 0x101c5c4815900ae 0x1c1c49081610f0e 0x37c35c84710f8a)))))) (q (q (q (q (q (w 0x2742f482cd108a 0x22fc222837706da 0x19644568657119a 0x2760e480770006) (w 0x4461ab867106f1 0x1f1408881cb1089 0x2ec0ac814f0f4e 0xc32c88ad1056)) (q (w 0xcec67a88448223 0x1fbc4dc8b791592 0x43406641cb8f0e 0xbfc42582a10206) (w 0x72c30c835304f6 0x116c0a781610f8a 0x22b404e81110bd2 0x27603b80030cb2))) (q (q (w 0x20ac42280df0d99 0x196445682d905a6 0x2e5c422410d918e 0x22b2088c0d101be) (w 0x44446386590d9a 0x72e32b880f021a 0x72c41582a70b29 0x231c407810d0222)) (q (w 0xc32b87ef10f2 0x5643d3410d8c3e 0x43404e832f0223 0x22fc03b8659115a) (w 0xc37440778006 0x4360d389f6813b 0x145c2f28bd30c79 0x302445b849f0e0e)))) (q (q (q (w 0x9bc31c891911b2 0x72e05d844501be 0x72c42282d31031 0x327a0e5c0030fde) (w 0x6a442242a797b2 0x2334131837b054e 0xb6401988b70a66 0x187c0e589531056)) (q (w 0x27440787ef10f2 0x2332019c003118e 0x2934456409d8a6e 0x1dc01986590353) (w 0x14cc45b40338006 0x22dc5318c4e8397 0x1fbc29b8535119a 0xcbc3d38159115a))) (q (q (w 0xc03b8033063a 0x5ac65a87c480ef 0xcbc3d38301028a 0xc3f783291056) (w 0xc0198077101e 0x5ae0ac88ac80ef 0xcbc3d380770cb2 0x3122019c0030066)) (q (w 0x34cc1bf4077921a 0x25040c288de854f 0xdb65e28824830b 0x1bf21bdc35718b1) (w 0x29b45314407893e 0x21ac27e829288bf 0x13e638787070cfe 0x26ea0a1c0d10285))))) (q (q (q (q (w 0x109400e44fd873e 0x173c669815a803b 0xc019885c82b7 0xce1708b668007) (w 0x18b43a883b31625 0x18f228bc7ef0c2e 0x171c28b452d897e 0x16141f381f88a2f)) (q (w 0x185c30c81d50b0e 0x16562b185650b9e 0x26922ddc1630005 0x12fc0d68c47057a) (w 0xa4c13683090f3a 0x1184381867f1476 0x324c2b1849f0c5a 0x311a315c7e30aca))) (q (q (w 0x18f458986170766 0x18ae3f185630c56 0x25b462384250355 0x19fc14983090f3a) (w 0x127c30b84610e06 0x1ef4315863f0c76 0x207c63b817d029a 0x2d9c24480330b76)) (q (w 0xc1b184450be2 0x18fc28b863c8067 0x18f42628cde8357 0x2c5228bc5630a2e) (w 0x18fc2d384c10972 0x16ec456843b0a2e 0x6b2019c0030066 0x15940fc41ad9926)))) (q (q (q (w 0x12242dd88a28973 0x1e72019c033116e 0x145e19184c182ae 0x18ae00187e30b0e) (w 0x10fc19182530d25 0x57c0ab877d0f3a 0xc2dd862b0fc6 0xebc237462b8912)) (q (w 0xe541cc839702c6 0x1a3c4bc846308c2 0xa4c35b86bf11c2 0x187c222845b0176) (w 0x5f400188790a26 0x18b612989e4875f 0xc0431583af1055 0x18c60b188a28c57))) (q (q (w 0xcc31588b70912 0x17e461d40338006 0x18d632a81a88c57 0x1272019c0330c9e) (w 0x170e2e185bf0216 0x137a2c2c5851745 0x42c2e182ff06b6 0x1d4431f856503f2)) (q (w 0x5743d3896d0666 0x16fc001846d09c6 0x16142ee87ef0b8a 0x42e2de85c11602) (w 0x7e43e284d30b85 0x18fc3a88565029a 0x1fbc00184c512da 0xc241d7415d8bba)))))))) (q (q (q (q (q (q (q (w 0x42c456815d0f4e 0x16144a980031602 0x42e2de85c10bba 0xc0858c611089) (w 0xeba085c5dd12a6 0x17744a9810b0602 0xcc2ee88b70c6a 0x42e3e981f88067)) (q (w 0x122445185351149 0x169a0aec0330b76 0x2c6445b43338b12 0x16ba019c03302ba) (w 0x14241e2815d840a 0x145a1d7c74514b6 0x29ec18087490432 0x1f8c45383af0b9e))) (q (q (w 0x193c2ae848910d2 0x16ec45a89ed0bca 0x118438186910cfe 0xc5dd849f088a) (w 0x207a26fc0bb0066 0x169e244851782c6 0x142226fc00309be 0x173c58b8a5b02ba)) (q (w 0x179431f863b097e 0xccc3a8415d8aba 0x2d6c26684bf162e 0xcdc1918a5b0b9e) (w 0x1fbc2ae85e502ba 0x137c019800319be 0x185c25f86408067 0xcce0b188ac82bb)))) (q (q (q (w 0xca2e1c1a119fd 0x200a019c4df0c6a 0x203c26fc4890b76 0x27b43a440338066) (w 0x18e629c88a28c6b 0x14e4455463b9156 0x1a3e29b88a48ce3 0x2c42338c5bb0ce1)) (q (w 0x18c2349c5cf0c16 0x122400180330ce2 0x8ac134463189be 0x1d1a115c0990122) (w 0x186442c46719926 0x15ac649810a8d73 0x2afc452410b8c82 0xea41b289670c96))) (q (q (w 0x1bec47088f908de 0x1c2c31e456b888a 0x2d8424f83950036 0x11142b5846108c6) (w 0x21a418084f50006 0x37402c8b888d9b 0x177424486cc8dd3 0x2eb431e46cd8dd2)) (q (w 0x1bf62ee85c70bea 0x11c4247866d0e0d 0x9cc06a89190dee 0x1b3443488a7091f) (w 0xc0418486fd0912 0xc630861f088a 0x139427988a48cdb 0xe541f5801b1972))))) (q (q (q (q (w 0x25e4230846316c2 0x11bc1a286350d7e 0x1b6c383876306ce 0x111443488a71936) (w 0xc12184f50c3e 0x9cc06a8d128487 0x1ba433681570486 0x16ec69d80030912)) (q (w 0x16ec06b80330c62 0x3194363896681af 0x35e05d80d687d7 0x2d841ca801b09c9) (w 0x11142b5863588c6 0x1ba443484f50006 0x1114247456b9006 0x1a3a247c0030c3e))) (q (q (w 0x123c401856b09e6 0x90a2b5c869114e 0x1ba4247856b02ae 0xc45388690bea) (w 0x13cc31a42439006 0xfac07088a505de 0x9bc1a187e50942 0xc22282431072)) (q (w 0x229c434880309ea 0x2ec32885bb1156 0x35e019863101ae 0x3fa070c9c908e1) (w 0x18fa06bc0d70b76 0x90e191863d0d72 0x90a177c1bd1a3d 0x1c41fe43eb898a)))) (q (q (q (w 0x15a41cf84cd0866 0x15ae0bc828c8943 0x203c318c5391199 0x33a31ac0d70066) (w 0x4b4094866d8202 0xcdc51e8197041a 0x2b1c3b58268866f 0x10f419b86711982)) (q (w 0x57c3d38787098a 0xb9c6aa884502ae 0x22b43f7836308b6 0x20ac40780030b76) (w 0x18d445b84f30066 0x35c0018bc701ae 0x35c466880f157a 0x17e417740338066))) (q (q (w 0x2a424d845884d3 0x25ac4c0828e85df 0xd9c36c86db11f2 0x26fc17782fe866f) (w 0xb3c650449b84fe 0x1b362f68bae8d73 0x31fa0b4c5e902d1 0x5d45e546d980d6)) (q (w 0x13de2f684f68db7 0x30ca1c4c3890891 0xe1c1f244498896 0x1ba60b9896087cb) (w 0x305237bc2d91995 0x31ec67446fd85b2 0x1d2e5958ce68e17 0xfaa121c5e50485)))))) (q (q (q (q (q (w 0x31ec33b43eb8bca 0xe161c286e28cef 0x2eda1c3c3870dcd 0xddc60c46e3859e) (w 0x1b9e29f8c5a86ef 0x24da3b7cc7b155d 0xb645d447978ba6 0xebe2ef83ae8f5b)) (q (w 0x314a085c5e50215 0xe2461247c18b92 0x17a419a89548713 0xf1c66d85708f93) (w 0x2cac13d81f907ea 0x2bcc003820f033a 0x19042ec846b0a0a 0x17a426582a10ba6))) (q (q (w 0x141619a80c9053a 0x1b6a01ac6cd0069 0xc8c08546cd8bca 0x1b6e0ba87c08217) (w 0x18ea3e0c5f116e9 0xb443e082fb0ca2 0x13dc35086708c77 0x302c32887e30f7a)) (q (w 0x53431d84f305f6 0x35c2dd82d10006 0x122429b88aa8c77 0x10442fa82d116ea) (w 0x18ee06b863b0b76 0xc24481631071 0x15745e88a7a8f97 0x1fb667080028fb3)))) (q (q (q (w 0x2fe415948058f96 0x137c31d88049013 0x18ee3288b6689bf 0x18f431f86190971) (w 0xb5c3e543238646 0x7e42c58be28973 0x324c5f3827f0d32 0x1a845dc8c510312)) (q (w 0x1f2e3f181b7172e 0xb14230833b00f1 0x334c08585d7093e 0x3444e7815b03ce) (w 0xc222861f185e 0x334c0fc40798bea 0x42e08585cf0c32 0x15e43f1886900f1))) (q (q (w 0x1f2c45285331146 0x229c0a687bd1872 0x20e42608d3d0006 0x34aa03cc0030b76) (w 0x177427186510f56 0x56c03c851682b7 0x1e626f80030972 0x248469686370521)) (q (w 0x12e638787070cfe 0x3d203cc7ed00f1 0x27443e48a1519ca 0x256c6724637972e) (w 0x1f24469872900c6 0xf1c2854805866a 0x32444ad818f0c66 0x1ef40a3879c8c67))))) (q (q (q (q (w 0x14cc20887cb19d6 0x30e469e86331146 0x116c2dd88391a86 0xc16e815b0bba) (w 0xf2a03cc4df00f2 0x1fb403c4147876a 0x1e44568a4d00f3 0x1f1421a8cde82b7)) (q (w 0x56c0018655029a 0x17e45cf43b580f2 0x1a43364411836e 0x83c10a81dd0252) (w 0x1b6c3c181ad0412 0x6dc20885cf0bae 0x184c25b4411898a 0x1d9c2318649072e))) (q (q (w 0xd9438389c71242 0xd9622288d91232 0x11bc134826d0971 0x1d8429583a90b1a) (w 0xe5e0db85f9088a 0x175c3c1856f0359 0x135c3a883970b9e 0x35406e841109a6)) (q (w 0x21e422d836501a2 0x56c27188c70fde 0x21141da88cd0066 0x5343e2861f18c2) (w 0xc243d383070602 0x6b603c882b0006 0xf943b1839910d5 0x163419d83ff0c96)))) (q (q (q (w 0x175c2bb82690596 0x3741d4876109c2 0x236423780d101aa 0x6dc2fc8513088a) (w 0xed401981ad09f2 0x5343e28c61108a 0x35603c882b0006 0x33041348281071d)) (q (w 0x2fcc3178c3d0776 0x21143e280d5116e 0xcc3f78c61029a 0xed403c882b0006) (w 0x171c2e982ca81ab 0xe5e2698cdc835b 0x50409e808919e1 0x6b43c18569072e))) (q (q (w 0x131408581af06ba 0x1fbc18083090f4e 0x16d4353828e8217 0x326c3b189ef118a) (w 0x123c06880dd0216 0x138c43c8445185e 0x15e44638533116e 0x1f1430f8c61108a)) (q (w 0x233403c8003029a 0x56c06a88bf00f2 0x1e41da882b0066 0xc24183836481ab) (w 0x9a4068847309f2 0x1d8429583a912d2 0x187c6308845036e 0x14cc45f8879088a))))))) (q (q (q (q (q (q (w 0x1e446688c70006 0x17142f288b7178e 0xed406a85bd0b82 0xcc415815b09c6) (w 0xf9206ac0790006 0x18c2085c57b0af2 0x56e03c880f076a 0x6dc5f3863719bd)) (q (w 0x56c1678533117e 0xc3f7845b08da 0x35442282790bd2 0x13d403c83b5119a) (w 0x7e430c849a82b7 0x9a460589af1926 0x9a613c85e909e6 0xc1e6498a9513e5))) (q (q (w 0x13cc13484f71981 0x5343e28537117e 0x187c23686e3101e 0x35400187ef08b6) (w 0x22dc1da88cd108a 0x1e63f6807902b6 0xa4206ac10f05fd 0x58c663410f82f6)) (q (w 0x2b4168815b92e6 0x35e06b800300f2 0x6fe1dd81bf1419 0x34aa134c6391005) (w 0xc06b85bb19c2 0x35c2dd88ac81af 0xbfe4318aec81af 0x38607180e11855)))) (q (q (q (w 0x22da184c42b09d5 0xbfa1b2c4df0c6a 0x1e0a17fc335098a 0x17a45f2812d145e) (w 0xbfc32a8335098a 0x35c03c80ad05ff 0x137c03c8cc506ca 0xe6606c8aa886cb)) (q (w 0xe5c0448cc10281 0xb941cc87c51926 0x6642b482a10ea2 0x2bb431f85d30c16) (w 0xd8c19a8963184e 0xfac001882b03ce 0x111466280bb098a 0x1fbc06b8079015a))) (q (q (w 0x2261b285e509be 0x12840eb81130ea1 0x7e4211815f0f0e 0x414080810310f6) (w 0xcd426287ef024e 0x6540cc814d0f8a 0x2b4662833515c6 0x21741b285e500f2)) (q (w 0x137c06b80890cb2 0x16ec63b40338066 0x180a044c48900f2 0x30e45ba8999066a) (w 0x28ca06bc2dd015a 0x44e056884312e6 0x1e405682dd02b5 0x56e01980890006))))) (q (q (q (q (w 0x20f40c785331075 0x266419a8805053a 0x116c06b811302b6 0x22416e8079015a) (w 0x12240018ce10066 0x1e405d882a8113 0x338442240d78112 0x2240198003059e)) (q (w 0x25cc422403381ae 0x1e40568cc519c2 0x35c00180330112 0x90411f86b08007) (w 0x1e61a1864a8067 0x192a044c9af0e95 0x175c2bb82cb0676 0xea4068852f09c2))) (q (q (w 0x238447c846f08e2 0x146423740d78bf2 0x2262f480888227 0x56e2e785c10c79) (w 0x220a0ebc2351879 0x906456823f890e 0x1224172c483111d 0xc0b1824106cb)) (q (w 0xed624c880e8483 0x59a1f2c9690a5d 0x59e36782930306 0x42a0c1c5391041) (w 0xfae238892b089a 0x223c208c4891105 0x193c2ae83ae8847 0x121c211442b89e6)))) (q (q (q (w 0x123e24188ac886b 0xc44784b782c6 0x194c16a8b668973 0x15226fc835109a) (w 0x7041dd80ed00c2 0x252c24384de80ab 0x2d9a26fc2410006 0x161c2d645198ca6)) (q (w 0xdfc30c89b88adf 0xd5c265832f0c7a 0x5840ac87c50f4e 0xc447894b029e) (w 0x13940188aa48b77 0x13cc26583a11336 0x1e9c19784990ba7 0x223c2dd865702b2))) (q (q (w 0x90442e880f0006 0xb92120c4df108a 0x123c44745bb8006 0x21ba305c0030c07) (w 0x182a318c37f049e 0x1c4a120c4df0482 0x2c008878d0996 0x9441bf44df802a)) (q (w 0xb1a191c32f0646 0x1fe20b9c17302e2 0x21cc04a460b82c6 0x4e420d8103023a) (w 0x1de45e6808309ce 0x132c26f84cd097e 0x19c226fc003093e 0x4b2319c5f902e6)))))) (q (q (q (q (q (w 0x242063c06d018e 0x4be082812f186e 0x135c31ac0830281 0xdf46a283828c6f) (w 0xc37f88828c73 0xb5c65e8c8a8cdb 0x2172338c1b70a26 0x1b6e24386a782c6)) (q (w 0x24bc23746e38cda 0x1e0e11481f88dff 0x1b8c3c6c4871159 0x19443d5466d8cda) (w 0x1b8e001894b05ca 0x1b8c42284851069 0x19b612080030cda 0x3142371c6530f55))) (q (q (w 0xb0c660827f127a 0x17e416983570f16 0x22b45ed87ef036e 0x120c001894b0dc6) (w 0xc4a586e3111e 0x146616f85188dc7 0x252c33686e3108a 0x24ca120c2410006)) (q (w 0xcec2bb84e10d32 0x35c2d988dd0c8a 0x35e47c88e10bf2 0x19b61c9838f0ec1) (w 0xaec6498189167d 0x1b8e07680e70cda 0x7e20ebc1d718b9 0x1b4097478b8416)))) (q (q (q (w 0x112c3098490825f 0xdee1bd86e88923 0x1a7a309c271051d 0x170c49546e9889a) (w 0x238447c83e11676 0x40c5ef85708b87 0x95c12581f91616 0x149606085248f97)) (q (w 0x1fb642e84851099 0x1f2c2798cc31419 0x9942f881dd0496 0x1cb4125c1b903ba) (w 0xc040bb80c70a4a 0x132c3f1828f0522 0x1ef43be879d12d6 0x5340ab86c5115a))) (q (q (w 0xc4a58b8d02c6 0x37c07d805704de 0x149412587168f97 0xa441808177018e) (w 0x92e26587d5051e 0x2cec238834b0dd1 0xaa43ca88e1085e 0x1f2c44146e981be)) (q (w 0x57c0b1800306ca 0x238c5c647cb8482 0x90406f87cb0d16 0x170e06f85c28f97) (w 0x53c3ba824b0f69 0x3ec02b8a4902c2 0x21442e1868b0d6e 0x1f2c42e884d0fda))))) (q (q (q (q (w 0x9bc001894b01be 0x1b2c584424b8482 0xb9416f8b668f97 0x1fb6001894b0cb2) (w 0x102411c8c8d027d 0x1bcc35a44098816 0x8640fe82450a7a 0x15dc2c6859b0526)) (q (w 0x13d435b874102ee 0x15c42e181dd09c2 0x4c0ae83bb0a9e 0x106c32b88cd0812) (w 0x23c04b82a700e2 0x6e41c5807d121a 0x31c292826110f6 0x1e1c3e2832f0996))) (q (q (w 0x5640b0814f0f4e 0x37c28980fb00ae 0x1fbc1b181c91296 0x1fb44568003111e) (w 0x7f42e1868a83fb 0xc4a5824b0a32 0x145c40a41fd8482 0x20ac40d8519090a)) (q (w 0x7f6001894b03fa 0x18ea122c4b910b9 0xc11f424b9296 0xb84122824b02c6) (w 0xc0fe82410552 0x1442125c003122a 0x1e541a48471089a 0x9bc15881a50552)))) (q (q (q (w 0x238c4708c55054f 0x37c346868b12d6 0xfac1f042e1918e 0xa4435b88e111f2) (w 0x195c45b88cd02fa 0x1f141978a650ba6 0x5640a787870f4e 0x3ec45a816100b6)) (q (w 0xb8c2dd88ad05c2 0xc3f7888f101e 0x9bc0fe80df0552 0xa9a170c24b0482) (w 0x341450642a795de 0xac419d81a106fe 0xfae13780df18aa 0x1b2c4e387691255))) (q (q (w 0x2df42bb83eb0d92 0x2bac35b8b29110a 0x1de43cc832f0b86 0x53c24387db0f72) (w 0xc07d805d02b2 0xfae329826f01be 0x238447c82a7085d 0x1a34345896b11c6)) (q (w 0x27fc21a80df07d6 0xb8412081fd0006 0x7f600189110496 0x1d82125c06b1a5d) (w 0xa9e2e785d11846 0xed2170c163105d 0x1d441538585182e 0x174430b846b07e6))))))))) (q (q (q (q (q (q (q (q (w 0xcbc265815b0c7a 0x211444787a70bf2 0x2cc05680031296 0x22b2153c24503fa) (w 0x21411c43b59286 0x1d440de858b049e 0x174c5f2815d1616 0x4b4038806f193e)) (q (w 0x132c1da81610f0e 0x223c3d388ad065e 0x195c4a588450fde 0x2cc12282a70cb2) (w 0x20ac0fe80ad0006 0x57601e83e0810b 0x1b2c4e3876917e9 0x217411ccb8d0d92))) (q (q (w 0x916042882b01be 0x238459d815d0dd1 0x1da44c5415d81be 0x37c62a88f10d96) (w 0x21ec06382b4854f 0x42a1dac69f006e 0x11ac017887b006e 0x16cc22187690c8a)) (q (w 0xac44fc8c090d96 0x1f14292812d076a 0x37c153834b069a 0x22b413782a90f2a) (w 0x252c28981c90906 0x223c265832f119a 0x196431c43b58006 0x93c64743eb865e)))) (q (q (q (w 0x1f140b0878706f2 0xcbc153833b069a 0x223c26583eb115a 0xb8c001894b0fde) (w 0xaa405687a7076a 0x2dc0598085048a 0x6aa042c1fd015e 0x1e9c19784cb123e)) (q (w 0x21432b894b111e 0x9140fe80030166 0x6ae24380859056 0x91604280030869) (w 0x18c40ea82350485 0x194c2ee815b17de 0x149c486415b865e 0x315c506424386d6))) (q (q (w 0xdfc26f8a430e02 0x1ee41d980830486 0x139c0a78bcd0836 0x56c24f84cd097e) (w 0x170c38e81610ef2 0x1464329832f0c12 0x2b41228239109a 0x37c04285f10bba)) (q (w 0x1e643ed82410552 0x7f405980030356 0x16542968bcc82b7 0x1de41338d53003a) (w 0x213448f832f02c2 0x56c32784230472 0x177400181ab0f32 0x37c0fe80b3010a))))) (q (q (q (q (w 0xc487415b8482 0x5a042c15b010a 0x37c37741098212 0xecc213841882b7) (w 0xa404841ab8106 0x112c238402f805e 0x9062268c3483fb 0x90e1a581a31379)) (q (w 0x2b12122c07d0121 0x1ac42c140e581ca 0xed664f8746854f 0x18fc30c856500ed) (w 0x17945b540778c7a 0xfce137854a87d7 0x1da204c535116d 0xb0a03bc5e70996))) (q (q (w 0x1d42205c5cb0bb2 0xb7c60e441990e2 0x10d616a8b748847 0xe42221c5f50d81) (w 0x17d421a43e787ce 0x12e61288aba886b 0x1e8203bc32f00ed 0x53c3d744bf82b2)) (q (w 0x23c40f9898a89bf 0x8a0f9c34d01c6 0x7e2011c0950422 0x2b460b421184a6) (w 0x145e0ac87a484a7 0x2de2296c1c117cd 0xec1c3457184fe 0x13822c1c46f08e2)))) (q (q (q (w 0x109c69745958382 0x16ee1d083ca8b37 0x238459d851d08e9 0x5bc0ba899a8a3b) (w 0x176412982908ba7 0xeb423a425384da 0x113461045d981ba 0x18e613083788c63)) (q (w 0x6dc16785f918bd 0x193c32b885c8c77 0x8e606f82388c7b 0x196645b8535101d) (w 0x37c0f68b9116bd 0x1a7e240889883db 0x208a35ac2d51395 0x68c3d146c19066))) (q (q (w 0x22bc32d88ce8347 0x1bbe1f6855a8dd3 0x70a380c5bf1929 0x1d06295852900a6) (w 0x17362e385cd14e1 0x2acc18cc31914c5 0x23423d1ca8b122e 0x280a3d7c0031526)) (q (w 0x2b5205ec0bd173a 0x118431081170aaa 0x111425284910c4a 0x9cc64d41178c1a) (w 0x5343b644918b72 0x14c165476d82be 0x1594196863e80a7 0x206c001881c8fdb)))))) (q (q (q (q (q (w 0x20662de8c6a900b 0x223a40dc489113d 0x14dc443481f8912 0xd94001881a9067) (w 0xc5e6436588fa 0x97c04c48499606 0xcb44864859887e 0x186418e8baa90c7)) (q (w 0x15ae188856a90df 0xe960cc8a850749 0x21c641b80031069 0x18aa43ac65d1369) (w 0x79c0de8747046a 0xd9e18583668e8f 0x3d2445ca2706f9 0x14cc443489b813e))) (q (q (w 0x22ee16b8b3e9167 0x1d2a014c0291359 0x20023a5c2d90e0a 0x5d429748c3963e) (w 0x1f7c2fb83b702e2 0x33619380cc918b 0x1b5a475c2631a4d 0x15741f546d78a6e)) (q (w 0x17942ae850e87d7 0x1c42287c17502de 0x5bc3a648f18a66 0x7a4284857302ea) (w 0x18720f4c17502de 0xd2457d474d87be 0x24261a586e6920f 0x21ea0f4c5df03d1)))) (q (q (q (w 0x243e008800b002a 0x1f6c00184810e4d 0x7b4394492f9336 0x2c00a892e8e53) (w 0x7a40ba816f0022 0x17c41f281d483d3 0x7a438885330fce 0x2c00a8591121e)) (q (w 0x7bc0ba81710022 0x7a652b8b8682eb 0x21ec0ba84890fc5 0x5d600880150016) (w 0x153c36e8d310c45 0x3c41ab82ca83df 0x17cc43d43e58bf6 0x11f40b18c468be7))) (q (q (w 0x5d41eb83dd07c6 0x2c405c86728fcf 0x14a4119858c921f 0xe4c2c8892f8a5e) (w 0x17cc0ba83dd071e 0x1d442ef88f09267 0x5d41eb83dd07c6 0x26aa49bc9330e56)) (q (w 0x164447884230ca6 0x1f9c561838d0726 0x24dc499872b0be6 0xf5c1f183dd0ea2) (w 0x24cc39586d702ea 0x17ce37b8c908847 0xdfa36bc5df1355 0x301237bc90d0cc6))))) (q (q (q (q (w 0x1f9e20183110302 0x14cc39585f1125d 0x121c42486d70e22 0xe3c1c683930b22) (w 0xf5c1ee83e30846 0x64235442382ea 0x662f7849f095e 0x2cd2211c42310f5)) (q (w 0x16cc23948f18be2 0x66c01383ca9267 0x26ac283820f07e2 0x24ee2bd8924926f) (w 0x9124a1c0af0009 0x7a446f494780c2 0xc4c05e41e9888a 0x2260448666817b))) (q (q (w 0x3072376c1a70dd9 0x17d416a894b8cba 0x256e1278a26929f 0x23843ae89330c41) (w 0x32ca499c6b70cfe 0x2cd24afca09197e 0x24341bc45238a46 0x35630d80d492c3)) (q (w 0x258e04f80a30245 0x259605983130525 0x2f724b6c3050345 0x16e452c49738bbe) (w 0x159c691497f8b6a 0xee41d8800c9313 0xf6c53584748763 0x346a1dcc0df11c2)))) (q (q (q (w 0x8d40fc498b8af6 0x116c24088049333 0x18aa402c911105a 0x11de23b874712d2) (w 0x16bc2d682131331 0xfd4014462b85e6 0xa60c885090a1a 0x23e43aa8cd11041)) (q (w 0x183438f871d11ca 0x239c2734191900a 0x289c1bf48e78952 0x26b617782fc9333) (w 0x60a0d1c2750345 0x18344e3876719a2 0x3c435a4183900a 0x28243d842758bea))) (q (q (w 0x26be3e6878f029e 0x289a0fbc1f711a9 0x28244dac91704a2 0x1f344da89ae9377) (w 0x1e3c0a787b10cba 0xc0458749af9056 0x5843ad87710c4a 0x24643f28ca30676)) (q (w 0x20744d78d5d01be 0x197448884810952 0x1f9641588050c1a 0x207406f818311b1) (w 0x60e41589110902 0x201430688ed0d81 0x35740c187f48d83 0x1f94414882b05be))))))) (q (q (q (q (q (q (w 0x188406f8d108307 0x244424084a9103a 0x201430688170dce 0xd243f288291056) (w 0x248408b46e78696 0x328c383899f0eb6 0x207406f891911b2 0x209425189110902)) (q (w 0xd2c1a4882b100a 0x139c2548910822f 0x107449287670e42 0x128e41588050af6) (w 0x128c1b181170dcd 0x7da08bc7e51052 0x1b9e40e84a381be 0x1d6c36087551041))) (q (q (w 0x183437d897911f2 0x120437346c1900a 0x45e4158805022e 0x1b042308ca30ecd) (w 0x12a440e844511aa 0x20ac40289110902 0x2de2360c7e51052 0xb141da827f0656)) (q (w 0x21cc34987d28657 0x328c563876706ea 0x3b407389190e66 0x204c2fa832b01a2) (w 0x106c360833b022e 0x5843b88a6509ce 0x24443c784a90322 0x20740a787b1100a)))) (q (q (q (w 0x60c3f288290902 0x118208bc82b0f9a 0x1d8c3b389211946 0x111408b88231826) (w 0x244424084a9103a 0x20ac40287e51052 0x2d9a07fc82b01fe 0x256c3fe41178bbe)) (q (w 0xbbc496418394a2 0xcae21886288323 0xdd61288abb08bd 0x11e2218c55f10f9) (w 0x4f222fc0f10bf6 0x1b941ce462981e2 0xdd632b83748d27 0x8e12780810045))) (q (q (w 0xe8422880c108d5 0xc341a7446b8bd6 0x2494112861512a2 0x1aa436a860d0c92) (w 0x18565138126861b 0x93c4398a271439 0x1b0611a858c8c93 0x1adc36ac8f91249)) (q (w 0x1b9e05b89428dcb 0x27c01280430e25 0xbcc10387828e43 0xb3c60089b68e67) (w 0x251a3b8c18d036e 0xd4c43647838866 0x22c09c478f90e6 0x22e13f81030596))))) (q (q (q (q (w 0x1ec62fc83bb11e5 0x14241098a3f11a1 0x1f362f684f3032a 0xa8415c86c10a55) (w 0x1f4e13c85f90936 0x9e415082bd0ce9 0x1f3c11a82ca8ceb 0x1f4a3f2c5f9037a)) (q (w 0x103c17980171572 0x13cc2fc87570596 0x11442e885ed04f2 0x115c05280a108aa) (w 0xbcc15c82a08fa7 0x161400b42b984f2 0x143428483f50ae6 0x2a8419082970b0b))) (q (q (w 0x17b427985f90936 0x115422885d103d6 0x14aa14bc457014a 0x28414b82b90fa6) (w 0xa5e2f684f30bf2 0x103c4b48ab9002d 0x176c30d87570a56 0x17e42798279052e)) (q (w 0x161215cc1f10bda 0x19d404f8aa10532 0xbd430d82f90572 0xa5c2ed82fd0c32) (w 0x9e427985f903d6 0xefc49742978bda 0xa9405085db0e9a 0x143428482130ac2)))) (q (q (q (w 0x6f40fc81951816 0x17b413c84f30bf2 0x1b0215cc297002a 0x7e414c85090ac2) (w 0x27c3f282cb058e 0xa5c00a85ed04f2 0xae42958757081e 0xa9214cc5f909e6)) (q (w 0x17b40ca85090426 0x13f430b801685eb 0xf641df89aa85f3 0x2942ed82f90c3a) (w 0xbd40fc8cd50fca 0x1d5c295840f0532 0x17e400a82970572 0xa5e2f6827909e6))) (q (q (w 0x1faa14cc4f30f61 0xae60b7817507d6 0x1f3438d8c9f0a59 0xb3427b829715d2) (w 0x1fca17ac4f304f2 0x13dc1c742b98572 0x14ac29481710382 0x5c614b84f30bf2)) (q (w 0x141c2ce82fb10f5 0xe3c1ee838d125e 0x17b427985f90532 0x13cc27b8171052e) (w 0x167417d87ee852f 0x5bc0ba87eb0a12 0x17b42798171052e 0x5c62f68b6482df)))))) (q (q (q (q (q (w 0x1faa14bc4230e45 0x134c09d429982ea 0xf7c2c642f9820a 0x131c32043218c3a) (w 0x1c140ca8a2888ab 0xa5a22bc5ed193e 0x2f224dc0bf018a 0xc44f44c7888a)) (q (w 0x32645b6452d911e 0x17c402383bb073e 0x9fc384458589e6 0x80e17582028b3b) (w 0xbae1ea83d909b9 0x664150827d0845 0x1b3230dc29d0bda 0x3294158417582ea))) (q (q (w 0xb4c5a7461d855e 0x235411289248ceb 0x1b364b78462844b 0xa62391c103027d) (w 0x177428c450f8a1e 0x1d3647582988a33 0x13f23abc5ef12ad 0x32c1d244fd8bca)) (q (w 0x1f3616f897c874b 0x21ba35ac5f50d69 0x179c22a47d386a6 0x115e1aa845688ab) (w 0x1da2d8c6570b61 0x1ccc31540778cae 0x18a61ab86288bcf 0xa9a101c53f0405)))) (q (q (q (w 0x31ec4d142a78a82 0x18ae33087a28a83 0xc8a2f2c5e50fb1 0x2bbc18643238cae) (w 0x1e8e3308a86861b 0x20fa3ecca7311a9 0xdb62a2854306da 0xa5a2a1c0bb1059)) (q (w 0x32a22a2c2810c5e 0x2a1a3f2cc9f05a6 0x10c23f5c57704ce 0x25fc05e4431873e) (w 0x12ec26984ea8feb 0x23e408989248ffb 0x994125411391c2 0x1704167870a8497))) (q (q (w 0x204e2fc8761164a 0x219240bc00d052d 0x267c238481d8cba 0x20864f7876501f2) (w 0x1ce039856707f9 0x159e26283350259 0x208e1668c9f0585 0x1432412c3131205)) (q (w 0x1c43c148298746 0x289c03781288f07 0x276a41fc359121a 0x37c477486d85aa) (w 0x21f606f847090df 0x23ae02d80b901f5 0x237a477c4411661 0x34da479c6b713ba))))) (q (q (q (q (w 0x2a24147490384c2 0x1f1a488c26f055e 0xb5c654492d8d6a 0x2450b80f70dc6) (w 0x34406c892c81ef 0x241ec84588dc7 0xf662ea8b2f0dae 0x116613c82cf0fad)) (q (w 0x127608284bb0939 0x24aa3ebc1610f11 0x25dc50c45218a42 0x1eaa496c2d903c2) (w 0xcec31c49438cba 0x5844b38a270f12 0x271c25587670f52 0x19d437188d91232))) (q (q (w 0x22bc2fa82d70fe6 0x18c30046758912 0x9fc014871b036a 0x228433a85d70502) (w 0x177c2f988910a86 0x14cc45c84870902 0x233c2fa82d70fe6 0x9fc49e8d288053)) (q (w 0x1f5a2f9c2d70bae 0x32a41a8860100d6 0xa446081b70be6 0xb5c24488af0fe6) (w 0x12ac4ed87a88053 0x122445787f31232 0x1b8c2f088910a86 0x250c2e284811142)))) (q (q (q (w 0xa432e85f5103a 0x333c3d4402985ae 0x19d603788588c03 0x6a43d4c48911a1) (w 0x22e44a78a548353 0x204429b8535119e 0x1f5e0d487a9115e 0x255e3d48163115d)) (q (w 0x22e24adca4f1455 0xbec17a865d14ba 0xbc68a86b485eb 0xf5420b87c71356) (w 0x2a6c2c68b45029e 0xb542fa87a9115e 0x24a017c1a90bbe 0x2e6c0fc83f1046e))) (q (q (w 0x19c0cb8b6d1356 0x1c6c43983a31052 0x1ec4017828104fe 0x1e242ef8b7d09e6) (w 0x164429c81611172 0xbd43d488af0fe6 0x255c42f87d71182 0xbe0d48811108e)) (q (w 0x236427c830114cd 0x182445c85c50dc6 0xbc467865d1296 0xb5417a882d0a86) (w 0x1f5c460895710be 0x6a43f988470bea 0x295c594402f9022 0x150c06f826f11b2)))))))) (q (q (q (q (q (q (w 0xbc32e8865105a 0x204429a88c10be2 0x338442f41978352 0x65e017819705eb) (w 0x23ca27ccc650a75 0xee42b0859f121a 0x17c45be84f3075e 0x1f1c0cb88b90fe6)) (q (w 0x20b43d488af09a2 0xebe0d4865d005e 0x20441d7810d1181 0xbc17a802f105a) (w 0x26443c4410d919e 0x69c07087c702c2 0x197416d81171182 0x22e40868ce110be))) (q (q (w 0x11143f988cf032e 0x1ea445788110352 0x8dc04b410d805e 0x25a41e083c3045a) (w 0x16d460481a1141a 0x271c3c487670c8a 0x164406f88d902c2 0x11140d48b7d0aee)) (q (w 0x22e446087a9115e 0xbc08685390a6e 0x133c30a402f9022 0x4361ea83df0b16) (w 0x65e3d48a55115d 0x5843c4806b1835 0x37c5fc82b10342 0xb7c014884704de)))) (q (q (q (w 0x6a43d488af032e 0x2b941c14197805e 0x98c3d488af02b2 0x201401782dd0cba) (w 0x180217ac1a9032e 0x108c3a580bf015a 0x14cc46089870366 0x7840f188b9031a)) (q (w 0x1e2403582610dfa 0xbd446780df02c2 0x22bc3f98029108e 0x201416e89450f52) (w 0xa601781970352 0x65e3d488af14aa 0x48a0d4c3f90129 0x41e0468873020e))) (q (q (w 0x15d217ac2790f6d 0x24ba10ac21507f6 0x8421d7c46f0752 0x29c2ed421184be) (w 0x6245dc40a785de 0x3fc2d3881485df 0xf06101862481ff 0x1bc33c43f993aa)) (q (w 0x139c1f4862087f7 0x195c62444cf895a 0x99c21f8a968a77 0x3fe07f882a8a87) (w 0x3565bc827b01a9 0x19741be83190701 0xdd40fa8a628633 0xdd613183290bd2))))) (q (q (q (q (w 0xc9413187ad13c1 0x167e38280fe8aeb 0xa722d3c32901fd 0xd644868705032a) (w 0x87610e82468bd3 0x2d020b8c4f302e1 0x46e040813f0236 0x180651386491911)) (q (w 0x214a30ac4bd0d85 0x164c337467982c6 0x12a42308a1f1242 0x96c48687228b27) (w 0x75c5f346c390e6 0x9dc0d141d7836e 0x2b46218a328347 0xc0cb84a91232))) (q (q (w 0x1b8e455889d111a 0x34406c86b50f85 0x21d444e86e30dfb 0x1224240848706f6) (w 0x9e42fa85e305b6 0x15dc2ba893e8dc7 0x1d9c523864d1006 0x236438789c70d96)) (q (w 0x22bc44180e30c1a 0x38e44988a50f7a 0x15d645081971121 0x1d944cf815b11b1) (w 0x53c46a87bb0f72 0xe0a071c0e30aea 0x38a194c32906ea 0x243419d85e316ce)))) (q (q (q (w 0x19741948a8b0632 0x53c3d940e385b6 0x243407188390653 0xb6c32e8a8b0632) (w 0x38e2448481090e 0x2cac63d84870199 0xb6c07180150016 0x28cc48c40cd8bc6)) (q (w 0xc0cb84a901be 0x1894112820281c7 0x1d6c3b381f70c42 0x1834101c9191946) (w 0x65c25480e3022a 0x22ac44e80df0006 0x38e1b184890902 0x38c18cc4871119))) (q (q (w 0x3fc37180cd1086 0x38e06f8910819b 0x38c42181830a2d 0x1c0c33f86cb0532) (w 0xc0cb84a908c2 0x2ec44e84451156 0x307c4214375911a 0x5843c2837505aa)) (q (w 0x2ec00181970952 0x1204243889d111a 0x12a423043759156 0xd5c2b887848a2f) (w 0x24643e181610dfa 0xa64240889d029e 0x2ec25484ff0602 0x120460f889c8ae3)))))) (q (q (q (q (q (w 0x2ec25485711086 0x233c45586070632 0x33424483750ca6 0x15c6240889c86eb) (w 0x263c3e6822f0f15 0xe0c17985e70792 0xb7c131874d0702 0x183447d43c98cba)) (q (w 0xcbc00189828dc7 0x153c4ec86e30aea 0xcec0fc82350b52 0x284211ac30105e6) (w 0xcb42ba860d11ce 0x179c20d843f046a 0x121c1c083830602 0x284211ac4810cba))) (q (q (w 0x315436489c711b2 0xd4c4ec815b0652 0x1f720adc33b06a2 0x15d450882f38176) (w 0x56c1be8301063a 0x121c11a8a6304ce 0xdea0adc4810cba 0x19fc07187d10bea)) (q (w 0x65c60387030d96 0x1f6c3ef80bb0006 0x1974243848102b6 0x2ec2548c1e81c7) (w 0x10fc60185ac82b7 0x56c0b0877315f2 0x2ec60386fb11f2 0x28843778464846b)))) (q (q (q (w 0xac436288e31242 0x1aac35888770e72 0x13cc44b81a7189a 0x5ec2ef860d13d2) (w 0x15ac1828177187e 0x2ec5c589411652 0xf2440088990952 0x10fc39f431d84de)) (q (w 0x11843bd85b304ce 0x19fc4bc875d02c2 0x8d433e831d0d7e 0x1e5432e83630952) (w 0x1dea11ac0bb05aa 0x2f0c0b087bb15d6 0x30fc4a086b711c6 0xc7600187df0b62))) (q (q (w 0xc18e832f13a5 0xf2411a857510e2 0x69c443423585aa 0xc7606f8b3b0b86) (w 0x133c2b5854b0eed 0x1d4c35b871d0c46 0x18340fb8349063a 0xcbc51385750432)) (q (w 0x222418081590f32 0x220406f826f0fb6 0xcec5878a10863b 0x2ce2194c0df03ee) (w 0xca42ba80850b62 0x22043ed8287063a 0x197411a87ff106a 0x121c07182d50792))))) (w 0x71c0cd06ea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,527425932573040667241065750621),(14,1153054011261837488),(17,515044718680813029445344657553),(20,1135013217291657301),(21,990895282651873413),(23,1134999473396310101),(25,15089945617330784911409),(26,1153060607123431581),(31,125730867955240634914242567),(35,1108012517093875847),(41,74356280566225577106915463),(42,1040432129908023431),(57,72845898136035275568423069),(59,76473450380641657678979229),(60,210014103412791),(66,139103724535895),(67,6862963503626974257287),(68,42706317697550471646345480833531658388),(69,4989982851225372839188888946917520),(78,136355548815401),(83,5071211541165059901782640270147739),(85,56826302738945650591973523),(94,4612068869479248314397),(99,8117526762517462917253),(102,136902150586420),(106,4442325605485793215859007794962577),(107,1860113651979305047),(112,391858251249270815),(113,1121513967912353889),(114,11437373169107428777991),(119,74357129229057803179778183),(123,41376907135316090328843698297090654341),(127,1474612),(131,3914970572460488664978919668195465),(132,75566055071188231870718099),(133,4169464099250867585028),(134,343044341228471325194626584727779162669204),(135,11363433067675876753413),(136,16644276321),(137,1860055372493676626),(139,1153058409308528824),(141,4888610422728648514998616997470353),(151,557121078272726585324201902213),(161,8191210140077751648279),(163,936862535100989575),(168,86871888756833),(173,4612122915425703354421),(174,15237470019878528548868),(179,51177428023221085793878941840464576518),(180,9335178533710127866013),(181,16644833309),(182,131957302001805),(183,127008962437301),(184,1085494519158710445),(185,1107986675685154966),(186,16980418723),(193,77378373727311666691154065),(194,762659319474357768217977749508),(200,343045504566643914208291560309722291871899),(201,828761848849604741),(203,138546787311701),(205,810742502202318980),(206,1026915284316102788),(207,1026919682631049348),(209,262463237633895815541051154436),(212,8154397742013869072526),(213,8781690632659352674449),(214,1130507972356915350),(223,1121523316177625223),(225,819750800968704134),(226,1035923583082487942),(227,1035927981531652230),(229,136354743591015),(234,1121527164602957921),(235,72544072604065286315196585),(242,307041168638461097597651427356),(244,3210116313280722427957),(246,56630687834167),(247,7707939643711728517205433074557050),(249,5838921759),(250,73752887558569537844977832),(251,562997786338320406),(252,102266259734690),(254,188022595969046),(256,11363685274753373192237),(257,20771662115918220519235048794361135126),(264,1085469776657268881),(266,138554371768461),(270,945820043847977745531525234704),(272,1720442132025958439),(274,25636610095),(277,594274090083926928477748560008),(284,47833118335029),(287,136904230830164),(288,188022327271443),(289,1396146124611772457),(290,7674561686727914750087),(291,277330607695589446404865884176),(293,8892267506061293117585),(297,93095737710021233449803812),(308,1026943871617998944),(314,9187446928742395822239),(322,837769598330101906),(325,37782695435645196773670965),(331,131951194325124),(332,1966243),(334,846777897163456660),(339,33854018585804027250196524),(342,563000536660975669),(346,16644178017),(348,127008962273404),(352,855785096552431766),(356,9076653869361651949718),(368,105565330874422),(370,16644841556),(373,123160269340877),(374,169876023050248),(375,828757450534731909),(377,563003285440004149),(378,7932928714644005372054),(379,136902083346496),(380,8302021208909404094606),(381,140754199961781),(382,9076897086833086128283),(383,76472970819332340091953300),(387,549700692145365843257385468049),(388,9445746397716005118097),(390,7748189980808468422731089551212574),(395,30226355566147163803279364),(396,136905304703060),(400,9298289548613519884462),(401,626471413245720453040263413917),(405,1153054011127603376),(409,16644833345),(411,2398355985748044677140),(412,5111771392894879038909064716451988),(414,14905446628856175190060),(415,1819512527936544812),(416,16644833424),(419,210015110045727),(431,1842008532686258180),(432,616563055420211393316076634262),(434,2072801),(435,11806479192865823432752),(436,9335174030108284944436),(438,1878101112252096594),(442,136905305366640),(443,636375536251859229494211821730),(450,32040223973969267557703684),(451,32040297760945562395926534),(452,462804790350093481308189430282135533568004),(453,6383334645262242160775),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(459,1117016417612955807),(460,549486988798468127),(461,1459212463857246212),(462,1459221259950268420),(466,1031441425005715589),(467,1026937276964839556),(471,846825344664584018878391836754),(472,981902929958592674),(474,69822587354720235020370070),(476,15238118617401183100983),(478,569517103277352646072276754568),(480,63140865403074276630440289066939695132),(484,136905372475561),(488,42540367064263657467487033707833057437),(489,15053020595190753755202),(491,923326993851793540),(492,41875732781496597018722297416554807464),(493,227054990057510),(494,932334193106534532),(496,188022327394359),(497,986377388634980484),(498,7932969247040450379935),(499,65894242622850078675615876),(501,1139543212379906212),(505,11363649245956488470569),(508,7707625171273088093589446913802268),(509,8892267487368790024334),(513,14020088513050473570349),(515,1265632997030903828),(516,136354743509033),(517,950363987329343654),(520,136903425523796),(524,77380403125884197774164143),(529,80273342496881),(532,9335137992517053178015),(533,76473745654668521815572648),(534,8892262985418564313228),(535,227054990114871),(536,1099010815733571789),(538,1139547611097211063),(545,136905774383158),(548,188022595969055),(553,1139531116677685405),(554,9335178530960543686844),(555,8449478085502700003490),(556,9002835366219214913669),(559,8191322758108935544991),(565,1031445275242373267),(571,72544072541023137936367782),(583,16644743264),(584,8458012418422712550114701357514758),(588,136355549839401),(589,1080963426908545158),(590,75566165760667020611018909),(592,1139536613564719249),(593,68725315715127),(603,16644743233),(604,9335137974922786513058),(607,126454307012705),(608,123155772080193),(611,4612077878327770497053),(615,14021110831815758454861),(616,391859900516835359),(621,1117015317564457119),(623,92369580728360),(624,130857387475110),(626,76473007717332334281031812),(632,222108194734179),(635,125909249466501),(636,891410524169014998250637664297),(638,139103590695117),(639,4612100396326377136148),(642,1139527816062607517),(645,129757741613220),(647,139103590449315),(648,3457034751261902909926668778704163414525231110),(651,12544348973407935283220),(652,1139547610426122409),(653,1544801749981470812),(654,1860043276791767062),(656,115465033810062098657763350),(657,74357461319984127709347991),(658,8117526762517597233299),(659,7674638263315883761806),(662,139104865665236),(664,136348636086288),(669,76473450290568017609179298),(672,74357940746170613403664532),(673,1085473623739867271),(674,604187283243869638887063494790),(675,68725315739703),(676,4501514517373711433798),(677,11363649245956354228265),(678,37783101291024319976538160),(683,114852565098902885036040252),(685,13429734148748914294828),(691,9335065910729531097228),(695,9445818460257039810735),(696,136905304703062),(697,1135039063399170220),(698,138552828133500),(705,846783027168961058541601931340),(706,1121523316177870983),(710,131957436039342),(711,131407076245678),(713,309521886228307428463625256980),(714,1071983718196240519),(717,932341890560434312),(718,860288146155643045),(719,869298643609600052),(722,636377351706831180216216756393),(723,139101174472756),(728,9335137994714264338594),(733,1031441426616467592),(737,227064653996087),(742,9113547359708362563741),(745,15369674915),(748,188023401275399),(754,633901773896662856317873365173),(756,567034875710985569766638608532),(761,75264155536068065348624546),(768,4462608014786254088084278891085960),(769,16643784788),(773,105564391350312),(776,1711436584052031547),(777,1387141674538803220),(778,8080633274370178130068),(781,69217939977471082215030897),(782,767611684168060962188527058950),(787,1711436585126035516),(788,8191322748762079879322),(789,72846082535910472374567071),(790,8892267488468435869832),(791,1099005318040723589),(792,22951944211),(793,8523224525002106986646),(794,8191286718314182787217),(795,8301967182756440096913),(796,7121298999747529744529),(797,1040435979809628329),(798,141304224686144),(799,1153060608667254972),(801,1387155418501308469),(804,544751954487240799467821211788),(812,136354744041575),(820,1751936540138848260),(821,15385147558008749203476),(822,69822218352273219801628804),(823,228704928890960),(824,1121523313090568342),(825,1823994134176776196),(826,1085462628489371784),(827,609140250592629665003423842452),(828,125357211287649),(829,63475357754257671850197139),(830,9187442420738211446838),(831,3547445),(832,959367336615452819),(833,1751958533056086060),(835,1769972931565568044),(836,14352044320389790793794),(839,1035951067181613097),(840,3547417),(841,1824012829767278596),(842,3219739),(844,130857387319462),(845,3252517),(847,16710983766),(848,8264965591174996852832),(850,3547433),(851,16644571233),(852,14942340130748496445506),(853,1783483730447679532),(854,15237560094622271291418),(855,1819512527466643500),(856,1842030525603495980),(857,9002880406064719110292),(858,9187347844052699832470),(860,1040432131384615062),(861,1531274456545517588),(864,131957436039359),(865,549703714644382320567417708686),(867,3137847),(869,3547447),(870,25692699239116721896062996),(871,11363649248705133256724),(874,27716984942),(875,76171514195260165181767876),(876,1040445326530781329),(877,14295760993),(878,138554573168781),(880,3219781),(882,20737663086),(883,1769950940997263366),(884,9482761497890326970464),(885,218259904036963),(886,11437445226701668032534),(888,224307217989731),(889,3252585),(890,1878068121400131634),(891,41875712499085481434905998452912832671),(895,549499633517871174),(896,9039760383413524357277),(898,869298644079460514),(900,105015844151461),(901,73751264213558706180432020),(902,9003042556543501901988),(904,1026900988382969956),(905,954843394345042004),(906,9335137994716411764893),(907,864771401797632064),(909,1134987379439861884),(912,954846144130785364),(913,8191210155471250104462),(915,963850593599782998),(916,55011511845290075386208321),(917,1035908187637710950),(918,1008886589873487968),(919,3481957),(920,16644833311),(921,105016045478050),(923,33853944789819434383802372),(925,945823066051963421149261938732),(926,657604719426961424),(928,74357719596934550942761128),(929,1121499673590669445),(930,1121526064957112516),(931,1040432681274695830),(932,51177427936563469212387987541813526534),(933,73751596254952032952402068),(935,604183654732200676539210301577),(936,136354073264332),(938,14020088513050473963612),(939,959370087072440467),(943,3137877),(944,1040455772025577641),(949,1040457420286337199),(950,10604380225),(951,609140250887782074883392061588),(952,9187518980838741319813),(955,277331515939669825596911108140),(961,923325345322639495),(966,15034130528),(967,477898356109135971996419629198),(968,9076879075184429351078),(970,1491011),(971,1720513058714345622),(975,1153054003207970897),(977,1085498367181070512),(981,1153058410180567209),(983,1116992773749923925),(984,127008761110663),(991,1787965337157812228),(992,1139547611097522360),(996,1139511872942481555),(997,20871856190),(999,1071983720276615343),(1001,9334921798841399500947),(1004,562997787881881622),(1008,1711436585125814325),(1010,69822587350213886613987490),(1011,114859316620751259287593005),(1012,1842020080779714564),(1013,9445818456957498040431),(1014,9445872508950931841197),(1016,9445818463007295275182),(1018,4612172453921891459101),(1021,7674768869354344947848),(1022,9445746396065931976861),(1028,3210116308882340233238),(1029,9076653868811761819798),(1033,596756921707370948774153396372),(1035,8855419053362740609158),(1036,1103486374659940518),(1037,15101247574),(1038,1121531563320287413),(1039,15101231188),(1040,4501514517373711433749),(1041,609124836751527081486377599138),(1042,1387177408264028189),(1043,262474118076930293647676858374),(1048,8892253978219175354504),(1049,1035944470111748137),(1055,544751955003749633531688730769),(1056,15385147574503235821645),(1060,9335034403677772824780),(1061,9002857885867424759941),(1068,1085462627684024456),(1073,9334921801041160978591),(1074,1153058410314866869),(1075,633901773785977887723682726069),(1077,15384967400829514850324),(1078,77380440019358599888519325),(1079,154487222870071),(1080,1139528367697477686),(1081,869296994543485073),(1083,1787965339640979460),(1085,136349240836228),(1086,188022327492663),(1087,869298094524989503),(1093,77378373754333815016538269),(1101,963857191810539654),(1108,3210102794235033206806),(1113,1035944470111887444),(1114,1261055727171174407),(1117,9187518980837935972488),(1118,1012738319093439253098075930628),(1121,8412679167448890220630),(1122,15503482966),(1124,14094852772111974023247),(1125,1112492474403037332),(1129,6936804533563372576901),(1130,25636610110),(1131,170982447177759),(1132,188022327517206),(1133,779213455781740692),(1134,25636266046),(1135,1387155418501275701),(1136,3383639),(1137,3383607),(1138,3416445),(1140,4612235516962065317968),(1141,1261054627659563013),(1142,1720443784716410942),(1143,8892344049661161619596),(1144,75264155684695099590377606),(1146,1396149973036736534),(1147,1531274456680013844),(1148,3383679),(1150,562996686826676253),(1151,6936791010669057171596),(1152,68725181423645),(1153,869295894495002769),(1154,4612068869480053448724),(1155,210014103363639),(1156,2535581007851886648684505389809719),(1157,1157562001754161216),(1158,869299742987010207),(1159,1824004582758588422),(1161,136902083248192),(1162,12885590080),(1163,77380144655277889709949087),(1164,414379000178327572),(1165,1860053722890649650),(1166,3121461),(1167,1139543210634780829),(1168,3416405),(1169,3579082728200118861844),(1170,25636610158),(1171,1927609368179343420),(1172,3449173),(1173,1720563081526566934),(1174,69822587363726335031976072),(1175,9076879075184429613254),(1176,210015110414398),(1177,93394131737687874263891990),(1178,136348636553256),(1179,41875631369448579203028976807133380773),(1180,3137857),(1181,210015110438991),(1182,869296994543542434),(1184,1387155418165714980),(1185,9187577559520539762857),(1187,936836143399403655),(1188,9445872508951536042172),(1190,1026937270857007145),(1191,1121528813735911607),(1192,262470492037476332793191841836),(1193,16980549684),(1194,9002857885867424587923),(1196,968383332164452484),(1197,4685704615395725767529046610272413),(1198,9076626847213796114495),(1199,77378373727303970109776029),(1200,58337607600936672474448031),(1201,846763051743076492),(1202,1387177408263913501),(1204,131957435981998),(1205,3416373),(1206,170158797070203461017491916287379673071620),(1208,1071983718196240553),(1209,1121523316177797284),(1210,6789226074075533926550),(1212,3514709),(1213,1153058410314768553),(1216,25636094003),(1217,116558702321748),(1218,1116972981131706408),(1219,1040432680804884615),(1220,1153054009516753069),(1221,20771479621279251839931340023090495532),(1222,968375085894385718),(1223,8892199939422498898056),(1224,77378373727310567179542673),(1225,208915598639164),(1226,1121500773102297223),(1227,869298094524981415),(1228,77378373754329416970027165),(1229,125909249728676),(1230,414379000178720788),(1231,3449175),(1232,3137879),(1234,132506654990502),(1235,968373436358566035),(1236,8449437548707872874653),(1237,76171329727819428086251716),(1238,74357940935338842264133787),(1240,1855551774141546588),(1241,1531292598621872157),(1243,1121496924677243028),(1244,1116998822943662096),(1245,77380144655275689210273949),(1246,1396149973036736550),(1250,3121495),(1251,3514711),(1257,117658213949526),(1258,208915598770268),(1260,117657408643158),(1263,562997787881865245),(1265,188022327517254),(1267,37783433354950489835978820),(1268,4949474988139360190908788021829652),(1272,117660629868630),(1273,549700692219197857197899096214),(1274,136903559659604),(1277,136901412159542),(1279,136900472635432),(1280,12885696596),(1282,105565935476894),(1284,77378373727307818400473245),(1285,33551491928950896100589612),(1286,1121523316177813670),(1287,136354743590953),(1288,116557897015380),(1291,117658348609669),(1293,1531277205727518788),(1295,37783433354950489835978772),(1296,15200680126069894455316),(1297,562996688168910877),(1298,14610298737421724516418),(1299,869298643609600157),(1301,851279847053607069),(1302,15385147558010427047996),(1307,609126650177158998776142250116),(1308,9002839869819446468756),(1309,1387155418031472676),(1310,1139536614974136484),(1311,1121499673590669476),(1312,1121500773102297238),(1316,12886179937),(1317,7674777876553733906572),(1319,8523224525002509770911),(1320,77378373727311667630719133),(1321,26297162157928486757777430),(1324,37783433354946641343717405),(1325,73753182891143742128226472),(1327,14020088513050473963580),(1329,1085473625552068770),(1330,77378373727300121617735825),(1335,210014103330847),(1336,75564874335441879278280861),(1338,846777897163235461),(1340,626464157218722869561510830228),(1342,1035945576267300947),(1344,562997787881824287),(1345,1022420481855627428),(1346,1022418282630906004),(1350,8523224525002509566087),(1351,9261364533069014925476),(1352,1013406682913554568),(1356,8449437547608159715461),(1357,9076874545743393079471),(1358,9076626847213997645974),(1359,8523251547150365376687),(1360,8523251547150365401238),(1361,8892344050210917417096),(1362,8117414159882394960005),(1365,562997787680579615),(1366,8855301943827497287845),(1368,792725353370058887),(1369,77378373727307819071586463),(1370,116558702747783),(1371,9187347846801680384133),(1372,1099010815599329485),(1374,136354877808681),(1376,125355601207437),(1379,936845490053587077),(1381,8043699247228908609669),(1382,6494033123002691993736),(1384,9076667383459068944534),(1385,1711436585461653564),(1387,119688268305299409180672066),(1388,74961075454362628134158481),(1389,1711436585461653596),(1390,1117010915759415428),(1391,210014908588079),(1392,1040432680335081607),(1393,614092011044941609281114112148),(1395,1139516820879220884),(1399,3129451),(1400,130857387704535),(1406,564564738657337358001124909201),(1409,981902380337037398),(1410,208919893876828),(1411,1135043459968409693),(1414,959372835784401053),(1415,9445818439365111021713),(1419,136355616866513),(1421,68723168034847),(1422,74962292939471492964565137),(1423,1026920227353051177),(1424,9224493560170953719986),(1427,75264524642103917297320087),(1428,11363649242107862130708),(1430,7121271974300132548756),(1433,8080520668436440973452),(1434,74357461319984127709347974),(1435,8486159873128128094249),(1438,1035953271506206761),(1440,8892267488468435869836),(1441,64382089111547529435299997),(1442,131957436063918),(1443,421967749342159459622661963987299036446724),(1444,1139543212245418148),(1446,936845489248256133),(1448,1531279404817883141),(1449,14020088513050138124341),(1450,138555311210687),(1451,981902380739747991),(1453,9445872513900143747292),(1454,227054990278678),(1457,604183654732200676539210301572),(1459,1153058410180960440),(1462,1121526065091354820),(1463,1121523316177084485),(1464,6457112614357020278920),(1465,9187519006128649724039),(1467,609136019573626447386241253544),(1468,58337681405932864185581713),(1469,4989943235330579381132507864924200),(1470,1121527164602982497),(1471,1139547611432755384),(1472,1035925232349929606),(1473,1153054011597529264),(1474,8449437547608159789189),(1475,1540278906820018231),(1476,391859898301972488),(1477,1387141674270367764),(1481,7932955736241568268438),(1484,8449437548707872800916),(1485,98967322140813),(1488,9445818456959444811921),(1490,8301967182757513912470),(1491,130857387729111),(1496,9335178530960543547549),(1497,127008962683044),(1498,9002857885317668872340),(1503,36875853429412795251048468),(1505,170427993727007),(1507,16644292673),(1508,74357793383910848532627591),(1510,981901280825409620),(1511,16710893635),(1514,9187347846801680384148),(1515,1711436585126035507),(1517,16644292705),(1520,1396163717603188789),(1521,131957436039345),(1523,8523251547150365376678),(1524,262470492037476332793527459884),(1531,1139547611432755381),(1532,170979897286678),(1534,1121523315975774305),(1535,188029843726358),(1539,12544348973408069525524),(1540,3210102794234831880214),(1542,131957435982001),(1543,68916594074382001775902852),(1544,4949474988139360298996830359486549),(1545,210015110439015),(1547,1031445275242807444),(1550,1153058410315161784),(1555,1153060607526084765),(1558,136902083264576),(1560,1720563081526566943),(1561,188022327492639),(1564,1139547611097129129),(1568,72846488530926476014780590),(1570,1085498366040055973),(1573,77378373727307819205804189),(1574,549495783079452719),(1576,828759099802173573),(1578,1396163717401862197),(1579,819750800968704151),(1582,1071983720276615337),(1587,604182446138422438739300499484),(1588,7010591510957521100935),(1590,563003285440045109),(1592,1711436585126027349),(1593,1112492474403037348),(1594,3914970574576477838236887830208667),(1595,1008905279020638229),(1596,1878099459092267090),(1598,4868370109131773383393844093059204),(1600,1085468676608802961),(1602,1040457421158785193),(1607,626464157218677831915835392145),(1608,1031427681043259561),(1609,860288145685758111),(1615,869299743725289634),(1617,235851083325461),(1620,8523251547150365376681),(1621,32071438946930506450836585105069342852),(1622,7010591510957722427527),(1624,1139548706112372898),(1627,1842018981268070406),(1629,72846082535910472508784797),(1632,1116993323573371012),(1634,136349911523349),(1636,131957435982015),(1638,9187577559522687246505),(1643,1117016417478754461),(1644,1117016417277452433),(1647,16644276289),(1649,9150521906048984481808),(1655,1013431426018943123),(1657,1117023562760503398),(1659,132506520756388),(1665,391859900986613813),(1667,9150301219222755262596),(1668,3210116307782828728342),(1670,135805055565988),(1675,63473111525080226932717212668506071084),(1677,2535563671855448907461402672087084),(1678,4612194978517433884692),(1680,11400650834240671752221),(1682,1153058409173934249),(1684,8523413676736950698153),(1685,136901412257846),(1692,67102504206532578104262806),(1699,77380440032886441267478624),(1701,6936718951975306297477),(1704,9445854496199273136182),(1706,391859900516835369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d62e285bf07a1 0x1fc2071c48101c5 0xdac48683590ac2 0x1e746908964863b) (w 0x5f4449886d088a 0x12043f188831006 0x121c24488af1146 0xf2432e8435129e)) (q (w 0xdd40718d2b0653 0x2ec48c432d819a 0x1cb404d800486a3 0x10fc2a18ac70d2e) (w 0x1743be816504ce 0x1e7447588b501f6 0x1ef445780bd10de 0x134405d8003088a))) (q (q (w 0x121c449888301be 0x9bc24488030902 0xf241948795065a 0x3341ba80e306c6) (w 0x2f611781c68137 0x34a2066c8d71785 0xc18c40e38b82 0x71e269849c82cb)) (q (w 0x2332117c3ed0e6d 0x53c45543198136 0x19c03686008653 0x4f420a8138865b) (w 0xb3616680fe86d7 0x16b21bac1af1031 0x9744c4437b8b1e 0x11402182c08793)))) (q (q (q (w 0xfb658680fe87a3 0x1e6220acca3180d 0xd3a21ac4a9095e 0x2cd224ec6870da6) (w 0x3c3a284af877e 0xc40cd80cf041e 0x20da007c4f30be2 0x19742c6456b8902)) (q (w 0x163420b85268b1f 0x21c22d4c1e7168a 0x179e24385c58902 0x169627985a51909) (w 0x180660386d50df5 0x248424384151069 0x20dc49287630ece 0x15dc2f388470902))) (q (q (w 0x10562798d2b03aa 0x15d2181c3030c85 0x168c69446438902 0x13cc16b8d250d0f) (w 0x15ce2b98a5a8d2f 0x1b8e4678c6d1119 0x244c377c0bb180d 0x1bf649287631242)) (q (w 0x10ac42f8481109e 0x5bc07f894f0d2e 0x13cc0ea8577082a 0x1bf442f473782c6) (w 0x15dc0b780ff010a 0x105461684f303aa 0x24cc51d46fd82c6 0x24c4ec8a110952))))) (q (q (q (q (w 0x25cc2ba83c302ee 0xfc436e83a908ee 0x9b4068854f07ea 0x1d1c52d8573141a) (w 0x1dac0de82371536 0x194c2ef85f103ce 0x5bc07f82d5022e 0x24e27981d5090e)) (q (w 0xdbc086809702a1 0x2a405082c50d6a 0xf7414085db014a 0x177c2f883a3078e) (w 0xb5408b865309c6 0xc8427981d5082e 0x2dcc2b989ab03d6 0x163c4b48b4507aa))) (q (q (w 0x5bc2ef84870126 0x1cdc14c84f303aa 0x105416a81170ca6 0x17cc0eb40938dfa) (w 0x1bf404982d50532 0x4aa049c4150e6e 0x7e40cd82fd0062 0xf641fb86dd0ada)) (q (w 0xefc5b689731356 0x17c43e78529144e 0xa640b784f30bbe 0xb5408b8653129e) (w 0x11cc4e281ee8143 0x66c1d480d10062 0xfdc2b68937076a 0x177c5b689731356)))) (q (q (q (w 0x194c4a7829909e6 0xc60b782d5022e 0x176c3de8b570d69 0x238447c83211862) (w 0x79c0f583df0502 0x15cc49782970df6 0xe7c1df83a308c6 0x2842bb8031072a)) (q (w 0x240422287b10f3a 0x177c2f888830176 0x1834329894f09e6 0x5bc07f83631216) (w 0xb5408b865f1126 0x2d4a018c481090e 0xa3c2a780a18b6a 0x5dc33f875b0a12))) (q (q (w 0x118c366870312f2 0x29618580bb088a 0x1e7410782eb13e5 0x24045b689731356) (w 0x1ef42438883077e 0x199c6a3814d057a 0x177c289848910a2 0x5bc07f80310532)) (q (w 0x17c429585290f9e 0x122445740a989e6 0xf0c115877c821b 0x15cc36e83f102be) (w 0x177c4b481e714b6 0x176a08bc85109e6 0x294190888308ce 0x26ac2b9839503d6)))))) (q (q (q (q (q (w 0x24bc0de82b707aa 0x199c6a381170a5e 0x144c054848910a2 0x43427985df0be2) (w 0x12040b780ff0062 0x224a054c4150126 0x120405481178912 0xc44940a98126)) (q (w 0x7be04281168257 0x24c0b784810152 0x5bc21540a9882a 0x19fc63b82928457) (w 0xc2c3068b530eba 0x122407f88511106 0x2db44b9854f02ee 0x8ac086803102de))) (q (q (w 0x29444942b7890e 0x214427988830bbe 0xe5401884870912 0x3fc115810d056e) (w 0x1054054848102de 0x1ec42a240318126 0xb5c62e869703ae 0x177c27984150062)) (q (w 0x14ac6068d288063 0x6dc16b85f10ec2 0x2b8407383928127 0x6dc1778205140a) (w 0x1b62052c5d71952 0x324c1358a17074e 0x6dc14c8377014a 0x2a6c654858d07aa)))) (q (q (q (w 0x2240cf40a58bae 0x1e72044c2990fca 0x15d40a8888311fa 0x61c28c896301fe) (w 0x224502820d0416 0x1ac1c980e7013e 0x31440ed81e1130e 0x121c0db8a9b014a)) (q (w 0x19c43d584890be2 0x175c654833b0902 0x222052c2d70126 0x78404f82050452) (w 0xf0c07b866d1176 0x32a405289710776 0x120433880930bae 0xb5c14c87ab0912))) (q (q (w 0x33242954089836e 0x2242e088190ec2 0x2260db82d70be2 0x222049c4451555) (w 0x146c46c40898062 0x27ec052c60d0952 0x31c29284228153 0x20e40548842818f)) (q (w 0x2242b58089108e 0x183407c8a1e8153 0x20dc22280f78952 0x2a42438481106a) (w 0xc441d88470aa2 0x179c04488391086 0x138c69540a98112 0x1fda044c0890152))))) (q (q (q (q (w 0x20ec42180890a72 0xd8407f40a98062 0x286050828e81f3 0x5463cc80030f35) (w 0x22aa0ebc355153d 0xbea114c80d163e 0x594467861f0cce 0x1b8a114c2290632)) (q (w 0xc6442d422b890e 0x3fc455822b04d7 0x59405484890452 0x5962b880310112) (w 0x2144088c6d13fd 0xb5404487f91002 0x8a605482d101fe 0x592115c5391129))) (q (q (w 0x8a401888530a72 0x12040b180a905aa 0xade58f80fe8453 0x9e43a181d70e09) (w 0x236401d810a83af 0x1b52085c9e3124a 0x1bbc05d86fb0b26 0x22e4175c60d088a)) (q (w 0x121c44a88850006 0xc40b284810a72 0xbf6042880085df 0x204424382eb0ffd) (w 0xa1c177880105fa 0xbbe24081650112 0x2d8c5bd835709bd 0x17c40b187f903ae)))) (q (q (q (w 0xbf613c85e30532 0xbec33380031299 0xc6617e84870456 0x194c2ba8d1d1299) (w 0x75c5b180ad05f6 0xa64243822b0632 0x3fc17e82790bc6 0xc4114848105de)) (q (w 0x59424480a90112 0x75e2228a1e8153 0x9a2114c5391005 0x22424481650152) (w 0x13ec3f040898062 0xa4c366867f0eba 0xbc222830b0176 0x224c0e488830006))) (q (q (w 0xc4451817d0902 0x26c428402f890e 0x2242c8802f0153 0x32040af877c805f) (w 0x20e404482d7036e 0x38a0b2c02f1006 0x594428894304c6 0x224017880305ae)) (q (w 0x1a1c295402f9072 0x27c51b40e3836e 0x168c3998971176a 0x59635c863b04f2) (w 0xea43b2899f08e9 0xce44498813068e 0x10c1c9809f01d6 0x1ef4071816503c2))))))) (q (q (q (q (q (q (w 0x1dc435c86a101a2 0x9e43f181b70c76 0x178c3e085910dd2 0x197442882d10be2) (w 0x25c3be40e385f6 0x124270815f0b42 0x1cb451b81c10086 0x1f8c0188b63013e)) (q (w 0xb442f885e304f2 0x38c17d865d10a2 0x22441c802f01fe 0x59606284c081d7) (w 0xbec32e84c110a1 0x293c59380f48383 0x1d0c0e08a2b037a 0x1f8c0758009000e))) (q (q (w 0xbc07f82d104f2 0x1302075c0891072 0x2a340b2872d017e 0xb442f185f10ede) (w 0x165207ac85104f2 0x2d8c04f872d146e 0x7020b2c2790fc6 0x1d0c3998a9f1456)) (q (w 0x3d407585a302ca 0x9e417d865d01c6 0xbc07f85e305a2 0xc42f887e31072) (w 0x12ec006402f8112 0x122401740318986 0x164404d82e0805f 0x213a071c02f0112)))) (q (q (q (w 0x12a463680bb1232 0x2ec300884e81d7 0x26c50080f598da 0x38c17d80ff0b22) (w 0xbc2e081d50aee 0x2242ee85e10aea 0x58c33e41658902 0x121c2408575010a)) (q (w 0x5945b382fb005e 0x31b44fa41bd81c6 0x5945b3802f0cfa 0x38c17d80ff037a) (w 0x1e7c07b41c18902 0x111407580f51246 0x3de23684a90176 0xb540de81c11402))) (q (q (w 0xbec07f816516ce 0x596044802f01c6 0x38c02a81610ee9 0x1974017814f0f6a) (w 0x89202ac08902ca 0x101415386fb11f2 0x1bbc07a82f3060a 0x1d7c60341bd8516)) (q (w 0x1dbc19d80ad11aa 0x7ec0de80ff0592 0x256a0dec5130c66 0x3fc524874304f2) (w 0x34407380eb0e2e 0x53c3da87d501c6 0x1974327885f005e 0x18140de808902ca))))) (q (q (q (q (w 0x53c3da80550c0e 0x38c2c885f1109a 0x213c017864f10be 0x2240b2865d0902) (w 0x31b415b4055890e 0x1540b1802e8113 0x118c1dc86fa805f 0x17c440e4055888a)) (q (w 0xc603819681c7 0x104c27484dc81d7 0x9f406182a482cb 0x70616d8b2c837b) (w 0x6ce0d9824903b5 0x90422e801f0215 0x1d6447088f91252 0x2ffc506401f8ea6))) (q (q (w 0x1114254801e8217 0x4ac441401f9a3a 0x28b45b786268257 0x68c159422b91ca) (w 0x68e1548795055e 0xaa43ca831112d9 0x2b6a134c28d0483 0x21200fc4a9003e)) (q (w 0x9f62f8865310ca 0x25ca153c4ed17f9 0xefc50642d58e1a 0x18840ac83c085df) (w 0x21343a9834b0952 0x18342a385c303ee 0x2d450f42fd81be 0xc3c4ef40b58966)))) (q (q (q (w 0xc6600683e6861f 0x12ec190c013102d 0xc8219cc4c319de 0x13cc16a4321802e) (w 0x17c42d2897a85ab 0x151c0cb434781fe 0x21440958893005e 0x121c20884890902)) (q (w 0x30c0dc829686c3 0xa643a587910196 0xa640d987051506 0x2adc124819c8187) (w 0x8b429586991506 0x1e741938379132e 0xb6c27a8551016a 0x183422280e31156))) (q (q (w 0x2a043de835903ce 0xbc09588830052 0x3fc2f8846d090e 0xc044aa41b386c2) (w 0x239405a86230f3a 0x11cc5b687070a9e 0x13dc1d483bf052e 0x13cc1a381bf11e2)) (q (w 0x178c15481b31146 0xbc06f80e305b6 0xa407f860d088a 0x121c09583611106) (w 0x17a40a041b388da 0xe5402a81bf815a 0x11c0258bc90796 0x70c62b8969168a)))))) (q (q (q (q (q (w 0x13cc1a387910e82 0xa6416d82a91146 0xa454087bd01c6 0x121c017812b1106) (w 0x3fc2f8836108da 0x8a445540558366 0x24f42e78a708387 0x261c3c8829506de)) (q (w 0x1c2c24d81b915c2 0x154405a879d0386 0x1ef40d9870500aa 0x1114432860d1502) (w 0x121c441812b0052 0x178c01785f108da 0x38c455829905b6 0x224a014c0ff06c2))) (q (q (w 0xa601480558902 0xa432f85f110c9 0x24b2014c0ff06c2 0x7c412485d7008e) (w 0x25543a58bd5052e 0x63414c83270192 0x178c16d80e30186 0x4c18c40478be2)) (q (w 0x38e2a388808187 0x24540d9c1630051 0x120446141c38136 0x32c2114c02901fe) (w 0xae40b885e50b0e 0xb7411484f316fa 0xc2b887c10c9e 0x70c01480ff0c3e)))) (q (q (q (w 0xa5417e8642852b 0x213c01481c308b6 0xbc04d81b30902 0x7e411681d48367) (w 0x2f5410285d704f6 0x164414c80290382 0x70607f83270366 0x2f34391841316f9)) (q (w 0x35403e878303ea 0x3ac3dc877916f2 0xde40e080ad0936 0xa6401485e3064e) (w 0xb6c24381b30b22 0x10d41fc40d581fe 0x58424382fd01aa 0x170c3a986fb02b2))) (q (q (w 0x7cc251833b0696 0xbc01485470c1a 0x121c052879881ab 0x92463e858e814b) (w 0x261c03183bb09c2 0x11c46984230372 0x16442f1832712aa 0x3fc4bd82dd0366)) (q (w 0x56405240478be2 0x25ec1a38667008e 0xbc2f880df01aa 0x187c2c884e301fe) (w 0x274a052c0290366 0x35601480a50902 0x138c06a80470ccd 0x17c407f897b0052))))) (q (q (q (q (w 0x6cc2c8861f068e 0x18844848646808f 0xaa43ca875b0ece 0x23e44bc89070c1a) (w 0x15dc01781b30df6 0x11c014822916fa 0x6fc3dd40eb814a 0x12c1ca8b1b08ca)) (q (w 0x283429186d70342 0xa5c1dd85851792 0x213c16d832712aa 0x120427b80eb02c6) (w 0x3fc2f182a90be2 0x187c0d985910532 0x11c11484f3005e 0x3ae05280d50052))) (q (q (w 0x279a0dcc4811001 0x73c3708599073a 0xb5403d81770d0a 0x103c01f83210446) (w 0x2cd4159814f0752 0x406d8059034a 0x178c15485f1006e 0x13d4017859101fe)) (q (w 0x6e41148b7d09e6 0x12341e780a5008e 0x1b14075860f088e 0xa40d981610d46) (w 0x2c405c83888003 0x58c18a403f8a2e 0x165c27340598da2 0xfc4bc875b18e2)))) (q (q (q (w 0xaa43ca871f0002 0x8a427a802f0366 0x294023869f0052 0x60758447079e) (w 0x239450d8b6f18e1 0xa407580011242 0x605280470452 0xfe1548037095d)) (q (w 0xba40fc823305dd 0x119401f890f00b2 0x2db42848395032a 0x1e542f8854f0aaa) (w 0xa6407f85e30552 0x2df4279802f0b22 0x8ac49080d5022a 0x6cc05280470452))) (q (q (w 0x19bc47289d50052 0xa40d98001083a 0x121c24088808003 0xfc2548000807f) (w 0x27c2000c029014a 0x17c407f848117ee 0x422d86430006 0x121c44840478052)) (q (w 0x58c13e891480b3 0xa4023803f00b2 0x121c32140018002 0x414381ee8053) (w 0x16629c81b8808f 0x146447c8079109d 0x244a084e50d6e 0x7c44b9828502ee)))))))) (q (q (q (q (q (q (q (w 0x17c4497858d077e 0x15dc01f802f0552 0x2c0c24a86171642 0x2140238b7d0826) (w 0xa1c24084f309fa 0x193c5ad40798002 0x2c0c30b849300f2 0x11c5be80850826)) (q (w 0xa1c24084f309fa 0x74c17740798002 0x10ac2ae83eb16da 0x1ee00082870f82) (w 0x238c5e1813f0f75 0x25cc0bb89410d6e 0x163436083bf046e 0x2c0c30b80a7125e))) (q (q (w 0x177401782a90be2 0x2df4042803f090e 0x1e427984fd008e 0x4143848100f6) (w 0xcec068814080f7 0x2f0c4de82b10f76 0x29613786b711c6 0xac43dd833b0285)) (q (w 0x29e1378bc3137a 0x118c25385b31a2d 0x24843b48a1b08ca 0x26b405386c50d96) (w 0x25cc51e839503f2 0x237c51d81ff02ee 0x162c50681a1014a 0x1ec1ff83b3082e)))) (q (q (q (w 0x13cc5be857700f2 0x9bc15487950be2 0x2ec34f84870bba 0x2143ef802f007e) (w 0x41438481008e 0x26c28c805880f3 0x1e444a8163109e 0xa1c0428481008e)) (q (w 0xbb459440478002 0x1da43658bc280b3 0x1ee636888080f3 0x2ca410f8039104d) (w 0x1a4433f88f501f6 0xc44182870f0d96 0x11140f4847314a6 0x228c44180df0176))) (q (q (w 0xe61378893114e 0x1ada052c5390135 0x2c646f80a78772 0x213c2d987550135) (w 0x224c04484a90a2e 0x19fc4bc875d1aaa 0xbc05d89410d7e 0x11c01484810912)) (q (w 0x226000817d09ea 0x1adc47181cd0561 0x2e61378b2900b2 0x245206ac4ad0aad) (w 0x154419e80eb8136 0x3541cd85010ab2 0x19cc33482410dbe 0x1d7462a80e50562))))) (q (q (q (q (w 0x1af433f88e30e5e 0x9bc15487950d6e 0x2224244888302fa 0x2e405b85b3090e) (w 0xfc06f85b7089a 0xbc02380290112 0x29448a40b98002 0x9bc05c828d0616)) (q (w 0x40be80470052 0x2052c02f0112 0x22401f80df1152 0x1ada05cc0a5005e) (w 0x35612083f316ba 0x39605b805b00b1 0x35405781cd00b1 0x37c05280b901ca))) (q (q (w 0x9bc044803f1112 0x11c0148487005e 0x21f4017403f8002 0x604182882680b3) (w 0x1a7437382911716 0x19fc62a861d043e 0x144c02c870f0d96 0xa413782a90f2a)) (q (w 0x37c01f8001008e 0xa9c37a4089805e 0x271c3b3860d124a 0x144c01c8b870e0e) (w 0x1204243848904de 0x13d400080470052 0xdb43834039805e 0xe401e80590112)))) (q (q (q (w 0x4143802f0552 0x5dc481877a8073 0xf633f894102c2 0x145c427870305be) (w 0x22044008c6d0176 0x121c244802f1126 0x402380290902 0x37c01c8c0880b3)) (q (w 0xbc000826f00b2 0xf43ae4039807e 0x213c04d82df0eaa 0x220440084a918da) (w 0x1224000802f1126 0x11c0148481090e 0xf601c85b3007e 0x58418086390ef1))) (q (q (w 0xcec04d82df14be 0x170c25189150ea6 0x111444187ff0a8e 0xfc01c85b3007a) (w 0xa42438489005e 0x6840854039808e 0x1d94365899f0562 0x2df42bb89250ed2)) (q (w 0x41378883110a 0x11c01484870912 0xf601780df0072 0xc1435586f30a79) (w 0xac410f80b10622 0x228c5fc8d0309e6 0x37c01e815b114e 0xbc13785f10a26)))))) (q (q (q (q (q (w 0x402380290912 0xdac5f1403d8072 0x31d4067809f06f2 0x62c3dd8cab121a) (w 0xbcc4f4814f0602 0x213c04d82df0b22 0x177c279862f0b66 0x2df42548c6d0176)) (q (w 0x2254400879b00b2 0xf446288931102 0x121c2448001050e 0xe402380290902) (w 0x3c0c88122807f 0x53c4f487bb1736 0xa1c15485f10c1a 0x12a43cd803f0392))) (q (q (w 0x225427985df0176 0x224c17983010072 0x402380290912 0x12042438881005e) (w 0x11945b78620801f 0x1afc33f89790eba 0x9bc4f481770522 0x177c05d84a9005e)) (q (w 0x220401c889509e6 0x12244498001090e 0x16602380290902 0xfc0178d550001) (w 0x1e3c3dc4089801e 0x1de40a78915012e 0x148c025816102c6 0xefc1e38a0d166a)))) (q (q (q (w 0x72415485f1078a 0x220c3ed802f007e 0x221427987990912 0x27e01c84870112) (w 0x25cc0bb80a70521 0x413785f1013e 0x2214279802f001e 0x27e01c84870112)) (q (w 0x1b2c33f82690561 0x1da449240a584de 0xa40bb80a5014f 0x3c06f803f008e) (w 0x2df42bb8889005e 0x22444284891106 0x2dc0578039090e 0x29a01fc001013e))) (q (q (w 0x28340d082b10d96 0x15dc01f8973077e 0x224441888516fa 0x4137800f01be) (w 0xa42438489005e 0x220a007c039008e 0x122401e81591aaa 0xbc000800f090e)) (q (w 0x1642d985168073 0x25e401c88931102 0x3c05988250d7e 0x122424384810052) (w 0x11c017800104de 0x188c48e8b8a8003 0xa60598313001f 0xbe18882010c45))))) (q (q (q (q (w 0x229201cc2dd01fd 0x208468e403d8a66 0x2d3201fc60d088a 0xc9c07f40478422) (w 0x22616d80fe80b3 0x1ffa04fc5910135 0x201c0dc8487007e 0x203424488030002)) (q (w 0xc3ff40a5813e 0x29440881b9090e 0x654192829e814b 0x9ec1a98a70814f) (w 0x1e453740b1864e 0x2ce13387fa80f3 0x3fa00cc01901fd 0x12e41be40b99096))) (q (q (w 0x2d4443b40d58702 0x23545f4830c81cb 0x296052880e8217 0x182a0a1c489101d) (w 0x32407f40a5814a 0x60652080fe8193 0x2a3a0c8c74301fd 0x195c3f641b38b7e)) (q (w 0x149c098883e8373 0x3fa0dfc90d04b6 0x61c07f41c18662 0x70e14f80fe830f) (w 0x3fa0e6c2a301fd 0xb2407f41938326 0x75615080fe83a7 0x3fa0f4c2d101fd)))) (q (q (q (w 0xa9407f41ef864a 0x7fe14e80fe83eb 0x3fa100c8ff01fd 0xa1c067421191a6) (w 0x31606280fe819f 0x3fa05fc0bf01fd 0x178c07f40cb8196 0x8a62f780fe8447)) (q (w 0x3fa115c5ed01fd 0x63407f422d85b2 0x8ce16780fe831b 0x3fa120c27901fd) (w 0xc7c07f425b84f6 0x63e0c780fe84d3 0x3fa0cac19501fd 0xa1c17341998332))) (q (q (w 0x9ee14382e284f3 0x67a0cdc2870335 0xa6c07f419f850e 0xa1619a80fe84fb) (w 0x3fa146c97b01fd 0x19dc07f4295947e 0xa7651580fe8537 0x3fa14fc9b701fd)) (q (w 0x29d407f42a185f6 0xa9651c80fe8547 0x3fa153ca9d01fd 0x2a0c07f42b19532) (w 0xb2654280fe8573 0x3fa167c9a701fd 0x1d3c07f42d190ce 0xb6656880fe85ab))))))) (q (q (q (q (q (q (w 0x3fa16dcae701fd 0x1acc07f42dd95c6 0xb9e5a180fe85c7 0x3fa174c99101fd) (w 0x26a407f42ed932a 0xbee5ea80fe85df 0x3fa17ecb8501fd 0x1c5407f430d9732)) (q (w 0xc6661380fe862b 0x3fa01ac03501fd 0x202c07f431f98e6 0x5a60b480fe864b) (w 0x31da193c54101fd 0x2a8407f4331850e 0x2ae05580fe866b 0x3fa19ecc9101fd))) (q (q (w 0x232c07f434798ce 0xd864aa80fe86a7 0x3fa1b6c50501fd 0x1f2407f42ff85fe) (w 0xe2627b80fe86ef 0x3fa042c2870109 0x18ac07f4287874a 0xe763ab80fe8737)) (q (w 0x3fa1d1c45701fd 0x186c07f43a58936 0x5be0b780fe874f 0x3fa1d9c82301fd) (w 0xbd407f43b58ace 0xee622c80fe85eb 0x3fa0dec1bd01fd 0x2fdc07f417182e2)))) (q (q (q (w 0x29e05380fe877f 0x221a058c0b101fd 0x41a07fc88f0002 0x99c14c824f144e) (w 0xf0e3d7889e820f 0xe7e038839f07f9 0xc821e2c1790525 0x26a1e7c4bd0992)) (q (w 0x200400088970a6e 0x22721ecc2df07ab 0x2dc08743e78a6e 0x1eec4af83d4821f) (w 0xf643ef85ff00f2 0x444b809b0af2 0x225a03cc11713a6 0x24208bc0ff0006))) (q (q (w 0x9a40fa43d580ce 0x8c404b43eb84b6 0x167a118c29d044e 0xb2428640238046) (w 0x106c20f8ce28593 0x25ac47280a087e3 0xfce08082968143 0x65a1fac1f31069)) (q (w 0x26e456641978006 0x245a1fbc1eb0f0e 0x35632b80d510c6 0x30a1fcc3e7112d) (w 0x24aa061c451089e 0xb2a1fec8e111f2 0x10e1e580450086 0x142a028c05100a5))))) (q (q (q (q (w 0x572029c561032a 0x37c1ed83e10a42 0x10a1f0c8f911c2 0x54c3e2404380a2) (w 0x10c64f8c93122a 0x120c456845b0ba6 0x121c1d08d0d00a6 0x25a021c99b0bae)) (q (w 0x99c03083cb009a 0x120c45681610f0e 0x2452026c4870742 0x10c422804d0a8e) (w 0x11ec243889f08b6 0x1362a3889e8087 0x120c24386db1159 0x6f402c811080a3))) (q (q (w 0x2d343c34053915a 0xdc42d68161046e 0x32c0fa859f06e6 0x144029887b050e) (w 0x22b42f585d30086 0x266c2eb84870906 0x120c24383408087 0xad2021c043087e)) (q (w 0x121c1994051887e 0xfb408840538906 0x120c456805310ba 0xcec2514053890e) (w 0x14c2a388448197 0x54e243847b113e 0x8de0d081a719e5 0x153c11b83db1361)))) (q (q (q (w 0x4fc0b2840d0b56 0x6426487510106 0x114429281010c1a 0x2c3c2a1861515b2) (w 0x53c3c387c504ce 0x1e9c064805902c2 0x32c0a9885d02b2 0x2114021818f101e)) (q (w 0x11ec44f83a100a6 0x1442438483115a 0x662418487115a 0x17ac60b827d0c81) (w 0x14626581108087 0x141c2e785d50086 0x64468855d1692 0x120c45683a10bd6))) (q (q (w 0x1444564019890e 0x16aa021c4870906 0x280451382510b12 0x12f42648b170ea2) (w 0x174c281816b0f4e 0x121c24188ad08b6 0x1e1c52587c480a3 0x289c1288161029e)) (q (w 0x12f40908b170ea2 0x2ae450080538222 0x116c2f585d300a2 0x1462438483115a) (w 0x33dc50080531159 0x22b422d85d300a2 0x9ea028c4870906 0x2b6448683790d02)))))) (q (q (q (q (q (w 0x1f143a8824b04ce 0x5840a784bd0f0e 0x23a40ac841b0f4e 0x15840b1885d0c1a) (w 0x174c67b850b0a9e 0x127c24188ad0742 0x64243804311a2 0x2b2c0cd404380a2)) (q (w 0x1e1c3e2824b04ce 0x1d4458b8161029e 0x1e1a028c1590f4e 0x83420b8161012a) (w 0x1d440288205188a 0x1e9c25e84c9162e 0x6424188ad02b2 0x116c5008043090e))) (q (q (w 0x662438483115a 0x2b62021c1f30f89 0x1e9c21f826708d6 0x53c0ac87870f8a) (w 0x120c24388ad02c2 0x22b40b1885d0032 0x217200cc4870906 0x2ecc45f4051896e)) (q (w 0x2334407819b0a6e 0x1adc12940538032 0x140c2bc85db07fa 0x2145d888bf0bfa) (w 0x47c0bb837f0cc6 0x14c130808f03ba 0x344076804f092e 0x243409c80c9027e)))) (q (q (q (w 0x30c1fb8105182e 0x1f43c180610642 0x23342f585d3000e 0x1e1c27180510032) (w 0x1e9c0a787c502c2 0x11ec44f848f02b2 0xa5c19680c6800f 0x1c2138146809f)) (q (w 0xe842e9804f00c2 0x1e1c0288019119a 0x1e9c0a787c502c2 0x16ea003c48f02b2) (w 0x40c2068123011a 0x2b6443986c30636 0xf3c23484270106 0x14400c85d3000e))) (q (q (w 0x53c3e281610f0e 0x1e24781590f4e 0x25c361840d0b75 0x20c21380510ba6) (w 0x1e9c003846b079e 0x5843c3801902b2 0x13e247814f0f8a 0x25429381210ded)) (q (w 0x109c041804f020e 0x30423583cf0996 0x1e1c3e287a7000e 0x138c0b0814f02b2) (w 0x642e98051091e 0x93c04081a8800f 0xb02011c59f0046 0x2332027c3a3059a))))) (q (q (q (q (w 0x109c1904051957a 0x2360ca81f480a7 0x100a060c87f11e9 0x31409640c38eba) (w 0xc3c0cb40c780da 0x2940a188028197 0x41e30c80b0814b 0x47e32a82850c7d)) (q (w 0x292090c4d70611 0x5b4094412d8a6a 0x23e411089bc8287 0x21ea0a3c34b11c6) (w 0x16f414e83610172 0x9043f7832512ea 0xa7205cc233195a 0x31410883b906ea))) (q (q (w 0x8cc3f780b91982 0x19402f887a8173 0xd745c94065814a 0x12d20a9c0f30376) (w 0x2920b2c6b10e32 0x10fc622416d867a 0x234425480fe8353 0x224a0eec5130002)) (q (w 0x836244820582c6 0x213a03cc079106d 0x8462c8820d0136 0xf9a110c09f109d) (w 0x29400088970422 0xc7a129c28d0497 0x213a13ec2d1031e 0x9f42d3820d841a)))) (q (q (q (w 0x92c01c821104a6 0xa5c073889a8423 0x812129c2ed0302 0x844329884f0ca2) (w 0x18243d58078840b 0x92c2ee865307b2 0x29203cc20d040a 0x1640ff41e383c6)) (q (w 0x63e0c780a4840b 0x83633082510705 0x1e9a108c3c3111d 0x1a3a0a4c7c50292) (w 0x22da125c8ad0002 0x14e44584251800e 0x77e0ef80a484fb 0x7d2143c98f0149))) (q (q (w 0x1f4683428d818a 0x23d2184c141027a 0x444b430f8f96 0x58c0a687bc8637) (w 0xcb60b184c0864b 0xc9e11185f5064d 0x4c08c84370489 0xafc02286370272)) (q (w 0x1f42e585c7038e 0xcf621e8946857f 0x1b4151812f0245 0x4be02282448247) (w 0x2ac21a0c1630ef9 0x1bc39682950e12 0xd6c06280bf053a 0xc9c16382a71926))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c45685f50302 0xd0419281630482 0x2dc4161437382be 0x1b4649829d004e) (w 0x31415281d5039a 0x22b435082230bea 0xd041b981630fc6 0x9e120832502be)) (q (w 0xdce040843d1699 0x89c1b984891981 0x1b416a809086eb 0x336405c80c50562) (w 0x171c2fa81c71982 0xdd416188190816 0xb56120835d0102 0x2dda091c0c50245))) (q (q (w 0x33342ed884916aa 0xe4c00082230bea 0xa5c1c883d707ba 0xa740918cc107c6) (w 0x3b4078824105ce 0x12243f7412381ce 0x48e16a812305cf 0x9c0918489178d)) (q (w 0x57c24487868247 0x4b2091c0270246 0xbbc39e877f036a 0xb1c64980c5017e) (w 0x604193878102e6 0x1db43c380010bea 0x4b6091824102be 0x12c0da8aad1521)))) (q (q (q (w 0x3141b18297008a 0x12e14e8295017e 0x71407c8ac1025d 0x110432d8ccd183a) (w 0xa9c14e82950096 0x17d41938173058e 0xd8c12080010446 0x12e0968123004e)) (q (w 0xf441cb80710489 0x1f41fd8c93060e 0x1d4207cc4410fde 0x7140e38b4100e2) (w 0x18dc05c85c70b96 0x11040e983350582 0x2ac43d417381f2 0xd74649829d0326))) (q (q (w 0x1fbc07c81730157 0x2ae3f780aa81f3 0x2e0433d837310f5 0xb0405c85cb038a) (w 0xe9405581d3066a 0x8c41a940ab81f2 0x74c16083d1057e 0xbbc1c586588173)) (q (w 0xbe466c80b91926 0x2ac546807d117e 0x53402587c50fde 0x9040138123025a) (w 0x337c244832c804f 0x7a466f4027804e 0x324647404b804e 0x7a423e87870a5a))))) (q (q (q (q (w 0x79c262815f004e 0x15a422a40ab8096 0x2e940dd8321035a 0x14b4064861514f2) (w 0x324c07684c5050a 0x4e408c833c8173 0x2e417f878700fa 0xfca05ccc9301da)) (q (w 0xed416e8127005a 0x13141428953074a 0x13540a989f281f3 0x90407c80ed0172) (w 0xe3c26a845e8173 0x3442480170026 0x174430b8563006a 0x5a408f86550852))) (q (q (w 0x8cc1b180ab0172 0x13140af802703d2 0x9c0f487ef0096 0xc1c0e080c6806b) (w 0x4bc43d40ab8612 0x1c45a0829d018e 0x18dc66b80ab072e 0x2ae22082410596)) (q (w 0x10b40988cd70251 0xa74037825f07f6 0x2e6220835d1926 0x17340388b4103f1) (w 0x1f4055839707f6 0x31c43d8cc10612 0xe5a055c0b90882 0x46c04088ef00e2)))) (q (q (q (w 0x11a063c441053a 0x18dc0418cc10e46 0x11042618cd7072e 0x40405f8126808f) (w 0x31c02380ab01f3 0x4ea023c7870172 0x11a055c13f0576 0x9c0f4804b02be)) (q (w 0x11c0f487ee808f 0x19c1ee4047804e 0x40408e8091128e 0x135c04181210156) (w 0xf541eb4091887a 0xe9409281010266 0xc8427580710f06 0x10f43fe80910672))) (q (q (w 0x11c33282990096 0xd8c01a802703d2 0x57c01381e90f0e 0x9c0f48163115a) (w 0x9e01381e9178e 0xe3201ac48110f5 0x58c3ea404785ce 0x1cb41c684230136)) (q (w 0x1fba023c87b008e 0x231459b404b890e 0x2940258713032e 0x1c6c023850f0e22) (w 0x30e4394872a808f 0xd439387ef0002 0x1c6c14b87d5008e 0x108c04d87ee808f)))))) (q (q (q (q (q (w 0x121c3a84047808e 0x11c1eb83dd07c6 0x2460b187168097 0xf8c02580351091) (w 0x1c6c02383dd07ae 0x11e23f872c806b 0x6f2025c2830fa5 0x26cc0cb40ab8452)) (q (w 0x31e0af83408173 0x65a08cc1750b61 0x8ac053411b8dde 0x2ce21c80b2814f) (w 0x65a08ec28b032d 0x21040cb411f93be 0x48e12083b28243 0x65a092c2eb032d))) (q (q (w 0x14fc3bb401f803e 0x4b611582c8824f 0x282011c0590045 0xd6c04540a18616) (w 0x4be12a80a48117 0x292099c2570149 0x624052413984b2 0x4fe0c380a48277)) (q (w 0x2920a6c2490149 0x98c052415384c2 0x5ce16b80a482d3 0x2920bac2df0149) (w 0x8b4052418785a6 0x6b613280a48313 0x2920ddc1d10149 0x1ac05241bd849a)))) (q (q (q (w 0x17e02f80a480d7 0x292031c0630149 0x8cc052418d831a 0x6be0d780a4838f) (w 0x2920d8c1b10149 0x62c05241b7836e 0x1a603480a48317 0x2920dac1b50149)) (q (w 0x76c05240398072 0x7660ec80a483a3 0x712052c1e10149 0x7240ce41c58392) (w 0x66e0e4819a833b 0x9ea0edc1c904f1 0x2bbc08541c98392 0x7861d182d88217))) (q (q (w 0x14ba0f3c90d0469 0x1c5a116c5f9036e 0xd42118c6d0136 0x289a01ac87b008e) (w 0xb041bc8047835e 0x61c0788357131a 0x61c1c042318552 0x26c048423382d2)) (q (w 0x21ec244872d0846 0x1b40d68aa28123 0x9260c38286848b 0x77c5f3813b193d) (w 0x26c42b413b830e 0x6f40fc424d918e 0x18f44a441398272 0xabc439887e837b))))) (q (q (q (q (w 0x25212ac26d04b6 0x812020c0990082 0x10c42240958192 0x81614080908087) (w 0x67c0fc827f0275 0x2940ef812f029a 0x1674052413b836e 0x2420cfc2c1058e)) (q (w 0x5040808103010e 0x15e43724087827a 0x95e0c7830c8283 0x74a12cc3050c25) (w 0x63409f86a11926 0x67c0ef42618fc6 0x48a0cfc1b500c6 0x48e0f7859f035e))) (q (q (w 0x7be03181b50491 0x1140fc813f03c5 0x242022c1d10362 0x3600b8013001a) (w 0x4e104820f03c5 0x71c0da80f305e9 0xce01983d2802f 0x25c038807f0641)) (q (w 0x20c00640418082 0x96409380a080ff 0x2c0088090824f 0x10401a400b802a) (w 0x14a008c153158e 0xde2008c0110866 0x11c052401582a6 0x61c0a9806b002a)))) (q (q (q (w 0x54c03581e2806b 0xe040a6888a808f 0x29612d81c280a7 0x4ce03781330131) (w 0x3be14b895901dd 0x8260628aa503e9 0x232077c00b01dd 0xe9a046c22b0382)) (q (w 0x1842107c059074a 0x1fc04b4263860a 0x1ca03fc1ad1062 0x54c1184097872a) (w 0x9960c581e28463 0xdaa13cc69308c5 0x247c29d800d0206 0x9ee005832f08a6))) (q (q (w 0x79614781e50521 0xa4c36780210709 0x1e1a141c96b10d6 0x1fe58b853100fe) (w 0x22fc128c53304a1 0x7e413f82c4850b 0x3fa145c00b1926 0x11f445642918a6e)) (q (w 0x217a14bc48102c6 0x213414cc8510952 0x6e448683228577 0x14dc13e42bf8016) (w 0x233c254888c84fb 0x78c02f80bc8593 0xc040bb801503a2 0x17e0a988df1282))))))) (q (q (q (q (q (q (w 0x2e2c12c831112a1 0xb2e18883c4817b 0xdfa169c007141d 0x136c04342d586b2) (w 0x12c0fc42d7921a 0x50c32040818102 0x50e30c81030e02 0x2b641f881330101)) (q (w 0x107c3c3853102a6 0xb5a040c00b0836 0x404094807100de 0x14c4008800901d2) (w 0x1f1422981610f0e 0x1e9c197849f029e 0x22b414b885d0956 0x8c43c340098016))) (q (q (w 0x21140a781610f8a 0x11ec004888e8023 0x1b406740098902 0x7c40258649191e) (w 0x2c1978b7906f2 0x33c01283f68097 0x1bc09481010262 0x12c1ac890d191e)) (q (w 0x7243e281610f0e 0xcbc24f82a9029e 0x217444784ab0f4e 0x18d43a840258016) (w 0x114c1ab80f109b6 0x53c3e284a1019f 0x4c645681610f0e 0x26e4094810115b1)))) (q (q (q (w 0xd5c067814300e2 0x1262038c787065e 0x2401288450262 0x12ac3d3829710ba) (w 0x1204456847b111e 0xcbc0f382be8013 0x18f45ed800b0372 0x12ac3d3849f0012)) (q (w 0x2174456847b111e 0x22b458382970902 0xc445f440098902 0x2623e8008804b) (w 0x32ea098c57d1315 0x327a0a1c00b030e 0x6e60058a51025e 0x23320f3c53710b5))) (q (q (w 0x44445641f1850a 0xa5e142888e8463 0x19fc47c81e511b9 0x16cc392871d028e) (w 0x2ec137892309ce 0x244638363022a 0x23340a787c50102 0x11ec44788ad0c3e)) (q (w 0x8c445680110462 0x85c2a78a208103 0x23b40c5806f11f2 0x54c1bf833b121a) (w 0xc0445b81610f0e 0x223c05d82f30a66 0x233400488bf03e2 0x51e00580cd0f8a))))) (q (q (q (q (w 0x175409b813508f1 0xedc2988af1011e 0xdfc48685a900de 0xc040b0878702a6) (w 0x17dc23d888f05e6 0x33433187c5028e 0x22b404088d10462 0x22b411880110016)) (q (w 0x159400e87f08103 0xb541bf8751121a 0x18f4197816908a6 0x8c4040891f06c6) (w 0x23e4568bdb0016 0x3209ac1b5058d 0x34e209bc4c9097a 0x1364082813301d2))) (q (q (w 0x1fc298843f15b2 0x5a445681610f0e 0x20600582310102 0x3a618283110d55) (w 0x234404080cd0f89 0x22b41188011011e 0xb4c008c8ad0d4e 0x1aec5944081919a)) (q (w 0x2582047c96b1242 0x20c21386c30a4e 0x33c3a884db0392 0x3360058453065e) (w 0x6fc03881c90095 0x33426684330942 0x53c3e2800b0f0e 0x5ac3d388ad02c2)))) (q (q (q (w 0x12e008885d0102 0x16341f28ba70389 0x93c13f808300fa 0xd5c1bf88730f1e) (w 0x2c53281c901e2 0xbcc1808a0f17b6 0x1e1c02588d10cc6 0x22b4466888f02c2)) (q (w 0x2174040816b0f4e 0x302025c3330022 0x1442038c8450392 0x1c413780db01a6) (w 0x20643c88c7108a 0x7241ab80f104f5 0x8ba060c00b01aa 0x119431085b9021e))) (q (q (w 0x25ac49088e508c2 0x1bcc27c40cd8176 0x90c1bc86ab0676 0x217446388450392) (w 0x91c10d864a819f 0x66c0d481cf0aee 0x33dc0d0805702ee 0xa0426d83e50166)) (q (w 0x1a8c3b180cf0c52 0x2445b80cd0d8a 0x23443068591118e 0x2b640808ac70182) (w 0x1e1c21f885d04ce 0x1aac4bc80e4819b 0x1c404082430d7e 0x1b1443c88c7108a)))))) (q (q (q (q (q (w 0x73a038c0bb011e 0x2cc0d08057043a 0x18a414084db07ca 0x23c351876300e2) (w 0x2b6408080cd02fa 0x5843c3843f04ce 0xbcc18283110602 0x231c00480c111a2)) (q (w 0x22b402585910022 0x1e9c23d888f0176 0x22b45ed885d02d6 0x2623e88ad02c6) (w 0x2432008c00b03f1 0x2c504404b8016 0x206005829c80e3 0x289a047c00b0b3d))) (q (q (w 0x2c55940b38016 0x33600588728183 0xec2067c00b14c5 0x2c62540d38016) (w 0x36e0058c9e81ab 0x32ea072c00b1925 0x2c18340f18016 0x1de0058076820b)) (q (w 0xe8a087c00b0305 0x2c3c741478016 0x5de005873282d7 0x26ea0c1c00b0639) (w 0x2c11a418b8016 0x6a600582e88337 0x8a0dfc00b0735 0x2c02740238016)))) (q (q (q (w 0x78600581e0809f 0x14a043c00b010d 0x2c01a40538016 0x7960058998806b) (w 0x4ea0f8c00b04a9 0x2c09c413b8016 0x11600580448273 0x2602005c00b0245)) (q (w 0x1022091c26d12ba 0x12c1be41f98032 0x14a10bc071025e 0x840c240538372) (w 0x262408008830b 0x6e64438c6d1181 0x3c3a980b702b9 0xcec1bf830115a6))) (q (q (w 0x154406f860d03ee 0x214142852c82bb 0x2444f821b91a2 0x227c0928296843b) (w 0x24d409d422f8012 0x4944478007030e 0x57211ac009113e 0x21140b0878702a6)) (q (w 0x22dc1178513046a 0x494331888f000e 0x187c004889f09c6 0x19fc061415d919a) (w 0x313468180bd17d2 0x343205ec0bb0c1a 0xb041bc82c50376 0x1f14068830106ae))))) (q (q (q (q (w 0x11c41368491072a 0x267c37a84631866 0x1d9428a83ad0df6 0x304c2a481130ec6) (w 0x21e405e8845030e 0x2ec27a860d118e 0x12c4004889f088a 0x2174003888f094a)) (q (w 0x30e1d58548817b 0x1c4478445017a 0x72c3068009113e 0x340c0128bbe817b) (w 0x111405d860d04de 0x2a7c63c8706804b 0x17e43c8858306aa 0x944228187036e))) (q (q (w 0x231c43c8a250dd6 0x22fc27984f50c1a 0x227c003888f088a 0x8b442240258012) (w 0x11c423780df0752 0x15ec4928765133e 0x223c22284b1004a 0x2444f800709e6)) (q (w 0x14c2012c8bf119a 0x21140c3813b02aa 0x22dc2a8860d0052 0x315436389308053) (w 0xc14188813117d2 0x12c405d860d001e 0x28c46d81d0801f 0xd5c06d836f1136)))) (q (q (q (w 0xa040318be7058e 0x17e409d8069130a 0x240c381b700a6 0x21e4007860280a7) (w 0x1544004889f118e 0x592007c8cd116e 0x23944cf87e711b2 0x1d941a583490cfe)) (q (w 0x249418787690ec6 0x37c00783cd0af6 0xa43d38053108a 0x227c4638025116e) (w 0x2f445f860d0012 0x233410e885d02ba 0x3c25282e4801f 0x87442e815d115a))) (q (q (w 0x2684609400f919a 0x346a012c4451866 0x1d9c12c82cb044a 0x160c38789c70cfe) (w 0x2ec28988c710f2 0x12c4004889f088a 0x28e003888f094a 0x21144cf85f9075d)) (q (w 0x15ec4928d550eca 0x223c22280a307fe 0x2444f800709e6 0x3c0288a0f119a) (w 0x35a007c8cd043a 0x21141428051836e 0x1d743a986cb17c2 0x1c45b853915a6)))))))) (q (q (q (q (q (q (w 0x28e004889f0616 0xa0c0bf87071179 0xcc139854d067e 0x504181828f0526) (w 0x1aa422280bb0616 0x1c1c2c140bd87a6 0x111405d88c70142 0x35e4478009113e)) (q (w 0xcc46a893906cd 0x1bac19f8bbf04e2 0x2f406b85510aaa 0x12c42528ad70d52) (w 0x28c44780bb088a 0xc2c30688c710f2 0x3c10e8009113e 0x8418b4033919a))) (q (q (w 0x2364435829308de 0x1c44780bb088a 0x23944cf8a5f116e 0x1b9449287630eca) (w 0x183401983cd0af6 0x2334007821d0616 0x2332007c009113e 0x86004889f0436)) (q (w 0xce44780bb11ed 0x24051c5c3113d 0x35c029884481af 0x1d4c014c0290f4e) (w 0x183400388b70eaa 0x14e00388b70a72 0xc445e1893b0215 0x73c02d835e81af)))) (q (q (q (w 0xa243c881b7116a 0x211448d85f904e6 0x86456f86eb043e 0x28941e988d501ae) (w 0x2324131862512a2 0x238447c875b09e6 0x22dc36586910d4a 0x155438186fb12f2)) (q (w 0x111450f84610aa2 0x21e4029888f0176 0x3c004889f118e 0x22fc010860d119a) (w 0x1c01488cc80a7 0x154c31087530042 0x84007860d119a 0x1c45b88cd0a72))) (q (q (w 0xa642e8053117e 0xa444780bb03ad 0x2444f80530aa6 0x8430688cd001e) (w 0x5fc4b2402990ba 0x1b4c34a800501fa 0x37c06e834f093a 0x18c446a822505e2)) (q (w 0x23e435681fd0892 0x1d743a9867f11c2 0x112c30688c710f2 0x1272002c009113e) (w 0x23e422488d5044a 0x14312405391c2 0x143aa405b8c1a 0x163068007116e))))) (q (q (q (q (w 0x118406f80530df5 0x1444780bb06a2 0x112c02d83050622 0x2444f88c70052) (w 0x164668021001e 0x1d6449482510065 0x304a014c009113e 0xce23086fb11f2)) (q (w 0x1c44780bb088a 0x140148adb116e 0x2444f800f0042 0x14e40284005919a) (w 0x2444f8007116e 0x14401488be80a3 0x2f8442282ad111e 0x264c3ae87530d96))) (q (q (w 0x3c01080050616 0x164668009113e 0x284007c70708e1 0x860cb84450176) (w 0x22a014c0b306f1 0x99c067810306d6 0x58403f405186ae 0x176202dc00507be)) (q (w 0x2d1c33986c9138e 0x1d4c35b802f0d5e 0x9bc05b80af07c2 0x128c1a4834b0c1a) (w 0x18b410a8c40805f 0x1e1c298843f0132 0x640b4805b02c2 0x5643d3800500ee)))) (q (q (q (w 0x56c0cb407790ba 0x6420480768117 0x2114002808b111e 0x1de45f8009113e) (w 0x37c1bf83011a11 0x120c44781690cc2 0x266004889f000a 0x223c04c833b1a05)) (q (w 0x24422889f0906 0x25ac41287a68133 0x1bb40e486c50316 0xd9433088d10132) (w 0x1445f8077115a 0x211406f826f10ba 0x2c7203bc009113e 0x58409b87870a4a))) (q (q (w 0x1e9c5c5805b0602 0x14045888f02b2 0x16e4228009113e 0x10fc30a862d0165) (w 0x5843c3807f0a62 0x170c35b805b015a 0x14045888f02d2 0x227c42281590f4e)) (q (w 0x99c1bc405b8012 0x152c3c383010133 0x170c19d86b702c2 0x22dc02d81c90946) (w 0x9bc045888f0032 0x2144688005108a 0x12a00cc009113e 0x161c3a881e50792)))))) (q (q (q (w 0x7240b485ad003a 0x131c3d387fd0316 0x10ec3308483111e 0x2144688019115a) (w 0x227c422826f00ee 0x6642e80050012 0x2440d780690491 0xd5c08886810052)) (q (w 0x140f7818702d2 0xde200ec01910ba 0x46c4bc875b160a 0x7444781970952) (w 0x2444f8169030e 0x217400c8357000a 0xa658e8786803b 0x7445f81f90009))) (q (q (w 0x12342678a0a80b7 0x4f426e860d124a 0x2b64660810106d6 0x99c0ac87a7158e) (w 0xb2c12c8787087e 0x23e438f875b02c2 0x1bec49089790cfe 0x2ec0cb811b0e06)) (q (w 0x22fc00e805b111e 0x641ab800510f2 0x2444f84e310ba 0x1a040b08028803b) (w 0x1400c81590f4e 0xa413382b48053 0x14c00510ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,16979255381),(2,16644964405),(3,16644874453),(4,1761333),(5,9076667382909312073768),(6,14631420108),(7,228704257720342),(8,12483674284),(9,1067454278367510568),(10,7121298999747529547816),(11,968374534258720808),(12,1116992773816844341),(14,9150620975891917307957),(15,4169419077552876199991),(16,3984888579822451073046),(17,66800826248541567678816308),(18,4612194981815968768031),(19,12281454644),(20,9150544414698252009525),(21,990895282651873413),(23,2535563674877837189425027269066773),(24,1013431426018943109),(25,37783101291039164927197204),(26,7121298996996938539048),(28,136901613223976),(30,1035951067181654112),(31,4612194981816639873109),(32,594277112988789783760586473607),(33,136351656951895),(34,56221839806623085169639464),(35,869295894159302696),(37,106115691282591),(38,1117010363721195575),(39,8449478081103512387636),(40,609139344230306345159291543702),(41,8376944683357853149216383676366892),(42,136904230830166),(44,106115556941876),(47,51179943269828573458121050250868596776),(49,9195020328),(50,1116972981668618280),(52,9195003944),(53,9731907624),(56,9445602261634255151261),(57,72845898136035275568423069),(60,139104932773974),(61,64685353331873199203819573),(63,74962293128622677313257488),(64,103915527053364),(66,139103723774005),(67,67102393526066486445260932),(68,136902151184436),(69,436896998315450421),(70,8449410521610939695156),(71,106115557081140),(72,9798992004),(73,562997787881906207),(74,7859182271294428389428),(75,72845898136035274024788037),(76,8892199942722308997265),(77,16711688304),(78,136355548815401),(79,16712081601),(80,15385147566805177770004),(81,1860123001049759799),(82,9002857887516893413428),(83,8449478081654073696308),(84,1121519460034543680),(85,959370085729984564),(88,9224241334397867106356),(89,106115557081245),(90,4612235516961259929629),(92,186922815889437),(94,1393950400152372465726283619635074622774845493),(95,86321663205428),(96,9445602261634255257759),(97,4501514517373711433807),(98,86321663090740),(99,15033565249),(100,117108525670452),(101,47834460594205),(102,106115355779217),(103,132504104681649),(105,119861197504711),(106,9445602261634255274141),(109,106115691372716),(112,391858251249270815),(113,7896161295393805049911),(114,105015642783903),(116,14610384314609596538926),(117,136896714539072),(119,609139043068906731107169484932),(120,8892344059559383851165),(122,64684615462117398385696821),(123,633898144978859209746169897013),(124,8117414156583860068404),(127,14227914836),(130,67102135271649454511538321),(131,9334921798840124416052),(132,75566055071188231870718099),(134,138555176222816),(135,9445602261634724896913),(136,16644276321),(137,1860055372493676626),(139,1139537163924963430),(140,1139543212245393596),(141,1531277205459083317),(142,3763572688035064102965),(143,47834460553245),(144,1878068120661958733),(145,14094420458989782482995),(146,508960090045980725),(147,567642165837541605569224058171043128639508),(149,1139533865390080096),(150,8449491592452016078900),(151,106114751766568),(153,7674624743720103247912),(154,74355727132375417770532904),(155,121510330744989),(156,132503634845736),(159,95118829191208),(160,169882936025191),(161,8892344059559316529192),(163,1031430430359216180),(164,136350046322785),(166,106114751782952),(168,1139528367697264668),(169,106114751537192),(179,51177428023221085793878941840464576518),(180,132504104607784),(181,58337201659966613343051918),(182,1031427681042202664),(183,127008962437172),(184,1085494519158644788),(185,136901614297128),(186,136902151184424),(187,12819341489),(192,1121500773102043188),(193,633898146381280186492880625823),(194,6247705145133938900293168891494437),(196,106115287646248),(198,90718635196456),(199,125905154768936),(200,1121499673590276148),(201,828757449729155124),(202,125905692565556),(203,8322211925),(204,125905155432500),(205,633899355712766039507611148445),(206,1026915284114505769),(207,9076626847211916943400),(209,767554863178799545422083964932),(212,9445602261633114185780),(213,8781690632659352674449),(214,132503030603816),(215,100617059360808),(216,96218475716648),(217,1130533264211607716),(218,100616522227752),(219,127005875298344),(220,76170813092814747005886517),(221,97317987590184),(222,9335137994716076277824),(223,8892344059559383654452),(224,103915459944500),(225,9002857885867223318580),(226,1035923583015108649),(227,101717106917416),(230,9002839868169239298100),(232,828759099600830504),(233,9076653869361651695668),(234,9002857885867223187508),(236,6789194543930004275240),(237,1116998273119723561),(238,1135034113918247005),(239,828753601908244520),(240,9076829514694921470004),(241,828759099466383400),(242,9445602264932790157469),(243,1080969470597922857),(244,136901614297140),(246,56630687834167),(248,6288024878813484718140506870546454),(249,5838921759),(250,9002857882567748780084),(251,562997786338320406),(255,846777896022474804),(256,6936691930377072246836),(257,20771662115918220519235048794361135126),(258,100617327526020),(260,73752592410659408877494324),(262,8892344059559652294831),(263,594280436981427430575810945076),(264,1117010369560625310),(266,138554371768461),(267,77378373745326614755123240),(272,1121528812728401984),(273,16712114228),(274,25636610095),(276,16443416628),(277,16443547700),(280,16644833436),(281,9445818439365110980648),(283,9150657026126594252839),(284,47833118335029),(287,136904230830164),(288,12282388532),(290,72846082373759442292351016),(293,123152886399017),(294,7517069376),(297,616566683009358502742448963636),(299,8449437548705657290792),(300,1387177408666705940),(301,12550823988),(304,4990027415253250728439454489804840),(306,8449437544859045003304),(308,103916399468596),(309,16107044928),(314,9187446928742395822239),(316,1002834194205556931943454638084),(318,126459138940969),(323,8892199939422297325608),(325,74355727132373220223869078),(326,73751411773994998611091508),(328,116555816534057),(330,1121499673590530100),(332,9298167925025503092800),(333,609140250592629652908191940660),(335,1121496923536261172),(336,140754199961652),(337,846777894210412596),(338,9002839868169843277876),(339,9076626847213594787892),(342,563000536660975669),(344,8449437545956878884916),(346,16644178017),(347,1026874047126208553),(348,1022420481855488052),(349,9298167936027263213632),(352,855785096552431766),(356,9298239993615932465245),(357,11363757328498583478292),(358,106115288719412),(359,968361341596360756),(360,633901773785977887723682725940),(364,9076667383459068690484),(365,1139516820878950452),(368,105565330874422),(369,9002880406064718839860),(370,16644841556),(374,1121500773101920308),(375,8449437548707335872564),(377,563003285440004149),(379,136902083346496),(381,9187347846801478811700),(382,8449437545957482864692),(394,9335137994716411568180),(396,1153060607525888052),(397,136903559790678),(399,1112492474402897972),(402,15033679937),(404,131956428636191),(405,1153054011127603376),(406,15033663553),(408,1008859098793811989),(409,16644833345),(411,2398355985748044677140),(412,1080987620459790493),(419,604182446138273791361476362268),(424,414379000178581526),(425,1112492474402766900),(432,9002857885865813893172),(434,2072801),(436,9335174030108284944436),(438,1139527816062410804),(443,1139511871331786804),(445,77380144821922072515444910),(450,32040223973969267557703684),(451,32040297760945562395926534),(452,125909249073204),(459,1117016417612955807),(460,549486988798468127),(462,959370087072161844),(463,71335072956955161271705745),(466,1080950232232017972),(478,569517103277352646072276754568),(479,1139547611432755252),(480,63140865403074276630440289066939695132),(488,855785096552194183),(489,15053020595190753755202),(492,1121513967912951894),(501,9002853371271070253108),(502,959372835784204340),(506,954863182399832095),(508,1080990368768114729),(515,1265632997030903828),(520,136903425523796),(524,77380403125884197774164143),(534,8892262985418564313228),(535,227054990114871),(536,1099010815733571789),(545,136905774383158),(553,1139531116677685405),(583,16644743264),(593,68725315715127),(607,126454307012705),(616,391859900516835359),(632,222108194734179),(639,4612100396326377136148),(651,12544348973407935283220),(654,1860043276791767062),(659,7674638263315883761806),(662,139104865665236),(664,136348636086288),(673,1085473623739867271),(675,68725315739703),(676,4501514517373711433798),(685,13429734148748914294828),(695,9445818460257039810735),(698,138552828133500),(717,932341890560434312),(723,139101174472756),(738,1139547609150963766),(742,9113547359708362563741),(769,16643784788),(778,8080633274370178130068),(790,8892267488468435869832),(793,8523224525002106986646),(821,15385147558008749203476),(825,1823994134176776196),(826,1085462628489371784),(828,125357211287649),(831,3547445),(833,1751958533056086060),(836,14352044320389790793794),(840,3547417),(845,3252517),(848,8264965591174996852832),(851,16644571233),(855,1819512527466643500),(858,9187347844052699832470),(869,3547447),(870,25692699239116721896062996),(877,14295760993),(878,138554573168781),(881,76171182027701718755057717),(882,20737663086),(888,224307217989731),(890,1878068121400131634),(895,549499633517871174),(896,9039760383413524357277),(912,954846144130785364),(913,8191210155471250104462),(920,16644833311),(925,945823066051963421149261938732),(932,51177427936563469212387987541813526534),(966,15034130528),(968,9076879075184429351078),(970,1491011),(971,1720513058714345622),(977,1085498367181070512),(991,1787965337157812228),(1004,562997787881881622),(1012,1842020080779714564),(1013,9445818456957498040431),(1018,4612172453921891459101),(1022,9445746396065931976861),(1028,3210116308882340233238),(1036,1103486374659940518),(1037,15101247574),(1039,15101231188),(1048,8892253978219175354504),(1049,1035944470111748137),(1068,1085462627684024456),(1101,963857191810539654),(1113,1035944470111887444),(1114,1261055727171174407),(1132,188022327517206),(1141,1261054627659563013),(1148,3383679),(1154,4612068869480053448724),(1164,414379000178327572),(1165,1860053722890649650),(1167,1139543210634780829),(1169,3579082728200118861844),(1171,1927609368179343420),(1191,1121528813735911607),(1205,3416373),(1217,116558702321748),(1230,414379000178720788),(1231,3449175),(1234,132506654990502),(1251,3514711),(1257,117658213949526),(1260,117657408643158),(1268,4949474988139360190908788021829652),(1272,117660629868630),(1287,136354743590953),(1295,37783433354950489835978772),(1297,562996688168910877),(1309,1387155418031472676),(1316,12886179937),(1324,37783433354946641343717405),(1342,1035945576267300947),(1357,9076874545743393079471),(1361,8892344050210917417096),(1370,116558702747783),(1372,1099010815599329485),(1379,936845490053587077),(1387,119688268305299409180672066),(1388,74961075454362628134158481),(1390,1117010915759415428),(1406,564564738657337358001124909201),(1415,9445818439365111021713),(1419,136355616866513),(1433,8080520668436440973452),(1438,1035953271506206761),(1440,8892267488468435869836),(1471,1139547611432755384),(1473,1153054011597529264),(1476,391859898301972488),(1488,9445818456959444811921),(1507,16644292673),(1511,16710893635),(1515,1711436585126035507),(1517,16644292705),(1540,3210102794234831880214),(1543,68916594074382001775902852),(1544,4949474988139360298996830359486549),(1545,210015110439015),(1550,1153058410315161784),(1558,136902083264576),(1561,188022327492639),(1574,549495783079452719),(1588,7010591510957521100935),(1617,235851083325461),(1627,1842018981268070406),(1632,1116993323573371012),(1634,136349911523349),(1643,1117016417478754461),(1647,16644276289),(1677,2535563671855448907461402672087084),(1678,4612194978517433884692),(1685,136901412257846),(1701,6936718951975306297477),(1704,9445854496199273136182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10041f48053070d 0x1bec01d83050622 0xd441798923143e 0x2ec222811b023a) (w 0x1834014888f03ba 0x74289808511a2 0xaa4004889f118e 0x5543c3401d8032)) (q (w 0x153c5c182670053 0x234400286610fea 0x2444f844506ca 0x22dc19584188077) (w 0x14e33081e50a6a 0x330407d84070055 0x173402e805101a2 0x33c1b887870206))) (q (q (w 0x3c43fe805304ce 0x8cc21d803b0f4e 0x111405d83570cc2 0x227c0028483111e) (w 0x15bc0f240538012 0x2694018405b8cc2 0x40c66082bd0056 0x16c067805106e2)) (q (w 0x17e401d87a701e2 0x120c4478053117e 0xd5c00e88ad0876 0x6642e80050032) (w 0x1f1400481f3113d 0x645ed401d8032 0x16bc2b080da8057 0x2962018c66100b6)))) (q (q (q (w 0x234430682e5088a 0x153c004889f06ca 0x1e9c0b486611706 0x7442280050286) (w 0x7601588ad10ba 0x1d9c16582590e75 0x129438789c70cfe 0x18341a88c330962)) (q (w 0x223c05d844501b2 0x21e445f801d0906 0x643e28009113e 0xac456836511a2) (w 0x15c10a8aa2803b 0x99c07d8b830062 0x52c38787870d22 0x2ec26888d9108a))) (q (q (w 0x5143d38483111e 0x1f1406c843b003a 0x1984004889f0032 0xac4568365000a) (w 0x194122401990ba 0x49a00ec0e71982 0xa4c1f7822502fa 0x19ac05088f90596)) (q (w 0xc2c346868b12d6 0xc626981048057 0x6201dc4830a59 0x58c00c405199be) (w 0x2344296848f00a7 0x4cc01840578012 0x743c3843b00fe 0x59a00ec7870a62))))) (q (q (q (q (w 0x22dc3b4823d0cfe 0x82c0d98797066e 0x4a4084833b0426 0xf1c0808073027a) (w 0x97c42c8ad9085a 0x231c43c810500de 0xac45a843b0616 0x223c156849f0b22)) (q (w 0xd8c00e81db0906 0x2114002815f0f0e 0x2f1c004889f0a8e 0x640288053115a) (w 0x157c1cf403180ae 0x1b3404b863280b7 0x22dc29a817d117e 0x127c018839700b6))) (q (q (w 0x120c4478445055a 0x76c3c3843b0616 0x227c2a38845003a 0x15c5e3815f0012) (w 0x140288053115a 0x1d22018c01906c6 0xd14387867f0596 0x8ec447833711b2)) (q (w 0x3440738ad90906 0x7401588b50062 0x231c43c8547108a 0x10ec18580510b22) (w 0x227c0028053115a 0x1e1c02b8bc70012 0x180a002c01902be 0x1600280bb00a6)))) (q (q (q (w 0x1c410b814d0165 0x7609780108033 0x5aa015c04b010d 0xd94468403180fa) (w 0x21345bf889080a3 0x14e2fa8173090e 0x1e9424381250f31 0x1400481590f36)) (q (w 0x16e0cb823e80af 0xc4c243811f1105 0x15c449879d00b6 0xa3a02bc0050012) (w 0x45a02dc26f0282 0x122400240658a6e 0x1202bc05700df 0x1e44504071890e))) (q (q (w 0x1ee402983f480e7 0x213432981750032 0x65c02b80711122 0x14e004800500e6) (w 0x1c4448800100c9 0x14039819700a6 0x32029c26b0012 0x58c0294065884e)) (q (w 0x1cc0cb80711106 0x142448009000a 0x1a4031809080a7 0x1de092888680d3) (w 0x229203cc07b1125 0x17c4ec407b8372 0xf6400087030cfe 0x17e15480050012)))))) (q (q (q (q (q (w 0x3a451d869b0309 0x22642bc8c4d0dca 0x240028001112e 0x16cc29982f304de) (w 0x225c02f851708ca 0x220425480bb0002 0x14004805300e2 0xd5c01a89d880bf)) (q (w 0x17c41b814f0f76 0x213c29b800900ae 0x40048893112e 0x403b405f800a) (w 0x58400a877880ef 0x16c25183010676 0xbc426817500ee 0x56430888900ee))) (q (q (w 0x14cc06d82651109 0x1de40a9806b006a 0x5441a802f82c2 0x49403b884d02ea) (w 0x14c0388057000a 0x4419401580be 0x1c40028015024a 0x30c68d401580be)) (q (w 0xc4448c860d088a 0x183402d8c4d060a 0xcc4453886901be 0x81201ac001114a) (w 0x34400d86b5033e 0x267c1e984710fd2 0x304c2a487650756 0x229c43484b1094a)))) (q (q (q (w 0x20e42fa8175088a 0x943de860d006a 0x22940198001114a 0x14dc22283310002) (w 0x54452888310a2 0x14c002800100be 0x6e0b1801580e2 0x111430680c30179)) (q (w 0x220c15684a50962 0x1ec00d8869114e 0x14000800900f2 0x14c00a80710c3e) (w 0x22ac371826b002b 0x5403880530c3e 0x1c4440401580de 0x24110401b8012))) (q (q (w 0x1e2019c005002a 0x1403980330912 0x6e00d845b0012 0x1400a859101d5) (w 0x1404f80148067 0x5407b8850806b 0xcc01a801b032e 0x5cc091403580de)) (q (w 0x147c47c891b0bea 0x3d437d80d1105e 0x118448c899d0116 0xa6442888550c1a) (w 0x2ec01a865b0cba 0xcc0018197088a 0x5400280010012 0x151c41c40338036))))) (q (q (q (q (w 0x18b42cd837a806b 0x31c21f806b035a 0x542448001064a 0x211a029c033000a) (w 0x58c01a40578472 0x196c327803300ae 0x1400d801500a6 0x18b4350828a806b)) (q (w 0x10fc0358ac70266 0xcb419280c7035a 0x14c32d803302c6 0xd40b985f5002a) (w 0x26c17b4033800a 0xc4434186f8806b 0xbcc1f48421060a 0x248c0b085810afe))) (q (q (w 0x12a407a860d143e 0x21340cb84450176 0x4004824d10aa 0x164404d801b00e2) (w 0x260b18005002a 0xd2029c3650255 0x2400280150b22 0x1c42088004806b)) (q (w 0x122403d40578012 0xc03880050002 0xe00d8057006a 0x16e2bf83ab0dfd) (w 0x1b3401081790ab5 0xf4c22283850fd2 0x129425886890e6a 0x65c05d830b09fe)))) (q (q (q (w 0xa4c08986b68043 0x14d42c8802102f6 0xc2c222860d00b6 0xcc00a81970176) (w 0x6c02b80350006 0x5624488a68007 0x1400a8bcf0005 0xd9444840038012)) (q (w 0x260a6801c800b 0x192002c0051105 0x2b1c04840158866 0x10200dc2670a86) (w 0x334563809100c2 0x10fc00d4015802a 0x760a680108037 0xb6c0a3819104a5))) (q (q (w 0x8600185a7129e 0x252019c2b90a11 0xf4201ac0030312 0x71c0e881df02ee) (w 0x1a020c003036a 0x4c0194007890e 0x63c0f1822b040e 0xa8c04840138006)) (q (w 0xce001805906c2 0x7202bc003020d 0x18c12d81e30026 0x8ac02c820f0386) (w 0x760018189031e 0xb3c22980570029 0xae460840578006 0x18c019405b83fe))))))) (q (q (q (q (q (q (w 0x8ac0b4818903c6 0x16a019c003031e 0x234202dc0030456 0x223c24f84a9037a) (w 0x37c101405f800e 0xad2032c0030c1a 0x1f14466806f8036 0x19444f82cf029e)) (q (w 0x17c08a814f0f8a 0x2344466885d00b2 0x58c0018007111e 0x16408c405f908a) (w 0x58c42e805f0006 0x3ba02fc111119a 0x17242eb85d5051a 0x1c600182cf0456))) (q (q (w 0x53c3e280570569 0x58c42e859100af 0x223c0cb88d1113e 0xdfa03bc05f000e) (w 0x12c0488add0062 0xb3c02c81950332 0x136400a40318006 0x1642e780710162)) (q (w 0x27a4038c003059e 0x1f1444f87870062 0x8ac0a78d1d02c2 0x1834003888f0952) (w 0x17c2c8861f0cc6 0x1dc0b1885d09c6 0x1b7428440798006 0x1c41f580151666)))) (q (q (q (w 0xb3c0b087870062 0x2b444f814f0f8a 0x217402c807900ca 0x187c254866302c6) (w 0x223c271822b00ee 0x17c2c88845000e 0x560888003022a 0x213424081ed00e5)) (q (w 0xc604d800701fe 0xc40cb848100e5 0xc42e288468063 0x292018c015000e) (w 0x38a02fc00304d2 0x1c42680070902 0xc04651892680cb 0x183406f805b1232))) (q (q (w 0x63c01c8481109e 0x2f5a038c0030952 0x30241a587530782 0x37c30684a30a3a) (w 0x292408a80778006 0x69c240884f088a 0x12a40b1885500e2 0xb8404d800100ca)) (q (w 0xc601880150136 0x16e001818f00b5 0x18c1e383a50259 0xa42032c003031e) (w 0x89c0084071800e 0x1940f1801303be 0xc0c7822b00be 0x1960cb80728027))))) (q (q (q (q (w 0x18603080670121 0x1644003801d1305 0x1c07f884d0a6e 0x213c00e89d280cf) (w 0x12040328591007e 0x16451187a080e7 0x16c42a8a7d0602 0x194254860d00e6)) (q (w 0x19c00080070902 0x5401c803102c6 0x7c417d40738006 0x328c3c080ad0d92) (w 0x225c06f81611a3a 0x22402c848100ca 0x19c000853710aa 0x14dc25f40678006))) (q (q (w 0x54039800100ce 0x1ca033c1630062 0x19c41e80310a6e 0x70200ac0150002) (w 0xc0e640318006 0x1ce001819280cf 0x75203cc00303a5 0xc044407b8006)) (q (w 0x1fe00182cc80fb 0x7fa042c00303e9 0xc10040878006 0x22e00180c88113) (w 0x8a204ac0030445 0xc11540978006 0x2860018240813f 0x169a052c00304b5)))) (q (q (q (w 0xc14a40af8006 0x2de00181808167 0x20205dc0030535 0xc14f40818006) (w 0x30e0018190817b 0xa82047c003011d 0xc15240c98006 0x35e00182a6819b)) (q (w 0xb3a06cc0030561 0xc16840db8006 0x38e00182d881bb 0xada074c00305c5) (w 0xc17640eb8006 0x3d600182ee81df 0xbf207bc00305f5 0xc18a40fb8006))) (q (q (w 0x406001831881fb 0xc7a082c00306d1 0xc1a341078006 0x42e00183528213) (w 0xe22089c00306ed 0xc1ce41178006 0x46e00181468233 0x2aa08ec00302dd)) (q (w 0xc0b840ab8006 0x49600183ec8247 0x2fa093c00306d9 0xc05340bf8006) (w 0x2c600180b0814f 0xefa094c00303d1 0xc0d4412d8006 0x1660018058825f)))))) (q (q (q (q (q (w 0x312098c0030749 0xc0df40c58006 0x8e00180228267 0xe2027c003009d) (w 0xc0c740398006 0x4f600181888277 0x6320a0c00303c1 0xc07c41438006)) (q (w 0x9e001802681f3 0x4fa0a3c003038d 0xc0b6413f8006 0x556001825682a7) (w 0x1120adc00304c1 0xc00b40458006 0x2e001800a802f 0x822046c0030119))) (q (q (w 0x120445640038006 0x1ac063415d802a 0xe402f813903c6 0x2022063c09f0276) (w 0x31c0d380df0686 0x445281570f3a 0x2a400380151106 0x22ac456815d1126)) (q (w 0x31e23e80a9802a 0x542062c0c50121 0x1c2ba80fd02ae 0x3f4244804c81fb) (w 0x4ca026c0a9018e 0x8c5d040fd827a 0x8e3308441161e 0x1f1209cc48910b9)))) (q (q (q (w 0x4cc3d38151828a 0xce244813d0066 0xac39180490121 0x2ae403a83970112) (w 0x97405885cf022e 0x1641bf8b0f019e 0x2462015c661013e 0x1263d38cc50966)) (q (w 0x1f1409981830056 0x223c06f844501c2 0x15d4330809b113e 0xcc0d3800706ca) (w 0x13406385130272 0x442e40338152 0x1fac3c340e190aa 0x271c3b3814b0c9a))) (q (q (w 0x4e6330834d1866 0x8c014c0290f4d 0x1f1402583970056 0x111409184310272) (w 0x27c04d889f117e 0x3841b285750c1a 0x3da011c00701fe 0xcc011402b815a)) (q (w 0x8e054804d018e 0x2a401184891199 0xce02c807a8047 0x8c026cd2b1089) (w 0x4c3ce4023802a 0x8c2c888510196 0xe400380151106 0x47c180805a8027))))) (q (q (q (q (w 0x4c00e879d0966 0x224c44188ad0072 0x15d430680230b22 0x1c0ae80150256) (w 0x4e01180150496 0x434468405b88fa 0x2b5c2aa86208153 0x31e33987bf0d5e)) (q (w 0x14b2065c007103d 0xa2070c57500ca 0x164409e801d008e 0x151c42e401d8276) (w 0x16c070889f003a 0x8c00980cb000e 0x227a00ec0130912 0x14dc2a380298636))) (q (q (w 0x74038800701c2 0x242023c02300b6 0x128c44f40cb81f2 0x8c00e807101c2) (w 0x28a07bc00700b6 0x9e2051c8bf00b6 0x1bd437884f1196e 0xaac00784450242)) (q (w 0x37c222860d034a 0x1d426b81aa801f 0x22404683390986 0xdc048813101f2) (w 0x19142bb857b018e 0x271c13682770ece 0x16443ca88d91812 0x1114011860d0026)))) (q (q (q (w 0x3c279811701be 0x23ac05c87a700b2 0x28c3a9868b0df6 0x22fc07b83490696) (w 0x217406f82110a6e 0x1e5427a889f118e 0x74038800701c2 0x1224023802300b6)) (q (w 0x5143d3400f8026 0x3c00a804c8027 0x24200ac027001f 0x55405080fb017e) (w 0x214200ec00f028e 0x17ec005801d1492 0x54007801702a6 0x1c84027401788fa))) (q (q (w 0x23c0a681af03b2 0x54c09d8007109a 0x54007814702aa 0x227c08f87a68047) (w 0x54c180885d00b2 0x8c00b8015001e 0x7408f8792806f 0x17d40058041109e)) (q (w 0x5400b8023006e 0x3c09d81530602 0x71407a8ab4802f 0xb1c05d80d701ca) (w 0x284003809f016e 0x4a42fa8017023a 0x24143d3401d801e 0x53c4284023998a)))))))) (q (q (q (q (q (q (q (w 0x11e0a78892806f 0x2172026c7310f89 0x89c04e80150f46 0xb0c07981c51536) (w 0x46c03f85fb01c6 0x13442e88bf113e 0x5c007811d0142 0x3c4466404f802a)) (q (w 0x22fc3e280250026 0x14c03f8575111e 0x11b402684e310ba 0x3c08e8007009e) (w 0x5442e404d802a 0x1e1c02c8098809f 0x22b40ac81610f4e 0x1fc08d804d0266))) (q (q (w 0x5c04e800f009e 0x136007811d117e 0xda027c015185a 0x4a42fa8c1d0cb6) (w 0x543da800f009a 0xdc012885a806f 0x3c08e88550f6a 0x54426804f032e)) (q (w 0x3ec0484025800e 0x7452480ed01ce 0x28460e865b10a2 0x3c02681290bea) (w 0x5c0f38025002a 0x3c08e801510aa 0x1ee40a78882802b 0x1204026401d800e)))) (q (q (q (w 0x12043dd4025808e 0x134244804d004a 0x9413a83f8804b 0x544a78017023a) (w 0x9600780a1009a 0x3c4a783290f85 0x1e8201bc015009a 0xdc08f8109007e)) (q (w 0x15d408e82a9003a 0x16418080070042 0x94236889b01d2 0x17d40a0811b01de) (w 0x54007809f009a 0x246200ec04d0912 0x1c44688ab0592 0x11b401080d1129e))) (q (q (w 0x24406c80ad004a 0x17d40a0801d01ce 0x28400a811b01de 0xde007804d0252) (w 0x24407d89831105 0x17d40a0801d01ce 0x284094811b01de 0x1c00a804d001e)) (q (w 0x47c68e879c808f 0x842ba8037008e 0x3ec003802508da 0x36405680c30602) (w 0x50400e80e70122 0x5408d80ef0bea 0x3c02681290142 0x1c32f80c0800f))))) (q (q (q (q (w 0x71411380a7003a 0x2842fa81290586 0x46c0778017023a 0x1e007804d002a) (w 0x2172007c14300cd 0x9c42e40158666 0x1640258378802f 0x8609e8286803b)) (q (w 0x960488143010d 0x8603181b10041 0x4fc33181690039 0x4f401a8059042e) (w 0x9608c8024804f 0x4fc03980450121 0xde06d801d03d6 0xce04b808b0065))) (q (q (w 0x303a023c0bf0189 0x34c0068143084a 0x195c48f810103c6 0x4f4089806902d2) (w 0x84008400d800e 0xcc012813f014a 0x4f4045803500b2 0x53c01b87c48023)) (q (w 0x4440b4813d115a 0x1f12010c8ad119a 0x6609e814f0032 0x640a4812f0569) (w 0x22b401085910cc6 0x227c45680eb027a 0x3200cc007002a 0x15c456400d88f6)))) (q (q (q (w 0x5400c889f001a 0x5609f8044801b 0x22b4075800d0461 0x1c33c400d800e) (w 0x86240800c8033 0x961de883115f9 0x32019c02113e1 0x3404d803300aa)) (q (w 0x8401488950a66 0xd74160400d800e 0x31a2010c147035e 0x1da014c147036a) (w 0x1c1c37a81f70556 0x292422288d9022a 0x215442682bb09de 0x3406f85470032))) (q (q (w 0x9200cc60d0c3e 0x1dd40d6843f00d6 0x53c3da8a4902c2 0x4006846d02c6) (w 0x58c42d4025800e 0x9635386db004a 0x2040ce802d1681 0x25405e807b019a)) (q (w 0xb600381290142 0x184077867501c9 0x10fc01680bf008e 0x1ed452481610eea) (w 0x217c00c814f105e 0x1b6c0b1885b020a 0x9601286a70002 0x56446680110f4d)))))) (q (q (q (q (q (w 0x3e40374011804a 0x1b40ce402d80b2 0x20c21680ab0a4e 0x5843c382670036) (w 0x185458b802d026e 0x22c0f987c500b2 0x233400381590f4e 0x46008800d004a)) (q (w 0x4442281250221 0x4fc0434011804a 0x4f402c8047003a 0x11b4008848a8037) (w 0x46012809b001a 0x22da012c007141d 0x14cc07f402d800e 0x342368065110a))) (q (q (w 0x1c36d86a70022 0x1a9c00080188067 0x20d200cc0330db6 0x646a880c9007e) (w 0x1a9c04a800d0072 0xcc30f86670db6 0x2cf200cc0110b22 0x1a9c000801902c6)) (q (w 0x49c0884019800e 0xce00c813d11a2 0xd632980dd0259 0x42019c4870065) (w 0xca012c033004a 0x44012800104fa 0x9c5ed4025800e 0x9430f81590f4e)))) (q (q (q (w 0x352c0ce40258032 0x445078024804f 0xd2012c487000e 0x15d4057888f00fa) (w 0x1644006846d032e 0x1c01280190022 0xb400f888e8067 0x1fc08782b4806b)) (q (w 0xd40ac88450f4e 0xcc30f85910cc6 0x340088019004a 0x221401f88b0806b) (w 0x7c4594037800e 0xbc3cc401f806e 0x56403e803f106a 0xcc01a8001003e))) (q (q (w 0x340088019004a 0x2c05680e8805f 0x3fc221883d1a3a 0x400f8095005e) (w 0x640128033006a 0xaa005c00d0022 0x1e8468e80a100b2 0x2c29a80ff107a)) (q (w 0x401b8159003e 0x640128033006a 0x1e34005c00d0022 0x22b4000803c8023) (w 0x214200cc00b1146 0x65c456809b0a8e 0x3400580111106 0x2414023879c803f))))) (q (q (q (q (w 0x2f405980ad0082 0x22b42fa812902b6 0xe643de801f1072 0x65c222860d10a2) (w 0x2c00680111106 0x22b400088a50a6a 0x26c003800b1146 0x1c00c800b115a)) (q (w 0x2005c47d0003 0x83406a400d8912 0x5a409e866100b2 0x6603f80f08023) (w 0x2e000800b1035 0x234200fc4830001 0x211442e803b0a8e 0x11b40008147027a))) (q (q (w 0xec05440258016 0xae236800109c6 0xce005802f8a8e 0x21c03c81431981) (w 0xd601480470216 0x6bc6608819001d 0xd402380810042 0x11a007c0a10052)) (q (w 0x41c0438cc1026a 0x39409f803100e6 0xcc42280a1001e 0x11141cc80230f8a) (w 0xac306801f111e 0x542007c00b004a 0x217400887a701fa 0x4ca007c001001e)))) (q (q (q (w 0x10c005401180fe 0x2c01788448043 0xc1dd80ca8047 0x26940cd823719ae) (w 0x7ec2bb88bf0096 0x193413681a1034e 0x1d9c15782b30346 0x1c3c4e388eb0d96)) (q (w 0x231c21788d90d16 0x2344306866101be 0x2c02c800106ca 0x8c42e8845001e) (w 0xe00f888f0042 0x9600380270109 0x40c01280ad1711 0x33c12e805d014a))) (q (q (w 0x66c587837f0f0e 0xa012c0590cc2 0x37c00780250676 0x8c42e8021108a) (w 0x2c00f888f0002 0x234400f888f0092 0x442280df06ca 0x24c0cb40038016)) (q (w 0x1f1442e801f111e 0x400c8012801f 0x2c3e28003001e 0x3c0088016801f) (w 0x424480010006 0x14cc001c00d119a 0x8a008c02d001f 0x12140024013801a))))))) (q (q (q (w 0x4271819700a2 0x7ac00a40058016 0x5609e801d0036 0x17c2e781bb0f21) (w 0xdbc05885cd0e02 0x22fc00a814d0012 0x1e9c02c8217001e 0x223c2228211016a)) (q (w 0x22dc09e8551003e 0x2c236859110ba 0xc00980050c1a 0x283c0008489000e) (w 0x424480070006 0x16015800a8003 0x223c00287d90015 0xcec16380d1003e))) (w 0x2840a381b70586 0x400888bf0bf2 0x340038003141e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h28 h44 h47 h52 h58 h59 h60 h63 h64 h100 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4024,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R u37 Z1959 37),Z3085⟩,⟨⟨Z334,Z4114,Z334,Z334⟩,(R u121 Z1277 121),(R u108 (R u100 Z2257 100) 108),Z3341⟩,⟨Z645,Z1500,(R Z2566 u58 58),Z3713⟩,⟨Z901,(R Z1657 u80 80),(R u63 Z2824 63),Z3911⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R Z2034 u36 36),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4131,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1337,Z2330,Z3506⟩,⟨Z717,Z1533,Z2613,Z3762⟩,⟨Z936,(R u100 Z1752 100),Z2893,Z3954⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4060,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1197,Z2057,Z3209⟩,⟨⟨Z492,Z4152,Z492,Z492⟩,Z1388,Z2369,Z3570⟩,⟨(R Z775 u80 80),Z1558,(R u37 (R u21 Z2716 21) 37),Z3826⟩,⟨Z982,(R u108 (R u100 Z1849 100) 108),(R u121 Z2932 121),Z3974⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4081,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1225,(R (R Z2140 u44 44) u58 58),Z3310⟩,⟨Z528,(R Z1441 u76 76),(R Z2433 u127 127),Z3633⟩,⟨(R u16 (R u12 Z795 12) 16),(R Z1603 u127 127),Z2792,Z3881⟩,⟨(R Z1040 u116 116),(R u101 Z1896 101),(R u121 Z2975 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R Z3100 u116 116)⟩,⟨⟨Z346,Z4118,Z346,Z346⟩,Z1293,(R u108 (R u100 Z2266 100) 108),Z3410⟩,⟨Z651,Z1512,(R Z2589 u116 116),Z3719⟩,⟨Z921,(R u37 (R u1 Z1677 1) 37),Z2842,Z3916⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),Z2045,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z450 65),Z4136,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,Z2341,Z3519⟩,⟨(R Z721 u80 80),Z1539,(R Z2641 u116 116),Z3769⟩,⟨Z954,Z1765,(R Z2907 u116 116),Z3959⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4065,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1213,(R u57 Z2074 57),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z504,(R Z4157 u60 60),Z504,Z504⟩,Z1392,Z2373,Z3578⟩,⟨(R u16 Z781 16),(R u63 Z1566 63),(R u101 (R u85 Z2742 85) 101),Z3840⟩,⟨Z989,(R u108 (R u100 Z1862 100) 108),(R u121 Z2936 121),Z3982⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4085,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1230,(R u108 Z2156 108),Z3317⟩,⟨Z551,Z1447,Z2464,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,Z2796,Z3886⟩,⟨(R u85 Z1061 85),(R u37 Z1908 37),(R u121 Z2979 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨⟨(R Z401 u80 80),Z4122,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1312 u28 28) u58 58),(R Z2299 u47 47),Z3439⟩,⟨(R Z669 u69 69),Z1518,(R Z2593 u116 116),Z3733⟩,⟨Z925,(R u101 (R u65 Z1703 65) 101),Z2859,Z3945⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4051,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1167 85),(R u100 Z2049 100),Z3198⟩,⟨⟨(R u12 Z463 12),Z4141,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R Z1365 u28 28) u59 59),Z2346,Z3525⟩,⟨Z764,Z1543,(R Z2645 u116 116),Z3789⟩,⟨Z968,(R u100 Z1796 100),(R u57 Z2923 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1217,(R u121 Z2100 121),Z3302⟩,⟨⟨Z512,(R Z4165 u60 60),Z512,Z512⟩,Z1424,Z2377,Z3603⟩,⟨(R u16 Z786 16),Z1580,Z2764,Z3868⟩,⟨Z1016,(R u37 Z1879 37),(R u121 Z2940 121),Z3986⟩⟩,⟨⟨⟨Z288,Z4089,Z288,Z288⟩,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3322⟩,⟨Z557,(R u21 Z1461 21),Z2511,Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),Z1643,Z2802,Z3901⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z3027 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,Z2009,(R u121 Z3138 121)⟩,⟨⟨(R Z405 u80 80),Z4127,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1328,(R u101 Z2317 101),Z3488⟩,⟨Z702,Z1527,(R u52 Z2600 52),Z3749⟩,⟨Z929,Z1732,(R u52 Z2872 52),Z3950⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2053,Z3205⟩,⟨⟨(R u12 Z474 12),Z4146,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1372,Z2358,Z3564⟩,⟨(R Z771 u80 80),Z1550,(R u52 Z2660 52),Z3817⟩,⟨Z972,(R u100 Z1800 100),(R u57 Z2928 57),Z3970⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4074,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1221,Z2112,Z3306⟩,⟨(R u12 Z519 12),Z1431,Z2421,Z3614⟩,⟨(R u16 (R u12 Z790 12) 16),Z1587,Z2771,Z3876⟩,⟨Z1036,(R u101 Z1891 101),(R u121 Z2944 121),Z3995⟩⟩,⟨⟨⟨(R Z321 u5 5),(R Z4097 u60 60),(R Z321 u5 5),(R Z321 u5 5)⟩,(R u121 Z1265 121),Z2222,Z3331⟩,⟨(R u16 (R u12 Z566 12) 16),(R u85 Z1488 85),Z2551,Z3689⟩,⟨Z894,(R Z1653 u80 80),(R u63 Z2811 63),Z3907⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R u121 Z3040 121),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4025,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u108 Z3088 108)⟩,⟨⟨Z335,Z4115,Z335,Z335⟩,(R u121 Z1280 121),(R u108 (R u100 Z2260 100) 108),Z3342⟩,⟨Z647,Z1501,Z2574,Z3715⟩,⟨Z903,(R Z1658 u80 80),Z2829,Z3913⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4043,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1143 21),(R u100 Z2042 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4133,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1338,Z2332,Z3509⟩,⟨(R Z718 u80 80),Z1536,(R Z2620 u59 59),Z3763⟩,⟨Z941,(R u100 Z1754 100),Z2894,Z3956⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1200,Z2064,Z3210⟩,⟨⟨Z495,Z4154,Z495,Z495⟩,Z1389,Z2370,Z3572⟩,⟨Z776,(R u63 Z1560 63),(R u37 (R u21 Z2719 21) 37),Z3830⟩,⟨Z983,(R u108 (R u100 Z1853 100) 108),(R u121 Z2933 121),Z3977⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4082,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1226,(R (R Z2141 u44 44) u58 58),(R Z3311 u127 127)⟩,⟨Z531,(R Z1444 u76 76),Z2435,Z3635⟩,⟨(R u16 (R u12 Z796 12) 16),Z1606,Z2793,Z3882⟩,⟨(R Z1041 u116 116),(R u101 Z1898 101),(R u121 Z2976 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z3105⟩,⟨⟨(R Z349 u69 69),Z4119,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1294,(R u108 (R Z2272 u76 76) 108),Z3432⟩,⟨Z654,Z1513,(R Z2590 u116 116),Z3721⟩,⟨Z922,(R u37 (R u1 Z1678 1) 37),Z2851,Z3940⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4047 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1158 85),Z2046,Z3186⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,Z1352,Z2342,Z3521⟩,⟨Z722,Z1540,(R Z2642 u116 116),Z3773⟩,⟨Z956,Z1782,(R Z2908 u116 116),Z3961⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,(R u57 Z2076 57),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z505,Z4159,Z505,Z505⟩,Z1393,Z2374,Z3579⟩,⟨(R u16 (R u12 Z782 12) 16),(R u63 Z1571 63),(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨Z992,(R (R u100 Z1867 100) u116 116),(R u121 Z2937 121),Z3983⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4086,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1232,Z2168,Z3318⟩,⟨Z554,(R u21 Z1449 21),(R Z2485 u80 80),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),Z1637,Z2797,Z3896⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),(R u121 Z2980 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2304 101),Z3441⟩,⟨(R Z670 u69 69),Z1519,Z2594,Z3737⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),Z2862,Z3946⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R u100 Z2050 100),Z3199⟩,⟨⟨(R u12 Z471 12),Z4142,(R u12 Z471 12),(R u12 Z471 12)⟩,(R (R Z1366 u28 28) u59 59),Z2348,Z3545⟩,⟨Z765,Z1544,(R u52 Z2648 52),Z3795⟩,⟨Z969,(R u100 Z1797 100),(R u57 Z2924 57),Z3965⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,(R u121 Z2102 121),Z3303⟩,⟨(R u12 Z515 12),Z1425,Z2412,Z3608⟩,⟨(R u16 Z787 16),Z1582,Z2767,Z3873⟩,⟨Z1017,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z3987⟩⟩,⟨⟨⟨Z293,Z4090,Z293,Z293⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨Z558,(R u85 Z1475 85),(R u121 Z2516 121),Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),Z1645,Z2803,Z3902⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),(R u121 Z3028 121),Z4014⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R u21 Z1131 21),Z2011,(R u121 Z3150 121)⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,Z1331,(R u101 Z2320 101),Z3491⟩,⟨Z705,Z1529,(R u52 Z2601 52),Z3756⟩,⟨Z930,(R Z1734 u36 36),(R Z2883 u64 64),Z3951⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u100 Z2054 100),Z3206⟩,⟨⟨(R u12 Z475 12),Z4148,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1373,Z2359,Z3566⟩,⟨(R Z772 u80 80),Z1553,(R (R u52 (R Z2668 u36 36) 52) u60 60),Z3818⟩,⟨Z979,(R u100 Z1801 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3971⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4075,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1222,Z2117,Z3307⟩,⟨(R u12 Z520 12),Z1433,Z2426,Z3615⟩,⟨(R u16 Z792 16),Z1591,Z2776,Z3878⟩,⟨(R Z1037 u116 116),(R u101 Z1892 101),(R u121 Z2945 121),Z3996⟩⟩,⟨⟨⟨(R Z324 u5 5),(R Z4098 u60 60),(R Z324 u5 5),(R Z324 u5 5)⟩,(R u121 Z1268 121),(R u108 (R u100 Z2251 100) 108),Z3333⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u85 Z1490 85),(R u52 Z2553 52),Z3707⟩,⟨Z897,Z1654,(R u63 Z2814 63),Z3908⟩,⟨Z1076,(R u101 Z1941 101),(R u121 Z3041 121),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1103 85),(R u37 Z1970 37),(R u108 Z3090 108)⟩,⟨⟨Z336,Z4116,Z336,Z336⟩,Z1282,(R u108 Z2261 108),Z3384⟩,⟨Z648,Z1507,Z2586,Z3716⟩,⟨Z906,(R u37 (R u1 Z1666 1) 37),Z2838,Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),(R u100 Z2043 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1339,Z2335,Z3515⟩,⟨(R Z719 u80 80),Z1537,Z2636,Z3764⟩,⟨Z944,Z1758,Z2900,Z3957⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4062 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1203,(R u57 Z2067 57),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z502,Z4155,Z502,Z502⟩,Z1390,Z2371,Z3574⟩,⟨(R u16 (R u12 Z778 12) 16),(R u63 Z1562 63),(R u37 (R u21 Z2720 21) 37),Z3833⟩,⟨Z985,(R u108 (R u100 Z1855 100) 108),(R u121 Z2934 121),(R Z3978 u60 60)⟩⟩,⟨⟨⟨Z179,Z4083,Z179,Z179⟩,Z1227,(R (R Z2143 u44 44) u58 58),(R Z3312 u127 127)⟩,⟨Z532,(R Z1445 u76 76),(R u16 Z2450 16),Z3639⟩,⟨(R u16 Z801 16),(R u16 Z1609 16),Z2794,Z3883⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u121 Z2977 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z391,Z4120,Z391,Z391⟩,(R (R Z1310 u28 28) u58 58),Z2276,Z3433⟩,⟨Z656,Z1515,(R Z2591 u116 116),Z3722⟩,⟨Z923,(R u101 (R u65 Z1692 65) 101),(R Z2856 u127 127),Z3942⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4048,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2047,Z3192⟩,⟨⟨Z459,(R Z4138 u60 60),Z459,Z459⟩,(R (R Z1363 u28 28) u59 59),Z2343,Z3522⟩,⟨(R Z723 u80 80),Z1541,(R Z2643 u116 116),Z3774⟩,⟨Z959,Z1785,(R Z2910 u116 116),Z3962⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,(R u57 Z2080 57),(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨(R Z507 u76 76),(R Z4162 u60 60),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1421,Z2375,Z3598⟩,⟨(R u16 (R u12 Z783 12) 16),(R u63 Z1572 63),(R u101 (R u85 Z2746 85) 101),Z3861⟩,⟨(R u52 Z999 52),(R u37 Z1873 37),(R u121 Z2938 121),Z3984⟩⟩,⟨⟨⟨Z284,Z4087,Z284,Z284⟩,Z1235,Z2170,Z3319⟩,⟨Z555,(R u21 Z1455 21),Z2488,Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),Z1639,Z2798,Z3897⟩,⟨(R u85 Z1064 85),(R u37 Z1911 37),(R u121 Z2981 121),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z403 u80 80),Z4125,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1322,(R u101 Z2313 101),Z3443⟩,⟨Z671,Z1521,(R u52 Z2597 52),Z3746⟩,⟨Z927,Z1712,(R u52 Z2865 52),Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4054,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),Z2051,Z3201⟩,⟨⟨(R u12 Z472 12),Z4143,(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1367 u59 59),Z2351,Z3547⟩,⟨Z767,Z1545,(R u52 Z2651 52),Z3810⟩,⟨Z970,(R u100 Z1798 100),(R u57 Z2925 57),Z3966⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,Z1219,(R u121 Z2106 121),Z3304⟩,⟨(R u12 Z516 12),Z1427,Z2415,Z3611⟩,⟨(R u16 (R u12 Z788 12) 16),Z1584,Z2768,Z3874⟩,⟨Z1020,(R u101 Z1889 101),(R u121 Z2942 121),Z3988⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4095,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1248 57),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3327⟩,⟨(R Z560 u76 76),(R u85 Z1482 85),Z2541,Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),Z1647,Z2804,Z3903⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),(R u121 Z3029 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),Z2019,(R Z3155 u127 127)⟩,⟨⟨Z429,Z4129,Z429,Z429⟩,Z1335,Z2325,Z3500⟩,⟨Z706,Z1530,(R u52 Z2604 52),Z3758⟩,⟨Z932,(R Z1735 u36 36),Z2887,Z3952⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,(R u100 Z2055 100),Z3207⟩,⟨⟨Z478,Z4149,Z478,Z478⟩,Z1375,Z2362,Z3568⟩,⟨(R Z773 u80 80),Z1554,(R (R u52 (R Z2671 u36 36) 52) u60 60),Z3823⟩,⟨Z980,Z1817,(R u121 Z2930 121),Z3972⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4076 u60 60),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1223,(R (R Z2138 u44 44) u58 58),Z3308⟩,⟨(R u12 Z521 12),Z1435,(R Z2429 u127 127),Z3620⟩,⟨(R u16 Z793 16),Z1596,Z2790,Z3879⟩,⟨(R Z1038 u116 116),(R u101 Z1894 101),(R u121 Z2973 121),Z3997⟩⟩,⟨⟨⟨Z331,Z4099,Z331,Z331⟩,(R u121 Z1271 121),(R u108 (R u100 Z2254 100) 108),Z3337⟩,⟨(R Z639 u5 5),(R u85 Z1493 85),(R u52 Z2557 52),Z3708⟩,⟨Z898,(R Z1655 u80 80),(R u63 Z2815 63),Z3909⟩,⟨(R u21 Z1078 21),Z1957,(R Z3050 u127 127),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),(R Z1983 u47 47),(R u108 Z3097 108)⟩,⟨⟨Z343,Z4117,Z343,Z343⟩,Z1288,(R u108 (R u100 Z2263 100) 108),Z3403⟩,⟨Z650,Z1511,(R Z2588 u116 116),Z3718⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),Z2839,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R u100 Z2044 100),(R Z3182 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4135,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1340,Z2340,Z3517⟩,⟨(R Z720 u80 80),Z1538,Z2639,Z3767⟩,⟨Z945,Z1763,(R Z2906 u116 116),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4063,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1206,(R u57 Z2070 57),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z503,(R Z4156 u60 60),Z503,Z503⟩,Z1391,Z2372,Z3575⟩,⟨(R u16 Z780 16),(R u63 Z1563 63),(R u101 (R u85 Z2736 85) 101),Z3835⟩,⟨Z988,(R u108 (R u100 Z1859 100) 108),(R u121 Z2935 121),Z3979⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4084,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1228,(R u108 Z2145 108),(R Z3314 u127 127)⟩,⟨Z550,(R Z1446 u76 76),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3645⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1628 u28 28) u64 64),Z2795,Z3885⟩,⟨(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2978 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4031 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u57 Z3111 57)⟩,⟨⟨(R Z400 u80 80),(R Z4121 u60 60),(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2285 37),Z3437⟩,⟨Z660,Z1516,Z2592,Z3724⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),(R Z2858 u127 127),Z3944⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u100 Z2048 100),Z3194⟩,⟨⟨(R u12 Z462 12),Z4139,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1364 u28 28) u59 59),Z2345,Z3524⟩,⟨Z761,Z1542,(R Z2644 u116 116),Z3780⟩,⟨Z967,(R Z1788 u36 36),(R Z2911 u116 116),Z3963⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,(R u121 Z2096 121),Z3301⟩,⟨⟨(R Z509 u76 76),Z4163,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1422,Z2376,Z3602⟩,⟨(R u16 (R u12 Z784 12) 16),Z1574,Z2753,Z3866⟩,⟨(R Z1010 u28 28),(R u37 Z1875 37),(R u121 Z2939 121),Z3985⟩⟩,⟨⟨⟨Z287,Z4088,Z287,Z287⟩,(R u57 Z1239 57),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3321⟩,⟨Z556,(R u21 Z1456 21),(R u57 Z2490 57),Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),Z1641,Z2799,Z3899⟩,⟨(R u85 Z1065 85),(R u37 Z1913 37),(R u121 Z2982 121),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,(R u101 Z2000 101),(R u121 Z3137 121)⟩,⟨⟨(R Z404 u80 80),Z4126,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1325,(R u101 Z2316 101),Z3470⟩,⟨Z677,Z1524,(R u52 Z2598 52),Z3747⟩,⟨Z928,Z1729,(R u52 Z2871 52),Z3948⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,(R u85 Z1171 85),Z2052,Z3204⟩,⟨⟨(R u12 Z473 12),(R Z4145 u60 60),(R u12 Z473 12),(R u12 Z473 12)⟩,Z1369,Z2353,Z3563⟩,⟨Z770,Z1546,(R u52 Z2654 52),Z3816⟩,⟨Z971,(R u100 Z1799 100),(R u57 Z2926 57),Z3968⟩⟩,⟨⟨⟨Z141,Z4073,Z141,Z141⟩,Z1220,(R u121 Z2109 121),Z3305⟩,⟨(R u12 Z518 12),Z1429,Z2417,Z3613⟩,⟨(R u16 (R u12 Z789 12) 16),Z1585,Z2770,Z3875⟩,⟨Z1026,(R u101 Z1890 101),(R u121 Z2943 121),Z3992⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4096,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1251 57),(R u108 Z2205 108),Z3328⟩,⟨(R Z562 u76 76),(R u85 Z1487 85),Z2548,Z3684⟩,⟨Z883,Z1650,Z2806,Z3905⟩,⟨(R u85 Z1073 85),(R u101 Z1939 101),(R u121 Z3039 121),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4041,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),Z2031,Z3158⟩,⟨⟨(R u65 Z434 65),(R Z4130 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1336,Z2329,Z3505⟩,⟨Z714,Z1532,Z2606,Z3759⟩,⟨Z934,(R u100 Z1750 100),Z2889,Z3953⟩⟩,⟨⟨⟨Z113,Z4059,Z113,Z113⟩,Z1191,(R u100 Z2056 100),Z3208⟩,⟨⟨Z491,(R Z4151 u60 60),Z491,Z491⟩,Z1385,Z2365,Z3569⟩,⟨(R Z774 u80 80),(R u63 Z1557 63),(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨Z981,(R u108 (R u100 Z1846 100) 108),(R u121 Z2931 121),Z3973⟩⟩,⟨⟨⟨Z173,Z4077,Z173,Z173⟩,Z1224,(R Z2139 u44 44),Z3309⟩,⟨(R u12 Z522 12),Z1438,(R Z2431 u127 127),Z3632⟩,⟨(R u16 (R u12 Z794 12) 16),(R Z1601 u127 127),Z2791,Z3880⟩,⟨(R Z1039 u116 116),(R u101 Z1895 101),(R u121 Z2974 121),Z3998⟩⟩,⟨⟨⟨Z333,Z4100,Z333,Z333⟩,(R u121 Z1274 121),(R u108 Z2255 108),Z3339⟩,⟨(R Z642 u5 5),Z1496,Z2560,Z3710⟩,⟨Z900,(R Z1656 u80 80),(R u63 Z2823 63),Z3910⟩,⟨(R u21 Z1081 21),Z1958,(R u108 Z3084 108),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
